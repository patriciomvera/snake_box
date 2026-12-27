import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s33255 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3162395) (lf 7969714098252183502870) (lf 90117)) (node (lf 1008911880453079196) (lf 6711476235) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 35738356244535) (lf 954857685714108460) (lf 35738356244535) (lf 35738356244535)) (node (lf 12913288357932668928030) (lf 1080976068808933452) (lf 12913288357932668928030) (lf 12913288357932668928030))) (node (node (lf 106507) (lf 3539277) (lf 891806189405847594) (lf 106507)) (node (lf 335911) (lf 1144042957273284714) (lf 335911) (lf 335911)) (node (lf 8486466157489704943750) (lf 963869284357554228) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1108016365720846534) (lf 720652914045222924) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 10805715081) (lf 123154362793995) (lf 10805715081) (lf 10805715081)) (node (lf 3288719403) (lf 963856087936204828) (lf 3288719403) (lf 3288719403)) (node (lf 6375989323) (lf 864793389747929146) (lf 6375989323) (lf 6375989323)) (node (lf 110620845065368920025317422) (lf 7969669054559328321544) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10404224882845061103626) (lf 819754097288069172) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 99517816152213) (lf 92367030386728) (lf 99517816152213) (lf 99517816152213)) (node (lf 52232775720983) (lf 9371981922920320254016) (lf 52232775720983) (lf 52232775720983)) (node (lf 2007221) (lf 7305604284502109274124) (lf 2007221) (lf 2007221)))) (node (node (node (lf 1138823) (lf 3162411) (lf 7674755344256643710998) (lf 1138823)) (node (lf 15235113123) (lf 1080976068271767563) (lf 15235113123) (lf 15235113123)) (node (lf 1581232) (lf 7084369478396991160372) (lf 1581232) (lf 1581232)) (node (lf 17114587295) (lf 9371999948313946046548) (lf 17114587295) (lf 17114587295))) (node (node (lf 112711552868493) (lf 3318163) (lf 936856480001851454) (lf 112711552868493)) (node (lf 792726454291169416) (lf 774704902646890524) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 4899512329) (lf 1144013269855305780) (lf 4899512329) (lf 4899512329)) (node (lf 8121098341) (lf 134700107022356) (lf 8121098341) (lf 8121098341))) (node (node (lf 12013756563) (lf 85770967482396) (lf 12013756563) (lf 12013756563)) (node (lf 1450033) (lf 8855392004271011168284) (lf 1450033) (lf 1450033)) (node (lf 53331750395977) (lf 954865382295502906) (lf 53331750395977) (lf 53331750395977)) (node (lf 140203773452495) (lf 747672309095251976) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 10478020867438799962124) (lf 1035926879670681652) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 135252212596886) (lf 1035920281325846568) (lf 135252212596886) (lf 135252212596886)) (node (lf 122609976533143) (lf 1035944469373550664) (lf 122609976533143) (lf 122609976533143)) (node (lf 16577650871) (lf 7674611223571009454092) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 2483134469) (lf 3506485) (lf 7453250305681208459296) (lf 2483134469)) (node (lf 99517145063557) (lf 1035951068658057312) (lf 99517145063557) (lf 99517145063557)) (node (lf 15235375299) (lf 8855274923874838855732) (lf 15235375299) (lf 15235375299)) (node (lf 123709958062288) (lf 8855473106447699329120) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 647199) (lf 3441003) (lf 647199) (lf 647199)) (node (lf 102815948431523) (lf 8486313007608072929308) (lf 102815948431523) (lf 102815948431523)) (node (lf 129206509461699) (lf 1008906378532159542) (lf 129206509461699) (lf 129206509461699)) (node (lf 13355992209000575549482) (lf 1103500666699710496) (lf 13355992209000575549482) (lf 13355992209000575549482))) (node (node (lf 954848892909928580) (lf 92368305455144) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 132503030833321) (lf 1144000075715772444) (lf 132503030833321) (lf 132503030833321)) (node (lf 8855446076609906966672) (lf 1053944575440011322) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 132507057660081) (lf 7305793433487435923464) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 6375612447) (lf 963870385144250422) (lf 6375612447) (lf 6375612447)) (node (lf 434217) (lf 819749696892747820) (lf 434217) (lf 434217)) (node (lf 5973401673) (lf 1144037459110920264) (lf 5973401673) (lf 5973401673)) (node (lf 140204310388959) (lf 8781559983183671934988) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 319495) (lf 3227973) (lf 7674611236765148987428) (lf 319495)) (node (lf 127005875314855) (lf 9329115236) (lf 127005875314855) (lf 127005875314855)) (node (lf 116561924366468) (lf 1008905279020531764) (lf 116561924366468) (lf 116561924366468)) (node (lf 6778560549) (lf 1080990362460094566) (lf 6778560549) (lf 6778560549))) (node (node (lf 7600842271574581133446) (lf 3449251) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11068316686594672508964) (lf 8633913981795782049820) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 130305886871749) (lf 963870383869182006) (lf 130305886871749) (lf 130305886871749)) (node (lf 15906726093) (lf 7674476113383164837896) (lf 15906726093) (lf 15906726093))) (node (node (lf 2214780937) (lf 864785690750451723) (lf 2214780937) (lf 2214780937)) (node (lf 12282405043) (lf 819747499211669544) (lf 12282405043) (lf 12282405043)) (node (lf 46734814781461) (lf 918839885153534016) (lf 46734814781461) (lf 46734814781461)) (node (lf 2007267) (lf 7231790286609372577804) (lf 2007267) (lf 2007267))) (node (node (lf 4362346525) (lf 105562176553024) (lf 4362346525) (lf 4362346525)) (node (lf 102816351084699) (lf 864785694508711980) (lf 102816351084699) (lf 102816351084699)) (node (lf 14564376788) (lf 8486457149184428113996) (lf 14564376788) (lf 14564376788)) (node (lf 3211529) (lf 7453250299084138692628) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 286727) (lf 3440925) (lf 7674611229068567592982) (lf 286727)) (node (lf 1335331) (lf 126453166161992) (lf 1335331) (lf 1335331)) (node (lf 69823350956063) (lf 1008900882584829996) (lf 69823350956063) (lf 69823350956063)) (node (lf 15101321423) (lf 963886876543598676) (lf 15101321423) (lf 15101321423))) (node (node (lf 1155211) (lf 3293521) (lf 7453367404769078444074) (lf 1155211)) (node (lf 335909) (lf 1144046256076603504) (lf 335909) (lf 335909)) (node (lf 40136939708425) (lf 8855446060660679245876) (lf 40136939708425) (lf 40136939708425)) (node (lf 1108016365720617126) (lf 1103478675124649996) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 14027071633) (lf 810733703893778460) (lf 14027071633) (lf 14027071633)) (node (lf 3154468903) (lf 1053928081825792028) (lf 3154468903) (lf 3154468903)) (node (lf 7449862223) (lf 864793391090106426) (lf 7449862223) (lf 7449862223)) (node (lf 132507192090855) (lf 7305604282303086018568) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 10537361555) (lf 864790093561856052) (lf 10537361555) (lf 10537361555)) (node (lf 134152566636692) (lf 954855486690852904) (lf 134152566636692) (lf 134152566636692)) (node (lf 103367511432038939215151174) (lf 1144019866925072448) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8121147447) (lf 720652910354235404) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 1204363) (lf 3375405) (lf 7453223280784909303834) (lf 1204363)) (node (lf 29140078370853) (lf 1008922873824018516) (lf 29140078370853) (lf 29140078370853)) (node (lf 1597507) (lf 819754094939258932) (lf 1597507) (lf 1597507)) (node (lf 1843297) (lf 8634085150467459645526) (lf 1843297) (lf 1843297))) (node (node (lf 6346382602072256233604) (lf 3490145) (lf 972886377069330494) (lf 6346382602072256233604)) (node (lf 1400875) (lf 8486276978811053899804) (lf 1400875) (lf 1400875)) (node (lf 5973286921) (lf 8486340043499488362550) (lf 5973286921) (lf 5973286921)) (node (lf 8120999977) (lf 936830094608564244) (lf 8120999977) (lf 8120999977))) (node (node (lf 5704491029) (lf 1080949681536499740) (lf 5704491029) (lf 5704491029)) (node (lf 91882494649641645491191848) (lf 1008892085149630492) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 101553310987325458780586000) (lf 9371900854828492554298) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 9372026984762365821102) (lf 765686707604766728) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 88521223397517) (lf 1080962875676033076) (lf 88521223397517) (lf 88521223397517)) (node (lf 4362526773) (lf 7084360466799689891884) (lf 4362526773) (lf 4362526773)) (node (lf 9076770979996205891734) (lf 1144030862041055304) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1040507) (lf 792710504392294412) (lf 1040507) (lf 1040507)))) (node (node (node (lf 10000343173) (lf 3440955) (lf 882793492458749984) (lf 10000343173)) (node (lf 810740302977712260) (lf 123154631426144) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 55530505183301) (lf 7822284277342989189172) (lf 55530505183301) (lf 55530505183301)) (node (lf 123709555343520) (lf 1144037459111116896) (lf 123709555343520) (lf 123709555343520))) (node (node (lf 1302673) (lf 3162479) (lf 1302673) (lf 1302673)) (node (lf 8633859947400709554314) (lf 6863008536317934354460) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1679437) (lf 1080963973643829302) (lf 1679437) (lf 1679437)) (node (lf 131407546245323) (lf 93466340605994) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 954862087519248516) (lf 1035920282600914984) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 106114751733905) (lf 774711502937882664) (lf 106114751733905) (lf 106114751733905)) (node (lf 5839167571) (lf 918839882200711232) (lf 5839167571) (lf 5839167571)) (node (lf 132507124760752) (lf 7674737322161552801800) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 4228112407) (lf 100064887078966) (lf 4228112407) (lf 4228112407)) (node (lf 8120705065) (lf 9371765739143089799212) (lf 8120705065) (lf 8120705065)) (node (lf 6510288981) (lf 8053882952) (lf 6510288981) (lf 6510288981)) (node (lf 17114710238) (lf 7674521155976508391444) (lf 17114710238) (lf 17114710238)))) (node (node (node (lf 1368199) (lf 3260743) (lf 7969786163542802956324) (lf 1368199)) (node (lf 8486322021408760414342) (lf 1053968765702455398) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 98531217785703672605851654) (lf 1080962874132201524) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7449927751) (lf 1144046255204139120) (lf 7449927751) (lf 7449927751))) (node (node (lf 3288473613) (lf 3391869) (lf 3288473613) (lf 3288473613)) (node (lf 97318390292645) (lf 864776895194464284) (lf 97318390292645) (lf 97318390292645)) (node (lf 130305886822541) (lf 1035927976699265078) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906480301) (lf 666607515802435592) (lf 15906480301) (lf 15906480301))) (node (node (lf 5972877321) (lf 954857688062918700) (lf 5972877321) (lf 5972877321)) (node (lf 12550856883) (lf 837761897721184296) (lf 12550856883) (lf 12550856883)) (node (lf 12544308434414017740820) (lf 9371900858127027437632) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2023635) (lf 7969660049559096819724) (lf 2023635) (lf 2023635))) (node (node (lf 4362346513) (lf 105559827677195) (lf 4362346513) (lf 4362346513)) (node (lf 102816283967642) (lf 963864884029227052) (lf 102816283967642) (lf 102816283967642)) (node (lf 14966939803) (lf 963882478497087564) (lf 14966939803) (lf 14966939803)) (node (lf 3178765) (lf 1071938082557116436) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 286739) (lf 3227941) (lf 891795194289569814) (lf 286739)) (node (lf 11208532131) (lf 131950724382792) (lf 11208532131) (lf 11208532131)) (node (lf 96114251522628260181950494) (lf 94566053871660) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 140202833862871) (lf 9371954912317672259668) (lf 140202833862871) (lf 140202833862871))) (node (node (lf 1155085) (lf 3424597) (lf 8191264189316566958122) (lf 1155085)) (node (lf 3288670217) (lf 756690504137375772) (lf 3288670217) (lf 3288670217)) (node (lf 5973286983) (lf 1053941275965554740) (lf 5973286983) (lf 5973286983)) (node (lf 6913040457) (lf 1103503963892465676) (lf 6913040457) (lf 6913040457))) (node (node (lf 1812127763) (lf 819740903416971292) (lf 1812127763) (lf 1812127763)) (node (lf 7449468967) (lf 918820092602056732) (lf 7449468967) (lf 7449468967)) (node (lf 16040730831) (lf 102261292859450) (lf 16040730831) (lf 16040730831)) (node (lf 132507192058063) (lf 7674566185375712411656) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 12550627475) (lf 98960878764043) (lf 12550627475) (lf 12550627475)) (node (lf 4228309031) (lf 8265105207707556298792) (lf 4228309031) (lf 4228309031)) (node (lf 122610110881991) (lf 1035940071326974024) (lf 122610110881991) (lf 122610110881991)) (node (lf 7986798679) (lf 738667308863750156) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 1597587) (lf 3178801) (lf 7305676349792728727578) (lf 1597587)) (node (lf 88253503491431971867082756) (lf 1053958870097805396) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13356277955) (lf 819754096281436212) (lf 13356277955) (lf 13356277955)) (node (lf 53332287299617) (lf 117655798054998) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 7527046286980775231620) (lf 3457381) (lf 1071971067906097214) (lf 7527046286980775231620)) (node (lf 58827831877675) (lf 6862999529118679597084) (lf 58827831877675) (lf 58827831877675)) (node (lf 12175328513094792527882) (lf 864791190724673590) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7583899689) (lf 999880489391865876) (lf 7583899689) (lf 7583899689))) (node (node (lf 99516339626131) (lf 1144000076319801372) (lf 99516339626131) (lf 99516339626131)) (node (lf 97318524526761) (lf 1053928081826021404) (lf 97318524526761) (lf 97318524526761)) (node (lf 123709085573325) (lf 1035930175722520634) (lf 123709085573325) (lf 123709085573325)) (node (lf 7584211025) (lf 792708305369038856) (lf 7584211025) (lf 7584211025))) (node (node (lf 87971467575444) (lf 98965375615028) (lf 87971467575444) (lf 87971467575444)) (node (lf 532535) (lf 810742497637990444) (lf 532535) (lf 532535)) (node (lf 53332287348821) (lf 1053959967663112264) (lf 53332287348821) (lf 53332287348821)) (node (lf 208915397509180) (lf 909804095509348364) (lf 208915397509180) (lf 208915397509180)))) (node (node (node (lf 11074117765) (lf 3244351) (lf 7674728328156437577760) (lf 11074117765)) (node (lf 88859811084653856798556166) (lf 128649974808587) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 97926681079912863791333380) (lf 8486367063997741006900) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7181492323) (lf 1144040757645852772) (lf 7181492323) (lf 7181492323))) (node (node (lf 1433739) (lf 3309935) (lf 1433739) (lf 1433739)) (node (lf 1417261) (lf 819740900799725596) (lf 1417261) (lf 1417261)) (node (lf 44535388872717) (lf 918834386253217846) (lf 44535388872717) (lf 44535388872717)) (node (lf 131407411962027) (lf 1103500669920936016) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 118209782145171) (lf 1080956277062172683) (lf 118209782145171) (lf 118209782145171)) (node (lf 7084346957107568115856) (lf 810740296735686696) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 1745107) (lf 105559827742784) (lf 1745107) (lf 1745107)) (node (lf 1007715) (lf 5534689831825006821388) (lf 1007715) (lf 1007715))) (node (node (lf 10805829783) (lf 100064618807350) (lf 10805829783) (lf 10805829783)) (node (lf 34638710399003) (lf 837764096744439852) (lf 34638710399003) (lf 34638710399003)) (node (lf 66526963769417) (lf 126451891093576) (lf 66526963769417) (lf 66526963769417)) (node (lf 3252619) (lf 6272613642368306118676) (lf 3252619) (lf 3252619)))) (node (node (node (lf 79791760605864921497911300) (lf 3195211) (lf 891803990382592038) (lf 79791760605864921497911300)) (node (lf 26940786663461) (lf 126451891093515) (lf 26940786663461) (lf 26940786663461)) (node (lf 118211393151171) (lf 8633995059783214399540) (lf 118211393151171) (lf 118211393151171)) (node (lf 61029808136231) (lf 1103458883646619656) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 5435957257) (lf 3506557) (lf 5435957257) (lf 5435957257)) (node (lf 130304007577741) (lf 8265006121918684200988) (lf 130304007577741) (lf 130304007577741)) (node (lf 1062962225558880396) (lf 1035927977907241014) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 69826572574827) (lf 7969660047360073564168) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 172041) (lf 94567328940076) (lf 172041) (lf 172041)) (node (lf 12550824083) (lf 8486367057400671240232) (lf 12550824083) (lf 12550824083)) (node (lf 119311307415701) (lf 1008911876358930496) (lf 119311307415701) (lf 119311307415701)) (node (lf 1728691) (lf 6272568601973985820684) (lf 1728691) (lf 1728691))) (node (node (lf 123705863954589) (lf 1053947875249963072) (lf 123705863954589) (lf 123705863954589)) (node (lf 4094124077) (lf 1080958476085690412) (lf 4094124077) (lf 4094124077)) (node (lf 14899822746) (lf 1080976068271964236) (lf 14899822746) (lf 14899822746)) (node (lf 3211535) (lf 7674737328758622568468) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 1138821) (lf 3227943) (lf 7453367393773962166294) (lf 1138821)) (node (lf 11476983971) (lf 112156897542155) (lf 11476983971) (lf 11476983971)) (node (lf 35738356162593) (lf 1053936878858616876) (lf 35738356162593) (lf 35738356162593)) (node (lf 14967038159) (lf 116556286427220) (lf 14967038159) (lf 14967038159))) (node (node (lf 81000834017446539126980612) (lf 3359063) (lf 972874282441359408) (lf 81000834017446539126980612)) (node (lf 97318121824393) (lf 6641602571436743295004) (lf 97318121824393) (lf 97318121824393)) (node (lf 5436416069) (lf 1035926878395613236) (lf 5436416069) (lf 5436416069)) (node (lf 7584145449) (lf 720657312494387220) (lf 7584145449) (lf 7584145449))) (node (node (lf 14161191059) (lf 85771235688476) (lf 14161191059) (lf 14161191059)) (node (lf 16040468655) (lf 8265096193911231774748) (lf 16040468655) (lf 16040468655)) (node (lf 14966972615) (lf 102262635036730) (lf 14966972615) (lf 14966972615)) (node (lf 140203773485287) (lf 738665109840494600) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 18143888236557) (lf 1008905281637974068) (lf 18143888236557) (lf 18143888236557)) (node (lf 100617327796375) (lf 1035920280117870632) (lf 100617327796375) (lf 100617327796375)) (node (lf 119311441649815) (lf 1144026463994478664) (lf 119311441649815) (lf 119311441649815)) (node (lf 17114783959) (lf 765688906628022284) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 872488965) (lf 3309873) (lf 882790193923866650) (lf 872488965)) (node (lf 99517145063587) (lf 116557561659476) (lf 99517145063587) (lf 99517145063587)) (node (lf 13624729795) (lf 7822257255745224917044) (lf 13624729795) (lf 13624729795)) (node (lf 123710025179345) (lf 1053965465221365856) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 647185) (lf 3309929) (lf 7969930296323065118788) (lf 647185)) (node (lf 90068884532267569981440010) (lf 7822230220953321111580) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 13758980291) (lf 864791192066850870) (lf 13758980291) (lf 13758980291)) (node (lf 13282196226605658472488) (lf 134700241240086) (lf 13282196226605658472488) (lf 13282196226605658472488))) (node (node (lf 117108525670533) (lf 819747500218302504) (lf 117108525670533) (lf 117108525670533)) (node (lf 132503030849705) (lf 8634112140179386712092) (lf 132503030849705) (lf 132503030849705)) (node (lf 132506252353681) (lf 1144016568390025274) (lf 132506252353681) (lf 132506252353681)) (node (lf 1657386792661942320) (lf 909801896486092808) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 1302559) (lf 100064618414134) (lf 1302559) (lf 1302559)) (node (lf 991287) (lf 7084369473998944649260) (lf 991287) (lf 991287)) (node (lf 53332287348809) (lf 1035951066443415624) (lf 53332287348809) (lf 53332287348809)) (node (lf 69826438225983) (lf 7969876222341210996748) (lf 69826438225983) (lf 69826438225983)))) (node (node (node (lf 13221798021) (lf 3408193) (lf 7969903254934091546656) (lf 13221798021)) (node (lf 100616656707747) (lf 131950724382820) (lf 100616656707747) (lf 100616656707747)) (node (lf 954875284410613892) (lf 9371810779537410097204) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 15772442819) (lf 131949449314404) (lf 15772442819) (lf 15772442819))) (node (node (lf 1695879) (lf 3359091) (lf 1695879) (lf 1695879)) (node (lf 24741897609229) (lf 837755297430192156) (lf 24741897609229) (lf 24741897609229)) (node (lf 1495239061920055308) (lf 8265096208204882935862) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 1071986469458493610) (lf 6272523563778688778248) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 963870385950048390) (lf 810742500255236140) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1466419) (lf 7084369471799921393704) (lf 1466419) (lf 1466419)) (node (lf 14430134467) (lf 105561169920064) (lf 14430134467) (lf 14430134467)) (node (lf 811059) (lf 6124985642184786214924) (lf 811059) (lf 811059))) (node (node (lf 14966579351) (lf 102263910105146) (lf 14966579351) (lf 14966579351)) (node (lf 94905178124558541550665770) (lf 7822284272944942678060) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 123709622509781) (lf 1144042956669141064) (lf 123709622509781) (lf 123709622509781)) (node (lf 3416479) (lf 8191075026037589147668) (lf 3416479) (lf 3416479)))) (node (node (node (lf 756683911430455428) (lf 3391821) (lf 7969930279830390702118) (lf 756683911430455428)) (node (lf 3288670247) (lf 1080992562758418538) (lf 3288670247) (lf 3288670247)) (node (lf 963883583311200390) (lf 8634031088580233429044) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 135805726941383) (lf 1103463281961631756) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 9731940489) (lf 3408255) (lf 9731940489) (lf 9731940489)) (node (lf 1062946280693907596) (lf 864776898415689756) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 5436465223) (lf 1144014369366933558) (lf 5436465223) (lf 5436465223)) (node (lf 61030076833871) (lf 675614715057192968) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 729121) (lf 94567060668460) (lf 729121) (lf 729121)) (node (lf 4094074917) (lf 92365688209448) (lf 4094074917) (lf 4094074917)) (node (lf 1098995421161226388) (lf 1053947873035321408) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 958565) (lf 7969669056758351577100) (lf 958565) (lf 958565))) (node (node (lf 123708011454621) (lf 1144019866924613643) (lf 123708011454621) (lf 123708011454621)) (node (lf 4362575901) (lf 8633995055385167888428) (lf 4362575901) (lf 4362575901)) (node (lf 69825498701911) (lf 1035940072535146572) (lf 69825498701911) (lf 69825498701911)) (node (lf 3326223) (lf 6272613643467817746454) (lf 3326223) (lf 3326223)))))) (node (node (node (node (node (lf 155653) (lf 3195163) (lf 7231862349700968775702) (lf 155653)) (node (lf 8265006124671624773776) (lf 9328951368) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 35738356244511) (lf 8634031084182186917932) (lf 35738356244511) (lf 35738356244511)) (node (lf 105785658228184424395685918) (lf 1144026463994839116) (lf 105785658228184424395685918) (lf 105785658228184424395685918))) (node (node (lf 221195) (lf 3178833) (lf 909820588183765034) (lf 221195)) (node (lf 2751782921) (lf 1144042956669141003) (lf 2751782921) (lf 2751782921)) (node (lf 44535120453701) (lf 1008905279289163828) (lf 44535120453701) (lf 44535120453701)) (node (lf 1108016365720846502) (lf 1103469879031496716) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 11879456905) (lf 9060515851) (lf 11879456905) (lf 11879456905)) (node (lf 3288719399) (lf 1008892084880998428) (lf 3288719399) (lf 3288719399)) (node (lf 7449731147) (lf 8486367067296275890234) (lf 7449731147) (lf 7449731147)) (node (lf 110621361578709332567638062) (lf 6051225685288554807304) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 102815008792731) (lf 819754097556504628) (lf 102815008792731) (lf 102815008792731)) (node (lf 134152566751396) (lf 7822338313941447966760) (lf 134152566751396) (lf 134152566751396)) (node (lf 48934106488855) (lf 1053947873974894656) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023543) (lf 7453178237092054122508) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1204359) (lf 3195179) (lf 6272613645666841002010) (lf 1204359)) (node (lf 8338730055520019054755) (lf 112159246712908) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1581216) (lf 819754093060210740) (lf 1581216) (lf 1581216)) (node (lf 140202699579599) (lf 1080980466855444564) (lf 140202699579599) (lf 140202699579599))) (node (node (lf 112710479093893) (lf 3375457) (lf 972885277557686334) (lf 112710479093893)) (node (lf 92919873962120) (lf 7527046286976412385308) (lf 92919873962120) (lf 92919873962120)) (node (lf 5973352521) (lf 7084387493895012302902) (lf 5973352521) (lf 5973352521)) (node (lf 7584129097) (lf 1103489670777962516) (lf 7584129097) (lf 7584129097))) (node (node (lf 7748434236364146507923) (lf 85768618082315) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35737416605713) (lf 954848890963263516) (lf 35737416605713) (lf 35737416605713)) (node (lf 62127843418185) (lf 8634031091878768312378) (lf 62127843418185) (lf 62127843418185)) (node (lf 9372026984762366017742) (lf 7453232278088559411208) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10478020865789331144716) (lf 1053941277911760948) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1107986125593821334) (lf 1053934679835361320) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 9076798002144061571270) (lf 1053958868151468104) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1144050110474928310) (lf 7969759128750899150860) (lf 1144050110474928310) (lf 1144050110474928310)))) (node (node (node (lf 4630618117) (lf 3522869) (lf 7674638256163890004000) (lf 4630618117)) (node (lf 99517413499013) (lf 1053965467167572064) (lf 99517413499013) (lf 99517413499013)) (node (lf 8338874188302428700867) (lf 837768494790950964) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123709958062240) (lf 1035951067651424352) (lf 123709958062240) (lf 123709958062240))) (node (node (lf 81605370723245044590002182) (lf 3457387) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 129205167038635) (lf 8633886960198017777692) (lf 129205167038635) (lf 129205167038635)) (node (lf 15772278987) (lf 100062269603894) (lf 15772278987) (lf 15772278987)) (node (lf 13355992209000575352874) (lf 972865488697360416) (lf 13355992209000575352874) (lf 13355992209000575352874))) (node (node (lf 954862087519248530) (lf 92365687947275) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 106114751766673) (lf 6641602578033813061672) (lf 106114751766673) (lf 106114751766673)) (node (lf 1080987069898670224) (lf 9371999934020294885434) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 132507124990160) (lf 7453367386077380771848) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 2080595991) (lf 1008906381149601846) (lf 2080595991) (lf 2080595991)) (node (lf 8120606761) (lf 8486322023603420708908) (lf 8120606761) (lf 8120606761)) (node (lf 8120901719) (lf 126450683117640) (lf 8120901719) (lf 8120901719)) (node (lf 140204243271902) (lf 5903633724897170210836) (lf 140204243271902) (lf 140204243271902)))) (node (node (node (lf 581639) (lf 3162439) (lf 7969759141945038684196) (lf 581639)) (node (lf 127005875298467) (lf 139647037456484) (lf 127005875298467) (lf 127005875298467)) (node (lf 1630279) (lf 98962757976116) (lf 1630279) (lf 1630279)) (node (lf 13134604253569890156580) (lf 1144040757646000230) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 1187857) (lf 3187075) (lf 1187857) (lf 1187857)) (node (lf 11068316686594672508940) (lf 8855274910680699322396) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 112713566560397) (lf 8486511180285328752694) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906726061) (lf 7969624018563054534664) (lf 15906726061) (lf 15906726061))) (node (node (lf 270359) (lf 864785695783780396) (lf 270359) (lf 270359)) (node (lf 12550840499) (lf 9371765736944066543656) (lf 12550840499) (lf 12550840499)) (node (lf 48933972254741) (lf 954868680830386240) (lf 48933972254741) (lf 48933972254741)) (node (lf 2007251) (lf 7305577262904345001996) (lf 2007251) (lf 2007251))) (node (node (lf 6509830173) (lf 105562444988480) (lf 6509830173) (lf 6509830173)) (node (lf 12550815914) (lf 9371810775139363586092) (lf 12550815914) (lf 12550815914)) (node (lf 15034163414) (lf 8634031101774372962380) (lf 15034163414) (lf 15034163414)) (node (lf 3227913) (lf 7969759133148945661972) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 155659) (lf 3490077) (lf 7969759134248457289750) (lf 155659)) (node (lf 2617548835) (lf 128649974579211) (lf 2617548835) (lf 2617548835)) (node (lf 69823216705591) (lf 1035922479141126188) (lf 69823216705591) (lf 69823216705591)) (node (lf 17114603743) (lf 1008922871475208276) (lf 17114603743) (lf 17114603743))) (node (node (lf 1269899) (lf 3342673) (lf 7674728333653995716650) (lf 1269899)) (node (lf 2751766537) (lf 139647305891960) (lf 2751766537) (lf 2751766537)) (node (lf 48933703852103) (lf 1008905280631341108) (lf 48933703852103) (lf 48933703852103)) (node (lf 9076870067985174806694) (lf 134699570151436) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 14027202705) (lf 810733698323546123) (lf 14027202705) (lf 14027202705)) (node (lf 4228243499) (lf 1080949679992668188) (lf 4228243499) (lf 4228243499)) (node (lf 14027448523) (lf 9371810782835944980538) (lf 14027448523) (lf 14027448523)) (node (lf 140203907735787) (lf 720650711330979848) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 12550643867) (lf 864790088797028363) (lf 12550643867) (lf 12550643867)) (node (lf 1499191) (lf 8634031081983163662376) (lf 1499191) (lf 1499191)) (node (lf 103367511432038939215151126) (lf 963882476215304264) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8523800679) (lf 7453205258689818394636) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 1335435) (lf 3457325) (lf 7453232287984164061210) (lf 1335435)) (node (lf 55528357437477) (lf 1008922871206674443) (lf 55528357437477) (lf 55528357437477)) (node (lf 4765294659) (lf 8486322028001467220020) (lf 4765294659) (lf 4765294659)) (node (lf 53332690018385) (lf 1008923972329013334) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 7526974222789667537028) (lf 3514795) (lf 1071965570347876414) (lf 7526974222789667537028)) (node (lf 32438747504683) (lf 8633850931400998748188) (lf 32438747504683) (lf 32438747504683)) (node (lf 1663051) (lf 8633913996089433210934) (lf 1663051) (lf 1663051)) (node (lf 6778593321) (lf 1103500665894404116) (lf 6778593321) (lf 6778593321))) (node (node (lf 3556941829) (lf 1080949679992307723) (lf 3556941829) (lf 3556941829)) (node (lf 91882494582086001678942224) (lf 8634085118581622439964) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 101553901283135817486237712) (lf 1008908577824047162) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 9372026984762097385646) (lf 7305676339897124077576) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 86322065875085) (lf 1080962874132037643) (lf 86322065875085) (lf 86322065875085)) (node (lf 3691421737) (lf 810742495758942252) (lf 3691421737) (lf 3691421737)) (node (lf 9076798002144061472918) (lf 1008923970718318664) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1007723) (lf 7453277316283856453644) (lf 1007723) (lf 1007723)))) (node (node (node (lf 11074084997) (lf 3473723) (lf 891800691847708704) (lf 11074084997)) (node (lf 810742502000967812) (lf 126452897726564) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 55531042054213) (lf 7896071253637961613364) (lf 55531042054213) (lf 55531042054213)) (node (lf 1859683) (lf 1053968763756265572) (lf 1859683) (lf 1859683))) (node (node (lf 1433745) (lf 3244399) (lf 1433745) (lf 1433745)) (node (lf 8633913991695816810634) (lf 7084369465202851627036) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 44535388921925) (lf 100063611781174) (lf 44535388921925) (lf 44535388921925)) (node (lf 131407546245291) (lf 1103500667370799146) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 1237015) (lf 1053934681110429736) (lf 1237015) (lf 1237015)) (node (lf 132504104607913) (lf 6715425583125804515368) (lf 132504104607913) (lf 132504104607913)) (node (lf 5704933443) (lf 954868679756546112) (lf 5704933443) (lf 5704933443)) (node (lf 132506990543024) (lf 7969885227341442498568) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 6375596055) (lf 1035927979182309430) (lf 6375596055) (lf 6375596055)) (node (lf 991297) (lf 7084387488397454164012) (lf 991297) (lf 991297)) (node (lf 66526426865737) (lf 139646433263688) (lf 66526426865737) (lf 66526426865737)) (node (lf 140204243271902) (lf 7969669061156398088212) (lf 140204243271902) (lf 140204243271902)))) (node (node (node (lf 1630343) (lf 3293511) (lf 891802890870964260) (lf 1630343)) (node (lf 8486322024707362447494) (lf 1080990363466727526) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 98531217821732469624815622) (lf 98964100153396) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449927719) (lf 134700107522068) (lf 7449927719) (lf 7449927719))) (node (node (lf 5435957261) (lf 3416479) (lf 5435957261) (lf 5435957261)) (node (lf 97318390292621) (lf 7527136358968959959068) (lf 97318390292621) (lf 97318390292621)) (node (lf 1062963875027697860) (lf 1080963973644058678) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1080994218401956012) (lf 7231790284410349322248) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 729111) (lf 954857684640038923) (lf 729111) (lf 729111)) (node (lf 12282388643) (lf 864783492264230952) (lf 12282388643) (lf 12282388643)) (node (lf 12544308436063486509076) (lf 963875880085143616) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 2023603) (lf 8191020978444014092300) (lf 2023603) (lf 2023603))) (node (node (lf 6509830161) (lf 105562445217856) (lf 6509830161) (lf 6509830161)) (node (lf 102816283967642) (lf 94564711465004) (lf 102816283967642) (lf 102816283967642)) (node (lf 14161633435) (lf 1008918474770874444) (lf 14161633435) (lf 14161633435)) (node (lf 3195149) (lf 7305793440084505690132) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 548899) (lf 3309861) (lf 936831191234363414) (lf 548899)) (node (lf 11476967587) (lf 9060679752) (lf 11476967587) (lf 11476967587)) (node (lf 1581121) (lf 1144008871808630828) (lf 1581121) (lf 1581121)) (node (lf 123710025162911) (lf 1035944469373681748) (lf 123710025162911) (lf 123710025162911))) (node (node (lf 42333143932933) (lf 3473749) (lf 882802288551772208) (lf 42333143932933)) (node (lf 335881) (lf 7822176177757792567324) (lf 335881) (lf 335881)) (node (lf 48933166964745) (lf 1080962874132430900) (lf 48933166964745) (lf 48933166964745)) (node (lf 6913040425) (lf 1103512759985618956) (lf 6913040425) (lf 6913040425))) (node (node (lf 10134659219) (lf 837755296490422283) (lf 10134659219) (lf 10134659219)) (node (lf 7449600047) (lf 8486421093999130017820) (lf 7449600047) (lf 7449600047)) (node (lf 13893198023) (lf 1035930175722291258) (lf 13893198023) (lf 13893198023)) (node (lf 132507192058031) (lf 7969714090555602108424) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 6862900449933387776138) (lf 918833285130780683) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 4228309015) (lf 8486466136592473571368) (lf 4228309015) (lf 4228309015)) (node (lf 135804653084887) (lf 1053954470104891464) (lf 135804653084887) (lf 135804653084887)) (node (lf 7986798647) (lf 7453223273088327909388) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 1597603) (lf 3211569) (lf 7453250302382673575962) (lf 1597603)) (node (lf 88255274378863047984037892) (lf 1053958868151468043) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13624713411) (lf 9371765743541136310324) (lf 13624713411) (lf 13624713411)) (node (lf 1585320401457315920) (lf 1035945570093285462) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 139275) (lf 3506533) (lf 1071975465952673854) (lf 139275)) (node (lf 58827831861283) (lf 7084360458003596869660) (lf 58827831861283) (lf 58827831861283)) (node (lf 113813212455107) (lf 8486367065097252634678) (lf 113813212455107) (lf 113813212455107)) (node (lf 8120770601) (lf 1103512760522489876) (lf 8120770601) (lf 8120770601))) (node (node (lf 117108525670547) (lf 774711497837576203) (lf 117108525670547) (lf 117108525670547)) (node (lf 106114751783085) (lf 1080949679992897564) (lf 106114751783085) (lf 106114751783085)) (node (lf 132506252353741) (lf 1053944574500438074) (lf 132506252353741) (lf 132506252353741)) (node (lf 7584210993) (lf 7453277314084833198088) (lf 7584210993) (lf 7584210993))) (node (node (lf 87971467575436) (lf 1144013270459334708) (lf 87971467575436) (lf 87971467575436)) (node (lf 8120705079) (lf 8633886968994110799916) (lf 8120705079) (lf 8120705079)) (node (lf 48934106603593) (lf 1080981565829988424) (lf 48934106603593) (lf 48934106603593)) (node (lf 2007277) (lf 936825693676224524) (lf 2007277) (lf 2007277)))) (node (node (node (lf 13221601413) (lf 3277119) (lf 7969876233336327274528) (lf 13221601413)) (node (lf 88859811120682653817520134) (lf 128652189450340) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 117111747289283) (lf 8633941016587685855284) (lf 117111747289283) (lf 117111747289283)) (node (lf 15772475619) (lf 1080992560946430052) (lf 15772475619) (lf 15772475619))) (node (node (lf 1695883) (lf 3342703) (lf 1695883) (lf 1695883)) (node (lf 26941055131685) (lf 8486322014807327686684) (lf 26941055131685) (lf 26941055131685)) (node (lf 1495239061920104516) (lf 8486421108292781178934) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 131407411765419) (lf 1103503968992739416) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 118209782210711) (lf 1080956278874701864) (lf 118209782210711) (lf 118209782210711)) (node (lf 8855234388183685070992) (lf 810740298614734888) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14295916739) (lf 1035933474257174592) (lf 14295916739) (lf 14295916739)) (node (lf 1007699) (lf 5682263784414951669772) (lf 1007699) (lf 1007699))) (node (node (lf 14966595743) (lf 100064887242806) (lf 14966595743) (lf 14966595743)) (node (lf 34638576115755) (lf 9371783753541599313964) (lf 34638576115755) (lf 34638576115755)) (node (lf 6510288969) (lf 1144040757645852744) (lf 6510288969) (lf 6510288969)) (node (lf 3293443) (lf 720657308400746516) (lf 3293443) (lf 3293443)))) (node (node (node (lf 92918464454789) (lf 3244363) (lf 972868784883220518) (lf 92918464454789)) (node (lf 2751782949) (lf 126453166309478) (lf 2751782949) (lf 2751782949)) (node (lf 127007486173379) (lf 918833288083767348) (lf 127007486173379) (lf 127007486173379)) (node (lf 131407143526599) (lf 1103463281693196296) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 3288604689) (lf 3539325) (lf 3288604689) (lf 3288604689)) (node (lf 130303739076749) (lf 864776897073512476) (lf 130303739076749) (lf 130303739076749)) (node (lf 1062963875027648652) (lf 9371981917422762115126) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 62129856929871) (lf 8781316786604770230280) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 729109) (lf 1035922479140667399) (lf 729109) (lf 729109)) (node (lf 6863008549520194945170) (lf 864783495485456424) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1098997070630109380) (lf 8634085138372831739968) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 1108019663920054450) (lf 7231799293808627335180) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 123708011454623) (lf 1080969471201902599) (lf 123708011454623) (lf 123708011454623)) (node (lf 4094124061) (lf 94566053642284) (lf 4094124061) (lf 4094124061)) (node (lf 14094516378) (lf 112158239916108) (lf 14094516378) (lf 14094516378)) (node (lf 3244303) (lf 7674755343157132083220) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1204357) (lf 3260711) (lf 7674728322658879438870) (lf 1204357)) (node (lf 12013854883) (lf 112159514984524) (lf 12013854883) (lf 12013854883)) (node (lf 4362477601) (lf 9371999926323713490988) (lf 4362477601) (lf 4362477601)) (node (lf 17114587351) (lf 1144030862041186388) (lf 17114587351) (lf 17114587351))) (node (node (lf 86321394720901) (lf 3424599) (lf 7674728336952530599984) (lf 86321394720901)) (node (lf 97318121808009) (lf 6715389547731715719196) (lf 97318121808009) (lf 97318121808009)) (node (lf 44535120437257) (lf 1053941276905127988) (lf 44535120437257) (lf 44535120437257)) (node (lf 8121016393) (lf 1103472078591655956) (lf 8121016393) (lf 8121016393))) (node (node (lf 10403111059) (lf 954848891969896476) (lf 10403111059) (lf 10403111059)) (node (lf 11745452199) (lf 954848889621086236) (lf 11745452199) (lf 11745452199)) (node (lf 16040714439) (lf 1144016568389795898) (lf 16040714439) (lf 16040714439)) (node (lf 131407411994831) (lf 7453223270889304653832) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 15944730714125) (lf 98965107015732) (lf 15944730714125) (lf 15944730714125)) (node (lf 135801968320663) (lf 1080956277062664232) (lf 135801968320663) (lf 135801968320663)) (node (lf 122609976631495) (lf 963886874261880904) (lf 122609976631495) (lf 122609976631495)) (node (lf 17114783927) (lf 7231889365801174908940) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 1409359877) (lf 3326257) (lf 6272631663363885400096) (lf 1409359877)) (node (lf 99517413499043) (lf 117656804851798) (lf 99517413499043) (lf 99517413499043)) (node (lf 14161600707) (lf 8264979113515059462196) (lf 14161600707) (lf 14161600707)) (node (lf 123710025179297) (lf 1080987063388242016) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 253963) (lf 3342697) (lf 8191291225207982391364) (lf 253963)) (node (lf 96218878664867) (lf 7896017197248293535772) (lf 96218878664867) (lf 96218878664867)) (node (lf 129206375243971) (lf 918834384642572342) (lf 129206375243971) (lf 129206375243971)) (node (lf 1925227) (lf 972859990736568342) (lf 1925227) (lf 1925227))) (node (node (lf 117110136348821) (lf 819747500486737960) (lf 117110136348821) (lf 117110136348821)) (node (lf 132504104607919) (lf 1053928082765594652) (lf 132504104607919) (lf 132504104607919)) (node (lf 1080987069898670284) (lf 1035930176930496570) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 132507192107217) (lf 936823494652968968) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 2214846491) (lf 100064886849590) (lf 2214846491) (lf 2214846491)) (node (lf 4362510377) (lf 819749695013699628) (lf 4362510377) (lf 4362510377)) (node (lf 66526963769431) (lf 1053965465221333064) (lf 66526963769431) (lf 66526963769431)) (node (lf 14093884496544902529118) (lf 7453376395475658784780) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1105927) (lf 3522881) (lf 8781587015776552484896) (lf 1105927)) (node (lf 127004935774371) (lf 8053882887) (lf 127004935774371) (lf 127004935774371)) (node (lf 112163408068740) (lf 918833285130944564) (lf 112163408068740) (lf 112163408068740)) (node (lf 15772442787) (lf 1144046255204073572) (lf 15772442787) (lf 15772442787))) (node (node (lf 1433759) (lf 3424627) (lf 1433759) (lf 1433759)) (node (lf 33538124898317) (lf 7822257242551085383708) (lf 33538124898317) (lf 33538124898317)) (node (lf 114912724082885) (lf 954863183272247350) (lf 114912724082885) (lf 114912724082885)) (node (lf 1062978719843958954) (lf 630578718783406088) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 963870386419851398) (lf 819749699509993516) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 3691421747) (lf 819747495990444072) (lf 3691421747) (lf 3691421747)) (node (lf 14430134419) (lf 1144019866924679232) (lf 14430134419) (lf 14430134419)) (node (lf 679987) (lf 6272559594774731063308) (lf 679987) (lf 679987))) (node (node (lf 999887088878043286) (lf 102261292744715) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 94905178124558541550665754) (lf 864785693166534700) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 123159866687700) (lf 131949449314376) (lf 123159866687700) (lf 123159866687700)) (node (lf 3482023) (lf 7453223277486374420500) (lf 3482023) (lf 3482023)))) (node (node (node (lf 92368171745412) (lf 3440973) (lf 792726997066711082) (lf 92368171745412)) (node (lf 26940786663433) (lf 128651921129578) (lf 26940786663433) (lf 26940786663433)) (node (lf 1035941177349128326) (lf 954862085102796852) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 135805726941351) (lf 666609718919331852) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 10805715085) (lf 3441023) (lf 10805715085) (lf 10805715085)) (node (lf 1062944631225090188) (lf 9371810766343270563868) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 6376005711) (lf 864793387868880954) (lf 6376005711) (lf 6376005711)) (node (lf 69826438324303) (lf 7231799291609604079624) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 729097) (lf 94567329103916) (lf 729097) (lf 729097)) (node (lf 4094074901) (lf 1035920280117641256) (lf 4094074901) (lf 4094074901)) (node (lf 1098997070629994644) (lf 105561170149440) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 958549) (lf 6125012663782550487052) (lf 958549) (lf 958549))) (node (node (lf 123708011454609) (lf 112155286896651) (lf 123708011454609) (lf 123708011454609)) (node (lf 4094074925) (lf 918828890037256236) (lf 4094074925) (lf 4094074925)) (node (lf 53332690001951) (lf 9371981929517390020684) (lf 53332690001951) (lf 53332690001951)) (node (lf 3227927) (lf 720658407912374294) (lf 3227927) (lf 3227927)))))) (node (node (node (node (node (lf 286725) (lf 3277083) (lf 7305658333195195957270) (lf 286725)) (node (lf 1008911880453079184) (lf 126452897726536) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 69823350956091) (lf 954857687056285740) (lf 69823350956091) (lf 69823350956091)) (node (lf 12913288357382309134366) (lf 8265105231896812109908) (lf 12913288357382309134366) (lf 12913288357382309134366))) (node (node (lf 352267) (lf 3211601) (lf 972870983906476074) (lf 352267)) (node (lf 26940786647049) (lf 131950456012912) (lf 26940786647049) (lf 26940786647049)) (node (lf 48933166964805) (lf 8486511179185817124916) (lf 48933166964805) (lf 48933166964805)) (node (lf 1071983720075411622) (lf 720652914447876108) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 14026940553) (lf 128651921014795) (lf 14026940553) (lf 14026940553)) (node (lf 4228259887) (lf 85768618442780) (lf 4228259887) (lf 4228259887)) (node (lf 6375989319) (lf 8633941019886220738618) (lf 6375989319) (lf 6375989319)) (node (lf 110621361578709332299202606) (lf 6272586614173472079880) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 10671595675) (lf 837768490630152203) (lf 10671595675) (lf 10671595675)) (node (lf 134152566751380) (lf 918826689671823400) (lf 134152566751380) (lf 134152566751380)) (node (lf 52232641470535) (lf 9371999937318829768768) (lf 52232641470535) (lf 52232641470535)) (node (lf 8523817079) (lf 8781343810401557757964) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 1335431) (lf 3244331) (lf 720660606935629850) (lf 1335431)) (node (lf 1351717) (lf 112158239719435) (lf 1351717) (lf 1351717)) (node (lf 12953452704) (lf 7822239241346715402292) (lf 12953452704) (lf 12953452704)) (node (lf 140202699579551) (lf 1144030862041350228) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 112711552835717) (lf 3408225) (lf 1071964470836232254) (lf 112711552835717)) (node (lf 96768366002312) (lf 7822194192156302082076) (lf 96768366002312) (lf 96768366002312)) (node (lf 48933703852041) (lf 837769591081353270) (lf 48933703852041) (lf 48933703852041)) (node (lf 7584129065) (lf 1103490770289606676) (lf 7584129065) (lf 7584129065))) (node (node (lf 1220629) (lf 1053928083772227612) (lf 1220629) (lf 1220629)) (node (lf 62126769446957) (lf 8634040082585348653084) (lf 62126769446957) (lf 62126769446957)) (node (lf 62128917192781) (lf 8855392020763685584954) (lf 62128917192781) (lf 62128917192781)) (node (lf 9372026984762366017710) (lf 7969741112153366380552) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 10478020867438799912972) (lf 1053941275965161483) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 135252212498582) (lf 1080956277599633448) (lf 135252212498582) (lf 135252212498582)) (node (lf 8191327264458147414166) (lf 1080980466318344264) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 991351) (lf 8191120057635816423436) (lf 991351) (lf 991351)))) (node (node (node (lf 4630814725) (lf 3359035) (lf 7969786161343779700768) (lf 4630814725)) (node (lf 810742502202319010) (lf 1053965465221333003) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 1613893) (lf 864790089333997620) (lf 1613893) (lf 1613893)) (node (lf 123709957996704) (lf 1053965466160939104) (lf 123709957996704) (lf 123709957996704))) (node (node (lf 1187979) (lf 3506539) (lf 1187979) (lf 1187979)) (node (lf 129205167022243) (lf 810733702887145500) (lf 129205167022243) (lf 129205167022243)) (node (lf 15772246211) (lf 1035927976699035702) (lf 15772246211) (lf 15772246211)) (node (lf 13355992207350703931434) (lf 1103512761327796256) (lf 13355992207350703931434) (lf 13355992207350703931434))) (node (node (lf 954862087049461892) (lf 92368305684520) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 132504104607917) (lf 8264916056523206393896) (lf 132504104607917) (lf 132504104607917)) (node (lf 1080987069898653840) (lf 1080966173204283450) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 132507124990128) (lf 7674728314962298044424) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 4228112411) (lf 1008906381418037302) (lf 4228112411) (lf 4228112411)) (node (lf 991285) (lf 8633895976193365557292) (lf 991285) (lf 991285)) (node (lf 53332287332425) (lf 128649974808648) (lf 53332287332425) (lf 53332287332425)) (node (lf 17114775790) (lf 675621312126959636) (lf 17114775790) (lf 17114775790)))) (node (node (node (lf 1122439) (lf 3211591) (lf 8191120070829955956772) (lf 1122439)) (node (lf 6715398561535624495238) (lf 139646433263627) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 56630687899719) (lf 1035926877187407924) (lf 56630687899719) (lf 56630687899719)) (node (lf 1892455) (lf 1080992561483350122) (lf 1892455) (lf 1892455))) (node (node (lf 1140957193) (lf 3219847) (lf 1140957193) (lf 1140957193)) (node (lf 11068316684945203691532) (lf 837755300651417628) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 130305886871693) (lf 8634085132875273601078) (lf 130305886871693) (lf 130305886871693)) (node (lf 16175177933) (lf 5534689829625983565832) (lf 16175177933) (lf 16175177933))) (node (node (lf 5972959255) (lf 94562832187403) (lf 5972959255) (lf 5972959255)) (node (lf 12148170915) (lf 7084387486198430908456) (lf 12148170915) (lf 12148170915)) (node (lf 12544308436063486623812) (lf 8634031095177303195712) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2007219) (lf 7453151215494289850380) (lf 2007219) (lf 2007219))) (node (node (lf 53328528777233) (lf 1008911876090232839) (lf 53328528777233) (lf 53328528777233)) (node (lf 12550815898) (lf 918828887084433452) (lf 12550815898) (lf 12550815898)) (node (lf 15034163412) (lf 8855392030659290234956) (lf 15034163412) (lf 15034163412)) (node (lf 3293449) (lf 7969786154746709934100) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 286731) (lf 3522845) (lf 792716001950433302) (lf 286731)) (node (lf 2885984291) (lf 128652189450312) (lf 2885984291) (lf 2885984291)) (node (lf 96111964126363120197550110) (lf 1053936877919043628) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15101321375) (lf 8634085149367948017748) (lf 15101321375) (lf 15101321375))) (node (node (lf 1400971) (lf 3375445) (lf 7969876238833885413418) (lf 1400971)) (node (lf 3288670217) (lf 6715371533333206204444) (lf 3288670217) (lf 3288670217)) (node (lf 5436416071) (lf 9371954894725486215220) (lf 5436416071) (lf 5436416071)) (node (lf 7584145509) (lf 909804098797781004) (lf 7584145509) (lf 7584145509))) (node (node (lf 1204243) (lf 810733704162213916) (lf 1204243) (lf 1204243)) (node (lf 7449468971) (lf 85769960620060) (lf 7449468971) (lf 7449468971)) (node (lf 14027448519) (lf 918836583665827898) (lf 14027448519) (lf 14027448519)) (node (lf 132507192090799) (lf 7231844327605877866504) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10671579283) (lf 864790093830291508) (lf 10671579283) (lf 10671579283)) (node (lf 4228309043) (lf 954855488033030184) (lf 4228309043) (lf 4228309043)) (node (lf 119311441748167) (lf 1008918473160097864) (lf 119311441748167) (lf 119311441748167)) (node (lf 8523800663) (lf 7969714092754625363980) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 1597579) (lf 3506477) (lf 6494019610548032061466) (lf 1597579)) (node (lf 55528894308389) (lf 116557293060180) (lf 55528894308389) (lf 55528894308389)) (node (lf 5033730115) (lf 8633895980591412068404) (lf 5033730115) (lf 5033730115)) (node (lf 53332690018337) (lf 1053959967663226966) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 7527046280383705464964) (lf 3375461) (lf 972888576092618814) (lf 7527046280383705464964)) (node (lf 58827026571307) (lf 774704905868115996) (lf 58827026571307) (lf 58827026571307)) (node (lf 12175202411205714526218) (lf 837769594302578742) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 8121098313) (lf 972858891627593748) (lf 8121098313) (lf 8121098313))) (node (node (lf 5704687637) (lf 85770967646236) (lf 5704687637) (lf 5704687637)) (node (lf 91882494649641645491159056) (lf 1008892086491807772) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 101553901350691461298487312) (lf 8634085135074296856634) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 9372022478413690945710) (lf 7453250292487068925960) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 88521223348365) (lf 98965107179572) (lf 88521223348365) (lf 88521223348365)) (node (lf 450613) (lf 7527082324569524437036) (lf 450613) (lf 450613)) (node (lf 9076798001593970114710) (lf 117654455763016) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1007675) (lf 7969786150348663422988) (lf 1007675) (lf 1007675)))) (node (node (node (lf 13221568645) (lf 3506491) (lf 936836688792502304) (lf 13221568645)) (node (lf 810742502202318980) (lf 126450683117579) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 55531042086981) (lf 8265006135112823734324) (lf 55531042086981) (lf 55531042086981)) (node (lf 6913040483) (lf 1080990361923141732) (lf 6913040483) (lf 6913040483))) (node (node (lf 1695889) (lf 3260783) (lf 1695889) (lf 1695889)) (node (lf 8633913990596238000266) (lf 819740898920677404) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 44535388921869) (lf 1144014369366540342) (lf 44535388921869) (lf 44535388921869)) (node (lf 130307900137643) (lf 134703328297022) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 5838921751) (lf 1080956277062172679) (lf 5838921751) (lf 5838921751)) (node (lf 132503030800529) (lf 6862999535715749363752) (lf 132503030800529) (lf 132503030800529)) (node (lf 5704933395) (lf 963875879145504832) (lf 5704933395) (lf 5704933395)) (node (lf 1007735) (lf 7674755336560062316552) (lf 1007735) (lf 1007735))) (node (node (lf 6375858207) (lf 1080963975187660854) (lf 6375858207) (lf 6375858207)) (node (lf 991273) (lf 837764093523214380) (lf 991273) (lf 991273)) (node (lf 5973385289) (lf 1053968763756265544) (lf 5973385289) (lf 5973385289)) (node (lf 3187075) (lf 6272586620770541846548) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1122313) (lf 3342663) (lf 909817289648881700) (lf 1122313)) (node (lf 8486322024707295297670) (lf 1080990363735162982) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 98531217821735768226848774) (lf 7822338320538517733428) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 7986798663) (lf 134703328747588) (lf 7986798663) (lf 7986798663))) (node (node (lf 2214731785) (lf 3441021) (lf 2214731785) (lf 2214731785)) (node (lf 95119232770189) (lf 7822284264148849655836) (lf 95119232770189) (lf 95119232770189)) (node (lf 936861435992506508) (lf 100063612010550) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1957999) (lf 7305577260705321746440) (lf 1957999) (lf 1957999))) (node (node (lf 2214764553) (lf 1008900880973791243) (lf 2214764553) (lf 2214764553)) (node (lf 12282388627) (lf 8265006128515753967656) (lf 12282388627) (lf 12282388627)) (node (lf 119311307530389) (lf 8634040102376557953088) (lf 119311307530389) (lf 119311307530389)) (node (lf 1859795) (lf 8781316788803793485836) (lf 1859795) (lf 1859795))) (node (node (lf 6510092321) (lf 1035933476740448320) (lf 6510092321) (lf 6510092321)) (node (lf 4362575931) (lf 1035922479140896812) (lf 4362575931) (lf 4362575931)) (node (lf 14899888330) (lf 1035940071327170636) (lf 14899888330) (lf 14899888330)) (node (lf 3244301) (lf 7674728321559367811092) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162407) (lf 972859988790198294) (lf 77978150488493595035746308)) (node (lf 12013838499) (lf 8053653515) (lf 12013838499) (lf 12013838499)) (node (lf 4362592305) (lf 1035922480349102124) (lf 4362592305) (lf 4362592305)) (node (lf 140202833862863) (lf 1053958868151599188) (lf 140202833862863) (lf 140202833862863))) (node (node (lf 42334217805837) (lf 3490133) (lf 891809487940730928) (lf 42334217805837)) (node (lf 97318121824421) (lf 8264898035527627112476) (lf 97318121824421) (lf 97318121824421)) (node (lf 4899528713) (lf 98964100382772) (lf 4899528713) (lf 4899528713)) (node (lf 8121098343) (lf 1103464382010146836) (lf 8121098343) (lf 8121098343))) (node (node (lf 10403094675) (lf 864776899422322716) (lf 10403094675) (lf 10403094675)) (node (lf 11879702699) (lf 8633995046589074866204) (lf 11879702699) (lf 11879702699)) (node (lf 14966972619) (lf 1053944574500208698) (lf 14966972619) (lf 14966972619)) (node (lf 140203907735759) (lf 6125057697579801018376) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1286173) (lf 954862086109429812) (lf 1286173) (lf 1286173)) (node (lf 3691307031) (lf 963862687287787560) (lf 3691307031) (lf 3691307031)) (node (lf 122610110881943) (lf 1080976068271767624) (lf 122610110881943) (lf 122610110881943)) (node (lf 7986667575) (lf 7969732107153134878732) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 7158066364012550996100) (lf 3244337) (lf 7674611231267590848538) (lf 7158066364012550996100)) (node (lf 88255274414891845003001860) (lf 116556286296071) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14161584323) (lf 7084387492795500675124) (lf 14161584323) (lf 14161584323)) (node (lf 1585320401457315872) (lf 1053959968602800214) (lf 1585320401457315872) (lf 1585320401457315872))) (node (node (lf 253969) (lf 3178857) (lf 7674737355146901635140) (lf 253969)) (node (lf 90067113590792198824411146) (lf 810733699665920028) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 13893214411) (lf 8633941017687197483062) (lf 13893214411) (lf 13893214411)) (node (lf 13282160192310947151912) (lf 720658411603361814) (lf 13282160192310947151912) (lf 13282160192310947151912))) (node (node (lf 117110136283283) (lf 774711504212951080) (lf 117110136283283) (lf 117110136283283)) (node (lf 132503030849709) (lf 85769960849436) (lf 132503030849709) (lf 132503030849709)) (node (lf 123709085556881) (lf 1080966172667314234) (lf 123709085556881) (lf 123709085556881)) (node (lf 62129856716849) (lf 882780298319216648) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 86321998758028) (lf 837769595577647158) (lf 86321998758028) (lf 86321998758028)) (node (lf 450601) (lf 810742498980167724) (lf 450601) (lf 450601)) (node (lf 66526426882133) (lf 117655797940296) (lf 66526426882133) (lf 66526426882133)) (node (lf 1999084) (lf 7453367388276404027404) (lf 1999084) (lf 1999084)))) (node (node (node (lf 11074183301) (lf 3309887) (lf 8191237162221244547104) (lf 11074183301)) (node (lf 88859811120685952419553286) (lf 131950455947364) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 117111747289221) (lf 8855301945472603127860) (lf 117111747289221) (lf 117111747289221)) (node (lf 15504007363) (lf 128650914381924) (lf 15504007363) (lf 15504007363))) (node (node (lf 1302663) (lf 3457393) (lf 1302663) (lf 1302663)) (node (lf 26941055131661) (lf 819740902141902876) (lf 26941055131661) (lf 26941055131661)) (node (lf 1495239061920104460) (lf 918834387595395126) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 1071986469458690250) (lf 5460866824533992112136) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 819742003734659206) (lf 92368037412904) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 8855301943827497320592) (lf 8855247895680004816936) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 14295916691) (lf 1053947873035092032) (lf 14295916691) (lf 14295916691)) (node (lf 1007667) (lf 5903624713299868942348) (lf 1007667) (lf 1007667))) (node (node (lf 10671579287) (lf 1144014370239397942) (lf 10671579287) (lf 10671579287)) (node (lf 34638576115739) (lf 864785691287486508) (lf 34638576115739) (lf 34638576115739)) (node (lf 8120967257) (lf 1080992560946430024) (lf 8120967257) (lf 8120967257)) (node (lf 3318163) (lf 7674566191972782178324) (lf 3318163) (lf 3318163)))) (node (node (node (lf 756683911430455428) (lf 3260747) (lf 7674728331454972461094) (lf 756683911430455428)) (node (lf 22542605918217) (lf 1080992562489983082) (lf 22542605918217) (lf 22542605918217)) (node (lf 127008023044291) (lf 8265096207105371308084) (lf 127008023044291) (lf 127008023044291)) (node (lf 131407143526567) (lf 1103469878763061256) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 5436088337) (lf 3359103) (lf 5436088337) (lf 5436088337)) (node (lf 792728653582860428) (lf 8633941003393546321948) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1695823) (lf 1053942376416755766) (lf 1695823) (lf 1695823)) (node (lf 69826572574823) (lf 5903633718300100444168) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 270345) (lf 1053936877918584843) (lf 270345) (lf 270345)) (node (lf 1482805) (lf 918826688061177896) (lf 1482805) (lf 1482805)) (node (lf 1098997070630109332) (lf 1008911877701107776) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 2007157) (lf 7453160222693544607756) (lf 2007157) (lf 2007157))) (node (node (lf 106113677893777) (lf 105562176946240) (lf 106113677893777) (lf 106113677893777)) (node (lf 4362575925) (lf 1144008871808401452) (lf 4362575925) (lf 4362575925)) (node (lf 122059885199514) (lf 1144026463994675276) (lf 122059885199514) (lf 122059885199514)) (node (lf 3260687) (lf 7969930269934786052116) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 1335429) (lf 3309863) (lf 7969876227838769135638) (lf 1335429)) (node (lf 15235080355) (lf 1053954470104891403) (lf 15235080355) (lf 15235080355)) (node (lf 11806208975238779502624) (lf 1080958476622889004) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 14967038111) (lf 1035944470581657684) (lf 14967038111) (lf 14967038111))) (node (node (lf 95118293082253) (lf 3490135) (lf 891820483057057854) (lf 95118293082253)) (node (lf 792726454291169416) (lf 6862963500321660567580) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 5973286981) (lf 9371999930721760002100) (lf 5973286981) (lf 5973286981)) (node (lf 8121016361) (lf 1103473178103300116) (lf 8121016361) (lf 8121016361))) (node (node (lf 12013723795) (lf 963856091224653852) (lf 12013723795) (lf 12013723795)) (node (lf 16040452267) (lf 8486457122796149047324) (lf 16040452267) (lf 16040452267)) (node (lf 16040845519) (lf 8855355991966666555450) (lf 16040845519) (lf 16040845519)) (node (lf 131407411994799) (lf 6272640657369000624136) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 18143888187405) (lf 98962757812235) (lf 18143888187405) (lf 18143888187405)) (node (lf 100617260679318) (lf 92367030616104) (lf 100617260679318) (lf 100617260679318)) (node (lf 118211661586583) (lf 1008922871206674504) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577781975) (lf 7305676342096147333132) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 2483101701) (lf 3424565) (lf 7453223284083444187168) (lf 2483101701)) (node (lf 99517413531813) (lf 123154362826848) (lf 99517413531813) (lf 99517413531813)) (node (lf 15235342531) (lf 837768493448773684) (lf 15235342531) (lf 15235342531)) (node (lf 123710025113761) (lf 123153356193888) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 385035) (lf 3359083) (lf 8191327254005001420868) (lf 385035)) (node (lf 102816082665643) (lf 8264952078723155656732) (lf 102816082665643) (lf 102816082665643)) (node (lf 15772262603) (lf 954863182198407222) (lf 15772262603) (lf 15772262603)) (node (lf 61030076604459) (lf 1103478676466827296) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 117110136283269) (lf 864783496760524840) (lf 117110136283269) (lf 117110136283269)) (node (lf 106114751766697) (lf 9371999917527620468764) (lf 106114751766697) (lf 106114751766697)) (node (lf 1008921229322190992) (lf 9371981919621785370682) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 132507192107185) (lf 972852292208803848) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 2214846487) (lf 954863185621057590) (lf 2214846487) (lf 2214846487)) (node (lf 532533) (lf 7527091331768779194412) (lf 532533) (lf 532533)) (node (lf 6510288983) (lf 1080987063388209224) (lf 6510288983) (lf 6510288983)) (node (lf 14093884496544902529086) (lf 7674755338759085572108) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 73735) (lf 3547567) (lf 7231871364596804927524) (lf 73735)) (node (lf 100617059377319) (lf 9060679780) (lf 100617059377319) (lf 100617059377319)) (node (lf 116561454579844) (lf 954862082686779444) (lf 116561454579844) (lf 116561454579844)) (node (lf 1053968771877191842) (lf 139646433427556) (lf 1053968771877191842) (lf 1053968771877191842))) (node (node (lf 1695903) (lf 3506547) (lf 1695903) (lf 1695903)) (node (lf 26941055082509) (lf 8264979100320919928860) (lf 26941055082509) (lf 26941055082509)) (node (lf 130306155323595) (lf 954863184614424630) (lf 130306155323595) (lf 130306155323595)) (node (lf 1071985919098699946) (lf 7231754255613330292744) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 7896026205551422750854) (lf 837764092583575563) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 3959857203) (lf 8264961092519480180776) (lf 3959857203) (lf 3959857203)) (node (lf 1728707) (lf 918839883811356736) (lf 1728707) (lf 1728707)) (node (lf 111830139851395718072385586) (lf 6493920523659648335884) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1318945) (lf 1053944574500093963) (lf 1318945) (lf 1318945)) (node (lf 94905178124558541550600218) (lf 8486367059599694495788) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 123159866687700) (lf 1144046255204073544) (lf 123159866687700) (lf 123159866687700)) (node (lf 3383707) (lf 8781388850795878055956) (lf 3383707) (lf 3383707)))) (node (node (node (lf 92368641532038) (lf 3457357) (lf 7969786166841337839658) (lf 92368641532038)) (node (lf 3288670247) (lf 128650914381835) (lf 3288670247) (lf 3288670247)) (node (lf 1035945575395639430) (lf 9371900851529957670964) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 131407143297191) (lf 1103464381473275916) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 11879456909) (lf 85770966892555) (lf 11879456909) (lf 11879456909)) (node (lf 1062946280693858444) (lf 918820090991411228) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 7449747535) (lf 7822284280641524072506) (lf 7449747535) (lf 7449747535)) (node (lf 69826438324271) (lf 7305586267904576503816) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1269787) (lf 1144008871808172039) (lf 1269787) (lf 1269787)) (node (lf 3557072917) (lf 1053934678895558696) (lf 3557072917) (lf 3557072917)) (node (lf 1761367) (lf 1144019866924908608) (lf 1761367) (lf 1761367)) (node (lf 958517) (lf 6272586616372495335436) (lf 958517) (lf 958517))) (node (node (lf 864779649745649808) (lf 112159514787912) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 4094074909) (lf 9371864818334892130348) (lf 4094074909) (lf 4094074909)) (node (lf 69825498701903) (lf 1053954471044661324) (lf 69825498701903) (lf 69825498701903)) (node (lf 3277079) (lf 7231844335302459260950) (lf 3277079) (lf 3277079)))))) (node (node (node (node (node (lf 548869) (lf 3375389) (lf 7969741119849947774998) (lf 548869)) (node (lf 1008911880453062800) (lf 126450682888203) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 69823350956087) (lf 8634040091381441675308) (lf 69823350956087) (lf 69823350956087)) (node (lf 15101321431) (lf 8634040113371674230868) (lf 15101321431) (lf 15101321431))) (node (node (lf 614411) (lf 3244369) (lf 1071950177185021994) (lf 614411)) (node (lf 3288670245) (lf 131950724448368) (lf 3288670245) (lf 3288670245)) (node (lf 4899528773) (lf 8634085131775761973300) (lf 4899528773) (lf 4899528773)) (node (lf 1108012517094375590) (lf 1103473177566429196) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 11879587985) (lf 774704900767711243) (lf 11879587985) (lf 11879587985)) (node (lf 7449485359) (lf 1035913683047874588) (lf 7449485359) (lf 7449485359)) (node (lf 7449731143) (lf 8855301948771138011194) (lf 7449731143) (lf 7449731143)) (node (lf 110621361574202983892762670) (lf 693629113566707720) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 102814874558611) (lf 837768496066019380) (lf 102814874558611) (lf 102814874558611)) (node (lf 1098977826827436180) (lf 918826691014000680) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 52232641372183) (lf 1080969471739166784) (lf 52232641372183) (lf 52232641372183)) (node (lf 8121147479) (lf 6272613637970259607564) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 1597575) (lf 3309867) (lf 6272631660065350516762) (lf 1597575)) (node (lf 55528894275619) (lf 112159515148364) (lf 55528894275619) (lf 55528894275619)) (node (lf 12953452704) (lf 8264961099116549947444) (lf 12953452704) (lf 12953452704)) (node (lf 9371954918370892693662) (lf 1008923970986836054) (lf 9371954918370892693662) (lf 9371954918370892693662))) (node (node (lf 112711552966797) (lf 3440993) (lf 936857579513495614) (lf 112711552966797)) (node (lf 96768365985928) (lf 774704904525938716) (lf 96768365985928) (lf 96768365985928)) (node (lf 5436416009) (lf 837769592960401462) (lf 5436416009) (lf 5436416009)) (node (lf 8121000009) (lf 1103496267847827476) (lf 8121000009) (lf 8121000009))) (node (node (lf 3557007381) (lf 1053928081825431563) (lf 3557007381) (lf 3557007381)) (node (lf 91880723694654925561987088) (lf 963856090218020892) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 62128917192777) (lf 954865383637680186) (lf 62128917192777) (lf 62128917192777)) (node (lf 8855513644349823500462) (lf 8781397851398063046664) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 88521223397525) (lf 1053941278180196404) (lf 88521223397525) (lf 88521223397525)) (node (lf 1107986125593821334) (lf 1144006672785539112) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 9076798002144061571222) (lf 116556286296136) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 991321) (lf 8781415867995595816972) (lf 991321) (lf 991321)))) (node (node (node (lf 9463472261) (lf 3391803) (lf 8781442900588476366880) (lf 9463472261)) (node (lf 774711505958748292) (lf 123154362990688) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 46734412161093) (lf 7527136372163099492404) (lf 46734412161093) (lf 46734412161093)) (node (lf 1013431976446263456) (lf 1080987063925211232) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 1187975) (lf 3539307) (lf 1187975) (lf 1187975)) (node (lf 6862972516324592599178) (lf 9371756723147742019612) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8634004080183119200394) (lf 1053942375476953142) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 131407546245347) (lf 1103500666968145956) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 7822230220957683957892) (lf 1035920282332479528) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 132503030833297) (lf 774711501595705384) (lf 132503030833297) (lf 132503030833297)) (node (lf 1728595) (lf 1144016568390189114) (lf 1728595) (lf 1728595)) (node (lf 1085498367919390896) (lf 7969876220142187741192) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 6375596059) (lf 100064618643510) (lf 6375596059) (lf 6375596059)) (node (lf 532521) (lf 819749698234925100) (lf 532521) (lf 532521)) (node (lf 66526963769429) (lf 131948912345160) (lf 66526963769429) (lf 66526963769429)) (node (lf 17114775774) (lf 7305586274501646270484) (lf 17114775774) (lf 17114775774)))) (node (node (node (lf 1237127) (lf 3227975) (lf 7453277329477995986980) (lf 1237127)) (node (lf 8486285992611741450374) (lf 139647305891940) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 98530627489893313900199942) (lf 1053941275965325364) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 6913024071) (lf 1144042956669255786) (lf 6913024071) (lf 6913024071))) (node (node (lf 2214731789) (lf 3375485) (lf 2214731789) (lf 2214731789)) (node (lf 11068316686594672459788) (lf 9371783744745506291740) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 130306155323589) (lf 1008906380142968886) (lf 130306155323589) (lf 130306155323589)) (node (lf 16175177901) (lf 5903624711100845686792) (lf 16175177901) (lf 16175177901))) (node (node (lf 188425) (lf 918828887084204043) (lf 188425) (lf 188425)) (node (lf 12148170899) (lf 8633913988392851816488) (lf 12148170899) (lf 12148170899)) (node (lf 12544308436063486623764) (lf 954868682172563520) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2023651) (lf 7674512144379207122956) (lf 2023651) (lf 2023651))) (node (node (lf 53330676293661) (lf 105562176782400) (lf 53330676293661) (lf 53330676293661)) (node (lf 12550750362) (lf 954857684640268332) (lf 12550750362) (lf 12550750362)) (node (lf 14967005339) (lf 954875279242330188) (lf 14967005339) (lf 14967005339)) (node (lf 3326217) (lf 8781442893991406600212) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 548875) (lf 3195173) (lf 7969786155846221561878) (lf 548875)) (node (lf 2886000675) (lf 131948912115723) (lf 2886000675) (lf 2886000675)) (node (lf 96114251527134608588390430) (lf 1080958476085919788) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 123710025162959) (lf 1008922872817385556) (lf 123710025162959) (lf 123710025162959))) (node (node (lf 1663115) (lf 3391829) (lf 7674755355251759988778) (lf 1663115)) (node (lf 401449) (lf 7084306414808068325404) (lf 401449) (lf 401449)) (node (lf 44535120453641) (lf 1035926877187637300) (lf 44535120453641) (lf 44535120453641)) (node (lf 8121016421) (lf 1103496267310956556) (lf 8121016421) (lf 8121016421))) (node (node (lf 1543675923) (lf 819740903148535836) (lf 1543675923) (lf 1543675923)) (node (lf 4228243495) (lf 1144000075715379228) (lf 4228243495) (lf 4228243495)) (node (lf 14966989007) (lf 1008908577555415098) (lf 14966989007) (lf 14966989007)) (node (lf 140203907735783) (lf 7305631303900850290696) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 12550660251) (lf 98965106786356) (lf 12550660251) (lf 12550660251)) (node (lf 3691405335) (lf 9371900844932887904296) (lf 3691405335) (lf 3691405335)) (node (lf 119311441748119) (lf 112156897542216) (lf 119311441748119) (lf 119311441748119)) (node (lf 8523800631) (lf 6272631652368769122316) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 1335443) (lf 3522861) (lf 7231889373497756303386) (lf 1335443)) (node (lf 55528894341157) (lf 116554944118795) (lf 55528894341157) (lf 55528894341157)) (node (lf 5033746499) (lf 8855256909476329340980) (lf 5033746499) (lf 5033746499)) (node (lf 53332689952801) (lf 1080981565830103126) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 7527046286980976582794) (lf 3424613) (lf 972891874627551294) (lf 7527046286980976582794)) (node (lf 32438613270563) (lf 6715425576528734748700) (lf 32438613270563) (lf 32438613270563)) (node (lf 99740291179273090748661770) (lf 864791188845625398) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8121098281) (lf 1103503964429336596) (lf 8121098281) (lf 8121098281))) (node (node (lf 46732801187861) (lf 85771236081692) (lf 46732801187861) (lf 46732801187861)) (node (lf 91882494649641645356941328) (lf 1035913683048103964) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 101553901350691461298454544) (lf 1008908579166224442) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1974385) (lf 7969759126551875895304) (lf 1974385) (lf 1974385))) (node (node (lf 720662262378037388) (lf 98964099989515) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 8120623157) (lf 7822230229749414133804) (lf 8120623157) (lf 8120623157)) (node (lf 1777753) (lf 1035945568885194824) (lf 1777753) (lf 1777753)) (node (lf 1007677) (lf 882782497342472204) (lf 1007677) (lf 1007677)))) (node (node (node (lf 10000375941) (lf 3522875) (lf 972865486348337184) (lf 10000375941)) (node (lf 88858040197222780681601030) (lf 126453166162020) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 97926090784102505085681668) (lf 864790091213045812) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7181475939) (lf 126451891093604) (lf 7181475939) (lf 7181475939))) (node (node (lf 1302667) (lf 3285391) (lf 1302667) (lf 1302667)) (node (lf 8633913991695749628042) (lf 7527091322972686172188) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 42336231399437) (lf 7822338321638029361206) (lf 42336231399437) (lf 42336231399437)) (node (lf 131407411962059) (lf 1103500669115629636) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 84023517546408279781031942) (lf 1080956278606266408) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 132504104607889) (lf 7084360464600666636328) (lf 132504104607889) (lf 132504104607889)) (node (lf 14430150867) (lf 1008911876090298432) (lf 14430150867) (lf 14430150867)) (node (lf 974931) (lf 7969930263337716285448) (lf 974931) (lf 974931))) (node (node (lf 10805829787) (lf 1080963975456096310) (lf 10805829787) (lf 10805829787)) (node (lf 1531963) (lf 837764095402262572) (lf 1531963) (lf 1531963)) (node (lf 8120901717) (lf 1080990361923141704) (lf 8120901717) (lf 8120901717)) (node (lf 3195139) (lf 693635710636474388) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4899282953) (lf 3162443) (lf 7674728330355460833316) (lf 4899282953)) (node (lf 1384489) (lf 126452897874022) (lf 1384489) (lf 1384489)) (node (lf 98531217821735768159698950) (lf 918833286741590068) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 6912794663) (lf 134704670924888) (lf 6912794663) (lf 6912794663))) (node (node (lf 3288473609) (lf 3473789) (lf 3288473609) (lf 3288473609)) (node (lf 97318390243469) (lf 7896071240443822080028) (lf 97318390243469) (lf 97318390243469)) (node (lf 1062963875027697804) (lf 1144014369366769718) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 62129856929895) (lf 7674512142180183867400) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 270357) (lf 94564711235595) (lf 270357) (lf 270357)) (node (lf 12550824099) (lf 864783494143279144) (lf 12550824099) (lf 12550824099)) (node (lf 117112149942421) (lf 963875881427320896) (lf 117112149942421) (lf 117112149942421)) (node (lf 1859763) (lf 5903633720499123699724) (lf 1859763) (lf 1859763))) (node (node (lf 106113677910173) (lf 1053947874981527616) (lf 106113677910173) (lf 106113677910173)) (node (lf 4094124085) (lf 1053936877918814252) (lf 4094124085) (lf 4094124085)) (node (lf 14899888282) (lf 1053954470105088076) (lf 14899888282) (lf 14899888282)) (node (lf 3162383) (lf 7969876226739257507860) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1106053) (lf 3211559) (lf 7305793441184017317910) (lf 1106053)) (node (lf 15235063971) (lf 9329115208) (lf 15235063971) (lf 15235063971)) (node (lf 4362592289) (lf 9371981911925203976236) (lf 4362592289) (lf 4362592289)) (node (lf 140202833862815) (lf 1080980466318475348) (lf 140202833862815) (lf 140202833862815))) (node (node (lf 80999653353768227677749252) (lf 3539285) (lf 909823886718648368) (lf 80999653353768227677749252)) (node (lf 92919941079177) (lf 756690507358601244) (lf 92919941079177) (lf 92919941079177)) (node (lf 48933703852101) (lf 1144013269855141940) (lf 48933703852101) (lf 48933703852101)) (node (lf 7584145481) (lf 1103469879568367636) (lf 7584145481) (lf 7584145481))) (node (node (lf 12013707411) (lf 864776899690758172) (lf 12013707411) (lf 12013707411)) (node (lf 11879702695) (lf 918820093944234012) (lf 11879702695) (lf 11879702695)) (node (lf 16040714443) (lf 1080966172667084858) (lf 16040714443) (lf 16040714443)) (node (lf 140203907735727) (lf 6272631650169745866760) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 18143888236565) (lf 963869285364187188) (lf 18143888236565) (lf 18143888236565)) (node (lf 34638307581975) (lf 1008898683561574440) (lf 34638307581975) (lf 34638307581975)) (node (lf 135804250415303) (lf 112158239719496) (lf 135804250415303) (lf 135804250415303)) (node (lf 17114783975) (lf 7453232280287582666764) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 1089541) (lf 3260721) (lf 792718200973688858) (lf 1089541)) (node (lf 95119098552483) (lf 116557293224020) (lf 95119098552483) (lf 95119098552483)) (node (lf 15235326147) (lf 837768491569725492) (lf 15235326147) (lf 15235326147)) (node (lf 1585320401054597152) (lf 1080981566367072342) (lf 1585320401054597152) (lf 1585320401054597152))) (node (node (lf 385041) (lf 3228009) (lf 7969885260326791331908) (lf 385041)) (node (lf 90068884478223274941366282) (lf 7527082315773431414812) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 129206509478091) (lf 8855301946572114755638) (lf 129206509478091) (lf 129206509478091)) (node (lf 13282196221107966115880) (lf 720658412006014998) (lf 13282196221107966115880) (lf 13282196221107966115880))) (node (node (lf 99516339626117) (lf 810740300963545128) (lf 99516339626117) (lf 99516339626117)) (node (lf 106114751783081) (lf 1144000075715608604) (lf 106114751783081) (lf 106114751783081)) (node (lf 132505178579089) (lf 102262635266106) (lf 132505178579089) (lf 132505178579089)) (node (lf 7583965233) (lf 891787497708175368) (lf 7583965233) (lf 7583965233))) (node (node (lf 87971467526284) (lf 864791193341919286) (lf 87971467526284) (lf 87971467526284)) (node (lf 8120623145) (lf 6863008545114027376684) (lf 8120623145) (lf 8120623145)) (node (lf 5973401685) (lf 123152013983816) (lf 5973401685) (lf 5973401685)) (node (lf 2089087) (lf 7674728317161321299980) (lf 2089087) (lf 2089087)))) (node (node (node (lf 13221666949) (lf 3350935) (lf 7969885240535582031904) (lf 13221666949)) (node (lf 88859811120685952352403462) (lf 131948912345099) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 116561924366530) (lf 864790092555223092) (lf 116561924366530) (lf 116561924366530)) (node (lf 15504007331) (lf 1144042956669141092) (lf 15504007331) (lf 15504007331))) (node (node (lf 1433735) (lf 3482023) (lf 1433735) (lf 1433735)) (node (lf 33538124898341) (lf 7084387479601361141788) (lf 33538124898341) (lf 33538124898341)) (node (lf 1495237412451287052) (lf 9371864823832450269238) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1071986469458690218) (lf 5534653800828964536328) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 963857191810515078) (lf 92368305848360) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 8855301943827497287824) (lf 810740299956912168) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 1761491) (lf 1080969471201968192) (lf 1761491) (lf 1761491)) (node (lf 811091) (lf 6051198665889813790732) (lf 811091) (lf 811091))) (node (node (lf 14966579355) (lf 864793392365174842) (lf 14966579355) (lf 14966579355)) (node (lf 34638576050203) (lf 7527136367765052981292) (lf 34638576050203) (lf 34638576050203)) (node (lf 8120901705) (lf 128650914381896) (lf 8120901705) (lf 8120901705)) (node (lf 3350935) (lf 7969714097152671875092) (lf 3350935) (lf 3350935)))) (node (node (node (lf 79174032212100) (lf 3375437) (lf 7969876236634862157862) (lf 79174032212100)) (node (lf 2751782949) (lf 1080992560946429963) (lf 2751782949) (lf 2751782949)) (node (lf 127008023109831) (lf 954862083760619572) (lf 127008023109831) (lf 127008023109831)) (node (lf 127008828350631) (lf 666609718516678668) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 5436219409) (lf 3383707) (lf 5436219409) (lf 5436219409)) (node (lf 1062946280693907620) (lf 8855301932278463594524) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 5436465227) (lf 1080963974181027894) (lf 5436465227) (lf 5436465227)) (node (lf 69826438324327) (lf 6124994647185017716744) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 5972959241) (lf 1080958476085461003) (lf 5972959241) (lf 5972959241)) (node (lf 33538661834789) (lf 954855485617012776) (lf 33538661834789) (lf 33538661834789)) (node (lf 9002984002601856041108) (lf 1035933474257403968) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 991349) (lf 7674521151578461880332) (lf 991349) (lf 991349))) (node (node (lf 123705863938193) (lf 105562445381696) (lf 123705863938193) (lf 123705863938193)) (node (lf 4362575917) (lf 8486421102795223040044) (lf 4362575917) (lf 4362575917)) (node (lf 1826911) (lf 8855473095452583051340) (lf 1826911) (lf 1826911)) (node (lf 3293455) (lf 8191291198819703324692) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 1597573) (lf 3326247) (lf 7674737329858134196246) (lf 1597573)) (node (lf 12013887651) (lf 1080976068271767559) (lf 12013887651) (lf 12013887651)) (node (lf 12953452704) (lf 1144008871808794668) (lf 12953452704) (lf 12953452704)) (node (lf 17114587343) (lf 1053958869091172436) (lf 17114587343) (lf 17114587343))) (node (node (lf 112710479126669) (lf 3277151) (lf 909834881834975294) (lf 112710479126669)) (node (lf 96768366002340) (lf 7084324429206577840156) (lf 96768366002340) (lf 96768366002340)) (node (lf 48933166948361) (lf 1080962874669400116) (lf 48933166948361) (lf 48933166948361)) (node (lf 6912811049) (lf 1103478675661520916) (lf 6912811049) (lf 6912811049))) (node (node (lf 14161207443) (lf 1008892087498440732) (lf 14161207443) (lf 14161207443)) (node (lf 16040452263) (lf 8634031075386093895708) (lf 16040452263) (lf 16040452263)) (node (lf 1712209) (lf 8265096210403906191418) (lf 1712209) (lf 1712209)) (node (lf 140203773485263) (lf 6494001586253917896712) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 10478020867438799962132) (lf 98965375451188) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 135252212596902) (lf 8855473075661373751336) (lf 135252212596902) (lf 135252212596902)) (node (lf 135804653068487) (lf 116554944118856) (lf 135804653068487) (lf 135804653068487)) (node (lf 16577781943) (lf 7453250294686092181516) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 4630585349) (lf 3473717) (lf 7453232291282698944544) (lf 4630585349)) (node (lf 95119098552453) (lf 123152013983755) (lf 95119098552453) (lf 95119098552453)) (node (lf 14161633475) (lf 8633913994989921583156) (lf 14161633475) (lf 14161633475)) (node (lf 123709622460577) (lf 1144037459110953056) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 647179) (lf 3391851) (lf 7969930297422576746566) (lf 647179)) (node (lf 129204361732267) (lf 810733701544968220) (lf 129204361732267) (lf 129204361732267)) (node (lf 13893198019) (lf 963870381587365942) (lf 13893198019) (lf 13893198019)) (node (lf 13355992209000575549514) (lf 1103489671583268896) (lf 13355992209000575549514) (lf 13355992209000575549514))) (node (node (lf 810733704834072708) (lf 92368037019688) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 97318390276241) (lf 1080949680529866780) (lf 97318390276241) (lf 97318390276241)) (node (lf 1080978823360118928) (lf 8855491099955487916090) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 132507191877809) (lf 1071931485487349768) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 4228128799) (lf 954863185889493046) (lf 4228128799) (lf 4228128799)) (node (lf 8120705077) (lf 8264961094718503436332) (lf 8120705077) (lf 8120705077)) (node (lf 66526426882121) (lf 123153356161096) (lf 66526426882121) (lf 66526426882121)) (node (lf 14093884496544902398014) (lf 8191264172823892541452) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 188423) (lf 3195205) (lf 7453250307880231714852) (lf 188423)) (node (lf 127005338443943) (lf 8053882891) (lf 127005338443943) (lf 127005338443943)) (node (lf 954875284410613892) (lf 963869282075738164) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 6778806341) (lf 1053968764695822438) (lf 6778806341) (lf 6778806341))) (node (node (lf 1695919) (lf 3252619) (lf 1695919) (lf 1695919)) (node (lf 33538124849165) (lf 837755299309240348) (lf 33538124849165) (lf 33538124849165)) (node (lf 114912724082829) (lf 8265105215404137693238) (lf 114912724082829) (lf 114912724082829)) (node (lf 16175177963) (lf 7453115184498247565320) (lf 16175177963) (lf 16175177963))) (node (node (lf 188437) (lf 864785690750451719) (lf 188437) (lf 188437)) (node (lf 3959873587) (lf 819747497869492264) (lf 3959873587) (lf 3959873587)) (node (lf 1728659) (lf 8633995066380284166208) (lf 1728659) (lf 1728659)) (node (lf 2023669) (lf 666609714825691148) (lf 2023669) (lf 2023669))) (node (node (lf 53330676293663) (lf 102263910498362) (lf 53330676293663) (lf 53330676293663)) (node (lf 94905178115550791936065562) (lf 8633941012189639344172) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 123159866687700) (lf 139646433427528) (lf 123159866687700) (lf 123159866687700)) (node (lf 3178761) (lf 7453232284685629177876) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1138699) (lf 3490125) (lf 882798990016888874) (lf 1138699)) (node (lf 2751782921) (lf 128652189565034) (lf 2751782921) (lf 2751782921)) (node (lf 1035945575865442438) (lf 8634040095779488186420) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 135805189808295) (lf 1103466580496564236) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 14026940557) (lf 98965106622475) (lf 14026940557) (lf 14026940557)) (node (lf 1433647) (lf 954848888547246108) (lf 1433647) (lf 1433647)) (node (lf 5302214727) (lf 8265006138411358617658) (lf 5302214727) (lf 5302214727)) (node (lf 110621361578709332567834702) (lf 7674521149379438624776) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 10404098780955983101962) (lf 1144008871808172043) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 93091568025196665124454420) (lf 1080956277062434856) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 52232775721031) (lf 1035933475465379904) (lf 52232775721031) (lf 52232775721031)) (node (lf 2007253) (lf 693631312589963276) (lf 2007253) (lf 2007253))) (node (node (lf 1008894837821505680) (lf 116557561364552) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 4094009373) (lf 8265096202707324796972) (lf 4094009373) (lf 4094009373)) (node (lf 69825498701855) (lf 9371999943915899535436) (lf 69825498701855) (lf 69825498701855)) (node (lf 3293463) (lf 7674566193072293806102) (lf 3293463) (lf 3293463)))))))
set_option maxRecDepth 524288 in
private def p33255 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2b604480ac870f1e041c3426580d20992263c08f098d09b6034826c84d301a4134426780d2099a135c06904d50b3e04682ce858f023416342c9811a0b22165c08d0595433604690cc859b023416645758efe15d223dc06b08f50556033815482b7019c0ad415d80ce057203ec06500f902ae04480aa8153022405440af811202ba0acc06702b1055e03381568af71dfc2bd45778efe15da2b9c77f0ae515e63bf8578870b1e041c243898f020e220c9c08b032511f6035847c88ff01ac23f447980d611e2881c781220543ee21c90faa3db013487a50c180d243028f5c1d122af019c8ab51e98cb200d28f3c6e10f6920ae46b882aa3cb019c0e88154a3c70c140798419064d20ce1c88818904720cc41151e1809643d28efc023006211ea8eec63f0a85476e0e9863b03fd12060358480a3b3189c8ebc5570be5467e38587c8a29f042429f48559142215240cc30f00c207148cf8819229d475618781c507ae453c20888199032237c428480191c6200203cc04b00f1474e14c810700d201f28e8c1d101c1473e1088246a19f023486750d9809a43628e6c271229946e603091b88feb012c86c40c38fea030a03bc0c901aa01da8e5c10b0a1a03828e4c10b238f143c07047e98fd202628e2c7350a55470e31d85a8a383218c3ef51bf885e0f528aed15d018546f6184914e90e3239443851bb811a0c5407051b98722095a8dbc27f0fdf017406187ef11c61f7c0388005049946d61a380e08c0b1ee430251b380d20c5c07051b1838a020c088839722c146be3778dd8a35713dc02e842f235546b602e91ab891e11a23f9c7f3018546a6441852aa34f03fc17e47f38fe61f8c03847f98ff2030a8d2c7b908210f5635e84b087a30f541e890d0a1d318bc87447d180ba1f428d1c7ef01854686418841b065909361268250a33f0f5c206519d88320cb28cdc62f0a5d45768ae8254a3331ee42074853919e214a3f8c01501861fc43e748279142209a8cbc06703b216540ab486191be2182436c85710d91fa63f480c2a1d3030c29790e90fdd46560648350856b0f5c15a48d580d223528c9c0850569211e47c88eb108d45a62d7864285df022407e82ef22d11f563ea888aa3230774211518f904e005445087d2a31b0c5c132518b8dda1a2a46ac31711a91fde3fb80c2911f23ac447518984c20e7a3dfc78d0bf21efa8c3c1ad084d461602380f921e521161af840b07b506b607d81ac8fbb1f744225183809601ea8c0c51101c145fe024807a8faf03e43eb51498192033c8a4482191c620828bec20f0ce2095a8bdc8df10311f8e46f87e2a2c3017c0619161029d45e647b8844a2ef042431f8204a2eb208c419832aa2e7452c19550d18eba1ec486888d8a2e323d43df516f8eee43f447ac7b121a223d2476c8ed0f6145a602880a8a2bf2394411515da2be206240ec1f9084d205603091688fd31fbc47187e88faf022402380a88fab030c3eb87f88f9b205440e87cd0faa1f7c435915c90cf1fcc06147d181861fbc3f987cd0fa21f7c433915da2ba01c28b6c8df10cd45ae40e88a110d545a61078250a2cf10bc2c3846e8fd7012487a4097812e0c9c3f5883391ca20ca8b2c08f22c7142c07047fb91be1fea8b0c7fb22bf237c3f948398faa20e28aec00708d106b604481ad229120164678804a2ab455440a515b88360c9a8acc8e3102901d6032807490072394401486391c6218a3f8c8e50fe1455e08981548ffb1ff4467881aa2ab238c3ef51538faa20728a8c8f9117f23ac45f424d903a030c3ea87f6848b091400e824ca29f083c127514d864e452e061883111c61fba8a4c04f01512356108826480f7019403d47db8fb6235286ec04d21b9451e28c8640a28b1c3c3e25143843608743b951418efe1ed289fc1dd0c6944f60f18634a277027c27950fd8f0a43f289ac781226944e60ee84268fbb1f74473c8e70f6144de4748632a26b0d841c251338c6a23a645287d98fb223a43d8512ba25618d2898c215006944be31a877b0a92229c4488566a25b1e3c3df512b911e23ac45250fd8f521efa41ec7b121fa20f246dc8db0eb944a6404889191c22242893c1f90c91226647b8898a24b0f941f3836f0591448e470883ca243109488fc34f0676038288ec02f0062197288dc221063a0b2288cc7610f69445e18d82c88a8b1b8425e84ea8a7714ec0668544a22b1dec2d985490ac9444e00d803108b144462d0859b02450e0e3c08382a21f443c7a7848d1e95443e25184911e914436195910b902a238c4185109819a03740ff510790d2441646787fca2070d8c1c1510181a6036401a50ff8f6222bc87ec8e111d9085610a82170ee516963ce85a500d6144c23d50fb80d6144c23c50f980ca042403b50f78ece1db42d350f5820243ce0328076840f044c0a04201840e032410050f18dd21ed2877c63d21db143c2a1407980ca040c14d8078a1d7218c874c8e31105439e18c872a8b5716ac3b485a4a1cb169c2d2879d21c71434870c06b086211ea86fc50d0a854376032810500f1436e032850d08f54366032810500ed435e2868478a1ab1ba4869c7630f69434647b88e6a19f0c7416550cd84320b1a865c2e121931ec441588d711dd431e47b88f4a18b154c2aa8034a1871eb41af840107da0f62860c219063609b26f5c32505c1148e29185271bd5) (ReplayFast.packedGroup 6 0x4b8297cc2a907c50bc617880fd01594bde15886f1210d4bd61b483e2a5e7029c0db4b5596aa4bcc5ab86a519294bce35786a116a52d5664f8b550d52324a873c51d21cd4bc656d83f919f944be2d8912ea5df0e4c80352ed8a9216c42b348fb8a9223ea895c5490b6217e4895856691f716c43df8567112223ea975c5570bdd052608a81928287052400d8142a5d31bc43de52e791864ada972c3ed07b94b8e36f87b4a5c310e423d52df8aa215ca96ec8af1181118602b845a88af115c00f8460a5b703fc0564a71912a2372503ca0714e14b6643e84d4a5af15442ba52d5844a0e22969c36307d14b462a8857887bb10141ee52cf86c60e1a951c0a725454b361b1838490f321e445252cb91ce22f436152c98f420e82963c34b0e894b16448856aa58722442b250c9a1920b92960c8d911861b1295fc54f0ae94af61b08386a57722f441452b98f021ed295bc6f10d854ad60fc8422a56712f42f64a4d831617ba503ca070d4e2932958c8910acd49ee3c0927aa55f0d2c21352ad901a1ec2955c85f11094aa611e923aa54f04e42bc52a5917a239a951c1b709e6077428f8636a54315442f651b58ed217b219ac33523694a7e3af87b4a2d307748b4529d8e2e1c5407081f10a7219120fbc71701c107c60fb81f101c14a6e09d8386a5330c941715297825e068a94ac82f05c94a4e1a28424900f0f7c8bc8806a523239c1ae917907bd4a3e1b183e2a51b0d143a3528b86ba0f7a944c21305914a1e043808524fd4a1609d8388a5070cf4210528183ce068293fc64f0d8949f609d8574a4f71b8c3da527980c221ac8b6915310ce00341285277810e140c455441187ae1042912c109244949d6217849524e711a48e0d1c100e149c618383131f51471e0e98109238d441e02f858711c2441c0a7526f860a1064206526d807e03bc14884a100e149ae32986d4a4d31fdc42a840ca4cf3f043388fba8157011c055526582364792931c61924c3155c2f6525f83aa046c0c9525d8dd213c292dc7310cd21c0292cc7990f89495e0908363032549562ab86070bd9494e08a81cf034e064a928c245048e0d941c2524f89461e9c35c517585a608348ba51f580ae47d28b3c309041e0f5c1cb9166a49b15f430151e98cb647a2339c6730cf21dca925c43d08761dca924cdd707963552923c86d08cd491608188f6a2ab4554128524389d21162920c50d08f5459e8b382b8a47f1c543e1523d8a3611ea91dc361070548e628c8480907b20f41bf52378f3218443e3523583b20552919c6e10db548c638586d8a45f0064879522d84de01d2915c3912379474603391d0a4531d043da52278c7a0812912c63d0405488e0a08149022e0e0a910c10321e5487e2158466a43b15f40ab521b8cca11ea90cc157006211e290bc4e908b9485600d90f2a4271f741ec521184a2004c234520f886211e2906c38b04a9482e28c85a108fd482628c8478a40f168423c52058a1a14f2901c4310b2211e2900c43108b147fe019845aa3f722ac3fc87df10da47ea8fec215048d47ee038800708cd4436181866b0e66443412851f98b0e053a8d4c8ab235147de2188480a3eb15c422e51f3842a092a8f8c7e300e1459e8b38824a3ab10ac23451cb90b61ec28dfc51b01c146c624e8da6a2eb0c048ba82b6a35b00bc08e83850495468e218845ca33b012c03a44e9886e10d43b942f380a20bcc27480aca3371e6430887c2a2fb22a43195171821214f28b7c87f11b945ae02590f2a2cf45ec8de43a582ae1e841cf439d873a1dac1d2515d84aa45ac23440978102025a3f4c0810fd10936030824ca25b01848ae4deb8f5245c247bc04921e51f3603187cc8b4b16942d348f380c2475215ac085056923c627d919a91df0c148ce43d5810e0f52475c087237d1816284860491cb0c3c8d848e380c645f2470c50122cd237e3d4916e91b701ac8e548d789f246b2422c7ad1089234e3d4912c80e3017403846c38f561b0a362c7ab0d891b063d586c08d7f1eac35f46638ef2198a127c061049d02660408098856f021415b417f810605fa0c0c083030111ae031846a88d3018c23444af810e12ba233c06308cd11be031846e88db018c236425380c2094a12bc06104ad0946030825084ab018412a414f80be053a256c0870959234629284d286ff1df41bf456b8ef615aa2b4c77b0ad1159e3bd85668573021415c44b1810e12c23ddc7a90f750f663d683d887bf1eb41ef43dd8f5a0f721edc7ad07b515963bd85648f7b1ea43de48cf87ee37aa464c8e111b5226e470889a915f2384457487991d621e245bc8df116d204646f88109157238c8d1486f91c6232242ec8e310dd216e42e885a909f2174427484390ba210a417c85d105d203642e880c915322ac454489d9156227244ac8ab112921fe455887e901722ac40548c391ae230a43ec8d710f922c646b88b08fa723dc3e948bd91ee22f242bc85711a522ee42b88ba9117215c44548a19142234245cc8a11171204e4508812913f233c44f47cf91ca1f3a42fc8e510bd203e472880e8f6323cc3d848dd91e21ec246cc8ef0f611d7646e875c8fa723643ae40158fa600523e7c7cf002947be1eb81c5061610328dec06123794636034918c8f7f1ea43df511b811a446a88bc08d222d435e03590d6a1bf041486f50ef821243ba058c0890161)) (q (ReplayFast.packedGroup 6 0x4e161059383862209428f8c529095b47c4443444f89ee132c256844f10c221ca9c0d10108f54dfe32986dca6fb03740668204a6f71e6c3e25379a28609929bbc415051e0cb28d2c31323494dd60e18111029d4dce2ac937188821dca9b7c117003a0d9409f5367818e0314219805700694d2e1848256a5ef07240a75231896a498a8b7d3670e0145161e383bd16ad426e3c090f0a1170f2c65b507583f641be29a8644a0bb236446186bea01312ac35f5003a006049c0968b1aa0072afc0948c769fa33f44484812d12353f46094812713293ede0338157005203827d9c70f1eef1e5c3e14f738a9e2a263d0877294f31e6c3e34a6d8aae17b497085ac94cf154431e863f0bde494c96b4a538d7e45443dd45618eae158433149cf87fe273a527c1b30362013c0564a27897a13c24eac87f1165273e04a84d991b221f426c49c98f42168a4e2c367026a0e1a468d16f11a126ee37786510d7d0be637480a705f1254e02980b0928b06649ac8945150e273c1db8952928b26ec35086af128926ee4ab86a514c126d601c87e892970224046833d113308f417a4793a2aa01c20ccc19913be0ee44da45898c7a14f2115c88d1132162a0ccc22b26c616240cc80d301a202344bd892f0f263f4454393611f9a26ec5458729129629fa3c9ca27012a29845138089005a00649b08fcd1472117c545844d08163eba115d361045511661d689b0845706644bd83f10b120d7c3d6934914721dec22c89d504561e4c53f8a871492034c0628543011a27242938a168f27023c04686e10db6192c32990d10f2629ca115c19908b229242c49349147225ec068802b142e2714132822a94371e5c8a2422b92ae285c51c897b005a00640158a6108ba091c225822a938b171437292c71436224c46189c514fe1c24530869114e5271637682b1139627143604a1b93aa15942258a6093ab023c04585470be5272e3bd835f0816484a22cc19912f616249a48458938b1944545870f14e508ae11589c493930d7c15892130726402222cca271472292406980d1018a02240168019011a00ac50b84590a7a148422389c921163edc13282d505b2426c14a906e939314842239075072a406a4e2d003072a41724e0c9c11eee132c7b949c1899a133c80d49bf86a6109a4adc1ff0845227653892ec8b13274c0ccc7ad011e022c3bb895b07e206641dc89c526c226fc92a8fcd0be217cc4e089d50bee151c3b4876d0f0e16d49b888e7113a431c2c487bb08c619a43768681139526ee0478089005a0064370936e9297102c97b49498dbe48c249dc75d122322542b2419992b606641dc862907e21ddc3d6891112764d2c46e88a90112022c4a481dd0365252631a85f7011e022c2f8493b8112022c0da813b078a260a0ccc19907724d844df45418db61b7436f872a8333256c2e39371112a06643a787890aca272422589ba833306644e486a90d4224ec7fc89ce83334d24314877701a6033c062808f011202341db8949128a06645298ff914b21a5452786530db61b7437087191436150453380950a4a3eca0ccc3f10f5a1f740cc4949876e18a41f887770f5a4d2406780c5011202343d888e7109e431c0cc86a10d1e25244a58ff914f12526047808d14da1b7c7fc86db0ca62522536c08f011a29b432986dd0dda1c64544840b0f793fe61a584209ee31c243a2419986be06541f882b124260f7c1c98f71033207fc7fc537187e21ddc3d688dc92b70ee44ad4fd18dca3f429b7c45d09e14d66044808d068a4d629b1c08901164d8a9b6c12503694dae2ec92bea6d3140c382936791421fda533c9c90816299a9b2c7b1101a068a7e8c08f011214cc2774fcd811e022c30585f0832f02347e681970332066c7e841979f9a02240468f5b032e3e1a9b1c1f903654d86047808b26b54d7e2a485b70acd4d76044808b03654d6e2a885f2a6b31b9c17c535785620f7c36088c31095408e3518a169f9b0224046808b1efa408c0ce8fcca6ab230c360527589fe49d29a9d2a50d81484e3d683f124254d4646c87db0e714d0e047808b0aae186c2fa5231811e023491850258f5a484a7c4c23d05f53dfe7bf93431fa6066c7c44f7f9efe40929a7c079084d4d362a184eea3af023c04591d6a69726fc2e389c4a69300a40678154a68f034c0628542a68b4ac44764fcf94e215927bfcfcf033a3dfa9a1c19703323d7a9a0c31b0432099a99fc295239d4cf618b8211052a099a99dc05301592e0e5c48b8308922dda909c2b124254ce610f82210ee54cde04283010fed4cd6281842f0ce211ba824c67108d940e6824819920714cce043850111554cc618781cd10cd4cbe3158602a0ab4cbc315863120a94cbe85e862f20a54cb63c587bca657041c0e980e0a653146c23f42e9862a0ba410982c6a64f00c498490c502814c9635386a11b9d4c8e34a869b0d1e371a990c5590b3e10f43b9531f8aae293298ec5d924fb153c93e531b8c9e198a98cc4cd09963d820b4cf6902d23d4298bc10901f63d9a8e0c4f9091e470423653158d7a45d2989c05502894c4633e826ca61f1af4381410f821e04447a9530d80b200d2985c20d05b2464a984c6550f3e1dca983c301064e208c8c942b78602083416982b6a60b141c3348468a607037c06682672603007403a52ff8e6a0cb297ec59125f7146423f52e18a26) (q (ReplayFast.packedGroup 6 0x135c2248a0a84eb264450a94270efa020404287ab1e0a09d42c482250f624a54a124589810a021c82f80811f3e1df44b3942909921a14058804f0b111a160438085010640cc0408f9f035616261be8fe084eb3c144c88a1528561df4a139429010e020488b858901960b2400e821304e20d3407e8f971f2609dc7994271810e020413a8f971f263eac13889611e660a8608082a084eb259c2648083010e03e40588275035624ca2c4c9910efa259c50a94272852445c782942b0992003405e808701023f7c7cb86851f561624122821304de092c164804b00b20c7476f8fb51f8249b433591548d0b020c04080871f06075c88b8f970e7a0c547e082c90cd600941108a072376146434245898102021c7c980831f06075c7cb807f1f5609c479982a100ca3e2c3a4850f0b1225827c5c51d063a03824b0c08701023ec47d58f8b084a1064a0e89609fbf445c4b384c90106021c05780ad003a011c028804f05920c544998275a05640a413a894385423cca499c087010202140d48fdf04ea0a844a18933144a3cce4a1822f126509d613a8f1b04f6419a13ac27104ea3cca7efcfdf207e05b47914f05932228543be8967284e50a43d584c90166003c00080bf0106021c04080850a2a131c019801f0866110421c85e9049650bc7be9027205e40c405692db05e203e481a902d1e0a120c14280710fbe218c2348651258150be0418081222e0b3416480cb063a02b41f28f851f023dec3b5942d8ce21a2c503542b8efa259ca13942909921baa901c519240550a63d586e714ae4a94943542787f625d4a12c967010e0204a11896f250e231443f84d708922592a11c967010e02043738a7794ae4a1c4628a0f90fe135c2248a0e92eb29dc3738974a84311344b5541f87ea0fec4b0541d845e27a2a0dc77d0f5a0fbc46c495d87de0fec4ae535f8ed60f8a96cc081010a276c52f895c9d1b1df40438081015e3a3446c890787fa0fec4834a7d87f6297e11782e4942b297c35186a11429297e50086ad14bd28860fc86449433062c9f549fb8ed60f924ddc77d254926be96c88d892cf259c3be8a190dd21b94370896f14ae29441fd87ab254a021c04286c3256e26ec3768a65140e1e5c3e24967810202144d789fb12ce1b943708a7712ee2876943822f07f64a54463496793f602040428a2112ce1b7c11783fb143a289617292bb250d27ee37386e9144126be3518a25135e1ba44fd4a25810a020411783fb05ca20a445e92870d4229f43708a24935f1a8c4b249ab86d20e7a4c9c12d26bd26460438081135e26ac36f86e5134a264c4ce9287118a21fc4c884d6935f267435089ae932311244c854199156003c23354178ede1a1aa0ac3951371504e3b883a2a8230d8c1f248d5852a2352a07c42b08d5503607f80aea3c70b4c8f14feb8a2e0c7436987268f9b3fac3e64273841609cc127534b841e4d2aa05c7990aae186c2d154098c364baa978d2f107da0fcc5765407889a4c6aa02c3fd07fe2ed2778cfc31e02057c7784ee582e63b929fcc6a327f1500e35186970d5a393a8d7d3b7235e374a9dbc6f50de2373234cc6990d2a1abc5bd469997021a646e8510fa76e443aa00c3cb078a31129ffcc631b3e04bc58253b7892a4eda9fec12f11f54fee9fc8dc90d5e2de29fcc6b10d5a2e725bac44d08962dd29fbce1d089a37e29fac68d0d461a846e853f39b924c8c6e153f184160c3c12740ab81f202aa9f7c049040d4fb61098246a7d715442f753e983ae05229f3c77309d24f9632b8034a7c710c486b51178432445a9f0c30f072244b29efc10100f94f7602284990cc211429edc6e10cb212ec36a4357820e0d449de83568e4b084413647238e46037c39242358416093c11a880f102d4f6602980a89f973bc40b38fca8fe3020c08881c30fe14f5e2db85bd27ab170c70753d3809a43ca9e8c01f08f14e0e3389382a79f223c4528636a777082c9dd44e1804e005c270845a91d323a431b53cd80d6019c3b1877f0ebe16b42ed4f978102021c7cb53cb8942129c85a53c98bca178c788c54f0af13c3e7868f1109063c3a9dac4831dfd1f5624693b48a5b1f5429653c78562430a9e2c7710ed616b29e1c491093a3d029e0c4a1095242da9dfc20f049920561848814a753036406384e7275214fa9dec6e70f694eee138938c9e9b009c00b877f08b93b867a684cf1dc14ee60c59388a76f129c25490bea76b121c7a253b38eda1d9c2d446898d121d9c34253b1837a3d429d7c7850f754eb625e86d4a7571ba405384f2a753009c00b86e508b54e9e06c8027274b1b9436f84c6a4e74e944e14feb802600149394eed8802079c0978fd29dd701ac775848f09363faa775c06b00ca3bb42418eeaa73b019c032939ca74b149c4e653a3804e005c22e53a18a92159277ac16b1de94e767e1939d02de4e7e0b18ee4a73b019c7e180651dcf3bd40af8ee69f8705d40b881671f85053e12b87fd029d4e6e06c80c70a861b9429e5399868a091a9cbc06900ce0d841d149c7937226f422589c69fff019c0328fff1dfe058c7884fff82ea059c7ff539580d2019c1ce539384162194435880f22a622e411a8253075e1ada9c8c29900ea0074132526f837e49ba9c7c41504f20cb29c6c30304991f363e6825084471db43b88222a7170b3c9c4c36907c94e1e215848508cd) (ReplayFast.packedGroup 6 0x26a401a82190582497c1d38a259d8a28941d98c290d4230ba769c3f907da2ac2762cc57189e3b063508c5494a33b043178ed2944b294451249a99212268c4c489a91366079c3788ec49d1b0bac7464f05839e10841014e8d863a3a3276cc7ab25953a363da875f0f8e1d2c3944a77987e0fcc5614a51958a0fcc6214a3f8f521eac64e4a259942327c64d8a1d8f52285695292b6941f158c7fb862d1fa9282e61183b318d5280607891f081d3044c8d6409781d2025a4ddc305271d26be1829376889f10b4227499187e24d5a4bfc0f725fd25de030933092eb13ec997496f81e247024b6c0f322b510460e5910686170c2c208496b8a0e496a4b3c10511ed259618b93908fab12543ea4961892a4f024aec1c7030124ae1e5914491e31dfc7b948ef8a0e4122475c68f26490ad618582b491c703d447848e181e623ba46bc4ff11d518160e68604905b0c34471458980c62382150c1d102ad09d618f931084e3074c91242298da2446a0b6c31b219903fe07f8081010a28cc4b58a25145d03fe4b5822f145d02fe02c845a81771b9c36f86e5016602ec0668a2b015d02ee37386df0dca02cc2638a2b003e02c2059c685128602b204dc09b0dbe285452b899112ce020404380850dc625dc1fd822f05ca283c416409b942a26442c4809b0102021c53b89668137026c040808701fe02147cf82751f7e264437391171f2e02cc06f82c904263e4c7d880bb1f821f2411440bb810e0204388851b140e19bc7dd40b384ea026c07f8081010a021c7cf86e7222e3e5c7df8991142a16244b387b30166003405f816d0176147c39d922909aa3f047d5887704fa45e445e910d250e06ac1fd89ae82db020404280871f3e1b9c88b80cb059200741098f9302da0d344b081f5283e09c2114c7b914ca08bc4bf40bf813603fc04080870dce09d44c88967099208a405f851f09aa21f474642298102026c042808701fe3e7c37391171322032c16482131f2605b41a682a112c102fe04380811f7e02ee04080871f7a02fc7dd86e7010a3e7c4c880bb1f26084c49540bb80d6020404280871f3e1b9c88b8f9701063e0c05d822912ca3f043a4866b062a46ec9c282cb03aa206c1e78f751f62214c1cb91a4817f020404280871f3e1b9c88b8f97132202cc00780bf017602f4231895d1f260914109826f0592092c18e804b24ce3b7c93c88d692bb118c7cb86e7010e02044ae8edf00ca25949338689140d259637380830102021c7c180851f3e01fc39e831d01c2073c4b0495d891e259207fc991142a259c264897501fe1baa483c4c70aa210cc2bc40ff9322285413a89750136259c26480b3001e0004040808501fe241c4dd895d0a16145c2898fa11f4e3e744b68f8f14a23b6424780710fbe218c982496d810202147d080831efa3e941be8f5b034e3e1c322862f12da08bc51f495d81360214040899112ce132413a8a1512ea03fc4838087098e28ac019801f086610e44ae824b1f363e747c7896f0a3e135443b866122f226be50589da92df02040428a011f41241e0418081222e241c06f85170a260b241658221031617bc7bd8f851f021da4a164907898e00cc21f8a4d059903fe4c88a1512ea241c4c88a150b121eac4b3877d010e020407f896f0a3e26ba4b7c9910136285413a8975137602040428fa512ce13247d08a1d003e131c2898f9d12de3b6402580491f1e0df47ad4a1d813602040428fa11322285413a89751376020c7be8fa512ce132450e85170a263e744b78ed914a23e3c1be8f5b022a04fa528c24505361d224b7c0b30002123c4b78070943b02040428fa11322131c01984330872092c7cd8f9d1f1e28062418965940208bc4b249bb810202141378229048a3e3a4b7c0b3017e020404287e7111614bc478862922123e1a4a1c01d003e24ce16480df098d03fe4c88a1512ea445c2c48967099224cc06f831d098e10e407f4933a22e259c26482c90066131c28b851301ff1eac04380850d12281c4dd80fe92570b2418e83150e9105b61148f3281ff1944362409d8ce21f3204dc991142a09d404e816d01fe03ec32280f901fa032c2c4942312ce13240438081010a24ac04d89332122423c820862f12da287451f49338196162488b82c90426509c138492b81660004043808512a602c400e80510592424482f90891e5a423c8208229093612b4478416d8b12508c4b384c9015a013c02380af0106021c042892b20663cb47f081a902da4102495c4c9015a013c0288047003a02bc88b82c9062a24ac11489429257020c04390291e363f6c0d4816d207906ae0c585f0813b264450a82750b12259c2648933019a03fc2638033003e10cc21f85ef013a1a1405881ab0af226444b384c9016228ac4ae824b12dd02763be86e7013a24ac1fe94289267259c2648975267602bc056801d003e014449984c701be142c1648a2b12ba25ba515c18b07d317bc3b883e892df259c041808514a225bc813906520c206a4322903b0c5e28fc2268a2a92df25bc5008447145d25be1179420845308b4114896e94a3020c0438081010a135c81788771102062c8bc882f14164b624bad4230b13259c0438081010a25d41fd85889417020c042928a9267013c9684685819603341648033098d09d650a899112ce021c0408085284e09d44ba858994a208bc172882d10fe)))) (q (q (ReplayFast.packedGroup 6 0x246c590812f008503ae3b0875f05820f840c88099031a12d425c808f09920b442798f97145200d49b3803700b2013417e8347067e283c5aa80eb231a4d043408479074216640968ea71d563abc74d8e7309f60a242518a0081d71d843af868301d604bc5128b2881d739e474e806101d53e5e0be801700b601940348999123e246c590812f01d53e4e3d592c09f1f079c4744f87877e38627c2c3bf1c3d228e8bc88a295c30fbc1fe8ae09d1b1ec446c884f11863a327c1c5c50b8e37227c0c77b0b8a171c6e48d591efb0fd47584f7b8b8a171c6eb4f7387fa0fd457a4a638f563ac446c8a6325ce29527a6cab507f23112799c3bb17112b7e7548ade9d9b3aa45704ec59d52350275fcc4f07f22afa74fc9211d62249274ace9507fa0fd45764e9595720fe46244e8798ee31e468fc7791d612b461fe8eb093132b0c1fc8c52922b04bc48a91290ad524560f3819e921324544c483f9121127be4cd8eb1134524561fe83f512291fb64f38eb113dd02660c684b50972132404c8c3b0fda136c568929f163b2cfc2a18c3b1642497c73e851f1d3e150c73a87b51d2a11e4743876105a20d0439f868300ea347c0938b2315fe1a6c58e4ebd8efa3aa467e4e9fa5e23c1463b8ab918ba312463d877903ce17444744ad1813230ec3f684db096a063425c929f15612b1e1d78ad095632cfc2a1851f18762c8492f85eb1cfa2ac456387b51d2a176c0968eaa9d2b1ed43b08e7514da3a1c39f86829d0f0bf41098e87059d2b1e2d785a515cd2ac63e38e8f0f6a3b4c2e4877b1d2a079c5638ab1157e2ad474bc40508963b3274acf0511d13a3e6228c4f0d4e315a743c31d0e8939f61a284209ceb086418d82ce9ce31f243e387971fd534a68dd81cf0845347e73c8e9500be010a61dc01d00360b3c06d8192967f032c06482cf005e064a590c115028d2b9e2e285c70b6236d24d4c3b318591fb60c684f309721172176c8d911ce230c8bc8e8d07ba314a101c1cf040502660c685eb096a12e4154808f09561324168819107c20b043da875f0f8e0bb4514803501c600dc4d4810b0212136c082853705fa283c1128055047e2d545998adb164202643f687e3167e06745734b3f9d7e3af49368e7496433a2c7388e911d263a2493881cd00ba0a445904adb825e26d456d864f0d8a2304457866308962a4458586af16192cce7578ea11ce63acc74f81cd00ba0a441898b218a121ccc8b949a989e6015c02c82fd020e0d1c19f8b55135204b40938ae795262c8c3578b2095b74fec5994a2591d626f69fa8b3e936b2cc458486a7167526a67578ea70c5e3a5a3f4ce8f1d2218bc74142ed8ebe12ac264801700ce01a40358147074e16b44d4851f09b626d4176806b00d2019402d89bd008604bc49683af121d010e7578ea11d463a747528e73039a010c187850501ca1fa24dec06900ce3a2c73c8e7d1d0e04bc1cb890e936b26544cd89b31d8a268c4cb864f0d8a17e48be88c493533d3427942ed946e0ebc4de40eb9d5e3a9c7508e9d1ce613ec07581cd061e26d2175d2c31181063625a84b901220bb417584e309be0294050818d1351201e521877d15b61df451288071e362b72521cc3b19062af47828ae7190d26a6047817d055212ac16887b50eea246c51489a914862b6e56d8ea91a3d290e0be891b0eea0aa42108eed148604bc7548adc948734a406d82ff063a0c6c0a482031d663a7474d8eaf1d4e3a8474f8e970a1201840e680f7148534a616780e1005e08640dc81cf028e3a7474b8e9b1d5e3a9c7508e9f00c20c3c07a84fb148710648e64a25965634b41fe8a24935330ec6418abd1e0a26a46434a29857a063c070491b9486266448f8a29100f1eac528418d85d602440c6891b100d34961df8aec900f0aa425588071d312b6e1f783fd15b52b8e3d5877d11ce3aa445e8d29256e3492403c77d02fa0aa425587b508421d7c77687c7100e1eac3a587b115c63aa4406928119f9201e7768d23163e35941ae880725013cb63be8f1b1a453a6663b8ab9187231e47828ae78ef226a632783f32581246e154808f0956064416080350ac728c448d899507fa1df47588a2c831b1dec175809102fa0aa425589a90ac6064408a818d0842080c7768e9895932b941d78ac895c71eac75488e715c62b9c45e92b69e370fbc7544563828e158a74cce991d522b8456f8eb18f56193c9604ea98f5a4a4274cc12f14a23ac4754862f1d313bb61f783fd07ea2b5a768c3bf166932d61df8b3a95ef2bd46828a25825e0d7440381a28eb30efc52e45638ef605f4154808f09561ed43b2875f0f8e1d2c21085630326497c06a81cf006a08641d38a250f562bdc1fa88e714a245e445e86c50eb2193c1ef8ade95ef1eac5288af715f62b5c95b88c3283529463bd83fd025e4d92512ca25077e350459d8eed19e928966c18a15875e32d22b1c08f0ac5283e18e87288ac70b040c7803504064f342b18a511da126a617582a9095626a4017819102360484167831d06362892316cab318b230d462a83f31429158e2d7862d0c5618c482a85631fb118b650790bb0c5a4142746c6c50eb2193c1ef8c3c944b1dec3da87470f921d7c1d38421144926a61758e8d13510f7661f83dd19393c163d687ab187d3b162e385b1190126a63da87470f923c143af87650ef60aa404784ab084a) (ReplayFast.packedGroup 6 0x309a617c3b3185d31361fe83f515f1310656283f918ad2e2e7c98b8b11d930fe28b8728987316bc2da85a318fd28563d5877d07fa04bc50a8f9311da171c5c5c75725612d563be8eb11da22bca5a6ccb515e92cce95681a4963322542b44afb94e215a2578c52711d12b8e3288f9295bf07fc2134add87fa0fd457d4adb8de21bdc6e74ad18ab61dca540cf4d1d62318a531c1130745280602c845c923f03dc8d4491b9aca3ac46b147859d2a3a1a075d29f0f8d010e04784b9096a010c0538099157a0aec3ee817d031206141ee833501af035c053808f01d62b443be82a9011e12ac10982cf14c60c7411f8f1b0f0903ae04780d7014e246c18a91bb059e14d4075491b814e0aa417e821314c608fc4d1891e866b023c25c84b5014e2af43ee81890132246c19a82fc8f0b1df43c287cb15021e6c3cb8a0107ea2d941db8ca294033ac476c8d350dde34c23c2c78507ea341c5b286a51a01268e3be8f1a923f34fc69986a516cd246e1ee808f097212d40538abd0fba061415d80d7013246ec083810b25e613cc092891b088a1df40be82a9095639c450083ef1346247c50a8ae3251528065008adb0f0a0fd468586f11a0d1e163be8eb10f0a287469a4adb8efa2a0476c83f50d8633fc460889115b92a063be8d371efa342248dc44502fa0aa45408adb07de246c56f928a95c7171c962884895bf21244488f2d15bb171c2b54adb877e34121eec08f0972029c55e83dd0fb92b4617e8315237607c483747dd836a17bc2af87dd05fa084c02a8a628fbb0c54167801d02890f7615d8099157a12d425c817d0312061473880a705520f7456882fd13661f72568c0d7014e0c548dd82cf021603ae00e80ea8fbb0aa404784ab0426298c11f83a70fba0fb462a8b4f0d4a313a3eecc41187a1a945a643dd9e0a31e46298c3f0ef60fb43ee83dc866b084c1678a6301960cd215dcabd01ae12d425c808f057607d40f78ac9a3761082540c77d1a820fbc76242bb81ae029c97982bb0365035e01280d7059d0cd602c854327550aee0c4818515020aec18a833514c52a0616780e104260d0c17e48a387ea21368e5841c866b015417e4099814e12d425c82a9011e12ac55e8a8102fa06240c28099066a0b3c531831505fa08fc210884d11461df450083ef1d623ccc75e4a018efa34847be8cfc914730e462483ed1d0d213663c8d6507762e2a04cc08f097212d455e80a7055212ac0be8189030a0cd41678a63062a0c7417e8055047e01649d585330f9210843da8099109a2b2204cc0991d1e327461f8c671d2e3242426c84d07de0fd45b283c31a1121363bd8eb111464a2c42688a914023e0495148a39a020efc69b409995a202641f7928b11463dec9514ad19a6635043548b6695932b2474783ed169a0f246214ac99e0a1dec7464335804a084c19a82fc957b062c540d0d50bdd29ee2028d36874f3ac41d38ed88087010c5124a75a76e3752534c5b1025e079c9e792ec94c70b3c06b8034944b434c2f74a159d62397450e8e5893473ac470b8a1d1c35265e1fe83f515f224c61d78aca925304bc9a24925877e2852490cd83075233d248ecb3527fa38c2487cb3b27fa38d23bacd85077e399a1d3cc970de2324a021c2ed00850e3e7c28d64871b0efc53d42ed85da0e3461d8b2109560aa40be925f1cea12d44d18b3f132e283c3da87650ebe0e9c1c783ef07fa2b221c7c77d071e3ac456f87850eea04bc57147858efa3aa469c438f8efa3b341c78775025e3aa469147759d5e3a843dc8eb2871f1df47548d42871b0bb425a84b90552023c25587b50ebe1f1c1c68785141e1dd41608191071d1dd600b89090ac62c843ba4785871a0b040c884b9011e14cc3228785018e02841a380348f0b063c0fe438d8f6a1d7c3e383e105da17ac25a82a9011e12ac83a8a29002e019c034806b16420e9c2d6838d141e1df42b187750f5e0ff44928921126224a4496891d121e193c95b87850a920d6c46488c08eeb01a43b0875f00d61a2c3be8a631d3e29d45408a69025e1bd4759438d8a66178432042ed82fa12d415484ab0eea2cfc1c6899713460bb24d9c7770ef631ea316c6f526590bb67828e9905da1dec769862d13110bb67828e870ef60bb24d1cb3f0a6619140e78193005e008c16791bb063a1d1a4cbc4b5011e1f24738831d0a660b3c3228025039e03821c6c4b50eea2cfc2f582a909561ed43b2875f0f8e0e3469484208eeb17ac25a84b90552023c255819107c20b043da875f0f8e0e341c7ca29006a14d4050864509e6041c512438d947e1d7c3ba806700d201ac4cd89a3135a26544d983a70b5a193c3c28981132e1b142a488c111920e3c1c68eb8868f14dc1a38a4389e6289602c82fc923f1eac75888d91c764b9c71f433f923e0ff41fa8af0813339141df8d7280b7320c55e8c87189a1de432783f91f25010e04c804302fa0aa42558a43067e016a48fc91f140338f41df8d70923f1df4758405b80b6246e3be8ea91a590cfe1f783fd15b9063672283af19c903ae22e84f280b71df47588ea91a55010e04c82a909561ed43ba875f0f8e010c63a8e0b16322b4470640438582064404c818d096a12e4154808f0956132416880eb09b6010c514803501c6042c082853705fa283c1128055047e2ccc56d8b54808705f400b805b00ca01a40358999123e)) (q (ReplayFast.packedGroup 6 0x248c72a47af923a04bc1fc82a909561dec7588e3d123645a43d7491d89560aa41fc877b1d6204bc0f3891b8f5630446f987b1012a20340d242bb832a0aea487c0430552246c255877b123a0ff44878bdf1b0a357c6bc8923845e1ea4490c0952191243e09783fd0ef612ac3d58eb117b6357404a87af121e0d1a48ecba918a6313c1ff8eb09237010c1df891a868f16bc3bd84ab0bde4bac21f83471d32131a48dc3f909560e9c154877b222e28fc48d89138ef6244a48dceb11db23e4c15e86ed0c964a7c3454915805e00c4499491397663244638844d012a237443f84d68fbb31ec3ee8c768087010c04c490f82fa2942485c3bf0fd23242484cc4f0d4e3112482c3210839240e28f8742920322542b548ffa80e275426b465d8882197247ec55f032217ba3bac5af0b6a1dd45924841875e2b3a3eec6a718b91e1628584c68eeb155c685438d98e60dde3538c5a808739f402142eb8a3e1d2a021c2a9040612ac0218fb314f20bac4cb8fb305d60ddc68f838d12411d664208843112a1ec43a98568871b347c49243779f660bac3ee877d11f90bae3c282bb05d63afc3478c5085d71dec15e8d1f0eb10af66488ae3191d010e154820309560bac3be837705d60aa4021820309560af44c483f507fa2bcc575927f089a230446288af10fe501c26b8225045a024417e8341151d0af615e855705d60aa402183a7040612ac1c688ff1a3e24042268775025e2d323bac77d0ad6225446e87a90ee924066fe83bf1abd0e3615e855705d60aa402183a7040612ac1c688ff8b5e4a7c2d148fd95c6393c1df8d768f5f1eac5c5438d8fba1df43d58f9311ba1d5c44a8567025e2d5215ec2eb0efa0aa410184ab057a0dde74a891b1f0e347c7c242bd85d61df41548043040612ac15e87af13120fd41fe8add15e62bbc575878d0c9e49fc2a488c1119222bc1bb9406857b0bac3be82a90086080c25582bd1a3e0e3444e8e67167637f471a87a9025e11342a48afa913b16d42e58db0871b347c3be838d1ada2bd46c28549025e1ea49a2438d9a3e1df465a812f077e399c6fe87a9089a0cd6538856a857b0bac16082bd0552010c101808f09560cd41c7889d0b5e190c32081090a160e34514489d8fba1eac3be889d1ad62bcc2a48928913b22740978ed0913b1eac3be83bf1c62201e2a49344866b1f743be82a9066a0d1c71e85b11c611f766bc83bf1ca90cd63be82a90f562d5409783351ad622746b8433585522d543ee817d077e0cd472e8407271633b23eec7ab077e37cc71e8e3114d224542688a5085db11349d042eb8956010c10182a90f0a1dec1d382bb0f6a1d8c3af876105d60bb474787dd07f21a9c55f47dd8fba1a9c64842eb900e262447e83f9188e313c1758c4a91fb2adc55f8abb05d7113493f85490b6a0baa403c77b147e201c6488c7f18e230e42a4844d1f9d201e3bd8eb11db2325c37686f70d02323a3f4c6a718cd1f7676c8f931d621bb43258651191e158e3ce868089bf0da498443dd8bf244ca1d3c4390a26131a1c7c5ef0ee20f9219acc4d066a386468f838e868f171c2da8e291d62389a19ac3351cce243c72243358efa3ac4695891d1c790bb65408c66857732546208d1f1935080e0c58a2481af4d7c3e34043808602663da876507c5016e3d5864f20b9010e02d80a70086020c04784b9096a026455e82bb07ba0cd43ee8189030a035a02dc2ed09560aa4021808300b60204403820309be136c25a84b909921ed43af8e7f15622c72101c2ed00b6010c15484ab04060d1c2b183a70efa1fa47588a65143a295a3f4c3fd07de244a1d3c90b074e0fcc4c245638106020454189a5124e28cc3d48a50868f39c4101c04300b60cfc0758a2509560aa40418081100e2cfc61d8b210406158c3f48eed068e1df47588a2e868f3bb43bd8eb1124629944f4834713b51fa64c5899d1da6347a2b1c08301022a0c53b89a5124e28cc57b89dd068f079c09784051fa50cfe1a2874a80b7016c176c2ed1449016e5128191096a12e4160804301020aa404784ab00b6137c3da875f1d223a2c3e3833f11fe00d451483470212042c5078e831d123a4c20c87b913f10cfe25a82a9011e12ac73e856314520424052c10b0849016e5128191096a12e416080430552023c25588fd11fe00d451480a509e6016417e81070f6a02043f48a45067e016a47fc903120a242468f48fd944a064425a84b90582010c154808f095639f47388563006a28a405283431485158e48288ff1202158c50a88fc9d4f1e643b94e9f8d661a6c5cc4e998a16190274bc3f315693a3604790c50ae615d42198133006939ce35086a718d138fe457931a9c771a843538b0a98670ee46194e0b877a35ea6e7c1e315e526267b98988986f1a843518dd6935326a461b83ed1889370622a92a6874f0e9c68f8777192927be3bb8779192926a61fa83ef19f51fb61d98cc28eb326a4629438d9b8227bc3f6838d1d621d626e0c7770efa26b26b4c3bf1ad136f61de8d889a7f0cf417e4d33877a360a696c55900690df62b5856506fa1582695c77d1cba3df46c447bd8f1e101c3de4d29828a06d2691c031003e0512570c3cb189d29de5708a769a171e742d14d078f360e7a682c359073d314656083f918a133fe2e385cb1b8133f62e385cb1b7933963ad8566994704242a14c9d8766) (q (ReplayFast.packedGroup 6 0x386c3be83fd00b61bb471286a9171e4b1c6b4499d83da23a24cbc79f074524c606d81fc925b1dec7e749038ef6240c46e43b792620edc0408043132e24b41018b3a925b080c4ce84b5158a2ab41fd877b011e12ac4968af913371ed43b1805b0bde1bb44cd499d84062cd24cbc931076e265c1c78b3a932f24c41db8043132e0e3c5628aad045e0fd43d5877b11b222c498d844b1619265e59a838f83160e3a498c3b71262080c4da493193f226741db80430406265c49883fb0f6a1d7c4568760926312ac4e489310ef6016c37686a70d524b1c54849c98ef612ac4e4499784061ed44cb8ac693f30efc4cec3b7040626744edc6a7156926761018abe915b275497a435188261d0c3a583190e5a041c3cf835104c226aa41ec64f2636111427987430e96024437683210d7e4aec17343bb915a22f435f86ed0e850ede0408043076e0eec09783fd0ef60f144ce8e55183208bc733883d19e9264e672837e8fd31ed483a87e8920722544c947e98eca07cc88f80e113b61d1a1ddc7ab008602041db812f07fa1dec25587e9077627e402d88ed0dda448c4578891120608bc98d837f08960d6c6654903825e240a4fcc3bb13d30eb467649dd8a6619121ddc3fd0ef612ac4e483ba92072fcc225856b0b8a1d0c2998c0887771eac09783fd0ef612d404783bb0f6220346bd938902fa063c52e819f223e44e21ddc3fd0f561dec25588d911860eec72e82bd173a393c073c26101cd1fa60218081078a0ede1db86c399221fa464d43b7947e12ac4ce8903076e1b0a4edc31d07c50ede3bd84b5011e12ac1db94051d62016c15486ed18ae0fa44d6899b831e447c3a243b7876e0ffc4c5c6a717550ede3bd84ab00b61bb43538c4518460edc9638b50926714cc32046c38956240c3bd84b5011e266c5d88c4f07fe1ed43b187650bde063c46c911f11861d1437692f90d85240e4ed83f90ef6016c376893313121bb4481898a92671bb449989891939276e61483b319290d361a6833901c1265e4cb92f493ab445c4d549c99d62269615492f4933b4bd43da8997a22e1d7c4d5498b87f21dec6358c8b03ce171447449898a661d0a4c2cc8d0dee3212499c3f90ef6171c0f3890311d124a626b89d50cc51d6604a8758810303ac040492780a202c248dc4d512360b9a491c3af19b524761d78cce922b1bb448a491b8a3e245619087488eeb0fec117844d16761ea43bd88dd11da2254457868f0cc62ce43ab87750ac9244e226877b11ba23b4758887f115e135c16c94068eb31dec117844d0eb2135c1bf887d0eaa2362487c43f26e1220609783fd0ef62fe46068c1b089a1ea446e83af112a2f142b585690b5e16d42a389c9180d21ee3d58e031bf21f7646c88c305791ebe09783fd09ae21ec4408891101a15a494b854702fa17ba175c22f06fe1d6c48742bd8ca21bdc35f409991ba21fc26b844718c502060408098816724544a180b3126502060218915128602cc04082bd0fba0bac4998b1e85d70aa42558203154a2c6c1fd8d1e857b020402182a90f5e1df41fe82eb0efa445c15483a709560af23d7c4ab00860aa404082ba85d7300c7108de31246385215ec7ab07fa347c57192cb1c261bb434442bb975e0ffc74340818086445c15483a70956020410182bb1676080c15e8b17166a1ebc55642bd8ef62adc54c8abf089a49fc46088c5115e21fca0384d705be247215dc20301021dec021911705520e9c25582bb15862cf45558b1516621ea41fd822f089a1ec446e882f10fe0b84269832105d50aee15484ab057a0aea3b0c3af15350af63bd87b50ec61d7c3b085ef03160af468f83fb0d1e1a1c55442bd954e0fec5718ed923162cba15dc7b50ec61d7c3b085ef03162afc34786871581020615d8043122a250c05982a9032a051c04082bd12260ff43bd891a907b1ea41ad883c92270aa42558912924b145c0704913825e0ff43bd8eb10f6a30446f980951cf10af62558a3f068e1dec25594051d623252040d11705520e9c25582bd025e1dec0599117074e0202073c79f135502061fe8413079e1ed43b18e6b1d4a3a747578e790bde1ec40318505010205f4406819f1d420ebc0e080e7061e49a2487c5cf0acd0af651f82bd068f2ecc1ff8912857b0d1c1ff82bc868f2ec45d6844d24fe231443f84d30d52147c3a5834b16850af63bd8ed91d621bb434482bc85771dec02180b3222e0aa41d384ab05760d1c4878d83124a315a487c77b124e0fd44878b3b1cce37f472a818b036a1ea422685ef024a23742a38b18921f3ac47c98ed9166a192c32886ed0316243c7274927924e326a1a3c2bb00861dec48a89430166445c15483a7095624a44c2898917be36146af8af51af20fec3d4818b036a113446e8347024a24024c4c77b124b26241fd8bd717b6249454f49899d623e4c76c8af30c961944376818b121e35da4c2cab31267062c69449298576010c059911705520efc3bd83a7095628fc4938bb315860fdc0c581b511ba17bc1a38125112a151c2b349278ef624741fb8bb1175a2a64492c44d24fe062c0da88c10bde049444885470ad1247676c8f931d621bb43258abf057a062c487c68b0ed217ba15dc043055212ac48782bb1ac2360c62b8d7b17c21ebe327844d24fe08bc96e86628577010c48794050ef60aa425582bb0f5e246e60c8e671bfa) (ReplayFast.packedGroup 6 0x193c04a822f077523fe3478dfa918337d442d8c128fbb23643d8887d101a1f72230c55108c1228e1d78cd691031e743b9483d878a20f2230c57325ae10cc230485b91ba0254405887f0fb921064ed8abe907b0f2c4844825877230823f4c0950fbb135c0d187b3888a04942bc47af98de02545d8478b8f3e4f9a3bac55100b201542bc47618dee0af48a8932c8eb31b9c94646fd8d7e45449d745eb86d20faa2e8c2bd22a20d1a2b2c911116515361e28e548a9716bc49644df889a112c6c944d58cbe43421e1c44d12590e362e2844b0ac90d461e58c58868f1bdc3c587ba85cf0ebc5df41a187f608bc47688af2636112c6ef4147875e2f22059c0950349010e68f8ae31ca1002602181470012010c37286e7095602cc1a383511c42378c3d48b1f1806025470a822f07f61df446c88dd105621f440582e505ce135415483210a3e0fa40be81a103ba19147069281084e35921a8c34700861b9c37280b300120e345918d2508260d421ddc82b10fa230c17384d50d7e0c8428f86ed0e910ede2c38f6a871b0e341a383fd0f561df40218009095638641db822f07861b946f343b78dce30121c6c3470012010c1fe87ab0efa23f437293a70dce1ecc255838d076e08bc1dd83c3812a236402d882b10fa1bb448d43bb91fa0e3448e838f0d1e37821dbc7b30dce4e9c37288fd071a1a9c5f3438d87fa1eac3be84ab1c36239c45e82bd1c260e3c491434780861b9c37280b300122ebc51f8c6d15720ffc04a8c770ef21b9463684ab11b221f426b844918b90b8e08189648013010c004814781d6026204dc7ab1225026637293a70dce023c3e480d70a2e1c5c34280e081270d6c66a400980861b941d386e7095602cc0048093167a2cc45618aab0eea2c52049c6e50dce1dec0498099025e0ff404d822f028e37fc3d488dd11da2254891837f0eb6159c3d38dfc828f0ff409787588137220460c4099947e0d1a049c77b1bde395c6488c0d012a1ea409783fd14a2236446e817d10fa202c44a92eb09aa0694716851f03ba4bb43228e38801312ac3d5809900120fec049891300861b9c37280b30136026400493a70f662cd42558b3707f61dec3d588d911860af459788fd01770e3c563409b8126026400480430dce1b9405980bb0136051a15dc8b910d5051e04a812f07f61eac3bd88fd0956236446e8a51105621f4405817d09aa06942f783e9037603d421f82a9222e250c2638ae305c60b940a384f527763d62049c09900861b9c37280b301261b9447e8b170f661b9c9d386e505761b945888b130d1e2c5a15dc38f1081024e04c800900861b9c37293a70f6612ac04982bb045e04bc1fd87ab0ef63ac447682a922460dfc1ac83e285770fec3d5877b11fa12ac46c88c3057a37cc1d78ded071e3342049c6e51bea04bc1fd87ab0ef6380c46e88ed112a448c17540098132010c37386e501660aec00480430dce024c5564227920222ca049c0430dce1ecc9d386e511fa0e3c3b04009871a0edc22680430dce1b9405980990576199404d872f079e12ac09783fd0f5e024c1dd844d0f561dec02d88d91d62237411386fd116221f444a80092326501c269856b104a08b445b924e87770edc2558043071a113404c87af01260ff409786e701360f3c4be8227889a1eac3bd805b11b23ac446e830d1162225411343b780861b9c37280b301320aec9d387b311fa0e3c5de83af17f50e3602186e70dca02cc04c82bb274e1ecc47e838f17820ebc60842bb81361b9c25582bb071a0edc554869115410ede22686e7079e12ac09783fd0f5e024c1db844d0f561dec02d88d91d62237437e86f7116222544b98227a80e15a4113930b0a9615348c743b78dce305c3488bf4871b1dec37286e717ee2ff455186f707fa016a15dc7ab0ef61b9c6098aa718160ff43ee40998f56010c37386e5016612ac15d8099071a113448982df24fe0b6c16b88fe85bf113446088c5115e21fca0382df09ad0e36372838c813331bc55f83ff012a1dec04c438f8f3e023c9c492f50bd6250c99c84df00690aee02186e7176a010c373898b176102ce0598a2a81d7063c2f787690f8d010e0758042810332543488c9880870edc02180810576080c1a8cb2315da0f0c7fc8a9285770edc0218081077e0ea459180ffa7723372040c38f1571010e1db8081096a010c07f85330c8a023c25582bb07760ff42e8883d045e0d4451887e91ac90d4629984ab06a120f62998645145a1fa46b145d18a6619144b487e917b10eee2998645132a1fa462442bb87f20aec7c28905077e386411783518c9e0eec41e42bb98f60ecc1a88c24855b147c47440ff8956010c04083b7136a03fc15683fd05750c8e2ea8e0c85770aec70a8e1f0d4e368a15dc77d096a023c25582bb1c3228dc4cd8d6685771df41d783c305763ac435382a925ea32f215dcd631ff22e22156c4ab00860edc3da82bb0eca4be207fc85b1f0a0fe43be80ff055a1ea446c88b1077e386411791b126350ab66028bff0ba22f9a07fc4c90e5e3e141fc89050efa1ea407f88dd11b222a445883bf1c3228d4707822f1d62016c0f3863526360ab437d88e90bfe1ee424c91a90646228a482c3bf1809216e1fc8c7918ee31d463d89b303ce016c42d85d118b9216e37687a911ba22a43d8885b0c6e44cc28f87b9120a1d224dacc7d1c42))))) (q (q (q (ReplayFast.packedGroup 6 0x2ad43b8818b12362312271c579036a138c4834aed8eda154c47f4aeb8f3a1dcc573c65527c92b8e32b825b0d0d2b863f4803485bf0ee416f8c26948b0ee45ae49c988a615e24d9c05908b6228e0198246904b26cc0d047bb8772228c616438f879620921a3c94313910b6e11c8241006906865588a43013639746088e190ef62ad43b887650ede0d8c1b48c9507f61f6447c8ced0f1e39540c58a4d0be617dc1a38a450f76393c72c86ed01ff02641d3838e81372ac404d8ab50ee21d943b5876f06d22f1c60c864f12f6307c0c58a4d0be617dc25585d1182a44941f3831d0552445c16d868b183a02641d3409b81fe2a4c5588ab506d21d941ac87710ef2290c0d0809b07f608bc16bc7b1108604b41bf409b9862326c327818b149a17cc2fb84ab15ba31cc22682d701352b7604c8c9f11820b6a0d0c779148632840d08e6693b71b94279487f889a089ca03435b8ab24c2207fcab1180a2a4c63d80ff14860d6c1fd818b07ce0aa443f42dfa5ea445c45687a113b50b6e3788a4522a21b0216bc2df0d8a0b5c16d4ad38762356244dccdd0762359a2c5c89b0b152b3e255927e958f1c5c88f890101c12b0e226844b1b2924a6226844b1b190b6e16d89289583028c0db4abf86b61e544644abd8bee37aa2d8c5b105d921e6290844910f12aee1c28055239d2aa629288e895032a0455488ce95731bc455c487f845e21fa55cc64f0d8123160c58a4d0be6231450a44e589ca06ca55bc8d90c9e4d5255ac18b07c92ace03591be9563062c48d4aab8a923532554c22522052a9e274845a8b9711342e54aa58f2a4342551c1b10366013c0a24a9b863e4de254cc0cd0c4d2a4e0c594109523174c6d34a8381ba14f2540c2a9251d29de19283f726a129c62ac877294cb22445324a69882e37aa532c567024a0e1252bc1451461294645c86b6948b1bc43c787ba94871ea43d58e66947f14542634a358aae23fa519cc2f18a928c60d881b501f602b2517c61b263d28b62e485cd1b7d28a62ea8e10944b47ac8724a1da80231ac1de8d58918b033c4624a158a2a189a507c089011e0314069934c8b97152449645b38b662b9c2ea93d71c1116ce50785cb0b65283e9ea8e048b9716d42e58daa93f711e434449f981160f922d9cdbf0b6638aa4edd3890306055c1ce49d580ca01a415249c998620ec462b49b586c626ce09d838493070ee44c1499d8bc615ca4cdc3e507ce02344b94995811602341f3498b818a033c102935c92fb170c2eb8daa92e70dbc1b8803492d3022c04481b492370f9c1f2808d0ed6246a4a1c3bd128525964fd87c692870f141d68cb8924706c40da80fb0409247618a82c8923744941f38913863a1f12114c3e304521dca488c3ad13a1242621984c6920b174c4ce487989a621e4319490183ea109247fc6870d06231e28d8478918b036c89248c185520f9a451d2f50f42275243fc77d11da2364891882b06fe0b94048936c8e731ee439c487b806a0dbc9f3480990121a843568dc49013394c3538dd48a9b39c406b404382aa16b2004c0090efe4ef42a885ef02fa286402186c30a9a0f1459d454d8a9a0f1460c454d8176153411783fd10f60254093880890f70f146fe48098efa068c3aac809101a448c3d8875506fd1ece1fd822f0f65216e0a68f6e90830fec55647e98f3e195c3b947dd809e1ebe07e80a889231e742f143bb878a2b8215ec76d0ed20af21c7c3e50ed61a0215ec2630d1502ee3bf80998dca1ed2049c4a3093a124485a40438f5600243bf84ab0aa228642f7817d0f6a1b9c3728043012627bc5628c73176a501442d4093808600242a8877f0f6a1b9c50c87ab09561df40498aad166a0fec117864f11da347c3d782a906b64bd456a4093808600242a885ef031e1dfc3da80990dca1b9c47e80bb057a024c3bf87b50dce1b949d38bf307760e3c1d68bc687771a4460a40938012010c47e877f0f6a1b9c37285510bde063c04c80bb057a0ff43be93a7095608bc1dd864f0efa15443d5877f095623b443d87af071e024a3d9c8ed0f5f448c457837f0f66198a15ec5510bde1dfc3da86e5274e1b9c0be88fd095630446f98147057a393c1c789e8828f231c462880d10fe051a1bbc3ad19a902ee2558c1f1c06397411780950c9e24a42248dde8087002450c80431082010c00485510bde1dfc3da86e50dce05f43d584ab0176262c25580090f5615442f7817d0efe1ed437386e501761ddc1ff88d90f6221f44068377028f0ffc3f440bb8eee2ec43d78c6f07fe1f72021c00900861dfc3da86e7274e1b9447e84ab1432051c05d88a3071e1a9c1d78acc91471a3c55483fb1a3e1a3c15492f5075e2b4a05dc7770f561dfc2558aa707f6236446182bd01762cba0a3c5510bde063c3bf87b50132286459b86a7161d010e004804307fa1ddc3bf87b50dca4e9c37385510bde05f447e87ab095623643d8887d101a0ebc0a3838f114623041dd86a7177523063538cba91472f043f48cd0828f1eac3bf87b5075e1ddc1fe88d911860af43d8880d10fa1b9437381471a3e0aa497a88a307762f0a451c3af19a5051e6f687e91815010e1fe87770aa217bc0c7877f0f6a026437293a70dce05f447e87ab09562304021838f0eee12ac0a388a280871dfc3da86e50dce0ff43bb804305524bd447f8147828e0eee1fe87ab11b2) (ReplayFast.packedGroup 6 0x336e1ae83ef07b5291e35d872694830e4c8384a3d922226b24e1c7a1272d266652383b9078a270c4cc93970f3e28f43478a4099b31b9c1a2874499af1e7c9cb4cd386421082626d135049131066268c4092ff0c1c4bf430b838a0c2a60fc6df183d333e053925c944f1b845134c218f5230824f7c77d13dd0a8608982a0996b00cc9934c9d85124e4a64dc08726d1325e1c893f099230c143fb8839135d323e3bc87d8991b1eb43bd83ed06690d0e1a0823d054d0cce1a1833301c1322602b9242990f04a49a24c8580ae444c0a04c7f847a0e0a63ec36707091c560849180883b0fdc192841c83ef1c540fb4c79847a440a63bc7c50f8e108c2108c7586324caa638c1fb084931be30586448b7f079c31a43238b7e181c2e7832298db032c066872898cf036c06e872898b31b5c0b6868a98ab022404784f098a7022c04785f2978725845e18f4698a32f5c2d34ba996aa2ea2627c9f70752274a2b1c4770e22158a625c79f04c223fa07cc0f901592c9687a81b694a72c9484c841b209d0d1e529834698931dbc3b383a0988f19ec3b94c3b83f206da61cc5ed0be6498c0eb80e0978b1e7c34341b3836e06cc08a9312969f2f146c44a718ab2110a495c7a114e123d647a892b169d30be1e68b5987722d6260dc1b7036604c460d4c2d86c24c22615c2b125c930a615882e0984b181c9754c218f5a1eac6a14c1f8e121b5a568c79d15a1306e0458034983305b460c4bf5811e2fd216ec2dd20fa3eb416c906885bb306c16982dd1f45306e7ca82d520c52ede2038405176d28d63b48a3498331a2452b90fa962306245884a898aae2a224fdca5713f5305e8ec85f098270c541634a8381922a0a606c1d502ad301e1dc8cae9807036c8ca4bff84260b325fec3b5078230c25fccfcb02e2057c7804bf783aa046c0aa4bf5886600d25efc0df058d2f6e2bc8bd98ee20e125a7c3c5079a2d3a50aca150be52f5e28c847a978b351c2008cf8874b0e941ce4bc3890e3d2a5e0ca3f0be52efe0c285ee96bb1d2c5ae8744963b1e7c5aa877295232c745484bbd880a3292360c8bd0d812ece2188b8a92fb17544be4baf8746047c3b94bad98860ac464d4ba98f422b42386c6db0e1a0b1a5c7c13100692e2e1b2836700692d561b58b549713032c066872c96bb144429e4b5586da00d25a6c50f0a792d0e3968748967f0c7c1334b3d8b9e17546ce4a919a12102c65c4a2d945a2a447074b398a7a1d1a59bcd410dee34ea597c7a10ab60db43b94133a18a00d4099857494532cbc67f8a289663029c27748c58ee20e7a1a8cb3106a22312598cd89078a31621a8c3bf06a12cbe6ef8e250b8a3922592c415082e4112590c7a30ee523d647a892b07822dca58fcb1f07620f1c5b04b1f99720ed45b94b1d880e10146564b1b830a17ca58cc293051e0a0478f4b15822e04643b94b1386da0e7a316c4050c592bde2908af69623157c2f74b0f8c26054c2d64af7888e171485c4add949a06ac558c55d098d168e2d185cd0b6e36d244ec0290ba116fe44e8da30b7e381a552c6a11b652a8e26e87b494af1e7434145a39c1217046d3409b8b46026a460d01b1df6123c80b45a3a56a03fa1c7c5a9246a168a04dcab51182026c1e28369071d294e1e2838e94671a845f849e9831617ca4c2c6eb2281250e6998c9a91834ee44604913834e0f9247ac92b18ad23166de8ca09183026c1a348bf8c82192430a81f090f310c423e47a592f2327a3c4c2a522d60a7a04dc9b5013518663488e6089cb1a9c35486a116fd026e07f809b156a1dc43b287b50f4a03fc04d8ab50eca1ed43b881f909ca1baa04dcab50c322ad41b4836301361e241df86a114651e2655a836301361e24760482585b60e0a3ddc3b9196d0bae22682ea8f4b062c2f993a726c607e4526860d0c12448230cc76501321862272c18b09ca17ca3c4c36912851bf63278aa48c330d8c1b8877101fe062c52685f30c12131c00f8a568ba300640a289688a6b182c52644e38dd61ed21b7c40711ea18b20c1c18307c90bae2258d9685cf18543e442dfa53a1f0a0d0c91307c5063629a853101c103fe07f8ab5031a0da41b183b9078a30a20c6c0ff031a325455a836901fe27a20c6c363104903fe55a836306d20dbc07f818d190d03fe0d080ff06de2ad41b1837105bd06861e280ff86de2ad41b18c8b0ee203fc6048359161d03fe0d0836f156a0da41ac80ff05ce193c3d58779045e0fec1d788dd11b2239c4768cd90f4a225445887d32246158417540ff83420dbc55a836306d2309c3c48ab1191a193c3b787650ee2062c52685f30bee12ac3508a5319121bb407f898486df138c1e284e306de2ad41b483ad19e9138e55a836306de2ac464d87710f7623121b7caf710f22ad445f83c50ee24c7c30c818b0be6138c25585f723ae28bc327836906c630cc37e85d10dda0ee41b4836313020dbc61548bf90f217540c58ab50ee217cc2558af7263e17dc1b18371154644fc45288bf118249fa1b7c37106de1dbc3b58139006a286623a868092f31a8c635487995ee068455a836906c60dc41b7876506b21dc450c818b0be628bc2fb861909c604e456e84ab0bee4d8458789791d1a00d42d784b917e621e45fd4b0f8c9e1eac3d9c7790f652b76255864f135a30c46508e8d15ba16bc639887918d52bee39b917295ef)) (q (ReplayFast.packedGroup 6 0x252c9ac807e8463034c067808f0116305a072c01501a600b40458c2508f1016e3bc805a80db3cb44a58198802b3f04539866504963cb42a0826f002a01b4044808d13be0b644e98231055631fc0cc897b13ee10041578a7f056203947cc42af811e02349bf40e580720394047808d210649d484042ab8ed61dbc3404231802a01b42a0824b05b2274c79689df0f5a19941ba826f011e022404686ed05560b444a5823d13ee0bd417d8a6107da10041a086e30dd22a1c53f86a3055e08c41598ab6855f29840448f9108be19847d7423181ca00e475f87e1101e08c4835927520d90aae9a489d313be017406880c5011e0224046808b033225ec4fb840108b22a1c1aa8325206e41ec84a8fa9212e403415782ab09fe10bc07280390fe111661f886ed011a307c3878a7f15160ac41ec88470f790b6679689df06c2098463f8689178a0a94151897b0dda192c3298321044a29fc61482b10d8220a2125c459002a15040368edb04960d0453082d91e0f0984152424b88b200542a0806d003200ac7e3826104960a8a781d17921853b6e543902314c1313e24a93ca9027022400c808d0056092417a4541802a0a4c4ab40158a8200522f5c76b282d1506062922e87cf3d5c3308f6085b33efc5394015802a3f1a116c0d301a2023c046854082233c7435e8f2680ff29844ab86a5150d01068b68468802b0f9c5458f0900c60344047808900fe0234015808b045a26c4a0889df0bd6274c9a4840b1df23b6c79c8f071e5204441ca842f1e4209941378c4f1e32010410682d9002a204c1184c4f811a3ca40448edb052a08f479882d512f517ae530879f1f963f3a116ca6100320234015808b06ea313c3cf85eb1f96277c4ab8249045a3c6478183d71e2d313e1ba8a61003200ac4e983a913ee26543e789df12ae0924205822d1e311f3e4ca928303310f9e784808d01161e5c7958a1b0f9e298454386a512ae3f2c627928307ce06627e5c2610d0e1dbc1cf47cf94361e5c0458a6114fe2a1c4d886a52822255c3e7894b1e9a06623e7ca870d4a255c351866513ee3f2c045941113be018c047808900fe02344e9934908023b6c79c8f071df23ca427f842f02220ac4159846912f6219411e87cf00823c627e7c9570d56285a7e5c36101a2031454386a512ae098463f835505493cb6046808b25a53cae3cb86531e59116622c89d29e13022c784808d1e56008401680191e6e266c1eb89de9f8f29cc7e0ca611f7f1a4450b445f805a00649b0845e9f7b09841a0829e9f7700c42ae8e918be63a442f64fb588a612e492e44b5896a18242f64fb1847a0bda7d1cfa318f53eb61dc8cc89f57146c8e84fa7a6b206627d2c3a919953e8e2268c729f4307e43214f9f85864bd27cecd9d025e2c0a7cdc26d05393e5e3bf87811b4e31ac7cac12f16193e1e1df8c5e9f0b367c3508da49f032c8c0968ac49efb388c3468e1c9ef70554017826c8e8b1c5c3a24f73867209741524e8d825a32624b2c0f71d19179e1ae82b107bd0f860e981cf12c908a61f085e704513dbe2c890fa9e9b0d848c44f338be64fa42f64c2987e230a2796c7190d013c7e00e91fe9e37013c0584ba9975200d2782ca7926f6108c2108c758a3a31d2780c7990c4a1f1a07cc0ef05221cdc73f4047808e03e2776d36b0bb23b6602b857287b3102c1af83d8983f194c60f4ed38e1249aa766c3911d993b4671985b71c393b361878254918b1da44624ec58cde3882760c2d1079e0b1a6c0c66f061e4572571c79d15c637d401a4d039b02340c2058cb2813b141c04e4ebf81ca01c275ec7230e4e14743e34eb9863a0b3a759c50d08fd3ac6130829e973f1904084864297331dec3ec46af8532107a34cc6990d5e2e7c5cd869517312e7e34786a1173d1abe34e86a90d5e393234cc69917022e743518ba48d331a646ed8eaf8d56396234cc6b10d313aa60b1817502f23c02752d339058d3a8621b845a9d3b042c29f4e998192037429f49098a16242274ac48f1f8d3a4e0c98e8980363a221edc35f07b53a460eb81929d1f05bc0ee8fc3273d3a36183914b12fd3a2e10682d3260d37a66f4814d19a93a26018845a9d0f3d7c7a88f531eb2459c7ad4e83810a0c04169914c9cff0c041964a41872a2902738c10500f9248e49181d10361303608d8c0c9cd701240a24e5782b6056406492149c73144c21c84809c5b09148e78e2986c201541c24e278cd64e1440f88bb0d6932763378c9d08d1388693c8469049b003c009824c95df07b40f18aee9c3710cc51f47078a121c1a708c6e705ed383625e85f29c0f182c2f74e05822605626ffc6091d3217b2564cac9251d37ee27b852a9bf301641254df58caa11d43434def827644d26f6c2252475378e3b8876b0b4d378609d92d6985b1e046164dd584c21e7c5e286830a361ca418c84209b7b09841ce4d958ca61a0a6c4c4c50bd93616860829e9af301645fa4d6d8c36498255bc779156d23a63d681e307e623a26b5c1cf011604248b14d69839e064a6b2c0f723891fce02e87f29ac7132c9ee4d5f89f2160c9c34d5d811a0c6c0704d4389fe10bc233422185960b1c11086d49a67072c8fc4d2b8e161d124d6c64f0f65244648889ad272a26024d6c911077226b2488d395078a2442694c0ef00e134962938ffe9a1705f466d4cff8ed62ad2672c6d3098d) (q (ReplayFast.packedGroup 6 0xa247ac8f5711aa08446264a8b820229fc27c810f08d2119c337857d0b0615fc7ac8f511ed60c7c0e8851d1f6d043e00a810114fe019427c886910d645b48829153110e2b640878f5d15162a3a087c10100ca0c6463a80e123a23dac7af81cf1ea2043c1c98d3295b345b4443886b22a6040453f84f90a3a3dac3158a8f1eba01e403a8f5704de0a647ac8a95992e3d7a547c0f70e6e14ba543c1df1eda1cdc53f80f7150e147428b8f6b1eca15fc49a90eb1a852a1e0ef8f6d0e6e00540808a7f00ca03dc27c8a8710d645b48a988870a5e2a2e3158f6b03a6038417f831d063e3d6c7ac820f0cde09f41284a878856040453f84f91abe4e1c2348f510afa19bc0e88fb7063e3d6253fc48f09063b5453dd1ed1ec129ce18e85170da63fac2638033277a0b22530c665010e3d940428f5b1cf2077c3378f6d1eb21b4c7f593bd222d26be14684151cfd25fe3348f6107ce121c98282bb85761ad2439c42f11ae21cc8b69305090e12547b090d91da925ae24690fb1ec5242621689171ec1237e04293be9197136c48447f989b63d823c9c001001a1e4a2ddc66503a61464035867d1eb20c0c13e80150b76471c0708f6702023b5425388b70ff23d9245bc08709ee1fba3fcc51903a601ac00a85bb01c2040476a90fb0b4217ee0b38f508b7719f47ac827d0cca0c743898f5f1eb620548bd883521de3d9c39b89ae83bf29840ef828f12fd077e1478a610cd21234183873501ee13e40318e771cf60cac1fb81df08d221ac8b688b91142221c35a86b912d61c142978c8f11ce23e445e928710ce10242ff90fc83bf1cd418380f714c20cac1fb8669091a13e4031800f03be11b4435916d1172228444388670d721c1429784090bfe237a0efc00f0e6a0c1c07b8a6106560fdc334848d09f2018c73b81df110e232c433852f0e0a17ec3c684091bd5077e2158f610026001c0078735060e03dc530832b07ee0b44334848d09f2018c73b8e7b0fc645ec45b807104a21ae476a8f59009a29cc7ab82d31eb6445c35d896b10ae21bc3fc88830a5e077c2fd85bb226529ce14b91ce94c319a424683070e6a03dc27c8835106220ec8b6886f11164c14236896b0e0a35942978429085e17e435d84c91eca28fc7b54a5990d61f94982800700e129261e586b894730cb420d8f54945b0c4c27e847908f615f42d085990cca3dac7b487b9039a1c144ba889f1199180e7b690d721b615f42d085990cca3dac7b485091ebe0c4c3dc81cd0e0a233444f86030c524afc4f84a09a38616b24fbc9f71e8e123c85c49f7890612247a749f1945a175c59e49ed870644d44f5c0550281277e1588ab693af1b9c1a08fb0936f29ec6bd49a79a0634f42008cf2934333bc6be84011a71267e4cf8cb1081634024cfc407080a329a392cd03080e1014654458d8b2e16343b9459f8b3e2ee45e5840b17c5167e5db8bc908022f4a2cdc59b0b3e450a135c72504d526364c68f1302ce40024c6c17b1de9261e5488b4e8e4b1c94153498382a625ee3d085a692e319f4994496982ea059c7fe496392c63fcc2678f6692c713442658f64895b03c4256893492b30a245bc494ba7ee393a4a2c4f90c62122c297493d803e11ea442c4cb126a1af44428871095d24d62658dfa925f38cc3548b92922f013403a490d86820d143c088f4909b0c349874847831e5042409c3f91f1d1fc63848d948fc30a241498f148f9f1f3c0f681e3151d1f3e5b681e11529048609081928f7b101c5de46c187f20fb456c46998f521eb468d464b87ee0fe455045d19f863a3c773456782064f4a2a0c499217d11662a7888085670d2c15341af827625a2072c3ed06be1004812407f8a9216d42b3401580fe005407286a70d4228420cbc77703c22374405819e81cb005403f8a590d5a280a03fc0e50112022c03f8021035d01fe0728459002a0234010807f121a065c1e5898d26b2256415989870562269c60f899f0d1e268203fc01501ca00841e5807f122e15040cb407fa26a01fa2a0cf2d13ae02342e885410c96307c15889f08ba300549ac85d1127a1aa44f5464b802a25c44b186a9255e24d22e8c089011a1b9c7c44541802a27ac34789ec88b30f1400a42b3802a022c9c483c51305092e1f6884c80ff3cb403f40e5811e00a400c808b26c203940a085f30ee20e1406780c501ca07f4045808f03fe17cc3b8876d0ed21d8c2f8863d23b600a461281571f9a005406980d1011200b404682b30f6a4d6437187290496204c17a87cf1baa0e8c240829708b1092e9ac87710ed20cf41d0824a8567039406780c503fa022c04781ff0be61dc44fc8769005230940ab82b288b3443c9918a0881cb0b6400a80e503f20ee41e589b685b3033c045808f0be61dc43b48029055f475c0ab83a084971db43b480d100560994341869881cb022c04785f30ee21da4067802923ae055c9b080c5040a27e42e883a100ff01b44a24015819e03140478029011600540728a4926c2092c16c82af03fe475c2f985d102ae1da43b88f2d00fe0ace1d08198855f4d8451c85c90112022c01081af055e078c4974021a6c20084044802d0052006401582b285b329249b08a390b92033c01080c5011200b40148019005627dc10281ed055e0ace0a08c1b02890abe044808b035e3f5c094892e84974d84047808b0bbe16342c885f480ff) (ReplayFast.packedGroup 6 0x194337848708561414234886b22da454c44388151eb60c740088f5103a2474438a85171ece3d945288f5d01ee1cdc49a40119eb24f7c137866f00f63da48f68f61090e10ac5308f6b0a0a11a4435915310d244141ca8253002234ca03dc6b727be09bc7ac8015020201948f68f61093a01ec7b385110d723d8c21583091eb60c747af91c723a23dac7a88505072e3602184cf590d723d8c33786b700f63d9c8f68f61093a4f7c13780150202019418480db1ebe160440a8f51103e21b4a07857d0afe056c6068f6b07163d4c9138413103116061cb91bd103e21b42c1940e86133d6410783090552144438a91c723a2160203dc6b727be09bc7ac80150202019403d8f630a3628b47ad8309041e1e9c07091d103a616060e78f511ed63d7c7a98e870b020e5c3fe88f30d7619943db872c8f4f1adc9ef826f1eb20c647af8f5d01ee1cdc1c889bb221646f235cc6b70a364f7c00a810102d63d448e8916b06320a7a35bd1ed1eb23db433593df04de3d8435b88511ed212743d386b9116a45647668f5e90a33db435b8f611eb24f7c13791e110a212647b3863f27911ade7b08f590cd64f7c13781010e5e1cc43998f671eba0a6c7ab83e7270a207c43688bb0d6e3da4530863f1ed6437c2848f63090e10ac56c46b7893a1e9c35b48519eae0f9c7134811803e01d23ffc01f21e5022e045816b1ed1043e0878a7a82971c547b6873312fd002e7af91ed00f20f9c7ab82891ec2040c0a587ff1ec6002c87a807d0afa007c14c90fb21ae0e74276896319a11ffe8f68f610a0a10ac52884871ece360473882991eb1002e03c8f570512040c005807d0ffe0a648a993f11eb11fee250837388f610c47b0408b811608d60b38ed48117105418283210392040453091ed22d643cc03e8f6b1ec23d5c00c801f01162144551840f01ba1ee423d8f6d0cfa0a7a045c7fb10c2002c2be90fb21ae3d947b3842d1ac5002e03581c900be4dd497b8f5302c6059c086800b000600447aa8ed514c247b40e781011ed645ac03e8f5704de022c4288855102245ec9f88f5905323d741f3830504660b4c7ad8d5d09ea14343fb80f71ecd022e0b38ed502c63d54080807d04de43cc00f801d22d63d5c0e7808b0392052c73c8aa31eba0a647ac839d061e0f9c11a8375077a103c20687b9079e3db41b9923d118e155c3394aa380d60c841828415081e1ee47b6851b247a038412f829e945b146c0808065011a0c747af80e123a20c3c0dc81cf1ea23d4c1cb8a2d0ffe215441c915304e63d5c10980791eba09e420a8255081e103433287b7079e1cac163872f05a20ca2516d3750afa43d4514c01f118d0c8e1eb818083873db439a84fd01ee199417f80df0afa0c8c7a8805f0392053c7ac831b1eb64cdc45087010e0a1af43dc8f651ed616440e1414f8392017c1cb814f10ce45848bd801104ad053e005800d029d0c8e23a8a2c838711d415483231eda15f4332808505fe032c2d086070bd23d447a9805f038632747ae8a29169a28fc7b386bb0e6a03dc8b74a298cca17a47a98c9d1eba3da404282ff1cf213245148aa31ecd327617f83171eb23d7c10783970ff928a60e1805f0e6a03dc48f85d30a591ff612b87fd26e9247e39a891e86473db406f80cb09fa141c2848f671ec63dac2c88f690646307c30385428647164495f86070c3628a437d83231bae39142e28e1e992f06fc7af4c4d82c23d4260dced5020e05847aa4c1782aa3d425f1c17b1ed12f4e2d08f6a979313ec8744bbd8da617ca5dbc6bb059d2e4e032810301c12db60b18f50969f123c2498f670c723da25a2c43921ad2cf6274930c8b3705ec2cd4ad988d24c14332866f1eda3d6414c9301167d29868f6863b2791191e0dc81bd03763d447a985950236055a2cdd1971ed10ede0ec8156843b1cac3db8600843739e400e8033043a086c1db8219044a0334080810502063d7417a82191eb60b4c7b48f671eaa18c40198e7908f2166c323828716890ede2c68479019a01d215dc211052e099a087c42b14fe13e400a810f14a219847ae80f70e6e0aec3378f59063e298423383b70a2e3d9449a92ab1ac50ede080806523a203847a881d3076d298633080450856219442f8d631eca21b43f3886b117229fc5458ed5021e294428b8f5d0e6e298435a4a8b81e201c2530c6691eda19bc7ac831f00d221b43f3916d002a13e403180f724da298476a810101c206e44338a87860a3d7a15dc2bb08d1294608791ed1ec210ac0808a7f09f201e47ab83e7008a0a2464e8f5905320b8c03a92bd003a2cfc332846916a621ac1e28a50821f47b47b0842b1eda077c3988f5d00f22b647ab407b8202019403d8f6108562a1c5458f5d00963d5c0878f6d0e622b66144897e821f0f9c7ab8f610856118c2d7801514fe13e418c8c751ed615fc233886510be358c7b2851723a216ac6d6407b802a04040268a8b001e004c2178f6515b2043c28b807b0cde3d6418f91d102d63d4203dc10114fe019427c846d0afa160c2bf8f511ed6074403d8c0d1f6e31d41378f53063e3d747af81c51eb203dc9c64ad9809a16bc53f84f908c63db40ef86691eba1e9c56c846d0afa160c7a881d100f6055c14c811f0aea1a247684ad98e6219a4080886b117248b49274a8b94fe2a2c7b681df0cd24c143988f5d10d622e4927826f0502)))) (q (q (ReplayFast.packedGroup 6 0x1f440e38f6b0b2a2f8a03ec02f1cf20bfc03e83131eda0754136814b1ea2047408f805e84af3d540b08ed483ab0c4c7b6807d1cf20db40ea855f00bd07561898f6d00fa0bfc017826704ae002c99e82991eae3b540ea84671ecd052e0b3814a86270c4c7af430f86da046c1f2430d88223d4212bca871eb9017e33a8c46805700bc0058c1709fa03c433280331cf2017c15e802b1eb20c5c10c825b0cfe4de47ad8085061a1cc43fb88ab1142220c38086bb0d7a3d9428984c70aae13244b5852a80570af401580250016095c04280871eb63d9418a85131726306c07042578622017c27e80f10412219c8bd839504ad0af60e48f5e84ef0dac15e87e883ab09bc005801503aa08ce8d9821d820e0ca20eac51b07263d8a0e9c27b1a5106e628d800b063200545c9416581e23d647b1820b2706207c44580111eaa1cc44a2410f8632460207bc17b1da903d614c8688817b002c17f830717263d72022c27704fa3d5c03c8f5c80171ad476a800b04663d9c06490f3009a12647b0400b84663d9c02284f71eca13ec7b5800b1ec602f47b78f68817b08cc7b3804509f63dac0ec8f5103a605947aa40459ebe08cc7b380f1021e03d476a800b1ec6037406480451ea202f42cc87ff08f102f635b8f68808b01147ac82331ece03c405e81b9061e002c7b18397029e44b42be826f0cd902f61198f6701e2002c7b180451eb203740438083017a3d947a9843903aa3d447af814f0afa11e207ac0f71eaa03d40418f5303aa313207ac0451eb21e9c1198f6701e2043c0228f59037246da078c0f101ea1ff2087c665021e3b540058f6301ba03243ff847a821f19940058f63008a3d640dc80dd021e11ec97084311eca3d84043803f04fe1fca087c04500fb1e9c7ac400b808a3d640058f511ebe0c3c1198f6703a23d5407a807d1daa123c27c821d0ce2043c7b6421d84fe1f32087c2331ece002c7a881d11eaa03d427c81d51ea6020c0dc80451eb201847af830f03b23dac317807d1daa123c5e4872f0186227c06e80db0cca087203ec0451eb201841198f6700163d440e88f5501ea13e40ea8f53010606e47af830f10ce45ec8b680c900fa43cc1c5804d1cae3d842be8483243d01f60228f59019245ac03e8f5704de4fc2005c00b021d052e0a58ed4801708cc7b384f9008a3d6400581cf03a63b547a98f6b1ebe03c42c388e4846701147ac8281046611447ae86b51daa01147ac8079152a3d5a119c6b51daa00447aa8b6d008a3d647af830f03aa3d4c35a8ed508a23d7403c8f570416206c4298817101e00447aa81b90192036c86c90f30722105c41983e7003a00dc2068f5b1d8208ca228c0450d6a3b54411845106420a7a411c0c922d5204639f85428f4f0c3c7af4603a6720b3a022c0451eaa03de00881d10f4d011622881b903ba05d476a829902c63d747a8841b01e607540ec8f5f083e3d4c7b58083008a3d9c27d862f0e6e324432289e4808b11440ba8ed502c63d4414c8f5d052e03dc06490d921e6007c0228f6d0e660c243018f62808b11440ba8ed5052e43647b081791ed2058c7a88f5f1eae20440228f62902319f42cc8eb290030374064854281df03cc07787fd9eaa004476a4585860e161237fc5e31ed1114637f86b51da908d67a8845104691e9e11a8f508cdb037406493d100e903de13780c90cda03dc76a466d8cda08d413786ff819201f235cc28f1eb91ade0e881791ea91ad60ba8f5503a217ea336cf5103a20ca2333c5070a12140c7b18f6b1ede3d922c2c7330659160e9078f608b0301d476a44d78a361202233c0151ebe0c141898f5d1eda042c28891b288a3052c7a843d196a60f145ce439389f200f42538a8b0fce222c3f288b90fbe21bc43180f107263db43988669260a14bc29586b512de46ac2158f6509ae145443b8f6b117a17e437f8705061a49fa1c9c0dd007a129c54587df1002218c28b851d1eca3dac8d58d430b0e161433686670afa3d4473b8e7b02ae30340868f5312ba0f447af432982ea3d52184cf61085625fa15ac29903be3d72129c48d151d052e008810f82c63d52022c0111eaa105c14484870cc22de43578d508023002c7af80111ec6094c9ef82971eae043c7b3804523da3d841f3848721f2006c8f28cc307263d42022d1ed00164f7c12e80111ec6094c14b8f57021e3d9c14c8f5d002a01947b0842b008a3d440e8814a808b002c9ef82971eae3d8402280111ec610ac24383e700ca094c0878f67002a09748e38f6b0a0a3d7c0e6838b05323d7420a8305020205ac2c38f6908ce18fc432886910be214c228840f09921ee429e85111ed90046008825384de040407bc289011746747ab4011801600448e98f5c8023040400a800b0022022c7b691ed1ebe1ccc12993df082a03da129cf6d0e660c141908f6109ea146428685131ed63d9c3a48f6509da258c0e68499010e287c48f40f780160a5c7ab8f5f060a074400a810100ca03846ae825d1eb64994169820d1ea60ca441182b481170c7c7d540119ea200449ef407b9022436a008c00b1ebe0a647ae83930115002e0808f5927be09bc35b807b1ed247b45308f6b00223d8c51690f522d63d6c00f80371eae0f9c107923d118e19942cc88151ea2205c407823305a63d741ca800a802301ec7b48a611ed647b47b086b727be09bc7ac80150202) (ReplayFast.packedGroup 6 0xcf48bb41c5882a16120ddc1571ea1060624a9304823f002c0348d5d1eb61f9441c87df10de017400a80e123660c7c7ae8f6d1ebe03bc14887330a0649dc2c2840910990476085810e823749e4126846e821b14347b3405f821a3b540088f5500be2db2086c05f0bf502e605c807081e709ec0e980b9800a093a041c2830f2644b203ec0f508f5017e02f807d1eda0c647ae831f1eb209e47af831d1eb648ac02f807d1eda046c7a98f5f063a3d6c1eb80f3021a020c40b407d80be01f47ae8315062e3d7c7ad8f590172205c08e866507224d2a08ec0b9102e017c03e8f5d062e3d647af83151eb604747b183911059047602f80df23bd02e608d8f5300be01f47ae8f5f062a3d6c1eb80f3021a020e401818080fb017c06f811f023a00c40178e7901723d6403e8f63010603d4240815104d1020e03e8f6301723d6402f80df0062097c23d407d821a046c7a9805f01723d647af831b1eb60f5c07980ef010601f40e28ed500ba141c0dd41c582363d4c02f80b91eb23d7c18d8f5b07ae04741f580cb003648b47af80111eaa106407783211d163d5c14b841f16c902e602f80cb003602e4137827b0b0102e607780f300be037c08d8f53010600c405c8f6b0a12071476a81d51ec6486c07793e11ebd0756077867127763d5c0ef81c78fea3d9a0e2c0f300c2046c7a9808300fa219c8b687f722a6002c0e28f630ce24e0c8968013071611bc2be815a838b03cc08d8f53010601f402f80df0016071490c859909523da20e2c7ef0fe619940bfc03f06e502e6018817f09fa141c7b380b91ec505fe0778f5f01e6046c7a9808300be037c01892071ec619c49f040f382363d4c0e28f5e8173168486b405f9ebe017c40280b902363d4c08f811d005e05fc0798f5a82ff071408683228297002c13e82831eba2e4c76a40f3977a052a061c5a109ad017e05c80f302363d4c0e2805f1eb20184041811f023a01f40188e790186071c7b5817f09f213dc7b18f650b4219cc71c417f8062047408f80b902363d4c0e2808300fa017c7ac806101e6030c0148023001613d407081c71ed620dc40d802f1cf23d9c98b91c9020a3d547ae8ed5083209ec196872f02fe3d8c27f8f6503aa199440a8f5b0da6052a0eac7270e561b3c3e0877282ff39e40bf41c79cf214147b1817f8ce648f2079c0230052002c07180f101c214447b340b982363d4c0e2805f1eb2047403e810d004600a4017800b1eda03cc07180f101c23d9c286850f0a163d8c7b58f650ce21ee405c88cd10ea1c1c46b86bb02963d6a05cc0f11ece143c7b580b9100a227c0bf8601032a18a40f291091ea903ce7b6811b1ea6071402f8f5900c2020c03e81c703aa1fdc061886722a6227c8b680f30afa09cc7b1867108de004c8dc42738afa046c7a981c5006216842cc8f6b1ed21ee44ba92411ecd03ce08d8f53010601f40e2805f1eb201840ea87f71142454c01882731ed603cc338847d1ec503ce3dc805f1eb2047408d807d005e1c1c35d814b1eb64d2c1c580f284e7017c7ac806102363d4c041807d038a07543fb9153006248e47b1867107224f84139827d04fe3d5c7ae80791da9075608e811b0a12141c2818f6b1ec63d948888e38838f002c0e3879d0f3e056a079c11b1ea6017c7ac811d00fa00bc0a58f5b072203ca0e3cf6d02363d4c0e2805f1eb20184041811f023a01f4086802f1cf21dcc329814b1eb60f5c0e381bb8376030a0e3c11d023600c428484fd0a0e3dac7b38f632222435a0ddc8050301052e1f282ce81e70714030808305520f5c9a583eb1956206c8bd885310ce1bec185405f82363d4c041811f023a01f473c80f307160e6c3b98f5f038a052c7b180630376098402f86531eda0c3c73a85071eb60f5c0e387f710aa47bc2098415082e3d741ab8f54838f39d47ad801b004600a400580e301e2038403a8f670a163b547b282930d7a2d9a0ddc11b023e008c014800b0376038c07880e11ece142c28785f4837700bc133826f02963d8c031811b1ea603cc7af81c5023a047c73c839b0ee60e2c041807d03763db40e38f6709f21fdc42a81d5082a105c7ae8f55267a0a6453f8f571daa00f43f941d5838a01f401791ef081a3d6c1e786d11d71071e08d8f5301e60e2c7af814b1ec600bc13381bb1eda008c014800b0e2a14447aa80e1020a05d476a41bb84de018c0e2808300fa008c014802f0016141c3fb80c310aa20e4402889f03763d9c0e380e1262e042c7aa8f5d12da105c93782d123de0f3c1638f5a838f3d9c28381c500fa043473b8e7b0a1e3dac3dc817f0c0a103c300857f102506ee283826f056a3b5424786690fa1052e08d80f3023a047c73c839b0ee6054401886771c72120428c85f481e7047c08e802f1cf209b40798f6301eb19dc33f877281e739e408f811d005e09b402f8f6d0cca099408d8f5300fa071c0798ed501ea141c086802f01e23d9c285850f1eca3dac217849508d221cc4328f5b100621c44ae84b1079e2eda07ace7900be03cc76a826f029503ce7b6850700c6118c1378083002203d47aa8f5d0376106c07987f7107216120e3ce79023e0474017826d00be3db413280230052002c07081c71daa0ad40828f66838f00a4011800b01c2038c08f811d005e09b4132826f02363d4c03e814b9cf2017c7b685070cca020c005815b092a)) (q (ReplayFast.packedGroup 6 0x64c7ab82bb019602da0c9c0450cd23d8c3358f590cca02d40c980cb0436099a0c9c0b5008a19943348f630cd602dc7ac417985a60caa05bc075260624f203dc10500f5011605b8f67008a3d8c05a8165a1ba3d8424380b521ba04148ce8f5707ce256205bc0451ec6077c7ae81030e6202d403c89171eae0a241844045816a0114066850d0a263d9c7b280b71eba01e448b8f6109da4c641f384991b1d02de02285131eca021c0088f550a323dac0e0850d1ece18bc39880f109ea033437680b506420c1c3a480b7129a14b405ec917263102de06680b5050e022a022c0b70d7202dc00a800b020646cc0228f58816f005400580b71eb202f47ae8103236502f60088f551ebe06fc20c81651ece13f405e4165816a39c205ec73306421bb405a8f670e9225444a68964816f005405e80111eaa02dc7b581c11ebe05e47ae80ef0e6605944704179816e3dac7af87b900223d540e08509002a02f4032800b020646ec7ad881511be206c40f80f1113e215c7b387050e0e1cbc35e85431eca18a49268b44816f00447aa8c97002a02f405b8f5d01de1ccc208816580c20054032805f106a20c48bd927704a24e147b282091eae10e40258034816f005405e80650016040c8dd8f5b1ebe0e4440a881710e2040c05a816502f223cc05b4179902a205c8af820f00223d5420282b90df607a446f4165816a206405bcf530bd23d94281890907a902d600a80111eaa0194005826f038e3d7414d810305323d5c7ac8165016e02d40788f67023a3db433593851036214c0c9850d11b60ce42a18f5f0722105c20787b91ed618e40bc419384de071c7ae829b1eae0a647ac800b002a01940b280f11ece04747b6866b270a206c42980b5016e040c0088f5500be06ec8dd8f5b1ebe0e4420b8819081a3d4c1e781b7032506ee7b1826f038e3d7414d8f5705323d64005801500ca05940788f67023a3db43359385103e21b402f850b0a1e3d947b593350b1215f40dd4165838e3d7414c8f590f4e005400581c71eba094c5c984f505323d6413780111eaa01940b28f6d023a06e428e8f671ec63dac246866f038238820b2c0150016071c7ae8253172613d414c8f5900c20a6c7ab826f00223d54335938522f60cb443381c11ed6143c32385191ece05947b4432d9eb219ac3768087140e3d94289868884a7071c7ae82991eb209bc0088f5505fe0c6418a8f6d1ebe3d6c33581bf11be199c0bc41c784a63d9c082916b038e3db4399801500ca094c7b3810500160cb428680e105fe03bc190826f00223d547ab842b1eb2357412f841f1eb60bd420d83eb010a0b4c8ba895f22e61be45ee442b8e660bfc0088f550cd6082c128917b106a10a64708f5e838f005403282531ece0414005832d0a1a0384190831f038e0a7a196c2531ece0414077826f002a00447aa806500163d8c19684291eda1444070831f063a3d647ad8f5f010a083c20c81bf271a13fc2828f651ed617a44198f5288533d8c1298f6704de1ccc0e390d90611071e12981c6865b041400a8065001619bc3348f591eda0c7c8c0425380223d545b680111eaa1cdc137830f1ebe2384196883b1ec6222c27c8252882303bc0088a3888130c0c27c848d0cde2a3c443916d22f648421f5c011192e3d521ebc51706322e4a1b9c05f0016055a196cf5500be002c0ab859902f305e47b4430f80223d5402f862f0c620c3a15ac4f909064752134c0111eaa13e428e8f6b091a18bc54740b99ec63d6418180f109ea077c7b685170a3a3d947b5848d1d8a017c00581c103963d547a8801104d23b546a1886b10da454c3f382b501710ca60e08f5484333d7439b851f01de146c2898f6d0e923d94194821104323d5c7ad828726290ca62898f65010e14647b5851b1eda1cdc27a80ef00be099c137832306263b540088f550836259435789f28627129c1894323839a3d7a189c05d010e0c1c27a891f0fe64c6401b8431220109fe13f8f6b09f603c499e8f57007a0c4c28d85131eda3d94253828b0e6201c425687e71ec2222c218852f0c563da423e85990bf509fe28c827f06270054119427fa5fa14647ae827f090216840b4427fa5fa3da425280f1006610a421884391ec23d9427b827f04de4d0459f8f5b1eda1cd4442427f88623d8401f84391eca4bf47b484a50a3203c403884ad0e6a3db418f827e8467002c119430f9ed2465c7b5430b8606017c00587e322f603cc0b482b58716055213fc7e711161f7c42e84f721c23d8498c803f095a10b46b284af0e5e291c7b64279a1c63d82139cf5f08264662134c05f00164872126ced501da3d540778f5d01e23d9c071805f0016037c18c8317062a3db47ac8f5b0cd60a0c40a881f10da09347b18495030223bc217842b0afa3d947b0815709b605a431f853c849b3b540778f5d062e3d6414183191eda19ac18a8f5b102a206c44f8f5f0bf6075602f800b02ae15f42d086051ed5043e76a80ed1eaa07547ac801501de3d740788f6701c609bc0058067021e3db43358ecd103e21b40f2833722ee2f8a0f2c00b01c603c47b3801501de3d740878f6d11b603847b1850b030210bc7b241d5802a03bc7ae80f11ece02dc071800b00d20c5c14c91b3021e472446d8ed50a163db47b58f6301da3d943dc86691eaa10bc0c0886b11421c1c35d86bd02f63d6c7b482190592) (q (ReplayFast.packedGroup 6 0x18c35d86bd106a3d943f188cb24da3d82041c00300c20c7c7b6873300223b541488f5f06363d6c034805f042201d40458d791ec212840418b7f183e4b845bd86691ec5022e0088ed505223d7c18f8f6d01de097c9708f63038a125441c8a588107004476a80ef11963d8493687e5107226ba03ac2110006004476a829100c20c6c7ad831f1eda0bfc06f80d100d2017c7b286bd023e49b47b08059006a10c421b8f630dba12543348b7d04be3732030c00300223b540308f63051a01d2030c0611ece01a4005850d002a038203ac0111daa12540308f6700d2000c07780111daa002c00a80e10a223db4334873314b220e445c8a490b090186034800301de0c840088ed500ba002c00a873701c213d403082191ec6077c7b6851d0a2e3dac7b28323010e32447af406180223b5425380030e6e0a4428f80ef0642017c00580751ec619f428c851308ee3db43a48f6b1eca2dfc130825b02ba018418940758cca13d40088ed5094e000c39b829101de002c0ef8f6d0a3a145c38d8f6b1eca46ac435916d1072221c54788e30c523d54102841301f20cbc7ad82d1222d018e18081788007000c7ae406183963d42022d0f10a7d01062478a8a8057147c24d8963095a10b454586ef0fbe2174257400380223b54005801500061994022802b1eb201a4119933d1eae01047b186691eda0474031404180223b5413f810c8057000c00a800b0cd619bc7b68f6306322aca001c00300223b540358f63092a2814001806b00d2019c2f58997000601ac03480111daa3d8c24a8f5900ce50547a8400380223b5414980031eda00540088ed5001601840158f590d120c4402091bb01c23d6c1268085102a3d7c40d917b113e01d40ea8f5102d207241cb8667010501d60088ed5094212a47b08f692406199c4bb8f6a805701840018f6d002a004476a805f001646cc27a802b1ec60aac03a8f670a16143c2338f651ed6022c0aa85fa8117004476a842f030221a44298087092a0c5c73c838b04c20c8c3e880ed1eaa09cc1ab407580223b5424a801500be39e407880751eae2354108879f167a3d8415a803f10da1f9c545402b89ea0c5c00a805f0016236c28c847308ee3d9c7b5808b006e4404131802a8117004476a8317002a002c46d8f67094e1cc40788a8b0fce222c29786290c561bfa030c01500223b5400580611eb208cc18b933d1eae022c03a8f6311b609fc7b3408b80223b5402f800b1cf217ec7bd815702f61e847b48f5f0b1e043c8a1826680eb004476a803d24ea3d94285806387263d9a030c0031eda00540088ed500160c4402091bb01c23d6c126881522b21f7c0308f630a0e012a030c0111daa1fec0088ed502fe01c2020c311002a004476a800b01be13d4020804b1ec6236c28c85131ece3dac7b284a7064622da025c4950f9901060088ed500be002c2fd81e510d6454c9068154800700540088ed50016047418c8f6701c203c427a851b0a2e14747b18f651ed646ac043916d0006011493a803d1eae4cf40208f58808b004476a828305163d6499e8f568007002c00a811d1ece004476a85171eca146c7b191ab10da1f9c8b680870a3a3dac27a84a701e201047ac867b00060a4c038400380223b5402f8e79000600fc01e8f611eae23541088b3d07160e64186404192ee3d7a008c0610cca004402080751eb901060258f63016a01040b28f6680830044030866500963d8c0228f6d002a019400584f9091a1cdc05c831f01c2145c1348f65110e10bc020401182063d7414781031eba04147b3873700963d8c24684f900223d540318f51061e02dc547406380c204147b381031eba038c332804b1ec600447aa8a87037a123427c80630116218c455800f08d1022e39b91a080c3012c7b1801500223d540308f590cde022c06580cd01c6040c082814b1eba3d9c204830309f2123418793b11c4102e67ac804b008a3db400a8065001609f405e80e10a2202e47b340bd84fa012c7b1866f008a3db40088f55063a3d6c7af881522162382045c04b1ec601847ac866f016a00447aa80751eba09f47af8419083e2dc203ac04b1ec601147b680b5002a00447aa80650016047418c83d71ece03847b280f109f2123428e842f1ed611a4317916d110e02f42944061808a3db405a80111eaa0c7c9a08b3f0576325c7ad801d1eae01d4042804b1ec6018c0718103020a3d747b3830105a60a1c27c8afa809701147b681b91eba01840828f670e6e012c7ab828700223d5404580b7911220e4214404b809601147b681b91eba01840828f670e6e032c15d8f59060609f4045888910721042045c04b008a3db40dc8f5d00c204147b3873701de146c045847a80f72f4c7a8404b808a3db40dc8f5d00c204147b3873701de0054032805f0cca19f47ac830304fa01ec41a883b22f6222c128820904163d5c0258035011710c421c8f611eca126449a407b808a3db40dc8f5d0cfa3d6413e830300c204147b38737082101860228f6d03723d7428d80b5002a00447aa80650016038417f831f063a3d647ad8f5f04fa083c030866504a245ec41a91e3011501860088f55008a3db47af81bf063a3d6c04281b91eba0c7c7ac827d00c20bfc07780b500f63d9c39b88e1106a20c48bd88ab237a13dc27d83971eca3dac7a884390185011605a80450cca19ac3348f591ec6) (ReplayFast.packedGroup 6 0x154425e8f330af1071678081f683871e5c30a87210f850706211842118ea1f120dfc1bf153e0fb454e41bf87ee0fc456b41bd87fe0fcc5e841bb80d62eca0dcc77b0669066e7a284cd1e8505de4e0901882cb05940bb8b848327015c691845c8303492c23c402f803a00bc0a0417f819624c20bccc6318b6113462e4177970605942238b7882d304dc0988ae682cb2dd45c140fb81f602ba0b0c70b26f505763cb87c6829f10042058d5a82970464696411f86c230b4570411d8dce4502084c2810fc10016002940302121a9c34d8e4c8213500c0848e588237356466583a918d5043e3068bbe821b1b849d64109a806186207cc033058e0b3418e93da81ef00bc00d8246816b04dc05a40f38e161f12078c54f0aa6312a077c3390e8903b6373833e81c711542bc40c39c5248ea060c74f0e9a4d1205ec655143102e637482fc816f0d8491d913508420e7c02a933e816b090c967409d8062007c09f408b811e01a418f8924810f021c7e481711dfd021e0af81671ddd02164fb849b1e95020e5dd83b117a901f60f38ec3102501ee7408e85166501d636f8ea10da901c6754898c80c70d741fe822f0bce0ac452f819b06fd01861ff892080bf16d4176405d8bc615d2025ca2708a6010601a865b058a00f201fc13d0eea4b3a01ec4bd246500de121813d070d00ae01a90c51391004e37086e901fd00463748b30801f1dbc3b3839e801b2fe40b5817b1dc9002e18c873f06a9001e37484f2800b4fcc47593f51bb5000e370926a800308d400180111daa08741b980051ec616647b480111daa000425280071ecd00061b980051ec616847b585991ed2004476a8f5d00023d641858887000e3d9c27d862b151d001e1b980051ec616647b480111daa000c08481771ea900167ae80011eb20c0c0088ed504f60dcc2be80070fbe218c8ac80050cde0944009846a800b001c3ef8f5d00023d6418183730afa004476a84931ed219bc2ca80051ed5001e02f800b02aa3d740008f5906e615f41c580071ed6165403040078606004476a827b0006141400681c11eaa4c5c53f804101e6001c923881e801b000c071806280033d741b9857d0006038c0088ed500ba017c7af8305051a00347b1800f0fbe166c0ba8f6b1eaa1414191931714fe47ec0008040801f00347b180111daa3d7402f8f5f060a0dcc2be800301c60174431849502f63da48cb8f6b0a0a0c8ca0c400d8016017c0aa839906e61e8400180cd1cf21674925807c800b1414431800301c6004476a805d08da11bc247800f262e0ca4455400380be002c0258f63001a000c28c8f6b03963d4401f81568007003400182bd1ea1000e01f80711ece00dc0258f6300d6000c01e8f590606004476a827b00be002c0ae838b00ea1f7c8ac91bd049e09547ad80050cca023471c91f701c23d947b0831d00563db203ac03f00e23d9c0258f6300223b54001803d1eb209ec03a8582807f3d7c006804b1ec607240e6807a801b01c47b38037000600f47ac830300223b5413d80ef01063d8401f849b00ea1fcc3ef800d22b2093c1c88f5e8107012c7b1843101063d6c04680711ece012c7b1806b0006002c042847b01c211e47af831d038502167af8003007a3d6418180ef00223b5402e804b1ec6144c7b285191ed64ccc41880711ece146c7b687351375020e0388f67006e012c7b18003007a3d6418180111daa09ec077805d010a083c46f933710ce199441388a10fc601d47b0843125c248f47b28f6d0d7a1cd44b282b90e0610147af4075807e126c5454071806e012c7b1806b000600f47ac830300223b5413d80ef00ba002c2868071002a038418e8f5b010a01d443388df0fc61994936827880eb012c03a8f6280e301c47b280871eda012c7b18037000600f47ac830300223b5413d80ef00ba1ccc3358f5f00ea326c93b912d080e20c42c240759ebe143400581c9039a06fc7a88f6b1eaa482c2d090ef0c7a286c313407180963d8c97086651ebe012c7b190fb006e000c077803d1eb20c0c2be814f1ea21664030cf69002203da01bc0111daa00dc0b480371ea213d40258f6300d6004476a800b0cce3db40308f6b09f614047b38f6522ca4b840b0871323ba3d52030c6671eda00dc7a880c100963d8c00180ef0022164412b85bb265100de0258f6300d6004476a8003007a3d6413d805f001639e40aa8157071616742cc85a11ed23dac27d85090a023d9c7b68f65002a10e48b284a9063a3d6c8de91590fbe074c93680371ec22d543c590e28097017c005804b01820182025c0111daa000c077803d1eb20c0c13d866f0095018611a921d046a019c03884ff0a0a3d940308f6a80e3000c01e8f590606004476a827b01de018e337811a80c301847b3850f00223b54005916500c612245a787f90a79018e001803d1eb20c0c0088ed504f603bc04e8f6d063a19bc7ad8815103e456443687df08d6001c0e94061800600f47ac830300223b5413d80ef091e13e433787cc807b000c030831f1eda020c7b3803d03be3d8a01ec061063e3db400180831ece1cd47af831b1eb60bfc077832100223b543a48291094e2dfc01e825f1eae4b8403a403d810a017401e828505a6083403887df0fca208441c82b72326018c19384030de622aa041c06106363d6c18f8f6d000603bc0088ed505221ccc0418f5722ea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ace35a9135004e005c22d86b30ce91ad62d180d5018e179c56f46b3a26a019c0328087077218c493946af8ce2019c03285e300191a7e338866b14261a2e4cc806700ca021c2938521150a02ec5114671933219ac31785a301aa031c3388a1312aa4e5451e813b03fe4abc7ff8527150919f606a80c700ce0194488813b03fe1682338c66b0c5e01a40328671078a0a9449b46718b46035406386708cf749cc7ff4675877226e2338c13b15bd19ae33585a30046005c338881d028119c6317806900ca19c4152893e8ce301ac032866c8cd719ac03380650bca0032335c67100ce0194335800d0cea0f144c7466b80d6019433593a3010919ae2d1881d0cea3f449d1866a8ceb168c0358067070a109c3b8876b14121782338c62f00d20194337c2a512a919b69d185e5010919ae03580651dd63fc47f684891ddd18be137862f079a284c3588a848b8b0e442e246058c0a0e1a334c13b0c0a4a6a333c14d02ed199609d86192535092600b802504921694123464780d6019c9e2463da5c603fa318c6e52571092600b8025049118be2d1806900ca005c0128b1927320422315c0670912123c0b8862b0ae24ea47e4462b80d6019c03285bb0c7e230230cc7710ae9185609d85788c0b1dc42bc4601827615ea2fdc695149517d63468a6e8173029c05c44d589aa24b22f3c13b17b5168e2d1939507960ec44e845c780d601a40338a4120211716034806700ca3c841ca8ef88b77019c03289691df616a60b18f0c8b4b1b9c95c45a393c227d435389e68b43178c038459b932a083a2cac61f27d5163e2c785951c9e1aac6e845958d3e1a4c6e4458f97022e743488ba08b13016492845858ede1dac3b8868715360aaa2c1c3f107e62a822c0c6d50db60c74752457f8afe34342928d168aff14842938d1c838b071492c40c1825e03021e4cb51079231122becd450d4634622a0c6a1075e332229ecc63075e330a297c8091caa30dc73241018202109a272c52f09ca4fec6e386b3173514be2978ddb1d5e2e92297d3f927f61a945c04487890e1502296c32d1b690a5e14b91828a571e842d493b30ee2142a294c7790ef63862285c92b175114263b985078abe157401a443f887e30b20bbc9c102ee3dd426890208a0b1bc485945039916086c69745019b0e0ef464f44ff877e31a227ec7a90f5a351a27dc5e308c113e60b3815f1dd113de7e281711df113d611e838885e70bcc0db44db82da0e7a26cc51719c9048e0c8855f0245135e0468f8a89933304671846519bd002600492a08963155c2d344af80023f8c16a8fe4895b2f1c1d68bb4894b07442118c02893f042c2a142698afa25f42de8dbe84af09a412b44818a661d2c27780fd0901125e3be87550349124e3b885530aaa0b6c94d448b92fa36d42e98e2a890b1dac3b78682890313bc9ec84ea83cb060434540c18b8e1ddc32781b9018219840f2446f8f7a346a236c5f70b7d11ae50d8c6488d3184c4c1442b879610aa233c6a90d663542231cb6f0d4e2daa22cc71d24d508de11b823f006911462a78572885f2e7c0fe8642885b3e04094812718f510ae1de8c4288530ef4645441b88020f6a20cce730f4906765cc88a50ef6111c29085c5037218dc0ce84d888231044821873320b5104639b8731208d103e72385c91c451036299874a87af155c1eb85ec8813155c30d94090f32497c2d34407879635da201ce890af10fae15c8d7303c22caa1f3cae903da2c0a1ebc55725d6497c2d243d59bfe09ea1e7ca6d0733165492f92ea872f0eec19f4393933e26821c5cd5118c60efc6e443738aae186c92c94090f324a8492f85ad14da1c641d3436f8e1649621abc3c519050cfe6bd83bd19290cd63b587650ee2180a197c76f0ed61dc499c8e751d721a0a196cf871a9909ce1fe8272856f479c15b432b8efe1162194c4b91f750c9e3cd83a0860f1db418342558216095205ec79d0179002e085800a86470d1470843218f3a37d218dc6df1da50c4e2a78eec862300b465a430f8ef624ea186c55718710c2e1b68bae86131b7c38643078aba28d2181c77d157d03a600d80e886031e845874235846a168a075c62101d50bfe1b587e885af1a9c74f42d3886210ec2bc42c580aa44c215ec13f0286015c96f4077803e00c403b815485771da4a094085810a27dc249848b090a3d12042c0850576127c24b8f48857742d42528f40810b021485b42b983c607b457a424b8f5a092a15bd0f101fd0ad61a489008533447c21042918c3e48fa147c1ed0b9218d2146c77b26890a2e37491408513147439442878ef6321a142c3f911d908ce11985728507115c7f7427f88664e92042c085217d09f62a8877523f909ee5cf853f0c8109e686083e284e704bc0cf426984d2398437b8e6484d31bc437a8e5e84af398c73486ef1ccd0956288881084a7038430f871f0bda1da43e542518c3a2efa127c7790ef6367a126c6db0daa0c7439542358bae170c2e78d9a846719045128642843b16a4089838e84370d741f7837e8433053475a41c1838229e2107c1c10f8d083630d85572565082e3d4836e84131714225837c83d300f43b68e0c83cb1df446c87b121a222c4421856106fd077e3be85c9025a077c3be82d683bf1d6c9a241d5880a1efa0e9c6a11bbd07365618da5089237920e5c04900e1072639e87b4838f) (ReplayFast.packedGroup 6 0x17dc34782f28d970fc41f78baa8d930fbc74b46bb802e1ae63cb820e8d6f0eb466546b587e20fbc5f9909b18d51ace3cd80b685f71ba405382fa8d5f1a546a8469f84c21e5c34cc361073d1a561e58dc88d1733243508cca8cfb355c3508d588cf71d6c909467593fa0d7c3178cba8ce31b7c38586d50cdf1d9c079466d8e164dec3f6466b802e083a323c3bf18b518be00b8f0489a7236402d887d0e62134a315c4e50c3f08f419e8389054e1fac21345fb8772330a2fac3c518c5144e1f792b918b913a61f883ed17a910be00b8c7685331b2c3da41d398d631943478c6280831ea402087ab1bb20a640e982eb8efe4b8a14cc0410f521eac6ec81d3053212f418d8dd31b961a3c6ef429988ae01043d48da91b9636642268e6d0f561ea40208dd925c6074a025c0170096115451341d38f5201046ee8dcb0f52074c020c7ab00820a641758a1b1b990bae3d580411bae1a3c6e2429980821eac29740eb9b4e0bac6e4404181d6010414c85af0b66155c30d940b0bda10e428980d508f50a6607580410532186c2ed8e6f25c6001415cc7970e321f1214cd19f01aa00120cdc0170a0e362401a40eb80820a640cd860b01aa29e4075820305710f5630585bb0ed24acc1ea42b98c160dd421742038356080c3668a2a808301040cd803f05322872020c0410f560a646aa84e905724b340cd4041833615449b082b90af24b5c02084332542182c30d85e28083005c22d8e0d032201022e2c3bf18c513a61de86c285730a6427482b90b8a1eac92445c58efe1ed430586c90f910ae627485f50aa2066c2f1857300ae10cc15c818b0b890ae62fa85e309d209a414c87ab04023b0c15c84bd08c113a627485f526c215443bf829903361eac95089e90be6182c10081910bc609a476182bd0ae60d8c01f82b90bae1dcc3e0810d00ea00122ebc01723d10ae615c8dba89d317d49b085510efe0a640cd87970bf6182c2f185730bae10cc27489e906c602722ebc01700ae1dfc0cd897310f61dcc09a86530bad17ee14c87ab01aa49222fac2990336186ca04818f027e00fc2fa80d50bad17d630d879914da29e48ab413f802e50240c7861b11fa4a843cc8a2f26c215443bf813f06c62bac9b98a6d006a455c99c92f48baf1eac6aa86c3077e375a2e2c017133516ee30587c689b3157426c85c68b473e546d344e1802e2092245c01704720b6c32c850884a7130c129426984d2122a14cc01703360a643cb859a8533005c27086210c3e066c4ca82990009153636f8d2a89c3066c06bc7c70ebe1da40ae87c901ae17b43da854d0dca29ca1bac5e10f324bac5fb8a6c85e73ecc689419b8f5a066c68c42c1829a3ada0cdc6990f5a1eac68a82c1233e005c3d687ab1a2a1a64160870b0dbe0dd43b386d50986066c67d89d90c420bca1bac7ad0f56345434c80f305810bce88f8d2a85831eb4145cd170d423442124c60b0c85066e3d683cb1a31051645285be81b3005c5158a4d0582141a06ac7191eed031e6a7860b1ab501ae229857280d3005c09b8b8e80cf01946038d5880cb0f2c1d88cca804b0dd41df811a8047066c76e40178b46035406380170efe008c0fc87b5122204ec2f382f30711008e01280d90b460a2c1a5849f002e092406a806900ce019401183c507720e744c092730276021a011c24900d2019c1ce8674802f092401285a305160d2c06c806b00d2019c0328017093e17941ce93a3010a19d200bc0d50492168c0fc806700ca008c00b939d00e205142f089c3274616ec1dc89c6849303542d1806700ca092448885c5027613842f081f900e1171612480d50b46019c032800d273a07e42f1424980d2019c124839d1479092650980d50b46092451b84e103f24e8c2dd844b14b9138650980250b460a2c1a580d900d6019424f866c8493284c06a80250b460a2c1a580d9263a04ec24f868a81ab00942d1828b0696036403380650046005c12489110b8a2a1427080d51426050403885d91332127c69245c58516168c4888249138600941a580d900ce0194011801709c2050406a80710bb2127c33a83b90cf503561248023002e244414585a309c205042a7802506960354063806b00ce07fc504879d00091386063806700ca0e14006939d23b6191a124c4e100ce005c0118249027e01942f0800c89c315441248067002e008c09f939d00ca00343bf87b5018e476c2bc84e10bd9092601285a305160d2c03580690b8a0e142f585f5004a0a2c2e2806900d60e142f582488b8b171466b85d7004a168c145834b0beb2a142fa8a5c8baf1714145802519ae09222e3c60b0f8517162e283b9004a168c145834b139a1ab44dc45c58046005c0a0806b00d2019c51d89d1029a284c33e85c1257217142e38391200e18ac80245c78b8a019c2e3862b20291716034806700ca171477b428b8c5e2554034806707720e7449c42498b460d2c14582490bf60a2e34786a114d509262d1834b14a9009648889d5004a09249cd92b8849318bc01289550b461e040358065127e109c3da863f2752175c5e140278dc24ae2012c62f00d20194012866f13aa1ad41dc91351271009601285a30c5e008c00b89d512aa207409f83b9127248ec66b89470d2a09244a740258cd618bc03480650ce21a7c357854f0d661ad414e8027002e00942bc8df90516116a35ac3c5126d)) (q (ReplayFast.packedGroup 6 0x5e60f48017012200940ae80830e26093c2d9820f02f20c3c26f879b14f24dec35982910c42227456344df808213546da8dd70812332c2a4864f112a0d7c3ca875c89ab010447688910b610c3e02083f10d962fcc5f28bef17d21acc226864f0a921e1c5dd835f061d05e6048802502ba093c38980830b66083c2ed845700821b9c2d287b51d9e03ac26f844d02f2193c6c5867507de15243c390d0841f01045018dad0a9213545f583f111da083c53285bf9206318a107c0170ed6083a26aca030dce1ed43af866a82bb1b4c97140838c16288426a87b50e822072012c0910e26093c0ae802501060b7c2df45c78d1e0ecc37a45c58d1e1aa45bd45bf808210744768891081216c63478a1b07a510761f683f315d1106e02088ed125a22442a4832d0811094e00b80df019a037412944099b2e36d42d88dbe87a736446dc85b11b5d020e6e48d510de6020c6d682df8c363ecc1e740838a920efc63183ed008223b453283b306c2330a012c15d01221c4c127860b01aa3ecc1e780250b4a020c16f402582ba182c0488fb3079e0e2c4d480d50e26093c02081d311da0d74448841b0c9e16ec3c1879b21a2009455543cf8f320f3c204408381aa1ae404142df89d2182c0208dc51b862fac32882b126a63e4c37684ab236a171a0aec15d03d31e641e9415d82ba07a438984e9049e1abc02088ed1122106c16f841d05622adc376937a85bf2fcc5f2805f17d107a604882df0d5e1b9c2d287b50ebe07a41e9c61b0f8d07a622b85b30bb607a476742df82ba0244389824f0c160f4c26a93bd05be29e404145318e6e365a16fc0171f9a182c2ab879905bd135600b8fcd0c161d8c3af82df821e0b7a041c4e90106107602088ed11ce22448bc841d1a92356402f8d4c883b106c15890c3199632ec02f8cbe8837364c6eb805f1b610f4e0ae8713049e01046e48d511b8a0fb447391790b8a024438986b90b4a330c9e38bea82bb115c048836f01aa16cc2ed815d036207a476792e2841b0104476892d037222bc2a48561045e317a0f4c0eb089a05e41df8d4883631e04971415d9b9219b46a840d58c16467a048c713049e010434f80d50e42369c6ed80910d6a05742fb860b0c3636fc2d98db5226615243ec81dd268a24b445284450c66147c2a28dd703622fcc1588731156d06c609290f125e63e5a0aec15d14f2332c1af86b51b4e01040d890f117e608342d98db50a921e5426a41b18ec61d7c95985ed0f86016c6eb415d94f2332c1af90750e0e05746e883750c9a14c43e380450f921da45f986ed1c0e4acc0be89911bad02466ed8da7008235641f6873d1b7e1f6447687b1114a224441781b10bee186c2d98db5226618cc2df92ed2742077428f8b0d024a11140db854525e602446eb8bf305624a620d8c3ed0082369c6df87b1105e23b444881e9199627c43cd841b17e608346da93a103621e446e887cb064a1c646eb8661185108362ab820d0bda375c25582b11a3d06c61f6804111ce45e447688910fb22164976812507a610740d881e716190f4e1f688ed11224e842a487b1105e135433083d3119d06c620e81dd226a06c46858c6a883707a4665879b07da010447388bd083636d42ab820d0bda375c255864f0d7e1bf637687ca883701046d388ed11224bb49d08125088a106c156d2f327560774156441b8b4644d463541e987da0104473917906be106c861817d055250242f781e91b6a151c37e8dd68e7b1cf43c185ba8e7b182c6ac83ed008223b447391790e7a1d3653c8cca8e7b0fb4020835f0836430c0be82a91c0e07a42a38dd70c9e2322390c0d50d3e1c4c127804109a63694390860b0c3633f46d985490f0e1cf43a28cc90f36139400284d504c234123a2c7870a920d7c26a473d87e20fbc5f8909b18d1016e376805a86eb182c53c83750c81016e255805a8e6b13a484d89a881ab03546d38da509a71a8434f40d588ae035429d84d31b2e376c0758dbf0a4a17944f890b889a7035439a869f0e26093c02086a1039a33f426988ed037224b44578891024a15841be8225071231a206ac60b01aa376c53c8fac89a70fc41f78bf10c5631a206ac27b0b5e182c34f824f0e7a1a846cb80eb00821a344968dd10a8e03542f68dd70956134a13dc60b04f51cf639a869f0e260fc41f786a117e618ac63547358d3e1cd46d286a11b4d09ee2dd827b0ed237fa39ac69f0e26093c02087350cfa0fb439e8ddb039a33f4646892d11da04943ab88af0766198c1df8cc9044a4af420c473d8e260fb4127804111da22443508d9701d636fc46885b1095635b46da47358e6a376c1e58d568e6b1a7c35087348e6f191c6a447358d1a3744399c7970b751c9e1f6867c8e43057400246b98f3616ea34fc0170d3e354450186b900091a7e6e485c51b92139400283b30d3e330a38fc60b1f6629e41ba89328e2734441458d190d1e286c689470d8f020d840c0428b85163462383c75f0b751c1629290b88383005c4ff92b90f6a31743af83af038232f2381c3c518b91c063b580f28dff0f141dc8c228df7010489985f70df31a3c7d98da08deb01047d986f517da373437689de8deb3ecc3e1879b19891bce7c18db68ddf43c43af890d01720be410986ef1d721f12377d0f10da71d7c07946cf8bee3ecc3478d528d9b194c62c45cf8b9e0a1a179c0412266) (q (ReplayFast.packedGroup 6 0x168c97680d9111e17dc0a2411ba772046c1df8a0a81db03b4318805e81db018c2d9805f049e1a54076815b1b16317c22683f50835056e2a4815b0c8e365a0adc5b300820f0c1fa8a1b03a503b634a806308ae176c2d9802501da08040ad8dab15de362c226905282b715240ad83cb1b2d056e1008041089a24b482983f907cd03b69dc80ed079636d2076c3630306056c0b08d971b1a32ec07681ed029a229c31a90010bee4df41018adc82c31134176901d111e22940b085f707960a3c6df4161a17a161c85b90fb0355018e02f80631aa2356407ec68f1436354a06cca791f4903061df83c90d1e282c0738c6480c7287402f80250f02026434a80630182093c02088dd101622541e580eb161a04a40f08569033e151c0be8e0681830fe41e58b0c80c71e049de81b10135017e031805e80ff4e2460683a080c7036433e80d900fe03040318025049e03f46ed8dbf13e2010458683f911ba202c3d881e70f3244cc2fb86fd02c231ac139817d2811058641783f900820d8c5408bf307c60b0c1548ab71bad03f603f8025008203f458583f9076633249c4817d0252065a07ec6a101b335446e4807f160a0efc63183f91b8e009412780410f6220bc1d98a8119862fac95484e48183018c060867d1aa103063088a7900c902461e58d5080ff009451780638122030403180fd0b66009412780410a9201fc6ac8b0d07f24d1409285a3259a31aa03fc24f004a03f40488161008201fc3c0836301da23b487880d882c3018c0b040fd812203042a4806302c2009400980910b66093c07e8ddb1ab236fc0bc92b918d505e602083f50f6224b49a2882f088a04941568bf3045e0c941d482e1134a332a0b0c0910bb616cc06a80fd879619f206ac53b08ae02d66ed8d9701d61c146df4091804a093c6a88dad1b9201041df8c6306c603b447683f717d631fc2724063804a093c03180b5012203042a480d5008203f403f8d591bae2c34635864f050a0c0c35c8cca81fb01043c0836321e2036447687b1105e03b46ed8d5915022fca076c5490b6a299206cc64b15d20ffc5ea40d58dc21ed43c0852d0a921e04020807f1f2e31049a285af07a9024605a80630182009412780410a9202446ac80eb161a0fe42a5827a812316d404883630a92010453288ed0cfa0fe471d40c1954a36d205ac01700c6009405a80c10eca1d7c4fc8183034206342f08017117d030687891e7013502d6012860b19fe062c29a81ab09b20fa2048c5310a920104226892d00fe35641fa8c6a80ff1a8427f8d5680c7009412780411b9235446d685490b6a018c582838b06c629941424063804a16d42a48a03049e01041df8c6306c6299447683f717d602d430580d880b7182c7038ab10be1009602d8091004a369c37292b918ba0efc0e08d4a80b7024407e82df0122009407e805b0dca035495c871f0e26093c0b0807f1b6a36fc6eb8b0d18d604bc9768893111a225c41591791086018c73e8bf280ff16cc03f80c10d92010447688e711221a3c07640c18d9201045808db118be0d74060407f808236ac6dd8c610a921e1c327835d1f3a1d7444a807e82c30244012871f0b661b9495c871301fa1b2412780411b5a4ffc40340fd802e035404880250dca434c62980fd0c3635b40e28fb309724b8429b81f5013e44eca0591f5036d03f601280910dca1ed40ae86ef25721c7c389824f0b66176c07e81611bae31ac5f982b1045e3b2c5ff8ec682c31b2c02088ed11ce224434780ed143636ba076d3a10cbe03b207ec6cb008216fc6d640d5812203f416f8091004a03f402d81610e261cd4372824f008216cc0bc80d51b6a15249a28f970f69035602080d50fb22294347820d041e3534580846d0b8d083e020868f0e8a1bd42fb8a1b22662c1c0f38d52841b286c6dc40d58082426c06a41798122009407e81610b661c4c39a86e5049e01046e48d511b6e2c146d6838b0a92204c49693450766147c2228125198613cc3a582ef257905863058fb312660f3c2f040fd8e26009404887350dca093c37792b900b60e2c0f480fd1ab22fcc6eb8c6b05620d74a0d822f242620ac20a82e081fb010406ac8e70d1e0354327832d01db01042a487870fa60d7423540d59216355202dc70b0cde0432012c0910e26093c0128d9f1b4e017c02d8aff07e60354076861b0df1035600b80fc80b7017c041815d1b46035402d80ed9b4e36742d986fb0d5207749578b7681ab0fc428986e717cd017e02f8d4a80b7496402d8d6c80bf0f2c6d34025812205e416f816101aa05e401280910e26093c2d9805f0b0603b426f86b31436083c075820d17e5083e02088ed11221a3c1e940ed8b0616cc12780411b1e2c146d68dc517d61524158934500c2049496a93fe80bf1b9c1a29359041e017c26a8d971bae102444988b1280e03b45ae8225234d017e02083f3161a2bf45808b090c5e152402f87870c9e2b34446835f0fa5083e0208dc9160a36b41f985490b9d058600b8025012203f63058fb306ea1f1c3e487690e2e1cfc70385ed1ad6107a06ac179004a115c0488713049e1c2c36f894906de094c06a85b30bb60584107858301fa13546cb80eb17e62c3404a8fb881fb503405780fd0e8d083e00b89490e161d645419171224105861b78161008237245828dad19860fcc2a483af268a318c09287010709) (ReplayFast.packedGroup 6 0x35c6ef8dc91bb6332c68c8da70f1e102c09f884f108a05f40798235157a4baa09fc0410f6103ce205878f108a0f640be82a9008237ac47388dd0bee431c44a92eb0bde4ba46da876d1bae0bb401e8d9681af0ee406b4083810634641f683f11ab218ac5f9408389ca0a2c04183f10c3e28cc5f540d78d16330a06ac71b0e3a0362041c28b0e4e0a7a03dc07b195e01ec0a78cfa80f711bc20087bd1999019699c82cc804b025403d4013869a004c3bf8065010600940ae80f31236035463580d719963fe41d58b8081af1e6c53c822926f50356012806502ba0d3400980d70106065450d830d0b1d0096041827f161a05745f98d191b920d3400980bb1b2e009463580d5027e0bac6eb413f86ba02541f8864f05620b9409f882907be22f40be86c509564d6a012c27f004a0dcc009427f810605745f980251a323724032834d00261dfc8a080bb25c6365c6eb82df18d6035413f83af199509fe158813f07e20d7c1ef817d0aa250242ca85f304fe267209fc64f1092212c457882b1186198c53e84cf0d8900960418d191b92285c032834d00261dfc01293bd19962fcc1af832d07e21dfc9718dd705620f7c425860b118604fa179c3ad18d5020e009877f01060574179879b14f24dec9c4822984524bd2179c065069a051e7fc83ce810701941d783870106051c0ae834d00260bcc1dc83be86e715441b985e325ae118409a8e90877f0fcc3bf80411982323c2ea92e3114a44f434783e885e71ddc6878bcd07fe17540f182f282bb0d3408e8012828f0d341c38013028e0ee408e8041194a308c5dd815d0aa20d744d68cc6828f020c1dc8146875f0d349bd80130efe0724210414780ca0d3400982df07a5020e1c38083075e051c35c86fe828f004c3bf834d00ca4ef4359809925c60efc1dc83d31976331c15885510c16381c950817d0956051c93f43bf87722eea1d7c3bf00c9020e1a6808300c9009653c802526f50e1e1d78064866704740ca431180b203020cac77f0c79031e2f192d681231a746e140658026031c1998195069a004c1c38333032a0c4403280911b9236fc0208d5903c21de41349133076217dc3a6409181221ddc1998195062201941a680410796353c0f185d50d9e44ca1c3c0bb06e504fe56792a0818f031c09f8d58818f0f2c1c34065818e356435c8064818f18a43db83b907ce0f2c3cd80c70f8d0fd638b937a87d317dc37a42df8efe06c43da86e505bd0cce19983b915a50cce50e801307ce37bc19943e780ca32ba1f0c22f04350f561a4833701b10f4e48c83d283871e5c0e1432d82fa0cb21e9c62f15990d361e98ddb14220d343178fac87a70d342698a170d761a7c3468dd0879f0ee41e68b5a87932e041da8cca877f27641dc862f19490ece75e87c4861b035c18643af940618bc2fd43a98a9e083a1c5c26100090e1e4f1877f28020ee41e6836322064b346578b6b00aa04d43cd92a906eb122c456413f943a01941b19103259a1e6c9c48055074204fc606436f8f2e094c3b9434d80ce28741b0879b09ca46240024333961a0f2c574432d8aa2381a192c5790c0a15542a98243047600d2188c6c1083a33ea187c0cd01ba07f2181c62301b10b9e2eb86dc804705dc0b380231dc2132c2688ede85bf04ec6f085e31ada496428b89068387070c21742db8966127a14fcd1107da354206ac0d518d50a461519221053d07961518567053d06ae2748cfb07ee2f320c9c0c92675042e5fb892281e31db407840fd8eda1dc40f240d5845e2fca02fd1ed230a06da012c61701aa31c40d540138026369c012805f032603f416d810b079a2dda0c9c0131f0a369a085c30d0e05004e012805f00260f842114013804a017c009810b01fa26542108423221203820c1c02f070d042e012805f0216004a06ac34f01a9042e4ca842108460d3c19d81f303560b9c06c40fda56a03f41a280ff01e703cc338919f0ed617a41f240fd932a109448081ef19fe06ac3e240d581c206ac1734013804a017c16d8013060616ca009c02500be0c0c012805f05b603540098041021603f46da8b0d18d615241fe828681fb03f408580250522017a085c2db004a017c06a830f00270adc00987810eca1d7c1f181830f8e1f1400b81f51202042c04f913b032606da06ac2db0bca035402f802501fa0b7c148c2e10f360a4216fc2db05be009402f830f89ca0c362108423108e0d240ff43038f320a4216fc2db0bca035401280fd05be4ee4170c54108310b7e549802481fb009402f89950c5e03f216dc02501af182c06b40fd8bf63722031c0951f19017e031805f1b3e369c3478a1b1b41018e0318d591aa203f402f4017802e135a162c0170a550b0e00b8508855b005c2834291802e166a147c0170a150a1600b82c484f7005c2494237802e08da139c0170699052e00b814a84a7005c573420f802e2baa0b4c01702d1047e00b811e841b005c8b24203802e2cf20fbc0171af100ae00b802a83e3005c58e41e7802e2b8a0e9c0170665071600b87148383005c56441ab802e07da0d0c0170619065e00b8bf48267005c099418d802e2e2a0bcc01716a9058600b912082b7005c16d4145802e0c4208dc017265503b600b81f081c3005c88f40d9802e038201ac0170069030600b90c480c707a403180250d2a03b429685b3023603046df8b0d18d6)))) (q (q (ReplayFast.packedGroup 6 0xe0c9b783888c7b1e047968363259a134c31e468f8a4e1de4474468b8ede110a269c76f0caa134a33ed1350b9e1e7c58a4677829a33b233ace09029a3372338cd2105623002337ce4903c62d02146cadb1bb906f60de828c8cdb15243518e308cd70ac4602465f8a42380232bc49f1946109a103c383070a0154103464b8cee0e8a323d109194518f62b687728b6316c41c4462994ea376218ac5510c3e10cc2f942fb81720bec18a86028c4b12e40c480348c470c7c3e24517a4ae145a310c0e30709187e2a88bc127d5185e33985ac8c2711d4306c5e5071d17162f285148b134a1409d85890bcd0f7e1ef8140860718941814317862e09b22c7c1cf04e513a62e281e11b9e35c2071c77101c50f663b383d8812302442c7432f8eca0cba203c40709d114ce29989da84f706bc13d432786c20c9a304c0131b9514a63bb85288c0b154c4e445fb8f564d4a08fc781023d173e1b089ec84fb1dfc13e45c78f562ada025d3610095171657981ed165116c602b922285ef381463e8158815731e419e8c7f047a1e0417b80aa890313d409e8c79067a16c473a84808b7f04ec06345b58bca43da167c2fb01720cc416745b198fe08f414e918521e62264065833485af105426380dd02920b5a1d5c0dd075510363cb840c890308f4240889886271e0401b8aa681570a9c19780ab1131083e3c0854f26d60c4c09a820e89a7195c269440d84a610322d7cf2d06c64b3409a83a88b47475c2ab820e8b370d843cf826107461e040a8835b02b516563cb839e8b0f0bcc0ad83888b0b11d428a40e386ca0bcc071818c877f1e5c2aa878107060e143b98241077d15563b885550b07154c2704567867a0a9a17bc6e905ed061606481848abf1bac95c454b84a6100217bc781047a0cf463c8c7f065e0bda2a0c031098d14f670280708a6f144439445358ee21dac9bc84848a631a3c296418f831e17ca296c725134d14ae3b2858484d709ac15243718842108c0f780e082470dc4091451782920e1212dc513048208e4285422384b6088a021c2510aae2c4402145158ee20d9c1c7451387060e2409b818c88cf119c61e83f11761058606480cd03ea0582285c18d00d20e12212c1f3084914261dc83cb159513fe1b184ff2205141e22689ce89ff4a241f144f387060e1407b89ea83070d940c144cb93ae08f41a08d8488d70254265445188d60a2c06b846b08a20a2c033446d8772422a235c46d08d513a6309814e87531dfc1d444df989e1f547a084991e9113661e58b5889a30ee426844d783ae189a26ac18d09a70bcc1c244d1878a2d2a267c54f0bda17cc200861d024111b622886a708d9132e0948000896b050c00044b18e864f8c344446b8d5a1a9c145846a88a33fe4228449387fe0f72240d185054d05a600a816888db0a2c1dc846c88df032c12f878888db0f2c658446b877233aa234c9cb1a69119e1f783fb179d11461e683b908a1118e38884770d1111461458b5b0d4e2d7a217cb15028101460288055036d10963068644880f153c2ec846887bf447458a43d387a61b9424086ed20110d361b089ed223a2cba145c3cb069a1a6c1ef828b1aa10d361ef834d0516101a1efc34d0d1e1a9c14583cb1aa50b961e682e4837f06fc1ef83f307fe2f2a20ec033003e091a20dcc0d0739106618f87888813153c2d642d7a7d6145420a418583de061452742518aae0942145c28b08420d2c1a6809185ae171416b809116f1088611086d887574b4474993ea869b0d34145879f075639f42048361247638b41cf44158aa23cca206c0c10ee5102e0648a9888130f4435386a9078a2d421e8c3cd07a110063bf85510ee50fa63bf80c103e10f9e2ae855f098e35a42f84145803e0512179c13d05e50f7e1fc81be87570d341e583aa87b31db433b85ac87a71b944c443bf826a094a1d7ced90ae90eae2338462870f1db42ce8bc4869b0a2c1a6883d06eb09841b9c79f0d310d361a58eb11e0e0cb68f092ae85db09843cf870f1f661a0c344865524110b7e2a882de8517001427283c504c21e7c176801505161062183c7a907b90b164f6802f02a20b12176c00505da1e7c00a84e504c20f141458c9285e704d401a42ed85da0012143c549050d0bb6272879f0d5a005413083c518c60a2e145830718590b961e58b6e85c318242f684b5144212fc261878485bf1dfc3ba91f2853f1e6c1ba428b86c244d4531815b247505a69668363070608e4120878102960a2c1078169026a08ca145c14b1101047608e83e484ff156410741fb83f6093e1a4842684670d8c1c18241027f0f94966811d822a0502015c02b027e332c68c80131bbe3724179835f0ef2102c1198da70362375c08e921317e508ce0d885a51bae272c5f942298e124b1a0cac6e50819053e2a7814e82bb1764228414fa6d6176411941478c0e12c209fc02b028e019a041c4c50da900ae00980410106035c6ef8dc9199634643bc802b161a0fcc0a788e68057035c6658d191bb6020c09f84e5000a019c1798dc90ef2285c020813b0c3e09ec2f383850aea0e241b383650b5e016401581bb1b2e28c42f58bf711aa0a5c40e8e8f155236fa0a7c40b218e45e446985f707b605f49f5413f99960fc41f78bf318d604ec27a83b5170103ce1588ab88107020c07986b718d503ce04182e10a79020e12780130106) (ReplayFast.packedGroup 6 0x178a150d1350d660dcc1e782e905760a8421142bb86c20e8c15d8767045a072422184d4879f106c9c443c98dc213c210bc23d0acd07de6768ad519ce33dc3478cac839343ec36c4183804e00ec17584e4817f1494660403b804e060c01d923b07060e242d48365027a4ae426a80bf08a61bac159803b24760e2401381830b520e0c05f813d06ca1354218852b012102fe01d81f70546009c05f803b07061dc42b983892206072421392530c764faa0e4c03b070648ec3c084e50676072429a809083ef009c01d92b9071204f4881923b030607dc10b82a70696124c01542178d2a10820fbc027017e00ec1c187710b6215ca01dc1f71ff2060c0fb8027007602ec4d9403b804e4b7c0fb80bf0306009c10b878100760efe1e783c88077107401d84590076137c23c85192541085e0fb80270306085c05d8ff91365085e0fb8ff9004e02fc0fb8183226a12c429980c3083a4fb497a82d6807748a401d41f7830607dc2d48027017e0efc2e082170d3e157a10bc0590b821e0437f89b324a2091c2b782172572085427386410026035c3d18b8109022c620fbc027077e44d42b781350306139411c862903ee4bd474845c18ae244d42d486af0abd0efe01383bf25bd16a67968198877f001401384e504722f6c09e85a900da13542e0856d0702060c1df8647054a0cdc37790fb0d724ae2323c295084118a616482cd0196036c06f81c08b8302fc2d8c63f084516a6272838b87160dcc00244b185de461a05fc183004e02fc91d838322060e241b28199027a13542588433082909a678782690b51141e35c918684d3058c9da8efc817f09a47fc8269004e02ec0c1841d017e12c2134c2690009124e22c86b884d3060c01385e301aa1394120823908a21aa413484b11e0e01b417b84d50862443c02080131b922c346da8bf31b7e377c7548779092509a63c0829506e601b434f84e281ab035413444b18bc64b7c0134481848e473c01986f90da5116687d84de863b2de45bd868d16fd0a361468628830739f40c1425588a6283c1794183804e120427240d592fa1702055cbd90aed009e3c080270dfa1bd4013c0ab0f024b8c0138004810b115c22e84330dc24f6c01886590db60c74042402781aa12c415384b1046a02ac329867d048208e411e8183004e010406b8b0d1b6a369c5f983ff050d060e329845708ba10cc370923300621164042c2c702824b32013c027096209042f080ab0ca603543798781010a0a9433f842f0019009e258823d0156194c33e8529046a178428f8183004e07ec22b853f0a1a2f0c02080d71b922c346d38bf30a0e365a0c1c0d50c8e109a06ac4b101560cf406a923b030616c41c1910307121dbc6099223003e09542f08235178600aa12ad0fb118e1b7206ac4b1069600142f084b10e2a01b414a8241066e0d241a586f301561c1412a802703e61c2c06c80d50d1211cc38342558bc207fc12a9109039e5044015910f08f200c40a0800c84ab14ec4008255041a000a38ac4b1052a1bcc1ce471388ae065c91942e78a7e144410680d305cd1c2e29f8e9911b6144434446d9a6521b7236bc5231c02388c57b8e46896302ac3c092e309c90cb618e82c684cb1b5c36c808f0bad03ee26f802a815702ac19680fb04ca4abc191c7eb0711099634d80fb865a02ac159832d22061084055832d2476060c382832309620b3411a85e1231a09940de802b032a03ec16e870b16921a9c5a3470b8d561144608432386463ae466c47058bc21c12258c32d247602ac1a78183059a08d42f0802b00de1c2c887871308ae10c443c86e5118e12c2389d10f21f6129c0b286e509da1d0c51480a8894f42e42538f468e171e04914406f8d56114469b8e5518220ac40378f2e8e0b1bcc038405780ae1172196c0ab0e0a0cb48c1470581563fe4382870b0bc21c4c279836306ca0d84123802b003e1c1c887471381564ae43a084208e1739f4055470788f2451c88447058e0a1bcc2e8470581564abc1c0929309e50e561ca8f248e0701548fe4395a0ee126c83c43918e060e541c890148e074bbc839452f9c3e111c6fe40ab815614ba380c8a308b91bfe46a84208157114405546fd87060e243b5876f009210ba37dc431221d0b0e018801f028106f606580db03fd06b63c08f2d06c60b0a055c7ab035a48ec8818389024a488c2f082350de6007c02b8049009e00ac5e184e5000a43ec86b80ab03791be606f831913f506b60d686f5a3c24d3a0d6c6f3046a1784038800d024a01540a0803108ba139411e8233035a10843d58295073a00ac5e190fb21ae06f2379c2f706c2081a377c6550d1230fc221418183021a1a369c24706a600cc10b80cd11fe27ec3cb8c6c8cdb143424f41bd804613b46f38e010cda06f2367c79f073d06069259101030119f63c0867c837b379c0de8b1682230a4c1408110807718fc2134039807600e4000428da35e0a32088c1111e451b2e0b386cb118116a62d488c08d97126c244901e8d9318ec362cd690bdd05c60b881671d291b0602b805907111aee34b86a31c2633a46058e51139634c2320c641221e146490746b98dd61ebc27646b5a2d643cc09e83888d5f15c4310c4530c4117062e985c11c551aa629d93470d3f15542b9857508a604d434ec0e309c11a6e8bf918307111a6606f80cd221226fa34ac8d5231a)) (q (ReplayFast.packedGroup 6 0x112071c1bd004e0e241c1813d0376038c2388657042b13ac27686e90dc2141a0ffc47503fd06f679681bd033107fe26980e30655079e08880a5004e153c3c0806d0d3e1abc2cb93c9026a079c0ff82850702492a0ffc30d0841079e23a82f082230294318811109c906f63748a0e82230294318802700da1a7c35793c9026a04440ad8421066e0d2417781bd100243b40aa820d08121d9c53841bd897213b2088c06d0d3e1abc013854f22060e0c3b780e30056110c21082db09bd029601381e70f420d84061913524760acc29d8781037a492c0ff80a502222f5c2f2842f040e43da088c027056614ec0f3923b226a030c0de81ff014a1e841b08781085e081c32540a586c21e843c0924b0a9e04d410a828527020234047845f014a03d433989970b3205944a08111141907fe1b080270f421e0492580c3226a48ec954823906224e045eb81350ab603a42f2897a837b079c0619135004e0aec159853b03ce0c8c91d8027064a44d417b87a106c21e042a783a1042a054c1ad81bd03fe099c0838b1906390d6e91d80270f420d841cf933d083d0c9601381e7018644d415d83610f020d6c2d780a505ad0c8e0f382b30622001215dc14100520aea188d23b06c244d4013826101ce166c4cb808f082a081a05fccc9017e32ea04dc5e52446007c5eb847b0136169a186c3370589079e0f382b300090bde26f81f9221d0b161c182a306ca09b20f3c2c500da0acc29d802702d2079c23a82f108ae0a02178c4d306560d9c1b2858683cf0b140138169056614ec0f382e788ae03ea0f3c2c500da108401384d306560d9c1b28587003e0b9c46a81e685cf0b14036802709a60cac3ce851502d20acc29d83890ae203ea15bc1af056d0b1615984e485030a0401542b7883a11ea159c02708420d2c1a282b3247644d41b082b709e50aee1b087810bca0b1215bc7a10f02153c38142b388420d3c15980dd12b5046e08d8de2856710841a5834506760d3c2d480d9094a0acc01384230bca046c6f184f285670acc884842283771b040dd42b388420d1419d834f0b52036421181cf02364faa150d1eb18fa055214cc6fb08b9085e10b82818bca0592127c591074e4a8210bc54f0c2907e62b88c84835f037c06683528307443c900816580de12a424e84a31e8904265e18961278500ee084803b0912126c8534109a1423cd4247909c816b194c568827f00690296329832a813703748ab4059a5c62d0a028d1e10645009e01380510dea0e22013c051004e04dc3f5917f049e43ca028c051004e1e042f181f926c620742f0813b0bce06dc36087b50d5e0bc2028c027013602d40b0810900b2014422e802d006210d4052811f0009029617b800d0212026c01380b502c20bdc02c845d086610d4052807082c306bc09d86208213026c36080270cca48ec88180b508ba00ac218910f09ce4ae205ac09b016a009a080c317054d02d622b845f1e3e04ec33283110ae902960d385f2813f027c2a1409b804e4ad404d80270c0208d40288781056e02d4037802b000a0dd405240b5804e026c3c082b70c0208d402880a50cae14345e1838b0055029602884e48137009c028809b03f23e84893850f014a14fa04dc0270c0208d4028853b00de022c14580d6811714ec05a406f894e12642508f4e80a7376c6cb85251b7d0146028806f004e17842f18053035e1aba029c13b1876014c0fc92932282022c99d406f80a2009c037813b0cca04042ba406f80a218c422b405180de009c2f085e3035e04ec33481f918760c9402880bb257202b4045c2f1120101be73e806f0116026c084816106960dd4994874882c338b420e837308f90426759850d0f3e1c3204dc08b00de009c2f3823525721b9473e878125c64ad407f85a90056026c7fc84a70dfe0594140839481371b940b0408b804e4ad42f382351cfa1e0497180ff00de2f0c009802b226a026c08492af06960dd47b982a503de07d40d3874901161cb428e85f0821338b41b98090813748a4210406f804e179c11a92b90dca39f43c092e3256a03fc91d838301360d945e18183094e0acc11a8165021201bc8c68748830748a415386e51d66481439d80cb0a6901be867806e82c30584902409b8056026c2288dc88203154c02c80bb08b5018631f84de80773cdc2418f3a804f009c01d86b50d360d24080403b804e00ec17581830076009c10b82a10d8201844e2923b0706440c1c482a700da0d940dd818d0056304c2b883370692114c173910e80c3060c01382a104720aec14c84208083010406b8bf31b92365c586877900c10aee360808f0866135214cc18306920cdc14a823905421b0401d80270f020aec03684d5006210c4229829907920d8c18687a304050f260c1802705420aec03682390d82135401885551d210b9e74c82e685331e042f586890e160e142b8910f00560a6494742bb83060a540139135079e1052150c183042e00ec01382a124760e0c8818389054e0a8c036877106ca00ac09e83370692135413682bb21f6130425d853f09bd0a8615084208577194c3c0844301ea19fc4b883631d4a1b72150c03b0542009c0c182390482023c26284d48543060c1a48337052a0bbc11c8241042e00ec013878107920a84036855509aa196422182bb0392304c1b1830d16410aee32c84430e1611cc06c8573084a) (q (ReplayFast.packedGroup 6 0x178a069c38306ca27142c38389000e0464069807b840201ea069c38907060a9c0038771023215c43b7828f0a7619b4069849e851f15c4100805503cf10e420a41198732381203dc07b022f045c0ba81631df1045e7fd81671e15026e3c08027230a040c0658018810b49ec08b809b048202140f383850282046408a8e0c83cf0d8c0c680f903cd09a68b5807083f340540b1904e816b14b43488392811311ec91e92e101be0882042c09b048202c411c8117000e17944f880850dbe02240fc818d006a0e1408a806713e2179410083e5016a307c329831b0e1230620fcc201006205040dd40b580e201e414b8a53072232c43488cb281131e0410380e90ee21dac3b78363031a056428a84390b0102160038067000e080404d8117048208e4042853b03f2179400280b50112001c03c829704d10a164f885e503770e143b58771259a1e042e8802700f20a5c0658a5307223a940dd8bb8816b1e04142818d01690a162ac80e1000907e62f28207031a019c03b8164822f0bac08b418f8dbe0c2436a4075832e0c2403a4117813608e412084d500620304003811704ce4b340c780270816066a0c7c03102b219640608201098a063c0cd86270a32147422193db03f201c2140c03102b21682134c0d50bc6294c1c88cb9196e1a846584267806206f208bc09b0472090408b85af0009095606d80c906a9091e5fb83e4822f135408b83850ed6196426284ce84631354018821597ee48d49f541ff9efe07ce2848ad507622be208bc1f309a9026e003820107120e0c88181170ee21dac1b281ff2446012410a85e50a7a488c024860d01360a9c6098c1e842b07fc1c492230092001c1c18117042a03240aa8007040208c210ac201042a08c62f28070842f0d547cd421582aa036c1aa82a683ff0e0c1c4910306ca07cc17941c988fe2f7c0e4410182020a420f9c4c50829079e3b781990319074e48e9117054907061948231006906f62628e90837712bc0af8f79201e0b5480541af845a0a3a0d0c65904ca44043954199897648ca0b4c0c1085d057632c86dc829f28542f7414b9c3a172472141118986498a083cb410cde380c1ff802481f7113471140f78f5a34e2069c4b3088502de60e8e651a8a33dc71189cb1cd1009e8b590f300920e2200cc2f505fa1b8c30140078032001c03c8051084d006600383890fd6109c00392450711001e00392b501a6169400c80270f4202da069c019000e37bc06180f7018a034c2a185e50112285c50886a1140503de2728019004e48ec2cd80048033001c95a80190b4a18ac00c40e38a2608ec121850a81c300c43ce861281130a640b2406f84fe096a00cc4210b52001c013806f011200641a580e1070a04dc38080e3005606c407f40e38f0248a410b40e1800e16a400c806f069610741b880dd0ede1dac3b880f70112009c0aa85630bca314430640198b5201bc0448007004e00641c2813701c21c040718217077d03860038385026e04c4013878104b609fc00240198b52022400c40a592523672022cc0f008a33aa00cc36306ce0062044c007004e179c2c486c102c2116c219833706920682037c5a9000e009c94283890706144c09887710ed6022419d834f00de1832044c00707060e2409885a922064a1400cc019004d01be21c81a0808b396c70b84691ca500663b58771005627c42f2860d0cda06ec03740078842009c00c87a106c2001c21181f3008a02dc0ae909b062501163d08361018644d491d87810b9e10bc103802907460a5499e83d9008a183c0e940198842001c00c802706960d142d4842303e60384307814f09e6495c612406d8a2e309202ac6cb04d1006600c8055047a139202ac4210b52015403683850ede1dac3b88019000e009c46a8423020e07cc1a982a10632282452b82b680db009c003838503f60cdc00c836702b61dac3b8842303e6036415084711411015602a81af000e009c211810703e607049298c2480ab16a402a801880c304546124055866e001c0fd8055004e108c8f581f301b2183c0a781410062045422e9411005601b403085aa80db11dc002401989ca108419b83890706001c0fd806d0ed61dc4013842323d607cc50480d908ee0b12003c0191cfa001c01387a106c20224050c20707410226003923b003208ec05286e9004e1e841b080c3226a153c478813504aa3154044857309a60e8432e919725410066052863100320012044c6e1141e175a022c36109e500660038361018648ec01387810622473c1238997070e0bfa003c0a50c62108402280a1014a19b400c8007259a052c1c24007814a0284022866d0032001c97080fb05de01540884019803202240478111a34613b207dc02707061dc43b5809a800f011405080a5004e1e043ce8477093e04440b482ef00aa0e0407d9217000d05a68818383029706ec1404111808a009c23b8337069203640138169008a11d405085e50c3a0f5a022c0a50c62011207dc38109e5038e0d7849e808b028402280e3000901163c08019005a03140698f2d03323e9c022845d01f5038e01380a102220e141c18055005e038a088c0270f3a1712071c79d0296179410e40a1814a009c318811103ce06f40ff92e101c602841c281bb1e21028601381ff25c218c43c0813d026a028423d938104761a62050c453083a11c410a925d0142) (ReplayFast.packedGroup 6 0x19c02a874900b2114433989870439008e01080270192145c01d85d91cae0414003918500a21e043b8836700c20264971806708a2261c18a8e91074e008a030c021004e1dc43c080c500e606341b3805586521ed40de86ea804708c40fb402180420d8c966910304820474010836318fe1e0402a80212206090479682390182008c96682f300d60d8c00385730862091c038830f229e443c033402380424b3488182410076008c0a080610bc1008e010836318fe1e040118055a5c613fc19c82a508de09e2011c02106c6440c120823918fe00ec00380550046019a02ad2cd026a3cb40bf863b033613fa011c02106c60f8c1f292cd0ae200ec2ec910304823cb411c80c1048e31fc003878100f618e42f480550f6a4bec07a81d3054a1b843ee8023010a38043518df2810b1ab4236407ba59a15c409a8f2d220608e4179824106c631fc3c0807b00aa1ed495084bf03361374342853e80f74b34796910304720bcc21c92a08043001c03d80c5019e07f4010407b800e00ec3c080ab00f6021463f823d09ea488c0278067029e034c3b5877100e2045c187817f046a046c00c4085800e04641c483850482063403d8781010a02640068389124e2fdc0808451130e07fa042c00d06ce001c0aa815901b60954042826a823302ac1618057000e019c05582c300f604640b2810104e205c486b810882e31e040b84175a15a421435e90b282cb01ec0b2807082e3378c87b85ab09c22b4492041658076053e5fb8c251c090466003806700f60592069c3930d4e261a03dc03b00f618ec06983850ee20d9c362410183a20a82069c03b00f6494c0558c250bc101ee00380ab00f6178401d8bf7184901ee228807a815702ac06986190709034e0558135020215cc06980a8820f041c08bd01502ce3cf2083c16b02f63be2080c7710b05034e229869c815702ac1c4838517b608e4120877106ce065c748408789f2021c0b88ef8815700ec09a856d0d9200ec2ec800708a2381403dc987022d01e63b984390cf203d436e82e9054900ee003820100760314013802180424d242e8403b800e114401d8c7f047a1dc43b58363013601e403d85e500f300ec63f823d0ee20d8c3b5809b06ca13d40038201027a0bcc03c83650202021414040a988c21052042c76b0b0901e601d84f518fe0d94179813d047a1dc41b1876b01360d0c2b88c7f06c60d9411e80070402178c0338101213611d429d839900a900ee01d82330076001c100807901520e241c28367010a009c8c280c902aa27c40dd40a9800e11441008085004e01249f7810324460a5c4f88a53072232e2042c00708a201ee4f88201130e3cf40ba904e80f3179401dc007010a0804054803b06c613fc12380cb0d6a01c41b184ff01961ad419c811904f20a9201dc007040200ec03c8389070a02ac12087710ed60d9c0c6843100d60e3c058815901aa06ea03cc03b000e080409a80790fae452403d4079827a04d4054803b000e080403c896701a608e40ad80c100d6041a069c9670f02034a083ca8300f705540384079827a04d40928007015200ec042845104021e0403d82390702056c060806700d60854083807103ee009c03c87491712128c2468673215101ee09e803b070601ec0c680270192145c0a7840b27d5053e3b581e70a2901ee09a800704020854038403b800e02a40428201029e08e412084d5006200ec302807b150605542e880b5820a009a03dc0070bc601ec0138079052e1d241908b8880f708042e8803117ee465c9f5403b829e08e412084d5006200ec0e080b08077053c1c0823904821354054800704021e0401d89672452060403d85e3006209fc05a4181806205640aa827f01b609aa01dc14f070208e412084d5006202a404284510f0200ec0138079052e1d245c484d309220c840c0403b8ae20e04018800704021e0401d807b00aa10f42c685e2807715c44ed812502b2166403381070075053e00380a9010a11441008389138a04942b880670bc6053c0139185020a03244ed81550a2e041c0fb824f046307cc118848320723eba118d04b02c6404210ec1f7091a126484e41f7a026058c826414f871215c409280070f02034c0a787dd054d053e2f184510402276c0838399022d034e91482a6815302140699103259a13fc11c824105e6032c06f80c10152150c0a7806b1309053e2b8814f097226120a7c4ed13090466248863c81a7021400380d30472090426a80310232009c14b80c918da05540a78005090a11441d4806701aa0e440fb414f8232009c064851701a608e412084d5010a31b414b80c1029e0e142428004829f03243c08381042e053c2c993ea842f243c20a411981a608e412084d50062030400382010232085c1c285770ed610c42e8838f02b1085e120800704020e040388031000e1e040ac815501b6095413f826a8233034c11c8241000e080411885d102321244002411981a60e040038239048208c403d80c10402046405ac0b5022d04663c084d30ee5034e003808508a208043c083890706271409e87710ed60d942c3806501a604640138103019631b41479185000e02f406a82dd14a62f8208cc0711c0a455c10e80db019211d410b40d3870602141b289c50b0e0e2409e80d30232009a083c2010b3e2a44083411998da0d9408c80cb051f09b41484119817a))))) (q (q (q (ReplayFast.packedGroup 6 0xe04013813b000e31b415380d3008a0b9a056c2ab0bd60c7c1c080190276007c016836700ea0d943b7876b0ee2001c010871b01da02b205bca5303f2261c1c986a10f7502b60ac80670bc201c404d8027020a05b43898092814b314c12d408f88a2261c67a8cf70a0a33e2043c0ed0ba101d600c878100ea0e0c1c282410262168a03ac01900421e74021c77118a64954303825b0872010a010c01900423cb41b1825b18fe03fc036c18b0aba13142f940218032001c01080ac808f2f441f68be08043008403a8087008e31fc4eb832f0995011e00380190042019c03a808708a2261c00f802d00660b3405b8431086a10dc05e804700da0334843869100a6034469d4047827615d4357838506b2011c05f80a5011e1de43488c152426397a05fd0ab092a3cfa023c047164902f601880bd0d120aac340838309220a5c0ac8106816f00cc166800708a2179c033898700da02fc05b80bd019b023c066869101a102de2d985db214602dc84240878dbe196404386d518fe132c21c82aa81a3305472f8e63139633c2066ce1f1c3a1bdc71240bfa14a421c05bc44b00a5029672e8e4f0dee3952047cb371a8d021e00f803100664f6c36f810b04ca13041638c1301962ce2010c0210009014e70f866b1a4d011611e82ce8043008400c800700ea4f6c2288067130e0114047843108ea333c2f385b30bb603e403681752146112c70f4045800e006403a802127b611444c380670f0201140b08433086a4ae487884e701f202dc07085b30bb605d485785271c89011632a801f005a00cc25c82ad088500860438053086200642f38007011e10ec019807501a200840668c210a760b340748045051a06ac3d890a5216204fc2f9884f014a02fc0be83db0afd01160a080450d2e1aec72541418a761a8c3488df7039a390429090a08043001c01040d1810e014c21e8019011e00cc03a86d502ba1b8c1638c132182032c3c4408780a610c400c85e7000e11d429d85b30bb6019c22889870dae42ba03bc7690ece110a029c08700321e040298457027613d4271405380a6034463f807681a31dc434540cd98fe08f43b5809b019901de043855e80a700642198441010e01d40038451130e14ec03b8257215642c4852848300a5021e03a8659098a1b54371815d02da00cc16380cb18261e2203bc5e70d021e742ed808680eb001c00c8075011e01dc4c5825b08620594318843b0e4611d406840778032001c03b80ad9316096a03bc01900ea023c0198431087a179c03b814100663ae44eb800708a2261c0198eb9087610c400f851b00ce01cc84f907f01a211d45c4872d240a02b418c90a11f5e424c26682d517f5050618d84cb031d01de03a803304ea007c03b823d052101de00c80750862179c01982750876007c003851b0f02019c2f282910282011c03b8051000a0a141c08672811f023c21c825a80eb01d4318814e82ef42a424690ae80db34dc72e8ced182201b470c417191b206e449688b10ac105963708c55199e096c0aac65901f206620a7c007029e01d43c091e708a21c8c6368c67130e055400c807502c2053c003898b04b610d407080d082ab00642f380071316081412d80310caa29c40aa85df0b6607e20a7c0750032023c25c825a81a317b42f9851d09ad02d639185d70da21b1c06881a0810f001c0434075800e006403a80b4821719640c740b59bc2019c22b8109016a024a069c31906a9021e6f0853b00ce115c0494075800e00644c5825b00ea08f494285e480eb021c069801f006200cc00c80070bca178c09d85e704f60e14080843700ea28c43b585ad1712075c99d8205036d021e069801f0caa1c440434101820205540c981b6810f001c00c8451130e1794248813b250a1a1c033810b052e021c96d9171036d034e0698019000e17942f1813b04f60e14085876b0b5a1474873872b01961062069c007003e00c401680190bca178c29d813b250a0ea4033810b0bd60a5c069808681d31de4074414d8126019a005c68900160a920a0c1831d3a0a9208ec3f91559024e049811c827f370c6e386091986082c6a8411d890e42e424690b68237388c3788e2482330b8c242407b8d4638da039c07300f63862030c451130e018208bcbe1012a3582064c8ed1c7e0322081cd371cb235ec72e862d1c9d03a63bd8ec90ce23852066c2a7062e0a8a064ce1f1bfa172c71a40619a6e33b472a835f00c102ae85180ab2109031603986912636397a055c52f00e601ec33840858dc248cc19686d480f7111c2258df280e711242258de680db272c72a40619a6e484c60840598a46014a02ad36104ce161a025c0e902b101061ff83f715f100ee0f181e11ae9008e67b83b11b0d00861c98531130d006601d802100a2009c08286490042009c0648073003200ec011806d0bc1008e1b1813e803300840138105000e461403980cb018a040c028803b0f02176472b801906c6440c96683e318fe089411c82f3026a15b42b882a90592012c32c92e30916131402087a3088619cc02a802302ee016435184111af6078459a405999ee053471b40558d4e1ab46f88ceb0cce38ba011ccd50762358200cc021004e461406581030f02008c63f823d0ee21dac00c40238042009c01d85d91cae041406680070196031408180510f02008c1c1838504720bcc09a856d0ae2) (ReplayFast.packedGroup 6 0x440c120823906c63cb43c084d5008e1e649b98d6c808f0034966836318fe440c1208135019a091c4938451000e1e0402380870112042410080d50bc6023c27d900120b23e3482b81f3076237a4266807d0991011e006836318fe440c12082391e5a1e0405687b50c161bac27f87170f91009e79984c7147e03740a485ee801b00340058027009603d4006800b2552009c072812508a2012c2ab84fd000e06fc023845700e61b7c037805f184a0c040a4404b801a002c3d083610f02039409a813d018a0092013c00d08a213f4003800b255206fc01382350bc2115c0398129024a0b0c23e90b70372382470e84651b4d009e003800d00164aa41b084510f0204a409a813d082a13ec062802505ae12fc07d808d04ba0e6c14a872d004e1d24002402781521054255812514ce012c29c820d0c72076c0be80270ef239547278e5d020e1d82013c4fd037e2374473880b22f2009c0d180a5022d03169b0800b01b648ea037c0c500dd011e228800b000e37b4023407380e603aa023c5290fb223e408180471296016e346805a8253003407240fb801a03ea083c9b71cb903ee91d800a81cb44d4005400d83d20032062c20113e217940449052816b14a400980b1a1fe0312037caf91ac235d46b3819d1ab1018e0398529008604640dc86911c39016e07d8e00808f237446c88951162198c3ab864d0ad23872021cd7b1caa34dc67680e5182100860108e548047114400dc457002616cc2ed853b008d0036011878102ca00341b0879b004a0f7c00d8174804b085c16b4023a26a00360068451000e016c03785b30bbe008c26580248047114400381290045009610081251e3600940a7813f00860224031406f801a016c0b2855105ae04d409e84150066065c4ce405b801a0594003805b04921784003860b0f024fac05a814d0f69003600384f508a2003410080c70b66177c03787d70162006c083400d82ca001c02d8249001a17820bac79b07420edc3e3416d821e3c0c4734165836200120b0c54f080503be1a086e713ae1534077833482bb1dac2dd415b8cc64c6c3268e5e82b3188c136408784022f8457c8cb91ac235bc043809510b5053e1d88bc6829b182c02d86450e761f22037c14d008604fc0448f8d1fae0254037405b8c160c3c1f3805b0bda15046b4414d97c22be46b0846b1acd009610080410049050633b8e30827f0ec456a400da5a2182c0064123a59e048c0ad4129808a1a3408ecd7f076233c208cc7ad0f563502006c00d2541041e0ac85b3020d043e1fc83ed15c900960128be0821308043bc8e3109d20864676402595f235840438024820f177c77840f98f3e09843f840f58f020d32076ca890cba4952074c41b07c902361d2839d03b2497c9f5408384ca02342eb808300690386067822d02ae312206dc239055a06f40ad407986c2440c11c807909fe09741d240d386c21e0424580cf055d034628e824c819b440c79683610f020a7a065c60b1f9a2c4412d8033003e066a05fc2b9001502f62a8813b1e6501562a8800b0f2e194c200836506ce015205bc5e30f32186c53640b58292494c74c8c6e80071b843cb8719000643ec36640ad8c1623f40cd40ab8dc24502052c1e1033d02260f681e116590106020808917c1023e97092a117ae4c8497d408980820472043c03b15f101e606d82c907c501d691884bd049901be0948c0480db043c06c40618aea4afc3b48aec808f1b5c03990b8805b00b4023405fa5c20224019810a80a306e402940198cb60062025ce990152052431c93ea808b33b41d88d7a80870ec466a402796762b9457c8aad18562d02010cd370562304200cc5d7016a0234132400d9c360eac483400b80322a4c3c0800b0132010c11e801900160084025878125c62ffc0038451130e011409d85e700be0032010c7810016026400380210086019c00c878100164b8c2288987263a08f45ff8241044a115c039907f00a6009c1c2812502620144039852900c2031445988950b9a15aa028c781002a01ba021c00700321e0400592e308a20e0c94287710ed64ef404c8065130e010c022c45700ce178411a80aa808700640108383004f1dac021400d89f213da005c005003201d40058363136a440c9668c7f1c0a244c00684ff01961784134400d80160064796806d04b5002e00c800b002a096a005c019001a0e1409d807518fe0e0c02580070f02002c013843b046a178433980f50722023a013c007003211444c3800d070631fc1c2813b00ea012c013402d87e20fdc684402780ce08d42f0817712ce041a005c655003200341c2813b00ea31fc1c1804b000e1e04005843b00f208d42f080448017195400c800d070a04ec098807518fe0e0c1208239000e002c14b86890e3a0b1c03385e10e26259c049400b8caa00640068385027604c41c18241047231fc0038027001605b403387130211002e152800b05d21c4c0a64027803200341c2813b00ea1782006c771003202941b3807502b2001c0138389005a0b4c11a85e1001a011614d8051016d00b60138771004201d400c82ab0bd60c7c0168289187e17b2016c3890bd60a5c155831f005a0d9c0ac871b010d009e00f802d06ce01d40ac836500420064003813b0702009c23982350bc20a4413a825f01da02dc08c8070804f0aac2f5831f015a006429b8c6d06ca)) (q (ReplayFast.packedGroup 6 0x1862f180f10f3e020c1308061011215cc047839f006a10c42f540c7877a359c4818d6e818b0a2c00180bf8a021a8c50e408f86da044c04740bd993e1a3464c40b787fa26f205ac0030516039c0588e7d000615f41f787a4816302c45da83f1188502c61fd83ef17a1027e6358d1917e62c34117812f0435016629d84570bb6016203eca2700fa027c2a240ad8f1a17e43d48a6907b902a60b887510ea6159433140a58ef2236447688b1112202a434680a48153327c1be8e22814b38741be8c9880b301cc2d990b9007b0164723865f1bb5005e959810d007a383420581d7002d02866508c8b18ae32040ea8c4280ff1b8495984bd00fd026e95a87a10c0e30942ab81470c862e7c6ff925f23a209744d54093903a0ad419b8046811f09844cb408d84c20c841488179011a08da024c1e505460a440248578811b05444cb408b8f3e194c1f48089873e1dc41d74087885630d2041c36b04b20e7a02bc45d00ae2b0203fc0d10da9004605386e11a7e00440d9407d8dc2037c25b82210dc212dc28884ea80f7094491883d480eb1b8403a401183ea07bc37480a7067a34fc17c82bf01b212dc6678011038a4f6c50040798dca4462023c551008d01de3bc822f219501be3d480f680db1a4450e406b812a29f2032c6df1ee1018e36f82288087194c021405f879a134202ec55104cd01562a9806a80a30ff424b404f8b6e0a1a023d36305c201b2022c9531e364b42021d3610aa207c201fc36925ea445c074402f805e4b4201dc79f222e0b3416590cf00ca087c06f8277132e167407e40379cea0e7a019c1ef083d00be04e82d680570f146194029879a0ee45b1402582620d843c0823b00d2080c21f8cce8037006c0128029019e4d0c0ab8326804b006c0198025005e00ac098813706c21e041b7855d01c500be012801b06c2000c017802b026e473c683403380060242018c137239e0e7a016c2ad023d009600d80250c3629e2012c01b0f3600941b0807e804b00ac00d879b06c200b4050879b06c21e0405d81b1004900be91d801a805b000c272402ba26a006a005c00b172a16f45cb4023963e0f2c617401b800e000c58f83cd00061362009c037070608ec26a400d879a2912005c5d50b862e42001c00d00060d8c005879f2311002e00580130c364bac00580130f02000c1b185571d4e186c00687971e5a2fdc0c8801b0046007c2da40238f2e466c30886168027000c1b18ab50056001c2288041001a002c3cb8023005a00c42ef8e050b66011c092800306c600bc02883e502fa1ec446e880d112a004c01d819e805f001c2288041001a002c3cb8023005a00c42d985df040200bc702800306c61e043298719035a1dcc086804f0a8e021c0448ec3200219d40a083c31bd100c6399800c805b000c1b18f2d001a00fc09a854a805731e40014023a59a000a00dc003259e090411c8f2d001a06b432a812280070034001879d1e9a006a00fc13d0751006e00581e900070034037800306c200341308594800700343cb806308a2001c3c080550006262c12d80330062007c2ae8a1b004608f402182fb0035008e2288007001a286c05f8119005a015444d802b0089000e02a8063000e000c11e802309e9010e38c86e30105008e2ef8201244638140e54003801a286c228805500060464003805d0a52010c011802b8a5223b4448802b0896445403d405580c616fc9b0806300aa08f463f84f5138a0d9405e80770b0d015603180c70f021544006879700aa01949b08063026a04f405e805f031a01de19484fa80ab0154006400380c600342288003003501be1ba800a80c7018c1ba800c80c70034399800a80bf003412987970f0210343b98239044501760878af907e63422006c00d0f020264002405184021eac71a8cf507d60b02023c77b0cea3aea011c5290232349c66e8d6700a605b2009cb23164e4bb4596400d80260d8c55a800c8027008c009800b2552003491d8bff0472089489a81251bde0d8422880070f0200b4610807308ae01dc07685e513e2014484640138046004c954823d18fe01bc3b8876b06ca026c0ac829d06620eca009c00d002648ec112804708a237bc89a802306c21e6c26d878119120464003802d00e627c42f2908d016a0082009c00708a2008c02f822500ba004c2948043023200b4058405d80c6011c006813b0bce49f40b0805c80c7017c023822508a2008c08c8007005a01143bc800d08a203542f18de100e6032202fc04700460034228800707124a14092802d002627c40314047801a008c228804700be04ec91b812517fe089403bc457046a01cc2f0908d00a60084113815a80bf05741c2404782ba0e0a011c00d000e1e04011804700be002c1b09135247604dc0988239035e262c2eb405f83d2008a02ec101016d011e011800d00ba002c89a923b0f4204dc09880d280470034228804700be008c00592a9226a48ec09b8131047203842eb825b00ee1314085407788ae14ec2d985dd0392024c04540238f024b8c011406f81de31fa011c05f008e008a02fc047001a1e0402e800b06c244d491d8137026208e4070805f04b50176065800c808f00346f7813b00160e140ae800d04f604ec02e400d82ca00341b18c7f07ca064402380790015017e262848b0336115c97d807680974b8c0024047808e08cc0064047801a) (q (ReplayFast.packedGroup 6 0x1e7c2698400808f0f1c6c1403ba476005a01bc007002f0044145801712ae0f044d84019974e1a4c731401780220a2c00b8b570d5631aa00bc037002223d4145801707824ad40238b8d025a39f45a4822f048a050c74d92e300322e8c01d8b68808f39f4175801917462da401d881d06760d3c023403b96920ac4327822f152e049c10d883f1056230c03583d3170d005e01b801111ea0a2c01d8e7d07822e5c5a48b8d045e0fec3178017174d00ee00888f5006e0a2c73e83c10efe2e5c5a4803b152e0ccc9718b690c5e290c5d1803d85620fec6698076807708bc09381e300a2025405d8b86806715243c685f9006500e611783fb03bd00de00884e4806b23ec20b912a806700cc0b7816304564bb2019c5490c6a44bc453815f0b1500c61b0923b006244d200bc7a903bd004600a828b0006004400b8ff9188200cc9dc80c6802f0a2c0018017017d00ce1f683ef18ad00bea0292b510822b1200bc00305161e94008862f002e00bc1fe837b07de0de419e82d1082609bc145841f0afa0da49c480e7039e095c39180b7030e069c0d483a51fce3fa47ee8001060a0a5c04b80391de500be001828b0f4a00441f780171f3e0a2c6a2868d016a34ea00bc01100060a2ca0280b1002e4ee4562401785160fec9dc8aac802300447fc80608023018400892b500c24a0c00b4019915a1e8401f40178516000c00b8125085a00143cf826101060e7c3b885791bf2079200bc28b00c218bc00b800501ce13f414580030ef223b489180590032173404f40178516018431780030ef2001407384fd11da448c3d282610f3e0e7c1ac877106fe0894024401180c23fe4030802f0c5e004400b8003051600cc19e8a43006a039c01e8225006e014c0b98779024a000c0548445007604b47d1405394861de447388bd11da22bc46e88a91c1e31ec7118e1f023605bc0b9812b0c9e4c6c35f863715e2113a01bc2250ef223b489180030a0600dc02985c90ef223b489188dd112a000c0dc8993088a00ec7d1405398f6086c693403d867a02e401e403580220a2c030802f0c5e290c019833d002e000c02b80a5006a111400181251efa3a3402d803b85f2029c05c8ccf042606d411f8624806b000c01d403380c200bc3178011002e000c145877901fe308447388bd006600d409686c3193e328462180f3176900d60298e251c462ae470f40338c5e03fc610877911da448c46e8895000600cc02c92ed006900de1308003011e4c4c73582a2806b27c401e856b089600dc6da402f802e000c1458035085a050c02a802e80b331ec69383e118090156001842d028617944f88eab013100d61458017007a005c0018143051610b401a86e90bca27c475587b4807701547be40358022005c145800501ce000c2f28119085a050c4f880191d56014c01d8fe2802301847fc8010805f27c42f2802e8023004403080a10069015e207868d029500f64f885e500e6115c01e853b2171015605e877911da448c46e8895014a19844c940358022005c145803501ce001201ac003085a155c0a187a1006a3834959925f03ae04841d0403593e2179401e853b1fe900663bc88ed0372448c225809e802301847fc828b002e016403080170032000c0084019802e16cc2ef800302860a2c2168eab25c60062017c0730505006600b85b30bbe000c0a1828b085a3aac8f38058802f0184145801700324bd40738ff9055218bc12b85c71cbe1a446eb401980c23fe400c401d813a181200cc01700c20064002801d005e36f40a9805c805f1e7c04182610bc6015404480c1006a023c2ba401d800600bc18a925f1b7a001200cc01700c2007400b80612506006200bc0ab002d00ce6458c09045e140a00bc01700ae00ca02ec421084644241ea40578aa21dfc3cf826101ce194c17f805d0616022c74884fb00970e646de4017802e0182019c77f0095005e2a8877f25c618bc01984bd1b822c6c02b8016806701b4019833d030901b63bf92e3000a015e03a808c806f01ec210401d8aa24ee405d8dc1003a1e8403d8057014e0be47da8179006d015e3d080bb00060b7c002807b0aa23704130829d21ea107a00ec5510efe178c04382ff000900667fc89848023004400e40178dc201b400c8016803b4ee40aa801d08ba3fe403e401d82aa1b8425e801d0146021451384ef0eda01e402b90ef256501fe2a88e0d00fe303462440a184a201d608883d5084101b63708075003338340c4801880c30a2c00180a100da018406480c504c20c842318c2524aa181c26389dd0b1e0652036c28b018a03e403640c98516000c050808d84c21e7c4628b13073a30341db85ee80db000c046800300d90186145800300c20282063c42b1a110286036808d9afe0ef464c408780aa04cc22a81390af50186145800301421de40308087018a03e40638a4311da22bc44880e70516000c07c8943018e0d4450e808d0192315c1048d6681931de421583bd080a31ec5da867b0719021e0738061018a031c145800301f2153c50e808d010d031e13084631e023ecc38783f504e60c0c3a481051e0d021e4a1864f0f5602843bc8351018e021c62b8bb5080a07b44828bad0496147c48a85fa818f193c3d583bd1a122f841ae87b2811b3ef411f808c814310a46ba406181ce031403080f90516046400182ed0ef2239c86380c70141) (ReplayFast.packedGroup 5 0x304400887a90f6220340498b35002a049c6f980952322069200ac017001632544f7802f003a005200bc77f0f6a1b8401f40158016004400b8015011a393a00bc77f038e01fc22a80428027004c5ce400f8016003c2fa800f00163722007c28b0016004c0058c950016003c5ce40158042395432886f70bf5003e0058e0b001e002c7fc8e58801f1ac4007401387823252007c00f0026002c1ab4013801e002c71e400f8516003c0058b9c801f004c007800b0775003e0098527002e1e6c00589ef1af6304400a80e704c234dc3d68a770dda003c34140178026002c29389ef1af6304472e87a90d2e29dc72786ed0de21e7c1308d951ca9004e317800b00260a2c64a4013802627bc209800b002a039c233806f0a4e004435688dd11b21ec452d8d3711521f6c421884f0ba618cc31b85f70bfe17f40b781eb04364bac0be89a319b63a0c39c4013801627bc29380130b720054073846700de44dc2fc828b1cb90056397800480271ab47184011878a3972005c015002e0d843c080250022002c89a8131026e168a005c011004a002c00b801306c200d2009c361041d0046012879f002e0044009923b226a04c409b8031047600b2009c033002e006c008828b006e004c00c80470516007c00b9135247608940928011008200ec11a887e80831e0404c86a500a1006652180530031004e00b804106c2009489a8781028a004a020c01706c2004402084f28033006454b4041804a005c1b08011226a48ec367813d239d00ce012879f002e0d841cf8263006644d40988137005900ce00b8361004a1e7c329839f04c61e041b08773018605a489a401f878e359a00ccb95009e2e32005c017006648ec11d8243226a009400c801f002e0d840058035840e4b2200fc01706c2002c012801f2269009600880908017002c3cf8017006648ec11d9135024a00dc1b0801b0f02004414586cf052e01242ef85b3006a0a4c0208131004a080c0398f46808308041038070803304c4016400b806e005c89a8125003600441458041001637bc01a400b80822e540058b73172e00643bc80ad00a72dcc1fc8a9680770f1c6b04033806e005c1b080110076107401987a100a644d40348211073d014e01b803b0022005c1b084f300aa00ca020c69300ad00ce1458011002e006c0208def226a00c42d981250f3e00d400c8693125e390c0198e1c80830044145801706c2006c02080530d2601643cf8abb073d01663bc8019125e35fc72185bd0159015e1e38d7e80ab1e84008827c806b2e5c5b98ba7171a00d45ca405380821f3c3bc8b97174e002c1838b9480a3361c1e38ba4803f04d400f404986c2)))) (q (q (ReplayFast.packedGroup 4 0x563518c948003114400083ad076a2d5c00780151ff2327a00ac45100020eb4004c97919290006228802d0046009400780051862049c1e08b61002a33b40028c3100464a0c256803119ee0d2c032819519aa011404a8001013a1544013861f001204540fd92af23b60af2018c6a30039005600284511862008c01283fd19c200b40078cdd0062005467c403386960652018c00513a6070a016c451000a00b40108ccb0d2233b2017c007001d00b600783ad07720ed4016800716ad00b61dc83ad000631ac1d683b900060202012c025075a0ee41da8ac500062a5a012c00515aa0f141e68aaf00062a32011d2b5001d004667683ad1929003e008800e80430084002811c8043001c64c8005075a33c200fcc7b000a0eb466e40118006004200cc019003b0f1400286b680330064003800501ae31aa00cc00500cd005e5b083ad16ad004e56a8bc701663352008c0050045003e002834680171a8c676400585b20014007800300160b945ce83c71af5003e0038005800a002c1e88012800b003c9418004801f002c1cb4005851600140058012800b002c19f800f00223fe495a800501ce012c04d40119ff2003c017800b0022325200ac7a91205004600792b5001600440a190030bc238c411a8e191d5a240a008c00f0c5e002c01789ef192a) (ReplayFast.packedGroup 3 0xa467c4001800200bc2288035001e005c0fd8023000a002c47b90f326d60134216801f002a0064751844b00210056000802f08a2003c00b81fb11ee4dac0119185004e00940028031012a4a0c256400b800200bc228800f002e07ec011800b250600b2005c02f08a200d400780170066001400a83ad001500560198014806b00746354019800a026400c800b075a005600a8c9e8017002c67b402d800a12b401280af00620254013802d26d6101c0b5817b22ae3b5a018c00506ee31ca016c005004e4dac2ec840722ae3b8c0b38f78804f10b425a4017800a017c5fe800500be005a000c00f000e0002004c009193d)) (q (ReplayFast.packedGroup 2 0x2e0078007000a33b400a80051862005c6768779001e002c3d480011cfa018c2568cf507f600e43d88cdd101a4abc01e81dd195a02ec1998013024e0092005c00b0022006450d8005001611446768c3100370084348801c80330014005845119da005667b86a300690046002802b19f1002e00180050036) (q (ReplayFast.packedGroup 1 0x6001800107720eb40044001800200140058ce7000a0f140068003184d002e2288005002230c4676800b003500460028ced00160084001869316c1) (ReplayFast.packedGroup 0 0x3c0008007002d00060008ff9001d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33255 : (runProg 6 (evenMask 217) (s33255,get4 s33255 0) p33255).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1.H1 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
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
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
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
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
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
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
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
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3951 := (m.poolC true [49] [2, 4] 1 0 (by decide))
  have Z3959 := (m.poolC true [52] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4233 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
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
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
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
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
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
  have Z5883 := (m.poolC false [9] [57, 60] 1 0 (by decide))
  have Z5923 := (m.poolC false [33] [57, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [43] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 46] [60] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6173 := (m.poolC false [10, 15] [57] 0 0 (by decide))
  have Z6175 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6217 := (m.poolC false [10, 43] [57] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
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
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  intro h12 h28 h46 h52 h54 h64 h76 h94 h95 h100 h109 h110 h114 h124 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u45 := (R u109 Z2295 109)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s33255 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3441,Z7198,(R u1 Z4 1)⟩,⟨(R Z807 u76 76),(R (R Z4491 u100 100) u114 114),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1554,(R Z5271 u114 114),Z1554,Z1554⟩,⟨(R Z2425 u45 45),(R Z5750 u124 124),(R Z2425 u45 45),(R Z2425 u45 45)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3679,(R Z7653 u95 95),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u52 (R u28 Z979 28) 52),Z4718,(R u52 (R u28 Z979 28) 52),(R u52 (R u28 Z979 28) 52)⟩,⟨Z1817,(R Z5388 u124 124),Z1817,Z1817⟩,⟨(R Z2660 u116 116),Z6041,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u71 Z365 71),Z3947,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1132 7),(R Z4993 u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1992 7),(R Z5515 u114 114),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2848,Z6760,Z2848,Z2848⟩⟩,⟨⟨(R Z625 u45 45),Z4254,(R Z625 u45 45),(R Z625 u45 45)⟩,⟨Z1322,(R (R Z5136 u100 100) u124 124),Z1322,Z1322⟩,⟨Z2196,Z5646,Z2196,Z2196⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6925,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3517,Z7278,(R u65 Z24 65)⟩,⟨(R u65 Z856 65),Z4543,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R (R (R Z1654 u92 92) u94 94) u95 95) u128 128),Z5314,(R (R (R (R Z1654 u92 92) u94 94) u95 95) u128 128),(R (R (R (R Z1654 u92 92) u94 94) u95 95) u128 128)⟩,⟨(R u109 Z2443 109),Z5785,(R u109 Z2443 109),(R u109 Z2443 109)⟩⟩,⟨⟨Z289,Z3756,(R Z7771 u95 95),Z289⟩,⟨(R Z1019 u116 116),(R Z4925 u100 100),(R Z1019 u116 116),(R Z1019 u116 116)⟩,⟨(R u52 Z1834 52),(R Z5417 u124 124),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u52 Z2677 52),(R Z6134 u95 95),(R u52 Z2677 52),(R u52 Z2677 52)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4098 u114 114),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1182,Z5018,Z1182,Z1182⟩,⟨Z2041,(R Z5545 u114 114),Z2041,Z2041⟩,⟨Z2868,(R Z6809 u95 95),Z2868,Z2868⟩⟩,⟨⟨(R Z676 u46 46),Z4296,(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R (R Z1390 u92 92) u95 95),(R Z5185 u124 124),(R (R Z1390 u92 92) u95 95),(R (R Z1390 u92 92) u95 95)⟩,⟨Z2233,(R Z5667 u100 100),Z2233,Z2233⟩,⟨(R u121 Z3060 121),Z6977,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3569,Z7428,(R u1 Z41 1)⟩,⟨Z904,Z4654,Z904,Z904⟩,⟨(R u65 Z1704 65),Z5337,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2501 u110 110) u128 128),Z5844,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩⟩,⟨⟨(R u7 Z315 7),Z3805,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1054,Z4947,Z1054,Z1054⟩,⟨Z1909,(R Z5447 u100 100),Z1909,Z1909⟩,⟨(R Z2741 u54 54),Z6334,(R Z2741 u54 54),(R Z2741 u54 54)⟩⟩,⟨⟨(R Z488 u76 76),(R Z4144 u100 100),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1221,(R Z5056 u124 124),Z1221,Z1221⟩,⟨Z2080,(R Z5582 u124 124),Z2080,Z2080⟩,⟨Z2920,Z6856,Z2920,Z2920⟩⟩,⟨⟨(R u7 Z714 7),Z4336,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u28 (R u12 Z1408 12) 28),(R Z5216 u114 114),(R u28 (R u12 Z1408 12) 28),(R u28 (R u12 Z1408 12) 28)⟩,⟨(R u12 Z2251 12),(R Z5692 u100 100),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3254,Z7026,Z3254,Z3254⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3635,Z7507,(R u7 (R u1 Z100 1) 7)⟩,⟨Z952,(R (R Z4688 u114 114) u124 124),Z952,Z952⟩,⟨(R (R Z1764 u100 100) u114 114),(R Z5356 u100 100),(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨(R u52 Z2576 52),(R Z5866 u124 124),(R u52 Z2576 52),(R u52 Z2576 52)⟩⟩,⟨⟨(R u71 Z333 71),Z3861,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1098 u54 54),Z4975,(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨Z1956,(R Z5479 u124 124),Z1956,Z1956⟩,⟨(R u126 Z2806 126),Z6726,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u12 Z551 12),Z4203,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R u121 Z1265 121),(R Z5100 u124 124),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2145,(R Z5606 u124 124),Z2145,Z2145⟩,⟨(R u121 Z2951 121),Z6893,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u12 Z770 12),(R Z4422 u100 100),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1490,(R Z5245 u124 124),Z1490,Z1490⟩,⟨(R (R (R Z2292 u76 76) u100 100) u124 124),Z5712,(R (R (R Z2292 u76 76) u100 100) u124 124),(R (R (R Z2292 u76 76) u100 100) u124 124)⟩,⟨Z3352,Z7112,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3454,Z7233,(R u1 Z10 1)⟩,⟨Z811,(R Z4496 u100 100),Z811,Z811⟩,⟨Z1563,(R Z5296 u124 124),Z1563,Z1563⟩,⟨(R u109 Z2429 109),(R Z5759 u124 124),(R u109 Z2429 109),(R u109 Z2429 109)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3694,Z7661,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u52 (R u28 Z985 28) 52),Z4728,(R u52 (R u28 Z985 28) 52),(R u52 (R u28 Z985 28) 52)⟩,⟨Z1822,Z5400,Z1822,Z1822⟩,⟨(R Z2664 u116 116),Z6058,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u71 Z369 71),Z4058,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u7 Z1141 7),(R Z4998 u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1997 7),(R Z5519 u124 124),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2852,Z6772,Z2852,Z2852⟩⟩,⟨⟨(R u109 Z632 109),Z4262,(R u109 Z632 109),(R u109 Z632 109)⟩,⟨(R (R Z1340 u92 92) u94 94),(R Z5151 u114 114),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2210,(R Z5652 u124 124),Z2210,Z2210⟩,⟨(R u57 Z3022 57),(R Z6937 u95 95),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3527,Z7314,(R u65 Z28 65)⟩,⟨Z875,Z4562,Z875,Z875⟩,⟨Z1659,(R Z5321 u114 114),Z1659,Z1659⟩,⟨Z2454,Z5798,Z2454,Z2454⟩⟩,⟨⟨Z294,Z3762,(R Z7778 u95 95),Z294⟩,⟨Z1023,Z4932,Z1023,Z1023⟩,⟨(R u52 Z1838 52),Z5426,(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R u52 Z2681 52),Z6151,(R u52 Z2681 52),(R u52 Z2681 52)⟩⟩,⟨⟨(R u12 Z453 12),Z4110,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1204,(R Z5036 u114 114),Z1204,Z1204⟩,⟨Z2052,Z5550,Z2052,Z2052⟩,⟨Z2875,(R Z6820 u95 95),Z2875,Z2875⟩⟩,⟨⟨Z680,Z4302,Z680,Z680⟩,⟨(R u28 Z1395 28),Z5195,(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨Z2239,(R Z5671 u100 100),Z2239,Z2239⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z6983 u95 95),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3593,(R Z7453 u95 95),(R u65 Z63 65)⟩,⟨(R Z914 u114 114),(R Z4668 u124 124),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1724,Z5342,Z1724,Z1724⟩,⟨(R (R Z2506 u110 110) u128 128),(R Z5852 u124 124),(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩⟩,⟨⟨(R u71 Z320 71),Z3818,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1072,Z4952,Z1072,Z1072⟩,⟨Z1924,(R Z5451 u100 100),Z1924,Z1924⟩,⟨Z2748,(R Z6457 u95 95),Z2748,Z2748⟩⟩,⟨⟨(R Z492 u76 76),Z4172,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1225,(R Z5071 u124 124),Z1225,Z1225⟩,⟨(R u57 Z2086 57),(R Z5587 u100 100),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z2929 u116 116) u128 128),Z6864,(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z722 7),(R Z4348 u114 114),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u28 Z1412 28),Z5221,(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨(R u12 Z2255 12),(R (R (R Z5696 u100 100) u114 114) u124 124),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R (R (R Z3261 u95 95) u125 125) u128 128),Z7048,(R (R (R Z3261 u95 95) u125 125) u128 128),(R (R (R Z3261 u95 95) u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3647,Z7518,(R u71 (R u65 Z126 65) 71)⟩,⟨Z967,Z4694,Z967,Z967⟩,⟨Z1788,(R Z5360 u100 100),Z1788,Z1788⟩,⟨(R u52 Z2619 52),(R Z5872 u124 124),(R u52 Z2619 52),(R u52 Z2619 52)⟩⟩,⟨⟨(R u7 Z337 7),Z3874,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1103,(R Z4979 u100 100),Z1103,Z1103⟩,⟨Z1969,(R Z5494 u114 114),Z1969,Z1969⟩,⟨(R u126 Z2818 126),(R Z6739 u95 95),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u12 Z555 12),Z4214,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R u121 Z1274 121),(R Z5113 u124 124),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2161 u46 46),Z5616,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 Z2956 121),Z6897,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u12 Z775 12),(R Z4447 u114 114),(R u12 Z775 12),(R u12 Z775 12)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5249 u100 100),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u109 Z2336 109),(R Z5723 u124 124),(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨Z3372,(R Z7144 u95 95),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3491,(R Z7258 u95 95),(R u1 Z15 1)⟩,⟨(R u65 Z840 65),(R Z4504 u100 100),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1579,(R (R Z5301 u114 114) u124 124),Z1579,Z1579⟩,⟨Z2433,Z5773,Z2433,Z2433⟩⟩,⟨⟨Z247,Z3710,Z7675,Z247⟩,⟨(R u52 Z989 52),(R Z4909 u100 100),(R u52 Z989 52),(R u52 Z989 52)⟩,⟨(R u52 Z1826 52),(R Z5404 u114 114),(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨(R u52 Z2669 52),Z6090,(R u52 Z2669 52),(R u52 Z2669 52)⟩⟩,⟨⟨(R u1 Z398 1),Z4064,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1148 7),(R Z5006 u114 114),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2013 71),(R (R Z5526 u100 100) u114 114),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2857,Z6788,Z2857,Z2857⟩⟩,⟨⟨(R u109 Z644 109),(R Z4267 u100 100),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R u28 Z1346 28),Z5158,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2220,(R Z5658 u100 100),Z2220,Z2220⟩,⟨(R u57 Z3032 57),(R Z6950 u95 95),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3545,Z7336,(R u65 Z32 65)⟩,⟨Z885,Z4574,Z885,Z885⟩,⟨(R u65 Z1689 65),(R Z5325 u124 124),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2472,(R (R Z5805 u114 114) u124 124),Z2472,Z2472⟩⟩,⟨⟨Z298,Z3780,(R Z7790 u95 95),Z298⟩,⟨Z1032,Z4938,Z1032,Z1032⟩,⟨(R Z1897 u45 45),(R Z5437 u114 114),(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨(R u52 Z2685 52),Z6159,(R u52 Z2685 52),(R u52 Z2685 52)⟩⟩,⟨⟨Z472,Z4118,Z472,Z472⟩,⟨Z1209,(R Z5043 u114 114),Z1209,Z1209⟩,⟨Z2058,(R Z5572 u114 114),Z2058,Z2058⟩,⟨(R u52 Z2884 52),(R Z6830 u95 95),(R u52 Z2884 52),(R u52 Z2884 52)⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R Z4308 u124 124),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R u28 (R u12 Z1400 12) 28),(R Z5202 u114 114),(R u28 (R u12 Z1400 12) 28),(R u28 (R u12 Z1400 12) 28)⟩,⟨Z2243,(R Z5676 u100 100),Z2243,Z2243⟩,⟨(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64),(R Z7003 u95 95),(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64),(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3609,Z7463,(R u65 Z67 65)⟩,⟨Z940,(R Z4679 u114 114),Z940,Z940⟩,⟨Z1735,Z5347,Z1735,Z1735⟩,⟨(R u57 Z2518 57),(R Z5856 u114 114),(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u71 Z325 71),Z3824,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1076,(R Z4960 u114 114),Z1076,Z1076⟩,⟨Z1937,(R Z5458 u114 114),Z1937,Z1937⟩,⟨Z2758,Z6674,Z2758,Z2758⟩⟩,⟨⟨Z535,Z4179,Z535,Z535⟩,⟨Z1229,(R Z5076 u100 100),Z1229,Z1229⟩,⟨(R u121 (R u109 Z2115 109) 121),(R (R Z5592 u100 100) u114 114),(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨(R u57 Z2942 57),Z6884,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u71 Z736 71),(R Z4362 u124 124),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1450,(R Z5233 u124 124),Z1450,Z1450⟩,⟨Z2259,(R (R Z5700 u100 100) u124 124),Z2259,Z2259⟩,⟨Z3322,Z7070,Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z164,Z3663,(R Z7598 u95 95),Z164⟩,⟨Z971,(R Z4703 u124 124),Z971,Z971⟩,⟨Z1802,Z5369,Z1802,Z1802⟩,⟨Z2632,Z5954,Z2632,Z2632⟩⟩,⟨⟨(R u7 Z341 7),Z3878,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1118,Z4984,Z1118,Z1118⟩,⟨(R Z1975 u110 110),(R Z5501 u124 124),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z2827,Z6744,Z2827,Z2827⟩⟩,⟨⟨(R u28 (R u12 Z560 12) 28),(R Z4232 u114 114),(R u28 (R u12 Z560 12) 28),(R u28 (R u12 Z560 12) 28)⟩,⟨(R u121 Z1280 121),Z5122,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2177,(R Z5632 u114 114),Z2177,Z2177⟩,⟨(R u121 Z2963 121),Z6905,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z788,Z4456,Z788,Z788⟩,⟨(R u62 Z1509 62),(R Z5255 u100 100),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R (R (R u109 Z2345 109) u110 110) u125 125),(R Z5740 u114 114),(R (R (R u109 Z2345 109) u110 110) u125 125),(R (R (R u109 Z2345 109) u110 110) u125 125)⟩,⟨Z3384,Z7153,Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3501,Z7266,(R u65 Z20 65)⟩,⟨(R u65 Z849 65),(R Z4531 u114 114),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1614,(R Z5308 u124 124),Z1614,Z1614⟩,⟨(R u109 Z2438 109),(R (R Z5777 u114 114) u124 124),(R u109 Z2438 109),(R u109 Z2438 109)⟩⟩,⟨⟨Z270,Z3716,(R Z7701 u95 95),Z270⟩,⟨Z1002,Z4921,Z1002,Z1002⟩,⟨(R u52 Z1830 52),(R Z5410 u124 124),(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R u52 Z2673 52),Z6111,(R u52 Z2673 52),(R u52 Z2673 52)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4076 u100 100),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1165 71),Z5014,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2021 71),(R (R Z5530 u100 100) u124 124),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2862,(R Z6797 u95 95),Z2862,Z2862⟩⟩,⟨⟨Z654,Z4286,Z654,Z654⟩,⟨Z1381,(R Z5178 u114 114),Z1381,Z1381⟩,⟨Z2224,(R Z5662 u100 100),Z2224,Z2224⟩,⟨(R u121 Z3056 121),(R Z6973 u95 95),(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3550,(R Z7362 u95 95),(R u1 Z36 1)⟩,⟨Z892,(R Z4584 u124 124),Z892,Z892⟩,⟨(R u65 Z1698 65),Z5330,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2485,(R Z5839 u114 114),Z2485,Z2485⟩⟩,⟨⟨(R u7 Z306 7),Z3799,Z7808,(R u7 Z306 7)⟩,⟨Z1049,Z4942,Z1049,Z1049⟩,⟨(R u109 Z1902 109),(R Z5441 u124 124),(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨(R u52 Z2691 52),(R Z6198 u95 95),(R u52 Z2691 52),(R u52 Z2691 52)⟩⟩,⟨⟨Z484,Z4130,Z484,Z484⟩,⟨Z1215,Z5047,Z1215,Z1215⟩,⟨Z2076,(R Z5576 u114 114),Z2076,Z2076⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z6850 u95 95),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨Z705,(R Z4322 u100 100),Z705,Z705⟩,⟨(R u28 (R u12 Z1404 12) 28),Z5209,(R u28 (R u12 Z1404 12) 28),(R u28 (R u12 Z1404 12) 28)⟩,⟨Z2247,(R Z5688 u100 100),Z2247,Z2247⟩,⟨Z3231,Z7012,Z3231,Z3231⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3615,Z7475,(R u65 Z71 65)⟩,⟨Z945,(R Z4684 u114 114),Z945,Z945⟩,⟨(R Z1760 u100 100),Z5351,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u121 Z2550 121),(R (R Z5860 u114 114) u124 124),(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u71 Z329 71),Z3833,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1082,(R Z4967 u100 100),Z1082,Z1082⟩,⟨(R (R Z1950 u46 46) u54 54),Z5466,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R Z2769 u125 125),Z6719,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R Z543 u76 76),Z4192,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1235,Z5089,Z1235,Z1235⟩,⟨(R u121 Z2123 121),(R (R Z5596 u100 100) u124 124),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2946 57),Z6888,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z749 71),(R Z4376 u100 100),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1469,Z5237,Z1469,Z1469⟩,⟨Z2269,(R Z5704 u100 100),Z2269,Z2269⟩,⟨Z3331,Z7079,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3672,Z7623,(R Z190 u100 100)⟩,⟨(R u28 Z975 28),Z4712,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R Z1813 u100 100),Z5378,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2656,Z6030,Z2656,Z2656⟩⟩,⟨⟨(R u71 Z361 71),Z3882,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1126 u94 94),(R Z4989 u124 124),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u7 Z1984 7),(R Z5508 u124 124),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2837,(R Z6755 u95 95),Z2837,Z2837⟩⟩,⟨⟨(R u28 (R u12 Z565 12) 28),(R Z4246 u124 124),(R u28 (R u12 Z565 12) 28),(R u28 (R u12 Z565 12) 28)⟩,⟨(R u28 Z1299 28),(R (R Z5132 u100 100) u114 114),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨(R Z2187 u110 110),(R Z5639 u114 114),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6913,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z800,Z4467,Z800,Z800⟩,⟨(R u62 Z1516 62),Z5264,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2407,(R Z5745 u124 124),Z2407,Z2407⟩,⟨Z3390,Z7190,Z3390,Z3390⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3443,Z7207,(R u1 Z5 1)⟩,⟨Z808,(R (R Z4492 u100 100) u114 114),Z808,Z808⟩,⟨Z1556,Z5273,Z1556,Z1556⟩,⟨Z2426,(R Z5752 u124 124),Z2426,Z2426⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3689,(R Z7654 u95 95),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u52 Z980 52),Z4719,(R u52 Z980 52),(R u52 Z980 52)⟩,⟨Z1819,(R Z5397 u114 114),Z1819,Z1819⟩,⟨(R Z2661 u116 116),Z6042,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u71 Z366 71),(R Z3951 u114 114),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1135 7),(R Z4995 u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1993 7),Z5516,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2849,Z6765,Z2849,Z2849⟩⟩,⟨⟨Z628,Z4256,Z628,Z628⟩,⟨(R (R Z1336 u92 92) u94 94),Z5138,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2198,(R Z5648 u124 124),Z2198,Z2198⟩,⟨Z3018,Z6926,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3519,Z7295,(R u65 Z25 65)⟩,⟨Z859,(R Z4546 u124 124),Z859,Z859⟩,⟨(R (R (R (R Z1655 u92 92) u94 94) u95 95) u128 128),(R Z5315 u100 100),(R (R (R (R Z1655 u92 92) u94 94) u95 95) u128 128),(R (R (R (R Z1655 u92 92) u94 94) u95 95) u128 128)⟩,⟨Z2444,(R Z5786 u124 124),Z2444,Z2444⟩⟩,⟨⟨Z291,Z3758,(R Z7772 u95 95),Z291⟩,⟨(R (R Z1020 u92 92) u116 116),Z4926,(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,⟨(R u52 Z1835 52),Z5418,(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨(R u52 Z2678 52),Z6138,(R u52 Z2678 52),(R u52 Z2678 52)⟩⟩,⟨⟨Z436,(R Z4099 u114 114),Z436,Z436⟩,⟨Z1196,(R Z5019 u124 124),Z1196,Z1196⟩,⟨Z2042,Z5547,Z2042,Z2042⟩,⟨Z2872,Z6812,Z2872,Z2872⟩⟩,⟨⟨(R Z677 u46 46),Z4298,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R Z1391 u92 92),(R Z5188 u124 124),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2236,(R Z5668 u100 100),Z2236,Z2236⟩,⟨(R Z3069 u124 124),Z6978,(R Z3069 u124 124),(R Z3069 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3570,Z7439,(R u1 Z42 1)⟩,⟨Z907,Z4658,Z907,Z907⟩,⟨Z1706,(R Z5338 u124 124),Z1706,Z1706⟩,⟨(R (R Z2503 u110 110) u128 128),(R Z5845 u124 124),(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩⟩,⟨⟨(R u7 Z317 7),Z3806,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1058,Z4948,Z1058,Z1058⟩,⟨(R u109 Z1911 109),(R (R Z5448 u100 100) u114 114),(R u109 Z1911 109),(R u109 Z1911 109)⟩,⟨(R Z2743 u54 54),Z6335,(R Z2743 u54 54),(R Z2743 u54 54)⟩⟩,⟨⟨(R Z489 u76 76),(R Z4167 u114 114),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1222,Z5057,Z1222,Z1222⟩,⟨(R Z2081 u100 100),Z5583,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R (R Z2925 u116 116) u128 128),Z6857,(R (R Z2925 u116 116) u128 128),(R (R Z2925 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z716 7),Z4342,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u28 Z1409 28),Z5217,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R u12 Z2252 12),(R (R Z5693 u100 100) u114 114),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨(R (R Z3258 u125 125) u128 128),Z7038,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3642,Z7508,(R u7 (R u1 Z101 1) 7)⟩,⟨Z958,(R Z4690 u114 114),Z958,Z958⟩,⟨Z1765,(R (R Z5357 u100 100) u114 114),Z1765,Z1765⟩,⟨(R Z2585 u54 54),(R Z5868 u124 124),(R Z2585 u54 54),(R Z2585 u54 54)⟩⟩,⟨⟨Z334,Z3866,Z334,Z334⟩,⟨(R Z1100 u54 54),Z4976,(R Z1100 u54 54),(R Z1100 u54 54)⟩,⟨Z1957,Z5489,Z1957,Z1957⟩,⟨(R u126 Z2807 126),Z6727,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u28 (R u12 Z552 12) 28),Z4204,(R u28 (R u12 Z552 12) 28),(R u28 (R u12 Z552 12) 28)⟩,⟨(R u121 Z1268 121),Z5101,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2151,(R Z5611 u114 114),Z2151,Z2151⟩,⟨(R u121 Z2952 121),Z6894,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u12 Z771 12),(R Z4424 u100 100),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R (R (R Z1495 u94 94) u95 95) u125 125),Z5246,(R (R (R Z1495 u94 94) u95 95) u125 125),(R (R (R Z1495 u94 94) u95 95) u125 125)⟩,⟨(R (R (R Z2293 u76 76) u100 100) u124 124),Z5713,(R (R (R Z2293 u76 76) u100 100) u124 124),(R (R (R Z2293 u76 76) u100 100) u124 124)⟩,⟨Z3353,Z7114,Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3456,Z7234,(R u1 Z12 1)⟩,⟨(R u1 Z814 1),(R Z4499 u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1566,(R Z5298 u114 114),Z1566,Z1566⟩,⟨(R u109 Z2430 109),(R Z5768 u114 114),(R u109 Z2430 109),(R u109 Z2430 109)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3696,Z7662,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u52 Z986 52),(R Z4732 u124 124),(R u52 Z986 52),(R u52 Z986 52)⟩,⟨Z1823,(R Z5401 u124 124),Z1823,Z1823⟩,⟨Z2665,(R Z6066 u95 95),Z2665,Z2665⟩⟩,⟨⟨(R u71 Z370 71),Z4059,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u7 Z1143 7),(R Z4999 u100 100),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2007 71),Z5520,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2853,(R Z6784 u95 95),Z2853,Z2853⟩⟩,⟨⟨(R u109 Z635 109),Z4263,(R u109 Z635 109),(R u109 Z635 109)⟩,⟨Z1341,Z5153,Z1341,Z1341⟩,⟨Z2212,(R Z5654 u100 100),Z2212,Z2212⟩,⟨(R u57 Z3029 57),Z6940,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3531,Z7326,(R u65 Z29 65)⟩,⟨Z877,Z4563,Z877,Z877⟩,⟨(R u1 Z1663 1),Z5322,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2459,(R Z5800 u124 124),Z2459,Z2459⟩⟩,⟨⟨Z295,Z3763,(R Z7781 u95 95),Z295⟩,⟨Z1025,Z4933,Z1025,Z1025⟩,⟨Z1871,Z5427,Z1871,Z1871⟩,⟨(R u52 Z2682 52),Z6154,(R u52 Z2682 52),(R u52 Z2682 52)⟩⟩,⟨⟨(R u12 Z454 12),Z4111,(R u12 Z454 12),(R u12 Z454 12)⟩,⟨Z1205,Z5038,Z1205,Z1205⟩,⟨Z2053,(R Z5566 u114 114),Z2053,Z2053⟩,⟨Z2876,Z6822,Z2876,Z2876⟩⟩,⟨⟨Z683,Z4303,Z683,Z683⟩,⟨(R u28 Z1396 28),(R Z5196 u100 100),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨Z2240,(R Z5673 u100 100),Z2240,Z2240⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6986,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3594,(R Z7454 u95 95),(R u65 Z64 65)⟩,⟨(R Z915 u114 114),(R Z4674 u114 114),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1726,Z5343,Z1726,Z1726⟩,⟨Z2507,(R Z5853 u114 114),Z2507,Z2507⟩⟩,⟨⟨(R u71 Z321 71),Z3821,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1073,Z4953,Z1073,Z1073⟩,⟨Z1925,(R (R Z5452 u100 100) u124 124),Z1925,Z1925⟩,⟨Z2749,Z6478,Z2749,Z2749⟩⟩,⟨⟨Z493,Z4176,Z493,Z493⟩,⟨Z1226,Z5073,Z1226,Z1226⟩,⟨(R u57 Z2091 57),(R Z5588 u100 100),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R Z2930 u116 116) u128 128),Z6865,(R (R Z2930 u116 116) u128 128),(R (R Z2930 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z723 7),Z4352,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u28 (R u12 Z1413 12) 28),Z5222,(R u28 (R u12 Z1413 12) 28),(R u28 (R u12 Z1413 12) 28)⟩,⟨Z2256,(R (R Z5697 u100 100) u114 114),Z2256,Z2256⟩,⟨(R (R Z3263 u95 95) u125 125),Z7049,(R (R Z3263 u95 95) u125 125),(R (R Z3263 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3649,(R Z7532 u95 95),(R u71 (R u65 Z127 65) 71)⟩,⟨Z968,Z4698,Z968,Z968⟩,⟨Z1789,(R (R Z5361 u100 100) u124 124),Z1789,Z1789⟩,⟨(R u52 Z2620 52),Z5883,(R u52 Z2620 52),(R u52 Z2620 52)⟩⟩,⟨⟨(R u7 Z338 7),Z3875,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1105,Z4980,Z1105,Z1105⟩,⟨(R Z1971 u110 110),(R Z5496 u114 114),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R Z2821 u114 114),Z6740,(R Z2821 u114 114),(R Z2821 u114 114)⟩⟩,⟨⟨(R u28 (R u12 Z556 12) 28),Z4215,(R u28 (R u12 Z556 12) 28),(R u28 (R u12 Z556 12) 28)⟩,⟨(R u121 Z1276 121),(R Z5115 u100 100),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2162 u46 46),(R Z5619 u114 114),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u121 Z2957 121),Z6898,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u12 Z776 12),(R Z4448 u114 114),(R u12 Z776 12),(R u12 Z776 12)⟩,⟨(R (R Z1499 u95 95) u125 125),(R (R Z5252 u100 100) u114 114),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,⟨(R u109 Z2339 109),(R Z5736 u124 124),(R u109 Z2339 109),(R u109 Z2339 109)⟩,⟨Z3373,Z7145,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3495,(R Z7260 u95 95),(R u1 Z17 1)⟩,⟨(R u65 Z843 65),(R (R Z4506 u100 100) u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1606,(R Z5302 u114 114),Z1606,Z1606⟩,⟨Z2434,(R Z5774 u114 114),Z2434,Z2434⟩⟩,⟨⟨Z265,Z3712,(R Z7697 u95 95),Z265⟩,⟨(R u52 (R u28 Z990 28) 52),Z4911,(R u52 (R u28 Z990 28) 52),(R u52 (R u28 Z990 28) 52)⟩,⟨Z1827,(R Z5405 u114 114),Z1827,Z1827⟩,⟨(R u52 Z2670 52),Z6098,(R u52 Z2670 52),(R u52 Z2670 52)⟩⟩,⟨⟨(R u65 Z415 65),Z4067,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u7 Z1149 7),Z5007,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2016 71),(R Z5527 u100 100),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2858,Z6789,Z2858,Z2858⟩⟩,⟨⟨Z646,Z4271,Z646,Z646⟩,⟨(R u28 Z1347 28),Z5160,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2221,(R Z5659 u100 100),Z2221,Z2221⟩,⟨(R u57 Z3033 57),Z6953,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3546,Z7337,(R u65 Z33 65)⟩,⟨Z887,Z4575,Z887,Z887⟩,⟨(R u65 Z1692 65),Z5326,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z5809 u124 124),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩⟩,⟨⟨(R u7 Z302 7),Z3782,(R Z7793 u95 95),(R u7 Z302 7)⟩,⟨Z1041,Z4939,Z1041,Z1041⟩,⟨Z1898,Z5438,Z1898,Z1898⟩,⟨(R u52 Z2686 52),Z6166,(R u52 Z2686 52),(R u52 Z2686 52)⟩⟩,⟨⟨Z473,Z4123,Z473,Z473⟩,⟨Z1210,(R Z5044 u114 114),Z1210,Z1210⟩,⟨Z2070,(R Z5573 u114 114),Z2070,Z2070⟩,⟨(R u52 Z2885 52),Z6833,(R u52 Z2885 52),(R u52 Z2885 52)⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z4310,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u28 Z1401 28),Z5204,(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨Z2244,(R Z5677 u100 100),Z2244,Z2244⟩,⟨(R u126 Z3204 126),(R Z7004 u95 95),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3610,Z7464,(R u65 Z68 65)⟩,⟨Z941,(R Z4680 u114 114),Z941,Z941⟩,⟨Z1743,Z5348,Z1743,Z1743⟩,⟨(R u121 Z2544 121),(R Z5857 u114 114),(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u71 Z326 71),Z3825,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1077,Z4961,Z1077,Z1077⟩,⟨(R (R Z1945 u46 46) u54 54),Z5459,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2761,Z6690,Z2761,Z2761⟩⟩,⟨⟨Z538,Z4180,Z538,Z538⟩,⟨Z1231,(R Z5082 u114 114),Z1231,Z1231⟩,⟨(R u121 Z2117 121),(R Z5593 u100 100),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2943 57),Z6885,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 Z740 71),(R Z4364 u124 124),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1458,Z5234,Z1458,Z1458⟩,⟨(R u12 Z2260 12),(R Z5701 u100 100),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3325,(R Z7073 u95 95),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z179,Z3665,(R Z7601 u95 95),Z179⟩,⟨(R u28 Z972 28),(R Z4704 u124 124),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1803,(R Z5371 u124 124),Z1803,Z1803⟩,⟨Z2651,Z5958,Z2651,Z2651⟩⟩,⟨⟨(R u7 Z342 7),Z3879,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1121,(R Z4985 u114 114),Z1121,Z1121⟩,⟨(R Z1976 u110 110),Z5502,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z2828,Z6747,Z2828,Z2828⟩⟩,⟨⟨(R u28 (R u12 Z562 12) 28),Z4233,(R u28 (R u12 Z562 12) 28),(R u28 (R u12 Z562 12) 28)⟩,⟨Z1282,(R Z5125 u124 124),Z1282,Z1282⟩,⟨(R Z2183 u110 110),Z5634,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R (R u121 Z2964 121) u125 125),Z6909,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z794,Z4457,Z794,Z794⟩,⟨(R u62 Z1510 62),(R (R Z5256 u100 100) u124 124),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R (R (R u109 Z2346 109) u110 110) u125 125),(R (R Z5741 u114 114) u124 124),(R (R (R u109 Z2346 109) u110 110) u125 125),(R (R (R u109 Z2346 109) u110 110) u125 125)⟩,⟨Z3385,Z7158,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3503,Z7267,(R u65 Z21 65)⟩,⟨(R u65 Z851 65),(R Z4532 u114 114),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u28 Z1623 28),Z5309,(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨(R u109 Z2439 109),(R Z5778 u114 114),(R u109 Z2439 109),(R u109 Z2439 109)⟩⟩,⟨⟨Z284,Z3719,Z7707,Z284⟩,⟨Z1008,Z4922,Z1008,Z1008⟩,⟨Z1831,(R Z5413 u124 124),Z1831,Z1831⟩,⟨(R u52 Z2674 52),Z6114,(R u52 Z2674 52),(R u52 Z2674 52)⟩⟩,⟨⟨(R u65 Z424 65),Z4082,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1167 71),(R Z5015 u114 114),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2022 71),(R Z5531 u100 100),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2863,Z6800,Z2863,Z2863⟩⟩,⟨⟨Z657,(R Z4290 u114 114),Z657,Z657⟩,⟨Z1387,(R Z5180 u114 114),Z1387,Z1387⟩,⟨Z2226,(R Z5663 u100 100),Z2226,Z2226⟩,⟨(R u121 Z3057 121),Z6974,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3551,Z7399,(R u1 Z37 1)⟩,⟨Z895,(R Z4614 u124 124),Z895,Z895⟩,⟨(R u65 Z1700 65),Z5333,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2487,(R Z5840 u114 114),Z2487,Z2487⟩⟩,⟨⟨(R u7 Z308 7),Z3800,Z7809,(R u7 Z308 7)⟩,⟨Z1050,Z4943,Z1050,Z1050⟩,⟨Z1903,(R Z5443 u100 100),Z1903,Z1903⟩,⟨Z2719,Z6217,Z2719,Z2719⟩⟩,⟨⟨Z485,Z4132,Z485,Z485⟩,⟨Z1217,(R Z5052 u124 124),Z1217,Z1217⟩,⟨(R Z2077 u100 100),(R Z5579 u124 124),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨Z2907,(R Z6851 u95 95),Z2907,Z2907⟩⟩,⟨⟨(R u7 Z707 7),(R Z4324 u100 100),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u28 Z1405 28),(R Z5210 u100 100),(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨Z2248,(R Z5689 u100 100),Z2248,Z2248⟩,⟨(R Z3232 u64 64),Z7016,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨Z88,Z3619,Z7482,Z88⟩,⟨Z947,(R (R Z4685 u114 114) u124 124),Z947,Z947⟩,⟨(R (R Z1761 u100 100) u114 114),(R Z5352 u100 100),(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R u121 Z2551 121),(R Z5861 u114 114),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u71 Z330 71),Z3837,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1084,Z4969,Z1084,Z1084⟩,⟨Z1951,(R Z5467 u114 114),Z1951,Z1951⟩,⟨(R Z2770 u125 125),(R Z6722 u95 95),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R Z544 u76 76),Z4196,(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R u57 Z1239 57),(R Z5090 u100 100),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2125 121),(R Z5597 u100 100),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2947 57),Z6889,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z754 u95 95),(R Z4399 u114 114),(R Z754 u95 95),(R Z754 u95 95)⟩,⟨Z1470,(R Z5241 u114 114),Z1470,Z1470⟩,⟨(R (R Z2289 u100 100) u124 124),(R (R Z5705 u100 100) u124 124),(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,⟨Z3335,Z7089,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z3674,(R Z7634 u95 95),(R (R Z191 u76 76) u100 100)⟩,⟨Z976,(R Z4714 u124 124),Z976,Z976⟩,⟨(R Z1814 u100 100),(R Z5380 u124 124),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2657,Z6031,Z2657,Z2657⟩⟩,⟨⟨(R u71 Z362 71),Z3883,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1127 u94 94),Z4990,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u7 Z1986 7),(R Z5509 u100 100),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2839,Z6756,Z2839,Z2839⟩⟩,⟨⟨(R u28 (R u12 Z566 12) 28),(R Z4248 u124 124),(R u28 (R u12 Z566 12) 28),(R u28 (R u12 Z566 12) 28)⟩,⟨(R u28 Z1300 28),(R Z5133 u100 100),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨(R Z2188 u110 110),(R (R Z5641 u114 114) u124 124),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6919,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z804,(R Z4471 u100 100),Z804,Z804⟩,⟨(R u62 Z1518 62),(R Z5266 u124 124),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2408,Z5746,Z2408,Z2408⟩,⟨Z3425,(R Z7193 u95 95),Z3425,Z3425⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3446,Z7220,(R u1 Z6 1)⟩,⟨(R Z809 u76 76),(R Z4494 u100 100),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1557,(R Z5275 u124 124),Z1557,Z1557⟩,⟨(R Z2427 u45 45),Z5754,(R Z2427 u45 45),(R Z2427 u45 45)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3690,(R Z7656 u95 95),(R u7 (R u1 Z206 1) 7)⟩,⟨Z982,(R Z4722 u124 124),Z982,Z982⟩,⟨Z1820,Z5398,Z1820,Z1820⟩,⟨(R Z2662 u116 116),Z6043,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u71 Z367 71),Z3959,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1137 7),(R (R Z4996 u100 100) u114 114),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1995 7),Z5517,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2850,Z6767,Z2850,Z2850⟩⟩,⟨⟨(R u109 Z629 109),Z4259,(R u109 Z629 109),(R u109 Z629 109)⟩,⟨(R (R Z1337 u92 92) u94 94),(R Z5142 u114 114),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2200,Z5649,Z2200,Z2200⟩,⟨(R u57 Z3019 57),Z6931,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3521,(R Z7298 u95 95),(R u65 Z26 65)⟩,⟨Z864,(R Z4547 u124 124),Z864,Z864⟩,⟨(R (R (R Z1656 u94 94) u95 95) u128 128),Z5317,(R (R (R Z1656 u94 94) u95 95) u128 128),(R (R (R Z1656 u94 94) u95 95) u128 128)⟩,⟨Z2446,(R Z5788 u124 124),Z2446,Z2446⟩⟩,⟨⟨Z292,Z3759,(R Z7775 u95 95),Z292⟩,⟨(R (R Z1021 u92 92) u116 116),Z4927,(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,⟨Z1836,(R Z5419 u100 100),Z1836,Z1836⟩,⟨(R u52 Z2679 52),Z6142,(R u52 Z2679 52),(R u52 Z2679 52)⟩⟩,⟨⟨Z440,Z4106,Z440,Z440⟩,⟨Z1197,Z5025,Z1197,Z1197⟩,⟨Z2044,Z5548,Z2044,Z2044⟩,⟨Z2873,Z6814,Z2873,Z2873⟩⟩,⟨⟨(R Z678 u46 46),Z4299,(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R (R Z1392 u92 92) u95 95),(R Z5190 u124 124),(R (R Z1392 u92 92) u95 95),(R (R Z1392 u92 92) u95 95)⟩,⟨Z2237,(R Z5669 u100 100),Z2237,Z2237⟩,⟨(R u52 (R u28 Z3080 28) 52),Z6979,(R u52 (R u28 Z3080 28) 52),(R u52 (R u28 Z3080 28) 52)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3589,Z7440,(R u1 Z45 1)⟩,⟨(R Z912 u114 114),Z4659,(R Z912 u114 114),(R Z912 u114 114)⟩,⟨Z1712,(R Z5340 u100 100),Z1712,Z1712⟩,⟨(R (R Z2504 u110 110) u128 128),(R Z5848 u124 124),(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩⟩,⟨⟨(R u71 Z318 71),Z3808,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1067,(R Z4950 u124 124),Z1067,Z1067⟩,⟨(R u109 Z1914 109),(R Z5449 u100 100),(R u109 Z1914 109),(R u109 Z1914 109)⟩,⟨(R Z2744 u54 54),Z6346,(R Z2744 u54 54),(R Z2744 u54 54)⟩⟩,⟨⟨(R Z490 u76 76),(R Z4168 u114 114),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1223,Z5066,Z1223,Z1223⟩,⟨(R Z2082 u100 100),(R Z5584 u124 124),(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R (R Z2926 u116 116) u128 128),Z6858,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z719 7),Z4344,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u28 (R u12 Z1410 12) 28),Z5218,(R u28 (R u12 Z1410 12) 28),(R u28 (R u12 Z1410 12) 28)⟩,⟨Z2253,(R (R Z5694 u100 100) u114 114),Z2253,Z2253⟩,⟨(R (R (R Z3259 u95 95) u125 125) u128 128),(R Z7044 u95 95),(R (R (R Z3259 u95 95) u125 125) u128 128),(R (R (R Z3259 u95 95) u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3644,Z7509,(R u71 (R u65 Z115 65) 71)⟩,⟨Z964,(R Z4691 u114 114),Z964,Z964⟩,⟨Z1773,(R Z5358 u100 100),Z1773,Z1773⟩,⟨Z2613,(R Z5869 u124 124),Z2613,Z2613⟩⟩,⟨⟨(R u7 Z335 7),Z3868,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1101 u54 54),(R Z4977 u124 124),(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨Z1960,Z5490,Z1960,Z1960⟩,⟨(R u126 Z2812 126),Z6731,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u12 Z553 12),(R Z4207 u100 100),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R u121 Z1270 121),Z5102,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2157 u46 46),Z5613,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 Z2953 121),Z6895,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z773,Z4441,Z773,Z773⟩,⟨(R (R (R Z1496 u94 94) u95 95) u125 125),(R Z5247 u100 100),(R (R (R Z1496 u94 94) u95 95) u125 125),(R (R (R Z1496 u94 94) u95 95) u125 125)⟩,⟨(R (R (R Z2294 u76 76) u100 100) u124 124),Z5714,(R (R (R Z2294 u76 76) u100 100) u124 124),(R (R (R Z2294 u76 76) u100 100) u124 124)⟩,⟨Z3357,Z7124,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3458,(R Z7239 u95 95),(R u1 Z13 1)⟩,⟨(R u1 Z817 1),(R Z4500 u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1574,(R Z5299 u114 114),Z1574,Z1574⟩,⟨(R u109 Z2431 109),Z5770,(R u109 Z2431 109),(R u109 Z2431 109)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3707,Z7663,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u28 Z987 28),Z4906,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u52 Z1824 52),Z5402,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R u52 Z2667 52),Z6079,(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨Z387,Z4060,Z387,Z387⟩,⟨(R u7 Z1145 7),(R (R Z5000 u100 100) u124 124),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2010 71),(R Z5521 u100 100),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2855,Z6785,Z2855,Z2855⟩⟩,⟨⟨(R u109 Z638 109),Z4264,(R u109 Z638 109),(R u109 Z638 109)⟩,⟨(R u28 Z1342 28),(R Z5155 u124 124),(R u28 Z1342 28),(R u28 Z1342 28)⟩,⟨Z2217,(R Z5656 u100 100),Z2217,Z2217⟩,⟨(R u57 Z3030 57),Z6942,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3533,Z7332,(R u65 Z30 65)⟩,⟨Z879,(R Z4566 u114 114),Z879,Z879⟩,⟨(R u1 Z1666 1),Z5323,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2461,(R Z5803 u114 114),Z2461,Z2461⟩⟩,⟨⟨Z296,Z3775,(R Z7783 u95 95),Z296⟩,⟨Z1027,(R Z4935 u124 124),Z1027,Z1027⟩,⟨(R Z1893 u45 45),(R Z5429 u124 124),(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R u52 Z2683 52),Z6155,(R u52 Z2683 52),(R u52 Z2683 52)⟩⟩,⟨⟨(R u12 Z456 12),(R Z4114 u124 124),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨Z1207,(R Z5040 u124 124),Z1207,Z1207⟩,⟨Z2054,Z5568,Z2054,Z2054⟩,⟨Z2877,Z6823,Z2877,Z2877⟩⟩,⟨⟨Z689,(R Z4306 u124 124),Z689,Z689⟩,⟨(R u28 (R u12 Z1397 12) 28),Z5197,(R u28 (R u12 Z1397 12) 28),(R u28 (R u12 Z1397 12) 28)⟩,⟨Z2241,(R (R Z5674 u100 100) u114 114),Z2241,Z2241⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6988,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3595,(R Z7456 u95 95),(R u65 Z65 65)⟩,⟨(R Z916 u114 114),(R Z4675 u114 114),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z1729,Z5345,Z1729,Z1729⟩,⟨(R u57 Z2509 57),(R Z5854 u114 114),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u71 Z322 71),Z3822,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1074,(R Z4954 u100 100),Z1074,Z1074⟩,⟨Z1928,(R Z5453 u100 100),Z1928,Z1928⟩,⟨Z2755,(R Z6570 u95 95),Z2755,Z2755⟩⟩,⟨⟨(R u12 Z503 12),Z4177,(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1227,Z5074,Z1227,Z1227⟩,⟨(R u57 Z2093 57),(R Z5589 u100 100),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z2938 57),Z6869,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u7 Z725 7),Z4358,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u28 (R u12 Z1414 12) 28),(R Z5223 u100 100),(R u28 (R u12 Z1414 12) 28),(R u28 (R u12 Z1414 12) 28)⟩,⟨(R u12 Z2257 12),(R Z5698 u100 100),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3318,Z7056,Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z141,Z3651,(R Z7533 u95 95),Z141⟩,⟨Z969,Z4700,Z969,Z969⟩,⟨Z1790,Z5363,Z1790,Z1790⟩,⟨(R u52 Z2621 52),Z5923,(R u52 Z2621 52),(R u52 Z2621 52)⟩⟩,⟨⟨(R u7 Z339 7),Z3876,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1108,Z4981,Z1108,Z1108⟩,⟨(R Z1972 u110 110),(R (R Z5497 u114 114) u124 124),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z2825,Z6741,Z2825,Z2825⟩⟩,⟨⟨(R u12 Z557 12),Z4227,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R u121 Z1277 121),Z5120,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2166,Z5621,Z2166,Z2166⟩,⟨(R u121 Z2961 121),Z6900,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u12 Z777 12),Z4452,(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R u62 Z1504 62),(R Z5253 u100 100),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R (R (R u109 Z2342 109) u110 110) u125 125),(R Z5738 u114 114),(R (R (R u109 Z2342 109) u110 110) u125 125),(R (R (R u109 Z2342 109) u110 110) u125 125)⟩,⟨Z3375,Z7147,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3498,(R Z7261 u95 95),(R u1 Z18 1)⟩,⟨(R u65 Z845 65),(R (R Z4507 u100 100) u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u28 Z1611 28),(R Z5305 u124 124),(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨Z2435,(R Z5775 u114 114),Z2435,Z2435⟩⟩,⟨⟨Z267,Z3713,(R Z7698 u95 95),Z267⟩,⟨Z997,Z4914,Z997,Z997⟩,⟨(R u52 Z1828 52),(R (R Z5406 u114 114) u124 124),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u52 Z2671 52),Z6102,(R u52 Z2671 52),(R u52 Z2671 52)⟩⟩,⟨⟨(R u65 Z418 65),Z4070,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1158 71),Z5008,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2018 71),(R Z5528 u100 100),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2859,Z6793,Z2859,Z2859⟩⟩,⟨⟨Z652,Z4274,Z652,Z652⟩,⟨(R u28 Z1349 28),(R Z5163 u124 124),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2222,(R Z5660 u100 100),Z2222,Z2222⟩,⟨(R u57 Z3034 57),Z6955,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3547,Z7338,(R u65 Z34 65)⟩,⟨Z888,(R Z4581 u124 124),Z888,Z888⟩,⟨(R u65 Z1694 65),Z5327,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z5812 u124 124),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩⟩,⟨⟨(R u7 Z304 7),Z3793,Z7798,(R u7 Z304 7)⟩,⟨Z1044,(R Z4940 u100 100),Z1044,Z1044⟩,⟨(R u109 Z1899 109),Z5439,(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨(R u52 Z2689 52),Z6173,(R u52 Z2689 52),(R u52 Z2689 52)⟩⟩,⟨⟨Z476,Z4124,Z476,Z476⟩,⟨Z1212,(R (R Z5045 u114 114) u124 124),Z1212,Z1212⟩,⟨Z2071,(R Z5574 u114 114),Z2071,Z2071⟩,⟨Z2888,(R Z6848 u95 95),Z2888,Z2888⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z4316,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u28 (R u12 Z1402 12) 28),(R Z5206 u124 124),(R u28 (R u12 Z1402 12) 28),(R u28 (R u12 Z1402 12) 28)⟩,⟨Z2245,(R (R Z5678 u100 100) u124 124),Z2245,Z2245⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),Z7010,(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3611,Z7465,(R u65 Z69 65)⟩,⟨Z942,(R Z4682 u114 114),Z942,Z942⟩,⟨Z1756,Z5349,Z1756,Z1756⟩,⟨(R u121 Z2547 121),(R (R Z5858 u114 114) u124 124),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 Z327 71),Z3829,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1079,(R Z4964 u124 124),Z1079,Z1079⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5462 u124 124),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R Z2766 u125 125),Z6713,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R Z540 u76 76),(R Z4182 u124 124),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1232,Z5085,Z1232,Z1232⟩,⟨(R u121 Z2119 121),(R Z5594 u100 100),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2944 57),Z6886,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u71 Z742 71),Z4368,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1459,(R Z5235 u100 100),Z1459,Z1459⟩,⟨(R u12 Z2261 12),(R Z5702 u100 100),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3326,Z7077,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3666,Z7607,(R Z188 u76 76)⟩,⟨Z973,Z4710,Z973,Z973⟩,⟨Z1805,Z5375,Z1805,Z1805⟩,⟨Z2652,Z5970,Z2652,Z2652⟩⟩,⟨⟨(R u7 Z343 7),Z3880,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1123 u94 94),Z4987,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1977,(R Z5504 u124 124),Z1977,Z1977⟩,⟨Z2830,Z6749,Z2830,Z2830⟩⟩,⟨⟨(R u28 (R u12 Z563 12) 28),Z4239,(R u28 (R u12 Z563 12) 28),(R u28 (R u12 Z563 12) 28)⟩,⟨Z1288,(R Z5127 u100 100),Z1288,Z1288⟩,⟨(R Z2185 u110 110),(R Z5636 u124 124),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z2965,Z6911,Z2965,Z2965⟩⟩,⟨⟨Z798,(R Z4462 u124 124),Z798,Z798⟩,⟨(R u62 Z1513 62),(R Z5257 u100 100),(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨(R (R u109 Z2347 109) u125 125),(R Z5742 u114 114),(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,⟨Z3386,Z7163,Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3505,Z7268,(R u65 Z22 65)⟩,⟨(R u65 Z853 65),Z4539,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1630 u64 64),(R Z5310 u124 124),(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R u109 Z2440 109),(R Z5781 u124 124),(R u109 Z2440 109),(R u109 Z2440 109)⟩⟩,⟨⟨Z287,Z3722,(R Z7769 u95 95),Z287⟩,⟨(R Z1017 u92 92),Z4923,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R u52 Z1832 52),Z5414,(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨(R u52 Z2675 52),Z6118,(R u52 Z2675 52),(R u52 Z2675 52)⟩⟩,⟨⟨(R u65 Z427 65),Z4086,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1171 71),Z5016,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2023 71),Z5539,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2864,Z6806,Z2864,Z2864⟩⟩,⟨⟨Z663,(R Z4291 u114 114),Z663,Z663⟩,⟨(R (R Z1388 u92 92) u95 95),(R (R Z5181 u114 114) u124 124),(R (R Z1388 u92 92) u95 95),(R (R Z1388 u92 92) u95 95)⟩,⟨Z2230,(R Z5665 u100 100),Z2230,Z2230⟩,⟨(R u121 Z3058 121),Z6975,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3566,Z7405,(R u1 Z38 1)⟩,⟨Z901,(R Z4650 u114 114),Z901,Z901⟩,⟨(R u65 Z1701 65),(R Z5334 u114 114),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2489,(R (R Z5841 u114 114) u124 124),Z2489,Z2489⟩⟩,⟨⟨(R u7 Z309 7),Z3801,Z7812,(R u7 Z309 7)⟩,⟨Z1051,Z4945,Z1051,Z1051⟩,⟨(R u109 Z1905 109),(R Z5444 u100 100),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2735,Z6306,Z2735,Z2735⟩⟩,⟨⟨Z486,Z4140,Z486,Z486⟩,⟨Z1219,Z5053,Z1219,Z1219⟩,⟨(R Z2078 u100 100),Z5580,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z2908,(R Z6852 u95 95),Z2908,Z2908⟩⟩,⟨⟨(R u7 Z710 7),Z4330,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u28 (R u12 Z1406 12) 28),Z5211,(R u28 (R u12 Z1406 12) 28),(R u28 (R u12 Z1406 12) 28)⟩,⟨(R u12 Z2249 12),(R Z5690 u100 100),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R Z3233 u64 64),Z7022,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3620,Z7493,(R u7 (R u1 Z89 1) 7)⟩,⟨Z948,(R (R Z4686 u114 114) u124 124),Z948,Z948⟩,⟨(R (R Z1762 u100 100) u114 114),(R Z5353 u100 100),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R Z2556 u114 114),(R (R Z5862 u114 114) u124 124),(R Z2556 u114 114),(R Z2556 u114 114)⟩⟩,⟨⟨(R u71 Z331 71),Z3840,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1088,Z4972,Z1088,Z1088⟩,⟨Z1953,(R Z5471 u124 124),Z1953,Z1953⟩,⟨(R Z2771 u125 125),Z6723,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z545,Z4199,Z545,Z545⟩,⟨(R u57 Z1242 57),Z5095,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 (R u109 Z2126 109) 121),(R Z5602 u114 114),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R u57 Z2948 57),Z6890,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z758,Z4407,Z758,Z758⟩,⟨Z1471,Z5242,Z1471,Z1471⟩,⟨(R (R Z2290 u76 76) u100 100),(R Z5706 u100 100),(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨Z3341,Z7094,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z3675,Z7639,(R (R Z192 u76 76) u100 100)⟩,⟨(R u52 Z977 52),(R Z4715 u124 124),(R u52 Z977 52),(R u52 Z977 52)⟩,⟨(R Z1815 u100 100),Z5381,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2658,Z6034,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z363 71),Z3899,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1128 u94 94),(R Z4991 u100 100),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u7 Z1987 7),Z5511,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2840,Z6757,Z2840,Z2840⟩⟩,⟨⟨Z599,Z4249,Z599,Z599⟩,⟨(R u28 Z1302 28),(R Z5134 u100 100),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2189,(R Z5642 u114 114),Z2189,Z2189⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6920,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R Z805 u76 76),(R Z4472 u100 100),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u62 Z1519 62),Z5267,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨Z2409,(R Z5748 u124 124),Z2409,Z2409⟩,⟨Z3427,Z7194,Z3427,Z3427⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3451,Z7223,(R u1 Z7 1)⟩,⟨(R Z810 u76 76),(R Z4495 u100 100),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1560,Z5281,Z1560,Z1560⟩,⟨(R u109 Z2428 109),Z5757,(R u109 Z2428 109),(R u109 Z2428 109)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3691,(R Z7659 u95 95),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u52 Z983 52),(R Z4724 u124 124),(R u52 Z983 52),(R u52 Z983 52)⟩,⟨(R u52 Z1821 52),Z5399,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R Z2663 u116 116),Z6050,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u71 Z368 71),Z4055,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1139 7),(R Z4997 u100 100),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1996 7),Z5518,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2851,(R Z6770 u95 95),Z2851,Z2851⟩⟩,⟨⟨Z631,Z4260,Z631,Z631⟩,⟨(R Z1339 u94 94),(R Z5146 u124 124),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2207,(R Z5650 u124 124),Z2207,Z2207⟩,⟨(R u57 Z3021 57),Z6934,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3524,Z7308,(R u65 Z27 65)⟩,⟨Z873,(R Z4548 u124 124),Z873,Z873⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),Z5320,(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨Z2452,(R Z5796 u114 114),Z2452,Z2452⟩⟩,⟨⟨Z293,Z3760,(R Z7777 u95 95),Z293⟩,⟨(R (R Z1022 u92 92) u116 116),(R Z4931 u114 114),(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,⟨(R u52 Z1837 52),(R Z5425 u114 114),(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R u52 Z2680 52),Z6150,(R u52 Z2680 52),(R u52 Z2680 52)⟩⟩,⟨⟨(R u12 Z452 12),Z4107,(R u12 Z452 12),(R u12 Z452 12)⟩,⟨Z1203,(R Z5027 u124 124),Z1203,Z1203⟩,⟨Z2047,(R Z5549 u124 124),Z2047,Z2047⟩,⟨Z2874,Z6817,Z2874,Z2874⟩⟩,⟨⟨Z679,Z4300,Z679,Z679⟩,⟨(R Z1393 u95 95),(R Z5192 u124 124),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2238,(R (R Z5670 u100 100) u124 124),Z2238,Z2238⟩,⟨(R u52 (R u28 Z3091 28) 52),Z6981,(R u52 (R u28 Z3091 28) 52),(R u52 (R u28 Z3091 28) 52)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3591,Z7443,(R u65 Z62 65)⟩,⟨(R Z913 u114 114),(R Z4666 u124 124),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1723,Z5341,Z1723,Z1723⟩,⟨(R Z2505 u128 128),(R Z5850 u124 124),(R Z2505 u128 128),(R Z2505 u128 128)⟩⟩,⟨⟨(R u71 Z319 71),Z3809,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1070,Z4951,Z1070,Z1070⟩,⟨Z1920,(R Z5450 u100 100),Z1920,Z1920⟩,⟨Z2746,Z6386,Z2746,Z2746⟩⟩,⟨⟨Z491,Z4170,Z491,Z491⟩,⟨Z1224,(R Z5067 u114 114),Z1224,Z1224⟩,⟨Z2083,(R Z5586 u124 124),Z2083,Z2083⟩,⟨(R Z2928 u128 128),Z6859,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R u7 Z720 7),(R Z4346 u114 114),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u28 (R u12 Z1411 12) 28),(R Z5220 u124 124),(R u28 (R u12 Z1411 12) 28),(R u28 (R u12 Z1411 12) 28)⟩,⟨Z2254,(R (R Z5695 u100 100) u114 114),Z2254,Z2254⟩,⟨(R (R (R Z3260 u95 95) u125 125) u128 128),Z7046,(R (R (R Z3260 u95 95) u125 125) u128 128),(R (R (R Z3260 u95 95) u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3645,Z7516,(R u71 (R u65 Z125 65) 71)⟩,⟨Z966,(R Z4692 u114 114),Z966,Z966⟩,⟨Z1787,(R Z5359 u100 100),Z1787,Z1787⟩,⟨(R u52 Z2616 52),(R Z5871 u124 124),(R u52 Z2616 52),(R u52 Z2616 52)⟩⟩,⟨⟨(R u7 Z336 7),Z3873,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1102 u54 54),Z4978,(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨Z1962,(R Z5492 u124 124),Z1962,Z1962⟩,⟨(R u126 Z2813 126),Z6733,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u28 (R u12 Z554 12) 28),Z4211,(R u28 (R u12 Z554 12) 28),(R u28 (R u12 Z554 12) 28)⟩,⟨(R u121 Z1271 121),Z5111,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2159 u46 46),(R Z5615 u124 124),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u121 Z2955 121),Z6896,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z774,(R Z4446 u114 114),Z774,Z774⟩,⟨(R (R (R Z1497 u94 94) u95 95) u125 125),(R Z5248 u100 100),(R (R (R Z1497 u94 94) u95 95) u125 125),(R (R (R Z1497 u94 94) u95 95) u125 125)⟩,⟨(R u109 Z2334 109),(R Z5715 u124 124),(R u109 Z2334 109),(R u109 Z2334 109)⟩,⟨Z3359,Z7127,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3489,Z7244,(R u1 Z14 1)⟩,⟨(R u1 Z823 1),(R Z4503 u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1578,(R Z5300 u114 114),Z1578,Z1578⟩,⟨Z2432,(R Z5772 u124 124),Z2432,Z2432⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3708,Z7673,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u52 (R u28 Z988 28) 52),Z4908,(R u52 (R u28 Z988 28) 52),(R u52 (R u28 Z988 28) 52)⟩,⟨Z1825,(R Z5403 u114 114),Z1825,Z1825⟩,⟨(R u52 Z2668 52),Z6082,(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨(R u1 Z389 1),Z4062,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1146 7),(R Z5001 u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2012 71),(R Z5525 u100 100),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2856,Z6786,Z2856,Z2856⟩⟩,⟨⟨(R u109 Z641 109),(R Z4266 u100 100),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R u28 Z1344 28),Z5156,(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨Z2219,(R (R Z5657 u100 100) u114 114),Z2219,Z2219⟩,⟨(R u57 Z3031 57),Z6947,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3534,Z7335,(R u65 Z31 65)⟩,⟨Z882,(R Z4567 u114 114),Z882,Z882⟩,⟨(R u1 Z1672 1),Z5324,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2463,(R Z5804 u114 114),Z2463,Z2463⟩⟩,⟨⟨Z297,Z3778,(R Z7787 u95 95),Z297⟩,⟨Z1028,Z4937,Z1028,Z1028⟩,⟨Z1894,(R Z5431 u100 100),Z1894,Z1894⟩,⟨(R u52 Z2684 52),Z6158,(R u52 Z2684 52),(R u52 Z2684 52)⟩⟩,⟨⟨Z459,(R Z4116 u124 124),Z459,Z459⟩,⟨Z1208,(R Z5042 u114 114),Z1208,Z1208⟩,⟨Z2055,(R Z5570 u124 124),Z2055,Z2055⟩,⟨Z2878,Z6825,Z2878,Z2878⟩⟩,⟨⟨(R Z699 u94 94),(R Z4307 u124 124),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u28 Z1398 28),Z5198,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2242,(R Z5675 u100 100),Z2242,Z2242⟩,⟨(R u62 Z3183 62),(R Z7001 u95 95),(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3596,(R Z7457 u95 95),(R u65 Z66 65)⟩,⟨Z938,(R Z4676 u114 114),Z938,Z938⟩,⟨Z1734,(R Z5346 u114 114),Z1734,Z1734⟩,⟨(R u57 Z2512 57),(R (R Z5855 u114 114) u124 124),(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u71 Z324 71),Z3823,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1075,Z4955,Z1075,Z1075⟩,⟨Z1931,Z5454,Z1931,Z1931⟩,⟨Z2757,Z6614,Z2757,Z2757⟩⟩,⟨⟨Z519,Z4178,Z519,Z519⟩,⟨Z1228,Z5075,Z1228,Z1228⟩,⟨(R u121 Z2112 121),(R Z5591 u100 100),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z2940 57),Z6874,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z733 71),Z4360,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1447,(R Z5229 u114 114),Z1447,Z1447⟩,⟨(R u12 Z2258 12),(R Z5699 u100 100),(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3319,(R Z7059 u95 95),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3661,Z7541,(R u12 Z161 12)⟩,⟨Z970,(R Z4702 u124 124),Z970,Z970⟩,⟨Z1791,(R Z5367 u114 114),Z1791,Z1791⟩,⟨(R u52 Z2623 52),Z5939,(R u52 Z2623 52),(R u52 Z2623 52)⟩⟩,⟨⟨(R u7 Z340 7),Z3877,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1114,Z4982,Z1114,Z1114⟩,⟨(R Z1974 u110 110),(R Z5498 u114 114),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z2826,Z6743,Z2826,Z2826⟩⟩,⟨⟨(R u28 (R u12 Z558 12) 28),(R Z4231 u114 114),(R u28 (R u12 Z558 12) 28),(R u28 (R u12 Z558 12) 28)⟩,⟨(R u121 Z1279 121),(R Z5121 u114 114),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2171,(R Z5623 u124 124),Z2171,Z2171⟩,⟨(R u121 Z2962 121),Z6902,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z787,Z4454,Z787,Z787⟩,⟨(R u62 Z1507 62),(R Z5254 u100 100),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R (R (R u109 Z2344 109) u110 110) u125 125),(R Z5739 u114 114),(R (R (R u109 Z2344 109) u110 110) u125 125),(R (R (R u109 Z2344 109) u110 110) u125 125)⟩,⟨Z3382,Z7148,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3500,Z7265,(R u65 Z19 65)⟩,⟨(R u65 Z847 65),(R (R Z4508 u100 100) u124 124),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u28 Z1612 28),Z5306,(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨Z2437,(R Z5776 u114 114),Z2437,Z2437⟩⟩,⟨⟨Z268,Z3715,(R Z7699 u95 95),Z268⟩,⟨Z999,(R Z4919 u124 124),Z999,Z999⟩,⟨Z1829,(R Z5407 u114 114),Z1829,Z1829⟩,⟨(R u52 Z2672 52),Z6110,(R u52 Z2672 52),(R u52 Z2672 52)⟩⟩,⟨⟨(R u65 Z421 65),Z4072,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1161 71),(R Z5010 u124 124),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2019 71),(R Z5529 u100 100),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2860,Z6794,Z2860,Z2860⟩⟩,⟨⟨Z653,Z4278,Z653,Z653⟩,⟨Z1358,(R Z5176 u124 124),Z1358,Z1358⟩,⟨Z2223,(R (R Z5661 u100 100) u124 124),Z2223,Z2223⟩,⟨(R u121 Z3055 121),Z6965,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩⟩,⟨⟨⟨Z35,Z3548,(R Z7344 u95 95),Z35⟩,⟨Z891,(R Z4582 u124 124),Z891,Z891⟩,⟨(R u65 Z1695 65),(R Z5328 u100 100),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z5814 u124 124),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩⟩,⟨⟨(R u7 Z305 7),Z3795,Z7799,(R u7 Z305 7)⟩,⟨Z1046,Z4941,Z1046,Z1046⟩,⟨Z1900,Z5440,Z1900,Z1900⟩,⟨(R u52 Z2690 52),Z6175,(R u52 Z2690 52),(R u52 Z2690 52)⟩⟩,⟨⟨Z483,Z4126,Z483,Z483⟩,⟨Z1213,(R Z5046 u114 114),Z1213,Z1213⟩,⟨Z2072,(R (R Z5575 u114 114) u124 124),Z2072,Z2072⟩,⟨(R u52 Z2897 52),(R Z6849 u95 95),(R u52 Z2897 52),(R u52 Z2897 52)⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z4320,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u28 Z1403 28),Z5208,(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R u12 Z2246 12),(R (R Z5687 u100 100) u114 114),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3211,Z7011,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3613,Z7470,(R u65 Z70 65)⟩,⟨Z943,(R Z4683 u114 114),Z943,Z943⟩,⟨(R (R Z1759 u100 100) u114 114),(R Z5350 u124 124),(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨(R u121 Z2548 121),(R Z5859 u114 114),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 Z328 71),Z3830,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1081,Z4966,Z1081,Z1081⟩,⟨(R (R Z1949 u46 46) u54 54),Z5463,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R Z2767 u125 125),Z6714,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R Z541 u76 76),(R Z4184 u124 124),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1233,(R Z5086 u124 124),Z1233,Z1233⟩,⟨(R u121 (R u109 Z2121 109) 121),(R Z5595 u100 100),(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R u57 Z2945 57),Z6887,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z746 71),Z4372,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1461,Z5236,Z1461,Z1461⟩,⟨(R u12 Z2262 12),(R (R Z5703 u100 100) u124 124),(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3328,Z7078,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3671,Z7608,(R (R Z189 u76 76) u100 100)⟩,⟨(R u52 Z974 52),Z4711,(R u52 Z974 52),(R u52 Z974 52)⟩,⟨Z1808,(R Z5376 u114 114),Z1808,Z1808⟩,⟨Z2655,Z6029,Z2655,Z2655⟩⟩,⟨⟨(R u7 Z344 7),Z3881,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1124 u94 94),Z4988,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u7 Z1981 7),(R Z5506 u124 124),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2836,Z6751,Z2836,Z2836⟩⟩,⟨⟨(R u12 Z564 12),Z4243,(R u12 Z564 12),(R u12 Z564 12)⟩,⟨Z1293,(R Z5128 u100 100),Z1293,Z1293⟩,⟨Z2186,(R Z5638 u114 114),Z2186,Z2186⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6912,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z799,(R Z4464 u124 124),Z799,Z799⟩,⟨(R u62 Z1515 62),Z5263,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2401,Z5744,Z2401,Z2401⟩,⟨Z3388,Z7164,Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3506,Z7273,(R u65 Z23 65)⟩,⟨(R u65 Z854 65),Z4541,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R (R Z1653 u92 92) u94 94) u95 95),(R Z5312 u124 124),(R (R (R Z1653 u92 92) u94 94) u95 95),(R (R (R Z1653 u92 92) u94 94) u95 95)⟩,⟨(R u109 Z2441 109),(R Z5784 u124 124),(R u109 Z2441 109),(R u109 Z2441 109)⟩⟩,⟨⟨Z288,Z3754,(R Z7770 u95 95),Z288⟩,⟨(R (R Z1018 u92 92) u116 116),Z4924,(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,⟨Z1833,(R Z5415 u124 124),Z1833,Z1833⟩,⟨(R u52 Z2676 52),Z6126,(R u52 Z2676 52),(R u52 Z2676 52)⟩⟩,⟨⟨(R u65 Z428 65),Z4094,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1174 71),Z5017,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2030,Z5544,Z2030,Z2030⟩,⟨Z2865,Z6807,Z2865,Z2865⟩⟩,⟨⟨(R Z675 u46 46),(R Z4292 u114 114),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R (R Z1389 u92 92) u95 95),Z5184,(R (R Z1389 u92 92) u95 95),(R (R Z1389 u92 92) u95 95)⟩,⟨Z2232,(R (R Z5666 u100 100) u114 114),Z2232,Z2232⟩,⟨(R u121 Z3059 121),Z6976,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3568,Z7417,(R u1 Z39 1)⟩,⟨Z902,(R Z4651 u114 114),Z902,Z902⟩,⟨(R u65 Z1703 65),Z5336,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2498,(R Z5842 u114 114),Z2498,Z2498⟩⟩,⟨⟨(R u7 Z310 7),Z3803,Z7823,(R u7 Z310 7)⟩,⟨Z1053,(R Z4946 u114 114),Z1053,Z1053⟩,⟨(R u109 Z1908 109),(R Z5445 u100 100),(R u109 Z1908 109),(R u109 Z1908 109)⟩,⟨(R Z2740 u54 54),Z6318,(R Z2740 u54 54),(R Z2740 u54 54)⟩⟩,⟨⟨(R Z487 u76 76),(R Z4142 u100 100),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1220,(R Z5054 u124 124),Z1220,Z1220⟩,⟨(R Z2079 u100 100),Z5581,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨Z2914,(R Z6855 u95 95),Z2914,Z2914⟩⟩,⟨⟨(R u7 Z713 7),Z4332,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u28 Z1407 28),Z5215,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨Z2250,(R (R Z5691 u100 100) u124 124),Z2250,Z2250⟩,⟨(R Z3234 u64 64),Z7024,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3633,Z7506,(R u7 (R u1 Z99 1) 7)⟩,⟨Z950,(R (R Z4687 u114 114) u124 124),Z950,Z950⟩,⟨(R Z1763 u114 114),(R Z5354 u100 100),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u52 Z2563 52),(R Z5864 u124 124),(R u52 Z2563 52),(R u52 Z2563 52)⟩⟩,⟨⟨(R u71 Z332 71),Z3854,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1093,(R Z4973 u114 114),Z1093,Z1093⟩,⟨Z1954,Z5474,Z1954,Z1954⟩,⟨(R u126 Z2800 126),Z6725,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u28 (R u12 Z549 12) 28),Z4201,(R u28 (R u12 Z549 12) 28),(R u28 (R u12 Z549 12) 28)⟩,⟨(R u57 Z1248 57),(R Z5096 u114 114),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 (R u109 Z2128 109) 121),Z5604,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R u121 Z2949 121),(R Z6892 u95 95),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z768,(R Z4416 u124 124),Z768,Z768⟩,⟨Z1472,Z5243,Z1472,Z1472⟩,⟨(R (R Z2291 u76 76) u124 124),(R (R Z5707 u100 100) u124 124),(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨Z3351,Z7101,Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z194,Z3677,(R Z7652 u95 95),Z194⟩,⟨(R u28 Z978 28),(R Z4716 u124 124),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R Z1816 u100 100),Z5386,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2659,Z6038,Z2659,Z2659⟩⟩,⟨⟨(R u71 Z364 71),Z3911,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1129,(R Z4992 u100 100),Z1129,Z1129⟩,⟨(R u7 Z1990 7),Z5514,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2846,Z6759,Z2846,Z2846⟩⟩,⟨⟨(R Z621 u45 45),Z4251,(R Z621 u45 45),(R Z621 u45 45)⟩,⟨Z1313,(R Z5135 u100 100),Z1313,Z1313⟩,⟨Z2194,(R Z5645 u124 124),Z2194,Z2194⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6923 u95 95),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R Z806 u76 76),(R Z4476 u100 100),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u62 Z1520 62),Z5270,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2411,Z5749,Z2411,Z2411⟩,⟨Z3428,Z7197,Z3428,Z3428⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33255 ok33255)
