import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1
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
private def s40017 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3178809) (lf 8781559997477323096102) (lf 90117)) (node (lf 990878240020267148) (lf 1035940071326973963) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 11732417495893667069982) (lf 1080983768879808556) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 15101305045) (lf 7305631303900850290696) (lf 15101305045) (lf 15101305045))) (node (node (lf 1400971) (lf 3391859) (lf 1400971) (lf 1400971)) (node (lf 11208532131) (lf 16107233386) (lf 11208532131) (lf 11208532131)) (node (lf 4765294601) (lf 1116991671688314932) (lf 4765294601) (lf 4765294601)) (node (lf 15839543492) (lf 7231799293808627335180) (lf 15839543492) (lf 15839543492))) (node (node (lf 1204243) (lf 810733704162213916) (lf 1204243) (lf 1204243)) (node (lf 59926672416781) (lf 8265060162915189489688) (lf 59926672416781) (lf 59926672416781)) (node (lf 6375989323) (lf 963875880487796800) (lf 6375989323) (lf 6375989323)) (node (lf 131957436039342) (lf 6125012668180596998164) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 7896026205551489900678) (lf 1008905281637974068) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1499315) (lf 1080980469271134236) (lf 1499315) (lf 1499315)) (node (lf 1761367) (lf 1080990368768245846) (lf 1761367) (lf 1761367)) (node (lf 210014103650366) (lf 7305793441184017317910) (lf 210014103650366) (lf 210014103650366)))) (node (node (node (lf 1138823) (lf 3457353) (lf 972881984928333872) (lf 1138823)) (node (lf 14966595743) (lf 116555346771979) (lf 14966595743) (lf 14966595743)) (node (lf 4362477601) (lf 8264961099116549947444) (lf 4362477601) (lf 4362477601)) (node (lf 123710025195735) (lf 7453250292487068925960) (lf 123710025195735) (lf 123710025195735))) (node (node (lf 7527046280383705464964) (lf 3441021) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12148121765) (lf 7822122132363240767512) (lf 12148121765) (lf 12148121765)) (node (lf 113813212455107) (lf 918834386655871030) (lf 113813212455107) (lf 113813212455107)) (node (lf 131407143526599) (lf 7010483400919983849484) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 29139004497941) (lf 1035913685262712860) (lf 29139004497941) (lf 29139004497941)) (node (lf 3288719403) (lf 8486484142194890063896) (lf 3288719403) (lf 3288719403)) (node (lf 6510223439) (lf 1116998268758081600) (lf 6510223439) (lf 6510223439)) (node (lf 811091) (lf 8781370836397368541204) (lf 811091) (lf 811091))) (node (node (lf 119307817394327) (lf 954863185621057590) (lf 119307817394327) (lf 119307817394327)) (node (lf 99517749035156) (lf 7527082324569524437036) (lf 99517749035156) (lf 99517749035156)) (node (lf 118211661586583) (lf 1080990369439334496) (lf 118211661586583) (lf 118211661586583)) (node (lf 3260687) (lf 6272613645666841002010) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1409392645) (lf 3359063) (lf 972888583340376132) (lf 1409392645)) (node (lf 87045020344130017658339344) (lf 131955757768790) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 14161600707) (lf 8043699249423435006004) (lf 14161600707) (lf 14161600707)) (node (lf 193520556818464) (lf 7674737322161552801800) (lf 193520556818464) (lf 193520556818464))) (node (node (lf 1695889) (lf 810731504870522904) (lf 1695889) (lf 1695889)) (node (lf 15503515811) (lf 9150359763266782461976) (lf 15503515811) (lf 15503515811)) (node (lf 12249124497688531386436) (lf 8486484158687564480566) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 61030211084363) (lf 972870987395973132) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 117108257235077) (lf 918828891043889196) (lf 117108257235077) (lf 117108257235077)) (node (lf 12819226795) (lf 8043555121041219354652) (lf 12819226795) (lf 12819226795)) (node (lf 1080987069898653840) (lf 9150593979034708475980) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 8121147479) (lf 7674728321559367811092) (lf 8121147479) (lf 8121147479))) (node (node (lf 10671595675) (lf 918839882200645643) (lf 10671595675) (lf 10671595675)) (node (lf 1107989974220161174) (lf 819749697295401004) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 136903762043033) (lf 1071971068376105040) (lf 136903762043033) (lf 136903762043033)) (node (lf 3391773) (lf 7305703374689027883040) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1122439) (lf 3514795) (lf 8781650087062056714310) (lf 1122439)) (node (lf 106113677861009) (lf 1035951066443415563) (lf 106113677861009) (lf 106113677861009)) (node (lf 1630279) (lf 963869283418030132) (lf 1630279) (lf 1630279)) (node (lf 1013431976714698912) (lf 5682263784414951669772) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 3288473609) (lf 981868287690473483) (lf 3288473609) (lf 3288473609)) (node (lf 11812520072) (lf 8043600154838469885976) (lf 11812520072) (lf 11812520072)) (node (lf 121510062301325) (lf 8043699256020504772672) (lf 121510062301325) (lf 121510062301325)) (node (lf 16175177901) (lf 8191264172823892541452) (lf 16175177901) (lf 16175177901))) (node (node (lf 84023517546404981246148614) (lf 819754097556504628) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 11879686289) (lf 7084369465202851627036) (lf 11879686289) (lf 11879686289)) (node (lf 1744981) (lf 1008922871877861460) (lf 1744981) (lf 1744981)) (node (lf 8121147497) (lf 7305631311597431685142) (lf 8121147497) (lf 8121147497))) (node (node (lf 10477894764999764770828) (lf 105560230330379) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 12819259547) (lf 8486421102795223040044) (lf 12819259547) (lf 12819259547)) (node (lf 1558295504352788506) (lf 7674512142180183867400) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3326247) (lf 765702103586127908) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 155659) (lf 3244351) (lf 999917875672891430) (lf 155659)) (node (lf 2214846487) (lf 131955086647372) (lf 2214846487) (lf 2214846487)) (node (lf 106115691372719) (lf 1080987067414741036) (lf 106115691372719) (lf 106115691372719)) (node (lf 14832803997) (lf 720650714149552136) (lf 14832803997) (lf 14832803997))) (node (node (lf 42334217805837) (lf 3375481) (lf 42334217805837) (lf 42334217805837)) (node (lf 11476983971) (lf 136348502524010) (lf 11476983971) (lf 11476983971)) (node (lf 7047094341) (lf 7896071254737473241142) (lf 7047094341) (lf 7047094341)) (node (lf 15839297700) (lf 972859992279531532) (lf 15839297700) (lf 15839297700))) (node (node (lf 10134659219) (lf 864776894657298443) (lf 10134659219) (lf 10134659219)) (node (lf 97318390292621) (lf 9150503878454858579992) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449862223) (lf 8486484164185122619456) (lf 7449862223) (lf 7449862223)) (node (lf 132507191877809) (lf 7453178241490100633620) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 13745439023113) (lf 1035926879670681652) (lf 13745439023113) (lf 13745439023113)) (node (lf 1466515) (lf 9150548916650155622428) (lf 1466515) (lf 1466515)) (node (lf 12618104422856248672278) (lf 1117024663345496150) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3293443) (lf 882787997316579350) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1204363) (lf 3342667) (lf 118759067811888) (lf 1204363)) (node (lf 12819095703) (lf 1117009263874179083) (lf 12819095703) (lf 12819095703)) (node (lf 12953567408) (lf 9150404814656219037748) (lf 12953567408) (lf 12953567408)) (node (lf 123710025162911) (lf 7305766411889671651336) (lf 123710025162911) (lf 123710025162911))) (node (node (lf 385041) (lf 3359103) (lf 385041) (lf 385041)) (node (lf 99517413499013) (lf 702645111867277336) (lf 99517413499013) (lf 99517413499013)) (node (lf 8043708269824413548682) (lf 8043735279319965663286) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 135805726941351) (lf 972865489837752332) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 46732801122309) (lf 131951864545291) (lf 46732801122309) (lf 46732801122309)) (node (lf 3154468903) (lf 1008889886529028120) (lf 3154468903) (lf 3154468903)) (node (lf 123709085573325) (lf 954875278302806092) (lf 123709085573325) (lf 123709085573325)) (node (lf 2023635) (lf 7305658332095684329492) (lf 2023635) (lf 2023635))) (node (node (lf 119307280490633) (lf 981884783653765174) (lf 119307280490633) (lf 119307280490633)) (node (lf 4228309031) (lf 8264952087519248678956) (lf 4228309031) (lf 4228309031)) (node (lf 135804116066455) (lf 1117024664016584800) (lf 135804116066455) (lf 135804116066455)) (node (lf 3162391) (lf 7453205266386399789082) (lf 3162391) (lf 3162391)))) (node (node (node (lf 11074084997) (lf 3359067) (lf 936856481612562500) (lf 11074084997)) (node (lf 88521357631641) (lf 1008926172627337306) (lf 88521357631641) (lf 88521357631641)) (node (lf 8338874188302428700867) (lf 1080976072835170356) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123710025212121) (lf 8781541966586139164680) (lf 123710025212121) (lf 123710025212121))) (node (node (lf 1302663) (lf 819738698689216523) (lf 1302663) (lf 1302663)) (node (lf 100617059360931) (lf 7822230218754297856024) (lf 100617059360931) (lf 100617059360931)) (node (lf 12249124497688531337228) (lf 8486511180285328752694) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 61030076604459) (lf 7453277316283856453644) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 117110136348821) (lf 981879286095626284) (lf 117110136348821) (lf 117110136348821)) (node (lf 16040583343) (lf 9150359765465805717532) (lf 16040583343) (lf 16040583343)) (node (lf 5704933443) (lf 1117004865827848268) (lf 5704933443) (lf 5704933443)) (node (lf 974903) (lf 8191246162823429537812) (lf 974903) (lf 974903))) (node (node (lf 14698127515) (lf 963875882433953856) (lf 14698127515) (lf 14698127515)) (node (lf 4362526773) (lf 7822284272944942678060) (lf 4362526773) (lf 4362526773)) (node (lf 136904298930329) (lf 7231754255613330292744) (lf 136904298930329) (lf 136904298930329)) (node (lf 3522845) (lf 7674737335355692335136) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1122313) (lf 3342697) (lf 936859780147445834) (lf 1122313)) (node (lf 7084274890716363292816) (lf 131956428857440) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 56630687948871) (lf 8486484157588052852788) (lf 56630687948871) (lf 56630687948871)) (node (lf 7181492323) (lf 6272559594774731063308) (lf 7181492323) (lf 7181492323))) (node (node (lf 5436219409) (lf 1035911486239457304) (lf 5436219409) (lf 5436219409)) (node (lf 90068884478223274941366282) (lf 1080963976328036376) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8707854109071898132676) (lf 1080976073640476736) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1957999) (lf 8191291194421656813580) (lf 1957999) (lf 1957999))) (node (node (lf 100615582834835) (lf 918833289090400308) (lf 100615582834835) (lf 100615582834835)) (node (lf 132503030833297) (lf 9150404801462079504412) (lf 132503030833297) (lf 132503030833297)) (node (lf 1531287650685190164) (lf 9150621005030519259220) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 16712122584) (lf 720658410730946582) (lf 16712122584) (lf 16712122584))) (node (node (lf 10478020867438799912972) (lf 131954280759307) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 12752142490) (lf 8043735273822407524396) (lf 12752142490) (lf 12752142490)) (node (lf 122610245066955) (lf 6124994647185017716744) (lf 122610245066955) (lf 122610245066955)) (node (lf 3309867) (lf 8781541981979301953572) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 548883) (lf 3522881) (lf 972874287944171562) (lf 548883)) (node (lf 4228112411) (lf 1117004867103031372) (lf 4228112411) (lf 4228112411)) (node (lf 864796144030826654) (lf 131952938926124) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 53332690034775) (lf 7010510420318724866056) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 112710479126669) (lf 3473785) (lf 112710479126669) (lf 112710479126669)) (node (lf 15235113123) (lf 136355549077624) (lf 15235113123) (lf 15235113123)) (node (lf 1477224662940811272) (lf 864791191127326774) (lf 1477224662940811272) (lf 1477224662940811272)) (node (lf 61029942616135) (lf 7231817308207136849932) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 10403111059) (lf 954848888546885643) (lf 10403111059) (lf 10403111059)) (node (lf 130304007577741) (lf 954846691000483864) (lf 130304007577741) (lf 130304007577741)) (node (lf 16040730831) (lf 8486511185782886891584) (lf 16040730831) (lf 16040730831)) (node (lf 1085498367919390896) (lf 6125039689778361270292) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1677910025) (lf 131953475354635) (lf 1677910025) (lf 1677910025)) (node (lf 3557187605) (lf 9150593952646429409308) (lf 3557187605) (lf 3557187605)) (node (lf 119311441748119) (lf 9150593986731289870426) (lf 119311441748119) (lf 119311441748119)) (node (lf 3227913) (lf 891795196571336726) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1597587) (lf 3457357) (lf 8781541996272953114686) (lf 1597587)) (node (lf 1318945) (lf 981902375839809622) (lf 1318945) (lf 1318945)) (node (lf 4765294659) (lf 8043645206227906461748) (lf 4765294659) (lf 4765294659)) (node (lf 8265145767599913156766) (lf 8781505937789120135176) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 385055) (lf 3506559) (lf 385055) (lf 385055)) (node (lf 1368103) (lf 6715389545532692463640) (lf 1368103) (lf 1368103)) (node (lf 981897982089117834) (lf 1080980471015964726) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1108016365720846502) (lf 738667311682322444) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 117108257235091) (lf 1116978478823964700) (lf 117108257235091) (lf 117108257235091)) (node (lf 7449468967) (lf 9150620972045170425880) (lf 7449468967) (lf 7449468967)) (node (lf 123709085556881) (lf 1080981572004003916) (lf 123709085556881) (lf 123709085556881)) (node (lf 1728691) (lf 7453250299084138692628) (lf 1728691) (lf 1728691))) (node (node (lf 972865490711134356) (lf 1035927976698888203) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 105015642841255) (lf 9150395803058917769260) (lf 105015642841255) (lf 105015642841255)) (node (lf 9076770979996205891734) (lf 136355548954730) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3293463) (lf 7674611231267590848538) (lf 3293463) (lf 3293463)))) (node (node (node (lf 13221601413) (lf 3490139) (lf 8781560015069509140550) (lf 13221601413)) (node (lf 123705863954585) (lf 131956025802759) (lf 123705863954585) (lf 123705863954585)) (node (lf 117111747289283) (lf 8265096207105371308084) (lf 117111747289283) (lf 117111747289283)) (node (lf 123710025179297) (lf 8191291192222633558024) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 1695903) (lf 864774695634010123) (lf 1695903) (lf 1695903)) (node (lf 11879637157) (lf 8486313005409049673752) (lf 11879637157) (lf 11879637157)) (node (lf 121509793849541) (lf 1035927976967716918) (lf 121509793849541) (lf 121509793849541)) (node (lf 13355929156955920744490) (lf 972881982512414732) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 7822230220957885309074) (lf 94567328989228) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1369121227842879504) (lf 7822230220953321111580) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 14698586323) (lf 1080981572540874836) (lf 14698586323) (lf 14698586323)) (node (lf 16712130791) (lf 972891878654083092) (lf 16712130791) (lf 16712130791))) (node (node (lf 8043492070650799079562) (lf 981890281211904064) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 8120705079) (lf 8486367059599694495788) (lf 8120705079) (lf 8120705079)) (node (lf 1117015867454570648) (lf 630578721601978376) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 3277089) (lf 8781541979780278698016) (lf 3277089) (lf 3277089)))) (node (node (node (lf 684626317392527492) (lf 3457387) (lf 118761215295568) (lf 684626317392527492)) (node (lf 8265006124671624741008) (lf 1117015862219309152) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 127008023109831) (lf 8486511179185817124916) (lf 127008023109831) (lf 127008023109831)) (node (lf 1859779) (lf 7305577262904345001996) (lf 1859779) (lf 1859779))) (node (node (lf 14026940557) (lf 131951596077067) (lf 14026940557) (lf 14026940557)) (node (lf 11745452195) (lf 7896071238244798824472) (lf 11745452195) (lf 11745452195)) (node (lf 8707854107422429315212) (lf 8265096213702441074752) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7449960495) (lf 8781650055176219508748) (lf 7449960495) (lf 7449960495))) (node (node (lf 118209782161559) (lf 954862082686615563) (lf 118209782161559) (lf 118209782161559)) (node (lf 132504104607889) (lf 8486367050803601473564) (lf 132504104607889) (lf 132504104607889)) (node (lf 121510599237781) (lf 8486484176279750525014) (lf 121510599237781) (lf 121510599237781)) (node (lf 208914994790460) (lf 8191102048734865047574) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 121506572230805) (lf 1116998270033264704) (lf 121506572230805) (lf 121506572230805)) (node (lf 4362575925) (lf 1080980470344876076) (lf 4362575925) (lf 4362575925)) (node (lf 999920078253867162) (lf 7674521149379438624776) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3178801) (lf 8191210143922015158310) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1138821) (lf 3260743) (lf 891806191687614506) (lf 1138821)) (node (lf 6375858207) (lf 981901276328181844) (lf 6375858207) (lf 6375858207)) (node (lf 4362592305) (lf 7527091336166825705524) (lf 4362592305) (lf 4362592305)) (node (lf 6376087639) (lf 8191102041038283653128) (lf 6376087639) (lf 6376087639))) (node (node (lf 112711552835717) (lf 3219847) (lf 112711552835717) (lf 112711552835717)) (node (lf 1351843) (lf 6641530511643681980440) (lf 1351843) (lf 1351843)) (node (lf 58829979639883) (lf 7896125297933001785398) (lf 58829979639883) (lf 58829979639883)) (node (lf 61029808136231) (lf 972862191302819852) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 14161240211) (lf 981870486713761803) (lf 14161240211) (lf 14161240211)) (node (lf 1062946280693907596) (lf 8265105198911463276568) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14966972615) (lf 1035933474525855808) (lf 14966972615) (lf 14966972615)) (node (lf 958563) (lf 7305631310497920057364) (lf 958563) (lf 958563))) (node (node (lf 2214797321) (lf 1116991672963498036) (lf 2214797321) (lf 2214797321)) (node (lf 93091568025196665124454420) (lf 1116978477548781596) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 135804250415303) (lf 131956025933914) (lf 135804250415303) (lf 135804250415303)) (node (lf 3260685) (lf 936831192845123606) (lf 3260685) (lf 3260685)))) (node (node (node (lf 872488965) (lf 3424597) (lf 7674737355146901635140) (lf 872488965)) (node (lf 53328528777241) (lf 1035945571099918422) (lf 53328528777241) (lf 53328528777241)) (node (lf 13624713411) (lf 1080969475765305396) (lf 13624713411) (lf 13624713411)) (node (lf 1004422578034032798) (lf 972885280778911752) (lf 1004422578034032798) (lf 1004422578034032798))) (node (node (lf 1187979) (lf 702645113813434392) (lf 1187979) (lf 1187979)) (node (lf 10847144912193109417990) (lf 7895981166252251250712) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 42336231399437) (lf 963870382929657910) (lf 42336231399437) (lf 42336231399437)) (node (lf 9076870067985174806694) (lf 8191102043237306908684) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 86321931657349) (lf 819749699509993516) (lf 86321931657349) (lf 86321931657349)) (node (lf 11879702695) (lf 6641602571436743295004) (lf 11879702695) (lf 11879702695)) (node (lf 1008921229322190992) (lf 1080983771027292236) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 958517) (lf 7453277320681902964756) (lf 958517) (lf 958517))) (node (node (lf 1269787) (lf 131953610285110) (lf 1269787) (lf 1269787)) (node (lf 135802505322663) (lf 7896026213243641315372) (lf 135802505322663) (lf 135802505322663)) (node (lf 136903762043093) (lf 936836691275677728) (lf 136903762043093) (lf 136903762043093)) (node (lf 3277083) (lf 7674755346455666966554) (lf 3277083) (lf 3277083)))) (node (node (node (lf 73735) (lf 3375457) (lf 8781587036667273412678) (lf 73735)) (node (lf 123705863938201) (lf 1117012563415990362) (lf 123705863938201) (lf 123705863938201)) (node (lf 117111747289221) (lf 9150539922645040398388) (lf 117111747289221) (lf 117111747289221)) (node (lf 123709890896033) (lf 118756383457288) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 1140957193) (lf 954846689523597323) (lf 1140957193) (lf 1140957193)) (node (lf 96768164659336) (lf 7084369463003828371480) (lf 96768164659336) (lf 96768164659336)) (node (lf 130305886871693) (lf 1116992771199942710) (lf 130305886871693) (lf 130305886871693)) (node (lf 7315742765) (lf 972886380558991372) (lf 7315742765) (lf 7315742765))) (node (node (lf 1237015) (lf 1116987273641295883) (lf 1237015) (lf 1237015)) (node (lf 12953460911) (lf 8486313007608072929308) (lf 12953460911) (lf 12953460911)) (node (lf 14430134467) (lf 981901274113589332) (lf 14430134467) (lf 14430134467)) (node (lf 16577781943) (lf 118757188763668) (lf 16577781943) (lf 16577781943))) (node (node (lf 15944730714125) (lf 1035933476472012864) (lf 15944730714125) (lf 15944730714125)) (node (lf 8120606745) (lf 7822338316140471222316) (lf 8120606745) (lf 8120606745)) (node (lf 50033349713947) (lf 6124985639985762959368) (lf 50033349713947) (lf 50033349713947)) (node (lf 3211559) (lf 999917875270238240) (lf 3211559) (lf 3211559)))) (node (node (node (lf 352267) (lf 3309935) (lf 1071971067906293840) (lf 352267)) (node (lf 2885984291) (lf 131956831207435) (lf 2885984291) (lf 2885984291)) (node (lf 1035945575865442438) (lf 1035926877456089140) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 15906660549) (lf 8191020978444014092300) (lf 15906660549) (lf 15906660549))) (node (node (lf 11879587985) (lf 774704900767711243) (lf 11879587985) (lf 11879587985)) (node (lf 26941055131661) (lf 9150449835259330035736) (lf 26941055131661) (lf 26941055131661)) (node (lf 5436465223) (lf 9150539929242110165056) (lf 5436465223) (lf 5436465223)) (node (lf 132507192058063) (lf 7305586274501646270484) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 118209782210711) (lf 963869285632622644) (lf 118209782210711) (lf 118209782210711)) (node (lf 12282405043) (lf 9150503880653881835548) (lf 12282405043) (lf 12282405043)) (node (lf 990910679573217428) (lf 8486511197877514797142) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 7449862207) (lf 972881983183503382) (lf 7449862207) (lf 7449862207))) (node (node (lf 121506572181645) (lf 981896874993221643) (lf 121506572181645) (lf 121506572181645)) (node (lf 4094074909) (lf 1080981569856520236) (lf 4094074909) (lf 4094074909)) (node (lf 15101305051) (lf 8781325793804024987656) (lf 15101305051) (lf 15101305051)) (node (lf 3309873) (lf 7674737338654227218470) (lf 3309873) (lf 3309873)))))) (node (node (node (node (node (lf 155653) (lf 3227961) (lf 8191291208715307974694) (lf 155653)) (node (lf 990879889489035404) (lf 112157300195339) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 12953575607) (lf 9150566939844758159404) (lf 12953575607) (lf 12953575607)) (node (lf 15101305037) (lf 7674566185375712411656) (lf 15101305037) (lf 15101305037))) (node (node (lf 1663115) (lf 3424627) (lf 1663115) (lf 1663115)) (node (lf 11476967587) (lf 16106995723) (lf 11476967587) (lf 11476967587)) (node (lf 7047094343) (lf 1117024661063794740) (lf 7047094343) (lf 7047094343)) (node (lf 15839543460) (lf 7305586270103599759372) (lf 15839543460) (lf 15839543460))) (node (node (lf 1543675923) (lf 819740903148535836) (lf 1543675923) (lf 1543675923)) (node (lf 90673421238057828838834188) (lf 8486421091800106762264) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 7449731147) (lf 1080981571198697536) (lf 7449731147) (lf 7449731147)) (node (lf 1080995317645164718) (lf 6272586620770541846548) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 7896026205551422750854) (lf 1008905281906409524) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12282388643) (lf 9150539909450900865052) (lf 12282388643) (lf 12282388643)) (node (lf 47834326425623) (lf 9150621006130030886998) (lf 47834326425623) (lf 47834326425623)) (node (lf 3187075) (lf 7453367393773962166294) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1204359) (lf 3490121) (lf 972886382974910512) (lf 1204359)) (node (lf 10671579287) (lf 131955623100427) (lf 10671579287) (lf 10671579287)) (node (lf 11806208975238779502624) (lf 8486322028001467220020) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 123710025195727) (lf 7674611221371986198536) (lf 123710025195727) (lf 123710025195727))) (node (node (lf 7527046286980976582794) (lf 3473789) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1417381) (lf 7895909108658213191704) (lf 1417381) (lf 1417381)) (node (lf 120410416455883) (lf 1080976072969388086) (lf 120410416455883) (lf 120410416455883)) (node (lf 131407143526567) (lf 7305631306099873546252) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 46731190542357) (lf 1035913683047514123) (lf 46731190542357) (lf 46731190542357)) (node (lf 3288719399) (lf 981868288764755992) (lf 3288719399) (lf 3288719399)) (node (lf 6510223437) (lf 1117024661869101120) (lf 6510223437) (lf 6510223437)) (node (lf 679987) (lf 7231862348601457147924) (lf 679987) (lf 679987))) (node (node (lf 119307280507017) (lf 963870384875814966) (lf 119307280507017) (lf 119307280507017)) (node (lf 12148048020) (lf 7822230229749414133804) (lf 12148048020) (lf 12148048020)) (node (lf 135804653068487) (lf 9150621011627589025888) (lf 135804653068487) (lf 135804653068487)) (node (lf 3293455) (lf 6493974574551758274586) (lf 3293455) (lf 3293455)))) (node (node (node (lf 2483134469) (lf 3408215) (lf 909834883848290372) (lf 2483134469)) (node (lf 87046200935750735069642768) (lf 1117010364392734806) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 15235342531) (lf 8265060178308352278580) (lf 15235342531) (lf 15235342531)) (node (lf 1585320401457250336) (lf 972886380290555912) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 1302667) (lf 810731499300257803) (lf 1302667) (lf 1302667)) (node (lf 12282355879) (lf 6715425574329711493144) (lf 12282355879) (lf 12282355879)) (node (lf 12248998395249496195084) (lf 981884781439172662) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 59930565173323) (lf 8191120057635816423436) (lf 59930565173323) (lf 59930565173323))) (node (node (lf 117110136316053) (lf 918828891312324652) (lf 117110136316053) (lf 117110136316053)) (node (lf 16040452267) (lf 8486276978811053899804) (lf 16040452267) (lf 16040452267)) (node (lf 1728595) (lf 1080990368097157196) (lf 1728595) (lf 1728595)) (node (lf 8121147447) (lf 8191237155624174780436) (lf 8121147447) (lf 8121147447))) (node (node (lf 120407194837147) (lf 918839886428602432) (lf 120407194837147) (lf 120407194837147)) (node (lf 1107986125593821334) (lf 1080963977670213676) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 136904298930389) (lf 5460866824533992112136) (lf 136904298930389) (lf 136904298930389)) (node (lf 3440925) (lf 972874287273082912) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1237127) (lf 3539297) (lf 1071965570348154950) (lf 1237127)) (node (lf 123705863905425) (lf 123152416636939) (lf 123705863905425) (lf 123705863905425)) (node (lf 6912794691) (lf 1080981570393391156) (lf 6912794691) (lf 6912794691)) (node (lf 1013431976446263456) (lf 5903624713299868942348) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 5435957257) (lf 1008889888475185176) (lf 5435957257) (lf 5435957257)) (node (lf 11812503688) (lf 8264961083723387158552) (lf 11812503688) (lf 11812503688)) (node (lf 130306155323533) (lf 8265060184905422045248) (lf 130306155323533) (lf 130306155323533)) (node (lf 1941709) (lf 909804097522712588) (lf 1941709) (lf 1941709))) (node (node (lf 84023517546408279848181766) (lf 864790093561856052) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 16174686381) (lf 8043600157037493141532) (lf 16174686381) (lf 16174686381)) (node (lf 1531287650685304900) (lf 1080987070099095636) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 1693419988264583272) (lf 7674566193072293806102) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 10478020867438799962132) (lf 105562445267008) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 12819194011) (lf 918828889097732140) (lf 12819194011) (lf 12819194011)) (node (lf 12765570287405265141786) (lf 972858892499451912) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3162411) (lf 972874287541518372) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 286731) (lf 3277119) (lf 118758396723238) (lf 286731)) (node (lf 4228128799) (lf 131955086163979) (lf 4228128799) (lf 4228128799)) (node (lf 106115691372703) (lf 9150593961442522431532) (lf 106115691372703) (lf 106115691372703)) (node (lf 14832738461) (lf 7305649318299359805448) (lf 14832738461) (lf 14832738461))) (node (node (lf 80999653353768227677749252) (lf 3408249) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12013854883) (lf 136347495776267) (lf 12013854883) (lf 12013854883)) (node (lf 5436383241) (lf 8043645207327418089526) (lf 5436383241) (lf 5436383241)) (node (lf 1892455) (lf 6125012663782550487052) (lf 1892455) (lf 1892455))) (node (node (lf 10403094675) (lf 864776899690758172) (lf 10403094675) (lf 10403094675)) (node (lf 130304007577771) (lf 7896161310237346398232) (lf 130304007577771) (lf 130304007577771)) (node (lf 14027448523) (lf 981890278997311552) (lf 14027448523) (lf 14027448523)) (node (lf 132507057660081) (lf 7674539170375017906196) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1677910037) (lf 98965107064884) (lf 1677910037) (lf 1677910037)) (node (lf 1482805) (lf 8486484144393913319452) (lf 1482805) (lf 1482805)) (node (lf 12618104419007622332438) (lf 8486511200076538052698) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3318163) (lf 7674737329858134196246) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1335435) (lf 3375437) (lf 7674737351848366751806) (lf 1335435)) (node (lf 14966579351) (lf 1117009265149542484) (lf 14966579351) (lf 14966579351)) (node (lf 12953567392) (lf 7527136372163099492404) (lf 12953567392) (lf 12953567392)) (node (lf 122610245099727) (lf 7674701293364533772296) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 647185) (lf 3383707) (lf 647185) (lf 647185)) (node (lf 12148121765) (lf 1080949682676662296) (lf 12148121765) (lf 12148121765)) (node (lf 927853687049044106) (lf 8265096208204882935862) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 131407143297191) (lf 8191075021639542636556) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 83418980732527781374738436) (lf 131951865454620) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 4228243499) (lf 1080987066072563736) (lf 4228243499) (lf 4228243499)) (node (lf 132505178595533) (lf 1080980472492359756) (lf 132505178595533) (lf 132505178595533)) (node (lf 2023603) (lf 7674593213570546450452) (lf 2023603) (lf 2023603))) (node (node (lf 119307817394313) (lf 1008906381149601846) (lf 119307817394313) (lf 119307817394313)) (node (lf 4228309015) (lf 8486313016404165951532) (lf 4228309015) (lf 4228309015)) (node (lf 9076798002144061571270) (lf 131956831240294) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3211543) (lf 7674566195271317061658) (lf 3211543) (lf 3211543)))) (node (node (node (lf 13221568645) (lf 3391835) (lf 118760409989188) (lf 13221568645)) (node (lf 106113677910173) (lf 1035947767908483083) (lf 106113677910173) (lf 106113677910173)) (node (lf 1613893) (lf 9150503893848021368884) (lf 1613893) (lf 1613893)) (node (lf 123710025212113) (lf 7674755336560062316552) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 1433735) (lf 819738704393715736) (lf 1433735) (lf 1433735)) (node (lf 127005875298467) (lf 7896017195049270280216) (lf 127005875298467) (lf 127005875298467)) (node (lf 114912724082885) (lf 1008906379203444790) (lf 114912724082885) (lf 114912724082885)) (node (lf 13355938164705535475786) (lf 972874285930905612) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 117110136283269) (lf 1008900883859898412) (lf 117110136283269) (lf 117110136283269)) (node (lf 1450033) (lf 6715425576528734748700) (lf 1450033) (lf 1450033)) (node (lf 5704933395) (lf 1117024662674407500) (lf 5704933395) (lf 5704933395)) (node (lf 7986798679) (lf 891794097059708948) (lf 7986798679) (lf 7986798679))) (node (node (lf 10671579283) (lf 963875879145439243) (lf 10671579283) (lf 10671579283)) (node (lf 3691421721) (lf 7896071249239915102252) (lf 3691421721) (lf 3691421721)) (node (lf 1117015867454570708) (lf 7453115184498247565320) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3178785) (lf 972886381901168672) (lf 3178785) (lf 3178785)))) (node (node (node (lf 9739988966106397196292) (lf 3359083) (lf 8781587038866296668234) (lf 9739988966106397196292)) (node (lf 8264866511433774596240) (lf 1117015860944044039) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 98531217821735768159698950) (lf 981883681927544884) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7181459523) (lf 6493920523659648335884) (lf 7181459523) (lf 7181459523))) (node (node (lf 9731940489) (lf 1035911484024225803) (lf 9731940489) (lf 9731940489)) (node (lf 10994736874783047434250) (lf 9150404799263056248856) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 8117504253868195217548) (lf 9150503900445091135552) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7449960551) (lf 936825695286984716) (lf 7449960551) (lf 7449960551))) (node (node (lf 118207768879251) (lf 918833285130780683) (lf 118207768879251) (lf 118207768879251)) (node (lf 12953460881) (lf 7896071240443822080028) (lf 12953460881) (lf 12953460881)) (node (lf 119311307530437) (lf 131955623280724) (lf 119311307530437) (lf 119311307530437)) (node (lf 2040024) (lf 8191093041535610290198) (lf 2040024) (lf 2040024))) (node (node (lf 88521223397525) (lf 131954281373760) (lf 88521223397525) (lf 88521223397525)) (node (lf 12752076954) (lf 8265096202707324796972) (lf 12752076954) (lf 12752076954)) (node (lf 122610245001371) (lf 7010438362724686807048) (lf 122610245001371) (lf 122610245001371)) (node (lf 3375405) (lf 8191291207615796346916) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 548899) (lf 3547567) (lf 792726999885283370) (lf 548899)) (node (lf 6375596059) (lf 963886874261880843) (lf 6375596059) (lf 6375596059)) (node (lf 1581121) (lf 1116987273641803820) (lf 1581121) (lf 1581121)) (node (lf 6510338139) (lf 7305658325498614562824) (lf 6510338139) (lf 6510338139))) (node (node (lf 112711552868493) (lf 3506553) (lf 112711552868493) (lf 112711552868493)) (node (lf 8338730055520019054755) (lf 136355548954635) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1477237857080344584) (lf 1080969475899523126) (lf 1477237857080344584) (lf 1477237857080344584)) (node (lf 61029942616103) (lf 7305604284502109274124) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 12013723795) (lf 963856091224653852) (lf 12013723795) (lf 12013723795)) (node (lf 130303739076749) (lf 1080980469002698776) (lf 130303739076749) (lf 130303739076749)) (node (lf 13893198023) (lf 1008911876761583680) (lf 13893198023) (lf 13893198023)) (node (lf 1085498367919390896) (lf 6272613642368306118676) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 18143619751945) (lf 131953476067380) (lf 18143619751945) (lf 18143619751945)) (node (lf 4094074917) (lf 1080990364875931676) (lf 4094074917) (lf 4094074917)) (node (lf 122610110881991) (lf 1035947768177016922) (lf 122610110881991) (lf 122610110881991)) (node (lf 3260681) (lf 7674755344256643710998) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1597603) (lf 3490125) (lf 936853183077679166) (lf 1597603)) (node (lf 53328528793629) (lf 1008923973335646294) (lf 53328528793629) (lf 53328528793629)) (node (lf 5033746499) (lf 8265006135112823734324) (lf 5033746499) (lf 5033746499)) (node (lf 1008928926708973726) (lf 7305793433487435923464) (lf 1008928926708973726) (lf 1008928926708973726))) (node (node (lf 647199) (lf 3539327) (lf 647199) (lf 647199)) (node (lf 10846928735012479320070) (lf 7084324427007554584600) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1679437) (lf 9150539923744552026166) (lf 1679437) (lf 1679437)) (node (lf 1071983720075411622) (lf 7305658327697637818380) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 99516339626131) (lf 810742494416699403) (lf 99516339626131) (lf 99516339626131)) (node (lf 7449600047) (lf 131951596748824) (lf 7449600047) (lf 7449600047)) (node (lf 132505178579089) (lf 9150548943038434689100) (lf 132505178579089) (lf 132505178579089)) (node (lf 135255098540210) (lf 7674611227969055965204) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 972861642219094152) (lf 100062672109579) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 105015642841239) (lf 7084369473998944649260) (lf 105015642841239) (lf 105015642841239)) (node (lf 9076798002144061472918) (lf 720652914045222924) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3326231) (lf 7674701303260138422298) (lf 3326231) (lf 3326231)))) (node (node (node (lf 11074183301) (lf 3539291) (lf 972891882009526342) (lf 11074183301)) (node (lf 123708011454623) (lf 131956026171482) (lf 123708011454623) (lf 123708011454623)) (node (lf 13758931139) (lf 8486457135990288580660) (lf 13758931139) (lf 13758931139)) (node (lf 123710025113761) (lf 936823496263729160) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 1695919) (lf 864774700667502616) (lf 1695919) (lf 1695919)) (node (lf 11208532105) (lf 810731502924365848) (lf 11208532105) (lf 11208532105)) (node (lf 130305886871749) (lf 1080990366620762166) (lf 130305886871749) (lf 130305886871749)) (node (lf 13355938164155175485482) (lf 972885281047347212) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 7822230218758660702340) (lf 131952939163692) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1369129474381430800) (lf 7896017197248293535772) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 14295916739) (lf 9150548947436481200212) (lf 14295916739) (lf 14295916739)) (node (lf 16712130775) (lf 8191291198819703324692) (lf 16712130775) (lf 16712130775))) (node (node (lf 1286173) (lf 1008911876090232839) (lf 1286173) (lf 1286173)) (node (lf 8120623129) (lf 864785693569187884) (lf 8120623129) (lf 8120623129)) (node (lf 1117015867454554264) (lf 5534689829625983565832) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3293473) (lf 972891879459389472) (lf 3293473) (lf 3293473)))) (node (node (node (lf 1138699) (lf 3506539) (lf 1071975472529522768) (lf 1138699)) (node (lf 8265006124671490523280) (lf 126450951569419) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 963883583311200390) (lf 1008905279691817012) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1859747) (lf 7453151215494289850380) (lf 1859747) (lf 1859747))) (node (node (lf 10805715081) (lf 1116976279532273688) (lf 10805715081) (lf 10805715081)) (node (lf 783720904639398026) (lf 8265006119719660945432) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 8707854109071898083468) (lf 8486457142587358347328) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7449927759) (lf 5903633724897170210836) (lf 7449927759) (lf 7449927759))) (node (node (lf 100615985488019) (lf 954862086377865268) (lf 100615985488019) (lf 100615985488019)) (node (lf 8855301943827497320592) (lf 864776897476165660) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 119311307415701) (lf 981902373625217110) (lf 119311307415701) (lf 119311307415701)) (node (lf 1941725) (lf 747680008495218710) (lf 1941725) (lf 1941725))) (node (node (lf 121506572230797) (lf 954875276826345483) (lf 121506572230797) (lf 121506572230797)) (node (lf 4362575917) (lf 9150539918246993887276) (lf 4362575917) (lf 4362575917)) (node (lf 999920078253801626) (lf 972859992011096072) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3211569) (lf 855775195645329446) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1204357) (lf 3293511) (lf 909820590197129258) (lf 1204357)) (node (lf 10805829787) (lf 1008922874092453972) (lf 10805829787) (lf 10805829787)) (node (lf 4362592289) (lf 7822239241346715402292) (lf 4362592289) (lf 4362592289)) (node (lf 6376054863) (lf 747672311913824264) (lf 6376054863) (lf 6376054863))) (node (node (lf 112711552966797) (lf 3375485) (lf 112711552966797) (lf 112711552966797)) (node (lf 99517413499043) (lf 6715317487938654404632) (lf 99517413499043) (lf 99517413499043)) (node (lf 99739700883462732043010058) (lf 8043699250522946633782) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 108203214782563847118798918) (lf 6125039685380314759180) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 7748434236364146507923) (lf 981870490002604060) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1062944631225090188) (lf 1080981568514342936) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16040714439) (lf 1080990367291850816) (lf 16040714439) (lf 16040714439)) (node (lf 958547) (lf 7453205263087864905748) (lf 958547) (lf 958547))) (node (node (lf 88520954929301) (lf 864791193073483830) (lf 88520954929301) (lf 88520954929301)) (node (lf 99517816152213) (lf 1117024659453181980) (lf 99517816152213) (lf 99517816152213)) (node (lf 119311441649815) (lf 1117012562409242714) (lf 119311441649815) (lf 119311441649815)) (node (lf 3162383) (lf 999917874599149590) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1409359877) (lf 3473749) (lf 972886384317087812) (lf 1409359877)) (node (lf 53328528777233) (lf 1035945568885194763) (lf 53328528777233) (lf 53328528777233)) (node (lf 14161584323) (lf 9150449850652492824628) (lf 14161584323) (lf 14161584323)) (node (lf 1843297) (lf 8191237149027105013768) (lf 1843297) (lf 1843297))) (node (node (lf 1187975) (lf 702645106632753163) (lf 1187975) (lf 1187975)) (node (lf 88859811120685952352403462) (lf 8043555118842196099096) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 59928820162629) (lf 1080981570527608886) (lf 59928820162629) (lf 59928820162629)) (node (lf 8121032807) (lf 7010528436916257636364) (lf 8121032807) (lf 8121032807))) (node (node (lf 99516339658901) (lf 864785690750451719) (lf 99516339658901) (lf 99516339658901)) (node (lf 12819243183) (lf 6715389547731715719196) (lf 12819243183) (lf 12819243183)) (node (lf 1080978823360118928) (lf 9150566957436944203852) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 2023543) (lf 7674638249566820237332) (lf 2023543) (lf 2023543))) (node (node (lf 10404098780955983101962) (lf 1116992772206690358) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 135801968320663) (lf 8043600165833586163756) (lf 135801968320663) (lf 135801968320663)) (node (lf 119311441764505) (lf 999887086058979360) (lf 119311441764505) (lf 119311441764505)) (node (lf 3293467) (lf 936833391868379162) (lf 3293467) (lf 3293467)))) (node (node (node (lf 188423) (lf 3408225) (lf 999917877820375110) (lf 188423)) (node (lf 106113677893777) (lf 1117012562409111563) (lf 106113677893777) (lf 106113677893777)) (node (lf 13758931077) (lf 8043744285419708792884) (lf 13758931077) (lf 13758931077)) (node (lf 123709622460577) (lf 999873891047030792) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 2214731789) (lf 963853892201398296) (lf 2214731789) (lf 2214731789)) (node (lf 11812520100) (lf 7527091320773662916632) (lf 11812520100) (lf 11812520100)) (node (lf 121510062301381) (lf 1117024661198012470) (lf 121510062301381) (lf 121510062301381)) (node (lf 7315497005) (lf 8191246158425383026700) (lf 7315497005) (lf 7315497005))) (node (node (lf 47832447000599) (lf 1116987274916986924) (lf 47832447000599) (lf 47832447000599)) (node (lf 16174686383) (lf 810733701947621404) (lf 16174686383) (lf 16174686383)) (node (lf 14430134419) (lf 1080983771564163156) (lf 14430134419) (lf 14430134419)) (node (lf 16577650871) (lf 1071975468502990868) (lf 16577650871) (lf 16577650871))) (node (node (lf 33537051025429) (lf 1035933474257109003) (lf 33537051025429) (lf 33537051025429)) (node (lf 8120705049) (lf 7896125292435443646508) (lf 8120705049) (lf 8120705049)) (node (lf 1558297154224275530) (lf 6272559592575707807752) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3227943) (lf 118757994070048) (lf 3227943) (lf 3227943)))) (node (node (node (lf 614411) (lf 3342703) (lf 122060287049822) (lf 614411)) (node (lf 2886000675) (lf 1117019160485757030) (lf 2886000675) (lf 2886000675)) (node (lf 8486466157489704943750) (lf 1080990366486544436) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15906660517) (lf 666609717644263436) (lf 15906660517) (lf 15906660517))) (node (node (lf 14027071633) (lf 774704907143184412) (lf 14027071633) (lf 14027071633)) (node (lf 24741897609229) (lf 7822338305145354944536) (lf 24741897609229) (lf 24741897609229)) (node (lf 6376005711) (lf 8043744292016778559552) (lf 6376005711) (lf 6376005711)) (node (lf 132507192058031) (lf 7674521155976508391444) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 6715326495144419672198) (lf 981883683873701940) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1482931) (lf 8043735265026314502172) (lf 1482931) (lf 1482931)) (node (lf 972894631594852500) (lf 1008923971389489238) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 210014640652382) (lf 8191210135125922136086) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 720662262378037388) (lf 981896878281670732) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 4094009373) (lf 9150548925446248644652) (lf 4094009373) (lf 4094009373)) (node (lf 14832853205) (lf 5903651732698609958920) (lf 14832853205) (lf 14832853205)) (node (lf 3391797) (lf 972886382303821862) (lf 3391797) (lf 3391797)))))) (node (node (node (node (node (lf 286725) (lf 3309881) (lf 936839988938145830) (lf 286725)) (node (lf 1302559) (lf 112159515033676) (lf 1302559) (lf 1302559)) (node (lf 12953575599) (lf 8486511174787770613804) (lf 12953575599) (lf 12953575599)) (node (lf 15101304989) (lf 972865489569316872) (lf 15101304989) (lf 15101304989))) (node (node (lf 1155085) (lf 3506547) (lf 1155085) (lf 1155085)) (node (lf 12013838499) (lf 16107266154) (lf 12013838499) (lf 12013838499)) (node (lf 5436399625) (lf 7527136373262611120182) (lf 5436399625) (lf 5436399625)) (node (lf 15168209060) (lf 7453160222693544607756) (lf 15168209060) (lf 15168209060))) (node (node (lf 1812111379) (lf 819740897712504843) (lf 1812111379) (lf 1812111379)) (node (lf 90673421238059478307602444) (lf 918817893981454360) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 6375989319) (lf 9150548936441364922432) (lf 6375989319) (lf 6375989319)) (node (lf 131407076245678) (lf 7010456383720266088468) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1253401) (lf 1035926879402246196) (lf 1253401) (lf 1253401)) (node (lf 12282388627) (lf 8043744272225569259548) (lf 12282388627) (lf 12282388627)) (node (lf 52232641372183) (lf 131955757498454) (lf 52232641372183) (lf 52232641372183)) (node (lf 3252619) (lf 7674728322658879438870) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1335431) (lf 3195211) (lf 891809490222497840) (lf 1335431)) (node (lf 12819095707) (lf 131955623551060) (lf 12819095707) (lf 12819095707)) (node (lf 106115691323553) (lf 819754095341912116) (lf 106115691323553) (lf 106115691323553)) (node (lf 123710025195679) (lf 765686710423339016) (lf 123710025195679) (lf 123710025195679))) (node (node (lf 7527046286980775231620) (lf 3506557) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1482917) (lf 8043483061248158040088) (lf 1482917) (lf 1482917)) (node (lf 120410282221763) (lf 9150503894947532996662) (lf 120410282221763) (lf 120410282221763)) (node (lf 127008828350631) (lf 7453205258689818394636) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 46732801155093) (lf 1035913685531148316) (lf 46732801155093) (lf 46732801155093)) (node (lf 4228259887) (lf 1080983767537631256) (lf 4228259887) (lf 4228259887)) (node (lf 53331750395921) (lf 8265096220299510841420) (lf 53331750395921) (lf 53331750395921)) (node (lf 13651122103079349665842) (lf 7453223277486374420500) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 88520954912905) (lf 981884783385329718) (lf 88520954912905) (lf 88520954912905)) (node (lf 1499191) (lf 7896017206044386557996) (lf 1499191) (lf 1499191)) (node (lf 122609976533143) (lf 131956428587104) (lf 122609976533143) (lf 122609976533143)) (node (lf 3326223) (lf 7010483408616565243930) (lf 3326223) (lf 3326223)))) (node (node (node (lf 9463472261) (lf 3424599) (lf 972891881875308612) (lf 9463472261)) (node (lf 87046201075363972919820304) (lf 1117010363385823243) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 14161633475) (lf 8486421107193269551156) (lf 14161633475) (lf 14161633475)) (node (lf 1585320401457250336) (lf 8191246156226359771144) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 1433739) (lf 810731505138958360) (lf 1433739) (lf 1433739)) (node (lf 15503581351) (lf 7084360455804573614104) (lf 15503581351) (lf 15503581351)) (node (lf 12249124497688531386380) (lf 1080983769550897206) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 59930564976683) (lf 765688909446594572) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 99516339626117) (lf 963864884028997643) (lf 99516339626117) (lf 99516339626117)) (node (lf 12819226791) (lf 774704904928591900) (lf 12819226791) (lf 12819226791)) (node (lf 5839167571) (lf 9150621000632472748108) (lf 5839167571) (lf 5839167571)) (node (lf 974951) (lf 7674737328758622568468) (lf 974951) (lf 974951))) (node (node (lf 10537361555) (lf 954868679756480523) (lf 10537361555) (lf 10537361555)) (node (lf 1107989974220062870) (lf 9150404810258172526636) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 123709622493337) (lf 5682227753418909384712) (lf 123709622493337) (lf 123709622493337)) (node (lf 3473693) (lf 972881983854592032) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1368199) (lf 3359079) (lf 972891882277961802) (lf 1368199)) (node (lf 123708011454617) (lf 131956428824672) (lf 123708011454617) (lf 123708011454617)) (node (lf 5839118407) (lf 9150548929844295155764) (lf 5839118407) (lf 5839118407)) (node (lf 1013430876934635680) (lf 6051198665889813790732) (lf 1013430876934635680) (lf 1013430876934635680))) (node (node (lf 3288604689) (lf 1008889885857349643) (lf 3288604689) (lf 3288604689)) (node (lf 1400875) (lf 8486322012608304431128) (lf 1400875) (lf 1400875)) (node (lf 121509793800333) (lf 8486421113790339317824) (lf 121509793800333) (lf 121509793800333)) (node (lf 1941677) (lf 8781559983183671934988) (lf 1941677) (lf 1941677))) (node (node (lf 84023517546408279781031942) (lf 864790088797028363) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 106114751766673) (lf 8486322014807327686684) (lf 106114751766673) (lf 106114751766673)) (node (lf 1531287650685304852) (lf 9150593983432754987092) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 2040054) (lf 972865490508840982) (lf 2040054) (lf 2040054))) (node (node (lf 10478020867438799962124) (lf 131954280759303) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 12013887643) (lf 1080976072298299436) (lf 12013887643) (lf 12013887643)) (node (lf 122610379350219) (lf 666607518621007880) (lf 122610379350219) (lf 122610379350219)) (node (lf 3195179) (lf 792723701350400036) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 548875) (lf 3309887) (lf 999890383721447462) (lf 548875)) (node (lf 6375612447) (lf 131955086680140) (lf 6375612447) (lf 6375612447)) (node (lf 12819292335) (lf 1080990365949673516) (lf 12819292335) (lf 12819292335)) (node (lf 8265136760400524181660) (lf 738665112659066888) (lf 8265136760400524181660) (lf 8265136760400524181660))) (node (node (lf 81000833945388945089052676) (lf 3424633) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 15235080355) (lf 136348770959466) (lf 15235080355) (lf 15235080355)) (node (lf 7046995977) (lf 8265006136212335362102) (lf 7046995977) (lf 7046995977)) (node (lf 61029942616163) (lf 6272586616372495335436) (lf 61029942616163) (lf 61029942616163))) (node (node (lf 12013707411) (lf 918820090991050763) (lf 12013707411) (lf 12013707411)) (node (lf 95119232770189) (lf 8043735262827291246616) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027448519) (lf 1080983770221985856) (lf 14027448519) (lf 14027448519)) (node (lf 132507124990160) (lf 972862191839690772) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 18143619768329) (lf 98965375500340) (lf 18143619768329) (lf 18143619768329)) (node (lf 4094074931) (lf 9150566931048665137180) (lf 4094074931) (lf 4094074931)) (node (lf 12618104422856248573974) (lf 1008926170412744794) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3514795) (lf 972886381230080022) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1597579) (lf 3391821) (lf 8191246185913173721150) (lf 1597579)) (node (lf 14966841503) (lf 981902375571374166) (lf 14966841503) (lf 14966841503)) (node (lf 106115624206496) (lf 7822284277342989189172) (lf 106115624206496) (lf 106115624206496)) (node (lf 122610245099679) (lf 8191210127429340741640) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 385035) (lf 3408255) (lf 385035) (lf 385035)) (node (lf 11611185285) (lf 9150287705672744402968) (lf 11611185285) (lf 11611185285)) (node (lf 981897982156300426) (lf 8486457137089800208438) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 135805189808295) (lf 7305649320498383061004) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 86321931657363) (lf 1116978478555529244) (lf 86321931657363) (lf 86321931657363)) (node (lf 7449468971) (lf 9150593950447406153752) (lf 7449468971) (lf 7449468971)) (node (lf 132506252353743) (lf 9150539935839179931724) (lf 132506252353743) (lf 132506252353743)) (node (lf 1859795) (lf 8191102047635353419796) (lf 1859795) (lf 1859795))) (node (node (lf 720660063086346376) (lf 1008906378532012043) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 3691307031) (lf 810742498040643628) (lf 3691307031) (lf 3691307031)) (node (lf 8191327264458147414166) (lf 1117019159479009382) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3227927) (lf 972865490777276442) (lf 3227927) (lf 3227927)))) (node (node (node (lf 10000375941) (lf 3440987) (lf 1071964470836527172) (lf 10000375941)) (node (lf 123705863954589) (lf 1035947770391609434) (lf 123705863954589) (lf 123705863954589)) (node (lf 5704884293) (lf 7896161325630509187124) (lf 5704884293) (lf 5704884293)) (node (lf 123710025212065) (lf 909801898499457032) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 1695879) (lf 864774695634010119) (lf 1695879) (lf 1695879)) (node (lf 127005875364007) (lf 8043591147639215128600) (lf 127005875364007) (lf 127005875364007)) (node (lf 121510062301387) (lf 1080987068085829686) (lf 121510062301387) (lf 121510062301387)) (node (lf 13355938164705535475754) (lf 792710507210866700) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 6641530511650192507012) (lf 1035922479140667403) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11215908654132681342992) (lf 7084360458003596869660) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 6107619411) (lf 8043744303011894837332) (lf 6107619411) (lf 6107619411)) (node (lf 7986798647) (lf 7674755343157132083220) (lf 7986798647) (lf 7986798647))) (node (node (lf 14698143899) (lf 981890280943468608) (lf 14698143899) (lf 14698143899)) (node (lf 8120623157) (lf 8043645201829859950636) (lf 8120623157) (lf 8120623157)) (node (lf 1008925627905638552) (lf 7674476113383164837896) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3211553) (lf 8191246169420499304480) (lf 3211553) (lf 3211553)))) (node (node (node (lf 10268778629) (lf 3391851) (lf 118760812642378) (lf 10268778629)) (node (lf 8265006124671624773784) (lf 1117015861950873696) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 118211393151171) (lf 1080983769416679476) (lf 118211393151171) (lf 118211393151171)) (node (lf 7181459491) (lf 7010429357724455305228) (lf 7181459491) (lf 7181459491))) (node (node (lf 10805715085) (lf 83569997447179) (lf 10805715085) (lf 10805715085)) (node (lf 11745468587) (lf 7527136356769936703512) (lf 11745468587) (lf 11745468587)) (node (lf 8707800064226900869260) (lf 7896161332227578953792) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 61030076833871) (lf 999917873928060940) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 100615985504407) (lf 918833289358835764) (lf 100615985504407) (lf 100615985504407)) (node (lf 16174817457) (lf 8043645193033766928412) (lf 16174817457) (lf 16174817457)) (node (lf 119311307530389) (lf 1117009263874359380) (lf 119311307530389) (lf 119311307530389)) (node (lf 958573) (lf 7305658333195195957270) (lf 958573) (lf 958573))) (node (node (lf 121506840682651) (lf 1116998269764829248) (lf 121506840682651) (lf 121506840682651)) (node (lf 11946770586) (lf 8486457131592242069548) (lf 11946770586) (lf 11946770586)) (node (lf 120410684874907) (lf 7231799291609604079624) (lf 120410684874907) (lf 120410684874907)) (node (lf 3457325) (lf 936838889426518052) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211591) (lf 972885283060613162) (lf 77978150488493595035746308)) (node (lf 4228112407) (lf 963886877818667092) (lf 4228112407) (lf 4228112407)) (node (lf 4362592317) (lf 1117024660526923820) (lf 4362592317) (lf 4362592317)) (node (lf 6510338135) (lf 7453232278088559411208) (lf 6510338135) (lf 6510338135))) (node (node (lf 95118293049477) (lf 3539321) (lf 95118293049477) (lf 95118293049477)) (node (lf 1351717) (lf 136355549110392) (lf 1351717) (lf 1351717)) (node (lf 1663051) (lf 9150449851752004452406) (lf 1663051) (lf 1663051)) (node (lf 57731273252903) (lf 7453178237092054122508) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 14161207443) (lf 963856087935844363) (lf 14161207443) (lf 14161207443)) (node (lf 792728653582860428) (lf 9150539907251877609496) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14966972619) (lf 1080987068756918336) (lf 14966972619) (lf 14966972619)) (node (lf 132507124760752) (lf 6493974571253223391252) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 2214797333) (lf 1116991672695062580) (lf 2214797333) (lf 2214797333)) (node (lf 4094074901) (lf 9150620974244193681436) (lf 4094074901) (lf 4094074901)) (node (lf 135804653084887) (lf 1080990369036681306) (lf 135804653084887) (lf 135804653084887)) (node (lf 3293449) (lf 972891878788300822) (lf 3293449) (lf 3293449)))) (node (node (node (lf 7158066364012550996100) (lf 3375445) (lf 999903577860980798) (lf 7158066364012550996100)) (node (lf 18143888220177) (lf 1008923970718318603) (lf 18143888220177) (lf 18143888220177)) (node (lf 6644392003) (lf 8486367063997741006900) (lf 6644392003) (lf 6644392003)) (node (lf 1008928926708908190) (lf 7453367386077380771848) (lf 1008928926708908190) (lf 1008928926708908190))) (node (node (lf 647215) (lf 98965106622475) (lf 647215) (lf 647215)) (node (lf 10847144907794593103878) (lf 7527046284777389129752) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 44535388921925) (lf 8043744286519220420662) (lf 44535388921925) (lf 44535388921925)) (node (lf 1108012517094375590) (lf 7453232280287582666764) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 117108525670547) (lf 810742500255236140) (lf 117108525670547) (lf 117108525670547)) (node (lf 91277957943850287122169894) (lf 1116976278525526040) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 132506252353681) (lf 8486484170782192386124) (lf 132506252353681) (lf 132506252353681)) (node (lf 991349) (lf 8191120062033862934548) (lf 991349) (lf 991349))) (node (node (lf 972865490711134344) (lf 131953610252342) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 100617327796375) (lf 7527091331768779194412) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076798001593970114710) (lf 936825696159399948) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3195163) (lf 972885281986871322) (lf 3195163) (lf 3195163)))) (node (node (node (lf 13221666949) (lf 3318163) (lf 8191291226307494019142) (lf 13221666949)) (node (lf 88521223381137) (lf 131956025802763) (lf 88521223381137) (lf 88521223381137)) (node (lf 14295802051) (lf 954862084163272756) (lf 14295802051) (lf 14295802051)) (node (lf 123709890961617) (lf 8781587002582412951560) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 7600842271574581133446) (lf 918817891967762443) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11879637129) (lf 1080962876816392216) (lf 11879637129) (lf 11879637129)) (node (lf 112713566560397) (lf 9150620988537844842550) (lf 112713566560397) (lf 112713566560397)) (node (lf 1941613) (lf 7453376395475658784780) (lf 1941613) (lf 1941613))) (node (node (lf 7822230220957683957892) (lf 131952938418187) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1369129474381414416) (lf 8043591149838238384156) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 14295916691) (lf 8265123246295321624660) (lf 14295916691) (lf 14295916691)) (node (lf 16712130743) (lf 936830093333495828) (lf 16712130743) (lf 16712130743))) (node (node (lf 18143888236565) (lf 1008911878707740736) (lf 18143888236565) (lf 18143888236565)) (node (lf 4362510361) (lf 1080969475228434476) (lf 4362510361) (lf 4362510361)) (node (lf 1794139) (lf 5682263782215928414216) (lf 1794139) (lf 1794139)) (node (lf 3195173) (lf 8191291205416773091360) (lf 3195173) (lf 3195173)))) (node (node (node (lf 106507) (lf 3539307) (lf 999913473465630800) (lf 106507)) (node (lf 1335331) (lf 126453166194790) (lf 1335331) (lf 1335331)) (node (lf 1035941177349128326) (lf 1080987067951611956) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15504007363) (lf 7674512144379207122956) (lf 15504007363) (lf 15504007363))) (node (node (lf 11879456905) (lf 1116976278524854283) (lf 11879456905) (lf 11879456905)) (node (lf 1417261) (lf 8486367048604578218008) (lf 1417261) (lf 1417261)) (node (lf 1695823) (lf 954868681233039424) (lf 1695823) (lf 1695823)) (node (lf 7449927727) (lf 6272568606372032331796) (lf 7449927727) (lf 7449927727))) (node (node (lf 118208171532435) (lf 963869285364187188) (lf 118208171532435) (lf 118208171532435)) (node (lf 1466419) (lf 9150449837458353291292) (lf 1466419) (lf 1466419)) (node (lf 121510330671253) (lf 1080983771698380886) (lf 121510330671253) (lf 121510330671253)) (node (lf 1933532) (lf 8781397859094644441110) (lf 1933532) (lf 1933532))) (node (node (lf 88521223348365) (lf 963882476215304203) (lf 88521223348365) (lf 88521223348365)) (node (lf 4362575901) (lf 8043744281021662281772) (lf 4362575901) (lf 4362575901)) (node (lf 990912328639266970) (lf 8191029983444245594120) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3244337) (lf 8781505954281794551846) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1335429) (lf 3342663) (lf 8191291210914331230250) (lf 1335429)) (node (lf 10805829783) (lf 1035944471588290644) (lf 10805829783) (lf 10805829783)) (node (lf 35738356162593) (lf 7896026217641687826484) (lf 35738356162593) (lf 35738356162593)) (node (lf 6376054815) (lf 8781397851398063046664) (lf 6376054815) (lf 6376054815))) (node (node (lf 6346382602072256233604) (lf 3391869) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11611185315) (lf 7084252369413516525592) (lf 11611185315) (lf 11611185315)) (node (lf 99740291179273090748661770) (lf 8265060179407863906358) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 108203214782563847118798886) (lf 6272613637970259607564) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1220629) (lf 1008892084880637963) (lf 1220629) (lf 1220629)) (node (lf 1062946280693858444) (lf 9150548914451132366872) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 16040845519) (lf 9150620994035402981440) (lf 16040845519) (lf 16040845519)) (node (lf 974931) (lf 7674566191972782178324) (lf 974931) (lf 974931))) (node (node (lf 119307280507029) (lf 864791188308672523) (lf 119307280507029) (lf 119307280507029)) (node (lf 12148162724) (lf 6715425585324827770924) (lf 12148162724) (lf 12148162724)) (node (lf 135804250415255) (lf 1117024663613931610) (lf 135804250415255) (lf 135804250415255)) (node (lf 3211535) (lf 118757322981398) (lf 3211535) (lf 3211535)))) (node (node (node (lf 2483101701) (lf 3490133) (lf 8191246189211708604484) (lf 2483101701)) (node (lf 53330676293661) (lf 117654858416139) (lf 53330676293661) (lf 53330676293661)) (node (lf 15235326147) (lf 7822338320538517733428) (lf 15235326147) (lf 15235326147)) (node (lf 53332689952801) (lf 882780300735184904) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 1302673) (lf 702645114081869848) (lf 1302673) (lf 1302673)) (node (lf 11745419427) (lf 8486276976612030644248) (lf 11745419427) (lf 11745419427)) (node (lf 44535388872717) (lf 9150548930943806783542) (lf 44535388872717) (lf 44535388872717)) (node (lf 197920146923622) (lf 7453250294686092181516) (lf 197920146923622) (lf 197920146923622))) (node (node (lf 117108525703317) (lf 864785690750451723) (lf 117108525703317) (lf 117108525703317)) (node (lf 16040468655) (lf 7084324429206577840156) (lf 16040468655) (lf 16040468655)) (node (lf 8855446076609906966672) (lf 1008918473831350348) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 991351) (lf 7305793440084505690132) (lf 991351) (lf 991351))) (node (node (lf 85232590831888008332066826) (lf 1116992771199516683) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 855784546461073558) (lf 8264961094718503436332) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 136904298930391) (lf 87968782811168) (lf 136904298930391) (lf 136904298930391)) (node (lf 3326235) (lf 8781587012478017601562) (lf 3326235) (lf 3326235)))) (node (node (node (lf 319495) (lf 3440993) (lf 118760544206918) (lf 319495)) (node (lf 123705863938193) (lf 1117012563684425818) (lf 123705863938193) (lf 123705863938193)) (node (lf 14295801989) (lf 8265105214304626065460) (lf 14295801989) (lf 14295801989)) (node (lf 1013431976714764496) (lf 1071931485487693832) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 5435957261) (lf 963853888912556043) (lf 5435957261) (lf 5435957261)) (node (lf 96768164659336) (lf 7822239225953552613400) (lf 96768164659336) (lf 96768164659336)) (node (lf 130306155323589) (lf 7822338327135587500096) (lf 130306155323589) (lf 130306155323589)) (node (lf 1974509) (lf 7674755338759085572108) (lf 1974509) (lf 1974509))) (node (node (lf 84022336846697872777953286) (lf 819754097288069172) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 132504104607919) (lf 1080962877084827676) (lf 132504104607919) (lf 132504104607919)) (node (lf 14698569923) (lf 9150566961834990714964) (lf 14698569923) (lf 14698569923)) (node (lf 1117028512710705334) (lf 6125039690877872898070) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 18143888187405) (lf 1035933476740448320) (lf 18143888187405) (lf 18143888187405)) (node (lf 1405189058732671000) (lf 8043699245025388494892) (lf 1405189058732671000) (lf 1405189058732671000)) (node (lf 1558297154224275482) (lf 7231790284410349322248) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3260711) (lf 8191102056431446442020) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1155211) (lf 3482023) (lf 1071978764487688286) (lf 1155211)) (node (lf 3422871587) (lf 1117019159478976523) (lf 3422871587) (lf 3422871587)) (node (lf 5436399685) (lf 9150620987438333214772) (lf 5436399685) (lf 5436399685)) (node (lf 15235326117) (lf 8781316788803793485836) (lf 15235326117) (lf 15235326117))) (node (node (lf 14027202705) (lf 810733703893778460) (lf 14027202705) (lf 14027202705)) (node (lf 33538124898317) (lf 7896125281440327368728) (lf 33538124898317) (lf 33538124898317)) (node (lf 7449747535) (lf 8265105220901695832128) (lf 7449747535) (lf 7449747535)) (node (lf 131957436235982) (lf 972859992816402452) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 7895918115861830975622) (lf 981883680853491723) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12148170915) (lf 8486457122796149047324) (lf 12148170915) (lf 12148170915)) (node (lf 990909030104334484) (lf 1080987070233313366) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 210014640652350) (lf 855766399552307222) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 990879889489084564) (lf 1008918473160097803) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1564735) (lf 8265123224305089069100) (lf 1564735) (lf 1564735)) (node (lf 14832853197) (lf 693629116385280008) (lf 14832853197) (lf 14832853197)) (node (lf 3424565) (lf 8191246172719034187814) (lf 3424565) (lf 3424565)))))) (node (node (node (node (node (lf 548869) (lf 3162431) (lf 8781587019075087368230) (lf 548869)) (node (lf 2214846491) (lf 131955086163975) (lf 2214846491) (lf 2214846491)) (node (lf 12953575583) (lf 1008900881645305900) (lf 12953575583) (lf 12953575583)) (node (lf 14832804045) (lf 8191075019440519381000) (lf 14832804045) (lf 14832804045))) (node (node (lf 42334217707533) (lf 3252619) (lf 42334217707533) (lf 42334217707533)) (node (lf 15235063971) (lf 136347495776263) (lf 15235063971) (lf 15235063971)) (node (lf 7047012361) (lf 7822284278442500816950) (lf 7047012361) (lf 7047012361)) (node (lf 129757540286628) (lf 7674521151578461880332) (lf 129757540286628) (lf 129757540286628))) (node (node (lf 1812127763) (lf 864776899422322716) (lf 1812127763) (lf 1812127763)) (node (lf 97318390292645) (lf 1080976070956122136) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449731143) (lf 8265123235300205346880) (lf 7449731143) (lf 7449731143)) (node (lf 132507192107185) (lf 7305604288900155785236) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 18143619768341) (lf 1035926877187244043) (lf 18143619768341) (lf 18143619768341)) (node (lf 1466531) (lf 1080981568782778396) (lf 1466531) (lf 1466531)) (node (lf 12618104422856248672326) (lf 1117010363385987158) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3260675) (lf 972885281718435862) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1597575) (lf 3293515) (lf 8781541988576371720240) (lf 1597575)) (node (lf 14966579355) (lf 1117009264881107028) (lf 14966579355) (lf 14966579355)) (node (lf 106115624206496) (lf 1080963978207084596) (lf 106115624206496) (lf 106115624206496)) (node (lf 123710025162959) (lf 7305703361494888349704) (lf 123710025162959) (lf 123710025162959))) (node (node (lf 253969) (lf 3539325) (lf 253969) (lf 253969)) (node (lf 1351813) (lf 8486204919017992585240) (lf 1351813) (lf 1351813)) (node (lf 120410416439491) (lf 7896161326730020814902) (lf 120410416439491) (lf 120410416439491)) (node (lf 135805726941383) (lf 7674566187574735667212) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 46732801187861) (lf 85769020735499) (lf 46732801187861) (lf 46732801187861)) (node (lf 7449485359) (lf 9150566928849641881624) (lf 7449485359) (lf 7449485359)) (node (lf 6510223377) (lf 8486457149184428113996) (lf 6510223377) (lf 6510223377)) (node (lf 2023651) (lf 7674584206371291693076) (lf 2023651) (lf 2023651))) (node (node (lf 119307817394325) (lf 981884780365135883) (lf 119307817394325) (lf 119307817394325)) (node (lf 4228309043) (lf 8043591158634331406380) (lf 4228309043) (lf 4228309043)) (node (lf 135804653068439) (lf 1117015860944126048) (lf 135804653068439) (lf 135804653068439)) (node (lf 3178773) (lf 7305631313796454940698) (lf 3178773) (lf 3178773)))) (node (node (node (lf 10000343173) (lf 3490135) (lf 8191291225207982391364) (lf 10000343173)) (node (lf 87046201075363972919787536) (lf 1008926169741606923) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 15235375299) (lf 918833287144243252) (lf 15235375299) (lf 15235375299)) (node (lf 193520556703776) (lf 891787499989942280) (lf 193520556703776) (lf 193520556703776))) (node (node (lf 1695883) (lf 819738704125280280) (lf 1695883) (lf 1695883)) (node (lf 15503646887) (lf 7527082313574408159256) (lf 15503646887) (lf 15503646887)) (node (lf 12249124496039062568972) (lf 9150566945342316298294) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 61030076801099) (lf 8781415867995595816972) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 117108525670533) (lf 963864887586111532) (lf 117108525670533) (lf 117108525670533)) (node (lf 16040452263) (lf 1080958479038251036) (lf 16040452263) (lf 16040452263)) (node (lf 6107603027) (lf 131955086409804) (lf 6107603027) (lf 6107603027)) (node (lf 974935) (lf 972886381095862292) (lf 974935) (lf 974935))) (node (node (lf 120407060603027) (lf 954868683447631936) (lf 120407060603027) (lf 120407060603027)) (node (lf 9076653868811560468630) (lf 7527136367765052981292) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 136903762026649) (lf 5903588682303826657288) (lf 136903762026649) (lf 136903762026649)) (node (lf 3490077) (lf 7305793446681575456800) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1630343) (lf 3457383) (lf 8191291228506517274698) (lf 1630343)) (node (lf 123708011454609) (lf 131956428505099) (lf 123708011454609) (lf 123708011454609)) (node (lf 6912925767) (lf 8265123228703135580212) (lf 6912925767) (lf 6912925767)) (node (lf 1859683) (lf 6124985642184786214924) (lf 1859683) (lf 1859683))) (node (node (lf 5436088337) (lf 1008889888743620632) (lf 5436088337) (lf 5436088337)) (node (lf 10994466657705893576714) (lf 819738702179123224) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 130305886822541) (lf 918839884214009920) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906480301) (lf 972891878117212172) (lf 15906480301) (lf 15906480301))) (node (node (lf 87421443301523) (lf 864790093830291508) (lf 87421443301523) (lf 87421443301523)) (node (lf 132504104607917) (lf 1080963976596471836) (lf 132504104607917) (lf 132504104607917)) (node (lf 12544308434414017740820) (lf 1080990368634028116) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16712122584) (lf 8191075027137100775446) (lf 16712122584) (lf 16712122584))) (node (node (lf 10478020865789331144716) (lf 131954281340992) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12752142506) (lf 9150503889449974857772) (lf 12752142506) (lf 12752142506)) (node (lf 122610379350171) (lf 5903633718300100444168) (lf 122610379350171) (lf 122610379350171)) (node (lf 3244331) (lf 891802893152731172) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 286739) (lf 3350935) (lf 8781650069469870669862) (lf 286739)) (node (lf 2080595991) (lf 1117004865827602443) (lf 2080595991) (lf 2080595991)) (node (lf 12819292319) (lf 9150620983040286703660) (lf 12819292319) (lf 12819292319)) (node (lf 1826911) (lf 6272640657369000624136) (lf 1826911) (lf 1826911))) (node (node (lf 95118293082253) (lf 3449251) (lf 95118293082253) (lf 95118293082253)) (node (lf 12013887651) (lf 136355548954631) (lf 12013887651) (lf 12013887651)) (node (lf 7047094281) (lf 8486367065097252634678) (lf 7047094281) (lf 7047094281)) (node (lf 57731273482279) (lf 7010456379322219577356) (lf 57731273482279) (lf 57731273482279))) (node (node (lf 14161191059) (lf 954848891969896476) (lf 14161191059) (lf 14161191059)) (node (lf 97318390243469) (lf 8486457120597125791768) (lf 97318390243469) (lf 97318390243469)) (node (lf 14966989007) (lf 9150566950839874437184) (lf 14966989007) (lf 14966989007)) (node (lf 132507124990128) (lf 8781343814799604269076) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 2214797335) (lf 131953476034612) (lf 2214797335) (lf 2214797335)) (node (lf 3557187621) (lf 1080987066340999196) (lf 3557187621) (lf 3557187621)) (node (lf 119311441748167) (lf 1080987070501748826) (lf 119311441748167) (lf 119311441748167)) (node (lf 3178761) (lf 8191246163922941165590) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1335443) (lf 3440973) (lf 891817186803892286) (lf 1335443)) (node (lf 8191210140627843104918) (lf 981902372551442443) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12953452704) (lf 7896071253637961613364) (lf 12953452704) (lf 12953452704)) (node (lf 1008928926708973774) (lf 855758702970912776) (lf 1008928926708973774) (lf 1008928926708973774))) (node (node (lf 647179) (lf 3441023) (lf 647179) (lf 647179)) (node (lf 12148056197) (lf 6641602569237720039448) (lf 12148056197) (lf 12148056197)) (node (lf 981896882577490058) (lf 954863183674900534) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1108016365720846534) (lf 972867688861040652) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 99516071190675) (lf 1116978477548142603) (lf 99516071190675) (lf 99516071190675)) (node (lf 4228243495) (lf 1080990364607496216) (lf 4228243495) (lf 4228243495)) (node (lf 132506252353741) (lf 8265105227498765598796) (lf 132506252353741) (lf 132506252353741)) (node (lf 1859763) (lf 7231889370199221420052) (lf 1859763) (lf 1859763))) (node (node (lf 7969714099905612644488) (lf 1035927978913873974) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 34638307581975) (lf 1080962878158569516) (lf 34638307581975) (lf 34638307581975)) (node (lf 9076798002144061571222) (lf 1117024664419237990) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3277079) (lf 7453250302382673575962) (lf 3277079) (lf 3277079)))) (node (node (node (lf 11074117765) (lf 3473755) (lf 909835983359918150) (lf 11074117765)) (node (lf 106113677910169) (lf 119856096428122) (lf 106113677910169) (lf 106113677910169)) (node (lf 5704818693) (lf 8043735278220454035508) (lf 5704818693) (lf 5704818693)) (node (lf 123710025179345) (lf 972891877848776712) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 1433759) (lf 864774700399067160) (lf 1433759) (lf 1433759)) (node (lf 8486322024707295297670) (lf 8264952076524132401176) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 114912724082829) (lf 9150593966940080570422) (lf 114912724082829) (lf 114912724082829)) (node (lf 13355938164705535279146) (lf 7453340366678639755276) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 7822122132367603810436) (lf 1035922481624170540) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1369129474381430828) (lf 7527082315773431414812) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 14430150867) (lf 8265105231896812109908) (lf 14430150867) (lf 14430150867)) (node (lf 7986667575) (lf 972888580119150612) (lf 7986667575) (lf 7986667575))) (node (node (lf 14698111123) (lf 981890277923356683) (lf 14698111123) (lf 14698111123)) (node (lf 4362526745) (lf 8265006130714777223212) (lf 4362526745) (lf 4362526745)) (node (lf 1117012018962530456) (lf 972854494452875272) (lf 1117012018962530456) (lf 1117012018962530456)) (node (lf 3244321) (lf 891800694129475616) (lf 3244321) (lf 3244321)))) (node (node (node (lf 10268844169) (lf 3441003) (lf 999917878491463760) (lf 10268844169)) (node (lf 8265006124671624773776) (lf 1117015860944044043) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 127008023044291) (lf 9150566944242804670516) (lf 127008023044291) (lf 127008023044291)) (node (lf 1892579) (lf 7231790286609372577804) (lf 1892579) (lf 1892579))) (node (node (lf 11879456909) (lf 131951596986392) (lf 11879456909) (lf 11879456909)) (node (lf 11611234467) (lf 7822284261949826400280) (lf 11611234467) (lf 11611234467)) (node (lf 8707854109071898132620) (lf 8043735284817523802176) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7449960527) (lf 118756651892748) (lf 7449960527) (lf 7449960527))) (node (node (lf 118208171548823) (lf 954862086109429812) (lf 118208171548823) (lf 118208171548823)) (node (lf 16174686353) (lf 8265006121918684200988) (lf 16174686353) (lf 16174686353)) (node (lf 121510599237829) (lf 1117024663211278420) (lf 121510599237829) (lf 121510599237829)) (node (lf 892989) (lf 972868789043773462) (lf 892989) (lf 892989))) (node (node (lf 86322065875085) (lf 1116998268757737483) (lf 86322065875085) (lf 86322065875085)) (node (lf 104465551409306) (lf 954857686116761644) (lf 104465551409306) (lf 104465551409306)) (node (lf 999920078253867210) (lf 7305586267904576503816) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3506479) (lf 7305766428382346068006) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1106053) (lf 3227975) (lf 882798992432857130) (lf 1106053)) (node (lf 6375596055) (lf 981901273039798283) (lf 6375596055) (lf 6375596055)) (node (lf 35738356260897) (lf 7084369478396991160372) (lf 35738356260897) (lf 35738356260897)) (node (lf 6510338079) (lf 7674593206973476683784) (lf 6510338079) (lf 6510338079))) (node (node (lf 112710479093893) (lf 3187075) (lf 112710479093893) (lf 112710479093893)) (node (lf 1315075282931302404) (lf 6346382606463792283672) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 58829979623499) (lf 7822338321638029361206) (lf 58829979623499) (lf 58829979623499)) (node (lf 56631493189671) (lf 7674539165976971395084) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 12013756563) (lf 963856091493089308) (lf 12013756563) (lf 12013756563)) (node (lf 1062946280693907620) (lf 8043744270026546003992) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 16040714443) (lf 9150593972437638709312) (lf 16040714443) (lf 16040714443)) (node (lf 132506990543024) (lf 7010483405318030360596) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 1677893641) (lf 1116991671687872523) (lf 1677893641) (lf 1677893641)) (node (lf 3557072917) (lf 131951865184284) (lf 3557072917) (lf 3557072917)) (node (lf 122610110881943) (lf 9150621008329054142554) (lf 122610110881943) (lf 122610110881943)) (node (lf 3195149) (lf 8191291199919214952470) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1089541) (lf 3391829) (lf 1071961172301643838) (lf 1089541)) (node (lf 35736342732825) (lf 1008923973604081750) (lf 35736342732825) (lf 35736342732825)) (node (lf 13356277955) (lf 864790091615698996) (lf 13356277955) (lf 13356277955)) (node (lf 1008928926440472734) (lf 7674728314962298044424) (lf 1008928926440472734) (lf 1008928926440472734))) (node (node (lf 81605370723245044590002182) (lf 126452897726475) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 10847144912192639614982) (lf 7822194189957278826520) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 44535388921869) (lf 8265105215404137693238) (lf 44535388921869) (lf 44535388921869)) (node (lf 1108016365720617126) (lf 972868788372684812) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 117110136283283) (lf 819749693805658123) (lf 117110136283283) (lf 117110136283283)) (node (lf 11879702699) (lf 1117024659184746520) (lf 11879702699) (lf 11879702699)) (node (lf 1080987069898670284) (lf 981896876067078220) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 958549) (lf 7231916391796985692180) (lf 958549) (lf 958549))) (node (node (lf 972865490711117960) (lf 131953609588747) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 105015642742935) (lf 7822239236948668891180) (lf 105015642742935) (lf 105015642742935)) (node (lf 123709622509781) (lf 999876090942701580) (lf 123709622509781) (lf 123709622509781)) (node (lf 3244315) (lf 891797395594592282) (lf 3244315) (lf 3244315)))) (node (node (node (lf 13221798021) (lf 3342687) (lf 936857581124190278) (lf 13221798021)) (node (lf 106113677893785) (lf 131956026204250) (lf 106113677893785) (lf 106113677893785)) (node (lf 14295867589) (lf 1080980470881746996) (lf 14295867589) (lf 14295867589)) (node (lf 123709890961569) (lf 999917873659625480) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 1187857) (lf 954846692946640920) (lf 1187857) (lf 1187857)) (node (lf 11879620745) (lf 9150395792063801491480) (lf 11879620745) (lf 11879620745)) (node (lf 121509793849485) (lf 131953610014774) (lf 121509793849485) (lf 121509793849485)) (node (lf 7315742797) (lf 7674737324360576057356) (lf 7315742797) (lf 7315742797))) (node (node (lf 7822230220957885309060) (lf 131952939196460) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 132503030849709) (lf 8264952078723155656732) (lf 132503030849709) (lf 132503030849709)) (node (lf 14698602707) (lf 8486484175180238897236) (lf 14698602707) (lf 14698602707)) (node (lf 16577781975) (lf 999917874464931860) (lf 16577781975) (lf 16577781975))) (node (node (lf 18143888236557) (lf 1008911876090232843) (lf 18143888236557) (lf 18143888236557)) (node (lf 8120705077) (lf 9150449846254446313516) (lf 8120705077) (lf 8120705077)) (node (lf 52232909840411) (lf 5903624711100845686792) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162407) (lf 936836690403262496) (lf 3162407) (lf 3162407)))) (node (node (node (lf 221195) (lf 3285391) (lf 8781650092559614853200) (lf 221195)) (node (lf 2617548835) (lf 131956831477862) (lf 2617548835) (lf 2617548835)) (node (lf 1035945575395639430) (lf 9150593965840568942644) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15504007331) (lf 972858892767887372) (lf 15504007331) (lf 15504007331))) (node (node (lf 14026940553) (lf 1116976279800709144) (lf 14026940553) (lf 14026940553)) (node (lf 26941055131685) (lf 1080969473886257176) (lf 26941055131685) (lf 26941055131685)) (node (lf 5436465227) (lf 1080980471687053376) (lf 5436465227) (lf 5436465227)) (node (lf 13503516619794991923246) (lf 7231799298206673846292) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 118209782145171) (lf 963869282075574283) (lf 118209782145171) (lf 118209782145171)) (node (lf 3691421747) (lf 1080976071224557596) (lf 3691421747) (lf 3691421747)) (node (lf 990910679573217476) (lf 9150566962934502342742) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 7986864223) (lf 7305766419586253045782) (lf 7986864223) (lf 7986864223))) (node (node (lf 121506840682645) (lf 963882479772155980) (lf 121506840682645) (lf 121506840682645)) (node (lf 4094074925) (lf 8486466138791496826924) (lf 4094074925) (lf 4094074925)) (node (lf 999919527894007962) (lf 675614717875765256) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3260721) (lf 7453376409769309945894) (lf 3260721) (lf 3260721))))) (node (node (node (node (lf 1597573) (lf 3375433) (lf 118758665158698) (lf 1597573)) (node (lf 12819112095) (lf 1035944469373550603) (lf 12819112095) (lf 12819112095)) (node (lf 4362575905) (lf 8043600170231632674868) (lf 4362575905) (lf 4362575905)) (node (lf 105784551419033653416149022) (lf 7305676339897124077576) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 7526974222789667537028) (lf 3416479) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12148056227) (lf 7526974227183351070744) (lf 12148056227) (lf 12148056227)) (node (lf 99740291233317385788735498) (lf 8486421108292781178934) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 108203214755541699262988326) (lf 6493974566855176880140) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 46732801122323) (lf 1008892087766876188) (lf 46732801122323) (lf 46732801122323)) (node (lf 1433647) (lf 8265123213309972791320) (lf 1433647) (lf 1433647)) (node (lf 1712209) (lf 131954281103424) (lf 1712209) (lf 1712209)) (node (lf 974899) (lf 972865490374623252) (lf 974899) (lf 974899))) (node (node (lf 88520954929289) (lf 864791193341919286) (lf 88520954929289) (lf 88520954929289)) (node (lf 12148162708) (lf 7084360466799689891884) (lf 12148162708) (lf 12148162708)) (node (lf 122609976631495) (lf 1035951066711900256) (lf 122609976631495) (lf 122609976631495)) (node (lf 3244303) (lf 6125039693076896153626) (lf 3244303) (lf 3244303)))) (node (node (node (lf 4630585349) (lf 3539285) (lf 891820485338775620) (lf 4630585349)) (node (lf 53330676293657) (lf 131955757334539) (lf 53330676293657) (lf 53330676293657)) (node (lf 13624729795) (lf 7896125296833490157620) (lf 13624729795) (lf 13624729795)) (node (lf 193520556818512) (lf 7453376393276635529224) (lf 193520556818512) (lf 193520556818512))) (node (node (lf 1433745) (lf 774702701744422923) (lf 1433745) (lf 1433745)) (node (lf 12282290339) (lf 1080958478769815576) (lf 12282290339) (lf 12282290339)) (node (lf 59928820162573) (lf 8265123229802647207990) (lf 59928820162573) (lf 59928820162573)) (node (lf 61030211084387) (lf 7674611223571009454092) (lf 61030211084387) (lf 61030211084387))) (node (node (lf 99516071190661) (lf 864785695783780396) (lf 99516071190661) (lf 99516071190661)) (node (lf 11745452199) (lf 7822194192156302082076) (lf 11745452199) (lf 11745452199)) (node (lf 1080987069898670224) (lf 1080987069562224716) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 8121147495) (lf 7453367392674450538516) (lf 8121147495) (lf 8121147495))) (node (node (lf 10404368998033136959498) (lf 1116992772475125814) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1107989974220161190) (lf 8486322023603420708908) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 123709622509721) (lf 999913474338046032) (lf 123709622509721) (lf 123709622509721)) (node (lf 3375389) (lf 999917874867585050) (lf 3375389) (lf 3375389)))) (node (node (node (lf 581639) (lf 3490145) (lf 999907975907491910) (lf 581639)) (node (lf 123708011454621) (lf 1035951068658057312) (lf 123708011454621) (lf 123708011454621)) (node (lf 954875284410613892) (lf 8486466143189543338036) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1013431976714764448) (lf 5534689831825006821388) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 2214731785) (lf 981868290710913048) (lf 2214731785) (lf 2214731785)) (node (lf 11141415048) (lf 7896026202248525037592) (lf 11141415048) (lf 11141415048)) (node (lf 114912724033677) (lf 7896125303430559924288) (lf 114912724033677) (lf 114912724033677)) (node (lf 16175177933) (lf 972888579582279692) (lf 16175177933) (lf 16175177933))) (node (node (lf 84023517438318590189256710) (lf 819754091852234763) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12953460909) (lf 9150395794262824747036) (lf 12953460909) (lf 12953460909)) (node (lf 14698569875) (lf 8486511196778003169364) (lf 14698569875) (lf 14698569875)) (node (lf 2039929) (lf 7231844335302459260950) (lf 2039929) (lf 2039929))) (node (node (lf 33537050976269) (lf 105562176831552) (lf 33537050976269) (lf 33537050976269)) (node (lf 12819259563) (lf 8265060173910305767468) (lf 12819259563) (lf 12819259563)) (node (lf 1558297154224209946) (lf 7305577260705321746440) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3309863) (lf 972870989006585892) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1269899) (lf 3359091) (lf 1269899) (lf 1269899)) (node (lf 6644097059) (lf 1117019160754192486) (lf 6644097059) (lf 6644097059)) (node (lf 7047012421) (lf 131953475797044) (lf 7047012421) (lf 7047012421)) (node (lf 15906414757) (lf 5903633720499123699724) (lf 15906414757) (lf 15906414757))) (node (node (lf 7674638256168252833928) (lf 810733698323546123) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 26941055082509) (lf 8043699234030272217112) (lf 26941055082509) (lf 26941055082509)) (node (lf 5302214727) (lf 8486466149786613104704) (lf 5302214727) (lf 5302214727)) (node (lf 131957436235950) (lf 675621314945531924) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 7896026202252887867526) (lf 981883684142137396) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12148170899) (lf 954848890023739420) (lf 12148170899) (lf 12148170899)) (node (lf 990910679573102740) (lf 9150593984532266614870) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 210014640521278) (lf 8781505945485701529622) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 990879889489084556) (lf 1008918476045942860) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 4362592311) (lf 981879283881033772) (lf 4362592311) (lf 4362592311)) (node (lf 14832853149) (lf 7231844327605877866504) (lf 14832853149) (lf 14832853149)) (node (lf 3522869) (lf 891803992664358950) (lf 3522869) (lf 3522869)))))))
set_option maxRecDepth 524288 in
private def p40017 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x463e8c780b6a2cf0ca48b3520581fa4802901c815104b2264412520181020cdc06a44ad810612b21b4c36901a947fe07c826aa32302dc8c8815e8963020c25851fd80ca0ce406a51fb8a1e18e28fcc3af22f147de1d791b4a3eb1b1c84c51f3876e0b823d2c7a5016d47c602c818d02bd47be364849ea3db10e434051d3831a474a3cdc79b016d47ae05b879b112e1fc42108352a2d345a415a51e9832245e2440c89f11021c928f2c05923c9479e3c887f4a3cb00f403551e3831a037c1919178a3c310741a9517980b2467c42a87df0566003c0029178a33f01643ca87b1233d463e8c782b8901721dc405517d816e45f412351dfa32a1eda3f4c8550fd1477619e8704a3b7034c29f481d901e20723ddc8550f751e763ce80b6a3b30cf438651b7a36e09028ebc10702b947562a686110bb90b9e03c82e6a3a7016406f8209048205748d5d1950f9d2dfe03e80ef061e46aa588c2650cc92aa65548ad318aa048c5ad4aa9955204840928b7e95532c440938aa8a3a308c4215478990aa1e228e7c7711116227c44e51cd87fa10aa3c6c78d1079472e2a08640a39322b4425c89f10952236447888c8f471e8c05b51c7908e21844584837913e20da8e2c13b073d1f6e44387db22cd470e3a386150efd4636076918c9137226c3b848a9915622a48a451c18a2203528dfc51d0c69468e07591a2a2bf02f4061915e8fc7225c3f151bd8c9e16c28ddc27b0d320aea8dcc8870fb546de3e78791910e1e428dac05b016e46440b251b381f6196c13843518fca46741a8479791321e5a8b1d16306a142663928771213221fa8d8d1ad0efd46be39a9149235b1dc484c88a8914322843b851ab809e02728d4c8990fc9463e8c787daa34f097c21751a180ba46828d2c2a3062d468e03e804501391e7e3cf80b6902f221c40b51a184f60ad23d6c4330b0a11aa3c2c19122c1069602381a48f07016c0708191016e1e6c3cf87830f0a1e3c3d6919f80d6000c0ae519d91321fca8cdc0832333142c06a5197a32202da3fcc7f9016d465644387aca327347c3758d1aa3231eb48c7c8870f3d1fe63d090e902b91e2e3c587f8a31b01f40fa915e8f53225c3d4518b80b600f406f818d22c301ac05b91610f1d1ee643b87b8a2eb112c34347d7a2ea1f5a8c4c20f02b9461e0308070a30b10841a65183912e1f5a3dac8990f69460605b87b511321e72121c7cb048545ce05b91730f4545fe12080b722fb45843e5517b821205ea3d7c7af10ee1f728bcc15d00d645de3d49175912e1e3a86ec08321b945ce15991718f161f7a8b7c345078545b6456886d913e21b28b5c0e7048145a63ef80b70f161e8a8b3c27b056545961a69163816e1fc48b0c8970f35457e026809ca2bb1cf43be908da11a1d8a8adc2a5073945663038576a2af16e43b3515585160a34399510b8c16442a3c6c78d1125454e1188640a2870db48a1515180de06d28a7c2390c8145360b883c2a2971cfc35d8762a2931cf43bf51478daa1dd23fdc89f0ff5451607d826ea28708c421751418e96119c2c3513f86f20e7a89ec0d30c6d44ee3aa8766a273449c3205137850e00d289ac6410e6e151442e88390ac944ce3a991318b821d9a897c7490efd44b609d912b86f60e7a894c63f224f20dc44f885aa24b153c2dd90e18c1204f42bc47fd8ee243843fe512386f6050c1cf51218bfa1dd2441c8830e49447e3e18839911e20e288ec7510ec9446e41a88499156212288cc25f0cc9445e392884d111e220a88ac587222720d4420c8ab108144461f483eb070e0bca887c88f0ff90dc61b8835d01a94436305809104ba07fa885c25b012207fa884c74f02b61622883c33f05e5441630386e308ae13a2881c7630c7e1506446888f10b914de29b80c10a81440634090ff8ee615da87ec7370a8a158a87dc01b0062117a142c28505060fb287cc3e907da43de040828306820bca87ac5a50b3e046a85fc43f217d43ce0418513087e12c27e5cfcb09063f4a878ce4f0906390a877c3510fae225c3f84807912e201a876c0c101a209aa875c06708ea1d5c23941a580c203cc0d2807090332064874c8770f5d439e1bd839ca1cb088431a50e3818e033401a50e1911e2282143c285050e1cca2d6c7570b5a019c2898474a1bf019c2898472a1bb145425850db8ea618ba864c06101f6432286cc70d0e2e0cf486bc51d01a9435630184eea1a71c9c39685aea1a3088431850cf8ea21da2321c6130c854336079821d033e09aa865c0f300c243260d58070a18f180c279427381760324137426d84e602f413650c58dce1dd2861c6532183143c29f429b825e0a6c01a50bf8106144c25445b38b661ca42d650bd8cb21dd285dc50f0a7e02f431a50b9854a1a2285bc5af0b5a1d5c85a50a9810610e485450b58a1a18ce033843708e918be31980d10c5d42ce286853ea163088432990af8a1e18d2856c0610a1a11d2855c06101ee01c2854c4cb0a1612a2853c50d08e5429615790a3853e00d2850c60b0ee9427e24b86d7213b176c84dc77110924266455889a8d9f1b5c24b86cea12f1dc43f6887d1145425637390938c061dd2848c4970bc1423e3559082a11b2224845c8ab1151422608c81d0a10f154c2aa8034a10b421436c82a518fd421615182a5175d420e144833f059d4206308907f8a9a176a3b1c7350ec5) (q (ReplayFast.packedGroup 6 0x4bfe0f392c112454bde08e873d00ee01d43b192f703ce248c97ec5ff25f14bee1b6842ea5f34b4c3ba52f78f8620e42448568a5df4bbc97ac92307f60fe44a692f3930e4bc615590e6a5df184c52586151476155c30792c0a5db0a8494452eb8bfa48d2974c1470af94a8633992a0a5cf21ac44d43698aa217ba1abc35706d14b962f08a4aa5c7097412680d4a5c31b743ba52df824e079a96ec8eb0286261a96cc07700f617e430092d8a5b70d9c21752d994964af450f52d786ce10b28e7d1cf0ec54b561b38712a5a71b7453c52d185060bca967c35f08514b36118842ca59701dc03a92c987ea4b1e11e81e4a58b143c29a80d4a5871ca4960c5ff257f07242f852bd8a8e178240dc05d1036205c8b8879f2577002c15a52b980f6140c3cd510b8c16442c06a807d03fd49862fe85f481170904930808aa56f014404f50c7895a12c421c90c6a4f703ec93d52b5844203ec908481980b616143d6881902c94ace192841d08014ac6192841d0f464abe4068400a55b18141014ed59dca1a6476a52ab808a027a954c62b0aae17ba953c6e709e14a9606080bf0e014a8e1d5815ca54319c401a529f8aae17e431085eea53b05ec0c18597036d0ba617b827905d145ce03b805d065e08448b946a78d421a9c399529b8c121dd294cc44308821cca8ebc3af23ae1ebc1595297a31e117a94ac50d08e94a4e2a78576a523106c8db528f84ee47943eb82b2a51b1c9c3b2528b8a3611d2944c37907394a1e3059234a50b0eb48b3528387ae278a940c3a922cd488603192208e171c2c3ba527f81a614e293ec5d5037d49ee329826ea4f3181c3ba5277842206ea93ac40701a949ce19d822d242549c636f90a0a1af08b486b526f829e055c086839ca4db03d48c3526b8dbe1dd2934c1090305499e02b845ea46f08a40319236a4cb1a2c23a526382fa00c423952618f2e1f3292fc01b230d491e28e9246a4bb10dc239525b86461a4c37b50d78692435a92cc3ad2312495e3d782b8a4ab0eb48c452538b4a11ca928c50d0a71493e21b924d8b2611ca925c43708bd43be191869321de0ad2924c58502c9090e3cd8242a48f0d2438150a38266428a922c43708f51f9e28d8632878b0f143f3524384524906084817aa47f0d241a8c51b01a90ba6190835105d148664238724a3e3081c0ea91ef807646da8f1c0f109be02828f0c19700d546ee02487a0a31f10f421d873286270c4c3ba518b80d645dc8c4516989ce1dd2801d1ad0ef522ae44288a790be18fa452c0fb0a71228e2a3844d0ac5227e0249186878b46e48b343bd877a1cac1e2489d890a400a44cc05d22d1225e02e918e911f011c8c348878412462a2d6c5ad0b5d0a6e09f829a91070c948f0487f80f647ba43ec05f23751eb628087ac90f7019c90c4879841247c243bc20923c501ae02c806a837701dc0dd42b380ba0aca174c07905d106f603b81bc837f01dc0df408b80ea022a24ec07b093911ae02f846a856f017415b42bb80ba0aea15ac05d05690ae602e82b882cb016c0b2415f80b6057a0b0c05b02c1058e02d816282bb016c0ae449b80f6126a046c07501190e6639c83988ad31cdc2b445678e6e159a2b2c7370ac90bae03c82ea893f01ec24f45638e6e158a430c88f110521164478844905b227c43f4813913e20b23e0c89f0f81200e44388028f37225c3cd4811902620423ffc8130ffd1f2640987c890bf218442f485190c22142423c861108d20f6430883c90672184419482390c2208a3e3c8610f8d21c643e887090cf21f4433483190fa20c2410c87d10411e1e455878690d722ac435486591562192407c80f10f521a6407886890af203c42b485590aa21e2402c85510091f4643b87d08fab22643ea4771914e1dc2442c8a50ee121fe44e87708fdf228c3b84725910a1c923c3c87f0e490cd63f78334802b1e1c00a51b781be01648db523d84220cac200516780ba459a8c4c10700b646228abc75322ad441e0409106a14f019c85350b381ee42ca861c0fb218512a604184a8814b01f405240a180fa0282847c065211d12ae04184aa895f020c25742cf80ca0b3a179c08105e511d6033847482f7018c0bd418180c606020c1c0630305027e03e809e813b01f404e40a380fa028a0bfc06302fd05f6031817ca11301fc84441d180fe074223bc06708ed11e6033847888e7019c23950df887e437a91dc04b2195420e0329082a47301140759186a46f0d248e052358dc61dd28dbd1b700d545ee10e8063033645ea3f6c87d0fd93c6e78d81d703aa39ca78dcea503b23c6a8cec32501ca10741a647db87521f6a3f2d19d0fc9475e108805d075e475a919c023006211d2918c65b0a7d48be110865104d548b6328826c88f7019c23d522ba32a2022914c6350c6e47a62ab85f4901b215440647df81c247a23edc32f00ba08443ed84008f771eec3ef5227875a45e2414c80f10511e2600a87890fbd489603f82272425488e5d38c0307ae2f32910c21d01a9487e0b4811aa157012c855521d86861c122ecc5d921311e86079918680e3018403840b78f4202da038c5bf00e1486e02e83af231d486607e92178a1a035290ac54d213d484e07e92118a1e0352907c35b01a91f6e3ed8808a41b01648b0520b80f246d2904c6151ae120563da8814a40f160431c51aba356091a8f7c43323dd) (ReplayFast.packedGroup 6 0x1d49988a6125f2130c50f86070c1217ec50089231496148c972884f10a620c43e484c50ede079a99ac6650cbe10bc939842aa6671b943ba5331a5f218042618a1ea65f15dc3948766a65b1cdc995c82f0ad14ca636e8716a5a720e42b444cf899e14da539d2d314e6287c2618774a64f03c405053238872117a96cc72f0d0d20be41e8884898704fc53e84c314c24b64301884d140220e42269326898704fc53e807700f601d499192bd149617f45008523089a130c4178839264f43f451d93258ea61d9a991c07b00ea213c4189323149617f45008523089a130a991c84d10721dcc09f8a7d0a8e158c22586810e4e1da2539c07700f601d498f8a4b2646181c3008a0114c2148c972884f106229cc26253238af21ca409f876714f94c863098640a63f17ec2a88578a6330dec1f645e38c32178a982c5510af9457e15583a094e71b5c53950a385560e8a768c1c9040122de374877a8fd7115c2be413fa2be298453c86dd2146276c1b693110e2e144498d82990fd6015c28f813f2256261c225930511d622dc039807b00ea4c6450f8457210e280476884c3263b204c42d5319a2be298453c86dd2146276c1b687170a3e1fac225931d106a216487e85630c7e28ec2a1860f26314c7639e915f14c229e436e90a313b64c44374807700f6422c424877b257a183c30a8a4b1476155c98c531b85b60d1c38250a3827e428a98cca790dba1fac98288eb027e44ac1b689870e2e0f3485a89b1262f05c498ac75b0b694c4e3ad83c0a6230db438747eb8fd629ca987c54f0af54c1609f83d92256261a981c60f0ef5457e8af8a0114f21b743ba85f90c024b645258a1f25ff21342a3844d1072158a979c7ef10e21b4221dc72d0d061a0402b843b08bd4b0e2a78578a2bf1b8c09f8a790a5e1c5c1b689db21470f5c1e88987227e26c280ac37907411fae34482950d02199c03d807500f242e41518987129a0fdc36c83030da221ac3f5456d88ae1a1a09fc11d00ee01d409f8a610ada1dbc80a81e7124618148a350898eb605c41e050158f7e15b4424813f14c24b648a3456d8ada40544a6908912460fe49795089a11204fc53085ed8c0a1dd22b6c56d1496047439a807700f601d42f650898ada292c08e873500ee01ec03a86e5129a40542f6c89b110a21243e392bd03ce17b450f501587f60fdc49189870ada292c08e8149261a287a2b6d2d3027e298425dc5f90ee90a6e12f842a827f047439e807700ea12ec2b68a1f261a292c80a813f10b621643e08837211615a422590890ede1b540f3829b1246183c34081c90efe1cbc1fe83e8a11315b450f811d027e216c41b85650e4221b403d807925ed0a6e03b807525fd04fe2b68a1f097618fc30a8a3b0c1e191c118811d202a4c3452590a311d60a6c2b285690e42112c8af92c3027e42244c353018f8e2212961d2c3025e042c0b5810d130e17c41eb83cd0ee6276c4d88689085e1d6c16883c2a58722dc03980350ce61a1414f8287258605528afc44b22be17bc3b992ef8ce21a028afc07b00ea01e42528a7314021b5c415c4c50da221ac41550a3916e01cc11c83d307b2248c4d889870bfe1d6c1bc8145073a17bc399844721450a6e41f87c9107620c42b68a1f097618fc30786470462047480a930d149622dc039807700f601d484489870276248c0f3876f07f613144a68a0121ce17f414d84a50bdd42261eb89db25f629e280ad30d1496150c2ab856514761c4641b86151f6915b625d856d0aa21c44525884b0c263ed642d863e8adb12ec08e807700ea15b48af8923047223ac0a1898707f2079c3e488631da318fc1e6860f0c2a26c451d8eb78eb605c42dd85ae8adb12ec08e807700ea3adc3e488630c8d12ee25d8a1f0e7a15b43b1888b11261f0442f8ed1211217b2768c4bb143e1f0408e807700ea18f475bc1e10bdb457c491456d8976287c45b807300ea01e4244901514963ed430786150c7a28ec2b685fb0aa217c42f780550ae610e408580350bda3b04754828f05220a243998eb707c61d6c76889b122f60ebc74445ed887201540f784d5013e0304255456d8a3e22dc039807700f601d403c92ef0bda15b42f885ef0216148c53c8a010dbe13cc2528681009a4b7633980349f6b12ec50f811d00ee01d48af89231f6a42240f0930f10b13ed63df87c92116218c7da515f829204f44c383d911d5422608e807700ea079c8a783f925b9405603b807b0c26177c428884b1162216c7dad3030c8117b680a90411da63ed42bb804d03de17b4843908905de457a977c07700ea15c42fd86070c123b4c7da804d013e042c05e81d0a5cb184c2ef471180ee01ec2a1855125c912ee28f811d00f601e49868a4b25de216c41b886d0aca15a4390844b097628042fe8a730da61b4436c86e90daa253453c86890e220c3c27952ef823a4c34525873d00ee01ec03a807925de18f49808923262215942b4872109121d8c44587c110da4c140f35311906a4c3e8459302a61b01dc03d92bd2617151c984c84d260f20e42b253058ede4bda980c5ff0c7a08c408e81c903fe4c0c456883710da15942b4872126014c0e118873d0efe0ff420d842b13b54c0603d80790976280404d8a73129a1b6436844bb80f601e425d92f78da229ca977c11d00ee01d4320860f0c2618545258a3b0aae4bbc97b888b0f82))) (q (ReplayFast.packedGroup 6 0x127624e86f710aa209aa12c41906a5508e04e90a1014150862eb81bea83f083c0838164a83b016c10b87a2a8371564a0cc4470e65066e0cd817ca82f0ca415d430986720c24a0ac28905e5504e10a8164a82317f425192a8a7774eec37b540f88ba014c343540d8a2e111c25552e3a5c6500a4b7c3d718c5235e438884e917322e446b81271181243e4b788fd024a243a4b7c123024225ba9f4c08907f64fa2a05c73f0ec550262a794078eb61ccaa02c1710eb65002a01c6050cc150062ab85ef140216d29ffc21f26bd4ff6365916d0ef54fee39e8762a7f30fec9f953f78ee64fd60ff81fd009a0282991c6830d02015c99153f38db602249f8c7ef106213229f7c75b0b554fb61bf813707414fae30985daa7d307a488f8566a7cf171498f53e580a20292750c07d01021b9475053e38b8e1d9a9f0c07d00fe095c0fd53df906a21042c44f7f84ca10aa7bacf7f07523dd29eec12314c14f6e3039234a7b31d3433490989fe317fc0ff4e87810601fc2ff85f29d033fc474384b51d013fc625b84b91f093dee7bd83ad1fe14f5e30a861914914f569b08640a7a720bc53053d18b9a1d9a9e7c5bd26494ede30193b6a79b09940d853cb86da4f26132842ea78f422c3be53c58e4a20f42b14a058db628129e1c6e90ef94f06397839ca76f1b7c9db49518dae25429dfc2a306290c6603e808106ce0c629dac07d00fe4ed29dec6010b6e4b0a9ddc8550f454ee63b887c903cd4ede041807d0a5e13ba781c0811e064edc0eb81d91e254ede781807d010239a40ea8e9ca76b181412f81fe940b1b6450253b38db61dc29d8c4970bb54ebe2a38564a74f020c03f85fb274d4eb63a7815b02464eae2c491130ac94ea63ff883ea74f15442fa43198dc20c627d0c36d08513c0e03e808100fe3a347d081dd1e054b9e97386cca72346b43be4fa5926a1b644c6494f94ea1b644a74ea185420c6a747ce8f27223c5c0ec8ea09d1f3a3c7d253a585ae10ba9d1c2a505bd4e8629f84eea73f184c2ee539d810601fc8f4539b84ae10aa9ccd399133e0f5c4b0539987a20f344b35397937e27c41e489988f1b1e342b2539583ba075474b539390c222ba983d30711413c1641785629d1f3c140ee8e8ea72307540eb8e6c9d530764754538f80a20282319c1710a9e15dc2d785b10a3218ca9c6c6d90dd620b4456937ca7174204308884b2407216c320449f80f20c843d1443389fe10cc2359203093d4e263288636a70f140c219869908d54e160839190a70712ac25885fd02ad4e0603d85010f354dfe19782190f3d4df63a2877ca6f7087c06a537981f24dde11080d4a6eb146c23c48a9915222229b9c5590b46110c399536980c64da29b8c557257d4dbe9af80d500fe0fb29b6c4b7096a39ba9b5d1c90bb94da603385b2a6cf03ec0768e749f0f122c7c3536580a6054a9b1c6ab059d4d8642f8884a6bf02041a080d4a6bb17fc100535b8206041c730519180b646429acc2f904f60b9a9abc05700694d5633a93538eb21cca9a8c321069a1f94173534f844604440c1534d8b264d2e28c84789403144c50051978412465c0b153498d9a0ff417283e686230c449a3c0ef01414d16201838107cd4cfe305809b04054cf64568669110144e689c842e883f107c50f5335a1161dea97bc5c90ed547461fe91d0a5eb09943009334a27349cc3324a7d84ca248a53cc605266529862a28564930f15144c34a3b8a8a185489c8564943f18548e189db8c8226c642f88b0930f470c2b28839115d253612b892386be10ba475c6010ee9130e300857683c31d543b241578aae17c20a8c1570036054209fc07500ee26c449184c310ea1f2409f83f507f60fe44ed894d130e0dec1cf811d03c208c4217836714f104fe261813f10e5130e97a8a3b027f130c3e380751362248c03b81e503ce217c423883d027e29f497b8a61047223ac2e385c1267e287a97bc9b1124604fc53e85c30b92287c09188ea94774bdc50f873714764bd44424a3ba5ee287c45884c30ede26c4491813f14fa01dc03a933d14c217242de88eb1476048c2a281e72683447c2b2533d8ede26c4491813f14fa01dc03a933d2596079c0f289db024608c447585c126814d0e1fe91c2a67b26c4491813f14fa1f0c3e48839108a218c99e823911d6170499fca3b266f18542a290fd266e18fa99ec7c910c604fc53e86410c2a4cf297bc9b1124604fc53e807700ea4bdc3b784c30b8616e42e38a61147623ac30a8239229e079499cc7c110b54bde97a888500f601e438c92f6a5eb4bd44d8c9b109854bf6340844b0ac5292e396868093634bf4525813f14fa01dc03d89b113b64ce4530861325ca214442588b110b61904118933f143e16e49a0ca3b239a470a99fc61300f601dc972884b10b618fc4268845107204fc53e85470ac64cdc99eca3b26771d4c3b25339827e29f497e8a4b1362276c03b807b04be16f42e18a3b143e1d1c30c92bd10a222c48e6877e936304fc53e807700f64ce453085c90b7a170c4758a3b143e1d1c2a28619257a21344288845116216243bf815902b60ff44d8875507020f0299cc13f14fa01dc03d861325ca21344258839108a216c320863f047e23ac2e385c1143e28ec2a390fd266f1d1c23e8586a6630d0420852f98aa215da539c5ff25c1280621f8474898729cc08e807700f6) (q (ReplayFast.packedGroup 6 0x47c610a92a28bc715342f14193832647c2a83c32b05cd220e072888290ff13fc43f487d865a21f23d6c05f0f5953ee2ff94faa9ef17eca7b54c1844e5302a51c22729454c7e9de931e9baf182c6eb419b843a066a9b1c34726c554161ff912ea6e317fc9b8527b844249eaa28c5b928a1254636d895092ab2554a8080a0aa070bcc1a183370e294afe25684ab088a4afaa80c01d003e53fe17980d3095553f639085e0a9f707242f954f5839217c439883ec92ab02fc06082f3006612aa181c3030dba2a0a181d4ef0dba1ce4a7a94fb0dca1b544aa87ef00f601d403c87ed106221c418184c70da20a5422586670d09493e28c924ea9f70fdc37286dd12a953e612f9402a9ef0724a6754f58dba1b8c50554f387020efaa78c12514c14cbe3b9932ea9df1b744c854ed8e8e1deaa75d3ef22f553a61de89baa9cf1cbc35a46b7831a1ada8f0c3ad0322040c01d91e102ba02c405387d785721f5c03551e180761ec487491710f260ae405491e0a9cb1cc41e154e386f60fa2a70c18124d206daa6fc0f10145537613b82b2a9b714741168634a82f09eca0b4fad80a60552754c3f907f62ec274cce991d523eb2a6cc6010af1535e3ad875908ed485630c9214a1e3121481f427f84fe43c2a3bce5904ff51dc13f54d5824e261aa69c7af02c5534613b832f05654aae07592aaa99f15442f854cd8e66463ca65c6770069423639e908d0ef5532621b90a6a98f0a2488354c5865e0ea444b54c38332037c03554c18a2a17ac31a54bf8c0a51c2948c20b252152f6041806307760ed48aa8733088e00d2a5dc22908211bfe14082ce8dfb1bf406986fea3bf477c0df54b980a20272a5bcde303223bf2a5ac04b230d52ce1f88377213145fe34c917ea963182c101548980c6522424084851f0952be303857ca95b151c2b154ab906e216c32354a984ee50ba269c0cd004e134c25554a788ce297a9b0d3610c8d529632785d50c61528e2f581d08cab19543ba54a1841203948c8408b81b6022aa4fc97508ce261274cc1dd03aa3a6298fc06300ce16cc06680c9263e18d2a4ec217293716140af503fa07e122c2469056a07f40e4247903ea933032c05d86dd0dca0dcaa4bc2150d6d525601380170bfa15bc22f54938bfa13ba1e3c75b078d5246340948f8e5a15f2a46c5d30ba2181c2a7857ca917019c030948b1c6639042448e46a91751ac71e847d1ca5522603180611bda11f46f8546b890651aaa43c023002e05542e2814ca90b0ebc43b54838dc614eaa40c66f0d0151fe41b8566a8fb019c031872d0e4e16d2a3dc7310e5616d2a3cc0e106461e6c8c8878f000601aaa3bc485090e41c2a3ac27b1131468619491a0a8e7033405d84dd0dba14ea319c75b0c6551c63708774a8df392c25c8dcca8db009c00b86e308bd3e5e2428f9684ff414c247905c84fb09fc13e8786a8d711fc71b54698cde1a0aa33c72d0e4e16c2a32c92d047a27b28fcc8250fb11ade19791f88d671adc39386b2a8c700e48b04fa7a8c63e9c0ec8ea2a8c707740ea8e928e3f1c8c38f8586a8c31ea40ae53858a9e1fae30387ea9bf71cf43bd4dd78dce026c2794dd5841e4e126e3cdc51bae370c0eb8dd49b8b37146e381d91bf537160ee81d51b89517e36f84aaa89b217c5308641023a08c40d646458c8a1d94a269456a8bb1b74340545b8a8a4502a2cc06728b212142458f3ca8b3019c0308ddf08fa3772a1cc06300c250e2a2bc06700c2515482f848f1c89515624284831cb5514e0928568a8a31d4ca27474d819a032403380630c6e1d3431a544f80ce018c2a785b0a89b033406487530c6d512e0308e568c8b19143b5474d8aae16c2322c74d0c8950e67799439032a511e0c78dd2a873018c77980611bcf379c0c58dd69de706640cb81911de54cd615d87af02c941f66f881871bc1403606680bb0a72403c890474d819a032431b85950ec919168068645019a02ec3a6853924f2403e06680bb0a7e1b7c29c474d80c601843a6500d8c8a061499d85cc947328e48068ffd0d22403a51cca3920be1a4c8304a398d2a1a6483e474d9f2e064472846458e9a191250ed33510b11d362e085c703c244743a69439135d1d3688e81e1019203342e08637019601940319449143a10447bd94470e9a119c51c544787fe276250ec0c9019a170431b94490b8e1d94395873b0ea2511c51c846714be287431f885b085620dc12b81a714c224841cf8127130928e606480cd0c6e01945198a390c7e2164845877b0d321a44806544787fa512c23394471465512ea238a5ea893019c03280631f1e0eb47fe54478e765116453877e8c8b238c0f088c7288e1d94395875311b619141fe94448c8b238c06480bb07d210ac0dc823104d619140e4885b11be212c8ea5447918e238c46783ff288b44bc453c8a71161510e2ff81c903f9243e0c681931df522e648788b8a88317fc3ba543f91d2119c46d543d80ca018c1bc83c2a877018c030943b1be2063c701543b833206447b154399356268ca1989a0a86f019c03294358cde1ad290cc74b24324502a19c545228218fca18c84110b14ace10592b2a85f0c8c44c52278322489aa16c72d0e620a4aa15c38107d150a62cd81a302f9509e13b917f86620ad254ed0e308e921565568a9d07ae2a62413c0c1017e1c12254c43909511bde105841b22fd) (ReplayFast.packedGroup 6 0x59362a396418a8a35daa0dc1d107d92ce6222941a851f0a3c59c83f316992cf61f883f907ee2cf2ae0d5c10ec554de36e9536a837506c2e085aaaa5f54bc61b553d8ce654f2b18c6670d01582e3bd960b0c7d21be2a387370cd21bac3a294ff2c6221bc45688612c821df2b18c6690a8e1cdc425886d11024af4b1886d2ac9722c4b24c6eb0e8a1deab23c5471e094c2e1e68bbc8e4b0f345dd46bf8a8e1cf439b95570c264c2cac58851072222c435f8724abcf0b1caf3564587224262ac5c7372aae562c84d564387e62212b20c3fd06ea0f9ab1fc0d300660bcab18c2e52c6158f604481e8ac771d4c39955cba3b2572ab08c6032c2158c60dc837507d954deb1891ed2a6e12c2b1cd1ed095d58c636e9630ac6f161473c563587024d142018755298e0efab19c6150ef558c689095faac5f0f5c5b4562d9122219c34d553f8cd21baca9f52dd8d121a0c22d92dcac57147c9b05629879a32aab13c4031f4147668ec8716a3bb477438b5625847e4d8299bc85f108e20f499b40918bfa577425181c929ea17c4396873121f20fa4343834109aa116c17981ff012200949ff56238e5e43e2b10c3812c3f1d641e1561d852a1a0a782c7371e09586639b9619110956569a284032c19024604881ff2b2a0802abcd5790731586e3ad81710b5d586641e94f0ac2f14bc330561586e210bab09c3d717655846297865cac1f14bc386520f86de483ab06d4c729e5582e28f86e90e1958261e88c2aac0f1ba43895605809e0292b01c3cd192d58061e68bb6abff099432f55fd8e561d92a7ac5ff29e950662229418abf747b4a9b84aaabf31fbc43894feabef51a435995f585a21c52af9c3cd176957c60dc85f0aa6f142ca80c5170e1953fe33486eb0d954f0e36c86d717414afe04484c692ab4f0c386428f87f60fd45cf419ba9fe54044aa94c701064afc0e4937103fe034c06884a721c617c41009111051e1ca40a9819b04ae54daaf7c3f107ee2f22af6c7ff073157ae1bb8398abd30e0420183e8abcf1d64a7955e58ee202243e481e8a9ff00bc01894feabc7022444295c99066131aad3c45f0d0d5666acc8c592b9233e2accd5a72b3157861e48cceabbf0d8c8d253ef87923292790d31527de05c42e94f0f9e1e3c840eb8e7caa8b142caa255dd8abe073c2f855db880610a2aecc50b0955575e1fe8428aacf1b5cab355d5824e4c1aae9c52326c157463ab86aea6ab0e049aa55cf8c2a4f52ae6c43f0a2612aaae5c5170e0957261e48cb2ab8f0f245b44a6d8792331a4eaca6d13a95716093930cab87181c265850b0aee154c2a884b0a9d753ac2d955c19116212c84055bf818212c2adec23d1fb156ee1ec8af2ab7304d401a55b78c32176aadac4b10a1613ca90fc131243d567e06884108a8319042a08762aa3b567c6904b7396e65472974c60708b24ba2aa1c10b02995426a8495432b6727b41e6899aab631cd439c8994ab5f03440bd55ad90963ed2ad5c031003e054aad4c3d707b22bbaad3c3d7079a321aad2c3d907ae2bdaad1c3cd1915564e0139592ab430d7c18e559f87aa2cd2acec3d11869566e3a483ff0ef9566661683d1183555d6aba8c32ab2f0f4460f424984920352acac25502a5564e06684b0ab23111c258558f91621deaa97c3db15a553f63a985aa91af19a43a2952e8bc353f438c871b0da2235c2f054fd91364bcc42494fca3db111c8f6558d85220a0c341558b8a8e555cab7884cab132d641fa8c34ab0f16fc2d5558587ae346aac1c72d0e4e16aaac0c3c12aff088c08881d0aafb0ffc61251178cd2445aabdc3d719e555e63918564a2eb0a548ba557781f614faabac3d1184155ce1fc83f116e955c65af83f5187555be41c83950ac955b63379562aad708f40f455619b325584985d30b2aad55a684d9556aacf19a49795565881e0f02ab1c7510d5d55865cb81271ad5557e3758da0aabb1bac6b34d4d8c2618546a6555b8c263652a0dc44500621d4c2da941b070205eaaacc6eb18f5555e2a393eaaaab00d41c494778ab61cca13fc27f28ed55462a395512579554e9f59551a236158aaa7c6191af15536375908caa97156c0bb9314aa931cac1f455479092216226bc4d70ee9551628b8712a9c353840da436586ca0c72aa1c3d72a830f244dd546ba8d6258aa97d52f0da554fe233869a8da719a437586d28d7f1afc3bd553d85061a1aa9dc83d11264feaa55c127047a52ac5305539907a1d04449876299230f5c6484d0187ae3402a9bc3c3082154d622d9533855a1a1aa98cb9b024e35baa97c86110dd54b639a873718b154ae1a18712aa53086c06a4a6d87ae29b28cbc05b232d549e34a908caa4b2bc42338af4aa4708f49b05521905a547e44593fa96e70fe41f88b72aa3b2d6c1fa8c36920f241c4b183f511f9241e1fc83f1120d546e1a1870e9e2f0d9c2144f159e2a106478b5519824e08f478f551782160552a8ac23d1a45544e61c8c2707a2320aa88c21b04dd543e78f8f510c7a3d5aa86cad7158a0f4456153b98e6e0fe409393b899230f34648550b86861c02a84c963132a51ae1e8895c893b140c24e529d84564a72948c199252150961929424a6ff01749bf46338b7618ca8c2c0e52309206610b8818a3af0cbc8eb47df86461f7a878c51f21e15086243946aa75b084ca1053898a8a4eb2951c2212711)))) (q (q (ReplayFast.packedGroup 6 0x13ce30496f307e20fdcb7a92092de60fdc5f284972cb213ccb3e56f98c262f9424b85372def148c8335209978e125c90456f5add65bce3098739113646bc84583fd079a5bccab09649092e328caf38d42ade7184c39c889b235e0ff41ec908b1bf65bcc215825716655bce1eb86e91922464cb78c759058e5bbe33786b0addb0f3466256eb87ee3042b74cbff0db634dab73cbd30db6339ab72c61519f55b8e24b9650adc31b7430484f10d021a24396872f2d1243e2b69d2e92da6363ab6fd2e91b1d5b6e1e48cbeadb3100ca7955b98c121cb433986712b7215f2b69d2e92daa5b64b6696d125d25b4ab5fc45d08aa18242a796bf0b724b0c09a96db0ea65b7601a83870e655b6e339866f15395b4e22b96d30e7234fc6d484970fde21c4a7f911d1b415b66b6696d125d24a1cb6a95b7ada61ce430495b6a9db1864a7656d799c6566c64e55b79a7e36a424b96c9113635f442495b6ac471a04b118688adab0fdc60456d38db23022b68d2e92d9e0f341ec8ccd1656100c9cd56cf87ae3452b66d2e91b495b2e1c48732ad93153c2dc8576ad8f57841e683d719195a6e35a86b12c1b146c23952e98c124b820cdc08303361454a60863522db033c116911083370e2c0cd4d798cde58320cdc19b2a6e1254a7b90f31af245b49749287095a145cab68c012cb3184c5f2965918194ba68b68d7929ee066ca9b969b1806488c9748724ad3753dc3048495182a4824974967d879a2f0a904c73917aa1dd41f886d52ac145b66bc94f721e6066c39c9537092a0fdc36c916d250e12b428b956d2ac21fbc43894ff1b2945b6a9b819b1af245b4a7b86d907ee1ce424a92092ac3226c42487ef10e2184c97293eb03721c8438e86d12362557e172967ca41333141e68d9ca2db53dc1c086d907ee182439c84950eea1b8c25684af01a600cc222844705e64d54399967f07ce1cec1fe916d2362184c9044d79aa6e3024a9b94f70336558497490f30e7212541fb86d90fde226c438908b2d365afc88e94ff199a557c6c58d790e9218643bd569b8c123334b4d84af088a10e42be813d079a0f2c596569b8dc6115cb4d8680ac7f0f6457152e9a68a4ba4256963f095d5ace1e68cccad371cb4b5952e988ae1b8cac995e9268a0714a9e80bf01a60bc425884450a7e4ba2ab0cc0929ee1254ab0560daada1ad428b83470e0156de2a695b6aac30fdc39c86d9113621243f788711b1e3454a7f8da10cde55841e48cccaac30e043ac967f0e6635f42a195b69ae7100c9a2875b2c192d162e090ce8593047411881fc8337066ca9b84951ae60b245a24b978c2a18fa5a2c739168a5b0c6088b971a8e02244428833299b148c26242c9a5d60b226b9d5371b490b26a9b819b059212546d295611ad52c8e6b991331645066e16494cd012317fca7a819b0dc60242a66d537059212546d292872d861ce460883f7299955a61c087552d3553366b595691b314f6e01a8387299913ce3ac9594859354dc27994f70e723694164844b08ae5b1a164d53709e653dc2fd85510be20b246d28b45037215f42bb811d1b622e5c9ed85b90b8e1f246c28b3310c6577630a914ea7b736c45cb85c703c608e459942c9aa6e13cca7b85fb2bba1ce41648da527b6112cb63cd4718222e5cb62c52327f14f6ea9b93db09e55b0e6a386db18214f6e2fd85510aee15f41eb83cd07b24f6ab60c40308554f6e68f8cd71666100c540c1a708550b2604184a50bf6154422b85770afa1b8c1eb83cd07b22a0466b8d1f16664d140a0819d2a7a0b2401a44f3aa6e4f6c27956b184724f52279c4f308ae53f621c84ae89e743cc24a8da509e612bc2228d990e72351c6088db107ee1b6ca7e96b10a9a3612279cda509e63662b5fc54f29f913ce37190f3092a13cc6d8948129fa184c6d58d850e8a119c2a690812d7b161cb5dc845109913ce30386e30e5a154c34384b10182142c279804f28455ae60dc95e8ad63221442893eaac9f593c68553dbaa6e5ac49ed84ad095e034c01982f3268a5ade1e68cd6ad6b0a6484356b38c0e115c2be86e32b261cbc33984472d0e12c408580d10a164ba40e856b1aa6e0f5c68f56af8c2646c2b56c3f107ee2f4a9a1d08b26852ca666583cb16512d161fc83f716890b26164840d07795aae1fb8bd0ad530fdc5e756a7846e3f3ab52c3ff238553f62dc94fcad47343c1ea8b26ad430fdc5a4569f827a1742b4eccc707fe343ab4dd60d07cd5a663099504ad231d24b48569787e20fdc5eb46778eb219dc39955e1abc2345ab4ac6190c2635fa536ca6d1a1d5a4e1ed8ad0ad230ffc8d8568f986a0fcc5d5568d97520fcc619568b88b213ca974c60701064ba401a843909e65a260f7857cad0f0fb41f4968586820bcab41c3d7079a0f6456c56818a4618fab3fc3812811473e39a91ceacfb0ff41f5567b8dbe49e2b3cc3cb19494bd62e292f4acef022496356758ce60a6434156738dba5202b38c3c9178959be3ab8732acdb0f4c60b566b8eb25332b34c5fb0aa2015c029857caccf1b748f6566586da0b6a8b6c6eb29fe45b49be56638dba1c32b30c3810eaa1ccaa9ed53d05e5597e6278ba318a2314c36c86132ca14b5637092d4acbb1b645f9565b8dba58e2b2cc6d72ca1595e20883e6acab1b2c8b68dfaaca70e041f75651a9fe45b4b24564f8792330aa0dc6052835) (q (ReplayFast.packedGroup 6 0xa9c344550f870235e4943819b2e6a14dc3ba97390d0219cc338971b28fa5b4c0f881ed0c5e172c030806313aa543c0d7812507ae233ab9cc3d719ed5cde33986712da55cd61c08d7928ba1c9c33986712da6018c03283c2ae67113469b5731ae361b8c340868308a60a14b69572fad2e30ec1f98bb0ae5b35ac36c8bf0ae5719cc14c8686ae53182c371801f012e116cada57278e72366c6018d972e4b0fdc9c6547d838a07040e4807f0ce619c4871947d2da542de8bd90b6ae371cbc3399686adff0fa41f5971b070e5bfab91cd910a8e3592b90c5671ac95436b2c950ca2db030c8b6571f8a2a18da9d0c07d010602e406393a0ae3b1514782571b80fe0084b6f558dab1a5bfab8cd6cd07cd5c5e1e688c6ae2b07f49a781b0adff5bfcb69570d88e61acaac9c06300c206ca6bcc07f00565a1a33cc0bb019a564c29f84e88933018403282e0833756e424c86090cf24b8422a845d033635e42a794510ea642ec4c996d2a9ef125c8324d798932115c304867925c214dc37894f7033618bc6bc8c74adeb182409e85c70af21ca49f14679ab72126433c94f78c121544a7b81c90bea14544a946798336126422b92e919061154257970d224a18243ba86792cfe5bd2b86c5370c5e31d4b5a970cae27184c6355711a3aa1844ad6570997420fcc61556c9974e0fcc618554795ae30a41e78c3a8bbf18fcaa385dead3f15dcb4f857c8933066c30484990aa24e9ca7b81c90aee15f42fa916d027a052428a86372d92165485d96870e5e0e04a2e9708ae1f1ad435782c50e015c26b7a8c8289331264adcc37b02920e7a24cd5b903361824b6492e1250e31d437884990a6e35e6b5a97092e1a1d448798d78ae1b31246368c7f2e17125cb7b570998c631246368c7f18f61844b7156b58c2a184c62d55b983361824b5a854f224a15f40a492e9190656e4b7ad6f515a956e62a783810eb659fc85d95b900fe5a1aadcc6090a9e15f40a381350ce619c4adc90e3019251f631a947cae0f2eb41f98c36adf30f4c4b056f587a6309ab5ad6f9027a1824b5a96f4ae03125cab056ff81960bcab5ad6f90e621cb40cd92e902921a1487c807f2d695be6304857f0ba21824974857d0e5a5b2c0cd868522465ad6153898f2d695bd62e88576add74d3c0d656e18db6311ab6fc3e907d60204b6656dd80fe02041f556d3ad9a00d40e29686ada303049c756cd870e0e2401a56cb80fe01f410056c384e207fab2cd6a92cb156be87984ad2b5e16d2b54c4132d060f241ea8aeaacb35a0c64a83cb15f156d6ada84f0ac7f142c258556daada2b8c1ea8c8cab6f0cdc179556d87920f2c579520987e25aa286dccbf193a294e44d88492121066e0cd85510c1207242fa94f70a2a254c9d3916d0c6e15dc2ca90bb2d0e1cbca2e83812d9244945298b370796336a599c3cb11e5294eb43872f28ba0e041e6895787b22ba24a9c4570a4b10e425544f3879a58fa24cc62f0c12436cb64419b833613cc529862f0c1e1ce459990db2da656dc97486f10932352c29285232412300a292c739092e5afcab0449988ba11542a7852509320fdc5f284972cb2254c4ab866f0eae55b2adbc73925d21bc4b838d491826148c904c3f71155436e22e84550c5e153c307860921b619142dc8579026a42ec01a90e3018618d285dc3870ce61cca599c19b09e6294c317854f0c125b242bb85930b2a42ec90492e90de22ccc2928d9c96671bc4adb8b332d7f0fdc60a55b78c1215f40a3813509320fdc5f284972cb2254c4ab866f08925b72904d0bb0c1213cc31796c90336294cb6f92e92da256dc1fb8c0aa17713cc31786092d92066c52996cd25d21bc4b838d9b18260fdc5994a5388ae4414b7090ba9413171c3b544f3ae0213ca378d6c30dae1b645f244f3adea5b4c0cd873909e61bc49748a0924125b2c442885f0a4618fc30a96cb089618249f89361010a08c40ff807f14a63674b5f8d74ad97115c69c556dad964f6a504c4570e7228241fb96f89a8f1d1c453c8a70ef52826450889b2ac2211484584970c26592422b8a0d1412352c6a196bf1a621d1c2a6877b0b0e1ba4230956c8de35bd4b6992e90de23662503d6ff11091bc639c86132dd6221442f968108ae351a24cc6130e7a1ce40e99561113622148d8807b092e1264845885f1bf618fc32083d90de2039c50386f6ae0f074c6cc8c1187ae1cf439c861318220fdc44d888523624f54845885f079a0f641058dfb0c7e0ccc07384010482201c3e557058cd21bac9a4937cadeb5c04b7a57039b321b6460057018c12451ab7ecdb10db23052b7dd6fb0dae1b645f356fb98261b6c6a456f58c125becb7a83f725c23002b7ad6fb2dea5b4c97496fcadff217c5cb56fd8e7218246cc8d9d2d92226c6ba908b0c2a592488e8d94adf75bd4b69819b25d22ccc1fb96eb2df255a6304923496674ba4309873911362214845885f2df62cccab09649092e352c88e8d4296671ce444d88492116228442286130c1236c4b648d850a9a47548e181b907fa55a41f48cd70e6244242bb85c716655bee882851f0c7d5bd6304914709e55bce36c8bc289e75b4c974928709e61496292920987ee3002377c615114e37ea292cd990e72074c69c8a5114aa226c442908b10be48246ba8615238637ec320863f06661bbc1ec85250ded482689283d91649) (ReplayFast.packedGroup 6 0x2ca639c8beb07ee221444d885110d63492539c7391ac23634603854707ee221442885dd0c3235ec8998b288eef07240dc87390d72066c90492872e76221444d885110d634f469281e124121ddcb6d8d068eef1ce44428851105a22b42a392bd2122177486d8ce32dae1ddc5394b018a8e42442b28125160134966aa8d252122125c390854d29fe358c3658d4f1abe1b74374866f2ac659cca34846f24cd34f66b0873924125cec45088391b1a228c69e4d358896591a539c6c729651ae600a8a731782320c69a819b002a4a1c5398bc10122183c0e4971b0bfe312435c88b110be5a0235ccc7f229259246fd83fd0d7231ea69ac01514e631d45e0d2870336005453981c9178257a4048860f1a6a5afc39c86f103925c6c2ff882d115a36c466d912f2c921d241fe8daf0ef61ae61f583e90dd2531c398872b0d7257342fa4d35833600540e48bc10122183caf4928714e634d46a4917587ee59f26a4c1c90e721bc42ff93d5046207f40ff804d014203bc2174d35802a07245398bc12bd25aca5e0c73917825a5c69a92870336005453980911a46183cb7d8d492d22336a6a4c19b1ade072430796fb2e3617fc1c083e92d0e0ff400e9625023a261c8d88d890e76155c3994d35978200545398da89a1314542554ca9889a43f25e0c19b002a0724b8d928717821bc41eb8ca907ee2f52048c1c90bfe02442f94ca987ae1ce4a9083cd1952324c1c093530eb20b1c2ae85572d3532a635d8d1a97830724b8d85ff0dba4c8c21d85f494d704949d748d787923412437cbcd078e3422411cbdd078e34d2392c2832b6d1b3e33786848d7f151c43782e511ad152612b92fa898f1b74a3443c7a71a1bac334934885fb1b743444015a50e00549e1819b05fa0f1c6258c5918de3204120c54704810f1e00a928703360f1c17e84c70a92307c1e88c3107a6185e566825725f631b22a4d3c30a9217662a3844d0a46021ca568497106e5c4c7da4549988e3064b04861318921b742a494ad089659cc62286bb2a9915263a1883521161dec3749310898f0054943819b05fa54b461e8c4f0a46131c390819b189e30f462a849717464f0c62b86dd0c265584b2a83f30dd24c4461644c798aa125c30995ad27d50bf69e18c4318a2319c5d48c73089a125cb2394ad2d1a20ec41888710982131c28f82fd18ea1b3c1b686dd2c0d00561e392870029021e2268523010d09062268523092e021e2b184c1008320c441d401583361afc00a804107ee021c6018c1317ce04a62a38497089a554a043c3f70e4a021c2a386132ade2174b40408787ee57ca020c73903a60104b7d8885104620cc41e885f0bb2331c6cd8c031a76113429193371e0a15a49b093f10c7e13042a48125025208c404385010c2e0f2468791b7048210ac24887cf07fa205c9c6846a8bb31ce444d908b110a21449cf85d9089a591a2ecc7391a923294ab087490c260ddc2ec866d8d8e1dea020c041079a047e08f86db0dae2f02335c66722e9047e65086d91769010639c83cd0082326c29183d726c233148a18c8a80831ce4442885f2c8e548430984890c7d00560cd86bf03a65cec00a83f72616302a00ac739110a20cc41e88511952333c6a08a6f14d65c8c6c88da72b160ddc2268749213e426424b84c72e42084c336866b0082047c0dd87b9002932a639c8885107a0f3464e88a3197d1afe35f960119520f346ae5601aa1e580c1fb960117e5580e39c96031ada5c0469656038e72580c1e69701195d543ea8786db0dae2fbaa87cd290db22f6235fd6291ac90f1e0cd83c707024a1c35f96b92a5a543cb7094f32d915b86a96950f2dc221349cf81b92bd25c1cb8484972aad5b86a96950f107252b4a79844d2e11543e9e18381110a20b441e885111165b84a878c6eadc34f0c2a3939f2c8e15940dc844b023a5c6c87c96870d0e00743b99624aa1f3104226914b1e0a543c63453c3a7865b845d656b99886319c639973b092e1134b2395512d725a3235fc19b187a313c62a8c51092e184c2918c572e72177a1e3d2870d7e0f1ab93c5470bb9562e6a097231b2242446d343c7a9e6066cac596fb0e720e04b4b8885107a5d0cb9394c7078e5a1c00e803305e2117ca9e87730dba36742a39625023a1592b12c1fd040203b405043c7910a214441e838103720f8c9cf8d3b1a1e148c226962521fa2c9c6bb8171078d5c9eb7d8739110a21441c083ed07ce06e41fe939f1a765c9c22693532e8b150c7825743adf61ce4442885103363504b918d911b4e42446d4973983721b74b9f558badf61ce46ae8d651ada2fcc69683f72e011afe35f94f3a68a531caf481c50382100ca7983bd0eb64e6c0be4cef8a8e4242670c01d0066117a608c04b05b91afe39c8381250e066c0e98cef0daa1b74b9c86bf07ae3454ba18c11089a3382608d58b1822125c67457439e0a5d14a87c54326a533be39c8381250e066ca87844b19de1afc1eb843b2e7e4d4c0dc97432e8a5ba488dd4ad22364e7aba2c82d2c8e222c8a58d08ae875cecb238d06ae831c74782573fae3643e43414cef8e724a1c0cd95ef07ae33c467a8cef1792337424b86d92ac14d4e3379352aa1f5cd4a8746bf87ee0fc490496ad178e2f3424b86beae7b183cb2456e9add21b5c36c8bdca73f151c9cf573bae761b5c36c8bdeae7734f436d8c06ae6b))) (q (ReplayFast.packedGroup 6 0x21861bb874910c132be6578cea99c71d6c8a64cbfabc231da65cccb907ae565a65cd5a3186132be9f78c4a94db29b46374ca1879a32e25f4c8450b1117763a7815b17d2177264bc7470a9a18649b5877e987b4824b464097812e52c2603c3770e9e2182600c1b903f9276e4ed877e943b28743204bff8c2618546ba4bfd8e8e1d2460e4bf5827a171c2bc4b178c26185458b4bef8c265b925f4d6bb0b110d460338350934b2694b9344c1892e13025f1c841113521be94c847a8e2316bc2d885190c691ae62269045208212dc769419b8a8a4f7a08fc74f0b1102460608636802b4a1c38880150d7207242ff819b012245b408f886f1a79047e0cd80910d720724b8d85ff17c61d4c89985570c561ccc2fa8389023d2f8e2ff8775039245b40cd8637018214549fb85f504ae1ca49e84711802a07243884bdd8db2590a5e6c0d10a712f06233905c972f04540bf4b2381a214f21e3c85b115a0f1a580c3fd278e20d2043c51509590056043801514e70dec8ad486b8ab21cca411c50b09591dde20d91b08e230dec87c90e68d7f426cb9345d98e2243f2043c08703364a1c35f85d918863144633844d18e6125caa881b9160231d22ecc5d9188231243098c47187a2c0488e81b9188a338c9cf45d9a7861ddc2ec8c55092e4474b2f4777989e1134291933b18b65ad489490fc8d7f44b4164c7650ed61d4c2e6408783360e2c5e09287010e07243bb411f8956007c0a99624810f047c0cd838b0d7e0b241fb808717fe2fbc336c6130483113429191292959021e164811f03360e2c5e086bf07ee1dbc0438be90c26125cb28911d17d9021e3b7824107ee1dbc0f0873917761d241bb808726762fd2043c44d0a8a4cdc30a93c5010e22c433642c9823e066c1c58bc10d7e0b2494388230e7221aca878d59105a184c4e6c5231f6921ae43592ff273d26964268839295921ae39c96e92e66228444292d3266e049459143c78e8e1854b0542c983360e2c5e092870eee0e2c1e382c925c207b497d42c983721ce40cd838b1782047c36b86bf139a1ce436b882d10b6148c5cb87390dae226c4248cef10d6422c3b2872b0ea21d4cb828d70823f066c1c58bc10d7e4a1c0f0811f1a5234dc5f183f705921b543788b01037229ca164c739113621249cf81b90591047e88e9287023e208e0dc8777abfa269208fc1e10e72047c3bb83f717b22ed44118bdc823f1ce4b74950f023e1b64411d39f0a8e1d241bb911717c11dde39c889b10d61ddcafe88228eef1ce43bb4a738e7234dc6948ca1273e151c1bb8749109a218441c866725f92736b808d5a878f1ae40cd83c7039202448b6886f2bfa34ba437c1e10d710f1e35f819b078e1dbc1fb83f12bde5ab45e68613250e2f1c24b95572ca221345ea8bd11072357cb3943c7995e0f1a33cc44d1e090f1e4378a730d7e19e41e349a5ae362ff21e3c739078e1bc441688ad134a36543758d0d2b3633124d2d5610c26125cb248ce52a0a327a1e3c19b0702301c0dc86f1113621ac4d28d95078e30024d2c6f10eef2214428882d115a5584309939f092e5924693467990de29cc35f8c9703365ca43bb81b91a0e01fc33c8cbf08a607140e08d0b2d9a26941e489cc9a171b8cb94958d07ce104406596d305324b7265fc739105a221445688510c264e7cb24955d195a566c6794c978dc621bc53986bf0d72066c1c0973f0372341c64b4679ae52182c37186792e6e1a0264bc6e307025cfc0dc8d792e521ce40cd8c97113621ac65f8d0b2e6e51f46924d0b8d0259842259744997f2fa41e38d56992f0e046bc8613110a191442897370bba150cb30486f8d72447435c92e10c1629cc35f819b03c221bc39c96e92a1e047c36b86d90c26151c1bb8749178e2f8499e950490df1ce4416888511362c04456885110d606e439c8c970e7232fc1e495fd10dd32fe5dd8cc12bfa0f1a64bd561273e184c24b8cdd2a0a325a539c6bf0d7232bc53942c98e72228441c85470c2632fc3b9856505924f5265fcd352c4532be88e86b894e732bc39c8d6114e61bc441688ad19ae32fc1e48d0a997f184c65f4a7383365ca43bb81b91a925cb4b818613273e472465f47778dc6588c3bb845314e53586657819b0e7235843788c07037235226b0c3810dc65cfc0dc97291af2066c6a4972d2e06184c9cf8645109a5cdc41c86811abf112ca564d49910a21446b5939f1b3132be0cd92e10c16078465796e70792047a657cb0103721ce44428851105a22b4657939f2c9d32be6ac8cf52d3232ba69ecd2f0e621cac1c485f50a2a18dc255801f2c4a44c40a94d2f87da4cc41f44d258c8a18545164d07ae5a5c0c36c939f0c263034671c8512c9532fe66b87492a0a464c3bd4b2988963c1235fc6b90d7e2c04b6a87390d724a1cb9d889b10d620b445686bf1602369488e973b03362ca46d0973d0121301eb8d838117fb43e4b438ce10d092ca66c78d3f1b42125ca7f4b018dba57f4b9f4a738192032c20896fe8eef182c371962308b64e84b9846bf8e721ae40cd81b9039207043bb9635250e5cec5398b2916020fdc5ef8bfd177a125c1bb86bf223a3012580c1b90e7220b44568b01197e1d246c7807f25c2301c0f691cd0ef9301e36e86e90dd6598c3878d8b06ba19bc43d956296031ce44428851114220e42a390910bba186469791331601) (q (ReplayFast.packedGroup 6 0x5b6c47181e11356019403082e1019a032c06480bb00ce018c1d494a70a7e0db438484110d663dd47be869114bd529e033806104fe170451994cb294d5dbe0f089ab00ca018417080cb0192019c03183a91eee5cd62088a6586da2992b6dc06500c25b6c9d18980adb70f2cab9c1e113551e363c68762a9a31b841b3870ea99719bc033806529951e2613b878929a155c6ab995708fbf0eb43ef52a781364a9a97fc5ff25fd2fd63048bf4967b1b74b9a428f967a0a3aa9ac6e72a6915b6371856cad6717e4b59547d8bfe51f297cc6e52db54ac62fd92f89fbb1d547ee47f980b61fe2276c20b256113ae276877309d55db61d494d0aed70c943d197698f165092bb3c7dd0f2601ac00282b49bab01dc6ea57658a5e12aabb1c049226d5d8602a90fb029d5d7e02a845eaebb03ec8e0575b8dba0a9434157598dba1a0aa6cc5c529b14de619e9378aeaf1714aff5631847a19028eed1dd0e19426645088390aca3c141c8844b2c624262baacdb10dae352a454c8a927f55d4e309912e86cb023c1b25751819e0344380574f854a4f027efc07f00fa3f7aba6c07d010613c2ba5c1772e9316c4b2085aeae8f1d6416381770785395e83d905b090e395aba2d59728ed5d0e0b483c2933f267c4f883c9137d267e1e683d7133d574623886f92ba15cfe394872b02355cf636e845b2e695ce693896918dba5cc4151836328d25a42b9bc71706de4362b99c3db07ae2312b74c759058e5a6a075c0eb0141408633884550d013f1686582029aab355481084211f8955d6b639574acb317fcb74530b8d121a0c338845e9a6b34d4b2c930aae631b7497e57298dba1174b9a56ebadd607eab93c3bd05a21a0cb91c72f0e4e0f02b90c67305320afc14949dd8d762772b8dd23b05bd5a462f69690a73b17fc9ce52098e7a4822b89c6a90e655c3612f92acae0f151c2b3570383520b82013c017004e117ab80c2c30e095bfe36e94690cde0b1cb7382a724955ba6a5885f52552089c06a56e78eb21ad2b72c25b085d5b8603782e0adb719cc14e8682adaf080c0ff810b26c95b5602a81529a9b5a546a68d90a73b4e74b058034ada735a43758d6cad9314e438a50118ce64042b61c0bb019a14e2b5fc035038a5b7ab5dc38119c521ae3ad886aad731b6c157c523140d04ce1578132ad6718840ab53e7827a4f9ab2ac6dd0bd9574e22a85530af9339e36d86d919cd569e03f808107d9404636e95a69fc71b6cae94fdf8172030cb614ecb81065952760c22d07d13abe75790111d960bec7f14eaf9d5e0bdc17f8ec09d5f3abc17c8fdead5b565ca0351e9a3d217ccb51c50f0c6d51f60e3947ca80f155ca035349a6925c32b4cd2290be5599eb3384aaad2f08fc7ec4bcd817a2f32b48d59b2d1b209c3875683904e566ab3ec22302f959c602b8680825304a458454b7a96e065c0c58df2acdb088c088817aacbf1ba438751319aee44c46c35655887200d2ad3c01d0066569ab28c731073d593e396868688931cc43978448835f08ac0d75041817a4102a96c7392a5948263a392088e9b1d349b4564bae3e17d2b21c3490e09590628c8474ac6b16146ea5629894a13a2b11d29525161c52b05c5ff0abe071cb058d090be9582e2ff94b10be212ac0e390e28a6314c4b208d5cac13070c2f85545aa8a12b2a1bc72b286e5b32acdc7172b361c3a099d0a506fe04cab03c7592b2e1ccab01c43706fd58069c68da6abe70f0caf0c1150e6556be36c8f04826704cc1cf55ada0be515483a54778eb651da9e0d3c10d050dfe1be837f0069565e1c19596a3c701448f155a3845606d2acdc5110a71565e1c28034ab1b143c29c558b9bee1614723547980ba51e2ab7c23f2ac7148c3234d4d8c2a35da58fcd4d163d55869f683a106fa00d2aaec52327e1555e3ad855b070a1ccaaa9c54d0c324502aa6c1710779551e09d83a2a62f174c98b85ca9f872b3430c8aca9aab106420d8fc29a9f060c0d94b1f9a9e18646aa4b17962e2c7c30c8b18a51f0c8c947550d82f24c52a7fc10d021e1ccaa7dc0c101a209c2a65c7510d6952ce11086368493095412452a78c164a9aa58c5ff0bdd4f4629193d0a8fb157c2f853ef8c5205e42da53df9862186461753d1889a411293ac40524e94f1e02780a0a1b74b04a7d855d0955435686d8cf697972f2c5d24cfb98b60f5c67d44a1a1aa431c25090dca6d72b741e48ac8a6931d5c3584f819f0a37b42428f80a67b4d3c0fe5331ad064c2e3af950d07b659b297fc1c90be94bf62f68014a5a75ab4b8352098e8a360a8e6c0bf017a10428c9c2590cc9112622496cca2db10dc23b514d85c2227c16d5131892e34ca894c3cd1741445e2a385451ae9255639e88ad12a9443619d8410992332441e883d7184932466488c36a1b70f5c62b509b8c424dc2848c3d518b13ed67da89948bbb15342ee5041818218e27eec5c90ecd35e66bc801503925a1c886802501aa128c31194fa9f6b55044f645318a8e15346a945298a6214a406a46cd8cd21b327b5c3ff192d3b4e1b695d69b1b021cad74d7b87b6258a6b0c3d51659357e33a94ca9ab307241f44d5787b62b3a6a4c4510af916268e3858897970f5c5e54d3d87a62b5269bc3db155d34d6b2c95469a5f3f741d68f6a9a5359c45eb4d2788fe161a692d6a318dd342e2088349068a1aca683c6e90d65) (ReplayFast.packedGroup 6 0x26ec519826e8f4f512c3a385510bf617c40dc811d00ce019403180610046005c82d90091f36160ca2687a703a60fe40a681b50462078c99c86408f4f0194804806720b6515c2a885fb0be2018c3d390e11242588448147a780c63e6c0118017029a07ac0f78fd91dda0634104803907ae46da3b3c6451486134e269897484e3238c01d8023002e18544ba827103a605349f18a4309a70f5c4d589c884e3154430a891321c237641ec812b8ece3cb201dce190b02134c599946b0c8a27542e5932f09a62ccca358e19019a160406486370c8a35ec471806700c6018401d8fcd047e5194bb888f280771584032946b00ce033470c8581019218dc9978ffd00c63e3c0308e4509a62ccc4ea86450e5202ec138826f034e06140e98f491f6a00ec081812b077a4b043d383fd14b21ea492a8c96a65f134c599946b1c3219147da875908ce29ea4eac0cd0b02032431b864511c635ec39480bb00ce019403189d520b640247cd8a27265e22c442f9631125a438447982712d2d3866599946b0c8a3862a35c4d3166635ec47195931c321d543a98f71079225d270cc4d31af62654521875b2a8135ee47189ed0c8a1d4ca354b3389a635ec4b18b3311c61d7c70c946b8c2a272270cc75b2b6535ee1eb8b3311c6134ca35875b0c2a25d2599c4d300ca018c6bd83d707a225743ac83bd166626126bdc06500c6258c1e6899b0eb20ef44ec8b3387fa1aec454459587b235ea269c5952ae6386426983cd019a032431b88e32eea1cecbb783fd16655dd6032806105c25dce1b689b4aee304f40d6576f80ca018c1de5735879a0f644634f2ba2963caab8bd5f103c555ce2ca95732b27185447155739c32134c4d5c06500c60f344d589a2a91715142c34e1991c616544ba80cd019218dc30a8e1900ca019c7fe80631f1e0eb44d5895c9c33238c2ca89750c2a0334064863709a6019403180612916386424388a92a4f0ff44d783bd12b952560c888c0a9171cec031806128ae26143ac895d289a160c6fa848712ba26bc45454578d32549aa26c9af22920eb42c444d38b2a238c269899512ea439630a86449f2f0eac7f749d580ce019403190091f36416c99793371161134e47184d313aa165479680cd019218dc5138a4300ce019403190e520123e6c82d932f115a3e5c41b94f111e54cbe39d877f0ef60ebc34c89bb0eb229ea872c4d313aa16542e54f9780c6018445688b1106e51324eac59511c619144ea8a2d00ce01847cb8775201e51b4a45903f21e25084824c48120913e5e3938773292a1a02516c8e30c2a184c51649d58eaa3dc4064806300c2008c00b83cb1bb22754a704dd98c2a236a44ec42505c1134e2ca872911c6033406486371bb21dcc807889d1e5a1d547b883cb0c2a184c46d8a2d0b8e17bc269932e9e5b1854521489d819a032431b88e300ca01843228a431e5a119c53d875913763e5c1d6889d1c313e5e03180611f2e37d26ecc0cd019218dc6ec88e321ca290c30a8f2d08ce29ec3ac87390e7626ec4d787750c1246c41fc892c9e5b1854032806328923cb26ecc6d511c6033406486371bb2439647186450c2a184c516900d8bf61dd27b8c6151345376603280631bb23cb64d589ba9bb3290c30a873b135e2ccea2b9444935f0194031896987560ea47b8459591c6033403180610ea61d6cad8859512d226544dd83cb11e616ec89281b526d224b411890e50c1e0fe42fd914727a925a62ca87570eb625a4471806300c20f341ec89af1666231a4b4c8e300c601844c28969166716ec9b4860f036a08c48e5914a92d325741e988c08b2b018c0308023002e16544b48b331182054ca5b4b3380c60184532c023002e29924b4c59512d22ccc6ec4f2b879a26ba6ecc75b00c601846ec81b52e2d37663ad806300c2008c00b89d52e2d2cce1ec89698b2a1d6c3a989bb12d2564c599496980c60184011801702aa054c34bc257036916563ab875b0ea61cec471859512d226544dd8a7b144e0f2c47986972ae637640d392fb152137661e588f311c601940318061035a095c49681271e5a3764309848514b240347955573944e26ec4ca806700ca008c00b94490c2629649b8892d02aa049c7944697932a26ec1e588f3144e019c0318023002e0eb41d486971f1e184c52c9371125a05540938ef88d2f289c4ca89bb06ee56c403180610046005c34b86990efa22b445888371102217c2a38a592ae606b49b88154aae708c412b8647125a11f44d0c1270ad125a63ab875b13422574471898500c60184011801707a623048a5889310be55cc0aa81ad04621904ab1861312d2263c4bd96db8dbe4482ab9c3d31182095ca65d2fb131d268647187570eb60f341ec89af118e452c4458893106e217c4d08257287b4bec4da49a19342018c0308023002e055448181ad024e08c42b4864708965162532c1b513ab06cc12b815493031d6ca1e48e394ca019403082df11c60a944ea8980a94f0194031872f0e4e0f0a532c06500c229941704f758bf617ba52fc37922b528ce03280631357100c1de48e394be1914307806700ca018c0308023002e3dd44d58a330ea651449b485b50b821cc4471818b032237648ad81529eeb297c033806500c601846f48f6d090e3dca4d5ca5f0c8a032c064806700ca01842c281e113560eac7f7973505c1297eab983ad2ede))))) (q (q (q (ReplayFast.packedGroup 6 0x1cdc39c8ac8a88f1b8c344543d8c1215f2745c1dd03aa3a2a9c9c3a919294e2e19782b8a6a3143423c5051858e0b6a800c73710593fde11586389e233c447fb869120013c4634a869320a13c1e7838e709e033c047334f0d9cee3c340eb8f1e9e0f3c640eb8f069e033c040eb8f10a6730c4c8f1532f86921c023fbc7d10fed4c6e0c781991be54b36017814c9eab3d542428f4a89531454254525f890e3d62292c4cb0a49479e2ea81d0869b479c1a6525981fa14ea924c3fd2599486605e80d10a75484608a81828a4b142c29251e1845606028d5c19504623bcca235199876e109a8b9c27905ee4d428b2c20922c945a6104818f22cb46ac0ae515380f20c8417b9164a2530c841a94f97875a3e5a872c05122d20282857cacf0c2a2b2a84cc22b215d4026088967c9fb30e5c0ca81dd15313efe02381529f6b06040bf80bd24bd3e6e289843f08f53dc60068f2d80262262776ceed047e08f45514eed95e208e45b54e19945a17d42f886851bb310e46844be58dba4c425f0d23905b12f7e084817e97b308a40c04ba1974232141eb8c1897430f441e68c2a96df05c40da494197ca2f645f3894116de2e8435d8be10dba59cc33783cd176a5ba481096fe92832f645f389410eb62ed45b7912892832f645f38b6f174225044a186bb17c22f9426382a7079a2ed41ec82c7156a2f6e53b959719c52f665b78ba10eca1dac3aa8bb517b62f642e383cb15692f6e3b2875317b61d445f08755176a1dac39d872716de2e842a28dd917be172455a815b024a119c5f2858b0dba1a04421844b28fd37663b2875317b615145b78ba10eaa2ed41bb875117c21cec39c861524324cdc346958e9a0f0a94afe839c96df2f9415286dd27812cce30785ee94ef19d423786b494b31514a9d8564887b1b74152967521721a0c1d0843d00aa04bc01a4a2d8e5a17c42fa84471a1127569c9877e935f1cc439585ae880b101436e8b8e93570b1c3ac96e70d62146c380833d081210a24d1c545213110165b7891f11c62e3c1b692fb1f421c5c387821f080a5d724bdc24f0817102c213492186da131c38b870f0a224c6a489d11d03c2240e84182da91fb095c21348e980ae3b2a46fc0632dbe044401a48c799aa34741e48c7c913b086c03f80fb23311e9e07b8061045a48423bdc081067e03523b3c21724911a5e07b864f2b19134e2fd94ce84e309c41e583d5133509c646383c9119d04ae26982710256033406486370076238c34b87670e82238c03280630ef60ef41fe88e30ebe18548e188b110be1744031806122a606b23bdc3cd00ce019403180611ee25cd40d682310c82217442c888d21163cac683877a8ecf019403180610c2a237c3b387a7294e25741e98f7b118222740d6476780ca018c3b3469789a609c409580cd019218dc01d88e300ca018c34b861511be23a43b3c9630ece0f441e1895c91d31e9ca53895d07a623040d394ca91bf019403195268f4f019c03291c3115e223435a914b13091d9e4b183d10702257234bc06500c60f5c1e686970b06266a34bc8e307b20f3434b9735034e50f234bc06700ca018c1de94a707fa470c457888d0d6a452c03288e914ee0db4b8144d389a609c61388a4300761d92322c3cb134509c64718615025609c40c286450ba109f61e589ba84e304ac06680c90c6e00ec471806500c609c4ac9864504fa160c4dd427d8e8e0474030944904fa289c2b989af288a121423e8e3a84fb26bc4c3427184e20334064863711c601940318061035a08c413e8f2d0c82216484591c307fa26bca74458387020f0a13ed0e511c509c613e88e282570334064863711c6018c030812b036609c4a5b827d91e609ce6ec864484e3018c03081b300ce0194a5b8dd92896416c8048f9b1eae515c8f0412b819a032431b88e30046005c138815502a604ac30a944b00c63e6c0329009030a01840da83ad03d607d47df8eed01b200e48c5412b8046005c138815302aa238c01d897504fa04ac031806104e509f603180610c8a290c139c3d70d2e2722138c03b04e228b4322827312ea290c03283d7079a2724b6c89a284e709c45168645019a032431b803b017601940318061289609cc13e88f3027a06d4137858320120eb4b6c89ba8b07018c7cd427d83223e6a139d44b0e8e0324033806500c6008c00b905b20123e6ca2b8583289a09cc0e9814d03a206147df91890f6245c492c82b7015200148c542738e8e019480480631f36019c82d8583289a09cc32295b10192008c00b827d029a07440c28fbf041e041c8c487ab0f6a06ea13ec74700ca40240318f9b00ce416c2c1944d289604f413e818d04120f5c8e98003236d09f63a388e300ca40240318f9b00ce416c2c1944d28963f640f581f51f7e3bb406c827d07b2237a13ec7472716190427f8859211609f48b9877e84e7512c3a3864500ca018c4ca897b0a9a40247cd944d12ba09cc47e813d292909ce47180c90046074c0e895e904e509c647180cd019218dc033806500c615442fd85f104e219143b3874728961e9c4ca905b20123e6c2c1944d12ba240c47e8a3304e709ccade89629207018c7cd90e103d6244c46047a7a89619142a885fb0be2238c03187a7120624b487081eb1f3623cc489c18d1fb1240e011801703a60534322806500c640247cd80c90176018c03083ad036a) (q (ReplayFast.packedGroup 6 0x1b14469831b0e6a25fc52b89671e1a286452786bb149a19bcb39958f089625241fb86d926560f5c09389d104ae246a4b3c97f11a60c6c4b3891b27c21df24b3c97f14ae0c6c4e3897f07f2259c362823111a60c6c5158f0914921cd41e693d51352183c75b93d714613c26362897f11a60c6c132877c92cf27ec362897f14ae08c418d87351432259c48d83f9138e25245158f03a602242a4e3c3190ef9259e4bf88d327c24f444e8490b87ee022409381e88efb0f5c4e846c580fa01fc0fd890b123625fc1fc8f091e06234c18d8735149e1b14364882d115a37ec3be8967146216ec74c496780fa01fc0fd891b27ae171474c477d80fa01fc0fd891b1e063c2452786c907f21b1439a882d115a1cf43be83fd110a20f406380c51432049c7878a61079a1c1451889a9058e5532485c07d00fe07ec18d8f1b121624044c68f031e121b1436487350e7a271c4b38319126a0fec41688ad24a1271e39a83f5235a53da485d2fb00fa01fc0fd93a727a2242c4f189c71e063c241fc81270d8a1b2478793a7138e0c6c39a96f91f5259cab7cc0c7018a1c12b4cc3d7138d53de39e92518efa0ff4b6e4f1ba74e01f403f81fb018e03144c98a85125628947818f1b1e113ea6225932a9e371b2409387011e1d3c3637192509d333a647864f09810601f403f8f1b1e123ea40ee8e949e13020c03e807f1e363c2247dc3f711f5494630384572e99234e98c831b11a64c6418d807f24a14f461eb831aa4a357a492888c5079a232a928c3d92df1376e36e93b7018e031401680190e1e1c14337967308be4ef4b7448d3ae66234c1ec8966945728144a8894091ef1b5c782431b9bb60c6c47b9319133238544eac3cb137d0c6e6ed8a2b142227549d38a5d2e4a29c418d80c7010600b492884730a4616eca7b8a8ca4a302e49284a2b93aa28ac3039725018e02e4935853e9457020c88249d59bb60c6cb9289d5225e17f4515512f818e030c041807f2d3128ae06380c3225e18dc2c98a11145629c405c802d0032117c92893d0a25f020c03f85f70e62569a5f1cbe30b0d27565468a2b14e229742a386130e6e0314061808100fe38541f583ed137e0ff420883750e5e1d2489789d5115a212c9f985db2b1e24c4361977f12b5376e18d802d00520064015911d153922f603e807f03f6020445e8ddaae4b0c6c063802d2e4a4f3c2395725952a4edc508972512b62a3418d8fa3276a24c4044978f14ba125c98c97972f3318049705797933224c4041807d005200645158155024e39cabc7c0c7005a01fcb598472ae4b5c9418d978f152a5e5637083630e1d5e3e350958eaf1301fcb295725863600b400c802b00522a7218dd31906355c3e395872f0d5d564e1af9592a77f0d8c9df4ef5858e0b8218dce151dea26644df831b2f1d40fe04484c8863740fc77a89bf13321ce4b6e83fd27e624c41fc831b0632256c5468be50db21ba4afec74927210c6e18d80692dba3bd4afe8425018a00ac17082cf018e020403f83ed0cde1cacb8755fda5f62a529f9d3b504ae4e86217939786be005281fcef5133226fc1e588f69f470314061808100fe385420883ea9e27121c81f4ef5810201fc3b2872b07d922f60408f031e263bd40c688bc9d3f3a7c0ec8fa29f4f1b8c9d0431b9c2a0c6a74dc7050e1d248636e892094ff1a547244a7583b23a6a18dca7f063619bcac78a750cde031c040807f07da1cac1b6970e94eb031405c8373098e0a9488e9396863729fc18d808100fe29d41f6431b80fa02047d386e505460c6a7d3c2d72632031405c8fa706e61b7434187270eca4e5a7d3c08100fe0db41f695fd152929fe040807f2dba0ff49f99319277e0fb43958765151a26644ad8a7f0e725c92783c0c30821383e7d38f0694eb29d43958e0ea7e7031c040807f0cde4efc98c83ed223a1cac4cc895b2e1e1ce41fb86dd2ce61dd497e844b0e2e24c428f84db27e6284253ac0c5018e1c1401582cf2f121a5453a53bf80fa02049df54e78e56539abc9c6372f2317e42fa4e158702569a707c76514fd29d606280c70e0a031401582cf010638540408e0f1c3a1a4453a4e0f9c1e1b2470e578f879227c2bc6c2c70d6a1cbc1df5319810201fc98c48158f5a20549d6578b8aae17dabc4ce490d26384abc3c18f1c014b7637192dcaa8f1b8c34042a18542551abc2c13102d616ec0d9548f8c0e115ca47856caf071b9c85056df806a073cb6f46238946188c2f755338dca1174a995781863603bc04f429d8ce60a742b6577f87f620b2bbec63d041a091abbdc5eb21a15de612f865eaeef1e3c035577589be4ada67ecc5d07ae33f2bb8cb83024a2d7abb7c35b05860b82ba2d3790e195cd637d975cae0711c42d95697843647fa1b0c361063959f62c990de8bd311142f484b0a9ff53fc01a55bd85de0fb2ad8c04d0149564e15186e50639563e15195738dca1a0aaa0c0f304d554ee30384570aed549eba28034a6f314749bc4ec1844e3b02a74c5fd0bdd533e02c805b00be37baa65c77303fd0d361a691e4a43f15441c081cf243d52562a7947f8eb605c42d8546b8c2637ea881c7410c22440a2c4c5450e8e470c30a8588a8cb17142bf40eb8bf218140e84045808a03aaa2bc04f264d3ade2a78eb6a89b4ef430085b700aa15da88ad0fd0a8a44529d8c54d2761512e0b881b2a893) (ReplayFast.packedGroup 6 0x1ea4736816307620ee42c0886ea7a303d46e180fd090a39d29dfc033018211d29ccc4f709f213ec7398e711cf2167c7cd537984120ca4913536d830a06340bd8e5e85cf0c8417b82e6a6bb209c86b53578f524d5c1d283b71cbe06440b15357a11e4d06738932b890e39ea984c4fd1ce94a0ebc98638a4a3489c73352058fba43a41d68162a35b003c15a51ab8d2a39ea897c06101ea03526edc3a5076e376c72f50c3890a39d4860c64f1ced3fc607e8f7b1ce93ea610583250f35285650a8e769f4f02ac27c84f709f613f47388e731cf239f40418f9b26f228c47354a15944a370c27a8171142a39d427c8e711f4b49747bdc48b1cdd28565128dc3015602d427a817102da06143eb8e710a0a285473c47d7874a49749a884731cde1a2c3ac9299007e0ed43eb8e669ecb0c8c1948e6b240a39a27afc51114293d3652783491cf93cde8c793569e5f01948f2806b1cca00dc140803f006a463c7374f23a47639bc0d586511e4639c4079922f1e5e11f473a4f2f8d2e49c48604f23a69a164c88e85d09e37081410482071cbe39840d18597022205f2788c421048d3c3e5128e5e9e1338149b34f03a1ae58da527c505149e39e2779ce051ce938f600782b29c0b121423e8dc31cee48ec7374de788fe39ba6edc18f23112df616b8e6495db0f8c7344a8580f251d2534c07900f639a4739850b26bd295e19886990a0e1ba41588461009203dc73d86b3027e11fc8c38e6f1cee48ec0d18e631cbe039410483ad112d294e2418e7a949f13fc27c8e731cea020c3d34a4d8d2609d4524c07900ee29067348a3787c6398213ac32300ba22648b1827504f60bd4b428e6882c310fc28980670d2600849af8e6904f6468487787dd05ee43a473295cd099639bc2468dc3214e227c4ff90eb0b02155c0c28e5f2ec60eb408081609463088428c80671cf6008451892b501aa39d4079848f1b8528c63558e670d160d241a18e6d1cd246848dc87f5284928ae1a984211cc5286e1148a1b0302165c73b4a1b9436370c512c1a31ced286e11484851cee39d42cb8a198a1e28563278636941b13e42838e751cfa435ca068533254927fe85389fb8b3639da218c6990862141c23549f78b4a27ae3bc8e7893bb277471c84852089277623e84811c9d25b64b689dd07b20f5467549dd98560f6c62545a39e463cbc17b8f368b3316642c787328b3f167c2d1915493a338140c88f64938f1bfc17149c399f22dd40938c3a9353565c989498982f21d6c2d749838bfe58224bfc6ab26e925e630584e892e706640c88f5e92db2c2456383d715d925a69b68f4092cf259c7a684b91ce9259e25e84b51ce5253e0c681629297040c3fc494982e2172a4a3c05502a924fe0b3811a92570fd4a91492592d23dea48fc3ed044a0f9a32cc6591149246e5538b7d024a2d6245bc8b70e1d176e2a393090bb5234e31a912f01a920be2a685868fdb3bcc8d58de68efb121423e8e3c8d8b122482944d18b92170431744a989a21794254431b9ca2121c82a41e98dae294a010c1e9277e1b1418d80210d76253c26382a51f4a1df436c9282804307a436e974f03d20c6cb9c86c5277e008414787ed1e1a20bcb39844b11a520be417831b0d760f5c4c447ed8fda0c6c3629398922f153cb3747ed805a1fb448b866f2cfe5ba248bc31b0d8a07a4b9c93bf051e020403f882f122e0ff4b2949178e6a0f5c49a898d271a2622417c9dd06351fb60f49739018e031405c802d0052006422f81552ce61c143f68ddb2d911fb60f486dd003200b422f802b005259cc54e930b052a0c6c3629739277e0a3c39a87ef0fda0d2c168882f060a0314063870500420c6c04188d3122e12e40448f111249245e4b683d71385234eb23969912e51b160f486dd11a6031c0628be506da4ca49e592fb0eea1c14b3984db114907de225954683d307a498c831b132627ac03f95e9146107a618d931907ae264a010d319004104ee09d96ca804301f4014801900fe1b1401081f702aa3fc40f4482f863624d43bec3d7127d07de9d381e992fe0c6c1e689a901020f5c9a289d080431b14014801903d200840aa93a714ad00860f488d30d8a0c6c12c81f704ae1df44c98fa70636008446941e98d8a234c18d81e904b207dc12b912f0efb1df44bf41e98d8a047418d8029003205549d38f0d12fe271c48d83f913f608c418d8949145602240f487c90e6a1dc2362c31b0e6a020c03f86c50462259c50c892b141a28945158a4911f620bc2ab85f70c1e245c48f93d51305247e041807f0aae17dc3078a2b0636290451593a706361cd450d89ff1e06252a48bca41123d23ee48b83f911f5245e48083fb126920be18d8231274e2864506892b144a292451b8a2b105e251c4bc482fa74e245c4178947142920be39a8127105e4f4c4fb4917922e251e30a8a40905f049c4178a611e06251a51bc983143628dc4ff891f1296151409393411215290639a93d4944b030c05c83191499283649585f925c124ae50c88d30636264c010826507ae27aa010ca0d150a1b5c9d38a2504621cd45348021148215141eb89eb04ae24ac1fc95d48043283454286d70042020c0168019005601fc2ab939d0bee24ac30783f927a929361378a4980fa01fc9ae4a31879a26e250cca1900fe020c2fe85f300fa430c3719492943317f49db912e92cf))) (q (ReplayFast.packedGroup 6 0x398c243821d1ce2397c355880f1cf9201608380d1019e038424691e51cde121c7328e771ce21bfc355925d1cfa166c4078e5e820f0b1c0838dc31cf61234737848f090e201473a541d80d6038c24684871cea39bc402d0b51ce111a610e821b1cbe46247304107858e0e94102801905aa0b4c2348e631cca397c4078e7d0816041c0d888050f6246240b18e610b0208949ba8e6d051a39c2402c80f1cfa39ac16383a5101a20149598e6c900b0344b2141078032398c73584211cf60814083858102c61ec440283dd0d762bd2083c0191cc639ac21080d1020e39841128227084e39e45788585119b11e473841078032398c21080e5020e46248b287b10c7620141ee875f0ba239da234c2c7074a006473182d51cd6108407280d1045246641da83bb02f205b473688cd15e221bc4688af51ce211a427654158322370a9ffc18f1cc54efe115822d0442397c2cf8e62a4b70664731821d247f064472f4f5f8a0e14242818e7115b339e4b3e8e72901f2b6410f8225045a398c7308e79101e01dc0c6897f1b852b6673683331ebe006416a8e631cd6063c20e80e507560d4c3fa9195231239843bc8ad89ebf370c0c88e6d1ebe398c11089ea9ebf167c73d480f844a08b47308e7900ee203c4bfc50905aa39ac19380e5084250743c58352901f08b473c8509044a398403b820501a2370c06f88992c6a203c73845e9875639b22cfce6d0756167c73e8dc301be08142f48e65007a462c0358e610f1e089c3d48e79129e16042c2897f1ce13c0e2438e7095b3089c73c434d9b8639b420e832501be2b64732834d05ea0bdca0a8e688b3f370c06f859f1cc2089c443c9eb1cd917a656c83a51b86037c736820505a239acbb4919e8b3f39b444c859f1ce2141c781459f846205640dc822f00ee22640688dc31ebe00cc140859f1cca11ec356888722aa140c2f48e729ebf39b444c8dc31e0613f42818e751ce63d7c732803d0756462a7afc43f01a203240108dc315b212347378057216a3b2cacb86a528ee11ca56cc23102b239b41688e6b084e06b420e83ab15b13c0e0838077040a0eac3fc489981a202f406780c91b8602a41968333064e39a47368e6b05124ffc1148225045a398c72f8e6126b639e40c682d11cca00f4035918b0f1e0e943d482cf10f252742c08e710d4a4974342480f80ee37549068581007e4974737432b80b20cc434988990f360014bbb416180ce008406a935f063e0d1419d8e691cce39ac13d923f056a03843f0880f091a123c92d8e6f1cea1b247398161215100961448e6905023994015802506561aac9df8f031ce10cae1448e69050239942c08033005600949578e710b0a39e473b851d21ae08b419592a31ebe03fa957c51b08f548861968e7d064239ac9df832aa35708a40c1515380420c7c43d8e7105aa441e2438dc2a19303e49104a1981c60664bbe4869890a39c2403c27723560ada146c28d09bb294c73a434f80120572146c3ab0032398c0c78209051a399c13b832f0566475c3ee8e6121d2058c2c085851cf2089c50c428d81ee0eac00c8e6308360ff40ac948d1cde0b54735842709ba0d3c146972317660bdc8838e6889bb0c941d5841b04120bd48ce87f1100e10021a7c0e50836082402f82950d06531c36e84dd1cd214ec27a9152852f0eac72f401990d239bc00c948d1ce1006614b801905aa39aa00cc2970032067c3d090c91cda4abc20c834ea55f39ec737850d0fcb122473a434f852e0b4c73290c91cda0c9410e80f300c21dec73482f704f20d3c3f295068fab194c31b40198032397a35ec7791cf9006614b90c91cda0b5473583ab00310a5e0798e670d7a39dc0d594dd1ce2507c865889f1cd2007c01b8e6504f64a2c34591a10fb21f5414b82f7255e39aaa6ece77247639bca46c47f1cf51af635e8869a47639da3d0c04b0f411af673b8e7d1cde39ec733869301e606aca6e8e65284e11fc24487e11ce239d4434850d0cb61af429c875f291953760d591ba8033006473b50c9abc239eca6e8e711c0a39d48648e76abc3012c73d94dd1bce39c2a6ec06101e6087c010834501aa143473a8e77247612247375257a4ae058a957d23b05ae1b3a791c48d08ea10dc7374019842a0c9420c80191b8603840c892af233d00661a580f303563c8c44f91871cf2006400f94dd01a21de423a8e7d0d560b6aa6ec06706961de473e851b2516035416282daa83f146c079806101024ffc1a18e6d01aa488419782050436397c73083af283e1ec4406917129ba399416b8e6b08321002a0fd41f0b0239dc865801f2c1948fe01086950d2639c491f8e7ca66b39f43bc94748577085402d83af00161e7c8da91b9001e0aea005c00900164cd2aeac07904f650baa91c31f06720cec7338e6d04f60ebca7bc2bb0f5e507aa49ce7d0a0e142473894759cf24f862c98e76a7af08241058e5f076e39b29dfc0790d5639c402f80d7018202f405f80b9277e370c07b80f3225e39d47318e6b09f20c8417b916327a7083473c93d19e3639da9dfc6ab26814e661db818326f3044caf0432b81ea370c01e80f91cc603f473a80d7017e08240c693791cce0cac27b84f9273239cc73882cf1f360e942c0806b22ee253a195c0d701ea370c07c8e6326f2399c0c68209007a01e406080bf27a239c49df82cf074a01ac443878f0656) (q (ReplayFast.packedGroup 6 0x39ac16a8e7b1b86454c50cc48f1ce927fe73c93ad1ce5205640a85110a3639d44f2ca531ce1274e1c28111076e0fa240ac029063e008c194803100365b3440a870511331a8cb89481580620ca418f8101004a04542af81190ab6397c2588e611ce61c1434586ab1ce2205431c8e7886530c7c0118029005e0094733833106460ca473e8e6b1cd2226417983570e01226673383311cfa146c738802309ba221e1988e7d004a14447b248578a2e4e0a403c3310b0a1a64a7b48059cc608248f8815d1cda0e948e6432f842a016c083878f00121e6c19783251cce39ac16a87e586aa370a3d9c03d0f270b44732469789fa0ccc3cf434f8a36009419e912f0023008473d400d9cce09dc738917f0fba1f848b890e9103a00340088e790b0a3c3a008ce671ce209dc8bf87dd21d246e42838331030a017400c8e63040a39d40838e7703463c6c72f879f075a0d3a006c50706621a640c2805d0032398c235800d00221a5c73c82051cea041c9e887a28d2f0614a4e8f0e8c3f0cf48e04469834246ca195c2d50d65081628780f71cee193c29f8061004a39ec01080d5040a0d6c73542059cf6081428780f71cee193c29f86970dbe0d2c387420580c2143c07b80250042035473b864f0032398c78d81cd1ce20d1c1a18e671cd218dc34a91a10b02165c9028e5e839b39ec0e684371cde1f940e6843f086e009473b85190b26193c34b863121661b7c2fe84f0839b14649f08472815b0ebca69938a80e345c4a0b4025840a009473380711cea041c2348dc30032398c0568e79045608b41138e5f1cda39849ad832f075e01dc0e687f90a420caa0e6c0ad1cf211a46e181cd1ce2034405e8185230e39dc00f924c815b11a46e180711cea02f40568185230e012c7378229891239ea056c0711cea11a46e180191cc618f427d8107004a399c02e8205015a397c11482231cda39841978077016e1f4420d8246815b01c473a84fb08d2370c00c8e63020e073473880251cce034430f82251cda0cbc1d780ad0d1611e450085811ce601ec8cb461f804a399c2348dc30f260c8c73582d71cca09dc73080711cea0064731863d09f60734738820501a20eb492a87b10f6645c442b82b70d1611e450085811ce6175c30f47939cc201dc9ad80711cea13ec08380251cce08141d687f888d301c473a8355891e39ea195c41b22c902b60128e6700e239d408380ad040a0cbc90d40ad80e239d408381cd1ce2009473380d100f601dc0568e731cc210fc11182251cbe39b415d858108e5041e07180e7020d073626e807188d20cac73581cd1b86009473380711cbe08a4736976d16f901c603881cd1b860064234832b1cd639ec0128e67017a05641d681b105ae399413b82b706aa1ade00f918680e311a41958e6b1cf607346e180251cce034405e82d71cca5db413b8e6d0452397c1d682b3056e201c198868b06aa39c473e801f08f21c24038853e88d307346e180191cc6009473382050fba43a440586b71cbe063c92a83ad1cc20894736832f08d11ade0128e67045239b419781cd1b861f7440580191cc60814350c3a908d3106c20043558d161a548568e70865700940e68dc306560d2c16d432b8032398c07280251cce0c8c10280bd113e061421083530fea46548dc8e770346397c1d68e3d02b9073673d80251cce073406f8e63043a086c10f8e5f1cc239b41d7925b08d2475c3d890e9000a45c43c9941d0d164e2a0e6cf0324b60734739807b004a399c1aa8e790d6e081406880c901860cac73e8e77100a12340358e6f006e497421b90b50eae163c35096cd0e65201603d80251cce1e3c3c887a926fe39b411482251cbe495473041cd887e0d5406890df21e607349c146b781a202f405583551cf214142808e711ce610fc2468e6f09962f34bb2853a86ab00947338205045608b41108e5f06aa39b22cfd27d09610d5635b8e62804b00941aa8e630032087491f8dc286ab0094102823106aa370c16a818f1cd6397c21080e50452088c1158e6d084e398473c80770b3e39d427d863d2ed627944e986610ee61c5a2cfc02506aa370c0c78e5f1cf6061405e90ab230e007c6f389ff1ce10d560cc8025840a0d543d488871cd60b5473d8dc3004a4efc02c88051cda39e43c987910fa2461473180df0836091c2cf8a190c76397c73a82231cc201dc99587091cfa2264284879ea657034405e853ea30b087414b8468910f221c407c0e501c2041e73180191b8500961aa87a9020e0814114822528ee397c9ad8e71101e057c73e802526c5221e44384210832398c10f8e6c910f0d543d491850fea1e444028dc305a6399499588871ce14cae00c834b040a51dc7368427291a4cac73c548d8456089c72f935b23e14cae02f85052ed639dc468828d0346397a443c10726561aac73e880f1cbe08a41158886a657034406782cf006611d28c2c34b020e46149958e7105c60a049b1941f1cf94cae8c2919da656370a8c2c3550f52041c067801905a6398c732941f1cfa46147348289211e39c4a3b8e6d233a0bd41795477840a08a4112822d1cbe4d6ca4d8e7886ab041c3c787f1100a370c00c82d505a6398c7358e6506aa420c734918586420bdc8c2435585aa39ac00c8e630842039406782c106aa44a417a82f31cd1507e1938352900b39ec4028e6b05a2399401e941d2986) (ReplayFast.packedGroup 6 0x11ee93980fd1cda47f41d78e6688d30a5c1d280131cbe00bc06982cf075a399a14bc2970a3239e40098e5f09ea085c2868e75020e040419485131ce601ec3fc81850182006c8c39414852f004c72f83290062006c012847308ea160434584691cea0a5c6e18019102a03dc731918704120b140c292571ccd0a5e14b8e6b006211cc2ad858108ea004c72f81011cee164c73c821702ca43a40c8880f0d16004c72f83292ece399c78786ab022e39f473085091ba911a6018847328ea041c01884750d1611cc2ad85810026397c1948101042e13ec8da80770016398473381171e1d0a5e0098e5f020200c414b833906760cdc7338e6d1cd211cc23a85810d16504c195c7af282d0a5e014802510f644bc3f28e7484eb004c14b42358a32144c73c85d71ce504563db91b904f603861d782b280270ca408080310222398403b80e1046a004c73e833d068e39ac733880f00ba045413a8e71216639e442b8e73275a14048c0427581c2004c73e83471cce0d2473683431cd24a0407080131cfa0d1c733805d0222398419e8e6b101e08d406980770652040401887d923721ed48c2879e822b03840098e7d068e399c1a18e6904f60cf4735880f069239b406981111cc2045408983290d161a9c73891970f760ad2009c0e1002639ac19d8337067239b47348e6704ea1f64195868b0752505a195c2750fb203840098e6b0672399c19d8e6d066e39a41958e71075221f2195c0e101a648ca13ac1111cc203840098e6b066e39a419c8e6704f608d40698329020200c48d487b505d606fc3649152802709d473880131cce03840698031058a11d213ac0131cce09d46e180590222398407083451cda203c11a80770652141c3d1878b0832203ca0f427581c2004c7338345067e39a473680191cc61074407917305a63992009c80f046a038406981111cc201dc194803104ea39e428480131b860cac7389265101e2a147348341298a39b2195c80f0d3252a47328a5314ae39d2009c23500ba0444730807706521e7c40b87a322e200941958e710d3245fc44b8013000a0e9423591610b0206140c0432b81c2034c012832b13f6498a195c03102d611ca13ac03104ea13f42838e75143639c213ac80f046a09d473682350222398403b80e101a600c49298f1a84eb203c5268e7a846b038406980bf0222398408a8023005202cc1098207042239e47318e6d21ae006473e8dc3046a39c42428481218639d473b8e6f2b1a165c26592611fed08d601281611cf503860888e61006203842348e71046a084c9298e78846b00a4011802501c2035411a8e6326ce179473e90c91cd613f406b89eb1cda0cac73381111cc201dc2cf8274846b179473e847b0469286e2d290a68b3f11a473880e10062499211ac1111cc2081c1958e6700ba04447308077065200a4011802501c2035406b80b70f7208d473981010062167a234c2351ce6179473e80290046009407080d501ae27ac736832b1cce04447308115065200c434c85071e12398c1038a1b220d08d62f28e7d0a0600a4011802501c2035406b832b1cce01740888e6100ee044c1948101164239c423490f5046a39e2234c5e51cfa140c24a80290046009407080d501ae0cac73381111cc20454194810108d24a0c73c4b218bca39f41958e670d322c822f2c0e113d639b408a8113022200c4b2187010d161a9c7388b211ce6441c258945f0bca1dd2590c0290046009407080d501ae27ac736832b1cce04447308329020213fc2348e791436081c7848e62943701dc44b83a5143511a602e8077046b084c05b87b9275903868cc89eb1cda0cac0888115004a041c8568e750a1e142c2fb82351b86038406f8e6b1cc610942348e76846b39840838e750a1639cc2878e790bae143473e801903f61acc00c8e6301ca39ac73381071cea14347388699171608d416b8b21001a39928ccc1111cc2466410982071cf2398c28c850f1de639c28ccc01b2332144c2858e711cea03042428dc3144a461a8ccc1111cc201dc19484f50656399c02e80b70f7203044f58e6d0202006c73993ad1cf214642878e711cea12146e18a1b02d2461a8cbc211065204040188a85230b06fc27f91538baa12c47395107896212ac2fe85f090af215c95750b38b4a4aba856c0230052009406b810701aa144473a4f1b9ce21a64a6249eb82220ff408983e888f7044c08880310a1213f42838e791cea39c487a90a686570cac163832b076e39b40118029004a11ec06b810701aa39d4288850f13d639f223dc47b1ce2017c0888e6106560edc7368211074a01dc1948f1b1cea13e43d1880d215a106c7028e62a15b084419484009e370444730832b074a0edc736847b1ce23c6c73e816902ee008c01480252eba144473180d5083603f407b91991b860664a924f1b80be084403b8329004600a401285070f4620345298e751e3603549b380fd1cc64acc7354f1b9cea143c4f5447b86560edc7368113022a0eec399817700621a94957847b1cfa14644f5432b822a044c01782cf065639c4787c6a50d5a1cca195c115022600bc16781111cc20ca444c919d1cfa141c02f846100ee00641958e631cd6081c21080e50f461e2ca0f4e3d804a1d9c0ae81651cf2160431b8e770ca24ffa5bece7501ee441a40ac023005203dc90b43298652009440a8e7d064e)))) (q (q (ReplayFast.packedGroup 6 0xd1c73e807906520ce4735880f0026397c02d83451cda08543d288290802034c080802504ea398c90384dc880302dc73081171ce217542f5887f1ce509d60dd833f1cd201e419483391cd6203c0098e5f00b60d1473682150f4a20a41a38e7d01a6002c73c80b71cc2045c73884010b0239dc328827521a239cc2ea887e880300646e181bb067239ac40780131cbe0d147368215067e39a403c80bf001639e405b8e61022e39c419481012322061473b922f090a071c8588e74837710040dd432b8a3a4a8a13ac5152ef506ee0058e79022e39c40118029004a39d4287846882bf008c014802501ae041c06a850f1ce9002e08b8e710016399c0af880f1cd60b548ce415f816e39840dd815f074a00bc0058e67068a0b3c1f18e6900f21a2c0098e5f042e045c738858500b60ca4080802323221e94529881d1cea1eb4739818f113a398a0afc00b1cce06ec1a280131cbe085c08b8e710b0a02dc73083290202057c8da807915d9057e08b8e71215a057a0ddc00b1cce045c73880230052009473682750376035c083880f1cea39ac30f833902bf39f40af86911cf506ee73681171ce204040098e5f04ea085c2c28329236a083c35e400b8f5e06ec73581171ce211ac73e86990656004c72f82170b0a0ca4080815f001646d2195c1171ce2004c72f8101066e0cec7348e6d075e0cac3b3446b837639ac0098e5f042e045c7388585016e39841948101004a0cf4856820f232246d42358185075e398c736842501f20714134420f816e3984018807b041e39ca235c1bb1cd60cf485680131cbe085c08b8e710b0a0ca408084dc8377004c72f8217022e39c42c283290202203c0dd8dc30032398c23584dd831e4642235c0791cd202dc73081171ce2004c72f810107c639b41d78767052f48ac95941bb901e06ea107c517039e12c20ddc0131cbe0ca410b9226822b206c7b8846a816f045c73880131cbe016c1948077041e02dc73386a71cd61edc407868b022a39e42c285050f4a2074796846a822b06ec73680290d4e008c3db80b7002606e4b9f81171ce2045427f8e73141a1ad208ac0290d4e39ac08a8023004a203c26e80d50026397c10780770372016c19481010062006c3ce87b52d9a06fc08d85d5052d06ee3538e6b016e399c0098e5f075e06ea353c6a71cfa02dc73380131cbe083c1948029004a0cf485684dd225e489c6e144dd8d4e39f408b8e710a2213723dbc0131cbe02dc73383ad1cd6045405b8e67022e39c40098e5f004600a401281bb1cda1edc27a84f9149e03549b38dc310ee398a3dbce6b037639b440786a71cfa004c72f820f00ee045c73883290202008c01491b50b0a4d7473c41bb822a203c05b8e670376045c73880131cbe008c014802509ea13e406a8e7501ee4d9c6e194851cc5045640786a71cfa02dc733801303725cfc72f820f022e39c41948101004a034c1a483431cda39a41d781150f6e06fc28284f90baa39e473a8639237e156c8de46a7816e399c0098e5f041e045c73883290d32141c40a87d91cd6203c3dd83af0d4e39b23ecc81501a6045c73880b71cce1a640098e5f041e04040128337067639a4736827b2a460ebc403858110fa1eec73c8e770fb2041c3da8e75294a06fa40ac1171ce202dc73386990026397c40a83ad02bd20560098e5f016e399c1d687bb822e39c428380131cbe083c1948077016e399c34c889682bf045c73880131cbe04040118029004a035c08380d51cea143c2858e79103239ca05bc1171ce2004c72f8101004600a4017802502be02dc06b8107101e39d4735833923fa187c90982cf0a1639f473c83a51ce639ec3488818816f06e40af87bb0026397c05b833f068a0ce47348e6d1cd60eac3db40b780ee004c72f820f0652016c0dc815f0f7602dc87481171ce204040178025059e0e941c28a53236a1d9c08d8e750b0239e42af8e770a1e193c31847bb822e39c40098023005200bc01284f50a0e141473e8e79068e0b3c06a83850236157c14bc55b2081057e0dc8013022e057c2008e75052e0d1408b8e71004600a4012851108d311a473d4401822e279214bc2971cf506ee08b8e710026397c03b820f02020ca48da8e770b0a39e43fc818500b61e8c406879d0f6a13b420081bb1cc6104c0e9922c8f6f045c73880131cbe01dc1078101065246d473b85851cf21fe40c2805b0f4620343ce87b524ee48f40e984ed082648b473142979cda06e408b8e710026008c014802502be0d1c14b84f509f211a65be80d4852f004c08b81b902be0d1c8568e5f041e01dc738805b0652040405b90e904ea1d9c73c851d1c79057eb9f970f0d5e1cb408d41178026397c02d815f08d20a5c73381171cc2083c19480770f6e1e743da86ad0d4a0404018801b004600a401780252d9a5554787855f037e08d4879863913fd1ede23482971cce0b140118029004a035c08380d50233143473a4117822e046478747af80260eb472f46a786760d047358e69101e2a1214bc0131cbe0eb414b415f852e004c72f85e902be370c27a8031004600a401286a701aa0d24a498e7d214e4c22353c0f7039a39d427d8e7882bf004c72f8191015602cc27a84690d16004c72f8329020200c4239858102be43a4bb38e670d56179673e859f9ebe39da23dc0131cbe008c014802508f511a6018846908e9) (q (ReplayFast.packedGroup 6 0xcec19b8e7d1cda39a4349820b0b3e2a12056ce7b004200647318061004a203c0578e7501ee02b428680d5063e081473e820705a6399c02e869308420edc0e6941f1cf21fd43c5850923724aec3d142079cf6081473e802100c202bc73a80f7004a02b428680d5063e203c1a580191cc639941038e670ef60d1416284271cd20c5421083b700f20bdc174893b22c61bb45e842079cf60c7c40780191cc61a4c13b82b521de46e417b87f51cd2220c1a08e6c840b00647318e7b004201840578e7501ee0094056850d01aa0d2473683471cce0d0c734827b063e0ea415987dd10164aca056c0af1cea03dc4078e7b004200647318061001600947388207015a081473e851101aa0d1c1a183491cce39a4736807904f6468420e820b285e1f7427f85050fa239cc73c824503a6528c3ed8e60840b02b473880af1cea39ec00c8e63064e379c8558185040a39e410684310fee0eea056c0af1cea39c41038e7b0c7602b40c290ab1bcd081e07b8e7b0042018401286950d22399c73e8347238102b673880ad1cbe02bc73a80f71cf600840308025048e081c03c807b027e39a4739850b01aa1dec1a186b2848f14141028e78840f006473182071cda0c9402f880f1f521fc4218420780be03dc4078e7b004200647318061004a29a491b8e7d064e141c21887f30fe220943cd820d040e39e473090990a1e53042ea935f1ce621fc73440ad901e0d2c00c8e630842091c7368427015a0b4c732828d1ced02b673683ab0032398c10481591cf6399c1de8695133a531423280ac848f00647318209015e39d407b880f069639ec030802514d2091c73382db110e1a541d68a571e9a225a123c02500c203dc5348e7b0042006473183450f4e035473c851112fe39f2057ce7b0032398c0578e6708420cac72f8209031e100440780191cc610cc12387cf0fa646543c591291106507c7348e6d1cfa423c1f18ddb1cc110ce00c8e630c7a073473c432b9cf628941958400815f39ec0058025015e397c2418e71285239da218c80f003228aa057ce7b015e10062418e70815f006473182090646017440780af1cee47ac27b84fb15b102be03d8e7300ee398403c8e69015e0c8c40790df1402160434582bb02bd0eee4078f10876f00649e98e62869b0f8c213432b80160094194c9fb02f90ae69a68e76841f00940b291fc837739ac0dd8e6d2f12083a13ace6b010206ec736820f83324f5c1d2880f00160e049598809101a1e448cf8f2f0776397a0ddc19927ae08c41d2880f00d2002c1db83b90762397c0d6919f0f1606ec73488bd1e5e1e3c3d49189146d06ee210880f2251059673d80fd1431057e1f18e6c822f42d47374115822e05f205bcdc31e06370c4078e6b067a39f419d8e6d01be398c05b8115022f068473b4115801600944fb817c816f397c4078e6b0672399c19e8e7d0d260cec73681071cea029c0c880ad0b021234a648e6e815703f430f40719b8602ac05980b5016e00440128071067a484a05bc06524a101c67318dc31cd6004c27a8025016e399c038815f022e193c96281150e05045e1d28e631b8602cc27a80250c6e18d408b85810baa4d6c73091df129d057e6e18013031a0d3208bc4f5004a057c31b40719cc6370c05b8e6709ea009400981170c6e01c40afd4c11ce613fc9f08e7080e300949ad80711cc1045e6e180250c9e4b1492381158d56497c73840b7815602cc05a922680e302cc27a863729b616042ea91df10f1004e1a383491cce5214736400b822e39c405b8e610016141427f84f91cf239cc73a90c12981002e05b8e610026397c1948101004600a4012800b1cf209d403881151cfa083c28e80d502be39d49b3922501ee398c7358dc3031a52820afc071001639e408a8e7d041e057c13a80131cbe0ca408081651cc6082426e4165822e38147384115822e39c40dd8e670d32002c73c807102be09d40098e5f0652008c014811504120cac731407184ea06ec73381171ce2004c72f8329057201c42008e7d0d320aec73683411cd2294c8d08e750fc220749c384311ce642a4737407181a609d40dd8e67001639e408b8e710026397c08080a7020e203c73a8e6b08f60cf419b81651cfa39a43d8869900e1100613a81bb1cce004c72f832902020d241a18e6d1cd208541d7920a857309d40dd8e67001639e405b8e610026397c19481010bd639cc03d82b9080239f41a48e6d042a47da200c2b9016e39840058e790bd639cc2ea82750376399c08b8e710026397c1948699057610cc73686c9068239a215cc0d304ea002c73c80131cbe04040538107101e39d4735847b067a0cdc0b28e7d1cd21eac412840084eb06ec733800b1cf2045c73880250b0239dc13a8107101e057c73a8e6b01a6193c23d833d066e18c473e8e690d32505c8fc840084eb045c73880131cbe39dc2c0800b1cf2008c01482750412398c15c832ba56a3bca15cc0d3254509d60098e5f0376399c1d680131cbe39dc2c0800b1cf20ca408082751cfa083c19593ff0ff109d613a81bb1cce045c73883290d32225c0058e79016e39840118029004a01ec73985150bd6410406a4275801639e405b8e61004a034c13a807b1ce617ac31c42758376399c0098e5f00b60ca43cf91b904ea39f41a191671cd109d608b8e7106521a6415c41bb801639e40dd833f1cd2) (ReplayFast.packedGroup 6 0xf40548e6e800b00346e180131cbe06440048005014e1e3a002c01101ae00346e1806b0032000400240a7a3061ea40098e5f250a495452040198022004c72f82091cc64d9c10b8e79001a370c2458e6f1c0a39c49278e76800b006473580131cbe004406b80c1001a370c02c879f22c251e48dc80050b020ad4233868b119900660098e5f0022035c0068dc301f2398c10492268013004406b800d1b8601640098e5f1cda0854004879f237246543cd878f003203040128e6f014e399c1d7889701c2041c345800f090a504c73885812489029e00c80131cbe39b410a800d1b86016400880d700121e6c3c780251cde029c01b803d015339941408011017602e40068dc3001600d421b9340814f004c72f8e6d042a00346e180590022035c0048784804b00346e1803f0049002600c8e6d0026397c00880bb001a370c005807900f600040048e691ce6029c732828311d239bc012878f0f5206448f840258022035c0068dc300160094245806b26ce02a2053ce6d001a370c0098e5f032200346e180090026397c10a801101ae0eac08b40198026397c73682150022035c05d800d1b86002c1d280a71cce006403c807b001239a47398289022a39bc4748e6501564d9c731818d022f05748bb91e4822b00440068dc3022a39ac07e848b1ce9045600c8009074a004c72f8215002200346e1822926ce398c0c6829702b9041e00880d7001a370c02c8e7526ce03f473184ed1cd500660098e5f042a00346e183a500321e0c73540ad85023cda00cc0190021029e00982b10779006600681651b85004e009800d1b864d040058025002203040068dc31cee041c92e80191fe203fa00cc00b004a05f40c281830022035c06080bb001a370c07e87d71cd6429c9a88f65064a19d43ac80191ccd00460058025015a39c400881170a3239e410682171cc6397c0538114822f029c08b8e75015a39c40068fa51b85029e00880ad1ce2004c72f821728e9004e05689fb1ce1004608b8e75001a370c7bd81191cd2020400980ad1ce2019c05380111cce0c8c0068dc3101e0164012843702c21e7c03d8e730a264d7c06a8e6d06864cd486f4161823239a404080ad1ce2019c012816126be03542398e6d06864cd20b0d1b9001a370c02c80a7101e004c0088e67064602b473885131ce601ec3ce87b50a3239e49c087f106a6104c06981191cd200940b08e6d08220e941f182b31cc2003c11a81be82c3029c0088e670646203c0068dc300b202b473885131ce6146473c93810fe2509208cc1171cea004c0568e71014e00447338323001a370c407805904f62a1424f868b0fd2122c737843714024a2c7398e7d0d920baa08bc013015a39c403380a70022399c191800d1b86203c012850d023239ec01080d5068639a40b08a850d16123408b4161823202b473880670a1a009473d802101aa0d240e641199cf60464739807b1cfa02b4738850d0026029c0088e67064600346e1880f00b2009434981611cda073495c889707fe1fc4a0f41cd9cda143401282150432082c72f8e791cc616943ea4119815a39c4500868b1cfa046473680ad1ce2437c00980a7101e004473383230b020aec4fb8e5e823302b4738843f0a1a004c03380a70022399c407802526be39a48538a010d16575473b859b2cfa397c10b8e78802739dc08c8e5f09ea02b47388067014e00346e180251ebe39f40e68e7909f6140473a8e732336280400986fb2462398a0e6cf5f1cfa046472f80ad1ce2029c407800d249e164c73782291cea01c45189374823302b4738800b004a0ca40568e710016009450a89fb0305041e0d0817c8023004405bc0ab1ce902be15c8e788023004419f8e69068e39f4053880f001a370c73d80af1cca0ba43648e730a4a123473740af9cf60a040068dc300220314032800b091a39bc02b8035086e3c0a008c011015a39c2008c0ab1cea0194012850d00220352056c00d233902ae00687e4814f029c73540a9a6da398a053ce7b001a370c0128021015202ac7338065041e02b47388691014e39f2056c00d1b860d5408c40ab8152008401286930d2a39f4738833d06a102a6054800d1b86019c78140a9815239f4010800d004a02bc0558e670d6602b490080d51cd202dc19d8079234239b48dc800d1b8612347378e77249e3d7c9bf8e78815700346e18f03001a370c19c8021004a02aa057c00d1b8602b4781800d1e46370a056c021001a370c01280d3090e39c4055c87b143102a6010800d1b860094053c0ab143100669cc8e6c801b39ec0108061004a02b473580f5015e041c73a80ab1cfa0034286887b06760d6c29f8e6d0ef2430473c400d815a39ac16b8e6505aa399c0128e7b0042018405781071cea02ac73e8693284e1f7440580a701520064731800d225e0cec3508e6c801b39c40568e6b05ae399416a8e67004a39ec0108061015e041c73a80ab1cfa1a4ca1387e1103a002c285850f1ce639e49c387ad0b02397c006817c815f02b473582d51cce39ec03080af110e0cc473a8e7d069e1002057ce7b004200940568e6b00c202bc73e80ab069e100473a40af9cf6008401280ad1cd602bc89784f505aa399c02e82d71cca00647318693284e46e40e693d30f3d073673d8e670d261ba403d813f1ce6144c35940af815a39ac16a8e671cf60064731831f067a))) (q (ReplayFast.packedGroup 6 0x19d41168651175a4b5c61b83631aa919d62f5852f188e5e6462a844d0b5a320430786750d4231ac3108c610e7a445423386a7803231e2350c98d0bd614b44c5867506ae14bc623979918aa11342d68c810dba183ca5688352116597c6fd46758bd614bc623979918aa147c2d68bad0ca31134640873527f218c6b9c8b5a8c3f4fe4a388bac8bd71b7438685ad19021b74307898b131a1ba428e873d1bf622bc422871723ba5cdc3128629045a31ac630854d0b0e11841b68c3707a230943ac978c8bd34f0c41645e588ae59ca2d6d11d0ed6193c36e96630a3a477207cc0f920a516965d683fb002a2d6a2cfc6e506be4692292c12703c51426a89850919260f5c66d450987920f346914507879a334a282cdaf0dd636c202cc07500b20364a3145038eae16c2280c6690dd61a7227fc62d13050c161fd8089212e0c1227ec5ff0392589227cc6e10546131c90e95de89ef14447d092fb01f60042276c6db2efd1376ba28716893f196c45244398aa24e9c9de85b70c425acc94f944d02164da421c85250b5a198c8bd94eb070259ac500449b8cba42dc32f447b8cde59ba235c0550ae643ec0a9446983925a1a232c345059d111e2e1876a886701140d6443188060d22200c5fd28090efe5dc81e117f50eee59a8d870b7635b21dcc6eb0d990ede01286b0875f182410143558a3a590a1a9c18d041246da1a8c7070ee90d3e2cb91e086930e04844433f80ce580a197ce37096e38d2195ce811f050ca694c8472864f00bc01992dd19c10c9648d83250246049c5684325961e0484629432181da028a184c19f07790be60ff804d03f90806029804f04010bae05c80c304dd0ba6130915085cf0b0c204954c858b189c331850d0b650aee233962d22950ae630081430af21cc42a98555214a0e8215ac6e120190ace95082ab01610aa608581d08437042c10d81d0813f03b4026809e852f4a6423b428d8ee60db438b40b585561dcc05a92d907410a2616396ba850355d465f427b8c26287213ccd3b0db6300a13bc5231a7109d69508684848f111c25742458dbe424a088c4032bd204441e042358a9e154cb74422982da0e04ab242198dc20d9c38b42158d0a1cbc1d0420f88b252ba103c67508de1aba024c053009206ca102c6e7063907363008664837f00c400f814c837b06f4091812516b906f65c0812118ad06ee0b28b7b0242313a0b2c123024a2d520b0c0830a2a4dda006c00d1d9a3ac417b8ec480bf2e6c0908c8280b7016c02f8ef882bf057c77d81971be1057e0c581911bc104666b886151b15045e5ff8d8e822b184c6d04107820e3d9c0c88e06820f06640c78df481ff43b431b40f993ba122c72140e18dc21b9c29d40ad80ca02b206ed31b13a1035e2a7953a816f16ec96140b588aa11742ba956081670fec36d95e281530e0405440b18dca1a1a057c6092d3d02ae99e81ac81534b0497f8ec12e3d029e116863680e30aa40a583a080d703c404e40378e6e1afa012c72f0e4e0efa00cc6e5054651a2009c12b00761d32008c34926f5001e27d80dd096e175c0de87bd0f7220a43cc849b000e0232006c00d20260bec7f2400d85fe0be47f0400b867a1c241b94009861200160098e5f004a17a400c8e670026397c0068dc30016398c0c680050022035c00482d11cca00f4910806b1cd21e3c3d483e306d64d6c4024009801a00246e14025801a370c01280099cd600249a040258032399c00280131cbe00440128e6924421e4a012c0251cda006473380131cbe00346e1800b1cc6063400880d707c639843d9918a804b004407e8e750032399c0098e5f001a370c0058e63031a001405a80b101ae1ecc035878f065e518200cc005002202ec44380b6801700449b3800d1b8603e47358869001300141928e6d064239a41938e7d0646399c05880131cbe004406b80c1017200346e1800b0d56423c1d883b910de06442c08f2f26ae1e3a002c0131cbe004406b800d1b8600140598009014e4d9a004c005001a02a400880ff003239cc73180371ce2004c72f8dc30012399c012878f0f52460c86f8a010b021a2c8d688788033004c72f800d0a06140400c40259cc6002473380131cbe00346e1818d0152004407f8071000a00dc73880d700d600940018e6f216a532434585812ece43a443c400980e2001401b8e710012399414093630bc900260098e5f001a370c0c680a91cd6004406b91e50f1e1f8c05580091cd102ae3ca878b015239ac0388005006e39c400880d7211e39f4a0f88830826473473640a9800a02cc0098e5f0022035c0068dc301fa39d4053c0a724a101c600280b30026397c00880d7001a370c1d280711cce02a407c8e63031a45e2054c005074a01c473380a909f639e428f80371ce2004405d800d01fe4f847d340a98026397c008800d1b8639d49b380fd1cc621dc7354071874a02cc0098e5f0022035c0068dc300e239940538e7526ce03f4731818d022e467c0dd935b0f1600440538e7501fa39ac9b38e631106057a053c0371ce213ec27e8e791cfa1aac15c4071806e39c400882d1058e01c4731936709f602ba038c00d1b8609d40dd40378026397c008800d09f2141c2828e7526ce006673e80711cf100160098e5f001a370c0c880190009002613c82e6800b00240028e671492004406b800d1b8601648b08037007e) (q (ReplayFast.packedGroup 6 0x31cc0ed8c370c8221741e8888d0f46309225fc36718e612fc63086150d9912fe2f58c7f0b4a32041b38c7303b630dc39e80a927f61b3444588930c261f0442f8c6b0aae17a4a9b92c10bde5e2c5ad85fd0372191c8e78c47097e4b1a366c5a5190217ac1b38c7323964fea336d741239d17ae0ed8c3706ce31cc11e8b5b2e7231fa2d2cc7f03b617ac5b983670b4a31cc93886e12882311c94d8c6b0cda315235ec34915a517ae1b38c730d7a311c29185ea8d6b1854a2245eb8d6a17ac62a836718e61af4623844d0ed21d4c2ec8c608d6b17ac62a836718e61af462387a916b61ad43d5866d18d51ad635e8c470bd63154226873706ce31cc0ed8c370d9a1ad478247ab8bfe451a3d4c44d06ce31cc0ed8c37047a191c42d8837195215a463081230b822b4a3d3c0150d431b9494d45eb8bd6455c63045eb8bd62d6c3b2836718e6076c3508c368bd7455c63085eb2dea2b4a2f5c6bd188e17ac1b38c7303b630dc11f956310ba211463586110a9a44240f08c248e9b1b8494d45eb83b630dc2a88bf50bd51bbebc180148d7b4a1c0ed8c3706ce31cc5ad823d0d7a07848998c6103b630dc1b38c732afa287a35ec1db186e17ae2f58ad28d431d5461286152d4a19464d8963083b7076c63f463188964fe230fc36b2dc9132636a932c83b7132464081db267631820edc4c91902076c612874917ca1ba41b38c732e722d6c30a96331162217c99b914f18aa282456944c98c3e2eb44c5898d0991187e30f8c6b0ebe1b743ba84f986ce31cc2fe85fb188e3154291865083b72f94374836718e65ce45ad81db03c2320439a80a90c62311c29186ef18c213e45d68fe30ca208e462a8eb715a513e60f08c810c3e31ac5f286e906ce31cc3188c470a461bbc630855701520ad4790851b09f118c60f08c812db631ac30fc36718e62f94374946b1162217c309863f0a3e13de1b693288993534427b821883b70d9c2d28f1703b631841b385a518e60ff430a91c31162217c320823125b5076e1b38c7303b6315430f8c470b4a0ad463585231e2e0d9c63983fd080630943a481df8c2651120edc1db267632020edc3670b4a076c44586a083b7077c0ed8c4683bf20dc409876f06ce31cc2598523089a13242b481df0d79076e42588370c3e31541b38c732e722d6c3a685fd18d64e7c0ed93ae8c3f0d9c2d286072f061d322f4c41326e22dca054c60f0e7a187c1b385e9186e31cc3d3877f1162217cb188b5b015230941e883cf19022b4cb7a933718a902a630f83670b0218bc2f487a70efe30dc458885f06ce31ccb188b5b0bfe262c4c683810c6202a400a81c9046215742af82f907da0bbc01a47a7986e0ff420d957d0c62217444681e10f473204af3914b18f118c61b3864118e517a663f83670c3e31cc3d1863119021cd42f4864104624b6c2d293c3105a1b741e345e98e6a0d9c639885b0f4e16942f44631988e0d9c63986312d022b4c42d88371952282462a47a386ce187c63987a310b2422cb1987a58dd22f923d1c36718e618fc28f861f0dbe1c341b3858118e61ba428e96330c6e22c406793370e0a179462a463186ce31cc623968110b6217442281e10f4e30942d293c322121c6c41640ff844203fa30fcc610c3e2b4c8998c810f4630dc30f8ad318fe318431883492af918c61b38c73229222c442f96310c610d261fe83488f47187c5698c7f18c20d9c639913319021cd43d385a50f45187e63f8c6106ce31cc30f87a50f4f534410c86e90a3e229a3d2c36718e6169499d8c810e6a1e8e8a1836d0c824f5442c86d5211622da30fcc3707b6187a3cfc66f286a1abc1a3878a8f3b1cdc98347998c0a44e414d4795827a06da3c9c5c521c11e3e30291188f1714743804785823a30023bdc6e321251d9e30297788d4f1a9c5d6474d96b60fec8628bac86cf0d9c63f45adaa7232a2008c51100210d9e1b385ad1901126e24d84c286cf0d9c97b8ad28d6b151463043678d6a30dc1b38c81048a311c9e781e118c230945fe815b223a111c63c8c5508ce151465486eda226162a35ac5ad0c3f17ac64045adae7216b22f5c1e1079e30922d6c6ed06ce2dcc2f58c370dba1cd425986b5278654841e886bb0c3e309463c85ad0e0f5bfcb3946a1a2961a9a1b3d2e10c02181430185f918aa311c635844d0a8e1c1c782965b27860d9c350470796b60fec35a8bac8ddb091462346cd8b824d8411f8ad284eb0a6413a46bf8c025d5a2d6cc370c0216b44c5898d07b6483c569852d0b8a197235ac6e10d6a23ac62a46b5aa6e0d8c350c6e10bd6187c9fd888b106e1a8484a8c468d43113487e94ad18c24a7c635461f9316263438b870f0a6a14b435d80d50df631e22f5c5ad0bd6315430f96110cea1714129952e8c3f17ac62a86010b5a1a84330851f188e1ad430f86bdad222d6a30fc6010e6a187a35ac5eb18aa180406880cf0b5a112c35086610cbe17142db8ad318c25ce4b398b5b18f21c149a886bb08ce2f94b538c368bd716b42f5844d188e1a8433a45eb8bd61a8612982512a5d17ae3508c6101a216b433a973916b617ac5d693c32cce0fec94f964718d51a86350825325f51a8661b87350b5a0f6c56982510cea311c654883d2e7217ac5b993c3110919d630196168bd70d8c37080d1019e006474d45ad8b5a17ac28f852f0c9e194c623979918aa) (ReplayFast.packedGroup 6 0x344167802f05160c9c2f483ec84230cfc08a82d5009610dc1698061103e003406384710582421c1088f0e801b10dc40f86ad08e6153c2dd90cf10ca050c0989155006a020403e8021062a003449a895b079a24e219fc11505aa012c21b82d300c2461c05c80c101e643ac23a84730d4a0b0401a855b1e1e262c432833f249e124a432c81f25861dcca344493886e11d440f8473006a156c87585af0b72124a40fc45f0dc651a2249c43708e600d42ad90eb0b5e15842b9856f086e11cc2178886822b012c527918700c2012c15f8437058e2a741c2802922da0b5443586670ab6588c23a964129ae112c23082b100d2586c75b81a90b8216fc94b811b282206e42498d671b2a04544d2449394a61aec39f84930d3e219440f4a539b5235bc88d8d9c949f10dc025806101720304acb847508e60b2c352886a8d8b11fc3624a4da096417423e90709493268409387f0883310647474a41a0b641bc241907a9463410433140e981d228c251bc07500f63a52518c0e71f8128ae072842122d128963ad85b128ce1cc44354a1da10e15f2435c86b2a4d15ee3f4857a8abf1ccc2aec55f0aba00d2195ce8106563a1425e8f929437087c137410f821e3eb24a3cfad128e1a1a50cca0d093b127457b83d9187112761eb849c942b14d43894a0d966e348c1ea8c8285b3420c16c49ff87ae31c24fdd58b1cb5106620d83fd08323a7c78a49f78f5a19824f5c1cf0abe046a4f2ccc908ce32da4eec61918b9274682690170d92410a43dc87b21a526c610682171ed126361d68f7c9317018402394fe9313155c2d74983837a2aac0938ad492ff2f145d883cb158114fe07e853e929f1dcc8c9493b81be0364751491b8c0614bc38b84ef01de22f2466c72b0e5e1ac245ec4ef297213a245bc8590c7d229ea9d872d0ad922763a286130efd225e2a780b70b761f5c3f484370aed221e69a80b72b311f4e151836305fa4ca43e9831c910718a44c4487f8dae312243ec031003e055243dd64128cd21e609385da90d30314acb886890ef58bc5a5486fa1f6251a434c75b22de26a20ddc1bb161a049c56648618a9e130a42bc8572ee2048c0908c5890af2c54556812715ad21565b883d716b120a6ae38b5e904b358463b405f80be2cda40ed00110b61cdc2268523265a191c0ee93f090371cdc39c8c2c903308f49ea48179d32205642a881516be0f6c5a6481590aa0f641ea8b74901f33cc3758cf4901b14bc38b46518ca25412405c6212c2120269928807974232ba3fbc03b289d1fd66d4951517351fce39585b08fe34ea41cc4513987212761ed8ad4887f16cc2d7843f0a2643aa21ac113235508461c382110e62019c3f496cd0af60e241c0821100aa012c23980d11a9d0eee2a686190b0d09de65080a8842316ec39782110e5611dc145969a842309dc2e285bb0b8e0614108843507760dd4230854d0e821cd430c85871086211c4258881116237ec363907e886b0eec23b960d214e10d43fa8d7c886b11cc28c84772c1a429c86f86132e161fd48828d30877711dcb0690a70fee11dc345960d214e0dd423083bb0fea36921ddc54d0e821cd430885871086211c422884b110222c442e9081086a18fc8a487e10666148c24e421188ee1a2c23984f50ac211843f88a8b07762a1c6d3854d0c221d1c2c38843108e211442588b110ba47548e187e1264218fc199821101ce4eea3f8d0df08e614640fa90a708c21fcc4038d4d0e8e1fc48828d40900f437c85384730a321fcc23b960d08c218443a387f1220a1fd46a547f383ea35fc88287f2900b105c2a047f78fea36123f9d1311a663534b7b47f18a9a5af49d842778b7611cc86f851908ee583485385c504ee07d43fa8d8e84ef16ec86f84730a32019c2e390a72c1a031c3f487f304ee1fc40fa837b070232e41b687148fe307d406987311b3635dc3a387f70fe2083c69d8523288a419c364901d05e60e0496a969c8fef031c39890770a4634ec10796cc84ef437c239851901a6031cb0690a700ce44140fa872f04ee419c83b8d990d92407417995332d991fd6397872b098e57d435847f38b7611cc06390df0a3207d423b85c5022e59cc22e94368fe3031cb6647e98262050401a47e5adba4442008c0fb002114961fc85248a031d142804111870a04423f1c32326b11f863a396328efb120c3be47b3805e1eca3eec6e72241081e3ab82068fb706a4447400b81fa002a3ecc6071a91188e2fc86228faf16eca4a43698eae29da0fac5fb06d1027e0fa809e843707ac10d47d58a9e51323e9c0f12ee91f4639b93c48f7b155cb2c47bb870a57ca3dcc43f16711ede1f996768f6b1cd4a9047b38036582a3d8c73910c11ebe39c8c068f5b17e4a0d47ab87f24b7a3d4c5fd2c511e8e3ad93ee8ed31b94aef4677870619da366c6dd2bed1af621b84410af903b607692b68d4f1cd439c8c6e8bd732e453645e98a9e44947ba81d08b4b014c89b44f98c06199225fc34325a10a5e39494e481f3277407c903a83b71c9c3978296815302a41b38c7303b6184c63584bf18fe169464084f90d761a9a054c36718e6169464080a903b61854630861318d6155c63f95370bdd076e2f5836718e617a463086410b4a320439e81db186e216484583d10efe30941ed86bc8bd317ac1b38c730c8217a49a188588bd3169464085eb06ce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5144164401791b619144ba4013804e1dac0118017002603e401380c90176170c4c2912b029209ac06e40238026160407c8027019a170c13988e2802f004c01382710199004e25f858101f2009c033806300c2008c00b812b02a6004c45c814f0ea21e0c13e83a9296e50fc7a343a98cae196c45a946d0ee909f607c943911dd004e07c8013002e17b4302825f234e5b5c3718310829f1d9401340f9804e1f7c89984bf025503363b58026807737dc0cc8f68804f0334009814f0076097c01380dd116503360a78013004e18243ba849906da033405d948280771264009836d007623bc24c80cd00260db429f80270e3e019403183d301ba10941de89b481bb018c03080dd287215cc13e402780760ea42e98499019a004c1b6853f029e019c03080f928da42840134755823a44aa1d4c03b112a053c009825f0c0a12641b6877528da033405d892d04fb25cc03380612876204423e848b2f0d053e24c801306da2a4401d8013029e1fdc24c414f802609f40a789810ea909f600b80230076053413e88b3002e008c01d814d07b200ec24c801300ca018c3f99439115e25720a7c8f300c601940098499002e008c01d814f029a22cca1c8425077a0ea24c6c5cf296d23ce00b80230076053c0a6827d932a00ec4798499002601940319439084a0ef413e414fa256297c0a749638322063c704414f829e22ce01d88958932004c3fbc36d11dd053e0a780130eab12641d4c36d1129053e01d8023002e053c009849900ce019403188f3148626ec0ad89630c021dd44c6842511661d541d48f6f0fee3db23aac8b300c61d543fb8f78916701940318061116637a24c6c013007623cc0ad849906da033405d806300c203742b98811125b1dec29d48af884a0ef2446c5450f3900ee01d871f8932004c1b68a90807700ec25f871e807700ec25fc06500c24e8a01dc013019a03244c6803b125a09942df948728060a6c307863908060ff48a488af111a0724009849900ce0194030898f1e561acca7383ed06be12fc16f403b807601942e596bb131e0f3424c97730025263e24c801306da263a4c6c4990026033405d898d06da14ec3718654931b004c24c80cd06da14fa38fc71f0026018c0308a65007700ec0954985a01e49e4b61481180ce018c03094891f0220447c54963819202ec0318061025605240a1826b139223ca460ca3300251fce1e983cd11811cc639887f2925b004c031806104ca06b2483c257085d22d6033806128b23d147a084811bc122ce1d4899a807716ec01d931e912b0f4c4da47f780c6120424281970fee15cca398efa9023122c6f747f780ce018c03089730cb63e023efc5c90e3d1e0e00980bb00ca1dac1b685c922991c7e009806300c209940da45958bf64c122c1c43b2629108e310940086cf40dc7fa86952061081604d820481971b649ec403b82861fda009ca730196019c03280632a120a5c1b38013084604ac01d85b08847018403180cb132a165446081b50462160c45a8065077a0ff41d28067131a09644ba89072c422614a4f86bb2296390c7c6915d1152225437a86f30c3a20443c18422802701841b380630196160c1eb83d511e606d40d9811d00ca54241de83a50046005c00996212d7609649048a7b14860554233858304620f541f883fd00ce01940308e431ff61f7c3bf905b115a22bc45986530ff6211440890530e3e108c071928f07311f7e03180671f1a01947fd80611c8618743ef9023293223aa1b3c06300ca032ca8483bd07fa160cb10838107861d6c01d836707aa0f5c4798a7b14861714513892d14c220d4845937d0dd62a221b3c995130a1aec8ae86eb06cd24b60318061023a049c0d682591259032e032806301960a5ca5396608eab019c032806313b109c62e194510255032e06580c90822019c032806304e2258c3aa899b090e27667cb8f769337019403180611c220eb46f5496380ce0194031806112c60eac1d48de9090e3db2138cd0712ba09c43b591330b9204aa2c1c58313cd263603296ba92e7018c03089731bda063c6ff496380ca018c1d583a91ee5233e300865c8eab0194031898d1fe5160e3aa875f0b0656cc53989628b07233c03280630b05233e3aa875f0e56233c4ec87592b66456c4b148cf919e266a4e4c5d101b9266e01d87272eb5233e39587550ebe019c031806113be27243ad899b2b660f4c4b188cf0b7e47140da936924f609fa4efc7550d76019403189ed077a0ff48ae86eb13bd27b623387550d76019c032899b1ffe1d5423386bb00ce018c1d68f908eab032c064806700ca018c4f68a4f279e272452987510eaa10444ec899b08ce3e5c7bb83a91ed9294e3b289ec949f27b46bd876493bb2d1c1fc8bae926b0dac49a49a58efa394c82490569317050c851493584c210ba3bed0f10efa391a219d34f0865221e37184570c0e5242432c3f91491207e39386848d5b18242bf46a5a1765552249c31d298d075e24981d903ae3c72249c00503aa3a9a19fc07f2a510846b5a89dd18cd04560448004801b045410882c7086e0454108800d08e603440c1811324223c3a006c2d5022a084421b804b05a60184238859b001a21948c382c1817a4902108c04b086e45b423a85a90b42034c060918702e245541674115886e0b4c0308115067e0844841916d2c8211d450080c701a6) (q (ReplayFast.packedGroup 6 0x286c3f6889f05ae14cc525c8270e29286e35d8ad107ae2bd222dc02108b525ee36e93c10dba1a0c087872f0e5a02b420483552e720a5c24981510236073c317897b0d760c9226fd73d06da2f9499485110a66461cbb787048927115c525953a88130a5c05686dd004259d4b9e840902ee116e01a88b308a65172204d73d0dba59d4010887b11e6517421b8bac86ab0084344845307510a5e087875f2cf6174a087c75f2e721b74010835517b6172c603845308b61914b3a803502d2124c204810f036606c403782d32a220a5c08d410f8926043c16b9329180e116c22980210dba59d401a81690926043c16983bd00de14ac206410f8ebe5ce4603845b0dba2f6c010845306aa172c2049675006a05a40da810f26521b746089726821f124c3af83550dba2f6c2e58c0708b6114c0109675006a05a40da80ad22da5ce4322843d2a2e043c20484cb24f6498435d8e5704220f5c5f78d1088131b741b68be50e2e10247d04493980e116c22980210dba59d401a81690ebe0d545ed85cb015a5ce434189210e4e5c8c1c28c2500de0b542498a1b0361124e36e8bdb023a4ca41fe875f0b96137c24983151d5e1aec6028bed130e2fda612c2e3036a30461b78a1a8023534410c80111e2d301e3af83550dba2f6c2e58021288e1a043978727167a22cc1c2816905860b4416981b50782087c165871698030b2c9944bdb80422f468108457110e1a0433987e886ab0d545c5c5bb01ad0d5605681710dba00841aa887b28ba114c22d9675175a23ca43dc67110f50d56056875f0dba00845c5845308b61914b3a8ce3006a0b0c844855b175a4c5c11682cb06aa598a5d6d0b525161c325c5c1710eb602b436e875f0042511c340872d0e5e19c467183c105860b44b119317045a0b2c1aa8714859714cc29580d4815b1b7401087592ce6131c3378057015a0b2c38380ad1715140e06080d104dd02b63af9673098e015c33786dd015a0a24b3f850285974084b4d82cb11712e2eb39866f08a65ba22d0c4db25c1140e3ac845f0876174c1b4820708de140c2d540ad804259cc263805708a61914337875926a6555c05685a107852df657a83d918692b661f983f515b12dee36b84972bf12d6e35186df0a5e572c48d4b4787e25a3a59cc3f9024e1e72590ceb70fae4dccb204ad995b22d62586c3d72d252bb61eb8c5e95b34bb45a14ad38836190254ed00907792a4639e939094ef006c050497b94ee3d5a204c40912f6008428880d505d203dc8f94a898a9e16d227fc55709fd2a1e008842e839b171413281cc950b1be423886ae94f7155c316950c94ef2c5c1ec8210812302f40484a6d84b607f245cc12b1171299630a873511362214420883d14c929a622590fc94cb151469390fc881b103420780d48aff1b7c48d414b8ee6192c3864137829604da228c60708b215e42bb84510fd11166303855302561fa422c857e8d471b7cb0745038d561a8c2818179076a501c8df4a578ee61992529c0210dbe14bcb0884dd09f1293e3b9870e8b431cb42d096e68b4b16942be4a4380ae304240cc3f510311e5612c879494670f645974a278702100cac095e8944b5b3c63a496f92de340a2c4c5450c2a1d6450e872f004a0f0c1fe81590b11287639e87592dce1ac423086e90b0e471c6fd43058db60c1209bc137006927b61b5842693cf10241668427076f1d6419d833d076d0e161c297428fe3151409387f10ac9277e0dc8c9684cf099c4ecc36b085d262638f87f68573171415c480d8dbe203224dc54f0c02126a430c5b710c1126e9de85b709351886310898889f314bc27c49c9892a4a7a4ddc35f17c256823ccc25f276a1e643b349b581f612fa4d4c74d0029266e1b5835901a9008e01183bc932b02fc1a3918705b9263e0c8818b1bc9261610e818084d303040688268897b014418840178656064400b946f096a12f46e549758afa25d43564981827a182412c85c5040619948f186ac92eb153c2e8497385be0b6c025926c846b1cb411a495da47648e4956492d81de028a009c01314390cfe009833e91e7004c512455f8026157a2aec0130ab921ae009886a8af7004c2bd46a580261a9244bc013112d169600985a48fd3004c3f44869802621a2008c01300211e66009879889bb004c26e48ef8026483a15cc013057102d600980b48567004c159416180260582193c013064d23a600992e291c7004c6af48db80262f6a469c0132335230600988e8917b004c4d448b98026581a45ac0132dbd22ce00992a0915f004c469489580265552408c0132e691fde0099718887b004c21e47f380264e723f1c0132d7d092600982488893004c22447bd80261ef23efc0131d951e0e00996ac8267004c099471f802649d21bfc01306fd14a600985288c8b004cacb44bf8026585224cc0132d990f1600993da8753004c96e437180264dba1abc01325e90cbe00983568653004c885427d8026435a13ac01324e509ce009837084e3004c86c414f8026429206ac01301a900d600980348257004c84340f9ab9a17da06ec01301a2486497140cd86f20ca2064c8bd013a007c86e40bb814a4f94026857c80cf0f5c0544065802609d2031c01329ea4b04177855c80c311448ac4027878a1f8a011d37902f9005e1978dc88027004c032806105bd004e25f80f90026230400b8027279e) (ReplayFast.packedGroup 6 0x31ea1d8c35f234d0de61c09704825f009409785a50d7628ca1aacbab07f600545ac42e787ee0fe400a8b42844f0fdc00a89dc825f04bc14c82a702e200942d28021044e16fc43d8241870221aa113c0250b4a089c3718241025e089c1528378844f009409782a705460a942d28021044e0b9c2258681110622ca173c6bb18f6359c6ca8dab181a151c1fb95ae844f00943af812f054e0a8c15285a502e200842ab82272e4622cc1fe82e70c1e3c8450081cf2f150b9e35d873518f636ac606873d07ee1b648d842278aae04bc14c82a7054a00942d2875f00421e0c4358681086e3c8453d862b0f5a008417380d500de0dac13089ed07620b82097c171004a16943ad8021025e1b8c94482270b7e21ec3428ce108de01b494b8645086e23ca113c12f0dc600942d282410c5a05c4b9183fd004a169409792890dca1b8c3b986d5145a5014113860f0c560d5400a828f235d18b609792890c5a1a12120c6bb0482556c6d0462d8dca1b8c67080250b4a1eb417382f32689090635d8da11ace350c1208d9486f31dcc01285a5280a18ac31687ad06ab1dcc1738935115d04be42a8379202a04bc1aa4855acea1a0c3388021004a16940b8972310aa00d4441c0250b4a1d6c08887ac90ab1a24036805505c606b421287ad8d7609a22d2c75b004219bc16396f1286a0da423895570b4a205c3d68700902f0a9c14c80348f5b0cf43678a43132916963ad82c7286a11c4b78932f2a99160e095810e88df16fc0b88b6f0366096443743db8d0a1a2439690fe842b00843428215059b19c4339813684d3561463d42239b561b6460641798cde117445c416dab520f6a087c7e929b102b600d845d021e1022012c0ad2f320092087d02100421a0439687270b4903ae2a785b711050096b9c86dd0fa602b4b9c810f004a598c0b6937504461b7438b82d705a22d6c15380a506f22a140bc945d21f621bc13483bd0dba4764b31870501a205f49ba89f70dba598c8ec87050a3a03449ba866101d65ce440b4269815a5ce40878b5b150a1b741bc8223054e009438b82d105ae05b4b31937523b21c140bc945d21f6112c28e85172cea0bcc21d8381059905e63af80210e4e22cc1c285cf04fd05b63ad82230dba02b4012871705ae4764b319739021e2d6c15380a506f22a14147843b0e0a034428b851b0a3a4a7cac3954b03a205441344025815a5ce40878b5b0dba2a141bc8223054e02940b6870f02f214b4b218705019e0b0c01290fb077a05f417081a3033e112c90e873d0dd235542c1846f115a4c0a2c1c28f0e6a27ac41693c32a1e339c09386bb168511be32f80eb2ca50096012868082f314b429a802108de05c40bc918705bb5dbc06a416d8a5a0a9c36e8379150a1d7c010835b05a20b5c477817905ba5174437816d12f6263450d42dd8e5e1c9c4598173078505e60bc846e844702b4b9c810f16b61b74344930b0096088c994870f05ba14b4b8042238dba1a0c39780ad2e72043c5ad868921f6112c1bc843b150a59d41ad82f30446598c8ee940d0a3a160c42a9727059b477406883fd0f5a17bc147873512aa20dc4f5882d2786543c1cb82cd0ac5215636e91dd0dba1a2487d80d102fa598c28e87e72616012c42a89f7834209fa42ac6dd0d121a0c39790fb13ed205e35d88551c1e121c2418dc51bc1160e05696632e72043c36e91dd0a3a2d6c341940d0d121f9c985804b0e4e0de443793e5150a0a3c21d8583253e561cabf826984d21d7c39a896d102a383c55487a3890e120c6f042238dba0d6c1b78689015a5ce40878b5b2616012c341837910de4f9421d8a85004214b485a80d50f4605b4b91897b043e1fb450d416d8ebe0084864816d0446173c40b4a8580421c1e1b68be51f422a1c994410f8eb259cc33782c70e0e114c087969a92f709440d6458388de1b748ee8b5b0c4e160a237c75b0dba14bc296843b12f6193c98a8475216a4bba087c4c70dba043c38b8b7f2ce6015c3ad866f150a00845d68783218e246a087c66f021e1d6c54286dd004214bc29a843b175a035423787a287b72b241ed8c2c95530c945548b7b0375292615182e293d720dc41685692a1d1ac6a56856921fa04744f58cfa8743151c2a28c5b059b1c8c2a3854514922e12087c7590df60b3435840ad8dba043c0568379acea00841bc82a521721a0c1d08671026e5d7a4bdc6dd087621ec2d8945d086e2eb2056c97b015a043c56c86bb161a2c825f6c75b2e952c8635d8b7c95b31b74010836d17ca1c5c5e68511114a12fa4e9c23d2ac525ee05680210dba2b6481097290c8a043c4bd97392cea04ac01a81690fd2046c59081b917da1cd435d89d307ae31146388c5f0a465c4490f8c6893a733fc5b88c351a22339430a83f90a46274c4554ad9815a043c4bd973915b22fb6010837908792eb636e945d24ce1a0a56cc6bb175a0f5c56c8c53188a2d64638881d0dae02a25d6cb7119e630d46888ce507f220744e9c6d71a3125ee36e836d126a566a26fc54f2c365904a3f4493979a4512204c0210d121a0c22e88b2852f51742b78774821f02b420486dd2cea5cf422d803108ee1d7cb9c810f052e137c1368493201205cc084897b054a274c91c881693a70084bb782cb04fd25ee36e96752e7a116c34489d312e5124e36e9739021e02b414b849309be09b44bd82a502a2))) (q (ReplayFast.packedGroup 6 0x8c239c473079a34f2239c957184d10ce66683cd18e90e7e3049125027a095c101843303f90dd6314849a81f7006407d429f9e26508471984891c8109ce3f480b681f703ecbcc817881f705e4b39845d0dba4084263802104e603ec14f802326610a7e01081790dba4084b39845d286e03ec26380232cea205c3f4812b03960a7c06992d12cad0a7e01081790dba4084b39845d286e131c40b96750fd204ac0e5866f122e0094011829f0df622642aa80d48397072c49f429f88e6008433793490d9a531c5e68d0b0fed09ce14f837f026e0e7a07dc1792ce6117436e90210cde131c0109437122e21fc37c86fb25a20f9c203871f097e09cc07d932882f30064539837502f2008c65883cd18ad0dd6539837502f2008c2a1c75f0a11136e0a8800486eb0dd40bc802308de45d461380150c0a4a1c316877488b716fc3cc437582f2008c26d866f06ea150c22d9085184e591c636932d07a6047456a82572885116e1ec83cd19ae2f0c57482570db2591c662932d023a510a1bac179052a19bc011802105320a9c2a1845b210a591c1ba8c6d0b123c142ae854518c61d5c352445b88b60f343918cd717862d9c36c8b388a87112c226954719460f3462444db8d9e51a437186d502f2008c26d854322ea1ac23b0d4ad18d91ac661380150c5b097c1e9829b234e1e6456a83fd06d616fc9fb8c630372072464b8c6c8a87008ca3486e30ee61b54367844b2c8e18b46368f050a86072470c462d8daa591c1e683d915d2331412b893503924fda26dc44b06ea11be4ee846f07f62d721bac0230e6a591c78287230a8a0dd422d8c4916ba318c40e84db18e9116e1e6886516cd0dd61ba87352c8e3c1422d854518c6136e5d78c4916ba31b44e480b288b70e5c99643758e6a4cb41cb8baf18922d74b628c7482f3006426384db02f2008c3af82a52b3105e626382a509b65ce41ba84db2e72131cb3980570dba19bc01193310c5a21fc37486f90df64b4401193310ec20a3c22586dd0e6a116c991843b02f220b445c88ad0bf22ccc6fd465987ae4f0a316c6dd2cea131cb3980570cde00843ab85bf112a00c42ac887d086e081c1b485ab0b620b441698629253a204499443758dba59d426382952ce6015c1ba887f0dd21be437d92d100461cf43af828f08961cd4998828108b62e8429189550bb218b439186591e0918b64a093f91771116e36e967508960084229845b0c5a12640e5816707de2c0435843758042131c14a967300ae112c33780230eae22548c7858906d20dd416893290a3e25563af828f0e6a0a045d08955079a19641e8881d169925564a0886527f22e724a0c87716c123de64483d7183922e6b238cb890ff1c3c168887e89b759cc36e8be506da1be499484db0ee921fe38694c90d651fc61fc87f08cb30f349e144db89b6196497d47ad808a080a35cc0c106e518b601088ef1801162622995468aab23bcb7044df90fe02a21edc66f286a10dcb4d4179a7860f5c67389410dae2f4a097c55b17d9033622a8178804b115caa34023825e008c0128a5f019a215210ac2a504290e3601083db071a15da237c38b07ee2772097c3d9025d0e362a983858aaa205a097c12f070a009423786bb025e009401180211b56137c22e845708aa45b46a186d70b120fdc1f883f9181a346c5c992f9071916261c587350f5a115c6a1844b0042162409e860904ae0d5c1018da1010a55722c4c4570b12564c1af92ab149116265c98d4308964f9460693f90112120c2918ed90b8a368226fc025025e3604011875f0e6a008426f82a7053204ac2d285892b0916963c980ae8b13137c1518c0d00422e4c2c486e306ae350c6d084ed0c2a27322c4c4df0042408434088170e4e044226fc0210d0a1a2439686710ce61dcc3f4857c870b008c012838508df1aec59743858b7618cc26f8773204104be0118025019b00843ac866f058e5bc42d28235286a4a94ba896e90a3603548108455067a1dcc2be91010fb63bd2011c023004a18b452f875f004a04bc0118385030a21543ac866f058e5bc400c9435254a5ba486f85cf0a36007c21b80cd2a8e3124050853b0d710e3620187e2870b0094011846f004604bc0128759058e5bc4a1a851b019a315cb788025254a1d6416394350a360084ba880d5067a4cbc01296f10eb20b1ca1a851b0cde04bcb7484372a8e14ec00c801f0142033486f80230ebe2b5462483850b961ae2113cce90db62f52111d08b0fc1008e1ec838b004a008c11183f707e20fe42c48227071a2c4c67b8b811107100c1af88fc8b13009435d8b2f181a29f468d438d84460094011812f0716089c37282a32b1e1a24333844b0d761cf46c08545071a1f42111c025004604bc11185890d7600946c08545004a36ac3bd8d43089a23da234c38108d1088e01180250446162635d8d668447008c35d8025025e1cf46c08da10c2a299436a822305461a2422585d909064452011c12f004a00843ac866f058e5bc4a1a92a52ea2146c06a932f067a16240118385ade21d6416394350a3619bc010838505b60ef477a88170346067c21b95470d0214ec52b4589ade20cf4337812f004a16241eb842919ed1626163858916362cac2a286151439162616383bd1dea068c0cf89e71aaa340c2c48d1490ab1aec63d462d94be315a097c025025e1694237c6bb14be) (q (ReplayFast.packedGroup 6 0x45a258c75b0b7e05c431044a191661914a04437f86fe523a21cd38f264e28c21bfcf0d08ae181c37195d32b6a013c009829d013a030407884b122090a9639f874119fd01c65398071192103263758cd280e329cc2a1898d00e20dfcb9c82a5015a1cd421c80c909f227b4a8f443d889602ca21cd2f1131a01c41bf97390b7e02b425f80c91146596c4048cb9092e41b21bfca7300e20a944c680ad087223dc3a0837f100a128428393b704a10dfe1bf875f2b320a9447b85450e8201c44c68439015a096421e83f32e72141eb7991ce887b4cfc08e878c88730dfc15280ad0ebe23dcacc85ad100d0fce1f98995182d0dfe038898d12aa263415280710542202c3af8735087a2e2c430844b087225044038cb90c62125c2848019016624e41bf443d854a263403885c5087a12844f582a1101602b447b8741239d0a868928a5681f73c34a47856d02620504459407194e601c415280ad0ebe0a84acc88a90942141c36c80fa8a0f473c336873f0896141c3379546854301c4152898d015a1d7c5c582a111ee1d048e786d90a1212fc07d42a188ae181c40588db027a4a9c6eb95d30b2a58fa038c0ad00e20a84539875f1742566436b844d0cd90a86152898d11520a8497884f885430a8400a48a98942236a038c98d015a01c48918ba10dae1ed2250c75f097e1422038c2a5131a02b44059125027a0054b9c80710942324a405c4f91316201651b8c1707f22d8227cc9dd12f5128639e83f1183a308430a880511510a961e884a109f226344f182a51a3d13e62508c90855b523c22b829d055a004a250c3d10941032636f80c8894329cc2a180ad097e5ce41478743079a28745cf40c98b7e180c27c852f1016584413180c9094112fe00c84be923730c41fc8b6c914754dc94f467599ee33a44518d0c8c4b1b94a2044598db22eba228cf0d053a114221ec6e31e1a115ca9d972b08b10dfe36e96752e5240842c142518dba162448d86a3101a145c47784b104a2189433a42a5887a0a943979758816b115c2ca4071816a3a84155807122be574c22e837e94cb0fb448f82a894bf2634896875f2e72142252bc60504b204f42e297148f531b8c22987a89493148c6244147a91e15b409ac147026a22ca521c01905461b941664a3787ea0fc45a543f387e20fcc5ce4a338db22f524c1c6d7178d06f64c181bd1625287636c91ce94371b5c67449f795660f645cf49ed905a27ae36c86d71769279e19c82ce93bb0fd41f98b3a939b1b64bbf49c982560bbca1640dd819e0372166c317063a420c5f042b38ada3c34166948e80e34fb415980b10e5e01c246dc015051d21ee2e2879883970e240e547958cde21ea1dbc339076d0eee2e2879480c73a1c03143a98e8e0eea193c02b064d0dd62c483a881d703ac1ba47d98bfe3b423d9c03d29851e2601887b28b1319c42c4443580ee28da1d9c3b308691aee2a987d885771d6c46d405d80ba1e22109c6bb0575001e1098006916b5b7445a48c78a0e231a46fd6dd11bd1ee63a987b8816b3a8405a42b39d420aca3fbd6dd0fed26561fb8bb2931b29cc99849178cde245a4bdcb6107f62eca373c6e30d050d8641b8a6881271b9c04983608f3f1e7c2da4957815a1ed24aac1432ca2536249fc2a306be0b8a481cb472d565a3a44cd5ef17460fcc61640ab8156182c44c48b9827a18240fe40ab84ae02aa44cc2572dd624d4050487f902e1a120a9c10b02a50c3e187934690ab04742ca481196ce0f345ae47d3a22e158a3b4d58907f20fc45b846fb836e04240da46f98a221c02366c9c705c11ac67808e8b14ea3e7a08cc1190c26553a318c7350a0e324465c8b7b1741141e28383cd2b39141e64783d7184513160e7968685cf0db417182e10dfe0d142144145845a10aa099c133073a0e8c0a2837e85730b44359421587ae3222087c01f013903eeb098b9c815b29cc07d82e70d7603ec01185072e720d5c07d82b9042a0f3436e8601015a408435d8023004259d4095810f07b22b9210ac6bb057203ec10a83cd0dba408435d80230e6a00845b28cc919a22efcb9496750db222141ec803510662b940988bdb193e148c04493f9098a112c24b85951981155637285548c5b05ac43d42b981f6008c35d82b90a0e31ea2aac205063a025498542b9857203ec01184bf86c60a8c481876886af1b843e942b981f60ae4173c8550d76008c611802107a21c1c61a42b98d7603ec01185070572595417382b90d7603ec1aa957a85cf0ae435d80fb00460f3417343558dba00841b69329217a14d4296871f08590b9e5b28bbf024e0f5c36e8c8f0eea4f2c301828d02a2327ca6f811485731aec07d8023042a0ae41e68cac85731b741e680150e6a2d946648cd1177e049c36c9307103a151c3ba8c9f0bfa330210ac2e706a905e60dc81e6826f04dc1f983f1175d04de5ea83f7187103ee07d813714e612fa09bc179004603ec09b821500420ae42a1413781f605e410a8357026e12fa1abc02106ad10ce3378024842b006410a437d8a4618c210ac179026e03ec011847301f600540bc866f004a008c21980fb02f2008c23786f10e6a221442f837d079a2ebc6248b5d0a465a049fc86150c26112c631821518d90df65e18ca316ce148cb4093f90c2a184c2258cbb198a08562dd92b0826f008410a912b22b611541be8136897f) (ReplayFast.packedGroup 6 0x537c52580a28a2716fcaff443980a200641d740cda74e1544958867701990ebe150878500a205b62639051058e5bc416f80f504c501463c28a730faa5ce424e87d500a20a841d787a680df0f5c6ab405180a21e1453980ad0ebe1cd4037816d12da2bb417e873f03761d8c4458837089a20b421c856880df01445b9878514e602b432c806f11b61ed2037c6ad00a21f54150806f14e61e1415282a1070202b43c2876314e6196458691ce80df09640b888b90b7e01bc16286870a76253a21cc3950a2501463c287d500a25ce4539844b015a18949fd888b106e10e233ad0fd0ad252b41ca8c5a80a329cc3c2865908961f5415080ad0d5a014446d91cf0e7e19b4abd8c5280a30e0432c844b0ec2015402892ad04b24fec58686748ec30e0439a92970e761d8c4458b0d10591ab6b9c87d48ceb05b450d866c88731d841eb8674875f096489293e7027a1e4c2e286ad08ba0ebc03e843916860afc4e44b738dca1a22586c8892116222c43692d32e0a240a576cb0d16f91f563c28a73054202b439e83790faa06ea50dd5a5180d1dbe152876e8fab0d5c32cc6590fa9130eb2784c293074ac42ca87e90ba11f56673898317a5102e2dd840a8af7153c2dd857a8c67180431987d48edf02b41bc47699a0202a21bcc76311162224436908b06f2473a0ddc4df07ae286c68f41658ad252b40b281bb15490de63b78b7306f21da2152c7410e7e2bb41524c25851e1ed2606c1710b7e06ca09ac72d026a50f25f6c155036d2f0e2a7845517da1f5e22e84550941102e2a78eb70fae05c4b20879508aa22a2129c25308152a7620192ce8f0b1e141af8a9d29e60a825d1c25f2d812d4612f860527e92a763c2835f16a12a461c08403268a531c54e4949836e25240d647d5a77a1f542a785b7037e2fb40a649e78352279a52fc2e32616012c34448b982e216fc3ca44238bf2108a3c2d5db05410d3613285bf02e206c2184c73515210b3618484268497092c20542a19746297c15086e5174600641af890705990c462cf835f1486095c1a688b885430a8400a8ba2854302b45398ba3181a17b415086f1184e2f0c1fb87b485430f4c1e6831105422b52188c3cd0e86297c12f860506221d8c445883710961e12608c44b0d9d1e166368c4918ae1e140544c0dae722e8a188c01504be18140e494cb05f20c448d347618ec2315a3c2ccef0f0a4eba603cbaf0db63122600cba707f62d525ffc3f907ee2cea5fbc3f910592fbe32f8427045a18e25d1c07117461b94ad0859f00320d7c16c4be198ae4ebc6364ba380e22d464908be0967f2d441fc83f7167d2d465d183fb16a12f863788a73015a2f82020c041257d2a5e5f783f907ee2a5a5f7caaf07f62a625edc3fb17b52f8623787b497b70fe45d44bd58de2473a5e7cd6708ce3542178c2f113112f1e2fc85f0975b34b40448bf2964702f45914bab979e1b646894ba19166157a5cfc32129be19925c2cb27092e2c225bfc5bb261d2db669086d917ad1a5eb2e8d6c8417082c34b430f809e0c3a5b2cd2b0db62fc21bfcbc30db6328a05ac0b506fd2d1e07e853889bb49ec26e4b4382565362274c4e918292cce2e1913a9643447c9ee4567ac9a159a580cd5308ce35a2487c90f20f913a636d8d4a80d756d4026806b013a13a40609590942b0dbc50a4a9d953a0fa256cc2d10e1d08de03584e883c708dc0f14a15904e2852532cf551bc90a4653282910551280650081f52c824dcc9a542a9ad0e247c15449e395f2278c5ba471591de1c5248fc0cf05e6247a559c3e7123e1042554c0d3059d2a1e2869258950b4dd49a8870c94ff59d44a14a7b913e0b5c29a871694eb568ca70434facda0d3c2694a699d0e15742f84a5781a6567a526c5592c7528c681b9031090e38c2502c0451f8927b634986911fdd04ee09d8fde8e0702fc060870293cf01140d5820284c70cf41b9406f80de098c0da431b8636123ca2a8e448d8b29343629045090640ea4a8ce2f206612148174317af020c5a16cd2ab05b1250e17189e705bd164e5028951128503e62c980f893d717e4af844cd8be217dc3b984cd2a02441a4f1c239046e345a4eecc9907fe337a4ecc6010cc11ae606986b893a3173499d85d2934b033c05e8372932b59b492183e88bb7358c2ed8d8e931b56dca6382e0931710a4215835904a6035247bc42905a20ef23ded64b0be113fe27f88f70f7925560d2804712a916c62e985b08e17199432f80fd0e16143c29d497b9b1a00c425741058ae65d82003cde51ca637446fe8dc71c9a04140034969886e43aa4b3cfd7090a3f3a13fc27f2496202249cc9391bed258e4b389691e7d25564ec918692833e547c38df2901320244a08489091639624a0ce4f091a41c249ccf9909163e22451c8a31655004600892da91ef129c06a48a98aee1dcc343480b8076202c40248a38a462c1a278c60709e120164028e130d223872405c03b033206447b086951eb920268259045091e38e218cc6d90f69004618c8010900b1a4c53f478d865a036e06d917c899b1334aec403b92c600ea364c0bf019e09aa310c6c913a212043104725a3764e92183c3070e491196170846508510a7e14f89a48d93393471286c91cb918c691d842e8c43418c82786c9203116b66c486191b39150e22b8536822f2ffc08b44bf8a46352a08bcd7d0c32)))) (q (q (ReplayFast.packedGroup 6 0x4d4c0bb940086931d6c36e96750bf65ca4810889709421e0c3228ad702ee19bc500823915124c4c63e860f07fa1e6a13dcbb107f6319430a827b2a5a316499b888505131b64054427bacea2ec481083331306312c22586db0a465a0498e903e84671b6c40e40cd82d20784066827b06925ce4b13823305125ce4b1386dd2cea1d6c1c096bb0452332484482c30ce20efcb4381cf1742205c0368b3d14be21bc1b7826f12910efea0882cb2c861c52119c5d304650d260f0827b0e7230541fb8d73141a348c15d8daf2dfa36c444d938d2116106c1a484bf26c10e9616383da84f7078413d97392c4e0e946508739077e5bec44283dd0f8e354c5c48d051a6608f448543dd8e7220b45e98c3719f10efe1c086dd2cea5cf42c483be874b32444c3427b8e7230546c48d6f07ee4cdcb7e8884819b05a413d80cd0b760e9436e9729204259d432283bf898a00d21d2c1e118fe283213dc1e102d20ccc39c83a504f61b74b9c90212cea32844c1844b0a4e0f7430a83bf1a665b145c443ddae725bec1ee85231155149e2a886dd20425ca4322935318e509ee39c8c151b120fdc13d43338aa21b8c1c284570ba25cac2ca85a5130605043de427b897e13a4503416983c205a45d88c8318de589cb9c8b5f187608f4990885b04f654b44e680a884f75ce45af8c3b047a4c8442c908b0c261b74b3a9729204204ac01a864504f605dc05487ad2c9231f213dcc3b18ca08ec9a98c7c84673114136881510ae0544a8c89e31e3d082e33c8d4a82d30784105972f04660ccc38e816918061b646cd4169adf6184c3c086dd2cea5ce4b9e85890c8a00d40b487ad0a4e22f41fe869716da09ec36c8b991b5a08f43cdc74513b509ee3098b49181e304c11e88790e8a1b0413d45278dba18bc2e58cd72412149c72b851f288a0ff4b9183bd05a65d623c0c6dd2cea1004b7d431b863656b238ed7390e7220b442d871d1a1e300c5c6877713a635dc69d817105765cf42c48d97117a0ff49c68d9a8e3b1ce441688ad10b61b74b3a97390c2622acb40851f07ba5cf42c48645006a05a43d684010a4e22f41fe91b10f02227438e96d316722e52293c62f0b96335c52044018b121fa444343dd99d620645bc43338e72367430996fd1a4620b445593d50eee22b425f841b1b120aec200423baaa6211c668423383c228340f09739102a34943098c4704661b6462a42338e7228ec40c8af88417078466e8413074a06141ee88030e722f0c1fb82330a922a3c5498d9d0dee36bc3a296fd0c2622ac63090032d5e149c105423383c2337420983a5030a0f745e183f71002337c39c9627105a22b442d8a8f1526367437b8b9b0c264c846d788ab047608cc3a2889d0a421e6c199900299bb07845e18cdd19bf1b646cd86132dfa0db45f293290dd2147c31f88592116575c3c04cdd97860fdc39c8cdd2e72367437b8613105a36bc45696491b61337639c8cdd2c4e367266ec82d10b6184c9908231085e0db459b914f17352f0eb138c14819b4ac40668bc2935703ec21c42bb82da0b1c15382ba914f19bc2c496e88f7b129411b406780ce28ca37bc66f13550e1603088a7070a54ea37ac615266e1ef4a1988b11086211429385210fc2470c41b885d0dea298432081270ded335e0ed916d0d013346458884510ba1dfa519ca331a3d3326340868300ae21aa660c1991bc132fe39c8b7a930f2f5c6058bfb130e2fca65cd5b1036d32be5cc81271ad932b66b481271729328675496a099232fcc0938b4897d315143a3861517d128ee1fc96b0930f261c20d8a3a97d32fa40ca818f27552fa62a28641226a21740c58be8883f1ddc20a841e990318543a395cf23a246c235ec1bf0d7931feaca875b152131e629b8f508d7706fc35d4c7386da31aeb41931098cf50642574c61a7aa36a262fc74504f52c766328b1d07aa341262dcb311a3a0f5463e4825904a345a62ad51d0151311e5608bb107aa2f5a622cb15212233e21a6ca730b7e1e641a64c398a8a2ce261bc85b115a1dfa600c5452c8a22325fac1272af12f4e442889b111a217c845877f13852b4e2a2874b0fa11dfe30a8ad323851dde3a386150eee573a1a4c349080336bc3a2889d0efe367430784008447088c41a4a4b9a460fc464147f38a4617623dec5450c2a4502381c6152005098e381826289e317ec3de44bf897e36a211bc607046e13c23dec5510f791eb6163961e87070e0c5254711aab202a21ddc60104b204f43d683ba8ab31d6c09787110ab200d2016c02d0fe52df606780d10e09253e6a88d630c2a470c924864080df01bc4a7441194ae104476088e896e70a1c01a4b438c16139cb4440978272025a5a0c3132dad262e13386230e3e262a586d02f0d323fca576cc0107f230041fb8b4083ab2d746368c5718ea4ebc9cf81d5264129d601881d094d30c145d74a4b857e338a50dc5f928e1272666f8a5919b9253eadd8c32842b253c1e68214929f30bc1e88c1c862b022424b8ee285b70d7c17182db08524aac18a840321051f5643e8476869b09942df834d16de04bc03681548f4f29d427fc0f70a7500b601684fe8f2717fc534412f806204ba2d2d1250b49019600e806480c3154c0304785802a11ba316c66f0c5916965fa85a480cb00ac03246b58e8e1ad2109c74104251d868e893208d5b03dcacd4677925a) (q (ReplayFast.packedGroup 6 0x5cc4c0802308d24fec44588370e6a20b444c8675089a5c241eb83951391019e15d80b300ce0aec05988a700464fec444908b111621b415291cf12060e04b8292d2846b18042e28583025611542bb4173857602cc0118067184905b60b99739016605b424e4173816605b411a875f00460a3c0b9896d0db61ed20b9c0b302da008c03786e3093a14bc1ed880d0afe1a8c8ec836f0dd2145c06a915d02e60ff4b93423593ee0f5c69b416d80de02cc0b6836d04a608d421c86dd265229ec29a82dc846b01bc0b6820b86da20320b6c06f1746043c059806f0872082c15382990aba05b43ad929f0dee108cb6c81112979082e0b6875b144d05b6059810f063210e2087c77b00dd010636d8ca9089a0102027c09d0036013c1ba40b3857602cc087836902d9043e08786dd2cea02cc03781e105765ce43198b5b06f216fc0cfc8b9025e067a087c06f03c20aec059972f069a0e0c2df88b9069204bca96810f096207840f2cdaf1b3a352c5bd8db0833f0d240b885bf128e3034036803511e610dc340410f87060d242df86e3021e512c5b78259128d043e03683a481af16dc06b40b3833e09ec0cf86dd021e01bc0f0952d05765cbc66b9739041609440f280b31762319462585450db619e2059d72f2a5a0794b9c86dd087608d45fd8d3317121b6c2268089024e221405993b9107a12540dc97910acd08d636e972f2a5a0794b7d952d2e5e1d1c4d141e5ae7219dc36e843b19ae33e45f98d53160235a45c18d2d175a1d2c36d87710f920794751841b2da64e420f2cb83046213740f28edb037218645e38d5c84172c7462d83790b9e294c5e0419f80de0aec1058759058e5bc40b6866f286a0a9c14c851b0f7600d42c484370d021dcc1639751265e1c0495283bd076e14ec0be8ef50346067c332420b84160784641420b869a043c03782bb03c254b4b97838d04b25bf46c48d6f0a8a36bc23387471a460f0410586e3046a1bf42828fd10842106c8139031134a0cec1c08d78878336246b785450b5a2f8a1c6cd891ade15141c68b9a877f4d2c7cd8477088217ba1c6d6fd16710d360f0834c86f325b4623881502a2215c19942359f364d448b68978821f01bc30092e100de2ccc641810f0eb20b1c337823526aa5a6a087c2bb00de2cccb97860106f217141c283bb1b5e36245cd810f0e7213a43f7886708ce30546a58089077e0e348b68ed8877f4824a9f8db086f301bc599834d857628321a4c601112d0aee03782bb17460d241b683c10dba248412993290c660d3450a889f05bb14b416e434997461bdc319834d18fd0cce04480050643468c496960505c504de09b8ac0863357a4201900911ed0aee0378a9104ca5b020ddcd831ad232a46a241778a0a1bf47ad41379612054442b80a3022a2ab2087d1a3064232e2066c6eb0db2400a037c10f019a04dc51286dd2cea30f4037802302ee0aec1c096bb19920ac433381bb180a0c646cf41bb987a1cfca0591cf11222eac43383d704661a720bbc13703c203340878a250dba30f4011827b19ae33f40bb85cb20ba1ed423389ff175505de09b80cd00464fec445810f187a01bc39a83dd2e7620b209bc137069209ec0dd4137821e033463a83d9165610c437b8da10e7e008c6be940b1122219ca9f8da4821f043c09b83c12e720ccc06680230e7a4fec44588911112219c84583790dba59d41c08cc90ce2199c396873d07820a3c3ad80230e6a0784b9e83db02ee0f0c989886905620ff42079149077e183c309882d0b6a488c23086d90d3e364a1bcc65906f10f6e36e96752e7a0e962c48034826f0334011873d066604dc8e780679466019c1eb8458869324841a48369854e0da2199cd73021d08ce37580a8821f043c066802304f65ce439e87631112224c84581bb051e08cc8e782cd0ed21b645e542cd90be1f8499b877f101d08ce06681e1021e08ccb9c827b03760a3c011873d0ec6222c39a8659105908ce1ee85d1070906ee1b68be52652144438288272c860b0cbb782cd2299043e06680230e7a043c3ac82c70cde1bdc1ed81372a8e06ec8e7410f819a008c0f0810f04661e1439e876311261ed4250972d266e2fe2119c0230e7a0ccc3c28bd4821f0334011873d0ec6224c42f88891082222c41b81e10c5e045cb408233074a1b8c1ee85cb0c7e147c200905b1f3611e48b6847709d603044bc810e89431b646b593371b0910065e7847d0fa50e961d28d4287bb1b8c5e843a59a62554c69c42338e7a1d8c449885f022e5a0444588370ba208cc1c28541074a0f640ca8be0874b2c6c99b8b12846731241ec8b06819b07840668da904660e941e0d673098e015c1b4c2c706d21914ba38816874b07846d18c7718160fdc39c8349104a0e0484483fd2c010d2636e836d12422f949948511069216246394349854e1d6c40b864502ee590c1e04233819a07846d4827b046607846bf874718ee302c1fb87390dba589c41283491aca268c36c8da686931b74b3a97292042487c01a427b8eb20e94b394233819a07846bf8da91b46119c31781e11a9a5ce436e8cd72c4e209411985cb20b508ce36e96751722302cb948401014a35040448eda82d319a497340cd83c205a40668c830dba59d45d8973916be0fec13d875b0aae02a436c83492a5a3164b1382331876312c40c85fd2e7a16241c0860f006a) (ReplayFast.packedGroup 6 0x5fc4a04043857a0a2c559403fa64e054c101403d803a4b3201cc03f0575003e01e836d06b20dac12b8275001e4fcc0a28fcb007200fe01f84870906380a01fcfc9091e380201ec36d06b20dac12b8275001e4fcc0a289671c1200e47ed400f86be003c3cc8014801f003c01cc35f00da0b5c01c86e306be01b416b90a10073279c3b986092615003e00793f30289003e9cd822d06be008c9f9899b001e02ac3138014801f0dac1b6835904ae09d40c281d306be104c0d683690412003c1a98003007200fc8e983ad007a010c247832905a23ffa021ced7207207e4872403d890a121c01e82d1200900f6242803c801f104c0c2825706ca0db41ac836b04ea4e6c01193f304fa08b44cd84f5035a0da4104813d027204b4a6781b506be003c72a8e4b00f6010c14f83271286438c88e82070b9618ec30285ed21ca532c1f18dcd0f1a388a021ce4100460b4470b8e530d661a541d68cd2801f104c0c2825706ca0db41ac836b04ea4e6c9f9827d06d20824a6781d301ce45ac3e787cb232a46e4021808b0906003c70d82d11c19003e1d6816302ba119c00782b68117392471f8e0b25720cc41688e128087104c0e9818504ae0d941b6835906d609d49cd93f304fa0da4104916b0f96039ca67835f0086392471f92b906620cb470994c71c3d010e20981d3030a095c1b2836d06b20dac13a939b035a0da4104916b0f9a1e5c073813d0272047424183790086022c0464043808637421bcc48306be0dac05081f90eea139c3be408d8c1e095c0e9836d03fe18142ff8dd1011a148c25b85da8117074c0f78dd122d61f343cb80e7011a022c25b82fb07c638821b4c3691be237bc2418df686d30da47c584871f310da6242848f1f2100f68db8487007a3fb2194d16b0f9e1e4424787b31fcd09d62878275053614fa13ac22d04ea4ed4194414584ae14640a240ab830649a400d80aa86cb095c0418515028b05144cd434d8baa18ba194c07f018e0ca429e434999222ec2195c5e70c5d0b666508ea916bd025e00c859f2b260d7c151831105b1004e07d8f0d08ae181c12b8097027a0a6400943198c0a5b5a16ec737083d0b6e1ab816d86be0a8c0b642cd8ed64bec0d582e6858f19bc373843885871b74afd42bf95322abc1828ac68577259c70442b196d22f14b1e8ca4854b12641f742698dba477212cc20303fe042c7df425392c6062c1954149829204f4125425194e6092e0118d348483008c038423ba5164a5438641d183a211fc2468e0084530d7c52142138e720fe43f74205827a51920f2c5192c8243acb7741d795c60ffc57941d19f8e121c6ff419f891e120c7144189923e0744b434177817e49fa0b9cf1d1c0606247b141719b8e01bc2428e0e825f11e423b80c10d6d044635e847680a3014422b9446821f17e42f740239c2a29cc01140999aa6357430c831a8127119c08c406f83ae3eac0eb93951e15019e0ca8cc080930b5c0d64023821e008a016c1732641008e0248023005a0ec403793cf143216fc0b887952b1d00b6016806f00464f3c02480190dca28642df8383033d00b654e80488047012401682a308725e0c024806f005a0a8c21c80930032008c3ad8067093a2894134940b11222224433908b07025aec114908905620b0c1b883fd113a1404a088d9880cf564c04c875b022222cc1c09407144d00b6024806f0546006401680672266102c09781772a5a1b94a208a4b03c905de00c82a3226612fcbaa840b2a5a348c5cd892b1b5104bebc191331b5244cc01680190dca14143ba85fd013f36746d787f518bd019e024806f00ce00b6218817706be0a8c2cf89132b261b9400c8537097e26ec15f82c3013e092c1b28095005a1a842e9812f0ab222cc1da886a813f0a8c1af859f1226027c42b85d302a23d4204fd59306be1d6c08884030fae289c213809f0b2905de218959301320a8c1af82050b3e244c00c821310ae49bc2e981768427564c04c82a306be08143ad9385022205320b9d127275d05b6102843880df01bc087c04901675ce41ab406f80920a8c00c806f016629f4087843901f60a94372896f00464fec44588370e6a435487e8a610a8a112c343866711020e44388821318f5043e0378049016629f47ee80190546320c525810f1b5e36c43348d891ade141437e874b0e723004baa944708ce112c8b6816d15a5043e37282a30b8a043c261416d871e3fa2087c45d08aa08d432282ef2e4102ce0f0804900320a8c03780b3021e36246a88d8118c6008c21c896f2816220c4458b87106e26842258172821f07840598049021e172c1518439097e14dc00c816c844f1134b8e416d8a0a1bf4839410f83c202cc037818500920064087802324121d8c449885f1112422c445883702da112c0b982cd144905ce37282a30d0e19c4393972b2b26220c2018099116a289a0b6d0fd21aa0d7c4a7410f9ade320c5478a931b521bd46d740b380920a8c03780fb087207846c481e1016601bc02482a301f610e437280191b5236bc691823b201a3672059c06f00920a8c07d835f00320a8c16d840311f901be02481e1153a2862033c1e114190126087806f02da019c0b885bf016610e4024838311720902033c06f00ce0aec0b680b304f65ce412886590edd019e15d80b300ce05cc60383d7044d05ce0598067075e0a6415d806f02da))) (q (ReplayFast.packedGroup 6 0x14b406080d314e61b341b98b410eea250c16f830b0085082e0cf80c10c0a48e444790ab14e65c34128876b088e0aec12c419f84161d943a880230182034c0cf86cd0eca1d44393876b279e04bc3ed895d0495067e105819f053608d2125c29f113e1a1211ac0c101a618149708a7906e5082e12880c10f1e53e428c86270b9e4a6c1d88201053e48e43ed970c8403097c30285730ad65c340fe8b43271d067e3028023279e1dac2238a570eca0a343ba94f904be29cc9a5819f03ab48e412c419f80460a7c943867f19c2250a09ec13d0c0a1d9439593cf0eea569c0cf8407234e53e412f871f0c7203bc0e494ca833f569c01191cd08220cec1a2914c827b18143b2872b0ed6111c14693cf00460a6c7d18d5907d20f9c0e090830c721984474825d066e453204ec951033e40ac2438e2a80c304f4574401381521cd4056809d0046309c3a187631116004c5d78015139a2d72009c09d002602b40118c270e861d8c449885f1116212c41b8061040205b40ea409d8ebe086439a877b189210e414a809d0c0a2d7410593c905460d2c534409d8ef64ccc04e824b040231b410582670536116c5a883fd13be318a04ec2010ef631240098c5718da151c39a909f0c1e186404e8c628403080497584df015a473c3a18023184d080611a8c750bf20804125d33308dd080611a8c750bf202b40098c5725d610e40e4909b050a08043c98c630c1e2964846811d0e22006427e4235a5d610e431d82a30f090276289820a8027004c21c82a3046a2d740098c49175e022421c9605015a027463a85230a6e3baa11ac75f0432004c011820b06220e7a04ec013132610e41058299054e08d2030c75f0431004e030875f00461424009820a80c3018412584572562171410540618496082c05a84570dc6181c2e2814100c21144ada809d2b7e08da125c0b501522d741258c631716082a125cc75015a1cd44c987410ec6222c44989cd10be2ebc14e824b18da1854aee863f15aa147c3d487e884971d0405691032b82147c24a91048417008c23941758dbe424c0ba824b00462b0c3b28753158a2b3c85786510dde2a620bac20b07222b5c5f286e902e90e463b2876b0e4e1d4c01285cc82eb008c462875f06da4ca44908be507b6147c288852f0a660a64567914d113e05149b1834707062b2c06a84330d52156c0ba85b08707008c173824a804f0eb4013437986f20e0c5f5838d8eca1c9cac743838706358a1bccd65004632ac1e6837887070e0c67882f514e631440118cab002a0e3488e92fb05ce3e84166838f843e55021c6c3cd1ac90e0e0118cab07920de65398c5086eb1bfc1a38ad886d359b48f08b970be10d9680290790d32415a1a9d0070d2a4162070c4e301c24c9a198d32905ae5d620a7c14f02a90cb6a75866286530e6c7d6431d80aa01fc08583c4857b174c30489748577196c4e887650e5250f215bc02314e65662158c589102e0dd2146c7510eae173a13ac0231285027e37282a3288e1dd42fe877b04ea563c393978306ae09043b280192f06141404f427586be09d204fc09f1b510a2ea988c8284eb1dd4272831c8433008c28441f9804629cc28441bb8376008c53988c6837706ec6d781f904325344288964283f34b3c0dd41e98a9a1eba0ddc1bb1b5e07a4b3d8d4483d312cc6d781e900461b741b693292b3603dc17341bb837607e210ac6db2bc9081e14a8920837706ec656802319aa0ddc6b48737172a303c1fd8dad0db222848878399052a4cb422582fd1b5d07a66d68c0f042a07a46c181bb172a081c6cb87750ef618046a28d69092e010210ac2071b2e07a46c18a7318fa1ce460781bb172a0fec3718dad242a35120f4c2071b2e06ec5ca8c0f03d216fc3bd8d45011208543b986dd0a262e7c6d686fd0a0a021c24b8ee4842b081c6cb877b1a8a303c0dd8b950db629cc63e873907f6008c66a87750c0235a465688a10a8e0ddc88788390f620e64335970683d329cc63e802303d23352103c5f925c236ba0ddcc0f03760fdc0fc41bb83f24a1c0118cd5002a06ec6b4887b03d106ee6a28015004633542b08207037607a2103cc0f0db61ce445041bb90721e642df81ba83f329cc63e41e987962cc20c4c0df0485054e539815282c7008cacc41538cba054c011828d00e1054e3b5815282bb2da40938cb282a7054c32e85f90c0a233cb088663046205745af8c6f189631642a3844d02c64fa41518bb082c7584462588cf18b2113432e85f918de151c3028b5f2a5a198c42b82652ae202a436b849703d222140ec95c882bb233ca96865d0bf21814b0886630312112cb3981f902ba215c65682652ae2058c093844d16f1058e6968b7b195d057632e88cf02c65844467865d0bf206240fc81530c0a198c2268b7907f2057441f93ae83f335742268d3a8313054c32e85f90c0a233cb08866303f206246ae8b8d024e057441f856883f355c410c82d88313233c0a9865d0c0a5844331818910ae09944e18163024e0f240118b68831318140ae883f2e0e058e011828d2b31057614a82310f921ffc1cc802306ee0a8c15841538cba17e43028773119e584417e868320220d5c87d872f0311051630a8d46827b2b541e48af6825b008c10a8c6511ae32f2055c5732da9023649c808d1bd21a4c6fc408d891e12347c2408b825e45b423b93510062) (q (ReplayFast.packedGroup 6 0xfc21c8ac70ebe0a8c54b8aaf0db60a541288735057e0d2c21483fd06121ba45f28ad4808729cc02193cf0046014402f89d51331017e02193cf04a2099c02f918700360ac402193cf14e601441288267111e4ef401f923900b20384011808d0112564c4bf405f80a2010c9e7825114e6099c01f893f0ef6008c4bf80e101460234044805e811b008cb3c8c4a80bf008c02c93bd0b6e03ac9208dcf03223a2202cc85709b5014602193cf04a229cc133803f01c2008c1ec83d312c2014449f8b9d0ef6028c60c8089015a29cc021803f1ba23bbc0cb85b709b501468c3889f00360ac4150404394e6017c028805900860f2c046801917610236021805f00b20f2c632815b007e038401182f5011a316442b8151271203741998c4a81bb3194301861918de0da42e78efc811b016402f8043079618049708c828087017c02c8023008618049708cda81170a546084043807e0544011805f00b230a402f8059007e038409080430b9e3d64011835519b5017e028803f00b2038401183d907a6017c539815101ca0064163808b0b9e3d64529847281172e7460c96050229017e53983d307b200fc011805100b2038400c8433173a30641fd86db12ad014602c802300be29cc04583d9011a306c0288473020e0e0a046ca730046022c02c80430ac211cc1c1836d0dba203453d8a5e811729cc02f803f00b203840118c290242022c0a88023197a06ec2e78467011a3d1a045c0590046017c0218cdb06da0b9cb9493290a6a461a02fc3cb07a601645398c6502b606ec01f80e10086008c233808b0c02044409a80dd00be29cc011801106da0b9c4bf880d24723ed462580891d0504d601f802314e606ec6328467011618040888bdf1f1a15cc64182fd05ce041e36e8a7a81bb06ec5398c6508ce008c06e82e71905022e2e7885702a2022c7a340e181c20f2c1e98a7316bd03860118b6907b229cc5a54059808600fc011911d0eca1c9c02c80e116ce0db4173945d21564ca2070c059088e010c539876b223a008c07280e11976008c021911d14e6111c02c80e50ed60384669802300864474539844700b203943b587650e76038461383f90e52119c658854514c220d441f88410f92516caa9858b0c1e33140c785f92e2d0236011916d025e4d4423c847726ea034c068803303020b3c0af808d0322263c2448ddc81c3004401f8a7302a2008c1b682e7101a48e409780e1176a2ee45db8bbf089a119c3188f3c81cb048c0908c1a81c30db440680050112326464f846706aa3d2a02cc3cb007e111c0218a7300b22d4c626812318c629cc01f8b53088e054488e802306da0044173880d174a48e408a8c3e81bb04bc7da8ef880b3111c021911d14e61d941e5872b0046056c02c8c5308ce037462786190bba06e41f68c5704ce420c173889f2cc90376539911d088e00fc0a8876b004617e41df83691df2065c0ca8c571bde3d848dd923b05f901660ad83cb007e111c5398151223a008c02c8467064a2d649c4861918d217e41b48eff090611fc2438efb1dee42ac6e940598a8a056c01f8447008629cc3b2873b07961c9c394858b108620dc9ee8ca9169e01646548b4f03ee059202cc9011315010e01f8251088e1d943a887290e7629cc021802300b20f5451b8b4b1846306c60e846702464f7441a883f10821f24a4581e30c1e27ac09a40598046305c6448c8716c2323ca78854508ce20d441f88410f92522c1d4858b0c1e322c0c785f90be206e4292404387960f3c5a68c2d185e30d42a293dd02b6119c376403f8086094406e80bf01c2227c9e78023019e060401f876b027a193c32d844700b21fb40838a7301ca008c9b2947d026a0f3c9ef4135983a186460f40e580460e2c1e583d526ca3224a3e86191915016631d81d3008609449e787650ea200fc09e876b0cb6193c23c80dd063e008c0678181017e038444f8135088e181402c838b00c214bca5f94572dad016605f889f0046033c0c0818900b229cc5684059a99e0c7c30281d30c76067c23380e51f9a39147c7820901be016491386f31ffa0d1c830418994e62b2a072c31f0c3a186c02c8e0104860394713833d0672201202cc0590312074499c8ea2833f59544784135804600ec0ea8135079229cc0cf4135a99e232456f813515c90756a678af111a204d457a419fa99e2b2c56888c3026b119c4fd905f1f9e26c430d818881c3010c12887650e560e7401f876b027a196c223860501c2075417140e1808609443b280dd0e4e0ce44b9868481bb008c01f804304a204f43b2875101ba03f407b86cc81bb181401f804304a204f43b5865b0eea038403f864f01aa4b8437180dc81c307fc17c80f101c1010e14d91a7276a097c01f86050c3e0ec44cd822d044a53e40ff8b5109c6428201fc6050046031c06980c101a2067c288850f0a521434105804305361e6412f8a7307622d44b3681c507c208d43b281350e5a1dd4357803f0e5a08042a9887e826b16d42e7929b040204d439942358086030406980c701a2067c29483b116a2008c2888a7304be1e648d3820b0a1a18141258235088e447401f424b8c0a010c1d8819f01a6031c068852901822d44011850f14e6097c1058757093600fe01f801d054e250a11ac6050eea173c3ae820105721b3a021c19f0c0a09443b2875100461dac32d84470416) (ReplayFast.packedGroup 6 0x1c9cac7803f0046005c5de8017004600fc0218a7318421d943a98cb70e4e1dac01d961906f2009403784f7199900ee01186db0722327200bca7300a20104021803f0046005c3b2876b0592455c393806f01ba032c0338fb500761c94342406780460144020801700861dac01f82c922ae1d94393806f01ba032c88e8067130a057c23585710d020a7c37280e080cf1dac01f82c922ae1d94393806f223a008c03387730dca10ac5ec815f08d60a7c070c0150221019e94d8cd70d020414033803881bb1d94393803f05921dac36e829680df00fc0118537179a1b74a2e8181253611ac85587ed21da127a00bc051008200fc00b86dd00ab2f941b687172b362f3428880b91369005e0218051022a010401f80230a6e032c00b80dd00de03847a880e500aa49040cc80bd230e393a070c197032a393c3d08fd280df008cb36803f0ba2174c235856f012e117407981132c4a008cb3680e100de08741354113804659b401f80bf017a0dac536817b01c2044c0379541122e1b32079d3e514da4e3a06ec03f00460374079923910120a7c2cd85d081e703cc8228ee709724192079c03f004617442cd829f01e60b0444740f3804659b415e80e1219a01ba06ed5cd0d8a17442e985910b3a0d3c4bd4017807e14dc0218115002e48e401d895504a6573436285d10ba6153c2ca857d04a61dccb1c403b8096461c079803b08d603747b1818b1e3903760c781951df500ee7ca818f1fa5005e01f85370086045449f815f023a005c235931b01c9005e01f85370086008c14f95cd002e463406e803a822b008c60c83d9194903960118fd31ea245ec0d28f950322393a065c523194501460208043007e008c2c4928700a248d430381510722174c070823901ca032c7ac8f1f21da55dc23a8f5109063d1a06ec0ad19b5032e371843328d2054407285d31eb23c7c87691bb2aee378c2478f5080a31b8c021803f00460e440708be506da5cf438b8533230e453417386ab0866054407289d11e8e497c6f14041808600fc011805100821624ab4860b019603746438c17022a322430a874729e204d441b818f24050456128803f02290376011805100860944020803f0b12182c06595690dc608fc1ea8961056259d400d80dd143e307408ac9d1264903764b083fd0fc5032e09d81328083010c06580510046010439b873901ba321cadc8c1681bb010c06580410e721cdc0288251007e008c11f8a731836455c09e86150a460454a7d88a5296636fa065c023190a0f545398c1880830944021803f0046032c11f80410242008c29180dd028904d60cd94f080830144adc8040819701441288043019604d41ea8041027b008c8ab95b9183901060208250826b094401f8023024332248ab82c88197014402186150c82216484587e110b620dc0118ca90196321cadc80dd81ba0fccb5c8bb281bb1ba406e40cb8c2a1d1c4ed83d5082a573c36b808d94e602a2028c251008600fc011826d00a202348ab80cb047e0f545398a371832307430a8523028a1ba408a96b9173a5e5461341159b7236ec5e696a281970944046915700a200fc1368043004632145b08c890472577430a87470a46216c42e81451026211437480cb182e4bc45d986db09da40fc38d8d271b79032e0118b6104721ce409080cb01bb5e54649408d80a209440218023011a32146438b610e6e048c11c838d01972d8427c821517650236539804307aa08fc01f826d0046306c0a88b4b0246274478f405184a2010406e82508087010c128802315d6014404689568087008c02180cb15b6037694680248197008c021803f15c6455c56f86152d0221648458ae70046592488e8ae4811b008c046825115ce008c36c8ab100222ba2046c023007e2b9c36b839115b501460118a7300a22b0a021c03f004601041288aeb14e62b0c021805187f20fdc54d816d1561010e2e98aeb15ba2ba416d86dd06da1c5c0568ab115d6232c81480430db60c0456d8eef2e7214cc0274043a39e19b439f844b2ce62b92020c2c9007f008c0218051007e2bac9e784470eca1d4456f8add0e521c9c39d8ae508ce010488a860f0c322ba457085f90bde1b74a2e93230996188c8ee404188961134aa38ada807f010c01f805100822ab43b2808d071a1d445ad8aaa811b010c01f804100a22ab43b28751154e4f3c55184670e761c9c394844715422a7c22691151556183c30c808d15490106021804101ba4f3c22387650ea21dec5818afd15f61cdc2a28115156a0fec582938d074e032a08ac38d01b9043e14a86e681bb010c02880410ef62c22020c04101ba041e12880eb804608a206ec38d008312cc028804300822b049e784470eca1d4455c8ab70e521c9c39d8abd08ce113488a860f0c322afc55d808d8bf21b7499185ee808301440218041166e00fc539808900a212cc190979900b1010601f84b3064229cc0448043088e0544002808d15920f241cb804115dd023601f8a73088e05440448005279e1b6c1fd8043024e089c56540418eca1cec3948751088e4f3c53980890966010c01f802300822c2c5878b1308ce0b9c33b8fb5025e3a0c75683ad05a63aca020c05f15962b44226804108ce125488a860f021e3f0a02fc377089a2192028ca730086008c01f8051079a2a6c3bd8adb08720a8c55886db07f2255a028c77b0086))))) (q (q (q (ReplayFast.packedGroup 6 0x78453989ad028a081451a85b922660de44728125261908163a487730ed601dc03d854d0c32178c2ee884d11ca20e442285c70b0e0de423390fd040a04fa0cfc07700ea067c3b58a7304b2094c0a288e52266171c51a837906061dd4a2085fd123a27f43d5911f1951094e12c8a7304ba094c3ba94410bfa09dc45d890d226606dc48a42778bfe17ec488425d86061dd480685fd04ba1ce41fc827711b227cc8998a1319021b5c510427780ee01d409387ab0f8620e42b48a6104d709ac8998275889a2352135c44d13e909764b8896b020a44cc0db897684b329cc020425394e60c0a0cfc19f125e17fc00a94711525092e01189bc833f067c122ca73132d067e03b80750e720fe4122895904961dc444293b90f9220cc51481e7033e2152125c9590db22a2a122c24b048a28a2125c07700ea4ee41258a0f0dae2a2a125d6db1525091615a8a92833f112c03d819f08ae283a0adc0231209010e5398012808309141e583d30086094c88e802302b60b9c020863b030a004400a92fb071e3e820adc24507960f4c02187650ea61cec393911d00820f3c61a8c2f02b6185412c824b004a30aa12cc041048a0f2c1e783d300861d943a98c2f17d230b2129c0410c7609141e583d3008606141c88041048a0f2c1e98043223a31ec3b2875318c618540ad873b1892092e233968128621632020c185008109160c2801684874b2c47f42418b6625a42d7423fa24a455c1288023062105ce487817284731fdc53a83ea846b00d424c95bc84675d54bc196fc845310a41c7842e844f15448fd421d817e476a0bdd66d248205ec53b81fa806711dc23c8033155108560118ca684170f2400b420588965202065c3f701950806b6d86070d7602d422b953700d6503c11b41f7879a078e539810483b74a34bac41d5804621da0e8c02304ed06de22687f2833f1b6c95f419b80465b1a086c10d065106663379572832f1824102413b9e1a04ea0cacf0d0709064678683dc80cb00bc032418f80465aa2009c0131905062e01185ea81b701d406d4189818a0bc20bac72f052105b636b84c081f3163c07c41658b921e620afc2a32f0610e209ec2a3027904d6151813482bb4474166415386be167c1518912828b31d405981448297008c140414598ea2ea405486d9028a052c63b87650ed6010489987510b8e31c41bc8737114220e4416884318ba32a4a2d8c432db608420a5cba9015202b436c87b5028b2f6c00a8b56827b027c21c413b8c0e0ab209ac35706c61552099c39900460ddc57541218aa217c42ca96692a85041656a81750242041402582c8820b04845648ac728922b5c0258439159e5ce4226852315324fe4082412182ea2b1c09097390a4604cc56b9157159644740a2823315a104ce54c875f01522b5c0258acf0e6a02b49fd888b1126273442f8aaf02665a0430982b5159904ce0ba8ac68243012c567410585462aba025c6dd0976012a079c6890d0219c440b40e58e3e103403840df83c20dd206cc93b01be036475585851cfd0266226945280af2e1459a404b807e008c36e80570e4e1a0c025809905a22b641a386a90d99026607985bf0b8a091436e80570e4e1a0c340811308be4f2c03885c905465bec539972f0a6210dc225804b020a0b8407286b30e120262072c05701e616fc2e4875c80af03cc2df82450dba171421d80570096039434090fb14e61a0cb9c8fad035a55fc1518ce1131a1ccc1d983ea80af03cc122872f0b8a015c94b866f0b7e076c079804b0dba195414f4057967a19bc02b8673009609d2079c0f3020a007c072865f0c02012c122812105fa5d7c0db412181e603940258053036d044eb38868281e70414072865f0c0a091430086dd2616012c37d81b714e63eb2025c105048a039436e811301e61a0c17e872f0e4e012c94b86010b8a197a079c6dd05ae1c5c29a82a3048a011408992f714e61c3caa282d301ca5ce49e48121026606c4abf802300e203cc91b813510522dd209ac0230d623a3c20c939282671b74539810501ca048432f86012e720a8cb3a8fad021a0aa2090c6dd05ae195438b4113820a091407286dd14f61a0c17e8671009642ac4ec845e820b5ce436e81050226048409981348227044c0638638826b1b7412280e516fa1c3c0a5870a82670414820824506ae028c36e8133024229cc04380e52ce6433c13d807101e6044c11588eb10de06c401f4133820a048407284f706da14b43258bee820b1b7408293290c961dd2082c245279e5ce41ab86270c52021c1b688ef125a0412090c64925c1045601795b6822741048fd82708223057461440e581ca195c97040e58dba0394329864d0e2e0d4438640e581ca054a082c24101e700844ad8931151a284418a8a5c81cb1b7485e40999e0a0262070c6710d0d0376011880681971b6c450406f8e8a0332033c28300a30bccadb951a808729cc4cc818504a21c1c5398c828083005c01f804100860f2c1e98a7318ed010e0118b2d09e629cc5674041807e008c020956d002e0f2c47387071655010601f87650ed61d4c2e68a73007e005c56783cf186601043b287530e4e1dac012806f09ed010601f8a7318e900ee10f86c92a821b3200bc03f0046010c00b8051199e00ecab6804080a3008c1ec8040807700fc011801700760e345de83f7008329cc610403b8eca) (q (ReplayFast.packedGroup 6 0x403b807b00ea01e404794710dc217e42fd891d06f20fd439b93b92ace051409f8125855651a2047c08f14cd045e08b86d70166282a08bc04700f601e408b81238da6097208bc00100f601d443a88730f9220cc96594cd121902563ee80470002002403b807b00ea01e448489e113821b5c4f494710dc240342fc89c513ae4ee44b2837b036e272c3a985570e66199c291882a811f17e49994047952600244f78001125e01dc03d804b14de4b2c3df8849008e4b9452d4047800224bc00489ef009629bc96587c510e21f241fa807b00f25b6c5078a8b0dae011a000c00104960004122800900020f244f740018012048c000408787fe01dc03d92e523925d4a039c041162d0006000801480c701ec03c86d9008f1b4438c8770806f28f489988ec80031bbc000808f006e18bc2689324806f00dc03d807500c63b8403c8ebd086a0f8c7678001008e51c404387791dca2d1437e4047806e01ec03a80631dc201e475e843507c63b3c04781ed008e01cc7524087811e045a01bc08f00c601dc03a90bf010e208c12394fd095e12b4a9b844501a259843dc80371d263a4423e8e96806f023c0ab826b1415000601b8001011e018c03a8079010e025409c8ec3095a018c03a800500f2142ca7d8a571d7e080c74e913f0c7a18241bc88e5024a051209cc3e3027207ea04ac063011e00dc04390bf00ea0004002824729fa12bc2568253088a034428b94fb2cc21ee40fd809507ca319c3a8813f2106067c58b8b1f024a44ac108409580ea01e47638ec30ef23aea01bc06300ea0004002808f00ee01ec03c8ebd086a0f8c767804729f6080c752860900e63b84195809511a2238446a88d911da105c36b803680e701dc03d807500f21de477285111dba18f44eb89fd148e298c20b86d70bc1011e031807500f610d403c8ebd07c63b3c0e0808f00e618d40238ee128e20cbc0f68ec91d4a10744e7861313ad025603d8075030e3a142cb8ede8003023c031807b00ea01e40cc8ebd086a0f8c0e081f11d9e51c4000804780ea01ec03c8ebd2a1618d477287791dc10006031843503e251c403d8075011e086c75280791d7a0f8c76781c503820bbc1f281d3000201cc06080950fc6011c9488dca812b01d403d80791d7a01cc00f817d11c6110c09f86fd012905f603d8075086a086c7528a4d02fa18bc7428ee1162e063476f87db1b9506660478063027212b40688515048e12bc22287b92cc2295c0ab81ff29c61824ad54157811e07c4a388204827353ec256408f80c601cc03b807500f217fc0e487d9086a07fc74682ef05da1bbc3c4813929f6023c03981c9086a01dc03c80751d1a0bb437790db0bfe07fc3ec8157296504e61248139094e438a0abc5ff039228b43a981570aae1ccc684862b06f60924ad5408fa2ae023a04dc3c91191025676a81f31d69023e2ff81ff09a60884278406383de018c3a686e1012a026c03b807b00f254dc7d7830d2615018e0f7806300ee01ec53389e914aa4b943098851116254144db838128560fb41fe830d113a066409f406383de026c53389e91416148c03183fd07fe50ac4db4063813617fc13b808f012a01dc03d80791f723ec47d9834100c6145411688ae84ef133c59191e884eb29cc4b2426b80ee01ec03c820513d22a0c52a913f0dae17841f88990840b27a403b8a55136e3dac51f41f38046420a0f7c1ef03e61dd4189820484a750f42ca8553095d08161d18302833f3ae477886991db5048e5398252813301040824009801229cc1298009033e1dac53985c904d60264a77810511fe1dd409185f9261a25f204cc2050ed629cc2de85c904ea425404c827684eb01dc03a88f9117e09d44a24099860612ec04c88bb2b8a238204cc07700ea04949868099123220fc3e487aa84ef01dc03a890d11aa27d413acb210f5509ae004819f0ed617242e18a7304d508163b58a730b861724102826b80822362102c76b0b9216f4539820504b222ec129c3030bd908161fd82050f8620e412981270aca151402088dc84a704149ee8976840b01dc03a87ab03ce048c082419f8012012c5494009833e0814004824500f601dc0cf82050012296c1298a29257a2144458825911ea09ac5228431137a5d4c1fe88530f9201d43d5892f04ae09d496b8a9284eb01d403b807b257a214c3e487ab002a24ba135c205033e0024135807b00ee296c1298a29257a2134422883921fa177c23e83a884d7067c10280090c26296a129c19f040a002412c88f52246265c39c8a5b00ee01ec972884904a624bc1fc889b15161b5c507967b1525094e0cf8205001226a4549400994e61dac03b800904a609ac02088d90b7223742a6861123aa2134422914104b909ae181807700f601e495e9551109e112c438826b01521b4ca40813e84d701ec03b92bd109a20e4aa8930d14d6049c45d86ef04e9094e004804111c10026181825312fa1dac2e38a17226628bc03a80790c5e06dc30a933713f222c48e183fd03c24284214842b1502269c48c81a1124a049c0048f3484a71dac2e383032266061403b807b00ea094c42987c904ee09ec50995510f5609ac850891484f744cc3b585c704a6212c42d80770ec2325a13bc253109a21144bb89710c22516c12ed11d027d094e03b807b257a42045094205833e29bc523820514e60c0c3ba42058ed6) (ReplayFast.packedGroup 6 0x18e07b80df06da0784886822501860d6ca5d8a5708c20dbc36e967514e602cc025809b2e5240842e3812b093200d48c3811b0ae615c40318b47053d026e06f836d03c203dc1ad94bb14e6012c36e85cd0eca1c9c39d975928ba0a5416b844b035a04740b390a12db602cc06f836d14e60a3c02581e114ae0ff423086dd2cea0d6c88e82cf2c86477428f809b02660f244f2817d08ce077c65a417d82325112099c1450422511204dca73006e04cc2b48a39107e08443ff95eb0135059e059973110dd0276230809c81ef1d94395817d01ee061c1ed807f01020fba04ec09d001628c4066811902cd061e06f87650e4e02cc0258a7303c21daca2e975905ae05f42e6973110de06b49a7954882fb037c3b287272eb20a5436e876b03c244741b68a73069602cc2e380250082041439c952507924a6c56d8a9b060a2ac20b3ce2d090e40d207bc02901be1d94393975905ae5174394876b0096173487d80f711de059c25194e882cf00a406f835b0eca1c9cbac82d701ee0b2c36e96750166540c08992e10c1608e207bc167045e042c0d640df80961b7438b80df01ee566c3b287270b42517206fc6dd223a0b8406f82e282b716e41644157858607d20a8c4cd23da17da09fc3530d261a447fc413bad4609c209cc0c3018e18da09bd4bb11bd04d6559872f0e56225478387f6826700dc61a8cff1a2253545b840cd93da2c3201bccf7056e29cc01b8379026a33b430a881b026633cc3a280cc826b00dc89982c8819b33d409a8bc91132033201bc03719f229cc02092f715dd00de5398036826729cc88e816282531b74341804b05ae1ab4198412583263eda000c0011295048e000920c80bb000402e412180021fe208bc7ed035a007a083c2650d7e17140e6850f0f4d03be0ca804b03221742060d1ab035902ae89981e2814f295c053409b991a1764644409580021bd2047c0232dd9021e1f8891a80f70f2c57f4079854626aa03bd5c30955016670d8e470d32397202bc01703ee007e59b9739020e2ab45608059161201e45968b3514e6041439c801f0cd206ec1be9672803f01645848b3514e6041456083f70e721b5c3f788710dba01dc57c801f201a015c3d286ca80b3007cb3d8b36803f2cd40838ac10db2007c539810500f62ab41fc8857162a1ce44508839275e2c9cb6d8b36803f007c0838ac0803f2c24539807b02a2215c556801f05ea022409b8059017e03bc9f294df2c0a029400e82f30b4612d47938f3b05ee3cca03dc07b00f2005200fc01f166e0d5c00f807b962a01e45968b350c4a5e0c0948b26803f01e459a8a73020a1ce456083f70db2007c04382fb00f5021e59a8ac10db229cc08283f7162a1ce404392f30e4219a40dd8b290d9d007e00f8087852a2cd456086d914e604141fb80790e7201ee00a885700f5007e03c8015158229cc42b815100b2021c0478137014a24b4060801f09563c9417b8f38811f025426c84d6810f29cc02c8087012a136426a8b3515821b64539810507ee1ce40478686812b29cc0a8885700f2174c7a7408794e6054442b8137014a02fc060801d003e0bcc2558f3080f71ff4099407980962cda03bca73031e041203ac7370ee101ae6258b5f01122ec2031c4570dc61a24aa395690b120484035404789ce532c101810b0155002636c83b88003008c023800900020f5c539895e808f00041e88008806f1d7c0b14009801229cc01180370022000436e804b2a6e011c031843921ee0c1c968842d01a60d0c452871280c71b743ba80012a6e011c056807b00ea3b8c36e84e109ca54f41ae952a808f0004056807b00f2406a01bc00113220f344db400984ea000401183cd133900060048001006e0964468403794e6000401b80771412011a01bc0090002021c01b893d07f61f143e4887100c62782000c001006e02545398932812b00dc0008023079224da000c09b012a29cc0238001022e53bc0a2899104861f0489983c712ed045e023809502460f2408b41238046021c965873907921f1c5ee89b2813729cc0238259020a078404d411783c226b204ac047012a09641e481e125ee232204aca73008e4bdc04c408f8cce4bca043c001012a00040048117121101de000800900ee01d448489650f56271201bc087006e011c004807700f6023c09189d7148e04941bc81390f7e21242f18a350ea6008c4d683cf27c6239209cc087024600dc047812506f2011c03b8a4700f604e42f19157146904e60438123011e00244eb807700ea0fd401b81e7023a44ac0a28739024a0de44288885027627f436b8a62824b291c00489d707ea01dc03d8075257a214c3e487ab03ce1d540a24123806e012c52a804b0dca048c439885100ee01ec95e88eb1445048e0258a83008e01ec03c8122811f021c000891d009624a2043c0370002002404789091232021c0ad408f806e002403b807b024a0fd41fc89cf12ca4b94427887113c201ec03c86d3011e04fa092c03714e601dc03d812525961efc42492e512fa0f2401189a6824b00dc004807700f601d44b289cf0e724b9442988510f9222143d589c513c2002436b89e92cf6270208bc3c902b5025653988fe811f1b940924037812a1f740238001011e249c5418a0328e21b842fc8a6325961f243e08863078e55bc01b408f822e04e436b808e827327f450d8a0a811f))) (q (ReplayFast.packedGroup 6 0x2fd459d402780e2051439e87631126217c8a18646800f02b4539875f000e0124013806300260f343da96f30e7a32c400c815f0ec603246698811111622448ae8669024e1fec41b88670d3a1a6c2b495790aca118c227854b00b9009e539802700c75adc054402794e61d7c01383cd0025009e003873d00e2009c53980ad0a0e01263bd875f0f0a057c00983f91021009e03c80ea800f01c4539875f08720a8c0038027002a11bc21c82a30de2255a013c6010eea19fc430810700bd001e21c8071004e4e945398439054e0a8c14c80710092005404a80270a6e02b404780a5082601043af80630b9606b4003842a812b545c0869686800f05ac2ce85970b36067414f803901360c6c94b88c1041a0f84003817123dd009e21c82a30de201245398537015a0054047809500e20a9c3af8261004e0d643ba8307084a0b5c3f2833f0c1a1fdc1f3827f0bce172c0d0846d28f5009e0388a73015a10e41518049002a023c3788537012a0a9c05282990ebe1dd4214860d21ee009c06085cb0342155c232866f0eae1e7c07c83e10b310306153827e812b10e415382a3002a029403880ad14e61d7c3b9867f0cf624d404a824f018210a487b80e5004f0b4c0d590cd1dde40a4805901f004e3e72072c439054600540388299054e02b4539875f04fe0a7c23285cb08e2039447d87b481830c1c21282d72dba08e413f829f1336172cae692a8812b10bc16b8063053e172c2cd8599021a06b2024c43905320a8c1538071015a29cc3af80490ee619fc33d826700be09947bf93c907fa43dc1ac870b05ae0b442df8407012a1be429d88d3150e1acc06384490c421d742af90f903a2277c00540958cc20a7c3c58519269623341b8404988720a8c03885ed14e602b404780950e5e09943ba90f90bf210bc0ba957f009102560388a73015a10e415185ed011e0994153868121f621bc06085bf012a018a060c07104ca10e4217842b05ae030204ac2d72791023e0208105152e0f341bf87b4810f1afc11585c5279901ee10581048017002c0478087004a3432005c133012a046c043800b0eca1d4c16482571ab601ec6ba409594e60104043800b2dea025203dc11b00f606dc97d8d8e823729cc02080870016097c97d8165164901ee0438a730016046c0b2812b00f5046e043802500161bbc69c407b8046326c03d8c40812b046c043408f94e6023c04a8086811f0f240438023011d021e09c800b0046021c539804102762b842a48cc4827729cc020800b079a185a00fc259003d04e66ce8133ae72002a095c6e32142002a047c0251989002e04780250015047e05995370dba080422b80b5028208da005c11f001604ac1e48d0c825729cc636411f80463312047c00b010f29cc0c5400b8046002a033c6012469002e08f800b011e3674043800b00221b7452e83db2e7a248427b803100ce14cc2958988810f002c0258d910022331c5c68a730d4e021c69d8279025620746ae412b809636440088c031a760f2c00f86dd14ba5ae42918d7727f2248414c844b204215ea047c11f011e1cf408f8011079a02b40438bbb143a330a08fca730016021c60f8c6d18de1d0c0088ba7015a0a248e7400b8ed6002c2e4825902370094592400b94e6002c04ac02518d9002e08d800b2266061408f8025223a35d452880951b29047e50480251ab5046e0128d8e80174cec317825900162c92043ca73010e0fe41fa8c3115da054c09e8c6e810f2bb45aa80870236054c5c6411b80462d8c1e68b5482330eac08f41138a6e1ce406f8dc081ef15143d740df9492051206cced32d5d026e53287a301350336020936a813b005416c4073827e0d92031c6fb17d9003e007890680bf010402b40258016012c36e8025267604e4048813a804b002c068911d0096017c01292eb0c5d0096012876a80bf09a402586dd0a722d1cb464059900a0162028c0cd06cd002e025876b001600962e0815a8017002c97580df0eca1c9ca2e87290dba1dac012800b03c20dbc1b68a730096055c16181510b9a52c49a7951110de06b2012c2d703b5002e3b2872b01be0db40f0800b221a1b740599675123d002e36e967501be29cc059805f001628243b2872b0e4e044cbac945d05ae00940d681672142545c4c683ee804b07849a786dd0eca1cacb3a80b300a20fba005c05f0dba078488e8a85004a59d406f835b059e1dac1b7836d0166012c2e69729230e01cc0058063013a2f7c0c088871799027604e8b1703ae39147c78fcd1ffa508c94d8eed01b2525a04ec09d1016046204ece451f1e06347e6407381be44741b7804b0dba1dac2e69729230e2a1453980730635026e7a28ddf091e3d2a02fc0df06da0dbc36e835b0166012c02f92fd0a05018e818902d019a046202fc0b30dba59d402887650e560cfc1f740258dba59d406f835b03c24474167876b00c60094b8d8688804b037c1b686dd0ed6018c3b2872906de012c012815128825442012c0df06da1b743b580630eca1c9c394836f0096017c01285cd034e428413782eb03960f6a049c21f2219017e06f80b30dba1d94393945d08960b5c14a876b00c608c4b3a835b03c24474167836f06da29cc025809b2e6209b4147826f1412087c04e846106362c7c0498211074227742b1883710b6017c1e4956313c9017e5b5805f1911026e02597310925) (q (ReplayFast.packedGroup 6 0xac12c80570b761e540298077042214dc0388455089604c40a08a73009a008c0d292ab00e6438c04b821f041a08cc05485b32e06003414980bd85ca05a2054d15704ce2214046883302da0652039c5bb22ae01dc108853700e211542a78241122e455c0dd96410dfa10bc16a807280ef099458882c509fe06d2026d157224a007a015d15700460134015823f224a07bc92080bd002900ae01180a902820134084805322ae02340158673116601fc06b402b80a6008c054807108aa05bc0a085bb009a04248ab854f005601fc24c86a508f6169c2d485e92a6e12ac03b851704160cb410890728057455c0468053004602a403884550282050c2dd804d0212153c06b802b070e42ec11a847b0b4e087c9f281f70376026c137811f028e04e465f8132828f06ac39c81fc8273125c0448ede823f455c09c8cbf036d035e038845522ae153c13987df010207c40f3826d092e035c0af86e5062d035e0e48739087902a6084966d24864904a7180cf029a11741f4872f01621f92026c10900463c3415986e301f6035c2b68147248222cc08f804d265602a2070d157003d014e2a787730aea15c4124805311520384397867300462654ad3857a80a7092408485750ee6014c340872f2b4e22ca124c7730aea15c43ca8680818709c412e9228810701fc04180c32451089e233911482d306ec0b4808c83ab0e2c10c40878256055c0888087049104f60ea813c83df025497e4169841605a20e4d31903dd0706041826c837306e4b8881c8817b02f412681c127ed0626539818883fb1bac3a281692abe4e420f4c02302a1073604a80eb033f59540bdc09500290476075801307ee4e4208bcdd9030d03c60e281e9033d025697880b304321a8404a40a1892e065204ac3b101665e0c04a868b04161bf429b8211129a174c839408782a202240e240439e923d0c23e8f52801f003c132803e801f003c021808725ee29cc97d81bc810f29cc021800f009608aa007c11d2e1a0ec4302825f001e19840788767009617b404384e30b7a144c0229219004605ec08b408780460474b86860504be003c33080f1076217b427180a1003a515c02281fd269e045c88e8942801f003c01f4043888e010c08e8447003e4ef40e694d9010e089a13bc277090a120c70442779c02123c7e7427584ba0292135c739026601ac11e8db2810b02fc12e857880871afc00f400b8016012c009400b848e04e410f8133048a051411e800b04d65dfc3b8885b0f924b24042804326421b7c0a28245004e54dcb1584ee84d704cc0a282470272087c12281ab26021eda005c1b904d609d4013800b2a6e004a13ac145048e04e409982452efe22b43098243aa0a090a135c247027204cc0a2823d048a5dfc10f87ef1062216c0dc81ab00d609ac291864284d705141228275049609ac24a94cc84eb0514123821f048a573c0e942718baa18d2137c5d5095d002e2f9800a84db17d4005426b8bee002a0e1c1c3001509a6252800a84cf18ac00541cf839e002a0e4c1c9001509762fd800a84a717e4005424b8aae002a077c73917ed032e39c80ca80f7010403d407d804a03ba03bc50b00ed01860118060809f01f40274079803a01e2049c4250125053e39b89a28147014c0a7406180820182027c04f014509261fa956a848f02cc0094245811a004c36c80b302710276025809c8487008c0c6423987760942119c73900d636d2086c10d03ed07561e481d4838f267c0f74189800e04e20c3c5a504a103e60e3800a811b008c0468186812b00640dd408d81f206241e4808c800f001c04a409d800e0272035c00700d5045e00381168223001c088422f800e08ca116c007069108ae003828a8377001c0dd4225800e324210fc00705b1086e00395308423001c25f420d800e13a2105c0070a09081600389c28403001cb9741ff800e5bf20fbc0072df507d6003969483e7001cab841f1800e28420f7c007133107b600389be83cf001c49841e3800e29c20efc0071529076e00389f083af001c6c441d3800e31920e8c0071a2d072e0038d22838b001c65241b7800e2f9a0d5c0071895067e0038d328333001c6754195800e352a0c9c007173506460038b48831f001c61d418d800e30a20c5c00718b106260038d20830f001c66c417d800e32520bac007196505c60038bf282cf001c6054165800e2f5a0afc00712b5056e0038da882af001c6674151800e2f1209fc00719b504f60038b748277001c5fd4139800e2ec2099c00716bd04ae0038b688237001c6b741158ef6043600380112ea903e60038a8d0e0e36c2075c0071829022e39c88a11072443c996808b2af103969a783b3235604541f6401f800e007a064c6e308a60382060d47d001502fe2a8800a800f008c00340ad8b2a002a054c6072d1502962f7800a8137134c005406380c61daa04ac0231a51023e84e91f5200501e605f818880e316ec94940638b9200fa02fcbaf024e2fc202ecd03004a29cc096405582d616a45b940278bfa002a003c75f14e6001c02f8027032201c4024c6dd00960152013c007015a29ccb9c80270152001c02486e917ca01c2024c007015a5ce41e68a73004e4fec449885f22ba0ff403884f70a3e012c1b684270462191c6654027809602cc03884f71242147c14a8027079a2ffc9fd87b511161b643fd8837176e) (ReplayFast.packedGroup 6 0x3401f805700aa013202bd3cb007d01560338006809b008c083402d88ce20ba015c0bf04e900460039123003d0026067913c800f29cc02b80090022013410f80072a5a00ac5f2962700aa00b2026d7390011001e53980570012004404e8a7300ae0024008800703a654b4015804b19020512004c00914e6004c1fc83f7039a064a004c08d02361cdc02b802b14e600242cf801901790026009811b0e6e00ac442883d0fde21c43b887ff1142015c00481bb004601c409f829506ee0e64026800f02f50026075866900120b94003934503ae03dc09f407182361b3c225800721fa075a02bc1f9005629cca96805700e2091c100882d115a067ca96800b0c1e090a038c0b30096015c539802b000e058c0cd82dd0259015e539803700ae00ac0108201000e5c7402e405780ae01c4059816480e329cc02b818f07ee0bd401b802b2e720814003888d00b9015eb9c8021056e012c2258057005629cca9681f300e2062417e8295011a2f74450883d221e55e40938a73027901c6099800b047a183c9ea405794e6052a015c02b03ee0084015810c80a704648e1402b805602cc029402b800e00aa029c09f03fd00ae0158053011a1b6436a973900ae00443ba81710276059c0c880270c2a29cc122822d10f22984360822280af00acb9c8053011a1b64010813b02ce06440b286150ca207a2015c05303ae08bc0c9811b0a8a056c04686d901d6077c3b68023027e1d3c978824504560ddc53087f1106a0a54424878700561b0c9f54053811a1b6402580eb022a07e2026c193027e046c11583f906ee57b403a402b8056094c999402b804200ac397804d019254d424c404d8e5e02c404a835f0b3e564c1ef80ed085900ae010801121ce091c39c8095011a064c0ad83f9009a043410980ef10e222b4b8281bb0056075c1088a06809b009c999402b849611ea010c02125e2091a010c0b303a9001e0038021002a116c00f4021800e07bc36e81f8800f00ac025802b004600840068007009a00b4029838b043e1ce45f280558dd23e841fe95fc80a7164c383404d80420034011802b000e00b4026926b004e0e2c10f80550e721d2406c404d80420034029804d0449014e0068053009a05c2029c02b000e49ac013800d0042008c016838b043e014a02ac1e30e0d014e2a383770aca20fc3ff8207073100b61c5821f022205440958175005a071493580270a8e1e74026c6d9011900b60a887390db622143e391431215001e01180210716087c39c800d000e05440be802d010e07143e493b2805b0034010838b004600ac00381110256055c0be823d02ea07b41ed855b005a009c026400780420e2c006800707920812003c02106ee00ac011838b043e0034128800700a60374065910f07320a5480884c705fa5d644a1872f0e4e01b494b405380420e2c3a4814b0792001c006816306ee087c39c80530a8e184c04686d9011d014e0ed802b0496009c1ed804daa6e073c136402b8042008c09f8377032603ac006811b04360e2c10f873903fe228488783990116023444287c7037605a40fe82fb02f10086539801300421e94122800d2a5a087c011818d0e924e441fe80131f420086006952d031e002c307818b043e091480088ad048500368ab800d277a4e140158537042203842dd80b716fe1dcc12e845d08aa0084341804d011a09bc31690691166125c0f8402180a600340708b7f08aa02dc12e85bb224a455c9de93850056084429b854f00420a8c9f28eeb00aa015c254843e80af455c0069385277a00ac29b821101c202dc12e802120d20284046405582de05ac8f388171f7607640f3402180aa0b5c00680e116fe44949c282a327ca455c015820d004211542dd93bd042214dc2a78a73102e087c119816b0362015c281842907fa01c42d797030e76082c08e4071801a03845bf844b22ae4ef49c2802b042202a202bc00d01c202dc12e8b7f0b764ef42a78241044209c202ac00d01c22dfc01084552f0a205a029c00d01c2455c2dd93bd270a00ac1088c78809b003407080b70ee616ec341862d081100ae006915700562dfc00f402ba2ae00ac2dd801e8057117436e9021001a4e149de91572586097400f802b0cfa04a402687572ba2014c1388221035d014e00693bd0dba4084961825d0056153c1439385004616bc2d58055010202e4062959b06da04d2026c00d25864e149de86dd2042117412e9157003e00ac33e8129036600349de86dd20421174961825d22ae4e1400f802b02d601348ee8177168e1c14527404d8dba4084063881680571b742639759047619cc31687952b06438c0b78270801b455c00f915700a60034098807108aa00ac0ef88168057014c038845522ae04c40a18b8b001a008c40b8049038d0036015800d01c216ec3ca9758801b003407d80e0801b455c00690e704310036029915704b2015c03884550b7600ac03b804d135e1cc428c8073034a003404182e903ca09f421540738056455c12c80570b7601344d787310a32153c029807108aa1cacba48077036a093c18e8455018501368ab80530056096402b85bb00ee084429b807108aa04c40a0854f009a06d4127826108f601cc06b808301aa01e401a40c39a12030a06bc51d041641ca039c05300e204c42dd91570a9e53ac21f87e704ea17a4105906b1f7a175c83b404da2ae)))) (q (q (ReplayFast.packedGroup 6 0xde42028ccd1afa368460485450ad20ddc23387d1107a1fc488a8ef91e323d2c347868d05fe0bec27d861d07560cd406d4053800e010c22587650e4e008c00a8011001a148c0298cbb170e354469883770dc60156b0e886480874e940214053800e148c02587650e761c9c011800d006a112c8b68053179e34ac6588ef90dc60eb434182d31e51014e5308545106a014c233804519a5014e88a863d1e31012e217800f00220e5400a8923001a00d439c8a7306da0b5c16a80410c2a012c093805f1ace01360378d6a8097001c0078015008218543b2873b00220e5c011800d006a1dac5c98b671702119c6979115269a12247f340459082422c30a80528083001c539800d037a44cc0088b87024e3542007c00f002a0044006841306f2049c202401d94e6003400e802f02a90056003801504be003412b82c8802b10bc00a9287061e4e5c0038a73001a4bdc18c4015885e0d7c0039287085e1dac020804501ea1f6c95680148087001c40f87648083001c006911d03c200fe4a18019864e0192008c01114e6006401d8c63003200fc01dc03b000d00fe0038a7300324bdc0a2803f223a003462b8c7b0e96005a01fc00714e60034012803f089a315a01fca73189200d40038a73001a00fc0128c56807f00fc225802b800e00ac3b2403f800e0044539800b007a051491a802703c252b43098bfd106a2104631802d18f500f60318006807707840ae401994e6026200bc615044d00460038a73008202aa006c00d0032004401d845727c90036003876b0022171c223800d2156008c00b8542801b008c53980410022115c006800700221dac91d85c70032111c364911d0eca1b3439584252d2e0fa200bc007223a0b9a006c0070ed6171c00c800d002244748b68573088e4bec4518aab002e2cbc2338b1a802f3d1476b81dd1f91004600b842f000e005c3b28729223a00643b58a730b8e111c006836b06da00f491c926d025e0b5c447820f015a01041a68537114600440218fd51dd23f647f5403d800e0db400b87650e5207843b585c7088e003401f8bd9007a02b4a5787ed069a14dc451804a807b001c1ac87650e56078401d95a7223a00643b58a730b8e06fc01e8943102e4b4408583ec807f10ac00bc007223a078400c876b14e6171c223800d21da261407f8479009a47fc212969706da4cac04d803f001a03fcb4b809b05aa010400b801112490136003876b0b8e006422386c9223a078411486cc8077001c88e81e100321dac2e3844706be248c01d92ce809705cc0088054808f1df42478489090638ca00cc007088e1bbc00c403f808e012a00cc007088e4ba49d08007009a182401f87650e5215f43b58a730b8e111c00681a500320d340208011114601568239075091a3942026c007088e26a400384472ad214da025c04b1c76394423e8e448097012c24584852079012e823848120a900fe304803f0ee9011e0208010807f001c304876b0b8e07842b98a730eca4474395861f296a011c84183e7068a271c049803e809337bc1d58e28808f001c3b585c70c3e52d433f82de807f080c02384bc806b447400340118c320042015c7272a8d00867c884851f31007e80284851ffd004e3b580068023184c58c400b804a001e008802114e6004400581cb0022002c003804d0331001e008800b031e1ce40b28007001a017410086db0026012c01f4013801600440e5400b8016012c024400b8016004c00f800704ba02fc05d801104020034015824503a606ac0a2806b0a460abc13584931b6900ae39c801300220804003800d03ee04b406e82af0295007e00580350386004c003801100aa007c0a4800704ba02b410196d10055007e005800700225ce402a80350386007c00681eb010a02b491d85d104aa00ac069837305c500ae003800d12a618dc0154055800e004c0088238806b002c009800704ba02fc008809b022e09b200fc011000e002c05f801f08aa061a00fc0070016097405f80130022003400f8085006a03e4060826d0a2a4a8c0fd93c70472024201ac0070016097405f881700fe070200fc00700220522009c007001602fc008800d08ae004c057819704a1004e003800b017e1fac78684570dc6004412880fb0262050440b8269046d002e003800b03ee003403e80110431002e003800d00aa004c0259739069a00d4005801f0022080401a889b1092422c4508007001a012c0fa94ed00ae41fa01ac007001a012c0fa834d0e7206ac03580671b6e4f94b394013802601540088201000e00340eb81950a9a00d2033c007001a012c0fa81bb2dc6023202bc007001a02349d886c7004603c201ac61900690156024804dacf6001a024c01103f100fe15781d0806b427c046401f8022001c006812c8023001c01f8010803302fc12e800d03d6096c04d826d00120582008c0110032007a008c057009a05ec01a80490022087c106805480af012401a821080ab001c00681d7140e056a026c0350022004a024c0070866007a009c739002500d600f80070bca012200fc035003e0db402686dd18d500d6003967b003f007c01a810d009a082c37e8007001a06ec3a2817b0022044c0118097043e075c381815a806b01341058007001a06ec3a2817b011a19a422b8f0d01f61b8c05a972b05460a9c098803503fe08dc134849503ea4ff2026c007007f) (q (ReplayFast.packedGroup 5 0x32c2016c0071412005a013c007002e007401383c9001629cc1ff913325ee051435a8c62804f001c0128a730046009c613402ba676001a013c007004a001c0118017004e44cc65d4027800e00741f88737002e008c97b800b137233343bb86b50c2a52ac36a83fd0c7e2d9c42d81b9106e0fa487e8389089603ca00ec005000e005c00985c7006e170402e85450016009c0028023003a324a013c007000a005c00985c90016345200ec0450c2a22da00bc007004a00560028a7300c100463b28006801b0034011800f06f200440028615006e19445398c1a8023001401b83c9001632c2007c00725ee00145398023019a00da006c00d042a00140038a73006e44cc03d400d800a001c01b83c9079e29cc626913302090016003800d007a0b240038011007a00340028379007e0fe401d8017046244cc01a87390eca054c39d8d511ace1854ae786410daa2d9442e8775108a00b40134005800e1d943938153002e098400a804f0ed6069c118803b2266008c01e801114e6104c237801d0056003c2028ccd181200141bb80890fe2043c69f402b80221ce430a95cf0c821b5442d83610d01007600387650e4e054c011801500222e1c0208cbb17f200141bb80891a6200ac371844b00a9005e003803b2266248c00b844b003a1134015c015002200ac5bb8d310de230e200ec007001a007200bc007001a005c00ec03b00221ce44918bf114e6005459f80351ace00748998d510c2a013201fc03b001a00545c04017800e007401d9133006a00543b2873b007e2e4c00b8b86807f001c00e803f0eca1cec01d9133004600d4008886506ee334c00b8cba807f001c14a80110eca1c9c1c9839709921a0a00ec0072266008c006803d006a00540088413001e0de420287650e76010c02580530ad220d4420801d035a056402b8865052a00fa02bc023007a00d4008872306ee32dc4f2858a803b001c007800d007a0de489980430096014c2b488351082008c3b2872b2b4e1cec00a8413080a061401a801114e621f400e8477128609dc14a80a301ce2194080872306ee32dc4f291650b15014e01a801514e6003422584890916011c3ea8de4808700f400683790076008c01a80150086014c00e8943052a015c225844d005634fa02bc015082600f4202800d06f200ec011801110ca0ddc6664053835a001c01189230eca1cac899934f07d203942174043800e00ec8998069007a00d4029883b104235f46d0804308ce112c2484053807a00341bc800f0ad2112c021404b800e44cc3b581a90346012c01a803b008645b402d844b0eca1cec00a8923234600140c28023001a00f4008841300a6) (ReplayFast.packedGroup 4 0x42908a2a8007004c00b8027030a003414c82a30082002c5398011004a003c023844b0cfe00ec233874b0066123c071802100060b3c366801f00aa013c02b949700a1000e071803d001a0a8c0208581001629cc18f800920be085c27d86150246051402583790006053c09083c900a500ce020874b08ce00f42c0800b14e600b430a8e45222a016c0248cb0804b0034151800b007a087402f4011801a0a8c0208581001600cc23c802505c1003600686830e4e0042006c035008200f4005801314e61b543b986e50dc600440268727001e1a1406f844b0e72005c0138019110a250c41e81a900da281487e800d00b90106021802b0081017e01f86cc8087004c539805f008601ea02fc00b14e6017a01fc0fd007d00b60168144807731ec01d83c919a500b666683c90059017e020805f1975018686f934b0149017e1e48c6280bb2e3c2918b7680330a6400c4005800a04da02dc005014d015e002910c80ab00141314053800a28ca027c0051349013600288da8097001461e4045800a52ea003c5c9000d010e2e080068083001402e4037800a00da01fc00506e500ee0028d1a805b001468a40278b8e001a012c0050d7100760068b80801f29cc00e8027004a0f2401683ff005600ec007814480771ad46264025800e008c013802d004a))) (q (ReplayFast.packedGroup 3 0x4d3c02b82a300aa01640288485091e106c0928f4a8023000400883450089004601a8001000a4d3c8418011030600a400d8031054900460098027019e00641674005800205fc0188181003600bc0678004801b000400981a30029000e1518002801311dc23c803101a2060a001c03514fd000601a800d0546010401e80170006000400980270b02002c5398cd708ee110400786d50ee61b8c03089e701be01742a68b39003900060078013002e000c0d4800d054e432c16982d7007a009c0c28041001629cc01d84670e960004244802d0c2a445401b8cb10792315a000c0e91f2240947ff8fcf1e960eb419182090206) (q (ReplayFast.packedGroup 1 0x4c0028007001a000410e85370dc60b84001803e800300040098005006a002400881a1033a0034539800f007200ec17082df002a0a8c02740158012) (ReplayFast.packedGroup 0 0x8c005802b0022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40017 : (runProg 6 (evenMask 217) (s40017,get4 s40017 0) p40017).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1.H1 := by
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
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
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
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
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h36 h44 h46 h56 h63 h64 h84 h93 h94 h100 h114 h116 h117 h127 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u92 := (R u28 Z1394 28)
  have u29 := (R u93 Z1447 93)
  have u50 := (R u114 Z2560 114)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s40017 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3581,Z7622,(R u1 Z4 1)⟩,⟨(R Z703 u94 94),Z4535,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R Z1574 u29 29),(R Z5289 u56 56),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R u126 Z2386 126),Z6786,(R u126 Z2386 126),(R u126 Z2386 126)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3835,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u65 Z840 65),(R (R Z4710 u56 56) u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u36 Z1822 36),(R Z5413 u117 117),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R (R (R u114 Z2607 114) u116 116) u122 122),Z6909,(R (R (R u114 Z2607 114) u116 116) u122 122),(R (R (R u114 Z2607 114) u116 116) u122 122)⟩⟩,⟨⟨Z387,Z4060,Z387,Z387⟩,⟨Z1092,Z4852,Z1092,Z1092⟩,⟨(R u7 Z1992 7),(R Z5621 u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z2875 u117 117) u127 127),Z7055,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨Z544,Z4286,Z544,Z544⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z5018 u56 56),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2189,(R Z5808 u56 56),Z2189,Z2189⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7265,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3656,(R Z7701 u44 44),(R u65 Z24 65)⟩,⟨(R u71 Z740 71),(R Z4575 u117 117),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u28 Z1623 28),Z5320,(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨Z2428,Z6823,Z2428,Z2428⟩⟩,⟨⟨Z296,Z3876,Z296,Z296⟩,⟨(R u84 Z901 84),Z4741,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1898,(R Z5460 u117 117),Z1898,Z1898⟩,⟨Z2651,Z6937,Z2651,Z2651⟩⟩,⟨⟨Z452,Z4102,Z452,Z452⟩,⟨(R u7 Z1132 7),Z4878,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u36 Z2035 36),(R Z5648 u117 117),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u57 Z2945 57),Z7081,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z579,Z4330,Z579,Z579⟩,⟨(R (R Z1339 u94 94) u122 122),Z5197,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2230,(R Z5844 u56 56),Z2230,Z2230⟩,⟨Z3386,Z7295,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3716,(R Z7804 u44 44),(R u1 Z40 1)⟩,⟨Z779,(R Z4612 u56 56),Z779,Z779⟩,⟨(R u65 Z1700 65),Z5365,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z6864,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩⟩,⟨⟨(R u71 Z322 71),Z3986,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u84 Z947 84),Z4782,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R Z1945 u46 46),Z5483,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2722,(R Z6978 u44 44),Z2722,Z2722⟩⟩,⟨⟨Z481,Z4210,Z481,Z481⟩,⟨(R u71 Z1169 71),Z4929,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2082 u100 100),Z5736,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R u57 Z3021 57),Z7147,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u93 Z628 93),Z4427,(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R Z1390 u92 92),(R Z5218 u117 117),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2278,Z6685,Z2278,Z2278⟩,⟨Z3452,Z7437,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3763,Z7831,(R u71 (R u65 Z115 65) 71)⟩,⟨Z801,Z4655,Z801,Z801⟩,⟨Z1765,(R Z5386 u117 117),Z1765,Z1765⟩,⟨(R Z2504 u128 128),Z6885,(R Z2504 u128 128),(R Z2504 u128 128)⟩⟩,⟨⟨(R u7 Z340 7),Z4019,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R (R u84 Z1021 84) u92 92) u116 116),Z4805,(R (R (R u84 Z1021 84) u92 92) u116 116),(R (R (R u84 Z1021 84) u92 92) u116 116)⟩,⟨Z1965,Z5600,Z1965,Z1965⟩,⟨(R u126 Z2813 126),Z7024,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z517,Z4256,Z517,Z517⟩,⟨(R u84 Z1220 84),Z4953,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2136,(R Z5770 u117 117),Z2136,Z2136⟩,⟨(R u28 Z3080 28),Z7195,(R u28 Z3080 28),(R u28 Z3080 28)⟩⟩,⟨⟨(R Z674 u46 46),(R Z4455 u117 117),(R Z674 u46 46),(R Z674 u46 46)⟩,⟨(R u93 Z1485 93),Z5263,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6743,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3506,(R Z7510 u116 116),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3609,(R Z7627 u44 44),(R u1 Z12 1)⟩,⟨(R u7 Z710 7),(R Z4542 u56 56),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1584,(R Z5295 u56 56),Z1584,Z1584⟩,⟨(R u126 Z2393 126),(R Z6791 u116 116),(R u126 Z2393 126),(R u126 Z2393 126)⟩⟩,⟨⟨Z267,Z3858,Z267,Z267⟩,⟨(R u65 Z849 65),(R Z4714 u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u36 Z1830 36),Z5434,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R (R (R u114 Z2612 114) u116 116) u122 122),(R Z6913 u44 44),(R (R (R u114 Z2612 114) u116 116) u122 122),(R (R (R u114 Z2612 114) u116 116) u122 122)⟩⟩,⟨⟨(R u65 Z415 65),Z4071,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1105,Z4857,Z1105,Z1105⟩,⟨(R u7 Z1997 7),Z5627,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2914,Z7062,Z2914,Z2914⟩⟩,⟨⟨Z548,Z4296,Z548,Z548⟩,⟨(R u121 (R u93 Z1280 93) 121),Z5027,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R Z2212 u44 44),(R Z5814 u56 56),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3325,(R Z7270 u116 116),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3670,(R (R Z7728 u44 44) u116 116),(R u65 Z28 65)⟩,⟨(R u71 Z748 71),Z4583,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),Z5325,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨Z2434,Z6849,Z2434,Z2434⟩⟩,⟨⟨(R u7 Z305 7),Z3880,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z907,(R Z4747 u117 117),Z907,Z907⟩,⟨Z1919,Z5465,Z1919,Z1919⟩,⟨Z2657,(R Z6942 u44 44),Z2657,Z2657⟩⟩,⟨⟨Z460,(R Z4111 u56 56),Z460,Z460⟩,⟨(R u7 Z1141 7),(R Z4885 u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2058,(R Z5713 u117 117),Z2058,Z2058⟩,⟨(R u121 Z2956 121),Z7100,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z587,Z4340,Z587,Z587⟩,⟨(R u28 Z1346 28),Z5201,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2235,(R Z5850 u56 56),Z2235,Z2235⟩,⟨Z3422,Z7301,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3733,(R Z7810 u116 116),(R u65 Z64 65)⟩,⟨Z785,Z4624,Z785,Z785⟩,⟨Z1706,(R Z5370 u56 56),Z1706,Z1706⟩,⟨Z2481,Z6868,Z2481,Z2481⟩⟩,⟨⟨(R u71 Z327 71),Z3991,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z954,Z4789,Z954,Z954⟩,⟨(R Z1950 u46 46),Z5489,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2735,Z6986,Z2735,Z2735⟩⟩,⟨⟨Z485,Z4224,Z485,Z485⟩,⟨(R u71 Z1175 71),Z4935,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2091 57),(R Z5748 u117 117),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7155,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u93 Z635 93),Z4434,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u28 Z1395 28),Z5237,(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨Z2287,Z6723,Z2287,Z2287⟩,⟨Z3458,Z7469,Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z141,Z3800,(R Z7835 u116 116),Z141⟩,⟨Z805,(R Z4664 u56 56),Z805,Z805⟩,⟨Z1782,Z5392,Z1782,Z1782⟩,⟨(R u57 Z2518 57),Z6889,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u7 Z344 7),Z4030,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1046,(R Z4810 u56 56),Z1046,Z1046⟩,⟨Z1971,(R Z5605 u56 56),Z1971,Z1971⟩,⟨Z2825,Z7028,Z2825,Z2825⟩⟩,⟨⟨Z522,Z4270,Z522,Z522⟩,⟨Z1224,Z4964,Z1224,Z1224⟩,⟨(R (R Z2162 u44 44) u46 46),Z5781,(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨(R (R (R Z3121 u92 92) u116 116) u122 122),(R Z7200 u116 116),(R (R (R Z3121 u92 92) u116 116) u122 122),(R (R (R Z3121 u92 92) u116 116) u122 122)⟩⟩,⟨⟨(R Z678 u46 46),(R Z4459 u56 56),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),Z5269,(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨Z2332,Z6751,Z2332,Z2332⟩,⟨Z3524,Z7551,Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3619,(R Z7639 u44 44),(R u1 Z16 1)⟩,⟨(R u7 Z719 7),Z4548,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1604 u127 127),(R (R Z5307 u56 56) u117 117),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2402,Z6809,Z2402,Z2402⟩⟩,⟨⟨Z288,Z3862,Z288,Z288⟩,⟨(R u65 Z856 65),(R Z4722 u56 56),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R u36 Z1840 36) u44 44),(R Z5439 u117 117),(R (R u36 Z1840 36) u44 44),(R (R u36 Z1840 36) u44 44)⟩,⟨Z2619,Z6924,Z2619,Z2619⟩⟩,⟨⟨(R u65 Z424 65),Z4083,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1118,(R Z4864 u117 117),Z1118,Z1118⟩,⟨(R u71 Z2013 71),Z5633,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R Z2927 u116 116),Z7069,(R Z2927 u116 116),(R Z2927 u116 116)⟩⟩,⟨⟨(R u28 Z554 28),(R Z4303 u56 56),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u28 Z1291 28),Z5040,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2219,Z5821,Z2219,Z2219⟩,⟨Z3353,(R Z7276 u116 116),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3675,Z7781,(R u65 Z32 65)⟩,⟨Z758,Z4592,Z758,Z758⟩,⟨(R u1 Z1663 1),Z5344,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2449,Z6855,Z2449,Z2449⟩⟩,⟨⟨(R u7 Z314 7),Z3885,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z917,Z4769,Z917,Z917⟩,⟨(R Z1923 u117 117),(R Z5470 u56 56),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R Z2661 u116 116),(R Z6957 u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨Z470,Z4116,Z470,Z470⟩,⟨(R u7 Z1148 7),Z4896,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2071,(R Z5722 u56 56),Z2071,Z2071⟩,⟨(R u121 Z2963 121),Z7112,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z595 u92 92),Z4351,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨Z1378,Z5206,Z1378,Z1378⟩,⟨Z2239,(R (R Z5869 u56 56) u117 117),Z2239,Z2239⟩,⟨Z3428,Z7338,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3739,Z7822,(R u65 Z68 65)⟩,⟨Z791,(R Z4637 u56 56),Z791,Z791⟩,⟨Z1743,Z5375,Z1743,Z1743⟩,⟨Z2487,Z6875,Z2487,Z2487⟩⟩,⟨⟨(R u71 Z331 71),Z3999,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u84 Z997 84),Z4794,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1955,(R Z5499 u117 117),Z1955,Z1955⟩,⟨(R Z2744 u61 61),(R Z7005 u44 44),(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨Z489,(R Z4240 u117 117),Z489,Z489⟩,⟨(R (R Z1205 u20 20) u56 56),Z4942,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u121 Z2115 121),(R Z5758 u56 56),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3046 121),(R Z7163 u44 44),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z647,Z4440,Z647,Z647⟩,⟨(R u28 Z1401 28),Z5242,(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨(R Z2293 u100 100),(R Z6729 u116 116),(R Z2293 u100 100),(R Z2293 u100 100)⟩,⟨Z3472,Z7473,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3806,(R (R Z7844 u44 44) u116 116),(R Z189 u100 100)⟩,⟨Z809,Z4668,Z809,Z809⟩,⟨Z1808,Z5398,Z1808,Z1808⟩,⟨(R u121 (R u114 Z2541 114) 121),Z6894,(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4039 u56 56),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u93 Z1060 93),Z4829,(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨Z1975,Z5610,Z1975,Z1975⟩,⟨(R u63 Z2840 63),Z7035,(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨Z529,Z4275,Z529,Z529⟩,⟨Z1228,Z4986,Z1228,Z1228⟩,⟨Z2175,Z5791,Z2175,Z2175⟩,⟨(R (R u62 (R (R Z3194 u46 46) u61 61) 62) u64 64),Z7224,(R (R u62 (R (R Z3194 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3194 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z685,Z4464,Z685,Z685⟩,⟨(R u62 Z1513 62),(R Z5274 u56 56),(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨(R Z2344 u125 125),Z6759,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3545,Z7602,Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3647,(R Z7671 u116 116),(R u65 Z20 65)⟩,⟨(R u7 Z725 7),Z4560,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u28 Z1611 28),Z5316,(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨(R u63 Z2413 63),Z6815,(R u63 Z2413 63),(R u63 Z2413 63)⟩⟩,⟨⟨Z292,Z3868,Z292,Z292⟩,⟨(R u114 (R u84 Z894 84) 114),Z4735,(R u114 (R u84 Z894 84) 114),(R u114 (R u84 Z894 84) 114)⟩,⟨Z1885,Z5455,Z1885,Z1885⟩,⟨Z2632,(R Z6928 u44 44),Z2632,Z2632⟩⟩,⟨⟨(R u65 Z431 65),Z4091,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1126 u94 94),Z4869,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u71 Z2021 71),(R Z5643 u117 117),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2935 57),Z7075,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u28 Z563 28),Z4308,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨Z1313,(R Z5052 u117 117),Z1313,Z1313⟩,⟨Z2223,(R (R Z5832 u56 56) u117 117),Z2223,Z2223⟩,⟨Z3376,(R Z7285 u116 116),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3710,Z7798,(R u1 Z36 1)⟩,⟨Z771,Z4602,Z771,Z771⟩,⟨(R u65 Z1692 65),(R Z5349 u56 56),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2453 u127 127),(R Z6859 u44 44),(R Z2453 u127 127),(R Z2453 u127 127)⟩⟩,⟨⟨(R u71 Z318 71),Z3974,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z942 u20 20),Z4775,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1931,(R Z5477 u117 117),Z1931,Z1931⟩,⟨Z2665,Z6968,Z2665,Z2665⟩⟩,⟨⟨Z477,Z4196,Z477,Z477⟩,⟨(R u71 Z1161 71),Z4921,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2078 u100 100),(R Z5729 u56 56),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7122,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z599,(R Z4360 u56 56),Z599,Z599⟩,⟨Z1385,Z5213,Z1385,Z1385⟩,⟨Z2271,Z6329,Z2271,Z2271⟩,⟨Z3446,Z7383,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3758,Z7826,(R u7 (R u1 Z89 1) 7)⟩,⟨Z797,Z4642,Z797,Z797⟩,⟨Z1756,Z5380,Z1756,Z1756⟩,⟨Z2495,(R (R Z6879 u44 44) u116 116),Z2495,Z2495⟩⟩,⟨⟨(R u7 Z335 7),Z4011,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R u84 Z1017 84) u92 92),Z4800,(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨Z1960,(R Z5504 u117 117),Z1960,Z1960⟩,⟨(R u62 Z2781 62),(R Z7018 u44 44),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z493,Z4247,Z493,Z493⟩,⟨(R u84 Z1213 84),Z4947,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u121 Z2123 121),(R Z5764 u117 117),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z3059 121),(R (R Z7168 u44 44) u116 116),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z657,Z4450,Z657,Z657⟩,⟨(R u28 Z1410 28),Z5258,(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨Z2313,Z6735,Z2313,Z2313⟩,⟨Z3500,(R Z7483 u44 44),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3824,(R Z7848 u116 116),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u1 Z817 1),(R Z4699 u56 56),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1816 u100 100),(R Z5408 u117 117),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R u114 Z2592 114),Z6898,(R u114 Z2592 114),(R u114 Z2592 114)⟩⟩,⟨⟨(R u71 Z368 71),Z4055,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1079,Z4836,Z1079,Z1079⟩,⟨(R u7 Z1984 7),Z5615,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2857,Z7046,Z2857,Z2857⟩⟩,⟨⟨Z538,Z4280,Z538,Z538⟩,⟨(R u121 Z1265 121),Z5010,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2185 u122 122),Z5797,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u63 Z3231 63),(R Z7261 u44 44),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z696,Z4523,Z696,Z696⟩,⟨(R u62 Z1519 62),(R Z5282 u56 56),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R u126 Z2377 126),Z6763,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3550,Z7613,Z3550,Z3550⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3583,Z7624,(R u1 Z5 1)⟩,⟨(R Z704 u94 94),(R Z4539 u117 117),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u93 Z1580 93),Z5290,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u126 Z2388 126),Z6788,(R u126 Z2388 126),(R u126 Z2388 126)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3837,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u65 Z843 65),(R (R Z4711 u56 56) u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u36 Z1824 36),(R Z5415 u56 56),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R (R (R u114 Z2608 114) u116 116) u122 122),Z6910,(R (R (R u114 Z2608 114) u116 116) u122 122),(R (R (R u114 Z2608 114) u116 116) u122 122)⟩⟩,⟨⟨(R u1 Z389 1),Z4062,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1101,Z4854,Z1101,Z1101⟩,⟨(R u7 Z1993 7),(R Z5622 u56 56),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z2876 u127 127),Z7056,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z545,Z4288,Z545,Z545⟩,⟨(R u121 Z1276 121),Z5019,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2204,Z5809,Z2204,Z2204⟩,⟨Z3318,Z7266,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3658,(R Z7714 u44 44),(R u65 Z25 65)⟩,⟨(R u71 Z742 71),(R Z4579 u56 56),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1630 u64 64),Z5322,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨Z2429,Z6824,Z2429,Z2429⟩⟩,⟨⟨Z297,Z3877,Z297,Z297⟩,⟨(R u114 (R u84 Z903 84) 114),Z4742,(R u114 (R u84 Z903 84) 114),(R u114 (R u84 Z903 84) 114)⟩,⟨Z1899,(R Z5461 u56 56),Z1899,Z1899⟩,⟨Z2652,Z6939,Z2652,Z2652⟩⟩,⟨⟨Z453,Z4103,Z453,Z453⟩,⟨(R u7 Z1135 7),(R Z4879 u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u36 Z2041 36),(R Z5650 u56 56),(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u57 Z2947 57),Z7087,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z581,Z4334,Z581,Z581⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),Z5198,(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨Z2232,Z5845,Z2232,Z2232⟩,⟨Z3388,Z7296,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3718,(R Z7806 u116 116),(R u1 Z41 1)⟩,⟨Z780,Z4614,Z780,Z780⟩,⟨(R u65 Z1701 65),Z5366,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z6865 u44 44),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩⟩,⟨⟨(R u71 Z324 71),Z3987,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u84 Z948 84),Z4784,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R Z1946 u46 46),(R Z5484 u117 117),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2725,Z6979,Z2725,Z2725⟩⟩,⟨⟨Z482,Z4212,Z482,Z482⟩,⟨(R u71 Z1171 71),Z4932,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2083,(R Z5744 u56 56),Z2083,Z2083⟩,⟨(R u57 Z3022 57),Z7149,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z629,Z4428,Z629,Z629⟩,⟨(R Z1391 u92 92),(R Z5219 u56 56),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2280,Z6713,Z2280,Z2280⟩,⟨Z3454,(R Z7440 u44 44),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3764,(R Z7832 u116 116),(R u71 (R u65 Z125 65) 71)⟩,⟨Z802,(R Z4659 u117 117),Z802,Z802⟩,⟨(R u36 Z1768 36),(R Z5387 u56 56),(R u36 Z1768 36),(R u36 Z1768 36)⟩,⟨(R Z2505 u128 128),Z6886,(R Z2505 u128 128),(R Z2505 u128 128)⟩⟩,⟨⟨(R u7 Z341 7),Z4022,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R (R u84 Z1022 84) u92 92) u116 116),Z4806,(R (R (R u84 Z1022 84) u92 92) u116 116),(R (R (R u84 Z1022 84) u92 92) u116 116)⟩,⟨Z1966,Z5601,Z1966,Z1966⟩,⟨(R u126 (R u114 Z2815 114) 126),(R Z7025 u116 116),(R u126 (R u114 Z2815 114) 126),(R u126 (R u114 Z2815 114) 126)⟩⟩,⟨⟨Z518,Z4262,Z518,Z518⟩,⟨(R u84 Z1221 84),Z4958,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R (R Z2157 u44 44) u46 46),(R Z5771 u56 56),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨(R (R Z3092 u44 44) u64 64),Z7197,(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨(R Z675 u46 46),(R Z4456 u117 117),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R u93 Z1487 93),(R Z5264 u117 117),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R Z2321 u61 61),(R Z6744 u44 44),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3517,(R Z7518 u44 44),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3610,(R (R Z7628 u44 44) u116 116),(R u1 Z13 1)⟩,⟨(R u7 Z713 7),(R Z4543 u56 56),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1585,Z5296,Z1585,Z1585⟩,⟨(R u126 Z2394 126),Z6799,(R u126 Z2394 126),(R u126 Z2394 126)⟩⟩,⟨⟨Z268,Z3859,Z268,Z268⟩,⟨(R u65 Z851 65),(R Z4715 u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u36 Z1831 36),Z5435,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2613,Z6919,Z2613,Z2613⟩⟩,⟨⟨(R u65 Z418 65),Z4072,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1106,Z4859,Z1106,Z1106⟩,⟨(R u71 Z2007 71),(R Z5628 u117 117),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2920,Z7063,Z2920,Z2920⟩⟩,⟨⟨(R u28 Z549 28),(R Z4298 u117 117),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨Z1288,Z5031,Z1288,Z1288⟩,⟨(R Z2213 u44 44),Z5818,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3326,Z7273,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3671,Z7777,(R u65 Z29 65)⟩,⟨(R u71 Z749 71),Z4584,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),Z5341,(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,⟨Z2438,Z6851,Z2438,Z2438⟩⟩,⟨⟨(R u7 Z306 7),Z3881,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u114 Z908 114),(R Z4748 u56 56),(R u114 Z908 114),(R u114 Z908 114)⟩,⟨(R Z1920 u117 117),Z5466,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2658,Z6943,Z2658,Z2658⟩⟩,⟨⟨Z462,(R Z4112 u56 56),Z462,Z462⟩,⟨(R u7 Z1143 7),(R Z4886 u56 56),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2059,(R Z5714 u56 56),Z2059,Z2059⟩,⟨(R u121 Z2957 121),Z7102,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z590,Z4342,Z590,Z590⟩,⟨(R u28 Z1347 28),Z5203,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2236,(R (R Z5863 u56 56) u117 117),Z2236,Z2236⟩,⟨Z3424,Z7302,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3735,(R (R Z7813 u44 44) u116 116),(R u65 Z65 65)⟩,⟨Z787,Z4631,Z787,Z787⟩,⟨Z1712,Z5371,Z1712,Z1712⟩,⟨Z2482,Z6869,Z2482,Z2482⟩⟩,⟨⟨(R u71 Z328 71),Z3992,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z958,Z4790,Z958,Z958⟩,⟨Z1951,(R Z5490 u117 117),Z1951,Z1951⟩,⟨(R Z2740 u61 61),(R Z6988 u44 44),(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨Z486,Z4228,Z486,Z486⟩,⟨Z1182,Z4937,Z1182,Z1182⟩,⟨(R u57 Z2093 57),(R Z5750 u56 56),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z3032 57),(R Z7156 u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u93 Z637 93),Z4435,(R u93 Z637 93),(R u93 Z637 93)⟩,⟨(R u28 Z1397 28),Z5238,(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨(R Z2289 u100 100),Z6725,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3469,(R Z7470 u44 44),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3801,Z7836,(R Z162 u20 20)⟩,⟨Z806,Z4665,Z806,Z806⟩,⟨Z1791,(R Z5393 u117 117),Z1791,Z1791⟩,⟨(R u57 Z2524 57),Z6890,(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨(R u71 Z361 71),Z4031,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1049 u29 29),Z4811,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z1972,Z5606,Z1972,Z1972⟩,⟨(R u63 Z2836 63),(R Z7029 u116 116),(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨Z523,Z4271,Z523,Z523⟩,⟨(R u84 Z1225 84),Z4982,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2164,(R (R Z5783 u56 56) u117 117),Z2164,Z2164⟩,⟨(R (R (R (R Z3123 u92 92) u116 116) u122 122) u128 128),Z7212,(R (R (R (R Z3123 u92 92) u116 116) u122 122) u128 128),(R (R (R (R Z3123 u92 92) u116 116) u122 122) u128 128)⟩⟩,⟨⟨Z679,(R Z4460 u56 56),Z679,Z679⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),Z5270,(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨Z2336,Z6755,Z2336,Z2336⟩,⟨Z3527,Z7558,Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3620,(R Z7641 u116 116),(R u1 Z17 1)⟩,⟨(R u7 Z720 7),Z4555,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1606,(R Z5308 u117 117),Z1606,Z1606⟩,⟨(R u63 Z2404 63),Z6811,(R u63 Z2404 63),(R u63 Z2404 63)⟩⟩,⟨⟨Z289,Z3863,Z289,Z289⟩,⟨Z859,(R Z4723 u56 56),Z859,Z859⟩,⟨(R (R u36 Z1842 36) u44 44),(R Z5440 u56 56),(R (R u36 Z1842 36) u44 44),(R (R u36 Z1842 36) u44 44)⟩,⟨Z2620,Z6925,Z2620,Z2620⟩⟩,⟨⟨(R u65 Z427 65),Z4086,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1121,(R Z4865 u56 56),Z1121,Z1121⟩,⟨(R u71 Z2016 71),(R Z5634 u117 117),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z2928 u128 128),Z7070,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨Z557,(R Z4304 u56 56),Z557,Z557⟩,⟨(R u28 Z1299 28),(R Z5048 u56 56),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2220,(R Z5828 u117 117),Z2220,Z2220⟩,⟨Z3355,Z7278,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3677,(R Z7789 u116 116),(R u65 Z33 65)⟩,⟨Z762,Z4594,Z762,Z762⟩,⟨(R u1 Z1672 1),Z5345,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2450 u127 127),Z6856,(R Z2450 u127 127),(R Z2450 u127 127)⟩⟩,⟨⟨(R u7 Z315 7),Z3886,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z938 u20 20),Z4771,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1924,Z5471,Z1924,Z1924⟩,⟨(R Z2662 u116 116),Z6964,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨Z472,Z4191,Z472,Z472⟩,⟨(R u7 Z1149 7),(R (R Z4898 u56 56) u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2072,Z5723,Z2072,Z2072⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7113,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R Z596 u92 92),(R Z4355 u117 117),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨Z1379,Z5209,Z1379,Z1379⟩,⟨Z2240,Z6041,Z2240,Z2240⟩,⟨Z3430,Z7365,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3741,(R Z7823 u44 44),(R u65 Z69 65)⟩,⟨Z794,(R Z4638 u56 56),Z794,Z794⟩,⟨(R u114 Z1744 114),Z5377,(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨Z2489,(R Z6876 u116 116),Z2489,Z2489⟩⟩,⟨⟨(R u71 Z332 71),Z4000,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u84 Z999 84),(R Z4795 u117 117),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1956,(R Z5500 u56 56),Z1956,Z1956⟩,⟨(R Z2745 u61 61),(R Z7012 u44 44),(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨Z490,(R Z4242 u56 56),Z490,Z490⟩,⟨(R (R Z1207 u20 20) u56 56),Z4943,(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R u121 Z2117 121),Z5759,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3047 121),Z7164,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z652,Z4441,Z652,Z652⟩,⟨(R u28 Z1404 28),(R Z5243 u117 117),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨(R Z2294 u100 100),Z6731,(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨Z3473,(R Z7479 u44 44),Z3473,Z3473⟩⟩⟩,⟨⟨⟨Z194,Z3808,(R Z7845 u44 44),Z194⟩,⟨Z810,(R Z4695 u117 117),Z810,Z810⟩,⟨(R Z1813 u100 100),(R Z5399 u117 117),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u121 (R u114 Z2542 114) 121),Z6895,(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩⟩,⟨⟨(R u71 Z365 71),Z4042,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1072 u117 117),Z4831,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1976,Z5612,Z1976,Z1976⟩,⟨(R u63 Z2842 63),Z7038,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨Z531,Z4276,Z531,Z531⟩,⟨Z1232,(R Z4987 u117 117),Z1232,Z1232⟩,⟨Z2177,(R Z5792 u117 117),Z2177,Z2177⟩,⟨(R u126 Z3207 126),(R Z7225 u116 116),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z687,Z4515,Z687,Z687⟩,⟨(R u62 Z1515 62),Z5275,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R Z2345 u125 125),(R Z6760 u44 44),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3546,(R Z7603 u116 116),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3649,(R Z7676 u116 116),(R u65 Z21 65)⟩,⟨(R u71 Z733 71),Z4564,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u28 Z1612 28),Z5317,(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨(R u63 Z2418 63),(R Z6816 u116 116),(R u63 Z2418 63),(R u63 Z2418 63)⟩⟩,⟨⟨Z293,Z3873,Z293,Z293⟩,⟨Z895,Z4736,Z895,Z895⟩,⟨Z1893,Z5456,Z1893,Z1893⟩,⟨Z2634,Z6933,Z2634,Z2634⟩⟩,⟨⟨Z436,Z4092,Z436,Z436⟩,⟨(R Z1127 u94 94),(R Z4873 u56 56),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u71 Z2022 71),(R Z5644 u56 56),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2936 57),Z7076,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z573,Z4318,Z573,Z573⟩,⟨Z1322,(R Z5054 u56 56),Z1322,Z1322⟩,⟨Z2224,(R Z5833 u117 117),Z2224,Z2224⟩,⟨Z3382,(R Z7287 u44 44),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3712,(R Z7799 u44 44),(R u1 Z37 1)⟩,⟨Z773,Z4603,Z773,Z773⟩,⟨(R u65 Z1694 65),Z5350,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2454,Z6860,Z2454,Z2454⟩⟩,⟨⟨(R u71 Z319 71),Z3975,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z943,Z4776,Z943,Z943⟩,⟨Z1936,(R Z5478 u56 56),Z1936,Z1936⟩,⟨(R u36 Z2674 36),Z6973,(R u36 Z2674 36),(R u36 Z2674 36)⟩⟩,⟨⟨Z478,Z4201,Z478,Z478⟩,⟨(R u71 Z1163 71),Z4922,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2079 u100 100),Z5730,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨Z3018,Z7123,Z3018,Z3018⟩⟩,⟨⟨(R Z620 u29 29),Z4362,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1387,Z5214,Z1387,Z1387⟩,⟨Z2272,Z6337,Z2272,Z2272⟩,⟨Z3447,(R Z7390 u116 116),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3759,(R Z7827 u44 44),(R u7 (R u1 Z99 1) 7)⟩,⟨Z798,Z4643,Z798,Z798⟩,⟨(R u114 Z1757 114),Z5382,(R u114 Z1757 114),(R u114 Z1757 114)⟩,⟨Z2498,(R Z6881 u116 116),Z2498,Z2498⟩⟩,⟨⟨(R u7 Z336 7),Z4014,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R (R u84 Z1018 84) u92 92) u116 116),Z4802,(R (R (R u84 Z1018 84) u92 92) u116 116),(R (R (R u84 Z1018 84) u92 92) u116 116)⟩,⟨Z1961,(R Z5506 u56 56),Z1961,Z1961⟩,⟨(R u62 Z2792 62),Z7019,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z503,Z4248,Z503,Z503⟩,⟨(R u84 Z1215 84),(R Z4948 u117 117),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u121 Z2125 121),(R Z5765 u56 56),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z3060 121),(R Z7169 u44 44),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z658,Z4451,Z658,Z658⟩,⟨(R u28 Z1413 28),Z5259,(R u28 Z1413 28),(R u28 Z1413 28)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6736,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3501,(R (R Z7484 u44 44) u116 116),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3825,(R (R Z7849 u44 44) u116 116),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u1 Z823 1),Z4702,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1817,(R Z5409 u56 56),Z1817,Z1817⟩,⟨(R u114 Z2593 114),(R Z6899 u116 116),(R u114 Z2593 114),(R u114 Z2593 114)⟩⟩,⟨⟨(R u71 Z369 71),Z4056,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1082,Z4849,Z1082,Z1082⟩,⟨(R u7 Z1986 7),Z5617,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2858,Z7048,Z2858,Z2858⟩⟩,⟨⟨Z540,Z4282,Z540,Z540⟩,⟨(R u121 (R u93 Z1268 93) 121),Z5013,(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨(R Z2186 u122 122),(R Z5798 u117 117),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7262,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z699 u94 94),Z4524,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u62 Z1520 62),Z5283,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u126 Z2380 126),Z6764,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3564,(R Z7614 u44 44),Z3564,Z3564⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3586,(R Z7625 u116 116),(R u1 Z6 1)⟩,⟨Z705,(R Z4540 u117 117),Z705,Z705⟩,⟨(R u93 Z1581 93),Z5293,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u126 Z2390 126),(R Z6789 u44 44),(R u126 Z2390 126),(R u126 Z2390 126)⟩⟩,⟨⟨Z247,Z3840,Z247,Z247⟩,⟨(R u65 Z845 65),(R (R Z4712 u56 56) u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u36 Z1825 36),Z5432,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R (R (R u114 Z2610 114) u116 116) u122 122),Z6911,(R (R (R u114 Z2610 114) u116 116) u122 122),(R (R (R u114 Z2610 114) u116 116) u122 122)⟩⟩,⟨⟨(R u1 Z392 1),Z4063,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1102,(R Z4855 u117 117),Z1102,Z1102⟩,⟨(R u7 Z1995 7),Z5623,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z2877 u117 117) u127 127),Z7059,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨Z546,Z4294,Z546,Z546⟩,⟨(R u121 Z1277 121),Z5021,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2207,(R (R Z5811 u56 56) u117 117),Z2207,Z2207⟩,⟨Z3322,Z7267,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3663,(R Z7716 u116 116),(R u65 Z26 65)⟩,⟨(R u71 Z745 71),(R Z4580 u56 56),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1640,(R Z5323 u117 117),Z1640,Z1640⟩,⟨Z2431,(R Z6827 u116 116),Z2431,Z2431⟩⟩,⟨⟨Z298,Z3878,Z298,Z298⟩,⟨(R u114 (R u84 Z905 84) 114),Z4743,(R u114 (R u84 Z905 84) 114),(R u114 (R u84 Z905 84) 114)⟩,⟨Z1902,Z5462,Z1902,Z1902⟩,⟨Z2655,Z6940,Z2655,Z2655⟩⟩,⟨⟨Z456,Z4104,Z456,Z456⟩,⟨(R u7 Z1137 7),(R Z4880 u56 56),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2045,Z5710,Z2045,Z2045⟩,⟨(R (R u57 Z2948 57) u61 61),Z7089,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z583,Z4338,Z583,Z583⟩,⟨Z1341,Z5199,Z1341,Z1341⟩,⟨Z2233,(R (R Z5847 u56 56) u117 117),Z2233,Z2233⟩,⟨Z3390,Z7298,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3719,(R Z7808 u44 44),(R u65 Z62 65)⟩,⟨Z782,Z4615,Z782,Z782⟩,⟨(R u65 Z1703 65),Z5368,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2479 u44 44) u64 64),Z6866,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩⟩,⟨⟨(R u71 Z325 71),Z3988,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u84 Z950 84),Z4786,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R Z1948 u46 46),(R Z5485 u56 56),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2729,(R Z6980 u116 116),Z2729,Z2729⟩⟩,⟨⟨Z483,Z4219,Z483,Z483⟩,⟨(R u71 Z1172 71),(R Z4933 u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2086 57),Z5745,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7153,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u93 Z631 93),Z4431,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R Z1392 u92 92),Z5220,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2281,Z6715,Z2281,Z2281⟩,⟨Z3455,(R Z7457 u44 44),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3784,(R Z7833 u44 44),(R u71 (R u65 Z126 65) 71)⟩,⟨Z803,(R Z4662 u56 56),Z803,Z803⟩,⟨(R u36 Z1770 36),Z5388,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R Z2506 u128 128),Z6887,(R Z2506 u128 128),(R Z2506 u128 128)⟩⟩,⟨⟨(R u7 Z342 7),Z4023,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1023,Z4808,Z1023,Z1023⟩,⟨Z1968,Z5603,Z1968,Z1968⟩,⟨(R u126 (R u114 Z2816 114) 126),Z7026,(R u126 (R u114 Z2816 114) 126),(R u126 (R u114 Z2816 114) 126)⟩⟩,⟨⟨Z519,Z4263,Z519,Z519⟩,⟨Z1222,Z4961,Z1222,Z1222⟩,⟨(R (R Z2159 u44 44) u46 46),Z5772,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨(R (R (R (R Z3119 u92 92) u116 116) u122 122) u128 128),(R Z7198 u44 44),(R (R (R (R Z3119 u92 92) u116 116) u122 122) u128 128),(R (R (R (R Z3119 u92 92) u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R Z676 u46 46),(R Z4457 u56 56),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R u93 Z1490 93),(R Z5265 u56 56),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2323,(R Z6746 u116 116),Z2323,Z2323⟩,⟨Z3519,(R Z7520 u116 116),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3611,(R Z7630 u116 116),(R u1 Z14 1)⟩,⟨(R u7 Z714 7),(R Z4544 u56 56),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u93 Z1590 93),(R Z5304 u56 56),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2396,(R Z6804 u116 116),Z2396,Z2396⟩⟩,⟨⟨Z269,Z3860,Z269,Z269⟩,⟨(R u65 Z853 65),(R Z4716 u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u36 Z1834 36),Z5436,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2614,Z6920,Z2614,Z2614⟩⟩,⟨⟨(R u65 Z421 65),Z4079,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1108,Z4860,Z1108,Z1108⟩,⟨(R u71 Z2010 71),(R Z5629 u56 56),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R Z2925 u116 116) u128 128),(R Z7064 u44 44),(R (R Z2925 u116 116) u128 128),(R (R Z2925 u116 116) u128 128)⟩⟩,⟨⟨Z551,(R Z4300 u117 117),Z551,Z551⟩,⟨(R u28 Z1289 28),Z5034,(R u28 Z1289 28),(R u28 Z1289 28)⟩,⟨(R Z2214 u44 44),(R Z5819 u117 117),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3337,(R Z7274 u44 44),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3672,Z7779,(R u65 Z30 65)⟩,⟨(R u71 Z751 71),Z4590,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1656 u94 94) u128 128),Z5342,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2440,Z6853,Z2440,Z2440⟩⟩,⟨⟨(R u7 Z309 7),Z3882,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u114 Z909 114),Z4749,(R u114 Z909 114),(R u114 Z909 114)⟩,⟨(R Z1921 u117 117),Z5468,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨Z2659,Z6952,Z2659,Z2659⟩⟩,⟨⟨Z467,Z4114,Z467,Z467⟩,⟨(R u7 Z1145 7),Z4887,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2064,Z5715,Z2064,Z2064⟩,⟨(R u121 Z2961 121),Z7104,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z593 u92 92),Z4343,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R u28 Z1349 28),(R Z5204 u117 117),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2237,(R Z5864 u117 117),Z2237,Z2237⟩,⟨Z3425,(R Z7303 u44 44),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3737,(R Z7817 u116 116),(R u65 Z66 65)⟩,⟨Z788,Z4632,Z788,Z788⟩,⟨(R u36 Z1723 36),Z5373,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2484,(R Z6872 u116 116),Z2484,Z2484⟩⟩,⟨⟨(R u71 Z329 71),Z3997,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z961,Z4791,Z961,Z961⟩,⟨Z1952,(R Z5491 u56 56),Z1952,Z1952⟩,⟨(R Z2741 u61 61),(R Z6990 u116 116),(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨Z487,Z4235,Z487,Z487⟩,⟨(R Z1203 u20 20),Z4939,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u57 Z2095 57),Z5753,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3033 57),Z7158,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u93 Z641 93),Z4438,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u28 Z1398 28),Z5239,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R Z2290 u100 100),Z6726,(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨Z3470,Z7471,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3803,(R (R Z7838 u44 44) u116 116),(R u84 Z181 84)⟩,⟨Z807,Z4666,Z807,Z807⟩,⟨Z1802,(R Z5394 u56 56),Z1802,Z1802⟩,⟨(R u57 Z2525 57),Z6892,(R u57 Z2525 57),(R u57 Z2525 57)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4035 u117 117),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u93 Z1051 93),Z4827,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z1973,Z5608,Z1973,Z1973⟩,⟨Z2837,(R Z7031 u44 44),Z2837,Z2837⟩⟩,⟨⟨Z525,Z4272,Z525,Z525⟩,⟨(R u84 Z1226 84),Z4983,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2166,(R Z5784 u117 117),Z2166,Z2166⟩,⟨(R u62 Z3188 62),Z7220,(R u62 Z3188 62),(R u62 Z3188 62)⟩⟩,⟨⟨Z682,Z4462,Z682,Z682⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),Z5272,(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨Z2339,Z6756,Z2339,Z2339⟩,⟨Z3531,(R Z7559 u116 116),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3644,(R Z7663 u44 44),(R u1 Z18 1)⟩,⟨(R u7 Z722 7),Z4556,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u28 Z1607 28),(R Z5310 u56 56),(R u28 Z1607 28),(R u28 Z1607 28)⟩,⟨(R u63 Z2407 63),Z6812,(R u63 Z2407 63),(R u63 Z2407 63)⟩⟩,⟨⟨Z290,Z3864,Z290,Z290⟩,⟨Z864,(R Z4724 u56 56),Z864,Z864⟩,⟨Z1871,Z5441,Z1871,Z1871⟩,⟨Z2623,Z6926,Z2623,Z2623⟩⟩,⟨⟨(R u65 Z428 65),Z4087,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1123 u94 94),Z4866,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u71 Z2018 71),(R Z5635 u56 56),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z2929 u116 116) u128 128),Z7071,(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨(R u28 Z558 28),Z4306,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u28 Z1300 28),Z5049,(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2221,(R Z5829 u56 56),Z2221,Z2221⟩,⟨Z3357,(R Z7283 u44 44),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3707,(R Z7794 u116 116),(R u65 Z34 65)⟩,⟨Z769,Z4595,Z769,Z769⟩,⟨(R u1 Z1678 1),Z5347,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R Z2451 u127 127),Z6857,(R Z2451 u127 127),(R Z2451 u127 127)⟩⟩,⟨⟨(R u7 Z316 7),Z3911,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z940 u20 20),Z4773,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1925,Z5473,Z1925,Z1925⟩,⟨(R Z2663 u116 116),Z6965,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨Z473,Z4192,Z473,Z473⟩,⟨Z1151,(R Z4899 u117 117),Z1151,Z1151⟩,⟨Z2076,Z5727,Z2076,Z2076⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7115,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R Z597 u92 92),(R Z4358 u56 56),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨Z1381,Z5211,Z1381,Z1381⟩,⟨Z2241,Z6081,Z2241,Z2241⟩,⟨Z3443,(R Z7373 u44 44),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3756,Z7824,(R u65 Z70 65)⟩,⟨Z795,(R Z4639 u56 56),Z795,Z795⟩,⟨(R u114 Z1746 114),(R Z5378 u117 117),(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨Z2491,Z6877,Z2491,Z2491⟩⟩,⟨⟨(R u71 Z333 71),Z4007,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u84 Z1002 84),(R Z4796 u56 56),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1957,Z5501,Z1957,Z1957⟩,⟨Z2772,Z7016,Z2772,Z2772⟩⟩,⟨⟨Z491,(R Z4243 u56 56),Z491,Z491⟩,⟨(R (R Z1208 u20 20) u56 56),Z4944,(R (R Z1208 u20 20) u56 56),(R (R Z1208 u20 20) u56 56)⟩,⟨(R u121 Z2119 121),Z5761,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3048 121),(R Z7165 u116 116),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z653,Z4442,Z653,Z653⟩,⟨(R u28 Z1406 28),(R Z5244 u56 56),(R u28 Z1406 28),(R u28 Z1406 28)⟩,⟨Z2295,Z6732,Z2295,Z2295⟩,⟨Z3489,Z7480,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3809,(R Z7846 u116 116),(R u7 (R u1 Z195 1) 7)⟩,⟨Z811,(R Z4696 u117 117),Z811,Z811⟩,⟨(R Z1814 u100 100),(R Z5400 u56 56),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u121 Z2547 121),Z6896,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 Z366 71),Z4043,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1076,Z4833,Z1076,Z1076⟩,⟨Z1977,(R Z5613 u117 117),Z1977,Z1977⟩,⟨(R u63 Z2843 63),Z7041,(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨Z532,Z4278,Z532,Z532⟩,⟨Z1235,Z4989,Z1235,Z1235⟩,⟨Z2180,(R Z5793 u56 56),Z2180,Z2180⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),Z7226,(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩⟩,⟨⟨Z689,Z4519,Z689,Z689⟩,⟨(R u62 Z1516 62),Z5277,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R Z2346 u125 125),Z6761,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3547,Z7604,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3651,Z7679,(R u65 Z22 65)⟩,⟨(R u71 Z736 71),Z4570,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1614,Z5318,Z1614,Z1614⟩,⟨(R u63 Z2420 63),Z6817,(R u63 Z2420 63),(R u63 Z2420 63)⟩⟩,⟨⟨Z294,Z3874,Z294,Z294⟩,⟨(R u114 Z897 114),Z4738,(R u114 Z897 114),(R u114 Z897 114)⟩,⟨Z1894,Z5457,Z1894,Z1894⟩,⟨Z2635,Z6934,Z2635,Z2635⟩⟩,⟨⟨Z440,Z4095,Z440,Z440⟩,⟨(R Z1128 u94 94),Z4874,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u71 Z2023 71),Z5645,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2940 57),Z7077,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z576,Z4319,Z576,Z576⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),Z5193,(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨Z2225,(R Z5835 u56 56),Z2225,Z2225⟩,⟨Z3384,(R (R Z7288 u44 44) u116 116),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3713,Z7800,(R u1 Z38 1)⟩,⟨Z774,(R Z4607 u117 117),Z774,Z774⟩,⟨(R u65 Z1695 65),Z5363,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2463,(R Z6861 u116 116),Z2463,Z2463⟩⟩,⟨⟨(R u71 Z320 71),Z3976,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u84 Z944 84),Z4779,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1937,Z5479,Z1937,Z1937⟩,⟨(R (R (R Z2688 u20 20) u50 50) u56 56),Z6976,(R (R (R Z2688 u20 20) u50 50) u56 56),(R (R (R Z2688 u20 20) u50 50) u56 56)⟩⟩,⟨⟨Z479,Z4203,Z479,Z479⟩,⟨(R u71 Z1165 71),Z4924,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2080,(R Z5734 u117 117),Z2080,Z2080⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7145,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z621,Z4363,Z621,Z621⟩,⟨(R Z1388 u92 92),Z5215,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2274,(R Z6341 u116 116),Z2274,Z2274⟩,⟨Z3449,Z7391,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3760,(R (R Z7828 u44 44) u116 116),(R u7 (R u1 Z100 1) 7)⟩,⟨Z799,Z4644,Z799,Z799⟩,⟨(R u114 Z1758 114),Z5383,(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨(R Z2501 u128 128),(R Z6883 u116 116),(R Z2501 u128 128),(R Z2501 u128 128)⟩⟩,⟨⟨(R u7 Z338 7),Z4015,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R u84 Z1019 84) u116 116),Z4803,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1962,Z5598,Z1962,Z1962⟩,⟨(R u126 (R u114 Z2809 114) 126),Z7022,(R u126 (R u114 Z2809 114) 126),(R u126 (R u114 Z2809 114) 126)⟩⟩,⟨⟨Z514,Z4254,Z514,Z514⟩,⟨Z1217,(R Z4949 u56 56),Z1217,Z1217⟩,⟨(R u121 Z2126 121),Z5766,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z3069 u127 127),Z7189,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z663,Z4452,Z663,Z663⟩,⟨(R u28 (R Z1419 u20 20) 28),Z5260,(R u28 (R Z1419 u20 20) 28),(R u28 (R Z1419 u20 20) 28)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6740,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3503,Z7498,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3830,(R Z7852 u116 116),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u1 Z825 1),Z4703,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u36 Z1819 36),Z5410,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u114 Z2596 114),Z6900,(R u114 Z2596 114),(R u114 Z2596 114)⟩⟩,⟨⟨(R u71 Z370 71),Z4058,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1084,Z4850,Z1084,Z1084⟩,⟨(R u7 Z1987 7),Z5618,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z2872 u117 117) u127 127),(R Z7049 u44 44),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨Z541,Z4283,Z541,Z541⟩,⟨(R u121 Z1270 121),Z5016,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2187 u122 122),(R Z5799 u56 56),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7263 u116 116),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z701 u94 94),Z4527,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1553,Z5285,Z1553,Z1553⟩,⟨(R u126 Z2382 126),(R Z6777 u116 116),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3566,Z7615,Z3566,Z3566⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3606,Z7626,(R u1 Z7 1)⟩,⟨(R u7 Z707 7),(R Z4541 u56 56),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u93 Z1582 93),(R Z5294 u117 117),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u126 Z2391 126),Z6790,(R u126 Z2391 126),(R u126 Z2391 126)⟩⟩,⟨⟨Z263,Z3854,Z263,Z263⟩,⟨(R u65 Z847 65),(R Z4713 u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u36 Z1828 36),Z5433,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R (R u114 Z2611 114) u122 122),Z6912,(R (R u114 Z2611 114) u122 122),(R (R u114 Z2611 114) u122 122)⟩⟩,⟨⟨(R u1 Z398 1),Z4070,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1103,(R Z4856 u56 56),Z1103,Z1103⟩,⟨(R u7 Z1996 7),Z5625,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2908,Z7061,Z2908,Z2908⟩⟩,⟨⟨Z547,Z4295,Z547,Z547⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5026 u56 56),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R Z2210 u44 44),(R Z5812 u117 117),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3323,(R Z7268 u44 44),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3668,Z7717,(R u65 Z27 65)⟩,⟨(R u71 Z746 71),Z4582,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1653 u92 92) u94 94),(R Z5324 u56 56),(R (R Z1653 u92 92) u94 94),(R (R Z1653 u92 92) u94 94)⟩,⟨Z2432,Z6832,Z2432,Z2432⟩⟩,⟨⟨(R u7 Z304 7),Z3879,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u114 (R u84 Z906 84) 114),Z4746,(R u114 (R u84 Z906 84) 114),(R u114 (R u84 Z906 84) 114)⟩,⟨Z1908,Z5464,Z1908,Z1908⟩,⟨Z2656,Z6941,Z2656,Z2656⟩⟩,⟨⟨Z459,(R Z4107 u117 117),Z459,Z459⟩,⟨(R u7 Z1139 7),Z4881,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u36 Z2048 36),Z5712,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u121 Z2955 121),Z7090,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z585,Z4339,Z585,Z585⟩,⟨(R u28 Z1342 28),Z5200,(R u28 Z1342 28),(R u28 Z1342 28)⟩,⟨Z2234,(R Z5848 u117 117),Z2234,Z2234⟩,⟨Z3412,Z7300,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3722,Z7809,(R u65 Z63 65)⟩,⟨Z783,Z4623,Z783,Z783⟩,⟨(R u65 Z1704 65),(R Z5369 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z6867 u116 116),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩⟩,⟨⟨(R u71 Z326 71),Z3990,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u84 Z952 84),Z4788,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z1949 u46 46),Z5486,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2731,Z6981,Z2731,Z2731⟩⟩,⟨⟨Z484,Z4220,Z484,Z484⟩,⟨(R u71 Z1174 71),(R Z4934 u56 56),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2089 57),(R (R Z5747 u56 56) u117 117),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z7154 u44 44),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z632,Z4432,Z632,Z632⟩,⟨Z1393,Z5236,Z1393,Z1393⟩,⟨Z2284,Z6716,Z2284,Z2284⟩,⟨Z3456,Z7461,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3789,Z7834,(R u71 (R u65 Z127 65) 71)⟩,⟨Z804,(R Z4663 u56 56),Z804,Z804⟩,⟨(R u36 Z1773 36),Z5390,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2507,Z6888,Z2507,Z2507⟩⟩,⟨⟨(R u7 Z343 7),Z4024,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1044 u29 29),(R Z4809 u117 117),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z1969,(R Z5604 u117 117),Z1969,Z1969⟩,⟨(R u126 Z2818 126),(R Z7027 u44 44),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z520,Z4264,Z520,Z520⟩,⟨Z1223,(R Z4963 u56 56),Z1223,Z1223⟩,⟨(R Z2161 u46 46),(R Z5780 u56 56),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R (R (R Z3120 u92 92) u122 122) u128 128),Z7199,(R (R (R Z3120 u92 92) u122 122) u128 128),(R (R (R Z3120 u92 92) u122 122) u128 128)⟩⟩,⟨⟨(R Z677 u46 46),(R Z4458 u56 56),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),Z5266,(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨Z2325,Z6749,Z2325,Z2325⟩,⟨Z3521,(R Z7550 u116 116),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3613,Z7631,(R u1 Z15 1)⟩,⟨(R u7 Z716 7),Z4547,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u93 Z1591 93),Z5305,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2401,Z6806,Z2401,Z2401⟩⟩,⟨⟨Z287,Z3861,Z287,Z287⟩,⟨(R u65 Z854 65),(R Z4721 u56 56),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u36 Z1837 36),Z5438,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨Z2617,Z6923,Z2617,Z2617⟩⟩,⟨⟨(R u65 Z422 65),Z4082,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1114,Z4863,Z1114,Z1114⟩,⟨(R u71 Z2012 71),Z5630,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R Z2926 u116 116) u128 128),Z7067,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨(R u28 Z552 28),(R Z4302 u56 56),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u28 Z1290 28),(R Z5039 u56 56),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2217,(R Z5820 u56 56),Z2217,Z2217⟩,⟨Z3351,Z7275,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3674,(R Z7780 u116 116),(R u65 Z31 65)⟩,⟨Z754,Z4591,Z754,Z754⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),Z5343,(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨(R Z2448 u127 127),(R Z6854 u116 116),(R Z2448 u127 127),(R Z2448 u127 127)⟩⟩,⟨⟨(R u7 Z310 7),Z3883,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u114 Z910 114),Z4768,(R u114 Z910 114),(R u114 Z910 114)⟩,⟨(R Z1922 u117 117),(R Z5469 u117 117),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R Z2660 u116 116),(R Z6955 u44 44),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨Z469,Z4115,Z469,Z469⟩,⟨(R u7 Z1146 7),(R Z4895 u56 56),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2070,Z5718,Z2070,Z2070⟩,⟨(R u121 Z2962 121),Z7110,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z594,Z4350,Z594,Z594⟩,⟨Z1358,(R Z5205 u56 56),Z1358,Z1358⟩,⟨Z2238,(R Z5866 u56 56),Z2238,Z2238⟩,⟨Z3427,Z7337,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3738,(R Z7821 u116 116),(R u65 Z67 65)⟩,⟨Z790,(R Z4636 u117 117),Z790,Z790⟩,⟨(R u36 Z1727 36),Z5374,(R u36 Z1727 36),(R u36 Z1727 36)⟩,⟨Z2485,(R Z6874 u44 44),Z2485,Z2485⟩⟩,⟨⟨(R u71 Z330 71),Z3998,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z969,Z4792,Z969,Z969⟩,⟨Z1954,Z5492,Z1954,Z1954⟩,⟨(R Z2743 u61 61),Z7003,(R Z2743 u61 61),(R Z2743 u61 61)⟩⟩,⟨⟨Z488,Z4236,Z488,Z488⟩,⟨(R (R Z1204 u20 20) u56 56),Z4941,(R (R Z1204 u20 20) u56 56),(R (R Z1204 u20 20) u56 56)⟩,⟨(R u121 Z2112 121),Z5754,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z3034 57),(R Z7159 u44 44),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u93 Z644 93),Z4439,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u28 Z1400 28),Z5240,(R u28 Z1400 28),(R u28 Z1400 28)⟩,⟨(R Z2292 u100 100),(R Z6727 u44 44),(R Z2292 u100 100),(R Z2292 u100 100)⟩,⟨Z3471,(R Z7472 u116 116),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3805,(R Z7843 u44 44),(R u84 Z184 84)⟩,⟨Z808,Z4667,Z808,Z808⟩,⟨Z1805,Z5395,Z1805,Z1805⟩,⟨(R u121 (R u114 Z2535 114) 121),Z6893,(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4038 u56 56),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u93 Z1054 93),Z4828,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z1974,Z5609,Z1974,Z1974⟩,⟨(R u63 Z2839 63),(R (R Z7032 u44 44) u116 116),(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨Z526,Z4274,Z526,Z526⟩,⟨(R u84 Z1227 84),Z4984,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2173,(R Z5786 u56 56),Z2173,Z2173⟩,⟨(R u62 Z3192 62),(R Z7223 u44 44),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z683,Z4463,Z683,Z683⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5273 u117 117),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R Z2342 u125 125),Z6757,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3542,Z7598,Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3645,(R Z7665 u116 116),(R u65 Z19 65)⟩,⟨(R u7 Z723 7),Z4559,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1609,Z5314,Z1609,Z1609⟩,⟨(R u63 Z2411 63),Z6813,(R u63 Z2411 63),(R u63 Z2411 63)⟩⟩,⟨⟨Z291,Z3866,Z291,Z291⟩,⟨(R (R Z887 u20 20) u50 50),Z4734,(R (R Z887 u20 20) u50 50),(R (R Z887 u20 20) u50 50)⟩,⟨Z1879,Z5454,Z1879,Z1879⟩,⟨Z2629,Z6927,Z2629,Z2629⟩⟩,⟨⟨(R u65 Z430 65),Z4088,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1124 u94 94),Z4868,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u71 Z2019 71),Z5636,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z2930 u116 116) u128 128),Z7073,(R (R Z2930 u116 116) u128 128),(R (R Z2930 u116 116) u128 128)⟩⟩,⟨⟨(R u28 Z560 28),Z4307,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u28 Z1302 28),(R (R Z5051 u56 56) u117 117),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2222,Z5830,Z2222,Z2222⟩,⟨Z3373,Z7284,Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z35,Z3708,(R Z7796 u116 116),Z35⟩,⟨Z770,Z4596,Z770,Z770⟩,⟨(R u65 Z1689 65),(R Z5348 u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2452 u127 127),Z6858,(R Z2452 u127 127),(R Z2452 u127 127)⟩⟩,⟨⟨(R u7 Z317 7),Z3955,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z941 u20 20),Z4774,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1928,Z5474,Z1928,Z1928⟩,⟨(R Z2664 u116 116),(R Z6967 u44 44),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨Z476,Z4195,Z476,Z476⟩,⟨(R u71 Z1158 71),(R Z4901 u56 56),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2077 u100 100),(R Z5728 u117 117),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7120,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R Z598 u92 92),(R Z4359 u56 56),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨Z1384,Z5212,Z1384,Z1384⟩,⟨Z2269,Z6089,Z2269,Z2269⟩,⟨Z3445,(R Z7381 u116 116),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3757,(R Z7825 u116 116),(R u65 Z71 65)⟩,⟨Z796,(R Z4640 u56 56),Z796,Z796⟩,⟨(R u114 Z1755 114),(R Z5379 u56 56),(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨Z2493,(R Z6878 u44 44),Z2493,Z2493⟩⟩,⟨⟨Z334,Z4010,Z334,Z334⟩,⟨(R u84 Z1008 84),Z4797,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1959,(R (R Z5503 u56 56) u117 117),Z1959,Z1959⟩,⟨(R u62 Z2780 62),Z7017,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨Z492,(R Z4244 u56 56),Z492,Z492⟩,⟨Z1212,Z4945,Z1212,Z1212⟩,⟨(R u121 Z2121 121),Z5763,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z3058 121),(R Z7167 u44 44),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z654,Z4443,Z654,Z654⟩,⟨(R u28 Z1407 28),Z5245,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨Z2310,Z6733,Z2310,Z2310⟩,⟨Z3498,(R Z7481 u116 116),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3823,Z7847,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u1 Z814 1),(R Z4698 u56 56),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1815 u100 100),Z5401,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u121 Z2548 121),(R Z6897 u44 44),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 Z367 71),Z4044,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1077,(R Z4835 u56 56),Z1077,Z1077⟩,⟨(R u7 Z1981 7),(R Z5614 u56 56),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z2848 u56 56),Z7045,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨Z535,Z4279,Z535,Z535⟩,⟨(R u57 Z1239 57),(R Z5009 u56 56),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2183 u122 122),Z5794,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u63 Z3228 63),Z7258,(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨Z691,Z4520,Z691,Z691⟩,⟨(R u62 Z1518 62),Z5280,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R Z2347 u125 125),(R Z6762 u116 116),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3548,Z7612,Z3548,Z3548⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3652,(R (R Z7683 u44 44) u116 116),(R u65 Z23 65)⟩,⟨(R u71 Z739 71),Z4571,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u28 Z1618 28),Z5319,(R u28 Z1618 28),(R u28 Z1618 28)⟩,⟨Z2423,Z6822,Z2423,Z2423⟩⟩,⟨⟨Z295,Z3875,Z295,Z295⟩,⟨(R u114 Z899 114),Z4740,(R u114 Z899 114),(R u114 Z899 114)⟩,⟨Z1897,Z5459,Z1897,Z1897⟩,⟨Z2637,Z6935,Z2637,Z2637⟩⟩,⟨⟨Z450,Z4096,Z450,Z450⟩,⟨Z1129,Z4876,Z1129,Z1129⟩,⟨Z2030,(R (R Z5647 u56 56) u117 117),Z2030,Z2030⟩,⟨(R u57 Z2941 57),(R Z7078 u44 44),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z577,Z4320,Z577,Z577⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),Z5195,(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨Z2226,(R Z5843 u117 117),Z2226,Z2226⟩,⟨Z3385,Z7294,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3715,(R Z7801 u116 116),(R u1 Z39 1)⟩,⟨Z777,(R Z4611 u56 56),Z777,Z777⟩,⟨(R u65 Z1698 65),Z5364,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z6863,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩⟩,⟨⟨(R u71 Z321 71),Z3983,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u84 Z945 84),(R Z4781 u56 56),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1940,Z5481,Z1940,Z1940⟩,⟨Z2720,Z6977,Z2720,Z2720⟩⟩,⟨⟨Z480,Z4204,Z480,Z480⟩,⟨(R u71 Z1167 71),Z4927,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2081 u100 100),(R Z5735 u56 56),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u57 Z3020 57),Z7146,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z625 u29 29),Z4364,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R Z1389 u92 92),Z5217,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2275,Z6677,Z2275,Z2275⟩,⟨Z3451,(R Z7392 u44 44),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3762,(R Z7830 u116 116),(R u7 (R u1 Z101 1) 7)⟩,⟨Z800,Z4654,Z800,Z800⟩,⟨(R Z1760 u100 100),Z5385,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R Z2503 u128 128),Z6884,(R Z2503 u128 128),(R Z2503 u128 128)⟩⟩,⟨⟨(R u7 Z339 7),Z4018,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R (R u84 Z1020 84) u92 92) u116 116),Z4804,(R (R (R u84 Z1020 84) u92 92) u116 116),(R (R (R u84 Z1020 84) u92 92) u116 116)⟩,⟨Z1963,Z5599,Z1963,Z1963⟩,⟨(R u126 Z2812 126),(R Z7023 u44 44),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z515,Z4255,Z515,Z515⟩,⟨(R u84 Z1219 84),Z4950,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u121 Z2128 121),Z5769,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3071,Z7194,Z3071,Z3071⟩⟩,⟨⟨Z669,(R Z4454 u117 117),Z669,Z669⟩,⟨(R u93 Z1484 93),Z5261,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6741,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3505,(R Z7508 u44 44),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3833,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u1 Z827 1),Z4704,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u36 Z1821 36),(R (R Z5412 u56 56) u117 117),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u114 Z2605 114),Z6902,(R u114 Z2605 114),(R u114 Z2605 114)⟩⟩,⟨⟨Z386,Z4059,Z386,Z386⟩,⟨Z1088,Z4851,Z1088,Z1088⟩,⟨(R u7 Z1990 7),Z5620,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z2873 u117 117) u127 127),(R Z7051 u116 116),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨Z543,Z4284,Z543,Z543⟩,⟨(R u121 Z1271 121),(R Z5017 u117 117),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2188 u122 122),Z5800,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7264,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z702 u94 94),Z4528,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u63 Z1560 63),(R Z5288 u117 117),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u126 Z2384 126),Z6785,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3570,(R Z7616 u116 116),Z3570,Z3570⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40017 ok40017)
