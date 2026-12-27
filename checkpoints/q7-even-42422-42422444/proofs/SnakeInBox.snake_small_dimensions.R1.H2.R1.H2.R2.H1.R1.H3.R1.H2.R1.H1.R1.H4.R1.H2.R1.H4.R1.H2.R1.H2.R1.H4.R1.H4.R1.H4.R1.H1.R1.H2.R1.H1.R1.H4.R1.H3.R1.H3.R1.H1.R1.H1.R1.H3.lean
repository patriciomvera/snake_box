import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s43683 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 3187075) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125906229469349) (lf 8486457120597125791768) (lf 125906229469349) (lf 125906229469349)) (node (lf 7047159879) (lf 1053944575440011322) (lf 7047159879) (lf 7047159879)) (node (lf 131407143526567) (lf 8191075027137100775446) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1302663) (lf 774711504212951080) (lf 1302663) (lf 1302663)) (node (lf 32438613270563) (lf 8634103132980131954716) (lf 32438613270563) (lf 32438613270563)) (node (lf 16040730831) (lf 1053967665184194660) (lf 16040730831) (lf 16040730831)) (node (lf 7449960551) (lf 8191291205416773091360) (lf 7449960551) (lf 7449960551))) (node (node (lf 12282159251) (lf 1053942377691824182) (lf 12282159251) (lf 12282159251)) (node (lf 7583703057) (lf 8412526040109193527340) (lf 7583703057) (lf 7583703057)) (node (lf 14161600663) (lf 6272640657369000624136) (lf 14161600663) (lf 14161600663)) (node (lf 7449862207) (lf 7305766433879904206896) (lf 7449862207) (lf 7449862207))) (node (node (lf 720662262378037388) (lf 126453166309478) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12752216218) (lf 8634085131775761973300) (lf 12752216218) (lf 12752216218)) (node (lf 1585320401457315920) (lf 6272586616372495335436) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3522881) (lf 8781695132953935151192) (lf 3522881) (lf 3522881)))) (node (node (node (lf 188423) (lf 100064886702087) (lf 188423) (lf 188423)) (node (lf 127005875314855) (lf 8634112137980363456536) (lf 127005875314855) (lf 127005875314855)) (node (lf 58829174317131) (lf 1035940072535146572) (lf 58829174317131) (lf 58829174317131)) (node (lf 66528037642343) (lf 8560181045397803286550) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 14026940557) (lf 92368305848360) (lf 14026940557) (lf 14026940557)) (node (lf 6862972516324592599178) (lf 6715425583125804515368) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 132506252353741) (lf 936853183950094398) (lf 132506252353741) (lf 132506252353741)) (node (lf 1974385) (lf 8781442902787499622436) (lf 1974385) (lf 1974385))) (node (node (lf 84122774184073) (lf 102263910498362) (lf 84122774184073) (lf 84122774184073)) (node (lf 3959873587) (lf 954857687056285740) (lf 3959873587) (lf 3959873587)) (node (lf 5973385241) (lf 8191120055436793167880) (lf 5973385241) (lf 5973385241)) (node (lf 3178765) (lf 7674728344649111994430) (lf 3178765) (lf 3178765))) (node (node (lf 12819095703) (lf 702645112806801432) (lf 12819095703) (lf 12819095703)) (node (lf 105015844126878) (lf 8412553067204515938358) (lf 105015844126878) (lf 105015844126878)) (node (lf 6913040483) (lf 6494019602851450667020) (lf 6913040483) (lf 6913040483)) (lf 3424597))) (node (node (node (lf 221195) (lf 981868290710913048) (lf 221195) (lf 221195)) (node (lf 57727649128487) (lf 8043591149838238384156) (lf 57727649128487) (lf 57727649128487)) (node (lf 8634058124478226456714) (lf 8855464092651374805076) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 132506789404901) (lf 7231979445490303877146) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 1220629) (lf 819754097556504628) (lf 1220629) (lf 1220629)) (node (lf 95119232770189) (lf 8412535045109425029160) (lf 95119232770189) (lf 95119232770189)) (node (lf 1794259) (lf 5903633718300100444168) (lf 1794259) (lf 1794259)) (node (lf 1085498367650955440) (lf 8781505954281794551846) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 50029859676187) (lf 1080980467862077524) (lf 50029859676187) (lf 50029859676187)) (node (lf 135802505322663) (lf 8633895980591412068404) (lf 135802505322663) (lf 135802505322663)) (node (lf 1558297154224275482) (lf 8560145008904202862600) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3473693) (lf 8781623061066245931070) (lf 3473693) (lf 3473693))) (node (node (lf 725166411895472272) (lf 8855211858086892765208) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 15235342531) (lf 8265123229802647207990) (lf 15235342531) (lf 15235342531)) (node (lf 13134604255219359170628) (lf 7674755338759085572108) (lf 13134604255219359170628) (lf 13134604255219359170628)) (lf 3375461))) (node (node (node (lf 112710479126669) (lf 837755296490422283) (lf 112710479126669) (lf 112710479126669)) (node (lf 128104447402149) (lf 8855274910680699322396) (lf 128104447402149) (lf 128104447402149)) (node (lf 114912724033677) (lf 1035947769116541018) (lf 114912724033677) (lf 114912724033677)) (node (lf 13355938164155175485482) (lf 8560081971703559094304) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 117108525703317) (lf 1080962875676033076) (lf 117108525703317) (lf 117108525703317)) (node (lf 16040468655) (lf 8634058103580927934504) (lf 16040468655) (lf 16040468655)) (node (lf 119311307415701) (lf 7453178234893030866952) (lf 119311307415701) (lf 119311307415701)) (node (lf 958565) (lf 8781442906086034505770) (lf 958565) (lf 958565))) (node (node (lf 8043618172539944263818) (lf 1035951068926492768) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 991285) (lf 918833288083767348) (lf 991285) (lf 991285)) (node (lf 6376087631) (lf 8560199052099731406856) (lf 6376087631) (lf 6376087631)) (node (lf 3211569) (lf 8560199086184591867974) (lf 3211569) (lf 3211569))) (node (node (lf 1351717) (lf 8043600154838469885976) (lf 1351717) (lf 1351717)) (node (lf 1026937276964839618) (lf 8043735281518988918842) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 61029942616103) (lf 7231844334202947633172) (lf 61029942616103) (lf 61029942616103)) (lf 3375473)))) (node (node (node (node (lf 1597575) (lf 3416479) (lf 1597575) (lf 1597575)) (node (lf 1026919682362613922) (lf 8265123213309972791320) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 7047094341) (lf 8412670172889455689804) (lf 7047094341) (lf 7047094341)) (node (lf 135805189808295) (lf 7010555464011580047382) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1695903) (lf 819747494782369803) (lf 1695903) (lf 1695903)) (node (lf 58827831861283) (lf 1035913684256079900) (lf 58827831861283) (lf 58827831861283)) (node (lf 14966972615) (lf 1080992561483350122) (lf 14966972615) (lf 14966972615)) (node (lf 132507192090831) (lf 8781650066171335786528) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1677910037) (lf 100063611633675) (lf 1677910037) (lf 1677910037)) (node (lf 132503030849705) (lf 810742498980167724) (lf 132503030849705) (lf 132503030849705)) (node (lf 16577519767) (lf 7305658325498614562824) (lf 16577519767) (lf 16577519767)) (node (lf 210014103650366) (lf 8560145030894435418160) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 87971467526284) (lf 128650914381835) (lf 87971467526284) (lf 87971467526284)) (node (lf 1564735) (lf 8634103146174271488052) (lf 1564735) (lf 1564735)) (node (lf 1585320401054597152) (lf 7453178237092054122508) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3293511))) (node (node (node (lf 1237127) (lf 702645113813434392) (lf 1237127) (lf 1237127)) (node (lf 6715398561535624495238) (lf 1080947481506611224) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 99740291233317385788735498) (lf 8265123246295321624660) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 66527500754985) (lf 8560262110191096102934) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 11879587985) (lf 819749699509993516) (lf 11879587985) (lf 11879587985)) (node (lf 8633913991695749628042) (lf 8043591156435308150824) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1008921229322190992) (lf 1071971068376105040) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1657386792661942320) (lf 7969930278730879074340) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 119307280507017) (lf 1026932874555457612) (lf 119307280507017) (lf 119307280507017)) (node (lf 3557072917) (lf 8486529189186280128556) (lf 3557072917) (lf 3557072917)) (node (lf 66526963769369) (lf 7231916385199915925512) (lf 66526963769369) (lf 66526963769369)) (node (lf 3162383) (lf 7674737351848366751806) (lf 3162383) (lf 3162383))) (node (node (lf 2214830105) (lf 7527028270378879615000) (lf 2214830105) (lf 2214830105)) (node (lf 516129) (lf 8043699250522946633782) (lf 516129) (lf 516129)) (node (lf 7181459491) (lf 7969759128750899150860) (lf 7181459491) (lf 7181459491)) (lf 3391835))) (node (node (node (lf 1269899) (lf 1026904287253135384) (lf 1269899) (lf 1269899)) (node (lf 3288670245) (lf 8633886960198017777692) (lf 3288670245) (lf 3288670245)) (node (lf 44535388921925) (lf 1035944470581657684) (lf 44535388921925) (lf 44535388921925)) (node (lf 131957033582820) (lf 8781505947684724785178) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 46732801155093) (lf 954862082686615563) (lf 46732801155093) (lf 46732801155093)) (node (lf 96768634470540) (lf 819747499211669544) (lf 96768634470540) (lf 96768634470540)) (node (lf 14698569875) (lf 7305586267904576503816) (lf 14698569875) (lf 14698569875)) (node (lf 974947) (lf 7453376409769309945894) (lf 974947) (lf 974947))) (node (node (lf 85232590831888008332066826) (lf 116557561659476) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 135252212498582) (lf 8264979113515059462196) (lf 135252212498582) (lf 135252212498582)) (node (lf 122610245066907) (lf 7674728314962298044424) (lf 122610245066907) (lf 122610245066907)) (node (lf 3227941) (lf 8560181070686570725444) (lf 3227941) (lf 3227941))) (node (node (lf 1008894837821472912) (lf 7527082313574408159256) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 1613893) (lf 8634085132875273601078) (lf 1613893) (lf 1613893)) (node (lf 13134604255219358924836) (lf 5903633724897170210836) (lf 13134604255219358924836) (lf 13134604255219358924836)) (lf 3506533))) (node (node (node (lf 918820095555379338) (lf 981870490002604060) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 128104984289445) (lf 8412670146501176623132) (lf 128104984289445) (lf 128104984289445)) (node (lf 114362968260748) (lf 8486529217773582450784) (lf 114362968260748) (lf 114362968260748)) (node (lf 129207851638955) (lf 7969849211738563002400) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 954848893111279762) (lf 98965107179572) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 12819226791) (lf 1008898683561574440) (lf 12819226791) (lf 12819226791)) (node (lf 117112082825364) (lf 7231844327605877866504) (lf 117112082825364) (lf 117112082825364)) (node (lf 991351) (lf 7969849217236121141290) (lf 991351) (lf 991351))) (node (node (lf 18143888236565) (lf 123153356161031) (lf 18143888236565) (lf 18143888236565)) (node (lf 335897) (lf 8486457135990288580660) (lf 335897) (lf 335897)) (node (lf 123710025195727) (lf 8560262102494514708488) (lf 123710025195727) (lf 123710025195727)) (node (lf 3506485) (lf 8781587036667273412678) (lf 3506485) (lf 3506485))) (node (node (lf 55528894308389) (lf 8633895965198249279512) (lf 55528894308389) (lf 55528894308389)) (node (lf 12027736546106338197510) (lf 8855392020763685584954) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 108203214782563847118798886) (lf 7969714097152671875092) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3482023)))) (node (node (node (node (lf 1335443) (lf 3539325) (lf 1335443) (lf 1335443)) (node (lf 88859811084653856798556166) (lf 8412724187497681911832) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7046995977) (lf 954875279242330188) (lf 7046995977) (lf 7046995977)) (node (lf 9076843046387410583718) (lf 7969849206241004863510) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1140957193) (lf 981877087072370728) (lf 1140957193) (lf 1140957193)) (node (lf 102816082665643) (lf 6641602578033813061672) (lf 102816082665643) (lf 102816082665643)) (node (lf 1712209) (lf 936825696159399948) (lf 1712209) (lf 1712209)) (node (lf 131407411994831) (lf 8781397866791225835556) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 18143619751945) (lf 981886982677020730) (lf 18143619751945) (lf 18143619751945)) (node (lf 132503030800529) (lf 837764096744439852) (lf 132503030800529) (lf 132503030800529)) (node (lf 1108004269683425430) (lf 8191102041038283653128) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 3260675) (lf 7969885249331675054128) (lf 3260675) (lf 3260675))) (node (node (lf 6375596059) (lf 6641530511643681980440) (lf 6375596059) (lf 6375596059)) (node (lf 516155) (lf 8855473082258443518004) (lf 516155) (lf 516155)) (node (lf 15101321425) (lf 6272613637970259607564) (lf 15101321425) (lf 15101321425)) (lf 3244363))) (node (node (node (lf 79790579942186610048679940) (lf 774702708119928856) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8486322024707295297670) (lf 8486258964412544385052) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 120410282221763) (lf 981901275053113428) (lf 120410282221763) (lf 120410282221763)) (node (lf 62129454227497) (lf 7010483408616565243930) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 1812127763) (lf 1035922481624170540) (lf 1812127763) (lf 1812127763)) (node (lf 24741897609229) (lf 8633886966795087544360) (lf 24741897609229) (lf 24741897609229)) (node (lf 1728595) (lf 7231754255613330292744) (lf 1728595) (lf 1728595)) (node (lf 132507192074417) (lf 7305676356389798494246) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 119307817394313) (lf 981901273039798283) (lf 119307817394313) (lf 119307817394313)) (node (lf 12148048020) (lf 1080958476622889004) (lf 12148048020) (lf 12148048020)) (node (lf 15101272217) (lf 8191147077034557440008) (lf 15101272217) (lf 15101272217)) (node (lf 3293455) (lf 8560199081786545356862) (lf 3293455) (lf 3293455))) (node (node (lf 87046200935750735069642768) (lf 8486258962213521129496) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 5570601027) (lf 918834387595395126) (lf 5570601027) (lf 5570601027)) (node (lf 15369789603) (lf 8560081960708442816524) (lf 15369789603) (lf 15369789603)) (lf 3539291))) (node (node (node (lf 24740957921293) (lf 83572212826136) (lf 24740957921293) (lf 24740957921293)) (node (lf 7046766629) (lf 7822239228152575868956) (lf 7046766629) (lf 7046766629)) (node (lf 1495239061920104516) (lf 8412724223781565628506) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 131957033566376) (lf 7010501426313609642016) (lf 131957033566376) (lf 131957033566376))) (node (node (lf 83417800140907063963435012) (lf 1008905279020367883) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3288719399) (lf 8486421100596199784488) (lf 3288719399) (lf 3288719399)) (node (lf 48933972254741) (lf 8191029983444245594120) (lf 48933972254741) (lf 48933972254741)) (node (lf 811059) (lf 8560226090190170095654) (lf 811059) (lf 811059))) (node (node (lf 102814874558611) (lf 1053962168632688730) (lf 102814874558611) (lf 102814874558611)) (node (lf 8120623157) (lf 837768494790950964) (lf 8120623157) (lf 8120623157)) (node (lf 122060489244826) (lf 7453376393276635529224) (lf 122060489244826) (lf 122060489244826)) (node (lf 3195179) (lf 8191291225207982391364) (lf 3195179) (lf 3195179))) (node (node (lf 2886000675) (lf 8412526029114077249560) (lf 2886000675) (lf 2886000675)) (node (lf 55531042086981) (lf 8855464076158700388406) (lf 55531042086981) (lf 55531042086981)) (node (lf 128108474179749) (lf 7453178241490100633620) (lf 128108474179749) (lf 128108474179749)) (lf 3457383))) (node (node (node (lf 1187979) (lf 1026906486276390940) (lf 1187979) (lf 1187979)) (node (lf 1044931881915957412) (lf 8412697168098940895260) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 7449747535) (lf 1035951067651424352) (lf 7449747535) (lf 7449747535)) (node (lf 129207784521898) (lf 7674728328156437577760) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 1237015) (lf 837769595577647158) (lf 1237015) (lf 1237015)) (node (lf 1450033) (lf 8855473075661373751336) (lf 1450033) (lf 1450033)) (node (lf 14564352151) (lf 8191075019440519381000) (lf 14564352151) (lf 14564352151)) (node (lf 974903) (lf 8560172049193664806954) (lf 974903) (lf 974903))) (node (node (lf 1279039888305635348) (lf 1035953267949748324) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1531963) (lf 8265123228703135580212) (lf 1531963) (lf 1531963)) (node (lf 14967070927) (lf 7010429357724455305228) (lf 14967070927) (lf 14967070927)) (node (lf 3391803) (lf 8781695123058330501190) (lf 3391803) (lf 3391803))) (node (node (lf 95119098552483) (lf 837753101628162072) (lf 95119098552483) (lf 95119098552483)) (node (lf 1035941177349128326) (lf 8486511182484352008250) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 128108608643239) (lf 7305676346494193844244) (lf 128108608643239) (lf 128108608643239)) (lf 3252619)))) (node (node (node (node (lf 872488965) (lf 3441023) (lf 872488965) (lf 872488965)) (node (lf 100616656707747) (lf 1008889887468552216) (lf 100616656707747) (lf 100616656707747)) (node (lf 7047159817) (lf 8634085144969901506636) (lf 7047159817) (lf 7047159817)) (node (lf 62129454243941) (lf 7674728322658879438870) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 5436219409) (lf 1053934681110429736) (lf 5436219409) (lf 5436219409)) (node (lf 129205167038635) (lf 7822194198753371848744) (lf 129205167038635) (lf 129205167038635)) (node (lf 53331750395921) (lf 1044923082332766240) (lf 53331750395921) (lf 53331750395921)) (node (lf 8855513644349823500462) (lf 8560054952304818077732) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 2214797321) (lf 1053944574500093963) (lf 2214797321) (lf 2214797321)) (node (lf 1080961229026295952) (lf 8412670155297269645356) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 6510288981) (lf 7010528434717234380808) (lf 6510288981) (lf 6510288981)) (node (lf 3514795) (lf 8560262124484747264048) (lf 3514795) (lf 3514795))) (node (node (lf 14966595743) (lf 8412417942723020161048) (lf 14966595743) (lf 14966595743)) (node (lf 105015911309471) (lf 1080962874669400116) (lf 105015911309471) (lf 105015911309471)) (node (lf 15101272225) (lf 8191075021639542636556) (lf 15101272225) (lf 15101272225)) (lf 3490125))) (node (node (node (lf 92368641532038) (lf 819738704393715736) (lf 92368641532038) (lf 92368641532038)) (node (lf 22542605918217) (lf 774704905868115996) (lf 22542605918217) (lf 22542605918217)) (node (lf 129207314800843) (lf 8855446078252865290324) (lf 129207314800843) (lf 129207314800843)) (node (lf 8121098345) (lf 7010528444612839030810) (lf 8121098345) (lf 8121098345))) (node (node (lf 10403111059) (lf 94567329103916) (lf 10403111059) (lf 10403111059)) (node (lf 1351104630041640972) (lf 7527091329569755938856) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1745107) (lf 5534689829625983565832) (lf 1745107) (lf 1745107)) (node (lf 16175145169) (lf 7231979452087373643814) (lf 16175145169) (lf 16175145169))) (node (node (lf 972861642219094152) (lf 1026937272601968724) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 4228309031) (lf 8043600170231632674868) (lf 4228309031) (lf 4228309031)) (node (lf 52232909905995) (lf 7305766411889671651336) (lf 52232909905995) (lf 52232909905995)) (node (lf 3277083) (lf 8560226103384309628990) (lf 3277083) (lf 3277083))) (node (node (lf 88521223381137) (lf 6715389545532692463640) (lf 88521223381137) (lf 88521223381137)) (node (lf 14161584323) (lf 8486457137089800208438) (lf 14161584323) (lf 14161584323)) (node (lf 15772442819) (lf 8560145011103226118156) (lf 15772442819) (lf 15772442819)) (lf 3408225))) (node (node (node (lf 81000833945388945089052676) (lf 810733698323546123) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 57727649128457) (lf 819740902141902876) (lf 57727649128457) (lf 57727649128457)) (node (lf 1495239061920055308) (lf 8634103167064992415834) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 1630363545429098570) (lf 8191102054232423186464) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 99516339626131) (lf 1035926879670681652) (lf 99516339626131) (lf 99516339626131)) (node (lf 7449468967) (lf 8486457129393218813992) (lf 7449468967) (lf 7449468967)) (node (lf 12544308436063486509076) (lf 6125012661583527231496) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 2023635) (lf 7010555475006696325162) (lf 2023635) (lf 2023635))) (node (node (lf 120409073901723) (lf 119855828107354) (lf 120409073901723) (lf 120409073901723)) (node (lf 8120623145) (lf 8412634130898297126964) (lf 8120623145) (lf 8120623145)) (node (lf 1826911) (lf 8560181037701221892104) (lf 1826911) (lf 1826911)) (node (lf 3391789) (lf 8560262135479863541828) (lf 3391789) (lf 3391789))) (node (node (lf 11476983971) (lf 810731503863889944) (lf 11476983971) (lf 11476983971)) (node (lf 125908377247941) (lf 8855491097756464660534) (lf 125908377247941) (lf 125908377247941)) (node (lf 125909249589412) (lf 6125039689778361270292) (lf 125909249589412) (lf 125909249589412)) (lf 3457387))) (node (node (node (lf 1695889) (lf 1053928084040663068) (lf 1695889) (lf 1695889)) (node (lf 1044931881915941000) (lf 8486511165991677591580) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 6375989319) (lf 8634112179761805312100) (lf 6375989319) (lf 6375989319)) (node (lf 7584211051) (lf 7674737335355692335136) (lf 7584211051) (lf 7584211051))) (node (node (lf 100615985504407) (lf 981884783653765174) (lf 100615985504407) (lf 100615985504407)) (node (lf 3288702993) (lf 6715425585324827770924) (lf 3288702993) (lf 3288702993)) (node (lf 16577667271) (lf 6493992579054663139336) (lf 16577667271) (lf 16577667271)) (node (lf 8121147481) (lf 8781541985277836836906) (lf 8121147481) (lf 8121147481))) (node (node (lf 88521223397525) (lf 125353654681700) (lf 88521223397525) (lf 88521223397525)) (node (lf 1414164371814563866) (lf 8855419039062914973748) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 53332690018385) (lf 7231799293808627335180) (lf 53332690018385) (lf 53332690018385)) (node (lf 3522875) (lf 8191327260602071187536) (lf 3522875) (lf 3522875))) (node (node (lf 125905692565667) (lf 918817894920978456) (lf 125905692565667) (lf 125905692565667)) (node (lf 4765294601) (lf 8634103149472806371386) (lf 4765294601) (lf 4765294601)) (node (lf 135805324288199) (lf 8191327227616722354196) (lf 135805324288199) (lf 135805324288199)) (lf 3449251))))) (node (node (node (node (node (lf 1138823) (lf 3219847) (lf 1138823) (lf 1138823)) (node (lf 125906229502117) (lf 8634031073187070640152) (lf 125906229502117) (lf 125906229502117)) (node (lf 5973270537) (lf 1080966173204283450) (lf 5973270537) (lf 5973270537)) (node (lf 127008828350631) (lf 8560009908611962896406) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1433735) (lf 810740300963545128) (lf 1433735) (lf 1433735)) (node (lf 58826892337187) (lf 8855464061865049227292) (lf 58826892337187) (lf 58826892337187)) (node (lf 13893198023) (lf 1080989262948466788) (lf 13893198023) (lf 13893198023)) (node (lf 7449960527) (lf 8560226086891635212320) (lf 7449960527) (lf 7449960527))) (node (node (lf 12282224791) (lf 1080963975456096310) (lf 12282224791) (lf 12282224791)) (node (lf 91882494582086001678942224) (lf 8486313016404165951532) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 16577716423) (lf 6494001586253917896712) (lf 16577716423) (lf 16577716423)) (node (lf 210014640652382) (lf 7453340386469849055280) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 87971467575444) (lf 1080992562758418538) (lf 87971467575444) (lf 87971467575444)) (node (lf 104466155389082) (lf 8855446060660679245876) (lf 104466155389082) (lf 104466155389082)) (node (lf 1585320401457315872) (lf 7010456379322219577356) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3547567) (lf 8781695136252470034526) (lf 3547567) (lf 3547567)))) (node (node (node (lf 319495) (lf 125353386082315) (lf 319495) (lf 319495)) (node (lf 100617059360931) (lf 8855473066865280729112) (lf 100617059360931) (lf 100617059360931)) (node (lf 58829040083011) (lf 8855491109851092566092) (lf 58829040083011) (lf 58829040083011)) (node (lf 7584161895) (lf 7674755344256643710998) (lf 7584161895) (lf 7584161895))) (node (node (lf 10805715081) (lf 810742494416699399) (lf 10805715081) (lf 10805715081)) (node (lf 8633859947400709554314) (lf 6862999535715749363752) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 123709085556881) (lf 972881980969123902) (lf 123709085556881) (lf 123709085556881)) (node (lf 62129856913489) (lf 7231979450987862016036) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 119307280507029) (lf 981896878013235276) (lf 119307280507029) (lf 119307280507029)) (node (lf 1482805) (lf 8486484153190006341676) (lf 1482805) (lf 1482805)) (node (lf 66526426865689) (lf 8560054936911655288840) (lf 66526426865689) (lf 66526426865689)) (node (lf 3195149) (lf 7969876249829001691198) (lf 3195149) (lf 3195149))) (node (node (lf 14966579351) (lf 6641584554839210524696) (lf 14966579351) (lf 14966579351)) (node (lf 105015575691422) (lf 8486340043499488362550) (lf 105015575691422) (lf 105015575691422)) (node (lf 7181475939) (lf 7010528436916257636364) (lf 7181475939) (lf 7181475939)) (lf 3473749))) (node (node (node (lf 352267) (lf 981868290979348504) (lf 352267) (lf 352267)) (node (lf 2751782921) (lf 8264952078723155656732) (lf 2751782921) (lf 2751782921)) (node (lf 8634058123378647646346) (lf 1026937271326900308) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 128108608659625) (lf 7969849208440028119066) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 46732801122323) (lf 837768496066019380) (lf 46732801122323) (lf 46732801122323)) (node (lf 97318390243469) (lf 8486322021404397453352) (lf 97318390243469) (lf 97318390243469)) (node (lf 1728707) (lf 6272568599774962565128) (lf 1728707) (lf 1728707)) (node (lf 974965) (lf 7305793449980110340134) (lf 974965) (lf 974965))) (node (node (lf 32437539397651) (lf 1080980468130512980) (lf 32437539397651) (lf 32437539397651)) (node (lf 104465886920854) (lf 8855256909476329340980) (lf 104465886920854) (lf 104465886920854)) (node (lf 1558297154224209946) (lf 8781505937789120135176) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3490077) (lf 8781695118660283990078) (lf 3490077) (lf 3490077))) (node (node (lf 8264866511433774596240) (lf 774702706844860440) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 14161633475) (lf 8634058111277509328950) (lf 14161633475) (lf 14161633475)) (node (lf 13134604255219359170596) (lf 7969903243938975268876) (lf 13134604255219359170596) (lf 13134604255219359170596)) (lf 3391845))) (node (node (node (lf 112711552868493) (lf 837755301926486044) (lf 112711552868493) (lf 112711552868493)) (node (lf 97318121824393) (lf 837755300651417628) (lf 97318121824393) (lf 97318121824393)) (node (lf 114362968260804) (lf 8855491117547673960538) (lf 114362968260804) (lf 114362968260804)) (node (lf 131407411962059) (lf 7231979448788838760480) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 117110136316053) (lf 1080962874132037643) (lf 117110136316053) (lf 117110136316053)) (node (lf 11745452199) (lf 981877085797302312) (lf 11745452199) (lf 11745452199)) (node (lf 118761551708356) (lf 6051252706886319079432) (lf 118761551708356) (lf 118761551708356)) (node (lf 958549) (lf 7231979454286396899370) (lf 958549) (lf 958549))) (node (node (lf 8043618171440365453450) (lf 1053965467167572064) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 3557105689) (lf 8043735278220454035508) (lf 3557105689) (lf 3557105689)) (node (lf 6376087583) (lf 7969930263337716285448) (lf 6376087583) (lf 6376087583)) (node (lf 3375413) (lf 8781560015069509140550) (lf 3375413) (lf 3375413))) (node (node (lf 55528894275619) (lf 8264961083723387158552) (lf 55528894275619) (lf 55528894275619)) (node (lf 125358554316997) (lf 8265096210403906191418) (lf 125358554316997) (lf 125358554316997)) (node (lf 57731273252903) (lf 7305631310497920057364) (lf 57731273252903) (lf 57731273252903)) (lf 3408241)))) (node (node (node (node (lf 1204363) (lf 3441021) (lf 1204363) (lf 1204363)) (node (lf 1026919682631049378) (lf 8412697165899917639704) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 5436383241) (lf 8486457149184428113996) (lf 5436383241) (lf 5436383241)) (node (lf 9076870068535266394310) (lf 8781442895090918227990) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1695919) (lf 837761898996252712) (lf 1695919) (lf 1695919)) (node (lf 90067113590792198824411146) (lf 8855491083462813499420) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 16040714439) (lf 720650715021967368) (lf 16040714439) (lf 16040714439)) (node (lf 132507192090799) (lf 8781695102167609573408) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 2214797335) (lf 100064887242806) (lf 2214797335) (lf 2214797335)) (node (lf 97318390276241) (lf 7822239236948668891180) (lf 97318390276241) (lf 97318390276241)) (node (lf 1108007568621060294) (lf 7453232278088559411208) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 1974497) (lf 8781505959779352690736) (lf 1974497) (lf 1974497))) (node (node (lf 1302559) (lf 128652189565034) (lf 1302559) (lf 1302559)) (node (lf 4228341815) (lf 8855464075059188760628) (lf 4228341815) (lf 4228341815)) (node (lf 123710025179345) (lf 7969687071156861091852) (lf 123710025179345) (lf 123710025179345)) (lf 3457353))) (node (node (node (lf 1368199) (lf 702645114081869848) (lf 1368199) (lf 1368199)) (node (lf 8486285992611741450374) (lf 6641584557038233780252) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 113813212455107) (lf 8412697198885266473044) (lf 113813212455107) (lf 113813212455107)) (node (lf 7047274537) (lf 8560289131788860375062) (lf 7047274537) (lf 7047274537))) (node (node (lf 14027071633) (lf 837764098019508268) (lf 14027071633) (lf 14027071633)) (node (lf 1417261) (lf 8264952085320225423400) (lf 1417261) (lf 1417261)) (node (lf 1080978823360118928) (lf 5534653800828964536328) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 1657386792259289136) (lf 8191327236412815376420) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 88520954912905) (lf 1053954472319729740) (lf 88520954912905) (lf 88520954912905)) (node (lf 11363716796102272647188) (lf 1026915281094344748) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 8120901657) (lf 7453277314084833198088) (lf 8120901657) (lf 8120901657)) (node (lf 3211535) (lf 7969885257028256448574) (lf 3211535) (lf 3211535))) (node (node (lf 53328528777241) (lf 7822176175558769311768) (lf 53328528777241) (lf 53328528777241)) (node (lf 4228259873) (lf 8265060179407863906358) (lf 4228259873) (lf 4228259873)) (node (lf 15504023779) (lf 8560054939110678544396) (lf 15504023779) (lf 15504023779)) (lf 3440987))) (node (node (node (lf 1400971) (lf 1053925885017407512) (lf 1400971) (lf 1400971)) (node (lf 26940786647049) (lf 8855247889082935050268) (lf 26940786647049) (lf 26940786647049)) (node (lf 44535388921869) (lf 8855491114249139077204) (lf 44535388921869) (lf 44535388921869)) (node (lf 1080992019110461608) (lf 8560172040397571784730) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 29139004465157) (lf 954862086377865268) (lf 29139004465157) (lf 29139004465157)) (node (lf 95119165653132) (lf 837761897721184296) (lf 95119165653132) (lf 95119165653132)) (node (lf 1744981) (lf 7453160220494521352200) (lf 1744981) (lf 1744981)) (node (lf 974931) (lf 7674737338654227218470) (lf 974931) (lf 974931))) (node (node (lf 87421711769747) (lf 1008926172627337306) (lf 87421711769747) (lf 87421711769747)) (node (lf 1107989974220062870) (lf 8412553066105004310580) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 122610245001371) (lf 7969876220142187741192) (lf 122610245001371) (lf 122610245001371)) (node (lf 3309861) (lf 7969903274725300846660) (lf 3309861) (lf 3309861))) (node (node (lf 1008894837687255184) (lf 7822230218754297856024) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 5704884293) (lf 1008906380142968886) (lf 5704884293) (lf 5704884293)) (node (lf 128108474425541) (lf 5903651739295679725588) (lf 128108474425541) (lf 128108474425541)) (lf 3539301))) (node (node (node (lf 918828891648401546) (lf 1008892087498440732) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 128104447385737) (lf 8634031075386093895708) (lf 128104447385737) (lf 128104447385737)) (node (lf 112713499443340) (lf 8634103170363527299168) (lf 112713499443340) (lf 112713499443340)) (node (lf 130857656139978) (lf 8191210140623480274976) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 954862087250813074) (lf 98964099989515) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 16040452263) (lf 8486529186987256873000) (lf 16040452263) (lf 16040452263)) (node (lf 118761551593620) (lf 7305631303900850290696) (lf 118761551593620) (lf 118761551593620)) (node (lf 8121147495) (lf 8560145027595900534826) (lf 8121147495) (lf 8121147495))) (node (node (lf 18143888236557) (lf 123154362990688) (lf 18143888236557) (lf 18143888236557)) (node (lf 991273) (lf 8634031088580233429044) (lf 991273) (lf 991273)) (node (lf 123710025195679) (lf 8781695088973470040072) (lf 123710025195679) (lf 123710025195679)) (node (lf 3522869) (lf 8191327255104513048646) (lf 3522869) (lf 3522869))) (node (node (lf 55528894341157) (lf 8855256894083166552088) (lf 55528894341157) (lf 55528894341157)) (node (lf 13893165251) (lf 954865383637680186) (lf 13893165251) (lf 13893165251)) (node (lf 108203214755541699262988326) (lf 8191075026037589147668) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3359091)))) (node (node (node (node (lf 1597587) (lf 3359103) (lf 1597587) (lf 1597587)) (node (lf 88859811120685952419553286) (lf 8486511163792654336024) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 7047159889) (lf 8486484170782192386124) (lf 7047159889) (lf 7047159889)) (node (lf 9076870068535266164902) (lf 8560145016600784257046) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 2214731789) (lf 1008898684836642856) (lf 2214731789) (lf 2214731789)) (node (lf 129204361732267) (lf 6715389554328785485864) (lf 129204361732267) (lf 129204361732267)) (node (lf 6510223437) (lf 855768599447978010) (lf 6510223437) (lf 6510223437)) (node (lf 131407411994799) (lf 7010528450110397169700) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 2214797333) (lf 1008908580441292858) (lf 2214797333) (lf 2214797333)) (node (lf 797232803100295312) (lf 8412634126500250615852) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1108007568620961942) (lf 8560036922513145774088) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 3293443) (lf 8781541988576371720240) (lf 3293443) (lf 3293443))) (node (node (lf 10805829787) (lf 6715317487938654404632) (lf 10805829787) (lf 10805829787)) (node (lf 516151) (lf 1035926878395613236) (lf 516151) (lf 516151)) (node (lf 123710025113761) (lf 7010483400919983849484) (lf 123710025113761) (lf 123710025113761)) (lf 3342667))) (node (node (node (lf 92919001391241) (lf 810731504870522904) (lf 92919001391241) (lf 92919001391241)) (node (lf 1384489) (lf 8855193845887406506012) (lf 1384489) (lf 1384489)) (node (lf 129206375243971) (lf 8412724220483030745172) (lf 129206375243971) (lf 129206375243971)) (node (lf 8121032805) (lf 7453205266386399789082) (lf 8121032805) (lf 8121032805))) (node (node (lf 10134659219) (lf 1053936880133685292) (lf 10134659219) (lf 10134659219)) (node (lf 26941055082509) (lf 8855247895680004816936) (lf 26941055082509) (lf 26941055082509)) (node (lf 6107603027) (lf 7453115184498247565320) (lf 6107603027) (lf 6107603027)) (node (lf 16175194321) (lf 8781415882289246978086) (lf 16175194321) (lf 16175194321))) (node (node (lf 720660063086346376) (lf 1008922873824018516) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 12148048020) (lf 6863008549512073887796) (lf 12148048020) (lf 12148048020)) (node (lf 123709622493337) (lf 8560081958509419560968) (lf 123709622493337) (lf 123709622493337)) (node (lf 3326223) (lf 8781560010671462629438) (lf 3326223) (lf 3326223))) (node (node (lf 88521357631641) (lf 8633832914803465977880) (lf 88521357631641) (lf 88521357631641)) (node (lf 5033746499) (lf 8043735279319965663286) (lf 5033746499) (lf 5033746499)) (node (lf 15772475619) (lf 8781442889593360089100) (lf 15772475619) (lf 15772475619)) (lf 3277151))) (node (node (node (lf 42333143932933) (lf 756690508633669660) (lf 42333143932933) (lf 42333143932933)) (node (lf 57727112224777) (lf 8412535038512355262492) (lf 57727112224777) (lf 57727112224777)) (node (lf 12248998395249496195084) (lf 8634085152666482901082) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1925227) (lf 7969732118148251156512) (lf 1925227) (lf 1925227))) (node (node (lf 86321931657363) (lf 1008905281906409524) (lf 86321931657363) (lf 86321931657363)) (node (lf 4228259887) (lf 918826691014000680) (lf 4228259887) (lf 4228259887)) (node (lf 12544308436063486623812) (lf 8559964864919107715080) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 679987) (lf 8560262118987189125158) (lf 679987) (lf 679987))) (node (node (lf 120407060603027) (lf 1053962166686400523) (lf 120407060603027) (lf 120407060603027)) (node (lf 450601) (lf 7822338320538517733428) (lf 450601) (lf 450601)) (node (lf 122060489179290) (lf 7674737322161552801800) (lf 122060489179290) (lf 122060489179290)) (node (lf 3244331) (lf 8560226106682844512324) (lf 3244331) (lf 3244331))) (node (node (lf 11208532131) (lf 8486313005409049673752) (lf 11208532131) (lf 11208532131)) (node (lf 117111747289283) (lf 1026920778652483638) (lf 117111747289283) (lf 117111747289283)) (node (lf 127558718603460) (lf 7969687075554907602964) (lf 127558718603460) (lf 127558718603460)) (lf 3359083))) (node (node (node (lf 1187975) (lf 1035913685531148316) (lf 1187975) (lf 1187975)) (node (lf 8560081976655523119240) (lf 8634058096983858167836) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 5302214727) (lf 8855491120846208843872) (lf 5302214727) (lf 5302214727)) (node (lf 1071985919098699946) (lf 7969876233336327274528) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 84022336846697872777953286) (lf 954863185621057590) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 62125695688749) (lf 1035920281325846568) (lf 62125695688749) (lf 62125695688749)) (node (lf 14967054535) (lf 8560009900915381501960) (lf 14967054535) (lf 14967054535)) (node (lf 2023655) (lf 7674737340853250474026) (lf 2023655) (lf 2023655))) (node (node (lf 1279039888305635340) (lf 1053967666459263076) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 34638576050203) (lf 8412697181293080428596) (lf 34638576050203) (lf 34638576050203)) (node (lf 14967070879) (lf 7453151215494289850380) (lf 14967070879) (lf 14967070879)) (node (lf 3440955) (lf 7969930299621600002122) (lf 3440955) (lf 3440955))) (node (node (lf 99517145063587) (lf 7822338305145354944536) (lf 99517145063587) (lf 99517145063587)) (node (lf 5436399685) (lf 8634085135074296856634) (lf 5436399685) (lf 5436399685)) (node (lf 135805726957799) (lf 8781505944386189901844) (lf 135805726957799) (lf 135805726957799)) (lf 3375481)))) (node (node (node (node (lf 1409392645) (lf 3473791) (lf 1409392645) (lf 1409392645)) (node (lf 127004935774371) (lf 8486529178191163850776) (lf 127004935774371) (lf 127004935774371)) (node (lf 12101532535098593296452) (lf 1008918474770874444) (lf 12101532535098593296452) (lf 12101532535098593296452)) (node (lf 66527500755045) (lf 7969876227838769135638) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 9731940489) (lf 1080956278874701864) (lf 9731940489) (lf 9731940489)) (node (lf 102816082649251) (lf 8264916056523206393896) (lf 102816082649251) (lf 102816082649251)) (node (lf 7584096337) (lf 1071950177655177258) (lf 7584096337) (lf 7584096337)) (node (lf 1080995317913600174) (lf 7010555471708161441828) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 5972959257) (lf 1053944576715079738) (lf 5972959257) (lf 5972959257)) (node (lf 1080961228892078224) (lf 8486457131592242069548) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 66526963769429) (lf 7231889363602151653384) (lf 66526963769429) (lf 66526963769429)) (node (lf 3383707) (lf 8781695110963702595632) (lf 3383707) (lf 3383707))) (node (node (lf 10671579287) (lf 8486204919017992585240) (lf 10671579287) (lf 10671579287)) (node (lf 860289795624386718) (lf 7822257256844736544822) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15101206689) (lf 7010501415318493364236) (lf 15101206689) (lf 15101206689)) (lf 3227987))) (node (node (node (lf 92369178402950) (lf 837753102903230488) (lf 92369178402950) (lf 92369178402950)) (node (lf 57727112241189) (lf 6715425576528734748700) (lf 57727112241189) (lf 57727112241189)) (node (lf 129207314768067) (lf 1008922872817385556) (lf 129207314768067) (lf 129207314768067)) (node (lf 66528037642281) (lf 7305676349792728727578) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 14161207443) (lf 819754091852234759) (lf 14161207443) (lf 14161207443)) (node (lf 1351106279510409228) (lf 7822239234749645635624) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 14698586323) (lf 5903624711100845686792) (lf 14698586323) (lf 14698586323)) (node (lf 16175145137) (lf 7305766428382346068006) (lf 16175145137) (lf 16175145137))) (node (node (lf 972865490711134344) (lf 1035944471588290644) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 4228309015) (lf 8264961099116549947444) (lf 4228309015) (lf 4228309015)) (node (lf 52232909840411) (lf 7453340364479616499720) (lf 52232909840411) (lf 52232909840411)) (node (lf 3375389) (lf 8781587032269226901566) (lf 3375389) (lf 3375389))) (node (node (lf 123705863938201) (lf 7822194189957278826520) (lf 123705863938201) (lf 123705863938201)) (node (lf 15235326147) (lf 8634031089679745056822) (lf 15235326147) (lf 15235326147)) (node (lf 15772442787) (lf 8781505939988143390732) (lf 15772442787) (lf 15772442787)) (lf 3440993))) (node (node (node (lf 81000834017446539126980612) (lf 810733704162213916) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7046766601) (lf 8264979100320919928860) (lf 7046766601) (lf 7046766601)) (node (lf 114912724082885) (lf 8855464095949909688410) (lf 114912724082885) (lf 114912724082885)) (node (lf 1630363545429098538) (lf 8560036935707285307424) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 117108525670547) (lf 1053941277911760948) (lf 117108525670547) (lf 117108525670547)) (node (lf 11879702699) (lf 954855488033030184) (lf 11879702699) (lf 11879702699)) (node (lf 119311307530437) (lf 6272586614173472079880) (lf 119311307530437) (lf 119311307530437)) (node (lf 1859795) (lf 7305703380186586021930) (lf 1859795) (lf 1859795))) (node (node (lf 120409073868947) (lf 119856096542810) (lf 120409073868947) (lf 120409073868947)) (node (lf 8120623129) (lf 8486421107193269551156) (lf 8120623129) (lf 8120623129)) (node (lf 6510338139) (lf 8781541966586139164680) (lf 6510338139) (lf 6510338139)) (node (lf 3457325) (lf 8560289157077627813956) (lf 3457325) (lf 3457325))) (node (node (lf 15235080355) (lf 6863008534118911098904) (lf 15235080355) (lf 15235080355)) (node (lf 116561924366530) (lf 1053942376416755766) (lf 116561924366530) (lf 116561924366530)) (node (lf 127558718357668) (lf 6272613642368306118676) (lf 127558718357668) (lf 127558718357668)) (lf 3506539))) (node (node (node (lf 1302667) (lf 1080949681804935196) (lf 1302667) (lf 1302667)) (node (lf 1400875) (lf 8634085118581622439964) (lf 1400875) (lf 1400875)) (node (lf 14027448523) (lf 8855473108646722584676) (lf 14027448523) (lf 14027448523)) (node (lf 7584211047) (lf 8191246169420499304480) (lf 7584211047) (lf 7584211047))) (node (node (lf 10671562903) (lf 1008906381418037302) (lf 10671562903) (lf 10671562903)) (node (lf 7583703085) (lf 7822230229749414133804) (lf 7583703085) (lf 7583703085)) (node (lf 14564253847) (lf 7010501413119470108680) (lf 14564253847) (lf 14564253847)) (node (lf 8121032793) (lf 8781559999676346351658) (lf 8121032793) (lf 8121032793))) (node (node (lf 88521223397517) (lf 1053968765970890854) (lf 88521223397517) (lf 88521223397517)) (node (lf 1414162721943142426) (lf 981883682867068980) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 53332690018337) (lf 7453160222693544607756) (lf 53332690018337) (lf 53332690018337)) (node (lf 3350935) (lf 8560262142076933308496) (lf 3350935) (lf 3350935))) (node (node (lf 125906229436579) (lf 8043735262827291246616) (lf 125906229436579) (lf 125906229436579)) (node (lf 5973352519) (lf 8855464078357723643962) (lf 5973352519) (lf 5973352519)) (node (lf 135805324288167) (lf 7010483406417541988374) (lf 135805324288167) (lf 135805324288167)) (lf 3473785))))) (node (node (node (node (node (lf 1204359) (lf 3375485) (lf 1204359) (lf 1204359)) (node (lf 810742502202319010) (lf 8855392002071987912728) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 7047012361) (lf 8043735291414593568844) (lf 7047012361) (lf 7047012361)) (node (lf 135805726941383) (lf 7969741119849947774998) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1695879) (lf 810740301231980584) (lf 1695879) (lf 1695879)) (node (lf 58827831877675) (lf 1026906485001322524) (lf 58827831877675) (lf 58827831877675)) (node (lf 14966972619) (lf 1053968764695822438) (lf 14966972619) (lf 14966972619)) (node (lf 7449960495) (lf 8560262115688654241824) (lf 7449960495) (lf 7449960495))) (node (node (lf 6715326495144419672198) (lf 100063611633671) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 97318524526761) (lf 8633886968994110799916) (lf 97318524526761) (lf 97318524526761)) (node (lf 14966907031) (lf 7010510420318724866056) (lf 14966907031) (lf 14966907031)) (node (lf 210014640652350) (lf 7969849220534656024624) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 87971467575436) (lf 128650914381831) (lf 87971467575436) (lf 87971467575436)) (node (lf 12550750362) (lf 1008905280631341108) (lf 12550750362) (lf 12550750362)) (node (lf 1585320401457250336) (lf 7231817308207136849932) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3211591))) (node (node (node (lf 581639) (lf 128651921014795) (lf 581639) (lf 581639)) (node (lf 127005875298467) (lf 1035911485232824344) (lf 127005875298467) (lf 127005875298467)) (node (lf 58829979623499) (lf 1053954471044661324) (lf 58829979623499) (lf 58829979623499)) (node (lf 62129454243881) (lf 7969930271034297679894) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 11879456905) (lf 810742499986800684) (lf 11879456905) (lf 11879456905)) (node (lf 8633913991695816810634) (lf 7527082322370501181480) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 132505178579089) (lf 1071961172771455038) (lf 132505178579089) (lf 132505178579089)) (node (lf 1657386792662138960) (lf 8781505953182282924068) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 88520954929289) (lf 981896878281670732) (lf 88520954929289) (lf 88520954929289)) (node (lf 3557187621) (lf 981879284820557868) (lf 3557187621) (lf 3557187621)) (node (lf 8120967257) (lf 8781415865796572561416) (lf 8120967257) (lf 8120967257)) (node (lf 3244301) (lf 8560172060188781084734) (lf 3244301) (lf 3244301))) (node (node (lf 14966841503) (lf 6715371531134182948888) (lf 14966841503) (lf 14966841503)) (node (lf 860289795624386718) (lf 837769594302578742) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 7181492323) (lf 7305676342096147333132) (lf 7181492323) (lf 7181492323)) (lf 3490133))) (node (node (node (lf 614411) (lf 1008889888475185176) (lf 614411) (lf 614411)) (node (lf 7046766631) (lf 8412526031313100505116) (lf 7046766631) (lf 7046766631)) (node (lf 8634058124478159274122) (lf 8634112170965712289876) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 132506789404841) (lf 8191210137324945391642) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 29139004497941) (lf 918833289358835764) (lf 29139004497941) (lf 29139004497941)) (node (lf 792728653582860428) (lf 8633895973994342301736) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1728659) (lf 7010438362724686807048) (lf 1728659) (lf 1728659)) (node (lf 958563) (lf 7674728331454972461094) (lf 958563) (lf 958563))) (node (node (lf 50031738724379) (lf 116556286296071) (lf 50031738724379) (lf 50031738724379)) (node (lf 135252682399910) (lf 819754096281436212) (lf 135252682399910) (lf 135252682399910)) (node (lf 1558295504352788506) (lf 7305793433487435923464) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3522845) (lf 7674737355146901635140) (lf 3522845) (lf 3522845))) (node (node (lf 1008894837821505688) (lf 6715425574329711493144) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 15235375299) (lf 981884782378696758) (lf 15235375299) (lf 15235375299)) (node (lf 107598678058756990325784612) (lf 8560226075896518934540) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3424613))) (node (node (node (lf 112711552966797) (lf 918820095219302428) (lf 112711552966797) (lf 112711552966797)) (node (lf 128104447402121) (lf 918820093944234012) (lf 128104447402121) (lf 128104447402121)) (node (lf 936861435992506508) (lf 1053962167626055770) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 131407411962027) (lf 7305766425083811184672) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 117110136348821) (lf 1080962875944468532) (lf 117110136348821) (lf 117110136348821)) (node (lf 12819226795) (lf 8486511172588747358248) (lf 12819226795) (lf 12819226795)) (node (lf 118761551708308) (lf 6125039683181291503624) (lf 118761551708308) (lf 118761551708308)) (node (lf 958517) (lf 7305766430581369323562) (lf 958517) (lf 958517))) (node (node (lf 8043618172539877081226) (lf 1053965465221333003) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 8120606761) (lf 8265096207105371308084) (lf 8120606761) (lf 8120606761)) (node (lf 12913153249393756454942) (lf 8560226073697495678984) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3424565) (lf 7969930297422576746566) (lf 3424565) (lf 3424565))) (node (node (lf 29140078370853) (lf 8412535036313332006936) (lf 29140078370853) (lf 29140078370853)) (node (lf 1630279) (lf 8412670162993851039802) (lf 1630279) (lf 1630279)) (node (lf 61029808136231) (lf 7453205263087864905748) (lf 61029808136231) (lf 61029808136231)) (lf 3441009)))) (node (node (node (node (lf 1335435) (lf 3473789) (lf 1335435) (lf 1335435)) (node (lf 1026919682631073957) (lf 8486484142194890063896) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 7047159877) (lf 8634031101774372962380) (lf 7047159877) (lf 7047159877)) (node (lf 9076870068535266394278) (lf 7231979443291280621590) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 7600842271574581133446) (lf 918826692289069096) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 90068884478223274941366282) (lf 1053928082765594652) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16040845519) (lf 720652914045222924) (lf 16040845519) (lf 16040845519)) (node (lf 132507192058063) (lf 6494001601647080685604) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1677910025) (lf 918836587893719098) (lf 1677910025) (lf 1677910025)) (node (lf 132503030833321) (lf 8633895976193365557292) (lf 132503030833321) (lf 132503030833321)) (node (lf 999917878626533526) (lf 7674593206973476683784) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 1966304) (lf 7674728336952530599984) (lf 1966304) (lf 1966304))) (node (node (lf 2214846491) (lf 131950456012912) (lf 2214846491) (lf 2214846491)) (node (lf 4228341807) (lf 1026919679140855860) (lf 4228341807) (lf 4228341807)) (node (lf 15101321433) (lf 8191048000041778364428) (lf 15101321433) (lf 15101321433)) (lf 3490121))) (node (node (node (lf 1630343) (lf 756688309341978648) (lf 1630343) (lf 1630343)) (node (lf 8486322021408760414342) (lf 6715371533333206204444) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 120410416455883) (lf 8486484175180238897236) (lf 120410416455883) (lf 120410416455883)) (node (lf 66528037642341) (lf 8781695096670051434518) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 14027202705) (lf 981879286095626284) (lf 14027202705) (lf 14027202705)) (node (lf 26941055131685) (lf 8412526037910170271784) (lf 26941055131685) (lf 26941055131685)) (node (lf 1080987069898670224) (lf 5682227753418909384712) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 16175194345) (lf 8781623046772594769956) (lf 16175194345) (lf 16175194345))) (node (node (lf 119307817394325) (lf 1080976070084001868) (lf 119307817394325) (lf 119307817394325)) (node (lf 1482916) (lf 1035922480349102124) (lf 1482916) (lf 1482916)) (node (lf 15101272277) (lf 7674638242969750470664) (lf 15101272277) (lf 15101272277)) (node (lf 3244303) (lf 8560181067388035842110) (lf 3244303) (lf 3244303))) (node (node (lf 6509830173) (lf 8264898033328603856920) (lf 6509830173) (lf 6509830173)) (node (lf 401441) (lf 8412634131997808754742) (lf 401441) (lf 401441)) (node (lf 15772459235) (lf 7010555458514021908492) (lf 15772459235) (lf 15772459235)) (lf 3473755))) (node (node (node (lf 1663115) (lf 1080947482781679640) (lf 1663115) (lf 1663115)) (node (lf 57727649128485) (lf 810733702887145500) (lf 57727649128485) (lf 57727649128485)) (node (lf 42336231399437) (lf 1053958869091172436) (lf 42336231399437) (lf 42336231399437)) (node (lf 128108541542568) (lf 7674755346455666966554) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 46731190509573) (lf 981883684142137396) (lf 46731190509573) (lf 46731190509573)) (node (lf 96768634421388) (lf 7822338313941447966760) (lf 96768634421388) (lf 96768634421388)) (node (lf 48933972369477) (lf 7674521149379438624776) (lf 48933972369477) (lf 48933972369477)) (node (lf 974899) (lf 8781559997477323096102) (lf 974899) (lf 974899))) (node (node (lf 102815008792731) (lf 1026940571136852058) (lf 102815008792731) (lf 102815008792731)) (node (lf 450613) (lf 8633913994989921583156) (lf 450613) (lf 450613)) (node (lf 120410684874907) (lf 8560172030501967134728) (lf 120410684874907) (lf 120410684874907)) (node (lf 3227943) (lf 8560199085085080240196) (lf 3227943) (lf 3227943))) (node (node (lf 2617548835) (lf 8043591147639215128600) (lf 2617548835) (lf 2617548835)) (node (lf 6778626117) (lf 8486529194683838267446) (lf 6778626117) (lf 6778626117)) (node (lf 128108474425509) (lf 6272586620770541846548) (lf 128108474425509) (lf 128108474425509)) (lf 3359079))) (node (node (node (lf 918828892453707914) (lf 1008892087766876188) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 128104984289417) (lf 8855392004271011168284) (lf 128104984289417) (lf 128104984289417)) (node (lf 114362968211596) (lf 8855464099248444571744) (lf 114362968211596) (lf 114362968211596)) (node (lf 130857656139946) (lf 8560145022098342395936) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 954862087519248530) (lf 98965375615028) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 16040583343) (lf 8855464068462118993960) (lf 16040583343) (lf 16040583343)) (node (lf 14967054547) (lf 7674566185375712411656) (lf 14967054547) (lf 14967054547)) (node (lf 8121147447) (lf 8781505956480817807402) (lf 8121147447) (lf 8121147447))) (node (node (lf 15944730714125) (lf 123153356161035) (lf 15944730714125) (lf 15944730714125)) (node (lf 991257) (lf 8855392017465150701620) (lf 991257) (lf 991257)) (node (lf 15101321423) (lf 5903624713299868942348) (lf 15101321423) (lf 15101321423)) (node (lf 3309881) (lf 8560262136579375169606) (lf 3309881) (lf 3309881))) (node (node (lf 55528894275589) (lf 819738703118647320) (lf 55528894275589) (lf 55528894275589)) (node (lf 15503777987) (lf 8634058113476532584506) (lf 15503777987) (lf 15503777987)) (node (lf 131407277777123) (lf 8560009907512451268628) (lf 131407277777123) (lf 131407277777123)) (lf 3424627)))) (node (node (node (node (lf 1597603) (lf 3383707) (lf 1597603) (lf 1597603)) (node (lf 88859811120685952352403462) (lf 8634085116382599184408) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5973352457) (lf 981896877006602316) (lf 5973352457) (lf 5973352457)) (node (lf 9076870067985174806694) (lf 7305793441184017317910) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 3288473613) (lf 1026913083346157608) (lf 3288473613) (lf 3288473613)) (node (lf 102815948431523) (lf 6862963506918730334248) (lf 102815948431523) (lf 102815948431523)) (node (lf 7583965261) (lf 855771897982861344) (lf 7583965261) (lf 7583965261)) (node (lf 1080995317913796814) (lf 7305676355290286866468) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 1677893641) (lf 1026922978950807610) (lf 1677893641) (lf 1677893641)) (node (lf 1080961229026328744) (lf 918828890037256236) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 1108007568218308758) (lf 8781397851398063046664) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3318163) (lf 8781560002974881234992) (lf 3318163) (lf 3318163))) (node (node (lf 10805829783) (lf 7822122132363240767512) (lf 10805829783) (lf 10805829783)) (node (lf 4228341815) (lf 8855491096656953032756) (lf 4228341815) (lf 4228341815)) (node (lf 15101321377) (lf 7453205258689818394636) (lf 15101321377) (lf 15101321377)) (lf 3391821))) (node (node (node (lf 756688309946753158) (lf 810731505138958360) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 26940786663461) (lf 756690507358601244) (lf 26940786663461) (lf 26940786663461)) (node (lf 129207314784459) (lf 8486511196778003169364) (lf 129207314784459) (lf 129207314784459)) (node (lf 66527500738601) (lf 7969714100451206758426) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 10403094675) (lf 1080958477897957420) (lf 10403094675) (lf 10403094675)) (node (lf 1351106279510458404) (lf 810740299956912168) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 5704933395) (lf 7674476113383164837896) (lf 5704933395) (lf 5704933395)) (node (lf 16175194289) (lf 8560081975002093977638) (lf 16175194289) (lf 16175194289))) (node (node (lf 7969714099905612644488) (lf 1008922874092453972) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1499191) (lf 7527091336166825705524) (lf 1499191) (lf 1499191)) (node (lf 123159866671256) (lf 8781442887394336833544) (lf 123159866671256) (lf 123159866671256)) (node (lf 3195157) (lf 7969930293024530235454) (lf 3195157) (lf 3195157))) (node (node (lf 123705863954589) (lf 756688308335345688) (lf 123705863954589) (lf 123705863954589)) (node (lf 13356277955) (lf 8265096208204882935862) (lf 13356277955) (lf 13356277955)) (node (lf 15504007363) (lf 7231979437793722482700) (lf 15504007363) (lf 15504007363)) (lf 3318163))) (node (node (node (lf 42334217805837) (lf 774704907143184412) (lf 42334217805837) (lf 42334217805837)) (node (lf 3288670217) (lf 8633895967397272535068) (lf 3288670217) (lf 3288670217)) (node (lf 1495239061920104460) (lf 1008926171352268890) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 61030076801099) (lf 6494001599448057430048) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 99516071190675) (lf 1026919680147488820) (lf 99516071190675) (lf 99516071190675)) (node (lf 3154468903) (lf 8265096200508301541416) (lf 3154468903) (lf 3154468903)) (node (lf 12544308436063486623764) (lf 5903651732698609958920) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 13651122103079349665842) (lf 8560289140584953397286) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 120409073885339) (lf 1053962168901124186) (lf 120409073885339) (lf 120409073885339)) (node (lf 450585) (lf 8043699249423435006004) (lf 450585) (lf 450585)) (node (lf 120410617757850) (lf 7969885227341442498568) (lf 120410617757850) (lf 120410617757850)) (node (lf 3309867) (lf 8781587035567761784900) (lf 3309867) (lf 3309867))) (node (node (lf 11476967587) (lf 8633886957998994522136) (lf 11476967587) (lf 11476967587)) (node (lf 125907840311491) (lf 8634112154473037873206) (lf 125907840311491) (lf 125907840311491)) (node (lf 127558718603428) (lf 8781343814799604269076) (lf 127558718603428) (lf 127558718603428)) (lf 3391851))) (node (node (node (lf 1302673) (lf 1053928083772227612) (lf 1302673) (lf 1302673)) (node (lf 1044928033423917192) (lf 981870488727535644) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 6375989323) (lf 1053965466160939104) (lf 6375989323) (lf 6375989323)) (node (lf 1957999) (lf 8191237162221244547104) (lf 1957999) (lf 1957999))) (node (node (lf 100615582834835) (lf 954863185889493046) (lf 100615582834835) (lf 100615582834835)) (node (lf 3288703017) (lf 1053934679835361320) (lf 3288703017) (lf 3288703017)) (node (lf 16577716441) (lf 6125057697579801018376) (lf 16577716441) (lf 16577716441)) (node (lf 16577781943) (lf 7969885246033140170794) (lf 16577781943) (lf 16577781943))) (node (node (lf 1279038238836817932) (lf 1080989264223535204) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1414164371814629418) (lf 8486484157588052852788) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1008928926708908190) (lf 7969660049559096819724) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3473723) (lf 8191291228506517274698) (lf 3473723) (lf 3473723))) (node (node (lf 125905424130211) (lf 8265060162915189489688) (lf 125905424130211) (lf 125905424130211)) (node (lf 5973270597) (lf 1008908579166224442) (lf 5973270597) (lf 5973270597)) (node (lf 131407277777095) (lf 7969930269934786052116) (lf 131407277777095) (lf 131407277777095)) (lf 3408249)))) (node (node (node (node (lf 2483134469) (lf 3506559) (lf 2483134469) (lf 2483134469)) (node (lf 100617059377319) (lf 8855464059666025971736) (lf 100617059377319) (lf 100617059377319)) (node (lf 12101532535098593280008) (lf 8486529206778466173004) (lf 12101532535098593280008) (lf 12101532535098593280008)) (node (lf 7047274597) (lf 8560172038198548529174) (lf 7047274597) (lf 7047274597))) (node (node (lf 10805715085) (lf 92368037412904) (lf 10805715085) (lf 10805715085)) (node (lf 129205167055019) (lf 8486276985408123666472) (lf 129205167055019) (lf 129205167055019)) (node (lf 123709085573325) (lf 1071953476190060592) (lf 123709085573325) (lf 123709085573325)) (node (lf 1080995317645164718) (lf 7969786163542802956324) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 5972893705) (lf 1080966174479351866) (lf 5972893705) (lf 5972893705)) (node (lf 3691421747) (lf 8634031084182186917932) (lf 3691421747) (lf 3691421747)) (node (lf 53332287332377) (lf 7305676339897124077576) (lf 53332287332377) (lf 53332287332377)) (node (lf 3178761) (lf 7305793463174249873470) (lf 3178761) (lf 3178761))) (node (node (lf 12819095707) (lf 8633778871607937433624) (lf 12819095707) (lf 12819095707)) (node (lf 105015844192430) (lf 8043618185729653817398) (lf 105015844192430) (lf 105015844192430)) (node (lf 1013431976446263456) (lf 7969732107153134878732) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3375445))) (node (node (node (lf 1138699) (lf 918817896196046872) (lf 1138699) (lf 1138699)) (node (lf 3288670247) (lf 7527082315773431414812) (lf 3288670247) (lf 3288670247)) (node (lf 8043708269824413548682) (lf 8486529211176512684116) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7584161833) (lf 7010555466210603302938) (lf 7584161833) (lf 7584161833))) (node (node (lf 14161240211) (lf 819754097288069172) (lf 14161240211) (lf 14161240211)) (node (lf 97318390292645) (lf 8043600163634562908200) (lf 97318390292645) (lf 97318390292645)) (node (lf 14295916739) (lf 7969660047360073564168) (lf 14295916739) (lf 14295916739)) (node (lf 132506789224625) (lf 7969849215037097885734) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 972865490711117960) (lf 1053958870097805396) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 3691307031) (lf 8412535051706494795828) (lf 3691307031) (lf 3691307031)) (node (lf 50033349713947) (lf 7674701293364533772296) (lf 50033349713947) (lf 50033349713947)) (node (lf 3391773) (lf 8191327250706466537534) (lf 3391773) (lf 3391773))) (node (node (lf 123705863938193) (lf 8264916047727113371672) (lf 123705863938193) (lf 123705863938193)) (node (lf 13624729795) (lf 8855392018564662329398) (lf 13624729795) (lf 13624729795)) (node (lf 8634112179769926238370) (lf 7969876222341210996748) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3490145))) (node (node (node (lf 81000834017453136398098442) (lf 819740903148535836) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 97318121824421) (lf 8412553052910864777244) (lf 97318121824421) (lf 97318121824421)) (node (lf 114912724082829) (lf 1026940569861783642) (lf 114912724082829) (lf 114912724082829)) (node (lf 1630363545428901930) (lf 7969786161343779700768) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 117110136283283) (lf 1053941275965161483) (lf 117110136283283) (lf 117110136283283)) (node (lf 11879702695) (lf 8265123222106065813544) (lf 11879702695) (lf 11879702695)) (node (lf 119311307530389) (lf 7010456377123196321800) (lf 119311307530389) (lf 119311307530389)) (node (lf 16510632146) (lf 7969786166841337839658) (lf 16510632146) (lf 16510632146))) (node (node (lf 6862900449933387776138) (lf 1026943869403299936) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 434217) (lf 8633995059783214399540) (lf 434217) (lf 434217)) (node (lf 6510338127) (lf 7674755336560062316552) (lf 6510338127) (lf 6510338127)) (node (lf 3522861) (lf 8781650085962545086532) (lf 3522861) (lf 3522861))) (node (node (lf 15235113123) (lf 7527091320773662916632) (lf 15235113123) (lf 15235113123)) (node (lf 125358017388738) (lf 1080963974181027894) (lf 125358017388738) (lf 125358017388738)) (node (lf 1892455) (lf 6493974571253223391252) (lf 1892455) (lf 1892455)) (lf 3539307))) (node (node (node (lf 1433739) (lf 85770967646236) (lf 1433739) (lf 1433739)) (node (lf 32438747504683) (lf 1008892086491807772) (lf 32438747504683) (lf 32438747504683)) (node (lf 14027448519) (lf 1035953266674679908) (lf 14027448519) (lf 14027448519)) (node (lf 7584211023) (lf 8560181050895361425440) (lf 7584211023) (lf 7584211023))) (node (node (lf 12282175639) (lf 1026920779659116598) (lf 12282175639) (lf 12282175639)) (node (lf 62125695672337) (lf 8043591158634331406380) (lf 62125695672337) (lf 62125695672337)) (node (lf 16577667223) (lf 8560027915313891016712) (lf 16577667223) (lf 16577667223)) (node (lf 13872496543863466164312) (lf 8781695107665167712298) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 86322065875085) (lf 1080990363735162982) (lf 86322065875085) (lf 86322065875085)) (node (lf 105015911211163) (lf 8412724202890844700724) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332689952801) (lf 7674521151578461880332) (lf 53332689952801) (lf 53332689952801)) (node (lf 3375425) (lf 8781623070961850581072) (lf 3375425) (lf 3375425))) (node (node (lf 99517413531813) (lf 8265096191712208519192) (lf 99517413531813) (lf 99517413531813)) (node (lf 7047094343) (lf 1026922977675739194) (lf 7047094343) (lf 7047094343)) (node (lf 128108608413863) (lf 7231844335302459260950) (lf 128108608413863) (lf 128108608413863)) (lf 3506553))))) (node (node (node (node (node (lf 1335431) (lf 3391869) (lf 1335431) (lf 1335431)) (node (lf 1026915284316102818) (lf 954846691940007960) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 5973352517) (lf 8265096220299510841420) (lf 5973352517) (lf 5973352517)) (node (lf 131407143297191) (lf 7305676347593705472022) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1433759) (lf 819747500218302504) (lf 1433759) (lf 1433759)) (node (lf 58827831894059) (lf 8855473069064303984668) (lf 58827831894059) (lf 58827831894059)) (node (lf 16040714443) (lf 1080990362460094566) (lf 16040714443) (lf 16040714443)) (node (lf 132507192090855) (lf 8560289137286418513952) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1253401) (lf 100064618807350) (lf 1253401) (lf 1253401)) (node (lf 132503030849709) (lf 8855247897879028072492) (lf 132503030849709) (lf 132503030849709)) (node (lf 16577716375) (lf 7231871349203642138632) (lf 16577716375) (lf 16577716375)) (node (lf 210014640521278) (lf 8191210149419573297200) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 86321998758028) (lf 128651921129578) (lf 86321998758028) (lf 86321998758028)) (node (lf 104466155389082) (lf 8486529193584326639668) (lf 104466155389082) (lf 104466155389082)) (node (lf 12986944728738332016672) (lf 7305604284502109274124) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3227975))) (node (node (node (lf 1122439) (lf 9329115143) (lf 1122439) (lf 1122439)) (node (lf 127005875364007) (lf 1053925883742339096) (lf 127005875364007) (lf 127005875364007)) (node (lf 99739700883462732043010058) (lf 1080976068808933452) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 8121032807) (lf 8560226081394077073430) (lf 8121032807) (lf 8121032807))) (node (node (lf 14026940553) (lf 810742500255236140) (lf 14026940553) (lf 14026940553)) (node (lf 8633913990596238000266) (lf 7822230227550390878248) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1080987069898670284) (lf 1071967769841221706) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 1657386792662138928) (lf 7969903257133114802212) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 119307817394327) (lf 1008918476045942860) (lf 119307817394327) (lf 119307817394327)) (node (lf 3557187605) (lf 1008900882584829996) (lf 3557187605) (lf 3557187605)) (node (lf 6510288921) (lf 7010555456314998652936) (lf 6510288921) (lf 6510288921)) (node (lf 3293453) (lf 8781532989073698357310) (lf 3293453) (lf 3293453))) (node (node (lf 1318945) (lf 6862945483724127797272) (lf 1318945) (lf 1318945)) (node (lf 516145) (lf 7822338321638029361206) (lf 516145) (lf 516145)) (node (lf 7181459523) (lf 7453250294686092181516) (lf 7181459523) (lf 7181459523)) (lf 3359067))) (node (node (node (lf 1155211) (lf 1008889888743620632) (lf 1155211) (lf 1155211)) (node (lf 57727112241161) (lf 8486313007608072929308) (lf 57727112241161) (lf 57727112241161)) (node (lf 1679437) (lf 8855473099850629562452) (lf 1679437) (lf 1679437)) (node (lf 132506789388457) (lf 8560145018799807512602) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 46731190542357) (lf 954862086109429812) (lf 46731190542357) (lf 46731190542357)) (node (lf 96768634470564) (lf 8855256902879259574312) (lf 96768634470564) (lf 96768634470564)) (node (lf 14698569923) (lf 7231799291609604079624) (lf 14698569923) (lf 14698569923)) (node (lf 958547) (lf 7969876236634862157862) (lf 958547) (lf 958547))) (node (node (lf 85231410240267290920763402) (lf 116557293224020) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 135252682399894) (lf 7822257255745224917044) (lf 135252682399894) (lf 135252682399894)) (node (lf 122610245066955) (lf 7453367386077380771848) (lf 122610245066955) (lf 122610245066955)) (node (lf 3211553) (lf 7969885260326791331908) (lf 3211553) (lf 3211553))) (node (node (lf 1008894837821505680) (lf 6862999526919656341528) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 8338874188302428700867) (lf 8412724203990356328502) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 13134604253569890156580) (lf 8781695091172493295628) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3457381))) (node (node (node (lf 774704907479523466) (lf 954848891969896476) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 97318121808009) (lf 8043735265026314502172) (lf 97318121808009) (lf 97318121808009)) (node (lf 936861435992506508) (lf 1080983765390327898) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 131407411765419) (lf 7674701306558673305632) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 810733705035423890) (lf 98964099989511) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 16040452267) (lf 8634085125178692206632) (lf 16040452267) (lf 16040452267)) (node (lf 972894631594852500) (lf 7010483398720960593928) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 2023543) (lf 7453340383171314171946) (lf 2023543) (lf 2023543))) (node (node (lf 1286173) (lf 1053965467436007520) (lf 1286173) (lf 1286173)) (node (lf 8120606745) (lf 8412670159695316156468) (lf 8120606745) (lf 8120606745)) (node (lf 15101321435) (lf 8781587002582412951560) (lf 15101321435) (lf 15101321435)) (node (lf 3473717) (lf 8560226107782356140102) (lf 3473717) (lf 3473717))) (node (node (lf 55528357437477) (lf 8486322012608304431128) (lf 55528357437477) (lf 55528357437477)) (node (lf 6912860231) (lf 8634031091878768312378) (lf 6912860231) (lf 6912860231)) (node (lf 108203214782563847118798918) (lf 7674566191972782178324) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3457393)))) (node (node (node (node (lf 1597579) (lf 3506557) (lf 1597579) (lf 1597579)) (node (lf 1368103) (lf 981868289704280088) (lf 1368103) (lf 1368103)) (node (lf 5973254153) (lf 8855392030659290234956) (lf 5973254153) (lf 5973254153)) (node (lf 8781695141208057757862) (lf 7674701301061115166742) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1187857) (lf 954855489308098600) (lf 1187857) (lf 1187857)) (node (lf 96218878664867) (lf 1080949680529866780) (lf 96218878664867) (lf 96218878664867)) (node (lf 8781650092566125297862) (lf 855760902866583564) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132507192058031) (lf 8560036937906308562980) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 5972893719) (lf 954865381221548043) (lf 5972893719) (lf 5972893719)) (node (lf 132503030833297) (lf 819749698234925100) (lf 132503030833297) (lf 132503030833297)) (node (lf 1108007568621060246) (lf 7969741112153366380552) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 3195139) (lf 7969876242132420296752) (lf 3195139) (lf 3195139))) (node (node (lf 2080595991) (lf 131950724448368) (lf 2080595991) (lf 2080595991)) (node (lf 4228341791) (lf 8634112153373526245428) (lf 4228341791) (lf 4228341791)) (node (lf 123710025179297) (lf 8781343810401557757964) (lf 123710025179297) (lf 123710025179297)) (lf 3195211))) (node (node (node (lf 1122313) (lf 756688309610414104) (lf 1122313) (lf 1122313)) (node (lf 8486322024707362447494) (lf 8412471988117571960860) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 129206509478091) (lf 8634058127770183745620) (lf 129206509478091) (lf 129206509478091)) (node (lf 7584161893) (lf 6272613645666841002010) (lf 7584161893) (lf 7584161893))) (node (node (lf 7674638256168252833928) (lf 1008900883859898412) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 26941055131661) (lf 8486313014205142695976) (lf 26941055131661) (lf 26941055131661)) (node (lf 1080987069898653840) (lf 7010393326728413020168) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 132507192074449) (lf 8781695104366632828964) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 119307280490633) (lf 112159515148364) (lf 119307280490633) (lf 119307280490633)) (node (lf 1482900) (lf 1053936878858616876) (lf 1482900) (lf 1482900)) (node (lf 14564368537) (lf 7969786148149640167432) (lf 14564368537) (lf 14564368537)) (node (lf 3260687) (lf 8781541996272953114686) (lf 3260687) (lf 3260687))) (node (node (lf 6509830169) (lf 8412471985918548705304) (lf 6509830169) (lf 6509830169)) (node (lf 175926021586976) (lf 8486421108292781178934) (lf 175926021586976) (lf 175926021586976)) (node (lf 15369789635) (lf 7969786150348663422988) (lf 15369789635) (lf 15369789635)) (lf 3490139))) (node (node (node (lf 1155085) (lf 83571944390680) (lf 1155085) (lf 1155085)) (node (lf 2751766537) (lf 7527091322972686172188) (lf 2751766537) (lf 2751766537)) (node (lf 44535388872717) (lf 1080980466855444564) (lf 44535388872717) (lf 44535388872717)) (node (lf 131957033582760) (lf 8191327230915257237530) (lf 131957033582760) (lf 131957033582760))) (node (node (lf 46732801187861) (lf 1008905281637974068) (lf 46732801187861) (lf 46732801187861)) (node (lf 3288719403) (lf 8412634124301227360296) (lf 3288719403) (lf 3288719403)) (node (lf 46734814781461) (lf 7969669054559328321544) (lf 46734814781461) (lf 46734814781461)) (node (lf 811091) (lf 7969930279830390702118) (lf 811091) (lf 811091))) (node (node (lf 120407194837147) (lf 1035947770391609434) (lf 120407194837147) (lf 120407194837147)) (node (lf 3691421737) (lf 8855274923874838855732) (lf 3691421737) (lf 3691421737)) (node (lf 122060489244874) (lf 8781532959386884407304) (lf 122060489244874) (lf 122060489244874)) (node (lf 3309863) (lf 7969930296323065118788) (lf 3309863) (lf 3309863))) (node (node (lf 2885984291) (lf 8264952076524132401176) (lf 2885984291) (lf 2885984291)) (node (lf 6778691653) (lf 8634103147273783115830) (lf 6778691653) (lf 6778691653)) (node (lf 125909316706469) (lf 7010456383720266088468) (lf 125909316706469) (lf 125909316706469)) (lf 3424615))) (node (node (node (lf 81605370723245044590002182) (lf 1026906486007955484) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 792726454291169416) (lf 954848890963263516) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 6376005711) (lf 1026943868396666976) (lf 6376005711) (lf 6376005711)) (node (lf 130857655943338) (lf 7305793446681575456800) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 954862087519273109) (lf 837769595309211702) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 8781505959783715651750) (lf 1026913082071089192) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14564352199) (lf 7969714090555602108424) (lf 14564352199) (lf 14564352199)) (node (lf 974951) (lf 7969876238833885413418) (lf 974951) (lf 974951))) (node (node (lf 18143888187405) (lf 123154631426144) (lf 18143888187405) (lf 18143888187405)) (node (lf 11511308763640348606488) (lf 954862085102796852) (lf 11511308763640348606488) (lf 11511308763640348606488)) (node (lf 15101321375) (lf 6272559594774731063308) (lf 15101321375) (lf 15101321375)) (node (lf 3359035) (lf 8560289158177139441734) (lf 3359035) (lf 3359035))) (node (node (lf 88253503491431971867082756) (lf 7822257240352062128152) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 15503843527) (lf 981886981401952314) (lf 15503843527) (lf 15503843527)) (node (lf 128108608643271) (lf 8781370836397368541204) (lf 128108608643271) (lf 128108608643271)) (lf 3506547)))) (node (node (node (node (lf 873787397950750854) (lf 3408255) (lf 873787397950750854) (lf 873787397950750854)) (node (lf 96218610196643) (lf 8855446045267516456984) (lf 96218610196643) (lf 96218610196643)) (node (lf 7047094281) (lf 8412724216084984234060) (lf 7047094281) (lf 7047094281)) (node (lf 1908841) (lf 7453367393773962166294) (lf 1908841) (lf 1908841))) (node (node (lf 5435957261) (lf 1035920282600914984) (lf 5435957261) (lf 5435957261)) (node (lf 129204227498147) (lf 7527046293573482151976) (lf 129204227498147) (lf 129204227498147)) (node (lf 62128917192781) (lf 936836691275677728) (lf 62128917192781) (lf 62128917192781)) (node (lf 1080995317913796782) (lf 7969759141945038684196) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 5972893717) (lf 1035930178205564986) (lf 5972893717) (lf 5972893717)) (node (lf 1080961229026328720) (lf 8265096202707324796972) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1777753) (lf 6494019600652427411464) (lf 1777753) (lf 1777753)) (node (lf 3482023) (lf 7969930285327948841008) (lf 3482023) (lf 3482023))) (node (node (lf 12819112095) (lf 8043483061248158040088) (lf 12819112095) (lf 12819112095)) (node (lf 105015911309487) (lf 1053941276905127988) (lf 105015911309487) (lf 105015911309487)) (node (lf 15101272273) (lf 7969714092754625363980) (lf 15101272273) (lf 15101272273)) (lf 3457357))) (node (node (node (lf 83572548509830) (lf 819738704125280280) (lf 83572548509830) (lf 83572548509830)) (node (lf 2751782949) (lf 6641602571436743295004) (lf 2751782949) (lf 2751782949)) (node (lf 129206509461699) (lf 8634085149367948017748) (lf 129206509461699) (lf 129206509461699)) (node (lf 7047258153) (lf 8191075029336124031002) (lf 7047258153) (lf 7047258153))) (node (node (lf 14161191059) (lf 94567060668460) (lf 14161191059) (lf 14161191059)) (node (lf 1351106279510458380) (lf 6863008542915004121128) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 12470404363979179180050) (lf 8190984947447971807240) (lf 12470404363979179180050) (lf 12470404363979179180050)) (node (lf 132507191877809) (lf 8781442903887011250214) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 972865490711134356) (lf 1026937272333533268) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 4228309043) (lf 7822239241346715402292) (lf 4228309043) (lf 4228309043)) (node (lf 1794139) (lf 7231979435594699227144) (lf 1794139) (lf 1794139)) (node (lf 3162391) (lf 8191291221909447508030) (lf 3162391) (lf 3162391))) (node (node (lf 123705863954585) (lf 6641602569237720039448) (lf 123705863954585) (lf 123705863954585)) (node (lf 13624713411) (lf 8412670160794827784246) (lf 13624713411) (lf 13624713411)) (node (lf 15504007331) (lf 7674701295563557027852) (lf 15504007331) (lf 15504007331)) (lf 3375457))) (node (node (node (lf 80999653353768227677749252) (lf 810733703893778460) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7046832169) (lf 8855256896282189807644) (lf 7046832169) (lf 7046832169)) (node (lf 1495237412451287052) (lf 8486529214475047567450) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 61030076604459) (lf 7010510433512864399392) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 117108257235091) (lf 1026919680415924276) (lf 117108257235091) (lf 117108257235091)) (node (lf 7449468971) (lf 8412670153098246389800) (lf 7449468971) (lf 7449468971)) (node (lf 12544308434414017740820) (lf 6051225685288554807304) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2023651) (lf 8781695105466144456742) (lf 2023651) (lf 2023651))) (node (node (lf 120407194820755) (lf 1080983766665396314) (lf 120407194820755) (lf 120407194820755)) (node (lf 991287) (lf 8265060178308352278580) (lf 991287) (lf 991287)) (node (lf 999919527894007962) (lf 8191246156226359771144) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3375405) (lf 8191327254005001420868) (lf 3375405) (lf 3375405))) (node (node (lf 15235063971) (lf 8855247886883911794712) (lf 15235063971) (lf 15235063971)) (node (lf 125908377182403) (lf 1035927977907241014) (lf 125908377182403) (lf 125908377182403)) (node (lf 1044961022799544484) (lf 6051252713483388846100) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3441003))) (node (node (node (lf 1433745) (lf 1053928081825431563) (lf 1433745) (lf 1433745)) (node (lf 1044931881915957384) (lf 8412724189696705167388) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 7449731147) (lf 1080987063925211232) (lf 7449731147) (lf 7449731147)) (node (lf 62129856929895) (lf 8560172043696106668064) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 10268893331) (lf 981884783385329718) (lf 10268893331) (lf 10268893331)) (node (lf 62125695672361) (lf 1080956277599633448) (lf 62125695672361) (lf 62125695672361)) (node (lf 14967054487) (lf 6272631650169745866760) (lf 14967054487) (lf 14967054487)) (node (lf 2023607) (lf 8560181056392919564330) (lf 2023607) (lf 2023607))) (node (node (lf 1279039888305586188) (lf 125353386246244) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1414164371814629402) (lf 8634058110177997701172) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1843297) (lf 8781316788803793485836) (lf 1843297) (lf 1843297)) (node (lf 3506491) (lf 8560226109981379395658) (lf 3506491) (lf 3506491))) (node (node (lf 99517413499043) (lf 8855355973274968883224) (lf 99517413499043) (lf 99517413499043)) (node (lf 7047012421) (lf 8486529196882861523002) (lf 7047012421) (lf 7047012421)) (node (lf 131407277777063) (lf 8191291198819703324692) (lf 131407277777063) (lf 131407277777063)) (lf 3424633)))) (node (node (node (node (lf 73735) (lf 3539327) (lf 73735) (lf 73735)) (node (lf 127005338443943) (lf 1026904285978066968) (lf 127005338443943) (lf 127005338443943)) (node (lf 1663051) (lf 1026932873280389196) (lf 1663051) (lf 1663051)) (node (lf 57731273498665) (lf 7674737329858134196246) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 11879456909) (lf 92367030124555) (lf 11879456909) (lf 11879456909)) (node (lf 129205167022243) (lf 774711502937882664) (lf 129205167022243) (lf 129205167022243)) (node (lf 132505178595533) (lf 891817187676307518) (lf 132505178595533) (lf 132505178595533)) (node (lf 1076488969238724782) (lf 8560081973902582349860) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 88520954929301) (lf 102263642062906) (lf 88520954929301) (lf 88520954929301)) (node (lf 3959857203) (lf 8855392013067104190508) (lf 3959857203) (lf 3959857203)) (node (lf 8120901717) (lf 7453250292487068925960) (lf 8120901717) (lf 8120901717)) (node (lf 3227913) (lf 7453367415764194721854) (lf 3227913) (lf 3227913))) (node (node (lf 14966579355) (lf 8855139800492854706200) (lf 14966579355) (lf 14966579355)) (node (lf 105015844192414) (lf 8264979114614571089974) (lf 105015844192414) (lf 105015844192414)) (node (lf 1859683) (lf 8560027917512914272268) (lf 1859683) (lf 1859683)) (lf 3391829))) (node (node (node (lf 106507) (lf 954846692946640920) (lf 106507) (lf 106507)) (node (lf 26940786663433) (lf 7822230220953321111580) (lf 26940786663433) (lf 26940786663433)) (node (lf 8634004080183119200394) (lf 8634103163766457532500) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 8121032745) (lf 8781442897289941483546) (lf 8121032745) (lf 8121032745))) (node (node (lf 945840594210685075) (lf 819754091852234763) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 97318390292621) (lf 8264961092519480180776) (lf 97318390292621) (lf 97318390292621)) (node (lf 14295916691) (lf 5682272789415183171592) (lf 14295916691) (lf 14295916691)) (node (lf 16174948529) (lf 8560145025396877279270) (lf 16174948529) (lf 16174948529))) (node (node (lf 1269787) (lf 1053958868151468043) (lf 1269787) (lf 1269787)) (node (lf 105015642742935) (lf 8486322028001467220020) (lf 105015642742935) (lf 105015642742935)) (node (lf 1558297154224275530) (lf 7969849198544423469064) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3440925) (lf 8560262132181328658494) (lf 3440925) (lf 3440925))) (node (node (lf 123705863905425) (lf 8633850929201975492632) (lf 123705863905425) (lf 123705863905425)) (node (lf 14161600707) (lf 954863184614424630) (lf 14161600707) (lf 14161600707)) (node (lf 1876069) (lf 7453376395475658784780) (lf 1876069) (lf 1876069)) (lf 3514795))) (node (node (node (lf 95118293082253) (lf 819740903416971292) (lf 95118293082253) (lf 95118293082253)) (node (lf 92919941079177) (lf 8633913981795782049820) (lf 92919941079177) (lf 92919941079177)) (node (lf 112713566560397) (lf 8855473103149164445786) (lf 112713566560397) (lf 112713566560397)) (node (lf 1630361895557480490) (lf 8191147090228696973344) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 99516339658901) (lf 1053941278180196404) (lf 99516339658901) (lf 99516339658901)) (node (lf 12819243183) (lf 8486484150990983086120) (lf 12819243183) (lf 12819243183)) (node (lf 117112149942421) (lf 7305604282303086018568) (lf 117112149942421) (lf 117112149942421)) (node (lf 991349) (lf 8560081977201117233194) (lf 991349) (lf 991349))) (node (node (lf 8043492070650799079562) (lf 1026943869671735392) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 434201) (lf 8855355988668131672116) (lf 434201) (lf 434201)) (node (lf 6510338079) (lf 8191264170624869285896) (lf 6510338079) (lf 6510338079)) (node (lf 3178801) (lf 8781695121958818873412) (lf 3178801) (lf 3178801))) (node (node (lf 1017906985415508131) (lf 7822239225953552613400) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 125358554259650) (lf 918836586618650682) (lf 125358554259650) (lf 125358554259650)) (node (lf 61029942616135) (lf 7010483405318030360596) (lf 61029942616135) (lf 61029942616135)) (lf 3285391))) (node (node (node (lf 1695883) (lf 85771236081692) (lf 1695883) (lf 1695883)) (node (lf 58827026571307) (lf 8486529180390187106332) (lf 58827026571307) (lf 58827026571307)) (node (lf 14966989007) (lf 8855491123045232099428) (lf 14966989007) (lf 14966989007)) (node (lf 7584210991) (lf 7674755349754201849888) (lf 7584210991) (lf 7584210991))) (node (node (lf 10671546515) (lf 1026920779927552054) (lf 10671546515) (lf 10671546515)) (node (lf 7583703081) (lf 8264952087519248678956) (lf 7583703081) (lf 7583703081)) (node (lf 14967005335) (lf 8781388844198808289288) (lf 14967005335) (lf 14967005335)) (node (lf 3113076) (lf 7231979457584931782704) (lf 3113076) (lf 3113076))) (node (node (lf 88521223348365) (lf 126452897874022) (lf 88521223348365) (lf 88521223348365)) (node (lf 12752216234) (lf 8486511179185817124916) (lf 12752216234) (lf 12752216234)) (node (lf 53332287299617) (lf 5903651734897633214476) (lf 53332287299617) (lf 53332287299617)) (node (lf 3408193) (lf 8781695128555888640080) (lf 3408193) (lf 3408193))) (node (node (lf 125905692598437) (lf 8412670144302153367576) (lf 125905692598437) (lf 125905692598437)) (node (lf 5436399625) (lf 1035930176930496570) (lf 5436399625) (lf 5436399625)) (node (lf 131407143526599) (lf 7969714098252183502870) (lf 131407143526599) (lf 131407143526599)) (lf 3539321))))))
set_option maxRecDepth 524288 in
private def p43683 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d223c0c7830f011de63c187788ed71e0c3b5475d8f061d723a2c7830e891ef63df87bc8f5f1efc3d747a58f7e1e923ccc7bf0f311e363df878c8e871efc3a147d38fd21f623e8c7e90fa11e5e3f487968f171fa43c547c78fd21f1a3e6c8150fa51ed640a87cc8edb1ed43b6474b8f6a1d2a3d9c7df0f651bfe40886fe900f203c37f4805900e1bfa3f7c8050dfd1e6e40686fe8e27202c37f46d58fde1b5225bc79b096d000638980008e231c4400040f38162008407950078096401a801c04b200540160259004887b013421e406d808e01b2035c04700d508a60158228887f013421f4443809a110a118c02b046108b6015822c845700ac115422f805608ba154c04b05510a8602582a08547012c15142a580960a927d3c04b1f4d0a9e02582a687e300b41f8410580520412034c04700d13e560248f9482bf01240af415d809205720b1c04902c542e60538fcc9f1700ac7c550b7813600da82bc1950052047c82b50b58b72005a859c1bb0e191d6e3f4875a9bcb16b43384d739bca05ac0b48d729bcb36540b68de4a16315d4857c4c10aa91e4e05584aa8ef71dec3c950ad8092067c40150ab80260f7a01cc027007142a605a801695fb2bf41b08b24a14f03d405f50a583a6081a7d4c04b1f51428e173869e8a7b14f43f55063846a1d7a397c0a3006d01be397806e900702b423f808c8e431c8402d4035824200d22c7c58f0a210596024906302c92006400806e8f1f1e14401878ea143012c16d808c88830134220509f861e023284ec33f074911160268444a137006402d5099894a0232399c73300dd41661c88ab690032004109470f800201bc82c870e8eab1ed43aa505b8096416a84bc209212b075416447218e4201ba849c2c121230754102472b8e5601ba847c07506251c7e38f8724a09300ac824508d85be0e82845cc57084a3072145c0430515422640b877190121dc2843c2e90741421601380a500711c9e3aa87b50e4d420e04f82c30625019e023809f0586019a840c6ff0fea202440347198e321e92824c2dd209141fe2578582a0fb205c3d4c8090f5141ee33a860c8fef1fe43fb47318e6201ba3cfc8090f3d41e61108344a0ef0d84600507583420d22839c321072a0dda409c815102640c27d5c09b20d11dbe03a807b00cd1d363f8874c8e3f1fc438f4761902a1dba3a8c3b708d90c0e3a8876106051c8e40187228ebf1d7c18147eb8daa1bfc7d587eaa0e341b4383506f8dbe40c4836c6ff1f56204a38dc7c10e36204c383506b9f2e1f0282fc8030ea1200682f874c8e530f347f147218e5220043905069808e019a396c72d00dd1e1e3f88786a0cf15d4285474f8e9e1ed43c4506582fe0702831c01105511d864018760a0c3013423d808ca0bf1fc4396504d8d022c0a38ec03100de413438e47398fbe1ce2079c18f01e500de0138036a0bb009c01a505b83aa0aa282cc8030e5505860248160a0af02cc08247378e6e200438e473590061cd2828c04b20a13f760268fdc8e2b1c543a7505585d20d22829c8170fab20243ea505185ca0a92827c049017205923afc06f0ebe41364008728a09700ac174904983a608a201dc0270075411e01582e903a608aa3f3c6a70e2f1c5c3f350458dd21c14821cf990df941062ad8580a07f1244231503d84020cb21cfc04902c90e761cf8087073940ee04483a083b7076c36e47198e321ff281cc0fd069140de030846ca06b1bac31386fca06705140b850318dd21c1a817c0ab038d408637f85852042201a816cfdf002d40ae3788706a053037c197502781ca1392812c58120471e7c810c8090f71407e0dc80e10305407625c852f20370384272501981c60cba3f6c7ed0da9405e39f87a18ff21e823d3c7a7102a1cea80ac7af0f7e1dda809c79d202320543d3500f8f4e20543f9500d81520c4a3b2c7f90ec9402e00880130b79402603081bd0309401e0ee82e70545401617282a0a0070b8c151500187b2118a7ffc43508c53ff638186a5102620543f044af8fee1fe43dd44a7894e01e42574ffb80260f6a7fcc1d507093fde1c083851feb012c0ea82e505453fce0268483077a11127f8c0b301cd3fbe7f78d6307fa35527f7cfeb1aca10046a94fed8e1619427f5c41307f635627f4c02d0de60fc27f3c027014604ac01b4fe580fe021400b4fe38dc217247f0c6ff0f8a1fe44054fdf83ae1b72286c6f30a1a00b424183f09fbb12142224fdb891a02327ecc6d70db6143a7ebc3b907761b727eac55b0b093f4e05980e8839701cc04081c6838b072c03a81c49fa3021c0e34fcf804e029413380389f9b009c13580389f9703540fb80169f930b8434e45138a261b642864fc78402176a7e2c50f0a1a1bcc7e14fb9809a0edc7dc4fc388fa3f0601683b507e13efe01380a700713ef60cc859308fe15d27ddc027014e00da7dcc45b08f610f27dbc4c3098a0cb47dac1fb002d3ece27f84ed026d3ec62128faf8a7e3eb637f87a71f5720544024fa985ce0a927d3c1d905413e96212865c9f471fd43e1c8090f853e8615a8f9f8dfe1d6c3f4880c9f3b1b640cd819d068d3e6e21285449f331fcc7cbc81510253e5605e815e9f2712f425f80169f2307fc1018ab29f1f0bec3554f8d86420e2c1ba4f8b83b20b8c1184f8986ae0dac5634f8785f60ad237ec6df0df93e1624a849b1835) (q (ReplayFast.packedGroup 6 0x1fc02480ed0972155472788c1119a216c0a290b1072a156c7224e4f809a0124005923301da12e42aa88f10a4a15dc026807f00f601241a8885f11f242c40a2855b1c9d48f602380490376061291dc35706c2230291cc38b11f548de4859235869a23b2919c047009248c482b8186a463011c0248184a45f011c0248186a45b12cc8b45167a2ce134a840c6df2101373e6e7816f1b0535c60b4816b1ae1365e0b68d9691e323c4490522b8ab62442478c35711e148a617181d90455489e16e81d304ba08aa566cad7079a2b32912c0fd0972138c287851109123f02911c68124431e5440b920ea43f0a1490ec7ef0ec20dd290dc1dd0db9486636e81dd0709485e3d487b90b05485602182cf0e611e3e0e98261045510a623983b307d21e3c214447788ee0ecc2f283e8a427398c0b58e409ceb484c2bc857f1ce9484e7ab857d1ce548460ce837d02b9483e3778704a41b02a40cb808ca4170664046520985b60af412ac1d50541090e12a8d3304863ad212ac257047a095468952078c3a3f8a902c8130fe53e063138f811da617947b652038986140c1e086dca3ef00a48fb52018982454a8ffc52d204f12e481351fd8b46171a8fdd1f1011a01241c251f98e2e1fea8fbc02d0a25386e20a840b1c3547d63038230a3e71ef440351f180960b9404651ef8cda3fca8f6c1cf05620a2a8f5c5b523d31bd436e51e780f201dc34d51e580c60b228f1c079007146d624191b4a3c30df480251df8cb647761c491db84f60dfa8ecc7af103a1eb43e986790cb20c6e3648702862b0c6c03b8314a3af0a1433c8eec9f333e6438351d580ca0622702c48d1f910cee19d8e04a3a716842e151d18bd2473e3da87c0a39b160c8e5c7bd103947263d08818a38f0e4c81551c58c6a1bf28e1c4c10aa1470605a815ca37f19e4382473d8e7a1ee28dec3c909a546ee3e99164a3730b941d151b78976138a8dac3bd07e146ce30b91b18b821efc3eb51af80ca0b328d6d16709b146ae0f0832ca3531e6c38b86aaa34f028403551a588be468e1db83daa343156c2c1519f897613928c8d1910fea45ce3749172a33b10d4884519b853246660aa8384a32f1e7c3e185c10d9e134a8cac79f09a5464e25d84e8a27b019489e51918dbe1e528c7c203066546360328155030d462e1ec84e8a3131fbc3e6865ca30f03f48c2c6f70a29460e37b834689cf12e427351818f3645fe3e9865ea2fb1b6c2e983b907b545ee25c84e4a2f30804198517782aa45d621a8554a2e718cc37e517187b217628b7c6f701fa0d1a8b6c203065945ae14c8384a2d313548b3c7a5100d459633c865ca2c716b4335516182aa0e028afc39106f1457621a854ea2b71d0c40351598f7216028abc3c909c5455637b80fd0a5e143a8a9c1550aa145462d88016a29f156c2a1514d8966452e3d591498f4213528a3c2e5074145160fe832ca28716c42d78016a2831f343f7513f8a36135426980c1079244f60c4846d034e12442c4513b8976153a84fc307213d44e60de81b5011944de0678174a26b0dec899c7610e7544c614c866ca25f16b42ea512d8fde0c7c3b0837aa103420437e512b85320dfa894c31f06f5449e0ea82a2a24b039419951238fee1f5a890c041007e447e0d68172a23b168c32f511b896615123a8c4410ea211122c9c0ab0b2539168818e44a23316cc33551178ae24456260854ea227066c05c815ca22315247ca510f8b661a6a886c2df062543ce05290f2a20f0414883813d09e2153a885c6dd1fbe005c2d7820aa21313042b3854ea20f041427b813ca20b0cbc106510382ba058405e854ea2030ab40e7828ca16b16ec85a46058bfe181436e50ff8b7a1b7287ec3c1077e1b7287dcfd707b543e623e83f0a1ef12e427150f5832e0e82879c26d007143c624583f0a1df00a40d0808ca1db068c08250eb85c21ad418b50e98d6e3572873c5ad0ba5419608f90648e5b0b5c39650e5811612a22c9c593038d438e1c283a09fb706947ed50e1865a03ba86fc69d0d3643762d986708e8f1a2404641b1814a00da02cc1b100b21c8c3a350db9fae0f7a86cc79708a1435e24690c69fb70bb47ed50d58b661842869c31f06e943462e786dca19f11f425450cd8ec21fba865c3b507b543267ef8206a18f0bb434e50c581b2430e0f98016a1833fe410240578e4e015a85fcfdf041542f62458fc0a177068484dc0b302090c0e3c086fe851b0b3c181828c9fdf0bb41d04feb9fc2171a40ac011065e082a408d0110a7d203e04d8038901b0284230806a8e6f0ed41ef40f380621cdc079475385da0e8a3a4c1ef0e921d4a405c8070f7a1602404c0ab0951201624a880188a21fe63cc88068fe31bdc1a24721807e1c82011c02310011436286850e8fdb185c7f747e9807e426a3efc4151fd500c600f80308b8b1b842e245c78dc2171a0a3c041028d016e01f805a851b010c14641498082052202bc03f00ad0fa601283e8842b008c10a421180460842109c0230425109e022842680b300fc02c405d807e01723ecc49708a10cae372832a89b31b8c26c44d78dc6135a26ac6e309a910a6022842889a71b8c26945c98dc217222e0c6e10b81170e37085c2806b00a401a47cf8ff21fb23e2c7f90f9d1efe3fc87c48f2b2024402478390121e523acc8090eb11cf6404873c896f1fc425b47498fe2) (ReplayFast.packedGroup 6 0x6560ca809d20c94c56242854b0ae94c4e2dc84330cd54c460d083a28d2f074c11846958d2a022c34b530f85320b1a8e8c5a123a619ec8e8530d857e41a2985c0410162063c3874845908a146c42753098966134a90ac79f0f7216228f9c7f50966465202cc01b00b1362e8f985888eab0a2c3aa921482d305bc0b48d8aa60f14cc0e05305810a01cc23084a90e1612aa981d303081610447b353039e8a105c7a453018dee0d2a02cc16f00b14bfe2e992fd8db613a297dc53519db12e42744ceb99d233b41f98ceaa5f300b401392f91a8a354c2048d58a5f34bac6a683f31ac94bde016802b0de61842666c3f319994bae1fe92eaa5eb47e435252f3850a3e32978c02d00521b6c36b8514a5df19ec1c9920e8f1b1e3420d5225880210346a2474d8e9a3d1c20c8f488e9b103c2088f6c8e4b0fe420284031eb10f9e20183ff080a3dea168c6f7244908466ac83f51a99073616881cd05661c8402d83e70e4a1d341084cb59aba113465a4e6f9cde0ffc7384e819d020ffc73d52eda5da105420b8f6ca5db3d9420c8f66a5d70fdc6a452e98b561752689c6db0dae144211ac2351a251e363c687fca5cf16ac2ec46138b421702307c6130dae183a972c54f02bd462e25c918aa5c7190437992cea5c31ba438152df886a19aa96ec06508d94b6e0408073020e072472a52d9a046136272ac029004e3952956c13b0272037c0e5510f805a00a425c85109f07184488786129983043c6604e55822a39540898e5b821632e272ac029022a009c699ccc1021232ea08ac119022a04346e44ce58bc617947c14235846a34ca671c02b004e338c72d8cf299c700ac0138e5519ca08ec6714e55848e096472a4829a55a20a296bd02509a54b5601592d380520d22968d2d106d20d7c44152d190660d7441652cf805a00ac966c5ab0c214b2e9469158a5930e0415452c79fca0fc2932c04d009619d432b92651236245c730c5b30ce5396e730823f1cb526464d0836113214276174909ca58b01e403b869ea587117c960c3b7087915262a4839ea57f130c1e286dca57b0edc00b421585aa085295dc42d222d4ae61b4835f156927ae1b689eaa56f06140c480b5073d198e2438663078a10fa95ac4c10d9a1b242a8854f027e107c1bb89030cb14ace09f841f0aa54ac63cd87d30cb14abe3e987ac905320a441f80cf10654ab695688570192219a956c0c7018a231a955c02b0456003404652a9937201544c952a793ce186c4f252a58a821e9c0b952a38dd61bf2950c4b9253f1bdc36e529d897a0f7294dc3cf2533168c2e0529781fa1bdc94ac4c10a9e46d428a5293879a18cc2e05291832e47c2947c55b251e1b3c365865920a61c0a947c55b23b249d2946c5190c5e0f3c8cb44cf8d9e133c2e3528b80d60612944c43508d54a1e30e85a10b821144942c7990f91468e8d185d2a50716b4149866ca503015493fc79b0f2e116293ec6f70a1549ee2178468a4f311b42cb84e2a4ef037419852758ab614fa3fcc7f90fb149ce33b85a50cb149c603282c8a4df14cc8cf50dd809a012c86e526d81820cca935c7bf0fc949a6023804b0595499e023804b04060b2a932c04d00961a04337891aa4c701340238468a49b1b8c9265261892a1a9292fc5a10dc21faa6bec04d0092154a6bcd25f1afa11246bc525f8896113470c525d80fe01c435784aca4b7125c405525985e20aea92bd1f30b0549567cb8704a48701340258de5008e003c92152538d9e0ccc06084d68dab1b54928c7a509a5493e2ac906ea49b0c841ca921ea49719d438252498f2a491e3fa92458dd21bf2921c3df08d51d9e3e38766a48307fc16252398182061a919c52d22f5225e91988950c36225a919c6290c6a25c274dc6ff0e8a05d2718c2b1055a36b26cdcd9b055e3a6a6edc04d008e12842344d6f8b46170a47cc04b11f235bc0b5816d1bb535be47c8047009635bc0b48d909b9f185c2ea4dcd8a3a372e25984d491e3013402488f09ae3168c1428c93884a197a478c4bb0aa900c600c8030825335c4094923311e201ec03e839b1926242a2f6c5ed0db9324e43f8321009a0124649877906ee0514857895a9927207c6e5895b028a324a6e5c04d009213042ab85592055324e0248c930dfd35c61c888f099ab1e6c38b86a492071f4c3ba47e78fce1e6a47dc79b0f8e170247cc047009601246c08e2f02de373247ac7d30cb5217e2d586dc9043450432d471da0da1c121c7c1fd05950e366b88dce825348cc478800b00f6041403e89030a62049c47c839b02520d5c024885f11f605140d68e30825323e4005807b020a240c0938129024614bc29884f7246623c4083804d008e00f402492392482217c41088f5028a06b41c6838f1b9635fc7198e3719aa0dac066847501221c72920c39511e1390e259855b1f6123e672788f89207393c48188f89ae335c46ef816d1b25240e03d890322f648cc478807d00920e6c1ab885f11ea05141c8851f1c85373e6e78e30920701ec03e83a51205391625684689207393c722890311f30d5c47c4903a46623c41ab807f00fa0134025804910be23ec0a2870b21be240c3378391120219e47244e45801601ec08280c11c9e48cc4788e4501c60d5c42f88f511f20514259851b09aa1e74808923f8ab61502727c04d009242ba722c577009a002c03d923311e2))) (q (ReplayFast.packedGroup 6 0xd8463748758c4e31a2435c86b272221bc2169065222621d489a84aca74706b46c5513588b61ae489a85d2a72321bc216906510ea116c248813f04f6107c25686b91c624e446ec93a18dca4e5c6eb939f86c2310a9cbc36118994e4620f86e30a324e449cb937da6fa0b4a9c8c6e32722375c5a58a45035a0e442c483790ec21eda9c8cb8927224e763198b96a6df1bfc3cd87790fa64dba437c87508b610b4218804d10de4e6c03984ad0d724bc42e952db8052009c96d8833826620ca9cdc29502b6005a49bd123254521be14a815b086209ec026841f10de24dc00b50d19bae1e6c8dd8c4090df0a540ad8875085a10c402690d110de12b49ccc073002d4e5e6eb9395a6fa11ba49dc51723ed21be3718491027e10b413d804d083e129449d851926fa21ba868c29502b610c413d804d083e434400b5393879e47f29c8ca49171206b41e78e76a1a31b8c9bf4ad786ba2b5a43ac87508da153421883df21a21b5c386905ba0b64e34904938f8d7617529c6c2cd0ba21b0282dc6b505ce416c166538b8fea1bf252bc35914ad297e3738b95172e18e437e87f50ee21bdc52f50d1a4360aa416d90d105994e268968c00a70f1bfc3cd87790fa60d0c9b78a5e90eb10c4026815b06fa0a5443a8017005200ac4638343069a23ca43ac29502b610c40268bf1002e01cc7188029004e146409a81330a6921be4378dd710e924de463893d126e20a63728dd6826b00a40138135105237d29c2c62f2535405e0679383202e13629c1c1ad02e14e0624d91a8a6ff23546eb88daa6fb033c9bb537b949a4de61ab8a3aa6ef06b42c4873d02e149ce90d90fe9bbf076417182a89bbb033c0d68ddd074e377a908c0cf035a37a2832c07700ea0aa4008815c9d37418c5f9cc4d06a22eea5f8c0b501d92f8e5cb8a5b86ae2d02441cb4306ae2e62435c54d027e10b4218827b009a107c02782c108be11740318df9110621ac49d91131d3617642cf86d70b564194171834b24221b945f98a5b17e22f8a52dc6e514b52fc689b87410e761f4c3b0866122521a045f84bf397e630da908cb4917022dfc59d868120e6240c3304e9b9cea1b945f186e51ce2296e8968a5a9ceb2df44a08b8097c744b45f14bf394f63a6c5f9493b85220564046486b919e21ac738893291070b0402788831276444c73a85d9226b1b5c2d592949ea30d845374e75827e09ec20f8dd90dca3d446eb8a691cea2f92831c6e50fde44b43e6916517d13d465f38a6b1ceb0c7c89a911e9bf30b94908819d000a02326eccb6716d625063708dd6927704fc13d804d083e056c14a815901da005c49e8867118e1b946eb89370bb617642d5893b038e376488f89410e821f4c93948838582220c2ec86d70b5639d488992949beb37a46fa857d1bf139d62ed85d903ba01340ad815901da005c0e3870d1bb300a4013864702664b424e2c9d906ae271252fcb4d20e62d02441c04f11061b8c09f827b083e3764738912d14be375c52e4dd98dc604fc13d804d083e0a440ac808d1cea39c44378dd78b4646026e4d123248911be1b08a8485a70d845464021819e06b46f38deb1b9237746ec8dd71bbe11bc01082d30132418a74dc0cf063e44d40ba4e7590ea39c637180cf1d35220e2a6813f04f6107c441815b26e937de28b8df70af215fc73a84d11bd537de6fb8f510af639c29bac6e326e71fbc3b087cd26e24dbe32f86d10b460dec5a54883857e013c441870d0dc604fc13d804d083e1b0430b936f002e486c14a86e70a321fbc3ca87610f9a1fd49b886fd0cbe168c5c65371a2be2d329b7c85726db06b49a3536b967a186c59f536991d24d9e1ab88bc91070afc1608e3105ce013434d869f0d5a220c00b86f32435338e1b58ab09107009c015885704e606b46718882a6cb2e5c558835916814d8e5cc8b9725db45048b24df789a237dc2bd8de6a3a3146c28e89d89c63064c0e3481581662052049c61923a1016604980589b3738c46cd5287879a4a1a168c52f05a14bae24892ec8e9b101497547258e4a1d32947c679251d4ae61b692b8a41b0b7c9065315833e4c52986c09f261942760d0909ca6c318648e951f585d647d29afc1a50ea5164e0cc85928fd302443f44549833e1522888c19f2221401e33290069f4f0b8c7d3535da69601aa9adc64507e14d66220843f09764d5e1db84e8a6ab0f7427153538546022c21f53518d9e15129a7c1550aa54d36020804322514d2e03b80790546005421f5349891a0b9c04653478dfe1d140b953458dca1e6a9a1c1eb05714d060aa931ea67f40442a2533d9f3e0ada99dd27d20ad4ce616e822ea66f004410453358166004c8bd83dea093074c1164e3584ba41226cbc48d197b06942ba421583a208524e3c36d06c2271a65cc3d123f905a60b48d971c69042608a8ccf021232f2087c115021e045c65c5333815a02a42ce53318c5e188c31c8c7ca65f1bdc24486dd21fa0fc43018504a5db0ffc98147ed8dea16ac30543e787ce1fb23efc3e71aca1f7c6b443e787ce4bb2996c36b159d141637b850506914cae31e863915dd4ca662483d118414c9e2e49325a4d61a9a2a4c0bd0a914c8e04d8068a6430754103531f8976154298ec19f23814c6e36e8fd7263316dc00b50438dd2410c38153178a3642021d2c3850749400e0ec9002a0cb486c36e86690551) (q (ReplayFast.packedGroup 6 0x826eed19518e9161e22283b70b0d00864358445076e0f140108bf38ba629562ec82c126f90086435802114aa0b045f98445076e00246ccd4131bcd2fce16093ff088a004c07683b700120a4413d804d083e504c046846d1d361b945f98dd7226a107c13d86e51bae111400980ed1bba29a461581ad0ab6366471b816d1bd5377620f827b0dca375c0268291088a002404683b71fe637741cc86b91bc24f445424de1835a033c6f68de307ee37825f9d39107020e645f982d3035a033c1b08deb232b156c6324e9b888a4ffc1db9195083e09ec9db93ff1d364edc0268291088a002404683c50786107ca0a839926f61b728cacb6b16ee29245c08b89172e12cc0d6851b08da12442c487b9079e4652a09c4a508d92956435844500420024166806314aa379e948838094ab107c4358ff3088a00241e183c5076e004c0768021059a1174026829100c60234385827b282a0e64a0d86e514aa375c89a9413273d29569c893971bce2954546541b84f64edca0d86dd1d364edc9bdd41d26f5507e8079274a83b09ec0d68dd70de62dcc8518b870ab61a04744541b96d62ddc5248b811bee50662ad9417835a495aa0ac29505224b22a04cb7714922e04a048b40a82711bc6f3c0cf035a378c6f083f31bcd4e561ae836115e937766ee846e98a72e341b58aac94570dac515402190d611141db80210b0f0afc35f846c86b329345158359147500864358445027e0edc1e2802118a6161ca0886e527fe11141db827b083e375c2368491273e4e546288c6f14ee446c259851f019e452a9cac5192729161e629813f0b0d50462e9937d8d7211b22c3d3ff088a0edc20f846d09224df46178a6b186e31340d6855b229e14942c3940da0221eda9bed3910a324df2629d3ff088a004c0af819306fa04fc1db83c5078609ec20f8c5308da5034a07c6b90ba550369db86dd0d72502c5208a43149a29142ad86331eb60f3c51f540b9bae1bdc5b98b7d167a50262ad81ad072639aaa00c36b1555314e9ff8445076e107c5b58b7714922e0488d87a90f72314a9ffc4a10ea1314e0d6846d09223f52010c86b088a004c0af81930336062c1be813f01da0edc1e283c304f6107c155804f058211742ec93f10e1600842fdc6e51bae314c6198a690bf630aa629cc53226e11ba629c73b2022446c3d3c36118b9008636e8021185e29ac61b85fba23e1e9c8a740218d42314c36082d3004217ec37b8f8a98a71bcc8514021a26e008439d8c532022446a9fec7a7226d4fc613d870b219b4edc866517f8b4645fc3d650cda54a37646eb8b73148a43345be52a596d62ddc5248b81219b12cc0d6855b25493a6e6eb8b7c90d70134218842d10d601949f89201280204fc0a9814f219a4ffc9fc8ddf00ca09ec026841f27fa0b3416d90a12272128c99991d508da145c07580c10792048c1d083430dca46b474d54078dca375c5fe54038a361362866c04d086210b403292012802053c2a68153027e4fc49ff93fb27f2019413d804d083e0b3416d90a1055244e49db84a3266607748ea846d0a2e03041e4921b0dce0f7c86685d50c2e500c26c9405a5da2db2a01c79d0f4a3e5c3fe86fd17322d4433c83910e0950060c381850aa21324a0093fb059950069fc80a9214206cc07553ffa7e21c32671cce3172d4ff602693faa19b2dac37190cd26e14fee0ea93d8a7f3001c04182a8a7ef0d849f9c34d120d0c0e18183aea7e301942168431009a48049f8920100ca061c0c28551016e4fca9fac08703914fce9ec80eb03664faa9f8c153029e4fac9ec53ef86c22ff29f6c4af0b114fae00381d5213e0b32435c86b23854ee69dc8660a7d30e441ba53e78e1630da9f2c361180519862d286810cc14f8e1c88bfca7c307542ec53df8b4618b46e4865ea79b375c9e69188a0b7117c82d53dd87921244236521d872248729edc7a50ffa49129ecc2a90106005a90ec31f24394f5e5ca8b890f2a18b49c553998aa2132436c939907014f1e37293c6a7ab375c9768c82a7330a541489398a7a70d345e953cf869a2f6a9ccc42d009a10c49cc90ef279e005a9e8c35714a529561ab8a54a79f00ac040834907454f3633c8b8aa7931f4c72ac81b0e0920ce0768017004e39544195389971a4dd61ab8b3c90d709ec20f813f10d61c2c9de93750dca4e24976813f27914f2e1b08c4ea79309ec1b086e5225a300a9c4c3610dca09ec9c453c18c860c629dac6e506c24e229bad3b7083e09ec9ba93b125da09ec5cc93b506d63e429d8d3b1172e07fc67153bda77a0a540ad870b0862013420f93c1002d4f1e6eb92ed278b0d8464153c38c5a49229e0c6e504f64efc976836113194efe1b08986a77b1c2c14a815b086209ec026841f002e238646d88e911c21b7c97653bb8dca44b45f353b98f9e1f5a9dbc6df0dc62dba9dacb99169e0e4437483790ef2207c3828681172216ac2ea864327670dac55953b1969a2dac9b88b9507221dcc3bc87f7103e4eac5c785ab0baa185c5cb93af8a3e49129d5c67b241d4dd69ba8dd89693064c046486b827e10b4026886b274e444c8328ddf1bf24eac5a453ad85e20b329d5c361069a0d0c5e553a98dca4bb25a4c41f04f62d245b28b810dc61bfc8c087790da20dea9d3c431009a4e6c46793a586c225aa8ddcdd70f3646ec636539186c231d2414c829226b) (ReplayFast.packedGroup 6 0x4f9a7c4ce9b04f60b4c20f9077169f051488d901522512d1e24382e72795292e010886b04f6107c5258b4716c628fc5b5814516972d2c36286c70cbe4abc2a24b4b8fde46048089350949721ac0108b4b14aa516c6ef8ff304f6107c371936314964ec45bc8b4f28ba16ac32185d903aa0aa417386150dea4bb47c453b18dc6292c5a68b77028a4ec2a2ec4b30dc60f24a2e945f1499517625986e328ba517e38987a10a3e134aa2ec6e316a2051482dcfad22352956a2d905b011611141e283b714a9416e154801503ba075422285d9093e416a6e4cdc916f5516e9b882a901161114a2cc3c5076e174a6e4c6170c822dd428f8dc90cc12d3e37192ed17222d3c33081450fb61ebc88d4b79a5da2de29b8c1dd03aa17525a5cddf04f6107c6ec86e326e2375c5a58b73148a051488d87ad0f621f4c3bc866106f241cc5c38389167a50a637a8344a6e32d345bb8a49285205143d8877926e150a65a68b771492051488d53cb855200542224c5b96c650a45b548e18c724912010c02104f6107c47086e518b64f2c1b09457a5da313262dc8e1004221ac62d8e5586c23952a2ac0fd0a253e4631092a29cab1b941488a81052a3fcc13d841f1caa4bb46328a8d0966033c7c884d50f3a3e5c808911b027e514c9d58c850b561bcc30586432729514e1c492c89f23145c7c88c850b56148451386f30a26182c30a80fd0c8608a27c8c517019e12cc377867b272a07fc7c8813f25920e2438288170f3e135c1e485d9289f1b6c36b850a9f23446c3d887af0e8a20740b883a9275539567f9841f1912319c72a8c8706ba0d3457b945317b9395637786810cc23e443e983891ca93e4633087db0f5e510c88d48e1804209ec20f93b711c250145b54a4b94964bb452448e1883e09ec010886b18b64edc9b1829115023fcc47092ed1f214b9e31c86fc9f2309ec5bc8b438966147c1b583571f222d0ca2787f50f3e1f54269866107924b9c5c8544fa48a185c3f690351721506e1e485d291c3107c13d93b726c623841488a811fe62e545bb941b0dae147ca27838928a20dac1ab8b8f15622d04a29c6430fd9513e1c0836b027e2ac488d81ff0f5617543fb86172489506e14a82911fe60134a0d944f07120dac5589451171e16ac321860aa8a319ec3109044a89f0d5c5a092c9068e512e0cd80b902bd50ae1c98b40a83729c426184c5002d4f7e36984d4a7af1b4419584d703c24f561e485d8a45b0d5c59f51bb86ae2cea62dc02110d63fcc13d841f18b645268a493a9276e4f328a6c62d0d4d45269e393b7288d316e62d939706c21b946408c65151a434625980cf0e261e84639c3cf09ad316e9db8dd9172e1ba49eb85170a460d5c28989d501fa2d02540c4870d3529c628b850a866f0cdc3728a8121a21b948dd8c5b18e6452428d928f27be29c28a4d28f14e931ce37280cf27aa4604389851b0d9e452262dd44b0dca033c9ea8dd70a36453462d4a818dca2a046258c37189a30bc61f862d0fde4924808851724ea0d442588a8ba4fa2eea540c6e5150231d46358c730c5a492428b8523142a0d4428980fd17912a06545922d14e62a34a0d8a80a45b1b94067914b0a3648b49e18c58a29750e46324a8b98c62a2c6448b83a02e12cc28d914a866f4edca27942b28a22df45c28b8316e2168c8b286790dd24f7c25987d70fa61f3c28b85231036273c3828513066e03f459d5451a8a2514c28d93df251e2dcaa29d28f16f551465bc8b8b22ff45fc80b544f972e2e245ca8b7717022daca0dc6e90a3618b4a0d544d8dca375c237544b8dca375c5415449827e4e0aa23cdd71715511695f8444a88704fc1c05441835a05daa1fd15b02ed50f63d284d6a877168430c88faa29b453480b54399f5a405aa1bc13f286b0e241c05433a02e12cc3d587a10a321352a18c7e30d4950be2d29180a85b1bbc33d8702a8572d8ca14cb6d251e2d92a13d017255e19829d6c1e12759507ea0f8c4aa84b02b418c542387320d1aa10c3cf1fc5507e33d8c4495172a2c0678c4aa83b19e43408c46804321ac1ac8020a8371bf4259941ea02f12cc93a500f896649d428d8de3a01e49126f0c0170b0f131436e4359890e10ac24f808900f202143858587057e11b415e82911fe609ec20f8de106b21b947408de30d7617542cf91808fbf145428580f70a690f9e1f387de9bc71b941e48dd7273e44d46f1813f0172405ca0ac5170a25405e80b8a711ed712cc7b5911a9d030c349ca4359838e0afc236830d057a0a4413d83590d76175436d86d705223a021acd19507923764a0993b707023e5405c90cd0a2a502c1ac541396ee2e045cb84b30a363de693a8f6ba026134a6f0c295009a005a2c3c29505223fcc026841f0d821c2c0e3858708da0b0400b8de10bb21b6c36b8e809eaf3d5c7b583f31ef14f4629290429d034654740537b95564a961b58b849d030e0405c85149bdb2ddc5248b810ab606b47408cf09bc3013c30b82950522378432285bd1bda378a8cac3a3219b131408091849bdb09ec09f837d1f2a1b746f685fb272e0b4c89b873b2022446c74dc36118c937b69db8dd9254a502c5218a4d148a14645238deba06a379e1e791970fe937861488de11bc70e041d18de3016e02cc8c24de38202131405f4de1809e09ec09f90cd0bf64e522c3c45f271a0f7a010c86b0b0e)))) (q (q (ReplayFast.packedGroup 6 0x7742ec418b94be12ec2a893f7031604fc13d841f278e4ed26fcc03704ed297e0c5804d085a12ec2a893f720ca37e409f843104f6107c52f8e7507b2138c27485331ca139d64c293729ccb145c8ab4a5fa226377c09f827b009a107c52f93d9016a13a41ec8985270d297e13d81dd03aa486c8b88e7514be395e9e689410dbe2e3252fcb970a4a297a728c0b501cd261636f86e11719062e25d855127ee444c026842d20ca37e49fc8ddf027e10c413d841f031600440ab80b50552428427482e708b60f6422f86c10e160b3471893371f9a19141a1813324e64dbc37281cd1bae1dde1b093d2839b0d849f7418b897615449fb804d085a41946fc8ddf027e10c413d841f088e05749ec818b032607740ea921b22e23fa4385936f0dca07346eb913506c21b946eb9407150a0e4489481ad1ca21ddc3a18329270507369c8836118022a344c28c81225206b41c887770ee2399472b8e510e861dfc0f481ed223e07341d7536f883e516c4a08b8d0dbe4dba0e6c0950399516e5cb86f714b54fde218804d06fa4fdc9cd54478a4a49229fbc02b00520d0c9b4d3f726d14efe9df88da8eeb2e645ca86df288d059607d8512804321ac010877502ca515e03293cb284e0e7c0c38185216603aa9ebc6e30e2646043b287a10b3e4f5aa13c01100260aa49ffc08b08894f2e043808927954f6e17293a9833a0e826e4c7a922b12a9e1ae8af69467004c075416590d61dd4010816514660d845a387a70dca09ec20f93db189928ce13d841f1bb2516c3238b6f06cb0dac553416590d600843ba836506c22d1c0b287a7a8b6019454386b90d764e320b2c41f04f61c2c0b286e306ca1e9c6eb913f18dd1e9e13d841f0f4e516c3208bef18c20e44330890321a51e9e13d93a886cb0194385816504f6107c519836514aa1e9c5be945b0c8e50021b2c6e304f6107c1b28dc928b528ce385816504f6107c5bd87a7171a516c3208b85284e2e4a3d3c6e31bad05960b2836118ca09ec20f8c0118ea0e4480b901521a50596032841f0f4e2e5c9ff8a33011602240b2541380220e7a3bac02110d6292c86883610ee95016a09877497db0d5c5e8477594961b9413d841f0eea515c6274775a80a292c14a8291151609ec20f870d0eea51745f6916506be28a2a2ec6e525da319a9bfc6e526fd41de24d9076a8ab1b4c2a25405a80a504e1b08a4a8eeb019402681bb23aa1dd40698597002e0edc96e4775809a06143ba859c9517002454554059496319462686e500ca107c9f38c750fde404488d813f030a06ec9f7c35f144d4f9e3729438a7cb130c00b53bb8a320f3c26c84d30652133a868c86b0042292c14a829104f62a0c86893b1a7620d84372841f27764f6e6eb8c42a777107c5f6911d083e44fc9dcc70b18dd44fe259855b202e1eac3d487a10f72146489f53b1852a2a0c13d836127531b9420f937f9bae3172868c86b0042292c868939722ff3fcc385917ea6a304fc88d517f80ca107c8bf8a55272145fe259841f18ea156c93a87ab0f5e1ea43d0881d0f72471c5ed913d227f160c26a81a70182475289ec5170a3a515451350d19d36292a3bac47b09461dd283bc2ff0d513e263e687e097db12cc032804d083e1f5c3ed87a10f5e446c09f81870182135c1e492dd08f61114004801317d9311e37883930e0928ce519818498832dbc5fdc357166d2fe61ab8b3897db061c0c280eb01562f9e0d9808c96f31c2c5b24b43971a45fc5c24ad78442183a540c1b901d5292e14a82911fe609ec20f8a4b15062a0456b93b726c62de4a0292ed16852d3e36486fc95af0194026841f16ee236c5b58b9509661b8c3d3936315ae4b7424e84a30b3602340a6818495af0f2428f863927b6134a541c0650e162a1c1ea8a83151702142224a8780ca4b749be847b0ba60f1422247a796ee1e9c5b54a83809a0f54222801700f202240a88187030a034c0e44a6d8fea1ff43cf87bd227d292e032827b083e376437183651496375c9e68b8d14aa29863858b7c94af0db44e84a558966405c3d587a90f421ee489f4a4b883e09ec371836509664dfc1488065009a1c4c3f787a12022446c80b813f1702061c0c280c12272135c23d83c925b928ce0dd8a2f86da27523d3cb971702504c28d901717060f243d480c10f7244f23bac14d01190d965bb8dd716e500864358021168e377c7f9827b083e292c37283650f4e28bc52a945b0eea4bb43728a6d14c212cc18f93b1150e16ac3218615151e28cc37a8a568eeb1b94976861727ca051489487730eea1ddc3fb87d30f5e446c2a28c4f096249143308517188e2976379850a94ab1b946eb92ed18822a0c5a78bfa945f09ec20f93a906c2319a3d3c86b0042292c3d382d306ca1b947f9827b083e28bca2d861720ee051489487730eee1fdc3d7911b0a8a312c25886cb28ae1bf41a88517151528be517814522521ddc3d7911b277528be3728be721a22fe23d3c86b0042292c13d8bed0dca48721b2c6e5168e377c7f9827b083e29547c48dd70f4e0d945f28a69028a44a43ba87d30cc230f4307864515ad0d9652a8f89083e09ec3728dd70f4e2d1c6ef8ff309664d4452e831f276229fc3078645145e0d9454253b18b4a1bbc9dc5351883e09ec3728dd7169e4fba11bc2370bd13e2613d841f1d363e245f38a6b028a44a43bb87af229e) (q (ReplayFast.packedGroup 6 0x5641ac8bf10e16072c041893b026a0dfc29a83a325c64a5a1acd09f002e07e4163403f80420e140ac815b027e10b4218804d0e160d64372846f007e24cc61b8c331876427c00b82c703e2078456a86350e7d00fe3729397007e219c3d381ad009e4d1a01fc6e5009a427c01f82c70592078422e837f05da1b0430b873f273d11be010838502b215342378029005a020c1bf918507451e9e00382c905960c34104477588ba1afc164446f809a0084216838502b21c2c1ac815b027e10c484f803f002e0b1c16481f103c2013c22e837f05da1b0430b93951ce21b94237873f8b4617ee7f085c286b34edc010838502b204fc216804d06b22d9451f88c7213e1bfc1648745009e447a1acc04d004210c4216838506b24edc0ac815b0bf62df44678b850b46427c00b879b058e07c43e381e1155618d42e145fb80420e140ad8431009a17ec0038029039620ca2fdc021009a10b41c2815b02b20dfc9db813f213e00fc164807705da03b4027845f08ba38c43608df70c2e456c88f924914990d665c08b9716d62e2452486e90a362e5c46d813f02b6056484f82c70592013c88f80170e7e07c43fb91c515610cde2d192b0807f427c8f2808c80430cdc4358021007e515c19b886b0042501401fc03f168e1e9a01fc2951505008643583370042515c010886b280a0cda010c86b066e01940108041007e0d645a393cb284e451c1cf8d831b1e1c046c6435990d60cdc010827b0522292c9d8895322fe24fa19bc021066e0d64020827b083e17ec38588230ee917ee13d85fa9047216441190628bf701042fd86e510b2208c896890e90b31b94020912d10c1208e020803f1ce117ee46485fb0dc6456a2fdc859224223421acc041007e237443b893f123244dc899934c866f17ec19b83590042010413d841f104621bc5a5893090df0cdc1ac870b083e09ec01088231caa1dd69db87749047010401f895311ba21dc49f93fd223517ee010827b083e208c8a485fb11b9208e385833686b34ef49cc43378042208c7f9833706b2116c23d845d088a0f142ec85d3217221bc020803f1b0a361c1fc8cac90df116c22e847b088a0f142e9937d104a12b21acc3590e191dd697688e286b30cdc4118359088a0f141db87748bf70d844c443378bf6208c7f9827b083e0cda2fdc8230042010401f827b083e4fc42fd896512a621dc49f8989019e2e0a412c07520c9208e14a804d08624e640ad8823104a0b0422f85d925e2005a412c8252731208e9cc815b08620a54010827b009a107c4118016904b21bc9d3482390462504412533b88b611ec27184bd0976111289ad33b0a25062e385818a9ceb11ec25644af8c7e189c575418b8316073489a942727962a2c7f9827b083e12e42979357038a077414783a124364a8427e84af1cea25043bb4e81835a06a45084e75928239d2257c18b039a2a2ca1391350a5e12e49ab80e719da117c0ea8e81095d4f4e37986149d033a0416653cd86c22f8a93cc03907cd44d60c581cd284e2a2c7f984b922f6142c28984e3226a039c379812108b6117c0ea92790c920f9a93cc2cd0d760f9a0e6c18b15160a540e68065278e4e1c96e847b088a0f1493c85d90ba62a0c0ff864f0de64afa93cc18b039a2a2c14a8065278e4e1c0268f9324f2366438653c7809a3e4c27184e5076e4ed606d80169b33019414a804d15163e4c1488ff3226a4e1c96e847b094a02340a68d9903094e1e02683b709c2005c0a88186a6e71b7c8c087130b3e1b243fb85d30c2e1bf272bc295009a2a2c7c983d909c60a4472b41cd852a01340c58a8b1f2607329b7c44508f611b29abc04d002e039c9ab5135809a138c28983b7266a005a0e6c18b05220a540e68e5722694d8e1af8a1ea4e7035c85351359516013427183b7226a005a72bca8b1fe614bc89a8e56a42f035c00b4e5781ce395a89acff3002643342228381225302241d14e57809a13a41db8017017e4334988838094e72a346328c75035a514c2ad85830f721edc3d48f9724ea1b2c383499d835a2672257cb97170229245bb8b890dd2156c0d685250c66160c25786fc839b0a540c58a8b009a3e4c0c582951516013453990a9039a0f6427480b502be005c073807501120f1429984ad0eeb1764160846c839b062c3ba8a7304f6107c0e693c71cad42a602684e309ca0edc8544775832644a40af8599016a13920e6ca7303163fcc13d841f0e1a1dd489a8533039944d6271845b0b391dd63ba898526c62e2431792490a2e0d5c93e8b4094e7062c1be8295151609ec3858bf314e644a60c981c720cb057c03c8fcd80261112539c70b027e2a2c7f9804d083e29cc4a09065016a057c00b819b076e138c28b8fcca0cb107c4a0813f15163fcc02684e509d2145c1db801701723f3673a913508de0d8462e914f0ab606b490b4e75930a2914a05851497e70a5402683d909d202d400b83c517e529ce3858a7309c613a405a8e518a5e039a539c13f1516013420f83b7002e02d405c84e50a2e39449c88a731bc70d846404a7394e606b41b08c65229e156c90b4a7394e62a348a786331bc539468c1940894bf057c04484448317013425d8431085a15449fb93f9031601940a9814f27b2075414793eb059a023405480ad23aa4b7427093330e19062e25d855127ee10c4026818b07b213a405a93d927f6) (ReplayFast.packedGroup 6 0x1b8c3858b570a3646f2580c6e316b22c0402a86ff0e8a1c2c1c28b7d1adb04fc88f4b478dc62d1c9f84c0988e24d4c9a38d6d18124fe49cb83610dca400c13d8965083e4d2a9fcc47126a64d1c13d841f16a62dac5b385a3223a1f5c5b78dd98f7e4a4a604cd6d08e24d4c9a3827b1bb21b949fc86e5200609ec4b2841f1811376620f847104f64d4c9a38d6d1bb14fe658e8c0d27f230fa604c94118122c6402a942f23121bfc4038c3d0cea1d743cc860f0572115c32281e515994ee63df8cb89adb11c49a9934726ba400c13d8965083e35b49dc86e326962a346128c8102aa061c1e885510182201c258943ca697375c8c09189150a167c2d2867502aa4d2c63e53b99ada11c49a99347200609ec1b08965083e4ee49f6d20114914ee637191892302375c33a859f148a2fc40aa934b8c2a1b642a84d6d88e24fb49a9816701da1b8c9a3827b083e254c6b68b2f184a4fe46404d6d9ada09ec20f86e31bae4ee26b6c1ad0aee107c13d86e31bae033c0b3935d2696470c7188d6d1656015460f53f983d64fde02a8f9f05714fb62389353268e0d8420f896504f62d1c37193f10dc64fb29f8cdd714c14d4e008801326a52d1e1b086e3168e4fb65828b8916ba4fae1e893d980aa201c3cc8456a68f4d1c9ccc015078a0edc2ec85d30c8e08129a3c43f1fca07740ea8bfa968f0d8428d86e3168d3d465828b5d00aa4d1a5fdc3db0bb1292e014851492774e641d148e39232238c5b7491986c22fea238c919127611c45258b799ea228fa525c47114962de437283610dfe4a1c3858c3aa7af124422a4b79a76e1bfc9438b788ecf1d9c195513da27a0caa9dec36111b54ec61a68bcaa5b749f49cf44718e164b6c5258471269a4e9e9bd93a186c223729cfc86126af0e8c1bf52db9496246449d857708e24b6c9ab539980ee0c1c9b5c06905914d5e9a69357106629329abd34d06c228aa96dca4b25b54d3618681ff058d4b6e37192b18dfe4a1e3a28781035a0e141bf813f0712447c1d7804f05e20b2224cc7432706031c8c389c888e3292c48c841f08e2126490acc7506c22e0289ec6d309ad1266371913d18de126460d513d86c21b8c5be849916ad11c6371891912ca24ec20f8471242a32045cb8c25151a033c1e888070fde1e643d28f9708a2136489e8579238e2f6a90ac51b0dc60d848e2cb89237b18cc92444718dc6292c48c893b083e11c48de8a85093229928dec6e3035a46f437f80cf0f021d149c18177027e013c1c182c9071222ea8dec6e3171a2d8424cc8070f360f443cc87c708ae12648fe512d814201a245dc2f1075d11c6525891912760e142a6836108e11d7e2e08fa3248911c64b2912d08e246549bc449983c2013c1654471a25a146c37182ab0d42107c0d691bd06ae2cf459a88bf1176250419b86ff24ae362c16b847106d61e042af870109321d7c1d751bd92ca465637a91498a16452428a512da32a4a7c8965195878a448421f81d700f201a41655137a32e491a896c51b0dc60d5c9b59248a2430f142de4d8f869a2ec2535c3571669292e48c82951496363c385827b127636344989121189a30345358c37188a06b4292849327da40d2890c41f22421b941b0942f189144869db942f16d1363e52589191276363c890912d184a2a340679136a2ff461493e914981fa14d289bc70b18ea06b428c83cb0926485426c512d9232292c6c78361224324ec5cb836b156207fc3238def861a09e499182cc9b1f292c48c91211b1d37561ae8ad29aef37546f7816b1aed4486371829504f624ec20f8d8d126242e41b0942f151142e637180cf23021b3c9eb5065827e470a498c5ab0c82174c1db8930a0c716ac32085d49cab0dac5524d8f949624644b28295052209ec20f870b0dc650bc8c091891caa363c2cf86750c82175430781ff04513956371942f231219d46c786410fd9363e37188070f4a46043678b9316fe146c8de93729b1b13240ad85509b0f124c9434d8588f610fa5f8cb89285e2e1a525c27b083e292c9d084c114961b94148827b1232259449d841f1b0a25045f885170a2649f49888381027e1c2c6c383d10dfe201c3a2879908a23634546851b14f5363606781710afe4e426c3cc250a3630626c2c4c1149609ec48c89651276107c6c185170a161bcc3858d851902146c6354d858dca50bc1b08c7c9b07378c3729181100e1b3c3d284d5019e51325f8c9410dca0b4c0678361184a0f448d64a4b8e16292a5a3cb471707185c9244a4b883e246413d89531bb21b8c4b28a4b0c2e2d1c3198b88968f46248c08dd70cea167c2d28b8715571bcc3054a4b8dc6292c5c0851b2491292e3718dd72492146c5be4989878610fa4b2c3bd090610fa4a9cb8d12822e5a49fcaaf15621a04907493b82aa15441c284c907860a54498cfe5087d24660109199007d243e1a68361177d238e1a68bbe91bb0d7457448db869a2962468c34d1789232655a88c786a62d1243bc15f070921be09f854290d70d8462a486787320dfa01fc03f004221861bf819d070900fe010803f0709216637486ef18f900fe010803f1fe6057c009844506fe022c8ca483386ba28d2411c55b20e11e9e526941916f511be1c281cb86fe04d60ce815e807f00840268431085a0e140ad8159007e1c2c1ac81cb17e24b6c9d28775009a10c4216838502b6))) (q (q (ReplayFast.packedGroup 6 0x1b8c60f8c5d1c8620a26c1c1670882110c009808910ee1c2c13d841f217209ec4a081671b06146c4144a3f811e28fc371841f0fde40443858b85202e2dea8a8d351070928fe371940702ce1b8c0478ff3083e454401f87ef20221f3451f9399088a127c24387490e162d1c5ba901716fd454622183b7078a1b8c20f87130fee2f8c2e98617275d2f8e37187ef202228fe5b9901714c11a165ac8b470e922d6a0f6c27b2239015e1e886e3066e1e6c6eb86850f8e1e5c65c845708a207b48f6809700ad217e1cc91f088e30c4c360445586c22962047c08f08aa11c41b0920114dd11c69008a3e88ab1c2c22a8471011e01346c68431083e217c3728361189a251c3cd87d3168e3124831801703ea2f8a59bd1510ba9217e238808f16de0d5c42f8b3688e31c2c2384be386ba2b6a238c41f08e2023c5f1539786a22ed25f1cbe3272e1b94a17944d0f361f1c1b08c4303d61cfca29c40d23f9513659094498a4a2c5aa17d397285e1b943cd87c706c2310c61d81eb035a1cfc8fe84091b1550be1b08b2097c72dac5b38b6516de4edc0d683370a4a22ee33a88070f7a1bfc3c085892492495c24886170e0222ec360408f8e16023a580c7d5168d290e0d78d8a811f290c2388455011e50bc5808361069a217c52c4a43811e2c04385847108aa50bc5218a4d0dc6146c5f1542f9b1a10b40aa91990aa21b6c7fb83810bb20b9422f82a3030a1344003929097c749243138357148e512451d4b018e162c0259fc6f506912c065f18471167e023c3718b01083e31d43cd87d3069a2d1c5e5944918e12c060678519035a1b8c37f88070e8a1e940b88b0109a92f8e22a8b3f011e36345cb86e30862013420f879b0fa62d1c474944d17252cfe1b0808f08e22cfc5f19449285e46d4260927c967f023c371841f0f361f4c5a3845508622cfaa24c5ab20c61bd4a244b3f9b1a01341ab885f117a2cfca26c4c10de640b4831485fa85e130493e86f710be46d2a24cff7287b153436e542f8a6a130494b93898dee217a9bcc0870381459e3719166811f4de4047938924022a329c4d379011e11c420f9389285e466413d8940a85f293451c81eb281550663e68b46a8171b8c9f6c79b0f8e4e4a9c4d20115094de61b0808f27da023c22a842d083e4e249ba85a30dc6460413d919926f14e269c494098dc6501e3cd87c711494ff604f86c0a713363452288d502aa46641c082e507322a068fd84d180c206145408186811f1154238808f09a20d8438580cf0dc64e2463a53dfa7be0caa942c6f701fa143a268c47108aa023c371841f250a4ff46eb827b0dc61bfc3a287130f7e033c268940583d64e4a9fec0cf0dc61c2c63793898dfe1d148329382a50b11c422a8361011f023c6eccb89172e35b6371851f2379033694b89d4811f023c0664c0987120dfa5bcc6811725033638580cc95f30c44184808c819b1b8c20f93891bae0cdc37f880704f61e043a287bd070a04fc57c8b4516122e141c980cc95f32be45bc839316752de628d81ad0e02160a57ccaf9019a46ea4e8d00306892296319929a91471a045bf408f8e161b8c6c6842d0862013420f89d11bae0cdc37f827b0f021d141c2837f027e15341c4808f170a0334584408f84f60dfc1cb838910ce0b5c3858447011e0334467868116fe1bd4390d3190db91a0e1e48633253103360d6911f055e0eba047c389114a228c57f91fb0d0641bc88f9383011e157c066872093a31b8c5c6879b0fa60db41b58b4713a22ab45c38b1b81fa28de11086f70691126622b92850b8d1156604919909322de424c8455272e2daa22ac49918122594238841f08aa4e6421f847b090e1d2451b86e516361bfc3cd87450fa62d1c60580550e160e146b68c349637496458d4a3796d24edc92c4455893211c451b8b6f0dca107c59088070f321bfc3ae8c4303d60cdc39f86750c2e304402a8455057612446ec4a3786c228da9f8c351174d376617886c0946f1b7c5a98b670b4637643894499981246642388499146e0b4c2388c092332126451b86e312ca107c9f89399087e11ec243874906c24fee92c8a88a7e311c46049199093228dc1b08a39083e29949a98a84946f1b8c4b2841f146e29249f893f9a73210fc23d84870e92496452353f19492107c51e8a4526a70f4437188070e26375c3cc87bf08ae0ac465c449988e2107c24c93f106c2309459780550dc64d4a9f8c6e3083e2d74582805526a7201c3cc83cb08ad4d2e5a38b2ca68f308492cc79b1ce31f4c5a347498c82418c30786c10fda38d224cc499181211c43a44b01896204fc2a8474986c21d2437186ff0e8a033c3858385027e39c402a938318351d2637186ff0e8a033c268c70b070a512459344998dc63024238874909321bfc3a2870b16c22c241c28b8500aa35b224cc6e312ca2c0437f88070e8a1d743cc86e3083e0e1409f854d0e16126402a845708aa05d41e4849109a2492430b85d30bb6198c0f092590d8112665ab835709322cd2580c6e312ca1bfc3a28b0095f30d5c57c4b478b4a1a0432c4b01870a04fc2a6870b15fe4e0c1ab80c715f2461c4db47498e9211c4371841f100e1e645c68b6116120f4402a84568e933024238841f12ca2d1c1b88b01268e0f442d186e3100e1c4c19b87990f7e0b5c22b8cb90b82015402981cf23da18d43a453479602) (ReplayFast.packedGroup 6 0x138a467c51722e522ee36f88070e861c4c3fb84bb0aa204fc6c6804d083e06b49c180c109ca13a428b8357119e22ec19b48cf91aa2cf481a893b170d05d657f8b5700aa115c0ba885787920304274466190ae198421680210e1612ec2a881592682062c3ba88cf0dca013420f92b114562a1443e9438a563013420f896b287231ba515c6e52561233e4c28b852562293242bc661004212ec2a881591b1a4d040c5836110ad228e1cb837e90af10b4218804d1146215c84f8017058e07c451548a38eea1b7c216870b009a107c45188cf16fa50e684f8337058e19d40f086c10c2e1cfa451c6df25611986010870b0976154409f8d8d2682228ca1c84bb0cc24ec446d945d8dca201c3a187130f7e4e0c06080c509ca13a41e4944d065247f2a26c52f143d198637287ef0f9a1bfc25d841f0cc209eca269457250e516e5a38a88a8af2d1c638544d89761bd48f586dd087e16dc7f246618dca1fbc3e68dd70cc2460463e859f23d150e61b088a2a86711eca17c4870d8128f6060919e92771bd498d48a380421c2c9a0841f130a228c4a98b85149a09ec95848a380424d0425d8551114605649ba841f128209ec49d837e91472614010870b1b1a12ec026841f147a233c5be83370e42228a51ec0210976154409f9341083e28f4a1747218dea47ac3904a3d8b464d0438986ff12821efc13d9287252628f2a17ca45100e1bfc0d68743250e4e0c13d80c12312139428b88baa853156c3d58819229e015ea1b90308043015c0108c4d00ae0084a0cc36116d5503e3408b4720a6483a671cce30545501e5b18b65011e2da2a00c29124e14f9e23d8fb9088a0f14a0751959fe616ac32087490ba6121c1ea8444811f156c9bd40218e16015c010808f0dca3fcc20f8361186230ec2ad937b100e1fbc62487af1f2e49d48e384b1232a2efa9f0c08b01124d5a49bc30d05990086385802090df2d1c30d89368043023c02b8b6316ca3fcc20f855b10de4f9c0109399088a127c9f053e79fe6107c220847b27c3121c3a4937b16d121be02b8b65011e2d8c2ad8b6f0dd24edc20f8b6720e2375c403838904f61ebc4378386a6f72d1c8298be2a5b70f3c94dd29b24a349443e4515194d62d828a5d1eb26ad3a6e30586150c8a08a202bc70b00ad338e2d893e090534e546714057811e015c20f88291d364e449f3882996ee20a45c0513f87a2459a868c3611711403e28c83cf09a53d7640b8be280af1c2c02b4f5594724ebc5424e8986da2732721c3b707bd2a0e871838280af023c02b8a831fe64e6422284870886127c3a4841f1c861b8c7448f5527ce37627aad25918c13a2620f83611c8539ee09f827b0709390e3718b01105237de92c8b7e960349645ba4a8380ae1b8c0478ff3083e2a0c1b08b010042110423d84870e9237663f7941918e12c06371808f1fe6107c0108441088611ec24383b70e922c0425990170ab61ebc40e8be31f6230825f1c6810dde1c0a580cc61182a1a041e584931ea92a0e02b808f1fe6107c0108441088611ec24383c5076e1d248d186170c8e2a0c5bd8b8516c22de42ad83cb1eb92a0e9bd851b201e49145ba8b010fe900fe2599166804300fc0478a83004201940fc82ca94ab0f448cb48dd844250a202bc057011e3fcc20f88dd17c61b8c1b08a55280d2f8e7f9841f0dc60d84592940703d60cdc39f8a730cea1a0430b8c61069a183c1108bc491bb2374371882916fa29562d191810fde09ec808915091bb1b8c5b98b7116f6146c92483370c2e186c31a83570cea2dd45548ad7167120a6371943880af20a40478a5500ae0d845f18a7d12da4344938830d11b92f8e371808f083e00fc0109271061a50e4539c35d15c5015e1558371083e0d845398c6f00ae306a539c2ab0dc629cca1c8057182929ce3718c5d1c86307a52ac08f083e29cc01f8a5516f644fc5c24a55811e107c01f802100ca49c41868b4314aa50025a1c36b155129ce7f9841f0882110c045847b090e0f0c5f18b8d16c22dec2598b4314e609ec28b92da97c72f8c5be8b5716e212cc28f8a7297c72f8c28d86e30fde492480886170c6a405c360830d155129ce1e884d30f461f1c3cb87d31972115c88e81e1009e09ec1654829811e20a45398dd92732110c222849f090e3fcc3a4808900f2059c20f870b038e37dc067836118ca50cc63a4df78dc62ddc5cb8b81171e146c0d6855b170639ec74385df1d1137b600a82a29bb320a40478dd90dc6107c1b0914b0e1631d25aec6f7257d29ce4148167011e3fcc20f803f0882110c0458079011211ec00a8013078a0edc0af80ed10ee2d748d1864700721c2c0e38a7306c237b25aec08f02ce00fc22180130882022c044847b10ee20a4076815f076e005403c841f16ba1c2c539c1c714e637dc63a4b5d883e023c4148167007e0d843718b7716ba2e2425983d10e261fbc3cd87a120221e5c26b911b02da115a85cc13f070528fe28d8bc69053059c414803f0dc6023c7f9841f217228fc9cc8445093e121c3a4870b0fde40443e68b4718e2405c6304a3fa17228fc047870b083e033c37194071bae1fbc403827b20221d0c1c2813f223605c40d68c54a80f1b8c637943918b94ebe0f5873ea6a3027483450b986c228fa6c1c38510ce057a414c08f0886004c2208089147e059c43b827b1b06107c38590b91282)) (q (ReplayFast.packedGroup 6 0x2a2c7f98021083e1d2449893c709d2145c070886f160229c68f586f31d3524c62d184430026110404486df083e2bfa3a4c36100b628ac22183b7078a0f0c00a8441090e11ec5458ff3004224c49e384e90a2e038452b86e9083e1d242e986170dfa1fd43ea8b47160124c6010805b06c228ac22084430026022443b8443076e0f0c00980151fe6107c5f8893114e12fc613d86df083e2fc413d841f09c6145c9b94b0186da274a515c02106c2016c3858ff3083e28ac0088015088a022424f848716020a5443b8065150e4b7493882cb07920c3435d81e103a6183c5a18c53236247f45bf87bf28512c0602d8a2b002a1114243849f0112022c01083610e162a2c7f9804d083e4ffc8c58b0107923d5436f8df71f5b18cca234b01883e005422284870112022c36f8ff308da50e425886d90db64d5c6fb8b011f5a49d2a1cc41f09d205f41c291b384f6375a8c5c6df083e1ba48c58b7316fa156c3f7907120220e24a21914e9eab3d542d1827b200644748d9860ea363168c5a3861b23614d5e30a8e7120064d5a738c6db0db239c28c5c015088a127c1ec911f08da0e140be918aa7ff016c5158015088a0224008802106c21c2c36f8ff3083e126453885a315fd28ae010805b151628ac9ff8065150e39942368d999b321dd29ffc021009a016c5458a2b1f260d840e693ff0b7e1c9c271851723214ffe0268a8b1f264ffc39384e91b064dd29ffc04d15163e4c36f83d909c613a428b8d8327c211141e28b830ba5360e6c180b5070928ae010836100b62a2c0268a2b237a50e47c993fe967b1b7c5b98b7d167a156c374944d872641c2a1cc47b1f724cec25286bf0d72111428b83c3041613a4070803704f2464436f8aad0c7e49229ffca8b27fe117c73253ff88da13a40be938ca7f72a2c026936d271a05447c9804d002e0edc23693f982fa13a29c6c38507020b94151536d88f611141e292a0a37b0f649cc911f088a0e140a88fe4945700841b0805b0e161b7c5458ff3009a107c24c8a71066e250433a827b26da3e4c20f8ff300421c2c24c8a71237a28ac9c3c3b727c211128dec6df2676145c8de536d883e00841b0805b0e163fcc24c8a71128209ec545936d097e360a9b6d1910a2e42a41c24a718dbe1fbc8088b73148a2df42ad927526ea06b425886f714e2495a9acc3a307014ac62498580a3db1b4c93a49539f461bf209ac4bf12a604d41c2517381c24bfa543c3d9150d447e9cc93ff19c53d562db8b0306fe1b641d18e71844a1852732d387278d2c0e008931b06fe1bd41d14aff90ee297e13d918094730e241c14a2b88da1b7c2718517249241a430b93fc92a712f425f8a5f070d22ee3678fb090af110c00a844101160a8c009808910ed1d06209840d08023d12393c3b708be111416482cb01120c3499b887689330f649f3939908da111403c906882eb1d943df832b10ae171a0b9c4bb1175016e01084bb0aa204fc6c69341083e016c24c87270e16254c5268b8502ea28ac16b81730e822e4a515ca4d170a06b45b09399161210fc02a807900d238c46464953883e1b944a982d727f60b5c372841f1bb2456c0b949538dca259420f9399087e11ec2438749268e201c3f787430f9a515c9a5945b00aa447a393c49900b6008425d8551027e4d0420f83d909d219840608727149a2e4c3858b8527061d0673887408e4f008424c805b0dca0f643309341083e4fec1ec84bb09d21c2c37280c10aa204fc20f87270faf456c9c147278dca19846ec46858c8e176a341c5b103ea175224cc05b0d0612621acc15927360d62341c36100420f6433084bb09d2030427185172682154436f813f0e161c4c40387f70e861a0c9c19035148d1a0e81a8b7e8cc316ac32085d28933016c330836100424d044b286df083e4fe401084bb268236344b2841f05ae291ca078b4707261f5c51d87f7093249f2330c361004212ec6c685510e161b7c02d813f02e9126628b903482eb25942df841f100e1fbc3a187990f9a12649cc8175087e447c23d84870d0a1d2402a8b471605126620f8173168e2dfc16bd06303f224c20b9d11f2706013c06084e926b20edc23d84871fca4e342d881f9271d032e1af899080b700849a086610976154434181730dca254c24c870b00b629f451c81eb1eaa1c4c3df91fd0792103420484e31b1606bc29789a080b7107c25d85510e16111c372813f06e2016c59381eb0e26032c3df8a2b09c5032e372841f066e4ebc33a86170c3a18dc1a68c7115d22f2c110860f09f62cfa02dc6e50e26201c19b89410f7e1d0c16b911f2706030406584e509d2145c1e493a323fa025c0f591ed0e4e016a24cc95300424d0433084bb0aa21a0c0b986e50932299451c81eb0e261efc1e691fc8933008425d93410aa21c2c4a985a30cc21a0c0b9841f15fe2c9c60d81eb00aa0f3424c4aff8976154409f945c94c30d34587495380424d0433084bb0aa21a0c0b9870b26822a1437284bb0aa204fc63788070e864e0c06080c5289a13920b9c13f083e2c243858a4d171a26145c28713100e254c0d687bf0e8605c40b980c1056213a4515c3c923f9235602a936c919f1bcc36e468386c21a0a45dc4e3076e0f72341c6df004212ec9a08683148a168c38987f70f7e1ba431986fd1cca1702341c0210dbe1c4c3fb87bf1176298425d88cf0d06) (ReplayFast.packedGroup 6 0x28ae1c489318cf2196436487049177069c1d74857879e171a412c6e50e261e6c3b2875b06560ae402792388f4f09ec7c344998a4a12623bac2fb0d511d261e285d28e4f3fdc2ec453f83d63f8a24cc63924910d661db844285af18e43198c7e839b1bac840418b811e1c32066c6170ba5023e385805b03162e5c02d80cd0316023c5c08b7708860f1401086df0dd2156c83892a12855062e04780cd00b600841b08443078a4a849e74135820a1452066c05b019a04d45cb8b810f4e2e2209ac0cd00b6008404782d7039a04d41b0818b0e4e13a46c193ce839b0b5c0328021011e033402d8a8b1fe60d846328c751902156c0e6877505960b2496e86b50d760c347328af503a618dc3078ed51ede339464242d780b6008404782d70dca3fcc1b08c65151a31d42ad81ad24ae0d3428b8bdb097249f216bc6e5083e12e41b08c6518ea0d343f78bdb20224fec8a786f7027e4862066c05b0042023c9f383d9019a2e5c16b92dd039a04d42748d8314b50b5e24c84b91261033604793e700420f6402d80cd25ba04d45158b46826b2a2c0268135052a3e4a066c3d9093246f42d885d30c8e4e52047c70b011e008425d8551027e4d0402d8359172e29245c080cd0dbe201c8e287430a2e28f49c140cd80b600849a08a49035a1b7c25d8551027e36347a882d706ae0db40668b4086b31b9402d80212682023c25d8551027e0d846128a8d18ea201c3a193830182467c28b849327450b4e35d82cc811f0b4c02d802109764d042a893bf085a10c46c6804d011e48541ac845f002e14fc3a48b89172e1e9e4c28fac8e930f2425d874915ae0d849e7474986c232045978c8503d6481a29fc159213e4e6c164435980424d046c684bb09d23944271408f89764efc1ec83590cc2138c236851720d201dc04f869f011e1b02169c0210976154402d934108b613a4060933b0a2e124409f921505a64ddc52442d3a6ee0b4a047c647272a2e5c36f8b8280b71c2c02d853f08860f141e180150882121c04587491fe6107c0478b7b170a156c9bd8a711725023e02d87490a7e110c1db83c507860054220848701163fcc010841f011e1e9c2748857104a09ec53886e5128246042d28c7c904b02240458825061a0824165817d150521be1af8a0e90af022403c80e10392107c2e985d90d76209413d82c1030a04fc9508b4b11a12096044808b059220940be90e2904b0b240be83828f4f016c29f84410dca110c00980890e92107c43b827b0f4e25049bf8c1f18de2bfc2ad88ba8f4f016c29f84410112110c00983b7078a0f0c010841f0bb2078427480c10dca1c4c57f873d8eca1b44195408f80b614fc3a480210e7a110c1e183b709d2038400a93990882022c15183c5090e022403c8ff3083e023c03581c9030a04fc8a586e50fde40443cd87d30e26168c9a3934b03d605d4369835f1f36283a047c01514e2023a39ec05b10ae14fe3a4805b104a2dec5c2802115163fcc20f855b0a7e07343ba873d00ca49c496e82cb0d6a1aec73281d326f6183c5c9473d8eea2dec2ad8a4d026a1c9c0d684e309d211b428b80c1009e160c39e81768a7f1d244128b8500b62dec2ad8021083e4dec5c9853f0f4e12c425e9275088a1ebc24f8807232a26123d3cb8516f6156c49889850f2a205c8e38b4515ae4fea29fc02116f6156c7f9841f093226143d387950fde145c40b9011238e14fc4378b44904b008402d8a8b1fe601344128bf3150e12f47c98445052a01e424f927125ba0c3435d84db24f12a1e4128bf300ca008402d87491516013420f8e57150e4b741e483b71cca111414a808b011249c4165838516060c340f0813f14e647f43e090110f9a150c2ad9456950f00845438d989caf008454380651516107c62e8c6f0ab607343ba82cb25ba39947ef8ff906fe1b9c09f83890e0e314e83e914e97e7209401086e50e92016c545804d083e314c25e8445011602247c98e5717e60e8c8d9837e9cf70e4c5e24bf3897a111424386d909623fcc20f8e7113a20e245f98e7b128127464e8837e9caf016c01084bd088a121c24f84b10e923fcc74d91951ce2395a74dc02100b61d2420f808f07b2447c1bf8385071204fc5f9c7ef267e2fca629c6e5083e314c4988e570b461e5438987ef102e404446893b123da05d40f58b0f0ab6471a72bcc5d18de2f4c2ad8df78de25132498d3e71261314e372841f27f64db44988ad7011e168c389879b0fde25043e9901104f64d2c1bf838503d60e2409f817528aa2fcea078c60811f3174637808f18f92b5e37a85b70db924c61ec911f09d211b40be8384904b00843a4805b083e24c441281cd026a1c9c2748d830dca1fbc80888d12762156c93a914f0d9604fc51c9070904b107c4a0827b026a107c4a0827b0dca1e543dc8ad7270e138c46893b117e611b43b7906900ee20949ac4bf38a2e12448204ad7883e250413d86e5066e19d43cd87d30e261efc2d18ff317e60f242e091fd0c2e07ac0f4934b15ae2a7a5f9cd8309d12fc604f90689263016c0108931039a04d43938b4789d2360c27193e1088a004c728472787b21c9a515c02115162fcc72b493180421b943a4805b1fe6107c24c8c5d18de2a142ad81ad0f2a1fbc92b88172022145c8e3927517a621be258927c8e931c2c1b0805b1456110c1db83c50786005422084870116))))) (q (q (q (ReplayFast.packedGroup 6 0x43c801903913a63aa462084d3118f1e743d28f970ffa24fc92288c6821f03ac8e241098e1a33941ea8155029a0544084810f00924c542ba8085011611fc2468fe5166e11a436081f52105043e3868ce507aa0124084939b029a05541e4818b0042043c8a88a4b0dae1bdc1bf85d507461d4c1c4808305be3d4436081f508c23ecc65d86c713a64d9462084b324462dd26cccc55096630ea087c70d0316008467283d5009204249cd814d079212c436c86db0baa0dfc1c4810f23ee3d440fa81d31b3211a424f84a50d660234306839719763ece4e98ea89d57135c61d4ea99cae2e1428c8b6e9caf149428f8b649ca7147c5da4cbb88d2124465d4d998db21c340308461101e44343608753069214041f3410f8e1a33941ea804902124e6c1bf83890db6175436c84b10792062c28b853509de13c408784690d7e1acc5558e5303ea3662729c469092208140e98349197732ec0608189034e274c62084d30f3a1e7c7cb87b9127e16249524cbb93a6310426b879d1f2e24fc1b588c693a70d8408bc34d2379043e024817d02f604cc013880f03ea3d42084c70d19ca062c2e586b90c82191c08b931508d205f40bd880f13a61b7427a86f70a0e04f44e2810f0211274e27f84ed1f66274c0878e5293a74f9c08493570712274c1b08df48afb286428c8a06822f1c3432386b903160084234880f02f605f42be8517027a394c08b811d023632ea729d1d125e237d61ae89b48afb1c343238ce50d72062c0108469101e05ec0be80610c821ab42e885cb029a01241ea857d1cae292c37b837f268e0a6c00393a509f2142409e8109138915f6407817b02fa01249f091f7027a3d449df850102124f9c801837f071215f44e9d3b713a6488c4ea457da74237d41948e531d5615f475453e7821204f436c8349138b47b44e253bfa3ee05440a68513277e04129f0c53509e204ca9dfc061029a012424793a504464d2a8e8c9cb23a2273a978c5250a3e27f2525c15100923eb49638a4b1ea1395e0a680490dba1bdc1d1808301160ba49a58f5099cb4bc4672937d0d72011c23193991cae0e12978c18b02aa05349788575262a11fc23152f182a2012401084630d72174c2ed86db0dae4bc488553b588fe10b42315205a40a4912722c047009a01c403f8e44a74b01848d28461091e02329cdd371268d4d5e801837ea697001c0ef829b01194d1e9a38f50a5c70124006938c9caf338c041829b1ea136667a88027005609da0c5d36f1b32062c25d934102aa1554242914a83171c340c58d9907ae0f649ab84b9203a48549a591511cae149429389d89caf395c9a55151a0c64b8c3798fdf1ea1395e8a8849327362e5c5bd8b930ab6395a9cdd39b0b021eec3fb903516014e6e2ad8bf8a723156c5bb53579b320f5c25c901d0dee4a8490a8fad271a3d440a6808526ad4e1e2d286770cb54e0e4ec83551689462e2c0940d0a8536666cc84bb268205548c5537f8c72188c5c953738c22182c10f869aa6df03941974e9b884a3a6a97ac49525e93666386818b203a48546cc85d30c2e191c25c84e901ca4a84271851724f223226ccc4b909d2036c2d885af1b323f949b6c08126af15d4978534ba67e2e129a3c08305454cfe1b689cea38b47141c092ed832e060a559c6390c7e2aca93cc6df249148e6024804b07054856038807b039248c27a8c0171e6f05449c6457b9ea231522bcc5791e6e15fc73545798af615e473352079cd23cd42be8f3ca3db0d841a6835f13d947160c18187013a072280fc0e1030e407c03551bd86ba2b228d9d36f08d546c616d82a2a32b1fbc8088f9a8317062c25d81550aaa4d04242914b2317138c27a8fad2719452e1ec911f876e10fa51ec3511479438e2128a70a17316ac4674fad8b621b727a8c6e518ee306c212880490d71094947418b83160f6443583611f5a3d42820c6f326353eb637287ef1f2e3eb460a84931486400680e8a0e9487149c5214fad8ab629c45f1842518422c0c8e38bb09ea30d840c5886b18ca0f24372855b0fde40447a8849324fe408402781a7030a04fc2a086cb1eeb0ea48384f5187b23092728c5a50d02477c907418b83160d847284ed58f361c5c3ba4e518dca1c343308c6118ca2d1e2d2868124461e6c1c487d3168d062e1b0886b031639442ad86e50f361fbc40387d31f2e40443de8ed51ea229c42128c270cf21c0c38486c91edf1b2c1c4865b0a823d5613d90b89ea31b9440387bd0ab6322461284972042160428b811b09d603845134ed5a00211ac24885810a2e138c27586db02fa3fdc8b84e518ab61b943308e510fde3e5c76a8a7117c610946104ed5a03a4fba74dc4931ee9399637a82210b56190c3064e57884a4dea728d00108d61ae42e985db0db64fe47fb4d998db616c42d793b509d1360e2d885ab258d33967fb85da98ff12042564a2b884a4bb43cd87ef04f61f4c7cb8a2b06fd21ae435870c95ff19ec31086a490d72bfc4354b47a3b6196a57fc18b15fe4e445a3842506c2306a5f9cf9717c52d1e5a38b4b86c24ec25a3c6e506c23764581c5ab25412bfe19183d908d6011c9d283d920021ae42e985db0db61b5c7fb81512215062e0c58a8b890a2a1e98a8575150706941c0418b8646062a538c7ef20221e6c3e9855b229e49d409f86cf0d96197c8388a3984f628e251ec36713c5) (q (ReplayFast.packedGroup 6 0x1eac40c805723a111663d084d48223146408886b908471b8c538803f0843107c1e48462822314642ad92e3149604fc8e887ab0f521e843dc93090b020f2420584910ba64be48de401b81864b8c0c5801b022230ec61b8c29180e1b7c51587ef18721f340a38bc1186a054432085d68223006c0618421022231d460c851f277d108662a836d20522822088c6e30036044430b84211836147c92444218c2e1b8c1e584210a3e47cc9224421884a28ac6ec864118ed04460c580c300364b8c49f813f02a2044460d836d205227d2088c42507964d5c7b587ad0a3e1f4c2eb94568037062c06184990c2e006c4a8811108363132088c61702221094608841b8dbe511a088c55b0c2e4a3c9bd80d10a4a49143fb942881a331243208c4e8037126430b86e300361464068924918c9034628c855b0e4e1fd49228dc91849006e24c8617204a1dd437185190036492460a401b8a32059c1e58493164649143fa87fb0fe61ff43c1879f0faa1e2c7cb87bd08a2116426984d91ca2107420d85890846108425a801b02220fa406887350f092c8e37192e312b246f43f791670f9a12c40a386dd0de631823bac4990eea030a521c13f25491dd637186170ab614646e487270fea49143ba472789661e7c3d484d30e4e47423bad257035e40a44fc44998316030c971893f027e054424c89510eea156c6068c4d09261b7c292880a92a330c460286df20522c8a3bac55b0eea304436f852512471ba47ba92568eeb156c212849326f6462c29285d7189112660c580c3127e04fc971917d093214643ba8c6512a20d5c8de929f17851dd6259901309ab46c426a44998932062c061917d0dc64b8c28c8775182a248c8de83570baa1b749248ba904021bd41b5862715a11dd6061818b093224fc0a886e325c6124c2eb8774941b1fd43f988e18faa3e5c728477581861fbc5218f970f9a39448148a0c8933062c061893f02a2126409f84b30ab647443d587af0f521fdc3d0881d0f722f8c28c853d09a616041e484090cc2491461044998dc624fc09f877511c2319424c8c6291c314642ad91d10f561ea43fb87b90b02124c61288e118451dd6371893f027e4b8c3ba85d78b561bcc97b86dd0986175a9b2c2fb0fcd4a967fb832ca3f319e476a51dfa02215028dcc1af24ad175e1ed8fb50bad46c6060832ea04b0c8c0844dc98796124c28c90252611317e3d587a126112c8e4fd8493148524fe49f8dc892d319e462347758fde1f343ca87e3236225a4249814718be2c8c33c8774a363201c3d78795102e29c42ad91d1084a2f8c60550c1a18217628acc38523720e027bcc2fb0d4d043e008810e9d570ac422b4dc99fee4e349a385d69b3312548d44ce385b60dfa65dc6790de21c0a620c795102e1c0a084c109031631040614c5b8f2a205c3844c4182aa2f02609c485087d2f06671838496e32bfc8fc8f9096af051c1b5836d16ea2aa458d89cc96ab12442ac858094d703246e6496d8dee0e14801903892d3051c60945a983aa46c22bdc5ab0bad051e91186810b4a477a061c1090186062c75485a90af62d845b78b7b172e12cc21281468af7030c084818b0af616a4754896917f229ac25983cb0926051c98484250f3e4e448ac4969818604240c585a9276e062c5b18b5321c62daa388c55b0cab372493a45a99d522d5c5b88b64818715ec08480c2828f0f2c24984d308a21e5c3d140c383162d540a380c28b4f12cc212851907963de20a3c6e506c2201c3d28147182a14641e5849309b2362c93f80c1034e013c0c441478dca1fbc7cb88070f5e47440a3853d8a324efa0a3c6e5184a2ec453886f10ab60c7429e86550e05030e0c58b5502ce1b941b888070f321e943d78bc11796306c4b689691b32315463a8cbb063a0f2c3788fb10fd6109422b8eab032216a42d3801b0186051c39c87109783310437288070f4a0d445d58bc107964c225aacb5518b62ecc1a88c3098b71b949b286e527e20d448718bba96ab4e5c61d457b831615ec754810918b64f9c9db88070f2a1ebc3fa92a516aa2dea952d1d1007e1c9e09f83c9127e1c9a5aacb55079640d48b392a516e94f9e5ab8b7196e24efe1e5803e98b7062c5a98b6316d62d94212855b0926316ca0393bf231515ee08483610af54e6e25985409977306c6cc8c551f3631d22bdc18b27361b942bd8cbb20064f9c671d38d002a0a6c1ed8ce2a7f3060c0c3809d00d54f9e40387af027e0df48e88c150926290c50793e181fa4c0265dc6e5100e1ebc1c2837f027e0e248e88c1519760f2c28c93890962459a2bdc6e50fde1f3440387af0316306c6cc8c5518ea10941e58f9b28ae15ec9dfc13f0c82292a9cdc6e5186230ec9b2cc4d21c630429abc4b31f354d1e00a83daa5e313fc36e52a589624e22809d01323a148fe3659166a3a312cc91f4ad98c4e2b628dec5b10b5e3d428a8c5210af92a861ab836b15412b6631f8ad8a21b1bb43758bb8a10716c40fa85d89f671bc43824ce58a322f2a65dc6e518ca488c6304c4186a2146c72948c787de4f4a084c109118e292e49f8ff70ba924fe2d8938c918f04241c0870d0c8e190430b810919ca0f240c58389127e1bdc1c282e507464c4404481a5032e3f0428981830a2e03044e98c41118e136249fc3890e1a191c3208ce50b96185c08483c903161b7425884c5070a) (ReplayFast.packedGroup 6 0x4fc5e983811fee4e3437a8399002a077430a83ef0e6e4d2c03091b281a3055426086f315b9016e02d8b2701a22e140f58c752816308a02dcc2301a21b8402d8825165e22e4592855b21c61e543f78c2d162a205c80886750d02471c8e88b2d0de62c3c09f8381070a3fdc9c6896b0732400c0ee84d10c2a0fbc9a548258dc2308c06887130f421fbc808805b104a2e5c6328a6b069a47445138bdb027e25b2412c6e1184603443f787cd20221e5440b805b1ca2306441288c7182a2d846108c2d23a2318c9d786f50cea04fc80186170c1a07749c648259846034402d86e10fde1e6c3e39011104a04fc8e8940516f52096068805b12d64b8c1c28ff7271a400c4124c198dc2438c47081eb16f5231e4688dd91b1d20962d186e10fde1f341c2827b0cb619d43ca881707020e240ee8e5109a230641cc934b118e156c83886e70d9a20946eb8b78918f231c6304dd787de185260cc38504f60e0437086ff0eba456446881970ab60614812804f26862d1202dc6e102aa0e1402d827b165e375c087c41f215d016e0688155021e0e14801805b172e0d345ed8a438dee40e202dc155070a4e340ee900304f60e0417283890dc2308c06887130f42016c90093f90ab22a0c0608f4b26b219d43408a4307a241c436584d694871b845b08c21275e1bdc30b860c80b70344971896b02aa0e041c2938d03ba400c7fb84d100b60e6495d934a80b705548ac8a830aa6016c38640d181a231d49d88c228847130c2da88ce81a3308c21190290dc21c9c5218c6501a2289a521d2e30dc2201c3ca87ef0f5e205c3e68e51148640a44ac8a0f18c20da4571832d065e43145e1c4c323d5108e611907b08462c94587855b0726471c83e8817027e1e7c7fb83310182037c6e689c28847308c83d86e127722f6c5e288070b4637645e18c190f5e2ec433a868117ba47445eb813f0de63fdc95283310d72037c8a88422a7730b3c9d8c6e1065a07849f6507d8ab6474483e902aa0f71b840aa838522b209ec5418553083e41ec6eb8bdaa0f725041674c2398761b846118b6f276230c4403834d20f61ebc5df835f0dee281c63180fd20060df41a553b19876308c5b7815520f72c8462686e10f2a1fbc9d7834d102e1f3430b8bbf070a4e34728827b200607746248ae10dea41ea611c6e10e4e30c42ad90291846281a9cdc36116f94e5e1b08b66a6fb46ac39f5353a7622e12993c62d09312fe61b08bf8a64b298458452f9a79e2e5a6c7cd8f16c123464688b7aa5970f444708dbd09b14a9656e83850db6400c3064755a356486224cc6e10f2a1fbc39f87e30f9a1a9c1568ae0859f0d5424c41d183a20b3c3aa528f86ae0db481489dea4ab09ec33a865a91c31b844704afb86c22bea90cc6fd1f4635ba8e6c36d13bd204640887c0a37b49543f047b38b3e171a2b2c06f0f6615928dcc41f231712442344f378c620bfc9928d6e92d7004479b47598b46205c40d87c30eb21f5438b91fd057619644b586a88213072408450538f7e4d8281fc679164540963ca8817286a40aa809c55920e1282628c8a089eeb19ec7564f6f8ab23d568e687069e972b84829870886370c6c32d4dd9884a4d4a6dec0c11a6307841984c638ab60dfc1c28389027e41c461bc6cb0a8103462ad80d0985b156c37187951786205c18d4c29879211aa611c1af0a4e495a521ca4323a1306637087950fde205c80887cd0ab6168c33c87091ede1c0a602c79b0f8e4e125e0c2ff17812f0e2ad87950fde205c80887cd0e12474432d83891ea92f0631886a6975318bc993496b809e0f2420f896a970719e4570482583d62092591d3c915c12b9e1af834d06ba2692570c5a30cb52b7690c938c94e33f8494c4a4b8a320f3c9844a0d879e00fa504c49b259525ae248846491eb1e6c2d188f492c715648a9410f821e4e324a8d11b255e196249fcc5f273524f630e91d291c34ee438948418a324b6a41fc6e1275d1eae370873e8f0b143c28884890ae91dd61e58f4f1e96112c6de4735892a1142084c0eb0305006e084801b0e4f05549524711811212a226ac4c31f6912d61b58ab8893340a4513418b883e40fa0a3d0291429044635387e311c21f82068c51d2371030e26186dc8037030c0c5801b0e1a03440888c3b028e191c1b58ad48223034400d870d0186044463a89630932191c1b58ae68223034400d870d0186044462a84b50c8e0dac56e41118e1a1b8c26a81108baf147c93c44d589661b8c28f8458822325ac24c87ef0c823e5c3e68e5118e1034600d80c3031604440688c2f127a31342ad852509321ba430b86fd0ffa1ef42c19029035e280a068c11100361c34061818b01a230c40a385250c2e19049228a0d18590346386818b0ab603440a386170835051e24c836d205220fa068c6a1128e2c8424c80d10c8e1ab435d868117c62b6c40b82f5193a1e52088c01b0e1a030c088814718ca12d4323836b15c1051e25985190e1a4b8c2ad8057130e2cbc8de84990c82191c35c86bb190a2bd437782f5028e4c243ce8f9720221c1ca1b91d0828f191c2ad83c926fa118c2ec880f083e3fdc3889315081634c2088c0c300361c3408886e30a32051c5c184b589320db48148840828f256424c87ef0c821f340a38c608933292c0a892e3237a174c2ea83d51f69116622c871280af156c259851b08b2))) (q (q (ReplayFast.packedGroup 6 0x12649b7934ba03a271224cc499059e1164992c51f12314a6e29589ca893340a424c49b98a3e14ac4dd449989320b3c22c929b0a4626e294dcb0b06aa26ea24cc2cf08b240a424c8a038a3e14ac50144998a3e14ac24c8a04859f0b3c99292f925360d3424c8bdca64f006c54181b50b394a962598c18908b0e049c6935907090b3e9b78c59059e2cbc5988845161d0b3e167845926de316481484990a4228a28efc6f30c190b3e1678bda9c33449c1bf4e159c32331c1ff8e149eeb1444876850a88b3006c38584589d4f168c949496b8b7a05340bc817d2436228c9ba44599d4e4a944b591df08b21b847ba93c31729480630d862d17213dd62d186330972138c1e4875e9d4f0d844b549c586da271232fc27b0cbd25ae00d870b12d528ae0aa855492d74a948ef845900364c9c971896b246612e43b386f72542138c56e910f1fae4c6c2de814d02f205f4885869524360dfc1cb9375088628ac5978b97191232140f58f7494571b84753934b240207ac5928a2b16614dd602d8758a6b3001c8f8534b97322dec5158b60a68306d40bc9158a64f11648ef901d18594c6695c89d88cbf107c32f52cb80ee01d41d152a588b214b400d4c2fa5c630ba94dcb9909322c2245bc98d130e126445b528fa72a2e5a756c1eb03d22a7a753ce971d4e195c7564ded80ee37b2900cb1503d62d828f6c5a30cb1477e9b78458a283187464350e385be0e8a868c70b003511668c88458960f0d84583507b86c22c12813c36116d93d76861832c9bcf379c9224eaba052378e1b68a0298d740a4412836d1409283603b806a908b19e49c2906b188d116600d84590ece31ac5068c6509662112506cc6b08b2006c3b38a0d0dc22c9460a871311c21e840f592cb16f531ae22c801b164230446268767186210942d186e1079a1e6c8c087c70f2e3aac8fe47678ace4802232c7c3286111663b38c5908b22834632445980361c2c62c876708ca1d9c62c8459141a2f1e62c876716f6319c0f582fb0cf22ea61e78ba88eb316742b6944508d1116622c8465964a2cc42598bc688b311642488a0d18ce0bec33c938524d61aa222cc6e10eb21194259845888cb1bdc4b592e312b2319c33c8c6b15c60cbc1968ff7218605f495f8fd708c91d665068e7b178a319c378875898b33134590801b093231626ebc35f16dd12663178679093131ae0f38f3698c74fcc4744c598e16313a628c8190e0d30fe0a68a829833477c3f747598cf20bec38291ab0eb12f1e1e7862f25352cf61c98a0ba0da4eaa4aec6790e3924ce971801b02aa4e348048007011a10b42b4934e908b313489f8c24828f186433b849880b7128c24e808c8037211428b81470036016c6358c6f0dbe25744af896b1266282c5be83510f2a1e6c5e388170fa6394463486f509724c6c2714a0b8a2e409a499c845028e006c02d8c6f0a3e30ca422c1470036016c637939b26de051c02d801b18de4e6c0a3805b003630cc4228c51096631bc36f8458908b006c0a3805b18de1c9c9cd405b8036051c02d88451bc62e22422d36f0036051c02d8c81187e211462c805721a1211602d81470036320439390d086971e547ae405b80b6051c00d834b126621142928b3c908b4dbc1a5c05b028e006c3b3884514161bdc36f8b3d0a3614a461589ff100e1ba42ad80fd0f5e41c4631838906952cf636f8361118e2dca505c3611679211681488450a3614a44ff48458dbe248c1b6855b14151d9e0aa84c110891d561b0937480b7051c00d8dd7171a1b9402d897712f225ac4998c5d0ab61e543cd88170fa639448e384b918fa1c845e946c78ab61bc48e38393102e41c43d486c70a8115c60f5876723f9051e3aa81470ae2306480e902586be2862800c6f30dba3d462da93189d1316dc10d86109833016c3aac361028f1d542b881471d120db480e89ce926712ec0aa884595ba1bdc60c4755a6de051e2b8875517023a241b681468eab1d542b88b651ada3a223aac7551d1215c44b592e30dc20cb481481e106d63d4439f861b1266148c4229001142524ce4998c352003108c8614f5195aa148c4d647558eaa3a227a5c3d309d13a262b88dd71709376600a82069baf4dbc02d4c238da615024dcc35713712d5e1c4916e950340745b548258cf24c9a2b8c8250a4a15c24dbc36d136d15c62b888250dc2231e2ad89228ae320944638c230ae20d8425c86f715ba055480e8e888ae3308c41288c70ae20d843708b568ae325ac0aa84c124020e049c685550ae615c41cb8007002a2a0421f4c2fa3d62b5c7a84b5796ee45045ab4c23904a231c5fc8c1982aa3064900482580b612e461186e1185e1bdc56e88070f5e20946314c2f80b640744638c2da3da4e0a611c05b118e308c25c86f715ba05545bd835f2001308e4638c2300b64564541934111a1308e0aa88d0983315cc8ac486f90de2dea463d36f00b635b4463434ba0060d2a3aac6e90c661d52535c3571579231e393805b0dd21b7c4638c2f0ab641c41c4839317761bdc4e848c78e4e016c94785250dd21d54814861b118d25b61b689ba918f1b7c40387af06da0cb44fd8a011fee318c37a882586fa2742268c357157503461d182ed05d2183a02dc01b00b631bc62186e3190225e440387950fde1ebc40b87cd1ca231f40688c5d0ab6438c6168c6323a2471c60f86752006) (ReplayFast.packedGroup 6 0x1694377831f0dca1b52801d4630ba22bec801832d022e1bdca2a54638d5a458aa30c9b90af9517e593855b164906f60de866c95f72bec2e785d104060194a2ed45d097245f28a4c6f707b60ed48a4545da53e045aa2dc53507cd50e623f84a8a81b1a7c36052d19e12350411f8ebea4ef05f4858515185d608aa83ac48d2162021c34f4afb80ca011c57d9151234a0edc8a58443010a121425d855102fa054c00b85b10baa1aec163921b0dee41d28a8c70b22a249dca06830707ae011ca1c945b01ca4b449ff85b1271d50e62709438a8b7139436d938ea8af12ec2aa817d233d503657d8065281a017c1639457286b4dc4a1a86c0a8af45442e5832d285551561a494310689511e2498588a2a349dc57d806507b616bc2ea86bb00ca0f6c00a8ffb058e48a415482e522a20cb407551518fe241d22bed1510afa149c61d5435a1ca0aa293bd277058e0c1ca1a80e128731aec2ea86d70b6208ac4b69074a86b49dc163806507b616bc9c7527795f6019493b808b0552005480e83da95470d841b58aa2a4ef407493b543185ca06841d05277a4522bec03283db002a0ed41dc82a9010e0b9438592770aaa05f49f09074a50730043408bfea4ef15d49dc9187022d2beea0685ad22c619b494191a5076e0a5c57d8fe524ee50ae9508116a85305ec05c813295f7469402f804725862beca14912525a150a680e91a495f712ec04693c7029e138457d8550a81b5034a0c86b5058d506617382a90d5a4dc2a06c5ad0d5a1752a03c14b01a606cc0c054058dee161a5cec705173a1c0a55ecabd0ab62afa9ffcf93002e036c27253fb86c23aa29f8c36b06c2189c55753ed8312061c0d9839ea7433aa41b08ea926b214649d053e781fa4a1428984c307e14c066cb857503464c025cecc4707222e7c2ad8b9ca79f1c249078c610ab631c29e4c55b127d4f0e0698016a783019423453b981be0cca9d8d1870a694ebe7548361069a33966728bbea72b146c5cd538583761672971c6ef17ad3c1e62392e30e0939ae01b826e9cbb0e9c1d48e5c9cbf397c1d383ad1cd5397e78383a91cbd4c6606f92b9a6fa4e0a6fad319257237d24d1d2b906d6268a9c1d38306a60d544da538393da0da4564537d86da0d5c1b589a4a6eb3f5c00b535995b60d745b7532787264b8e1c88ba4a56f040c8c251f997d62fbc5ef8dc917e9443e1c8837521121c2283dc19d03360d0a83ac333022d3aae5e28bb1177e37245e54c6ba6122fba121c24304b6095c1228d0298b302dc36e4c2f830a2f9e03c808903912f1e0dc8be6963b4e2405e80bb016e0d1c87a8180960f061c4e080ea95f706640c149c1830a04b40c349bf9b922b6a4b6c34520ea0e82464c4c3078d1ac60e48180837b1d642d68671009a121c35885d30baa0edc0ff820303f206f4343868b0456232421e86b5059225b402f8017011a054c26485730aa125b6550811691931ad493841bd837a1c3245bcf970e111ac62d68671090e22dc16386b1119122de0de85d1116e198438648b78b5a19c424388b70d5a1a72499c55b1862211460a48b7837a1a2c386485787224eaa422c493108906f62d68671090e01343ac870b119207fc0fc81bd116e24cc2e983b7087a215c37a8693259e25b242bc70b0ba60edc243843d10ae013434e8083002e054c2a8858d278e468a499c5ad0ce2121c38588c90eb207fc0de88b703f224cc34e86f50bee17d455089bf009a2702550c02901020e841a149bf809a10f400483c312ba26fa4e0c43b12db44e400b896d02a6017c0c249bfa272023402f92b692db02340a7856b002e25ae264855092bb15bc0818514926716b433884870e1623240ff86930c9d06f60329271086a0b8418c8075037a4ada464c2cb0baa0b1c02f82e127823f2245bc1ff0406045a42bc487009a1b64264801701064b3c34e41178ea2045a3acc29923321d62422c3cb0a323d3a3acc5ad053219b4338848710ae10f41e183b70ba61d642ec820303fe211408bc1171191217e5cc82ff1569215e2d682990ce20134336806524e210cc16582e10d6a07fc0fc831900e602a400b8151030921162d682990cda19c4243843d076e0f0c2ec85d303fe080c3ac8750904b0e141bf814d0ea51d66004829910ce47ac1bf8397218e47ec358805f05911d461b08aa08e4f19e47fe42cf80361c2c22c8517059e1c9c42292e3003648cc25c86f72542138c56e910f185e0f4c4b5472788b21d443938b1d165e148c4df902920f51c9e22c87510e4e147c75594188e4f1d44644801b08b2145c16788450dee1d4439392e30dc20bec4c38b9703d61e6c3ad8f87057609ec027886706fe0e241cb8303034e4dd23a8c2cf08b21d443ac88250a46215c58386f70dc21ba44e8838912b9215e3709029138218b49be482595f640a44b647598a3e31ac41247518dc21d445908c0516611d4662c8459059e1c9c2d185170dc22f1c3cd87c70ea22e640f588568ea3211437086ff0f021bdc00d82fb10be27441c48399075e069c2ce87590ab215b4030875090bf12448fc4825904a409a422c01b02aa21148048385271a0e0424e800710bd21160aa8385271a4c9c14d89328e4f145c393801b25c622dc37b832d065e27447fb8399072e05e40be93748ea34a9409f88448933126423442cf80361c2c16744998ea210ac7ee42cf859e)) (q (ReplayFast.packedGroup 6 0x4e442ad868116e90d061a0870b15360f642e5864109e2006c406806b0d0e4ff2278c64120c61c2c02f81f905820b0c278868f0d1a0e141bf8825029a47ec37a92ce8b972a6c1eb83d906821c2c02385cb003601ac2d6807300ea01e4877843d0ce2452414f80e5224a3ed47c9812727fd43be0aa92a122b1172e54d85cb040644922e5c3410eb2017c54d83d707b21c2c02385cb21de07e416082c325ee1b0498284a91f26472297bc38506fe20940a883971fca1a7a877c5cb06821d6402f8a9b07ae0f6438580470baa1b6c36b85b1239212a497b82c7070a0dfc183814d21de0e8c1158348a5ef0afc148940ca39302147f2914ba7fe036c09345cb9536172ca15412782a202fc0c1812723892a6e1a0870b234a2a6c831914b0582006c3439162a297190483191a50e16379400d806500be07e416183db22fa13c48f58824953746941a0870b101e2a6c00d880d22c6452c35690290a6a50a4406880f09b5452e1a0870b1536006c8d29149a2c61ab47cc4a9b80ca0f6c2d78a9b0baa080ca2e4a9b8ba20cb403283db022e1bdc7eb4a9595b6146457448b795d2124c56943418e160d02238c0d91f690d061a085ab0c82418c0238471152a203454d83d907ae01ac039807500f2027c9ff86c1002207ec343914b28ae0e7c9fc84df116d2a6e2388a95101a0d043209063101e011c54d83e7005a0ed457e4a9b88e22a5440683410c82418c0238205002a074c1ed806115360c4c360868d022e1bd4848c34521de0d2254dd06303a616ac320868f23bd2a561a085ab0c82418c023820303f22a541eb93ff259e1b6445b4a958682190483182c300be01940fc84f10d1a12a440783db09b70ed41f344718682418c023847107b2138426d8a9500d601cc54d832f04092a6e0089040952b11c426d83410b56418c10188b7a3d2045a278c6410d8212a4045847d0c1e1fb411444718a6a40a423844ef89de1b72238c3410de616ac32092f720c6011c23882050022074c88584ef0c2111c61a090630de616ac32092f70a6a145c1e4804700ca017c0fc83db22fa0ed430586110cea1a3c3468229011a45240cf81b30ab215cc0c180c108e24d648fc84d9072222dc3ce447186ca4b848e484d886831c2c1a084f1055620340238a9508e2173c0fd9091234a4e948268de52862011c04f831300d6020c1ea8a9b002d50c6155880d101e1b04962806b07aa50a687883e6a123203402383d907ae039403593f900e601e404f80170d82054c962843d21214e9654a853501be0cbc54a44718baa41d42d680730106021434f8470952b0d0427882ab101a2a541ec806b013e1b0496285ad28552c169f88aa30722411254ac34109e20aac406880f160a027c035831307aa022c16e82df07e22a52980c53501ee034ca1480be960b13c41558341234a3e64406880f0d824b1403583d521e2045c582820503a64c041f34b05822e2a84878880f008e175459b86db20062c121a0c5d1065a0d028a3c7cd0cb542761da92c686831c2c2e58341285646921a0c341022d41661c99058a09b0a9c5f0d08722c50d062e592a1068128361c88719863e487a1a0c5cb0c2e13c415583c9228e28345f0909d06820ba436e93a9074212c40448197034a0fc428981830a2e03049d3871922ce4d6238cd24506ca1c64a014be189e20aac8a38a0d0b96185c5f093a686cb0d841b24be1808e00ac1ed83c90dee501482691830dba005c88a810301fa14042588223274a37d433a8525248a411482187f50f3e2f828d6d22318e92f862ad84d307222f82506c01507aa283411551478ba2172c27882ab008e1fc4588806b07aa4c048a340bb869202ec36e51478556451c8288aa12359451e8b1867121e2451ca1881a50a254c065218534a35b077c8a8d405002d2c4603b807507412bee1c8922295331b8c8d64a9196a20a145cb44f1808e2bec4068a91013e01ac18983d907aa020c04582dd05be13c43858a9920ea2bf67da8a9b81b20cba54cc3f1101e2a561f38a95022d13b627684f51fbd2a569f0853495232bec406804709e21b0454a91a5076e117c243806b0cc64b0c03985d5152203947da815327f12a46035807700ea0e84407820503a62a64121836115212a665968a9f162218ac1c892d0952b13c457d880d0e161b0433a880f15fa4244962806b07b20cb40fd915104862a5454d8a99153e2a741c8851b0c4e4112848c5ad0ce24dc48434afd901e3e6408b92c5154201ac1ec8afd0baa08140e9824315220d8454f50878ce21a2c15050758baa16bc2d883312077036400b5003a0ea12340cf81530ae93e662d686712122175257ec80d101e011c36d85af0b6216b4878801722a22bf4582d3b107cd2bf683a848d02a64c02278c5cb0ba213c48d29125285513c62e8832d2006518c2e885cb15f62c148b883d50e16185c35693a7022e421c0238aa10792445437b8afd0dba156c262801703be088c2788f990a26460c81d83f09f33011c2808103274913c6258851709e21b548c186e9248a0e247cc5087822e413637b86dd09fe460c1a481a5210d2a86015808315412c16a3185cb0c2e2bec035807700ea0e8438581172542045c1ed8015077208ac8a481170ab24f846fa946106c2410c8268b04a8cb2c9c28c8b20a8ab02241f84b2f89fa13c436e46d5965e2cb45888b091642) (ReplayFast.packedGroup 6 0x46648484127809a0a7c7c993ff257a138409345878de6161a788c55517f7012400b4b278b5a1904343866d164b3e9c8ef4a9b87b60edc543d04917f50ee60d1942f07721984831868703f64af48b143b9937e068c54d9431285e16b49bd83b90ba6176435c86ad085611b48b191b5086e4efc54389331ead0ee61ea83b8937f01240258384877351741ed83b7076a0ee48b18a2b0d5a1acc9df8b2505ea2b4c571855b137d2c9678c8f1707fa3c4254dd42f11722a6c592937a95372c9c45c85ad0ba6176435c86ad085611b454d4b2587aa2c929bdc5ad1f6a005c83a829f26f52c9659383db153610ec1dc8a2a8dab2c8459284b30da920062498800a827504c15054778926362aa34d2c50d8150ce263854e9b37366c76c8da305663a4a95ec04d257910aea34842b1f6950be0a880d9030d3b7674b939918263a768be854f286651823efc6db0dae16c48bf851502521f7a74bd399088611146d7c49f285d36766ce8edd1b5e0ac474e4d9d9b3a0ab41598da89b3b36741578e96a8eb0e441bb5473a2c61abc234547181be0722a37c07100fa0c4aa36c5af28d70f542e9546981b2054c0c35467887e16bc8d1496b82a625aaa31c4c1253d51869cc843ea74b022c9d2545f85b60b84336545d8b5a1aec35a91a322c5515e14283748e2301d438853b7829a0602847c087211d4e9603c8312a5a7075415351f9833602e408251c9833a0e7a8e2c01104093aae22185af076e17625fdcbfb22c533b62a4819f0dee0e7c05c878497f716b48438bef802a2fea38cc4f115363aac6768b7b17de1c646324eaba38a156c8fc83951d5547165f783951789424e04582a0a12316b433686710d1237269cc843c99db2a6c2ad91f920e21b34377921f190931ae6358bea95372c545928b2128be37223c7ca9116110d061e1843c8347068c9b781a3068219840238a9b28ba4e94385805f022e1e3c2ec93b70db61b5c2d785b124520a448e490908f1f011c84981f9070a0dfc0be839709d21e3c36c92d31f252a6e38581a3068219849d38ced0bb21b6c2d684e901c22a6a676c3412126515c9d381a30682198454d80e119d92a6e6fa8525153533b60d1834119d92fce2d681bc83470d040d1870b17e651748e2832d22da0cbc2e6801b02fa1ae41c086ad22c640a429a832f02fa07ec8b6804728c201ac03984d525955186a308fff085e02042ba91f6a38b05fc0bd90292389394e2928e5289ab135494f545d8e16174ca2e85ad00354efe60d8c3b277e315226ad40509a95186989903b03052fce0d1870b0682198402393a50eb2517430b8117274251842ec93b70dae16bc2d89229068a0d241c48029002e03d45f98df4a8c3045c9d093a70c2e0194160838506fe05541c483970f1e172c5218bf2a8bb1d6402f80650e16198402385d30bb616bc2d882c105860e140a8936ca76f1aec16352e38e0e40ac97153a58e164e9400d41a38e16068a57ecaf306ba2e4a278c6e5276d068e4078047034613c428b93a1065a11c457e942900524e0c06f8138a8af16b433686ad0ba513c6278832d008e068c238942aa86340a429a542ba0524ae2238c32f154211c2278c34109e24e962d685d90ba6424c9bd44f1822e0d0433084f10bb216c454d939181fa290c8c1903985d208aa278c11709e20d0433082050b62074c94f81170db240e454dca9b1be94bde176869ea20f12241f847df8dae1b6c3ef92f6a09316b48b1867103aa421a0d1c4f1068219844078015002616bc2ec85d3040a068c35c86ad08564c64035807700ea0274588822b0fe22adc9c1932701be04cc883841f20920d4c5658a9f15b6493457a4ab78dbe0dac1ab8ab715862bec56253198862118a824cbdb281e2f5a215c43b22c5068e00a84f1068216bc2ec82050ba6004c004866127220a9c0d184c3274a10ac824929f07394126030880f008e4a7c824931928530dac1ab851f15754e96102806b00ee01d4588822b073e4fe406f857d0fe24df20d1c01500264e940d1839d0d72118c1e1929ea4fb1b8c8b44bf386d60db482289b10d0226ca0d1c01500264e9421582a7040a068c21580610c2e0024407804724fa41245f99319a706037c35686bb05de02340d98183033604ca5f9d24506d60d5c3f98ac3157a2fcc562527da05214d435c8463236a0f0c93e41a3834615d2215c49f0856118a0d1c0870346067c0cc822b03060d0c98c53a5840a01ac03b8075162208ac1cf93f901be1fc495c5391802a13c41a085af0ba62f84035807705424dee356866c97c316bc00a843317c13cf635c8462902747e41c88f3c89e31c2c8b688130b5a16c427880650682198402393a7022e2a8400b91250b960d847548a9aa0cf021c04583f120cd4db67f280170952020ca06530587ee355297bcfe526da005a8fdd0f921e21b02409c4f100ca0d0433080470bb2174c10181f90582185c0de93a7022e2a8400b8813224b13240a98b7521df304c2aa4b758a9e154421f81531fc913c638585af0682176416081bd0406174c33093a1022e185c03284f1098e4a7a278c4f1274d2c162b98aa3829e1542412caa306ba2092551d37b15e52a6e1b08b0506d62ac43408aae904b4dec5c948138b964fec278c5cb160a49141b08aa30fe613c41c888128b974d6494785cb06ba2d842d38b7a8b972b8c2d38ad289e3)))) (q (q (ReplayFast.packedGroup 6 0x1bdc8bf851119da03f408181089553001c323830906221aec00d917d0d064da49d7853d19ca174c2d78aa9224a3c42672cffb07b64af400789a29383176c2ea85af07b51aee38c80070c8e16b454385d30baa468c00483db22c619c41da86890d16003c4e080c31f1609dc35d8c2d938a30b235dc03300d612a435d49c184ce1adc1f34719800e191c8be86830a2e14d46fa801b0e3236bc4e08049200a176c2e986d70b5e2ce455093c319c92ce600d8b38a00b0f6c2d780c3000e191c1ed8df50e32006c28b8fd709ea3a7429e47199bea006c28b80070c8e1a0c18487190ba625b42d78b39a6d22a6c29e4aa9a8c24dec8928fe48e33001c1848df50036145c323917d0d063fec00483db257a16bc1da85d504ba2aa47eb84f50a9e14f629e8719277d14f648c835706c22cec59c853d166937d629a80070c8e16b454385d3234600241ed91630ce2003c344868b28ba37d40618f8a9beb2f1c13b8b1d006601ac9db808c9bab1494295884692db176c2e9825d12d90d0e1a1825d0baa1b5c1a34be78432077a0c9c06b27f206240c981c8964f00dc13a4afb95f62f9c03b8b269b5f01ac8d3946899cb2a849fc922f221603d40a58349068e08741d04c5f8966135a58ec12f04ed002600483da93b70e444ed4afb97ce4fd45934a878b5a468c5434aa98a6a4ec49f08aa5834a0e824d1c54f0aaa445c0cf808c92671bd430846bb978e06140a6808d0b9b00cc05743b9806609da010ce5319c9001e003916d00410b4e91780e1242900861dc8020837b3e4c8a58016834716c40fc85d48043001c0d181170042198483186410b561bd40fc92cf05a60f542e681bd12661aec16449339bbe317c30646bba0c607e432086f5259e19841ea85cd060e30bc58e92bc837b1bd42d581bd0526437458e80168b9b26fc9c48017017a02dc0c342d38042190408b866107b645f48f540218346001c09382d30042045c55089330b9a268c164804b24524dc435d82e5068603d4a3680169347045c09382d3004217340d18007154224cc18386bb059607e455246bba6e20aa22e6c1a3000e1aec16685cd0ba25042499c9a312660b32010c2d3024e045c00381a30e161d6401084690d7e4fc4164402180424c549f883848b970b949f042d3800e068c16982c92452049c521811685a7045c00381a3061e0c1c2e582d3244e1aec55485d312db1b5c4b64aa9822e2a8409383db001e2aa45e3808d20f60612554c127022e02241d093e0954b049c9c881168b97001c3858759274e1aec8be8afb1456172c1b5836106ca2aa455885a71549317e343868f055130be35f8468985301dc9fa4bef83260e7a5f3c18917c3061405a80ea964f2f9c404940c95f700842429466956f054c0698186934707e42d681bd05265044025920907aa174400b89a3280e127c84c4a9b9c9e449400b49ab98921a0462649a3a7821b046d78667214524ce2d6938e908b12a436042d385960b4c2ea93710b5a10aa416c01702a20e02409c0f7017d11c6024839f0102005a061c6f7018510ae16582cd060e0aa2003c00726de0ee680e81279bea0d844d140078346049c33080070e1610ac23883d50772006c49944718cc219047fd83db22fa003c004902912764e0a215c1a3024e001c385866108560f541dc801b08e230a2215c1272126001a1dcc5ab0c821a1c593802b23bd001e83186610b56190408b91c5040a1bd41128007001a0d2430885012635049e1dc882d0346049c385801b08564e0c422832d08e2003c2d784d4885740a409343b9824e068c385882d10260ee42158be1126711c48149382902740a42be442b8b5a049c1dc8a8723461ab433686b9009a20b40d1870b153617640fd90050542020c043808b085650c49df89330aea204a1dcc82d024e1c2c81483b9108b22741b4884e905b068c093870b108a20b400d8bef156d20b642281a3024e1c2c416902917c211c49be484586da0dac36f81270e16211400d9029136226cc57d89a6908b0db41b581270e1616b44168a8723461ae4814832d0a6a26a44d689ab0ba22112614d02926f920b62d6836d06d60cb44df902926fa20b426a4bef88e216bc1ea941088e32a8419681fb205211c45fd807100f60722412c381032e4562093c1270e164e82093c70b024d19566ea8b60824f13c408b81a3274e43046fa9359024e19549478bef14e6201c3de8c21104a46e42c04befa51e4d642ad8825083e30a401f4655985e107c21a8a730966156c5f793dd0ca929ce5398b7a97df317c80b4127a74e43046fa84f1022e049c94788070f2a1ef440b85cb17de30862ac929697df2f8c2c084931841172e2e593a6824f045c0d185ad024e518c5f74127834643046fa8117024e42449f8d22914854926102914983a6290a860c4f12181049e0aa8126a1834fc49244bfb8312061406c8bfa964f418c86e8b27285e3ed2849c6f320c607ec33085ab0c820f6c8be83ed1556184434791eb0451407e142915e9f330a1415a4dc98ace470a617d4731f312fbe2d690911e3217543569163185e37245f79092824f006c2d681852182006c8a4939907b6049c80f807301020722a3dc425281d49be070926ea8f31a1c336537ba732110a7abc6cd0e0d3c6682490911b9207548494c2fa12237240458089054200441cf901f185d049e1eb9149024e) (q (ReplayFast.packedGroup 6 0x150680a85408e671b8447a472b8356362a391c029070202e400b428b97ae0d345c9405d853a0a4400d4045876611cc0128045031e1ccc395877b20be1c8c213828b028a017272fc17d02bd0a9615282a103ba19aa631c5ad0cd923a61058272917b318c474802b00520d841ab8349117939762d9913098c723a401580290692318a474ce5d11d21bdc9f94e5d86c21bdc9b34df5883e19aa6f9c667087d36ee18f83769b5f0fe47a94d838dee4b52676c5592409339633a904498d700ac0148b9d8dae0d225bcc7c30faa474c59ccae103c209ec1634b27a5fa17624c2c32f0411024e37780928e9f019423544778dca2612109c5e508ee1d3c1094b078b02472c3834afb861a07f413c4aa98dc21e524f4cffb01d124de1b689e89233191c2ea47198a6613922c1c2fb075d14f6310908081ff06b42c140858ab640aa004c08701121a6a003c007207a001c004808500ca07fc49b40858e16001c00486470d061c6404283d90212174c36d84e901b602f429e8016817b011c026846a810b1c6429e8085000e00243238683017a19842e985af0daa246407f4a91809201342aa49198a6a393c6898017020230b207fc009017a198400386470ba616bc38c85ad010a46cc03080fe8fbf1c946a593051ad103fe34185d30b5e16b48d98047002e1b5436b86db0bb614d483387df1542344c7ee86971bf203fc40184628dab46d487c8462817b021429a80070012191c34183d5017a1b542d585cf12322a444b59107154304046894a918dae1b6c05e85351521246648c8077061200dc13c4a91a0ce246449fc1010a22441c287491984622c9c1888270902700dc1f346d5800e191c3418009010a0f5405e940518591ac637a82210b9b04041a440bd802e03ac024804700e201ec35840858012001c323808507b245ca042c7190a7a001c3238683010a174c36d85af017a246400b8fe502970124026807b216235f205ec0070c8e02142e985af0db61c6434185cd001246cc023801701a6204c00386470ba6052c05c85af0dae1b6c3308aa108c6127c87c86d4810b001c00486470d060f5404286db017a246495e8f109233034c0a98812817b021400483d50e3202f4005807b00fe360c36ac5750fbd02f604285cf0db600241ea83c90e32001c32386830b9a0a9c59b80d3127e204c36b80b9017a02e409f85ab073a246436a932715522a442d590f10dae1b6c55090030fbd2aa64d58afb18ea2f6c83e8c6495233bb46f98ea506522a4248cc91912da4f245fc4aa19fe63f7428a493f81a61b5c36d851701ee1e140a580be918f03d41a440bd86920d1c10e93a8810b002438c80070c8e17340428047009a02f4234477d86c20bbe1a6890a817b01fc03d8049009a42bc2ba804700162c1c9f681850d7e3f9c13b80bd05de4eba05ec07f00f615d405e82ef84424f9a05ec2ef131624844858949249a22e2042c0070012191c34183d5002e034c55080070012191c34183d5017a005c069808485df13c44b688c717f102f600380090c8e1a0c1ea8017017a02e409f80d30baa1c642e682a70efa501405e813f01a60f249d7839d0dba0bbc37386f309ea24fc33a86b3258a43ac234817b15521b5472f8b9d1bba205c3b8879f203e31aa554c96d1cbe156c5fc493f87924ebc05e813f127e118498082670d8124fe234818909221afc0d3839d15521b549938b3913562bec6ee893f18c92ce67768dbb055e3c2a57dc68116f20d345eb4aa9923225b42c487b90f3e4c245fc477d800e191c00483d507921c6420f91a51d2e11147f98fdd03120bc42438aab282a45fc0d38aa90daa4c9c1d7877f0efa1dc43cf8f9718d64b8c8af82851bb92aa648c8f6b17f12a8626481530aaa46940c34a9b8db202fa177c0d3017204e409b825f04ce05ec2348189093e1acc1778bc68b9b002400386470b5a17344d1c3d90ba5173600380090e32191c34185ad0ba6175482491a508b610bc4d1853d009a4af4a03808d178e0c442e649a386121a2c36047198012001c323801b0b5a174c4df83d90e3214d461689a3004e00ac01682770d7e0f9a4d1c6470b5a174c1ea868322a11c6600d8009000e191c2d685d3137e1a0c38c802b14864da238cc3d5105a005c0698151070a061c0c1806108be4a4434491628327005c0698151010b13144094009800e191c341800903fe0c349a690630bb61754166804b0dae16bc2d6805f0e1643ec9b68005037a5064a1a40098e16001c3238009010a1a0c08481928d7721441af88ec85a70db41b088348327006c29e82d3002e036c9fc80b9203a30b40c98b112305026e04d806a8a7b2a849b441098b5e0f5c2e94085800e00242d6808528c6002480e8c2c810b191c2d685d307ae17543418f192122012c0de80270056021413b92c10d6a458a004c0070c8e45f4084866107b6003c0048ffb20810ee672e8f05075a39a2084c70b000e191c8be86830e321aec00d81091b5e2bec1dc8aa10a7a45f437b80fd153614442d783b50ba514f637b928501fa33b43c281b303090ee635d80070c8e04248be8edd1382006c9d7853d1d3a15649b48daf15f61a0c59c8e4f0b5e174c7eb86e7077201dca1c86c10cea13c4620496d969646ea1dcc6970772268a084c0070c8e2aa418486bb003645f438c8311154225b47fd8683257a0f6c00783b51346) (ReplayFast.packedGroup 6 0x25e40688245131e18644c086f50442008a122c979009609148be80f0848b0004068807f00fa012c024898b042a0e1c4908391048a451445c82850fe208844c0869f0d023bb2122c04900960e1c4908047001a0914105826705910916023804b048a0c341624245809622e48a482851d25085603e807b03df26fc1d041cf86ba23b2078c61d13010346038803880030004a4c4097809a012c338401d9a02195c68a400180fa01ec02580490002007437a83a4804701fc03e8f82803b025c011801d01e2034436d851481a3185c0258611000201f403d8049074a08840684097809a01242a9809700fe01ec02680492161025e02680490c2e155436c86db0c161c2c04b40d1a93a25e204bc07f00fa013402590de803b355c007801d01a2008c47883f707be331a011c0d11aae01fc03d800f0aea1bcc0e780230b160f7c3a6402392f2025c01141cf897214b428840d180fe01ec00784ff09ee393c2ba8979012e4d5401140979bb65252011c94912f2355c00783e1125e0f442008d4a803b0004026804b0092185c00e8cdb1a3e330c690853b03dd0076000804d008e012430b801d03de008c6598cad0a7632da011c6170002355c03d804d0092073c6708d5f08f2064406885dd00fe01f4026803d0c2e0cd437a833f0c1e2bac685824505aa008c04a809721d234aa0e7c6170002355c0e781ef80f603440268049067e24cc36d855712b5073e1d984730bba01ec02483e90f121c540688335067e085466c853b1a2100762ee8d57009a012465f8cd1199614ec23c83b3003a109c3c8878707d1009627083de803b013466580471956003c223844d07ba331a000cd57004a01f40268047007a012c006804905de23b41c0892119ae242c0948395198a32bc69d8cdd1a3202c419e83b31a0a08a41198cf719f600740e782b100021d2c0f74cf7809634640238caf04ba07f469382af1171335e4bc86f520f25272177c97900960034024832305de1bd41c390791242228410481e919f6335c1b98cf6a93b18dc450491d916a260c142891ca9370dcc69c4d57a93243746ab898aa92b18bc4c74d57809634740268d510cae356c4bc807f00fa355c86f8ddb125e52541e68d44a9332604a4bc61d12f15256007892f07c21094478895a9aaf01fc03d804d009242c40248cdf009a355c4ad94938982155aa48c1fd2771523e06b80f70a5e04e297ec3d925fa45c2a46c013098e396e2aa8e5b0a9d522e4a99298a91318cc93542bf857e0b7c1c2819d0119521ea419485852a0dfaa41c01702b60e02a40c42d0ad2153aa3fc5ad00260a648988de5070a121c0ad843ca8fb012c0268de4a8f30a6498794738596027c03454678b6207e48b8546183fa0b1a78cc62f1e31517636f86210fcd4e3e9c7832ca87b0f4494c47e9890e431a38fc71f0fd150c6a188b6ea86b18543245201a4022e1c3108b8aa8630f445b0541980c60b32a08c46100d150362d088faa80f0e4483753f5811e153a9f9cc430a3231ba61ac51f0a4a30ca500cc350a5228029f8c51b0a46284a9f6c51b0a46285a9eec309043a09da9e4ce3107014f0e18f828506f54efe32891dea76f1bc41ca871ca74316cc336538f85320a7c103537b86160b329b6c05f05991dee178877a888b0f0c2a38444a6d3316400b536789761394982c555263a153a8cbd19727154c0614a8384a59f080c974513783fe1752787c40b1e1d3ad61ec84e29d1f10d49a74cfd879618cc89b4a83833e2a0a11fc4c1068108d611f823519f908fe747823f04723a7a747ce8f04963ad2939c4bb02b649ca948c4b9251f1bdc07e8510a4db14cc275515589724552408c4b30b460f442e08425102149ae452851f12a5481e07e8138a37319e432d51a5a87a0e128bec5b328f1117622e91a6a2e702d405b85509ffb186433d86ef1ff912862508462a29b1a1c88c50d58de63a247d180168d8b0b9c15446c38d861f4c32c89310d8a41b2361c81b0f361b0c3824f638c8e44ba764c22104e130de2ad8f97202230dc3814de9879a17026e9c6e30f2935d66ba8ec90bbe3b326bac5e30bc23d8a575c69b21aa1a7231dcd751ba605ac6f44629a29618a431d8aed0c422baa31dc61b0c5a2bc2314c6290c6a18ec63d514ba2962bbc3178af6a29718f431b8c82a29325e445c81eb11d94496176869a8237042c08c811b199d447e270813aa21706741be91029aaf355c29d8d50a1f714dc0af50eb815a12aa860c075011212aa84cc47b223d424e19083769cb7067c0ae41138226069c08a8e5a94f3004c1ee499b94f206bc4cd45798af2481a171c1d905c608a2848c075006d41ee6348c3d0a3631f2833c26300713a5e2d58e96a0bf42dc137504985d608ba59ac35706c22cd2820c0fd027540560718332a00b08941025003a4da1362589c01701aa0cba54bcb15152e40f45894a97952e18fc58a4fa38b6a0fb43084f6ba2924e4258bc6e121021b242fd4b138c662c4a4dec2010d063f1c2ea83310776035400b43c58db615442aa83c5182526ee58b89bd0a3626ea58bc5290a462c5a78cc495079a3c46352926b0b813c2e31683cf0a3e17247d192e69e0b19ec9b0926b22993b762d9860c9d4b3e4c2714e9d8712083c1a2478d8f1a1bf274bc6430ba9362e21d854e96734eac835936091eb3e2c138477b8b461f1c3e98b390b85))) (q (q (ReplayFast.packedGroup 6 0x154140883b123610946ca81ab0e16244a140c12b008e01240a282851afe212c0d5870b05010bbe486828512550b564df804b00920b54486883d028a38bc0d5870b124d0b5602680470096012402a8da71b0210940a2891a856f26fc023804b108621a449288ad00aa02c46c881ab0e16252a143c8cd10b6231446f842504fd05a60e1812b0002011c00580491bb60a1c41a885b01ce234c29481690512235c12d8534851318cc0004287809a011c23480011bb60a246ea849102561b7c31f86270c660a1c438872b10910a1e6ed80470016012412d80e90a6a05a4429828710e505a60b4863a8513000431f86270c66224c4b0895f050f08048314283913251f444a42818002012c4b3947d22fa257c30d896084ff013402380491ae609fc719816f1b1109fe0268047009235cc6e8427d9092148c49c425b87b202f20f7c001125218d4446401f801a007c10441c386c200020a5c897000104ae03d807103921c2c078c00106da18e442640198c3618b44be400180320004011895a800723c40018047001e002c00680e917f603aa000c001003203c490a887e81e314dc0008851003225bc03f807b00e201240b381ab038615d42ad8e37028a0fa200fc30d04150006078892f003e23c44ad801912de00040268047001e01240a58493097214bc80e917b09c621fc1ee947d131610947268f731b8210640b58d5d025639fa0a5c071219d03c600c801f11e201fc03d8575003e00644b788f112b6156c25c852f22f6455475a80e3121611dc6fb401f8002007c007800b001a025c2d992c6803f006400f802380fe052a00fc98b12de2524371895b0ab612cc00f8fb1125d007e4a484b30ab61464026804708d202f424883c925ad0066385807d00f607bc00c401d8dc20cda00cc01921ba012c02483871242262c4c7807f00fa0134024869b0cf20e446528f331c9241b433c80490e1214ec6e4895a80330004007800d00164b1a000c023003a40f4a4c8023137e0074000802f0c2e2484078890b0032451445c82d50716063c4c58285003d063e026804b1cc1007e02584051dc9006630b8001005e007401180f1137e011c025838f0252242c490801f00fa01c402680470096012445c82d50716063c4c7831705f638f476c8f011b5a3c0c704828104fa11cc1d9809100324c2a0c7c675009645f44c580f3850a3e348448c4681e326fc4908221228a183c499827704ea22e433a859f0b660bc40f0898b007b3e6414291470ead008e91b8001003a00bc30b8023007a0c34122897901e201be1108276807b48dc000801d005e003430b803d0dea0884966820b04e900f600088b90046012c4c0949728fa01bc079898b137e2484142803d0d6e101420b8ef281e7260445c947d131601bc178922701e60a141f440f3800200744769237066a08cc0258049031e024400c8419080a3a5477a8e3b0d760d7c19480f31be2048c703418f8b4a011c02582b71b4a1d5c2ef914680df00044c0947d1316169447689bf12420a1403786750cb61f743bc90d3074e012c2028eda804748dc000801d003e00bc03f807d00e20134023804b0092185c4c7818f11720c5c17d825b130218644bc947d13161a6433b8f151e263b8471f8db3004611cc1d9828504fe0a0c048801926162484705833f070d096e00686f504424b34474418f803a263c12d861703fe4ba40c7425b8c5e25e20e7d0df0cdd052630b84052605049618c82c880a7091c12c82531d190076000825b1141000603f807d00960034000947d00a6007411589bf13162604490809524ce22e4142869f007902c6488828512a900f601e85e10bbe3ac200ec001003a091445c947d1316014c4c0807f00fa26fc49082850d3e01be490807d00f6012c1d0868107223bb201ecef90bc63aca00ec14900a600f4000947d008e012c0248617131626040c7830d117200742ea86d7065a0e14490828500de098c1a486bb024a0484058406f80fe01f40258d1d0bbe1a7c692401d80020524029818f061a22e44c0947d131601fc026804b00920974133806f050a24841c392f71aea1a0400e85e31ab5063e4c08623131d052600088a100e201f41899267039d02c647c818110fd014e01e800100fa01c430b85ab126608840298319000200f430b87ed0b5624cc35a805380a60884023804b059251f402589bf1316228449088b9050a095c68b4095839e2282029c22101a100f6000803d00a602549339236812b01f403883170626418c100923680df34742f18d0080a7000402982ef07c1014e0388039207a48da022c04700960b2201ec2ef000251f40268047007a012c024839b104e242c4c589bf025224841d2838b19ba34646578d3b1a4e331414382850512025423983b3031e02c4022806f0e1e109439c805302910f86485807d001a260411883e107d326fc49043e1874a0e2c2f18d04874b012c0248d1d2936337a1cdc90b07360d4c450439ba8fa262c485807d00960034024824511720e6c118825f20c6263c1c082fb12420e2c1428ed88737242c30b8271040248d2122c04700964902011ceb70bc63c4a000c0010046091216ac07d00f60e6a122c9790c2e18744c0824505aa0bbe03e807b07450b56025890b008e0e4c16a826304be0b146cd88b885ab1b84307867520da311a122c8a106a6242a011c0010c2e) (ReplayFast.packedGroup 6 0x15f62c7851489df17cc2f6447980be0622239c4731a960ffc7a7447387e60fe46b1444d8afa109e28f852b0a4a27f2202c0e9065d10061b68a1a850f0a1c1af836d16c10fa638286e9279d0f86291852918650ece190921e87570c34a30439b87260e445d0438787260e445d1428d89f213ba04cc099051908be1c3822e823b0474677810d1bfd047608e8cc0871f0e4411a839327290e1e34b8278867f040c19bc6f70a1d0a2608c810d1bf90a1e4fc836113910a0e9948c7c84ff0d84556401f803e0b2a123c159070109063438edc836f06dc2ce423b8476091c67f423587220e4c5cf41158aea008c0464053846a09040298115046a09040298cf8848308d412682530476340a08ac24119e9044e08a81131a65052e1ff83f31a9903c62048f648163468c1f14019802a0f7a000c0b1003200044df836b11150066058814b000203c400c836b06e216fc03e807b009a012c0248283050a0e841c88ee71c7214ec837414b800203c4058814b1102499c122c361110904ae0d69032816303c481e80f10162000400c812b04b6376c13f86610792091428f8525126909fe000862706c22362095c12b247600020b4c4b9119d04ae078827f1606000407880b1000e04ac00c86df0fde1d84a3e804b00920a1c1c483870c4e05a44bd42878dbe0d8446f922311b109fe07880b128fa01fc03e8071001e185c1ed86610d3e09fc385884484ff02c40788617001e0f6c006800b0cc24b1c4e081e10002001c09586df0f361d6c178825d07660aec37d807d01e251f403f869f00320004026824504fe113402a8d7510e509fe1b088c4848b00fc0f7c361119506068e58fd481e3000431980f1000206040e1c9bf00fa01ec1d0916e83030d5c47f40b1850e0cfc05889430032000430b86270a3e25f401f85ab283505a6458887311b2245c0a293c2816300041c7825b0735006605888f1038602c44788001048a02c4478814b112200641008180829718fc00040b18032011c025827f051202c49338337059607bc0f0804b029645f400086df0e261efc1b58895111e32e444c40b1937e00041d580f1003209fc14482d501620bc44df80010dbe1e543cd88170eb605a420083e900aa0f821f4c9bf10c60fa443c4401937e24ac48683e9a3563e621f0c0010dbe1e6c3ad91ab05750b5606f922e816326fc000804d00920eac058886905aa218a1d5c04d009222b445582d58aa60e4492740b1851209fc00c89bf00021b7c03e807b009a012430b87950f36201c40b875b0f2e1d0c0b480b10742154c2ac83e100aa0b5483792e1072219d493293d70d810b56023804b1b4636841d582d487c3501c48642d5857236f40bb40b180021b7c00c89bf100e1d0c3cd875b04fe249402a82d502ee03040588d31057105a6a3e816885ab26fc144804700960b5405883ad1b410b56a3e82d4873701c403e9267062e51f44df80f10002011c025861720520cfc496887b123a22d402a8da10df60dac1d68da911363644100813104f109fe13f82899c9e070a13fc27f07360a244a6439b84fe0064000863f0c4e22444a782b784023a5a00cc0470016012400c82b70736061407643b380020e961b088a687370e6c000418191e200048318180856f03c400083a50376008c15b43a58032000400580ed073723c415bc3611199006600c839b00f601c415b439b8e1600041c7c33f06c2239215bd22f038d0a1e00086330c7225d213fcddb00450916319894c83870e3c00040198032070c46641818c4e253a095c30d0489006602380490302000400c836110b5006600c800111f209fc1b088f10002232c14388df0cae374c40b86e90e0a0e241c8923911850066478804700920604000807f00fa0e6c00c82b7074a18b446b8871025625ca1d2c0470092060403f807d11ca260c095887a873723c40238049030201fc03e947d067e23944c1887b128604ae47c827f0cae033c095438f8c72255a095c69b1aed03c609580f0867f18e400042ef900e1d0c0b842b78002250c316893880334374000801912ea18844b84019803200020b4c001009a012c8be866f0cea1ba415b8704825704ac9188168850f000402582ee82d3070c0008169050d0bbea3e917d11ae186c46c428786da20d20b4c12b02d2000c1974281884a25020b4c12b02d20a0414382d5137e000436f804d00920e6c19b83a50f361f4c1778a97116622b4418833f11550bbe17783b3071d0bbe0258049124a243441e82ef028a06a471743b3808e012402a83e10766212c48d81a9028a35fa1f0c0470096210c05881a91b210ece02a804d008e35c4212883b035236521d2c86910c621c4432887910aa168c212828523010e6e00081ef073621c431a8852873704ac000804d00920e3c31a88911132222c19f882e871f0134024894d122a21244b9833f828a06a42128e32866f011c025838e85ab26fc00086df009a012c8be866f0cea1ba438e82b780020adc30d839112290ade1c88916850f0a040b481c302560004005804b01ce235c143861b22fa2362140c169038604ac005947d0502039c1434281a8fa05a409580010dbe26fc93382b70502218c432887910aa0a14212870b10da1fbc8c090110d9e49d2140c9bf025601340248281152e22cc41888ab084a051471981ab0e1622ba140c9bf0256013402382d505de)) (q (ReplayFast.packedGroup 6 0x12be31984ae91a32fe44684a5b897240749724a49802642440824a2f876e117c1ee447986fa01d403b91c9282602d423c49d58a963f7244bc6d9069111ce44b847308060fec1fa8d48912f225c4ea840f080e354a4eacf45082a351244bc8971e8d267606d8f50924706bc4ce47ff87a2146c8cb47bb8dbe1c4c84087bf0d924a4a310c52525621ee43dd87c30fee2d3c94945ff8c422e045cb8a2f1246156c5bb8357168213043ff8cbf172a153c047836d13aa4a5c319863f17122ac400385ff1cc91ffe65f8b950c422e045178a5b1502156c5bb84c10ffe0e449fa8b4c8fff18845c08b9714b629245178a810ab62ddc1ab8b41248a1ffc3c087fd0f7a32fc5ca904506da0ebc33a89d510520bc42c484910d82191494b4a5b972e28bc3108b810a3614a45b589d522aa296a540cb97149218845c0907f248929265cb8a81198e49143fa8a4915522e22663ca49273a2e22661d23f262d29263108b81035a292465f800717292a063108b81035a29240d789d5172e146c5404cc1a51a491a65fc6a10c421c3265dc965227532de10787f0995f472c07f4cad8fde1d8484945ff89821bdc8e19113230a4a542ff91e899571bac30d90809747156c5834b8f8cf6276a517c559124718845c08b970a4a18845c086df1245212e0dd81828c432e5c5178cab16d61c2c5ca884b0ab220a41ab8b4116362e3c310867b174532ae1ab8b41105214cc425856d09722c6c9488fc109c53296070813c98f714cc80d4c33828a3062425cb9710960d5c1d38b410e162e5442582ff15622e5c619836d16362752619c6df172a282c5c7484b972e0d5c5a088290e162e5436f8c33071223745c78621109530ce5cb86e90e162e5436f87130fee30cc3ca88170efe0d5c5a08829075e1c149d581a70cea2e3c2ce8e6509222e2431691a8915f1b8c4574c338e162e5428b92e698471b8430e85a11fc237a2607c5310a252e8e28f90429743168430e85e6973f147c67e4897912e3d925b1c4bb219125f64be8f8b06fd05c606781709107220c575c34d06c22f72567cacf190e1a046444acf8cf219ec6424acd88620f5423546b789021ada551c6f30a212a5e2d286810bd1299e02a8f9f057529060ff9063225e428c9a64a338c8e44da232c67908ca4a62500c6710cd627f6173869c93b746f435247898cf61e2249dc4bb11e248cc29685671b92442405a91f7076e162c286859d20ae44d449d91b4939314440598f74930b0a7c0ef4983863e0caa0edc34706920ba40ed497d85d208c24bdc19d07450e2e0a281a9071640cc899909292eb09246b74973898245724b8cf6b065925b6852832c92cf167c364924b0cd9258643486db22e9257e1e78a98841b425c1064957a16a19c227fc3cf079a303a277d35f0dee4b5417681a5030a0e840aa8d9709de1c2c86b44ef85da06940c283a102aa365c9af848d06fa054402489570b661a1c338895f00b611b495e82250dee0bb424683490a0a2bac27f84ee92bf0d048f5843c92af0bb40d28185074205546cb848d0e1644924aac4bb086a4c1427448658b5a21a43c3928903aa0b0443245f78bee41224a9d0310f53205c3b887a918460dda4a7cd490896351a497cd791c2d24ae495892f159d253651983de92970044074494380ee4de249ac011002a2cdc1ef492f87962b32496c0d91ea124ae1e78acc925332ec8359298924f02dc9f249258ada167423e85129207038c27284bd097e430c198446f853251fc3ac846e8cb7196c4818374923b428c97b837e9237456c8194917816a057a48ac09d00d1244626484c71f6924364b6935291ff19c41658487258523e699888e50c66189c63d48e5a662239464148e98ad62a8a472c5bf2662450243cc8790c66254a46fc01505420a9c173931291b316ec43448d38022081a466c299059508ee24b86a4847308ec76b8eaf047235aa11dc23b1a2a094c74840f981f2508a3a3c6871cb91a2e345874691970f442e048c5a306040400b48c38d9645a2459c0fd0a62290c1108225065a22cc26183ed0a2122d62da83ed0c1522ce00b80d5130922c624a8cd4915f031c8b448ad8026039a062c0c914ce03145b140c9818e032452048aba7e22802418c04d090a482a156c8311b62367c1568daa914f229c700810d19e1229e08c810b19a1226e36c8346912f11cc2058d54912716cc2d6864891233234a1f4543884a47642a147898c3216847884621971e18845ca411d80561e2208dc11b023905b618f81eb27860a149a1816d0655223e32389bc911b12e475a488b8a5e45ea442c6770c461a92440c67518c521ee16683c903c247f243cc6330b9121ce14c867090e34a241e9886d802e16ec14f8869886a19c2432d06900ee02847ff82a290c7005c7c98f4a90b7118c2358855814241a2429c6e32549213636b8344807b19dc2d2803c909719ec3f3484583fe3a5a41ec0b51cbd20d61c989da906320c476f82b11d3d20c615982af1d3120be34a869d090e19c2413c42f22311e4622f806a8f13074c9ba41db83b608aa3c3c5ad0bb11d5e2e8826e8e9704cc61647399ce22b5a35bc6b709591cae90d82a88e2b022403a84ac8d2f099434b470f814a419a34cc5b323d11a5e2fe91e307e118ee01380a5011917b6246869a8b1f074c12f822a8147028c01c4445890a11122c5c45b2131) (ReplayFast.packedGroup 6 0x1b724a7c3610bfd251e00290b4923f14bc8cf490781aa23f60028f5c91ef00140f990c30b7237c2479c05f1b45220613d888091df00148cc9153052a3742461cbef031122f61e984e2913b0df40b04887800a40ea215c00500ca0b2c8d78307061e47540c38b49093e4f042178485085a21f42158331011d21f6008829517dd217605482db0631213e973863925e920de4a78cb08ebf0fe4762473b99a6046470145e3821a042c67940838b421d7a040c617047501ce1fc8e78805b1a04591402b8cee3de2014c5370879009e7a18ec10bc63cba002c8bd000a145c6c180290dbe0d5c1b58887004e23f4016802b11e60cb419781e10182230c43c402d80520d5c6c188bd06d6221c01388fd079e23cc015cd83010214bc0024027810601cc0158027040209d4137864722da0c5a014cd830102001428b88bd120e0d4c44e802d00560cb4197901903c20804060894712ee0f3c26c87a30f8e47f449e85c9130e25fc30b862f0c1e1a1c4c64005805600a46358029004e0204002813a810302041ab836d106d02064838355109d00160d38e39010602040148027000a04e40dd80c123ee15642b3815f07460e0442e887d12b21cec48f485d86ae217447b873b11dd38e645e8029004e360c956808100e600a401381c90236213c1ab883698d7225c635929e99d3042c6744e37a5be1b6c8ae4e338b4218642e04e2f9ba2388e14f83849b831b84a1d4daf9b5e18ac31b8c7c9b5f2bbc30e8af28297052c6b28daf1ecd36065678f429aff0984a1a4d59879a21e20a5d2eb02963562387c49f094a045234bc3d925fd19567a18f310cae3baa304cfad1bc10ab62d881d30ba9098e0098005065e431419640d18d2e097c06882630442182402382ac8c1335fc068c0d11f7e181c34b870f0d8106de29881b685af338432a40d18c12180c068821b1b02011c16b4d8184be1a5c068826304420ab46bfc21b0c06182416bc0271bc10b1616b8c810c5e3222156c04b00020b1415688a906ae22e25a4c0491691034605186090c06360411280fd01a2382c09b40d181a235fa6c0c25f065a045a576c75d1f31163e8a58633265618fc576423f890608fa12fc02703a6097c01c8d8100e201dc2c78dc10c0637da078c3f701e1385e7ac8f6d07e63dea705c5310e1937060e9825f1b0200e403b858f1b82180403880271bed370612f803900ee163c013803b00e2074c6c08dc10be237da2a3c547090a0d02704c0491f3a37c448b46c38cf21b0a703cd131bed2cc617a82ff166137fe37086e3188537f67c984e89bef030c8a84df386d62aea114c2eb045137c636e8dd18992131c00b4ac19ba22f4c1b58ac09ba30d5c1a98aee9af735ec1a9836b14b135ee5168357146935e61e191ea925f35e44978d7b089e388a6e0c6f503a61fb430582090b6a2c4a6decaf705f62a7a6d9c0b701d936c62d68dad947628026d5c873090e44c26d4cda713af0d844eb4da794520d7c5cc4da58b760a5c3364da385320b226d0c1fd0665367e7d390510689366e2438df28d2f099434b85fd002a00e403b822a9b2b012c9a44c0b98160f3c60e4d918b7216ec90b4b559ffe2d548ae4d8f9f22448c9c34635811e44ea30dc635146a186c51846358c3e18d45444d899ebe3bc432b8f4c9a0b34147ec4d81807201dc1144d7f804e4da26bbc1570ae6470a6bac4c10a1d35ce5958b3116722cb26b8d1590739357e2a4931d09c9357683484689aaf01948d94d558c3a16846f44be7852e16ec5f34d3b886a4462699ceb50db645c20c5c18b19a934c6327912e9a571bbc2ad870694e31b845384d278972222c2978b41242e0ed42714d258ab203fa690c0170b764a823ddc6330f75347e1f892b69a33126c9d149538ab6254a68bcfb90cd53456243843c99ef1ec43d78779103a33da19fc56f067d1cee1c8814520661cec7cb876119ed3446149866e9a17004c0764cfd8db6040405f45658dee15924e3c9c719f934168838d1294771a4c88c4541828a12cc2a0909292a705144a945658a2211d644d82e9112d115622a8a3a8083010429d84750ac9340e0f8801693f73fec07640918dee41548c14031812200c24e6cfbd1a01031606289fb019e2732680c4b91f8a138a46dc8db149933f65a8835f13e133ee8128b8499f30e443f790710ec21b34a3a4cf79eae51d20b7cdd30f721b8c1e584930a322a642c4816f24fd33d67cb920e96b331dc28e8c4e954f2a9c5cc499186c22d62065c99101960db45264cf195de33be1ae8b8c99c30d8472a4cdf81fe472c5f14cdd98e22f8c63a4cdb96fa06b45224caf995e471a665d1090ace332a66cc4c11996153a66bd02b20e629ee2ac9064942b2cd46c74923924629ec0d48a1499a3285c0d6899e999713048e191130a19331e7c5823105d6318a65fc1ff0d09275e1b689d6972f4f145c54b9589ee444c8e14b7796ee295e1b08a569713144c28783bd09063fa25c0c3911b752dde50f835f17192cee2928b3a96d70e54815478d8c721e3254bc6ef152d052e1fe814a969f10c4a4642cf8b7e0b3a22cc5bf08b11ade05686b6916b1bcc45a4b4d82423fc25a0c52f252124563798fa282ff05fc48a419b8336413a558c0a1282114f6375853c9503009c81648018dc6200235dc6e506050b6681892e284270b6410942d385a61aea4aec6f712b9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x422e0008617166f176c1ea8b368dab41447b780570002185c29a810907b212e434b86f70ba6439c36a8e950202433405a81db197e1bdc1a3809115ba2a92051c139014604da81cc349068e0ab481c5089a0da11b2828c05720a241e6297888ca0a3015c7b780fd000e000430b90511a0a174c1ea90790d0641fc7035079a0f2015a682c5af1a09414602b8f6f0dee001c000861720a20f5483d86831486005c10e916f098a41fc9d881a520da422424692f70b5a1822844c0010c2e1b041888af9061a12146ae507fa36a3f0c8fd8311061a357283dc0571ede41e630b939120eb0ab4521505181fa1bdc7b780570002185c2ed85d321ce1b6c2d7905114860d1c10e825d23f64ec40d2906d0d82123497b506d894a127c046505180ae185c2e985db03ae3dbc9c84ae58c7e189c572500b80f202240e34f6f80ae198483185ab0dea000430b9389280a0474499834898f30d845b44a23884a496202bca230e16015a43ac63310e931a68458c7898af033c93e4bf7880a2e1e805940494370c349874953834e3d5202bc62700ad1806508851b13fd015e02b86330c0241b420040578c6618044a98bf70dd231a48288001187a41ec1b08b87065a07cc02b8c571ba2100437b9029162645bc53f90fd071206b47b7918692a718cc300836d1436254c836d0191f71254e319860118d20db450d83910dd241ec1b08b87205229fc0d689531eaa308462b4b0186c22c02835cdd10aad419e02782c8a0c312e428a5055a63e12148274b0589822c12828c601095d0a96152866e9f7f3efc09d504f89764c12824c4bb0db940ee66991e8a0670a541635031872e0e640464fc199a6139427183d31d81365e2db8d96933b1b6c4ce84e49b2f1b6c2da8ec109c92ab66e8854e8c0f436c23146018c02413c81d8b410c0e290a300cfc120622ab4827903322de290c6cb860128c540ee7e09032955b40c47e08001155a413c81d82250c0e45fc2619048a09f185c45a8aad1f82000481d822520932c4c819503b9f82290c8194aad9f820dac1b08633155940ce1b5836d0c6626ba818c70b144540b636d86030a294006443832e9f832c6c7e04ff18a5a3f161ee90f692671b6c28089329f833f143198a568577107c89d405980b20aea652c1bb1949288e3198fc086cf0d9c5114fdb81ba005a390c6f50442231c3904fd58db618327e8c0db1bf93f2e1b08a449f8b0cb48a280010c2e1bd41108349102a23f475b90fd12653f0631c858f11f208841b68a4314392e2e1b08b8a9f7b08640f982749c070cbc701832c9f730d845c34e43a782390c96e492d865e0cb40f99145124e3edc759892d0b66037406a8fa29f6f249c4674fb589863aca7d8d1dd237d3e8e1968ff7065e3e7e05a80e89f3b334c45e4f998866216a7c9c43b10e53e0e1f68a5c9eeb45ac0a88cb091df05548b088ef034a45623d4c395010a156c0a287a8920714cc4814f738a5a43da6bac5671ae93db68d381849ecb10ec3354f5d861a0b1a7adc06503092c8e33c8285164531462ac8c509eaf467449d4f51828a3c4a7a6c2e323bd3d1613d89669e6319e43bd4f138fde1d848394f118376060c0cd81369e071a44349808c9e0306b402a88909df31b8447d4ef5883e1552570c7c10f9a2b82779c0dd1de312e47594ee7892e3352772c30506160232770c0771fa13b7e03c8089038132d698381c6925f251c3394837925e043441b8cb50892113c65948c39186061a76ed29d09d5218e032818702a248bc19881f710c53b6e7eb83dc9db305cc89d4ed7858e0b2c04f8318836309d40d882708c7709c431d82749c5f06749764005800a38ba6fec0051bf936560028d949c0f0014703470f800a1c3a704c0051c1137c60028df09ba300146e84df7800a37da6c8c0051b21182600286089a4f00146934d21800a3482762c0052059340e0028d029d83001490b499d800a267257cc00515f1255e00289569207001448148b3800a22ca488c0051221223e002888e906300144184935800a24d2462c0051189249e00289269d6f00147a84eb3800a4002496c00512591c8600287208d1700143454eb1800a4182752c00526e9218e0028862857f001415f4e9f800a521a74cc00529053a560029142822b001408a4de1800a3782749c0051d493a4600290d4937b00144de4b13800a2c4a416c0051059064e0028192978f00145e34e8d800a41d20dec005037939fe00292bc97f700145fd44d5800a135273cc00527fd016e002805a9ce300148614e61800a4c6a59bc005166d397e00290a89cab00149e34e4d800a4282725c00523e13926002920c9c7f001484f4e3d800a44e271dc0051fb538e600290ac900700144014e03800a3f2a6c5c0051f69360e0028fb6811b00140464017800a005a669c0051f2532c64a3913098d7440c2a94a558d9242023ffc3d10ffe1b2436592510b8122be52a938a8a47148c45747cb8f9635ba576c06505951dee38b877b0d4d1f2e57687ca8d471b4c90f44518d4611425f7cf5b1e9a14ec7254b49800a16b421a8671053e374400284350b5a19c414f898d09420f54a4144a1800a45d40ac915d086a12847ff84a50e1e1a2c14e866e931b00148ba815b086a0df44ab4987853e0dfa438c00510e125fe24690b092ef00146e88d8b002d21b600283dd22ea056c4364959928e) (q (ReplayFast.packedGroup 6 0x18564f586150cc21b7c29187210dd21fbc84087610a3e2952390c61513d6198429780e309ce2fa419983c903c23f8c390852518d927ae4f789ea94ab2c7c5de49eb8c2a27aa529c9bf125b3bcc19747218cc2295433086df0bf62fb230ac92d14a6068619686f504420d1410a832f03e61bd411083450692068446390290e4239c475b8e09077e4e347f7861494a727bc4964a039c9e130475949ef93de26fc4dcc9b9065927be37a8221068a0d240d0908d16220e8403e8e6b13731bd4110834902022f0c738493786ae24da496c6610e1a24b493c8be90a46147c374835721d22e6c5858bbb07222c8a496c70d0dbe294c49689b90cc249143fa87c306ae435449b88a5239926e628f852b137227fc50189df13de0a143768395207d294e37991ff0a5a12e491984e301ba24ec5298eb300e201ec09481c1006e046c415883910763d444214a53937e3982496c9bf1259293e33092788a4726fc86b40c78dbe1c4c3df87950fea1bf436486cb0dda148c8e688cb22d227740638a4e8a471bb43658bb713ca148c52945ed897a23f209ac3910ca9002610f80090bda04d25f4c0e324652c7e6258b1f25e62fa2483c907065d3f5636c86db26e538660ce875299c70e041bf814d00ba0232634c15920d530f60ac8a830aa508be1178276983b1b7c83f93cd17f2288c59a4baf80ae0d5c1b692a68c03056c9c643e187c21802594d1c1065d2b9619681f320012b7e2ac91149567183c4b28ab295b3221c1984ad1834a06842894ab38a9e1b647ea4a7fa55227724bdc32d14fe25ec7fb4a7f9c320cb2518c3d12501270616f8ce290eb0cb419788d301d1198643a8661229623e481e8ab290eb452c33089c110ea189c3198057000e465a4e0c0570c2e27048b684ae93830eac0fe830d11e921d643a914b0002185c8d38109138208043418fdb06612706313863f0cc2015c8c24875a006452c30b887514fe27045184a9d86ae2eba518c6270c7e198436f8ad9153a28c4568909907964f6401f841f22122b7a53fc8752006189c31986610dbe30f453f8b29183a0f2c60e93d9083e442463448758c2e1984801887522962b944e0c20113812b96313863f0cc22b645728a3102de2b4243ac6270c6630f453f8c1d02de21d2801c70b2006469c8a5903d22961984000835b20a20cb40fd908b00262c4a801d1a70c4e18fc8a5866100ae1b7c30b802117722b0c1008fc70e260f243d09002a34f189c319866100ae465e1ab8bcca30b0d5c56150998826103484c515187962a628a5c6270cc2015c83fc361245912fe25f8d8a8577156415d4d53a46622b47e249eb86ae27aa6a2c5ab13450b0e161907e8e9b156431a414982921d346a284091aa5450e2978fc0a1873b044454661a18619848a0c5ab02d1373e7ed832e8df748cc7e283ed139119866e786612186015c31f86390df608041ab8ac6a16b0d5c0104dcf8cc2015c31c88828df7373c8614661a186418c330805711c6080431f84d08cc31bec86190b50cc20f248a050b58df6185c86190b50d0619841e48057229616ac3799142a29700fc5fc5147850a459c3678820a28700046f85141a3622a6289cc63917d9448e1869103859a42dc13c50e98a3e2eda861d0c30c66015c1ab90d586da2792861c0012186435486bc32d065e07cc06a8fb79d6e3eda4ffc52b0a3e27fa86ac63300ae1d52862ceb70c19430e02b863315811a3634683ef0c1d42d602b8750a153074c115503b8136062261cc079062d303e170827685bb48a416e4b9198b203a2578cbc70311281625c800106cd1b5607e8c0e8cbb131449f436795ae40ea066c28527864acc32e40578c72015c06686d506ce42a4313903d17210d9e31c80cd00ae1b5457890a90c4e0d9a294d3ed187214a45024e0b8dee000430b90e720f61a0c7524af1819a015c70582010daa42a457850b1876a381a578c63915e1382e30b80cd00ae175436a90a901fa382c6824af18c4e2bc2854c6170b56088448a9405215142b60fa8016a153000430b8683002d427e669909e819b1b540668ab2a14716bc2d88fda85bb08ac16e82c695e30d845c84ab38c7e18e43138af0819b185c02b80cd0daa4b3c1b08ab2819b015c06685ab0002401626a832c819b428c02b86f50c2e033480292cc819b428c8e280570b561bd400080cd23d204742808896819b015c2d580cca147015c6e7c5ab1b9d40ee2d5903a98ff479c63f49cb86c2272a36ac70b0da942867ed918ea13f3b0438c50998dbe18fc3138a9d14624a045685093a12641ee2d6940493970db44e54f6f8d124b024dec10103b5089e37a868f044e1832033d06900ce51a236ac0570daa41ec4de86170d0600041008fc70baa0cc42d78fdb07b526f64de8f6f0c4e2c0249fc6f7127d266e4cd81a9035a284a718c1ad288d291e09b8139006638c24decf6f05a2015c83d8f6f0daa001c02b8a470002185c4de4b7f87b6174a523c62706c22da45ad8a4702de2dfa609cc13011d40be388902ea0ff2ac4360507b9ede41ec83f50978002185c74a85d4a117000430b9090a0ff0db4828c63f0c4e26c281cc6d720711b5636a90511ede015c00380010c2e422c341907f0202424600b8e9528d541fe30b86830002341470385d3076a41fa845c05700024244080908b024e424e6c585af09a9424637b86172071) (ReplayFast.packedGroup 6 0x30066408a8d180232ac6324bb39c2a2ecc6614cc9945218bc50f4bbb99d62eec0858cc3999a3322655c6e11ea127de249849b13ed31160268433120d084e19e8212977b0f7c5d6c01308090a2614484110bc524be25584811d6201fc497499f894e1adc9894999905e19b24cacbbd17590b9e17382a09327267c4cc89a1132626543768f0a984b2fe47e4882f0b723f9260ed1a31bc92fe6336866f009a251a20bcf591e9e105c6a54bed801610125f4cf0f1e2d2f6616083848677343c763840b1d9d0ce619d833d0672384219dc33b1d792f2619e8bac8e7731341e58c248bc7178c39d475f8ebe2f222a0ca8d189a30042a08c6497ab0804870917897570cf47144b23975636241fc8b228b530af42d44bc99a1a341c1f98d088ebf1d7c20583ff1d851d7e3af8eca82972eac5ea83f7179105260a4814a97ab346c6a786571a8d2f3e0868bb31c292f266a88d5b0cae34725ddcce91c292ece20583f91c3d2eae6b08d230cae35aa108c72504212c8e7b88f610cae3bda4edc67913b52c66270832e961b0f642534937937e0cbc49b85b516452c2e569842515c52b165f2828516312aee1428b20953b124c61349df9fa60cba4cec60306910096012893b802603a249bc4dd0db90cce87083328b831b8c3cd87c7079e1704367916692071bdc29880fd1ae9240674a92a0915324ec7b944218f861f5494c842123d9223e0708c448e4312ec4ef83b70aa914f60a98016889f267495044498892113c6e1402b8e4222a41ab8a9d0056240449b836b158a240c44781a117762f645ea851f0a7922a601583570e422f3c54e8901126e0dac562890311512a761ab802b120224dc33086df17922a74390836b22da2b14586888f17b20bec9c04a9d86ae00ac5e48937179e1c8480c8bbb0a360dac56281a119562f52454cd6d1775229649b90290e4300ac9e644bf874e1a9a015c8a50cc21b7c54e916d0f2a1f8c93c84bf11520d5c330802b0342147c6f9402b8e42147c585802b17712a764548661149f175c47144bf8e1612fa454c4bf126e2fa449b8357114a12fc80e86610dbe41e47b983c912761e543f1811708aa28545fc9083183a1094441884527b222a483548a5914a0d5c36f8a4f158206845e685a50d022084911827b07120dfc1cd4a51828a407a527c66120a2229251fca5117362ecc0a29474914b229447194090ea9229649b90191539134e12d92fd22e2035c74a44bf89a60d5c49b8bab114a12fc0108a4e914b2eac36f8bed0f2a1c4c3fa87bf147e22945d5866117da0d5c36f87950fea0dac55d80210df92fb65d59019126d2eae3308bab17da243485188e3022e420466186eb079241fc886c5ab0c86174a5f6cbab11c6428c3aa866117d92eae269893720f22a763aa89370cc229c41e490d489a70d5c8a5802122960d5c33086df22d2201c84087a50d962a745da8bab231e134a54ec66106ae452c8b490810dd60dac886918f1572068454e518f8cc242041b583cb15770d5c55d510d86ae19848408cc315772aec0d0910ca2d3243459a88e30796330a8a5c9370cc24064740c41b121928fe1ab8661158228fc0d092a3179928fe51f8bb6897f096c07184be8fef1fdc74050ef80960496023807100fa0492874c5c10d9e135a6c7c51f1b1d3d5e7ab8f72a1ab14bc87b48f5822e21140ff830d269a191c47a50b58a6244242b3845d2709007e0258047003e0b22851c90d0a36238a850d2691c7e4db40465099800e1c32717c82d1c5e005a846c80f21e60b3282fc0e1137e417c760508b80e201f418b50838cf2498275ac3d91d6a420c669506b8c8e13a63418109213d12fe1ec8ef31d3212fc274505f852a41561c28861122d40ce00a830d1a0640ca76ed46d1b162cda622c1bb23aa31ec2998edc93c3037c8c749df897643bc98f4937926e31141ab836d13c2147c4ef49e186ae0db462285170dbe415444689dd138a4ae40d089e70a4a278c7b9893b1446278282ac35706da19844f289c520a346ac3d5503f87aa4c62622cc4526f921768d7885d15d92d7e2498b5e9fbb3f74047502da5fa45c4801c0db1d2938be0a88e2f1ae13fbe96e8e7f278131164e281a106ae1984840836d0dd6279a606cc451aaa303237dc6f3097214b437d4f4b861a3d2a746d2671d193dd60f081b09e970b1c1668f8b20bd3bce8b8825b21464bf274fd2670212068c8504d058b5634126d7c9bf1ee9218e0728862994b14cc6524d018dae40b23ffc51b0ffd12be2578dae926b14b468046218c66188244ec00d126906760ce889c836f15bc0db4dff8dbe37fa74cc4bd1e95330e28d8cc291ff23fc33648b38de622ca740c6e10e250afe02382be90030f2c4004e6b89824c12438c8f110e1398691c8e98851741fc1454723a4721c8a625cc4b28c9382691c8e9e98db190c6a2465f95da197c3a74a779d0226640d78a769897147ca244beda4d61b2c96d49f39fb645ea2bdc6430af527be031937a85530b341658305055127ae827843f0112470482a421f843e18561828270856f0f3c1e689f28343451415b81a089bf1b747eb84df07b5068630a81a113dd185630a870b13d6198485a927893d740644f54bbd879e2e9a58fc4b9163e48ca4f5c9eb0e161852591c5b71b9d2c7e06e8eb293d7293c1ab852b0a4a278a30ac615034227aa390c51f1779))) (q (ReplayFast.packedGroup 6 0xac4f889ed06420cea1c5c39d038a47e4876931f264e15e45fa8a1918aa2f2c1c58a7c805b00b4197433b805620d44e189f1143e289c370921e805b0cb40f98dcf04021c3410981c506763eec35c86bf13ba004c1ce802b1f6a13ec08689c313e2287c5138a25050a00b24eec013020a3ed4043822e86770cb40f98dcf0e1a084c015833b006e3f3c135825f0d822454962433b89c2071419d89e507820a3227dc83513ce178a19dc4e1073a13ec19d402d8dde00b24cdce0f0216399a49bc6b90d7e09e23b7c6f3126d1c56324822e86774c9c6744213842609a60fe826906761c32086c10d0232042c662410d9bf60434673450d879a265219dc1fd1e96191457d4269806e42dc05282cc8427084c19d832d065e03a405a801304022ef40e2844d0a6a08040f98d4b13ba0e044f182691f761ae4108433b865a08041098bbd06760cbc4ef853501d202d405b80131336456454187150ede1434233499b8426113419681f30402277c29a81e11a96071447c86491d0a33344cd49e7870e18741cd45fb8dc217ea4f2c39d19d22eec41a49e387e243c48da808b05490fa6322917d0b661a1c592433b865a080410985350676277c22681f3038a2eb400b832f1a9602d41f489dd9ae2515456843e984d22fa41aac311077109a61aa84db04d20ee219dc1c5065a080410981f313be113429a8d4b06750d567e783b88677129c47c86491ef63a14714810b13ed084e196820103e607846698dcf002616e410983c7067600dc7e7826b014e01d496586c10cea1a1c1aa8cd10dba25dc2ac84f50dce07141dc83e913ba1c0c7cb883693bb287c2928a10906f1b843f743e98a56149c6388c6f1846306a1aac6c10d0e19d466982ef106e0d544cf8aa9102e0fa24cfca1f06ae27921aac1c506aa0fa440b87950352325241bc3870736204e370861d1fc2474a19dc213065a07cc6e78cd310260f1c2dc81f314a60cec4be843b0cd61ab4207c6b504ed0f1e1e98f9886770cbc0098cd10ede2a0c2dc86dd0dce07cc529897d14fe080438883c7077a0a341da866b0cea071408d84110c2e09a441b840f07120cec2928a0f143e21c63708822881f103c0e283a70af120de41b89f51846284a1e3c01319a21c44541807514fe071428984e10b720f1c20f88710ebe2ecc19e89dd13ce278c6c389e49027084c19681f31b9e16e40e288131932285c219806d065e07cc2dc8c99077a10cc0098cd31a96267c03b8311054202bc11786af17f1267e1ce8871106a267a64cd0870cd5267e2dc83c719d210dc25448718b72046c14684e1078e2eec21b84330951204e2dc8013020a021c03a8089054235d43388cab0952285c597847285df004c6e64213865a07cc6e7801319a608040e2823310260cbc52980c112fa23e43248a7f133e00dc85b80a700ee01d403c915919a21a7409f88710876359427183b5042627dc1aa89f703523264177499f865a07cc1008813065e294c6698dcf0c9225f4009827717e2267c6b48cd110e2359427183b513d135a60438075062d33460af915894ff47e485d83809027204c197435586da0d5452c48139b9e16e40098cd303c2071470a8d4b0dba23e432488131336178c01b90b704be029c03b807905421a746ba8d6923de285c53f499b873a071441a8e6d19a229dc59c899a9027041427e850900ea1c544094e139c26042c7364e1b9ade4d846424e158876413a644cc890f56320a708cb4f0046005a6f9c2a11331373621d8e5a971f1bbc5c74dc5812e37da6c4c5b917f23f9434e4d75886619c2242c4850cdd35a62dc86729acb07cc47b84f512ed35466a88d6526c2287a6b2cd5126c231746378dcd188500264938e910de6352c00488b48a3b2894624851d18e12d665ac8a289ac710e488b4d61990e319c63b86ef1045356e1e88c4e9a0334046a34d5198c2372c6244a7f94fe27dc6a8810b1cfa0fcc73b4d519c3a0fcc7104a7f9c4e3b447418dc5067a042c53f4d4fa1fa14426a6c32d03ee4002109cf7f1c4e3b447bb82131ecd136e26d8410982f19443248fb515c920de2338a11106e305a603c3cd079e301a2bed0570af92f3e2968f731fae3f125ddcbcf177535262968f73076a3f12697d0dd1a9534b62dc86db120e251c29a893e9a53488c63e4d1b950a31745fe8f5117a515065ed8ddd0a81180e68d81f31a8e17bc30182769a3709e42fe826e980330045ed499d9722277c4ce4d0f9a1e143a285c50b0a2927a60a489e907cd333e1f18148997726fc701450b8246142a655c96522fa46d25f4d0cf2872144a19dcccf06760cf48228caa881f2fa465d840f082a3c3265dcd2d080e34a25f4cbe91a5d136e26d83de89e713cc65d49e989c227a2585cb0b15e91f7e1da8fe88e4b0a340a4441987ce432c208cd1b0822106420684131a9108463ef8725244a0842674cd4d19d20fe42058f289a9b3c8469b83ff1e39352e2d98d478b0e3ed400b4d23a582280268ec5b302d1346e2088d1b081e101c6b24d1b9a9a10547a94d0f8112426a686cd0d135b26d429289ac9a1b14ac2938ae8999f389470d8cce882f01842564411882e1044204840b1ad110466b184111ef534263438f4d22f9341e2d885d899d334e41f98d3c999b042c7144a17809a0edc6e749f793ee285c24a89f499870b8c2fb8c629957119c5d8883713d9) (q (ReplayFast.packedGroup 6 0x2e6a098c00320320cb40f9833b02624374483438f9fc61024286433b865e078419d86cf0dc21c4c3d080c118e60cec36886e10dfe1de451f838f08133f8c1ab84f2871f18cc3178c4e86672ff45e98c8106420cca098c013001e04c2134c013026310ec6e88e5a82330cb410081f303c209a4001838f264e046409884091c222d3c0058b12881337fc2a087131a361efc9c98c3b177e30c45f587a914dd04c619681f302320a9c1c7932704d208046ff81e1073a0f8c38987bf0812119c9f9813109e61eca233cf2309fe3ba2204c269065a0784100838f264e04646ff87130f7e10240f980030a2e04c42da832f162603044a4895f12f104c6134832d03c208041c79327023237fc38987bf08121bcc09884c10db910266ff84091a523202204c4f307d324f48fe8c84826337fc2a08d1b09e647f208cc38f0e1a0cb40f980030232311464c86db0b720cbc5899305121625bc490887f0f52256a08cc38f264e09a4386832d040207cc0f0839d000604c408c859f0b722c4c00085fb12f104c6196820104d20f8c38683e9071e4c9c0f9839d000604c42dc832f1626278c097807100fe12a46744131871e09a419682011bfe1c4c3df806d07c61c341f4932703e607841ce80031932025c8da8907002610ec21b81631a3615e4279893d19d236d4544813124250e3e386832d040207cc134839d000600ac1f48409188a326436d86d70b720cbc86d8b1313c64c14025804700f601f403f8001025215d4337846704620e3ca0a925d0d6e2c7479f44098e1a00ac1f4832d040207cc134839d00060e3c2f681190db61b5c2dc8b1313c604a4288411980da08041f183e903e6326404b91b5120e10dc2bc8ce91f9e09ac36086670812312c3a0811888133c8c79a84091c2d17b619682010e1a00ac1f485170dd242048c88627232d15e625486bf0d7201dc019822e871f1ba44f3838f210113fe39d84f309f62b12173c67105ce19aa27dc3cb079e307a279c3cd079e30421c5d24d19010cce5fe921f165509a680c8002842722ac1f08b390a51070628e8a0b16b1046e36d809719a504667758f09055e36e2016c5a10bf500960d68a188007000c0128037216e1cbc03a92cb014e00b419981fd040209ac3858bbd07160ccc59481e1023220d408d411987160ccc1098269038214ac993402d8006009401b802d00f24b2c03a807700e20cb40f9820104d6097c6e78cd3002622f427284e3142e0ed41dd81fd0e1604648848cd08233095408c867121be00ac60093d3264e239432a402d805a0ccc0fe8025006e01d4016833304d6080405392cb216e1cbc001838b16520ccc0f084f3106a1c2c08dc993023639b46dc816b1c8d13ce1c5851704d10e2e1978f9f22b109a6199821304d22ef4236426987c60e2c0e04213902a04120e0c99b1c261024706810b1cc5046e2798cc8804b00941978a7f137e000c0e0811b01d224ec05a915907022a0c0cb84fb0b39046e001870b004a0cbc06e89bf065a07cc00181c119a6138c7528fdb076a285c45e8201228a046c10983c904d2430466885911db109a62ce83e70ab2185c32485f3223200ac5138a29143e24a44f6411b804a0cb44df81f319a607041978fdb117a08048a280dd09c63a941da8a1714fe046c109cedf128625ec3c983e70c9217cc88c41c1804a0cbc196820103e645144df8003005a03a405a8ff722b2352c385810d810e35a438a4025804a01ec03881c10252043408d883906ae2142086c02500160e7403d80710382084c01680e8804b0cbc1348bd504d224ec1ef8003021a166c01244fb9fb2144c47e858721f10096086802504d2277c00180e90b2202dc49d89250a263fa4287410d804a11cc208826900061c2c32485ef0bf22e42012c269004a36840fe90e0804b000c2cc8024818f0fc42be4025865e09a45ea8269004a09a406389df0006165c4f2846d08c62fc430191b4818f09a47e9851700061c2c060839d071604340638a0722a227e2063c0c709e718e43198a1c87170e6c9938633018d09a6197802d000603742f684e304d240f41ee83b50716415c08c86fb139a27a43858648871b3cd469f83ff1e550e2e81e80dd005a000c1ce8f7304d2352437d838b023620d438588f90c92350479684031e7d0e2e84d90ed0b3a1c2c860426987a623f2016c52d000707140168071137e085401b8213000604a403f807b038a15d4134810d114e0e44915891284d320e4423883b10561ea442142138252011c0248113106a0e34415411982e6413a016c269042600b47d1802d04260e2c1ce81c5023200dc05283b3889a0ee208cc39d005611341d9839d038a4c9c69f81191cd10ece41a844d138627c44f68a2719460eca1c5c02d0a690cee37085fb0c5e1e6c27f87c70b8d00b6109802b038a1c34016832d065e3fdc4bd8201018229fc09f8077006e0cec08d89a11432287c37087d686770cbc06e897b010e3344196807720d200dc1848ff7027e29fc06081f30056071428b876f09c225f413b86b908da13cc5dd89f9134228642499376805b0cbc06e870d005a084c0e2838b1f7615e40f982011ce2334c45e84fb067515e67dd893689f71c44082811a87170374060870d005a0e74109802b038a0cb40f9820119a60cec1c593270236266c01b8fcf04d61b0470992c508260ff43028f2a8677) (ReplayFast.packedGroup 6 0x191430b839a877f3cbc79d83ff1a850e6e452936f1bfe0e2c279940d054329c4642406b80260054989843717f210ec03541fd8c8a07f2035c2a100ee021c03583be8677191c3228617264e0e1c1cd936f058a37ac19d44fb8b42179c8e785c28897313455d8bea88935074a0f43f78bc2177c75d43bf873e230ca38818485c32ebc93c410d800604341fb82e105aa2b941da84fb077e1acc23143bf876a31fc23142e180060b841d5cae505ab0b5490a42e1800604341fb801507824dbc1df8449002a1b141d588a5264e005436283b509160e7400381311e3e3b8c1f692c50d3e433c03582e11e4236d477f844b055e2c52224d14d193207f60fe94911e950efe08683bf07da1a521dfc10d076a0efc1008786877f000c8148523021a00548fa83bf03fa06c21dfc523000604349b7801523ea0efc24584a70a6a113419c809b149218142244523821a17d432443f7809a0ef4572410d800604341fb870d0d5a1acc234936f2052148a1c5cbfd17a62cac1c58c42875b39b41d68f088a831e6c54c91670f8e133a291d0b728b513ee05e874f09f32b9423fc5b9081f237c6ba43f7800640a4001810d009a2b9421988a5076e4dbc993870d073a14d42268f231e560fcc1fb86ad0d663ce21fac07700f21a721dcc695128e199403e8d88821b000c814800307720e741fa810d081d10de2dc8c98881f4dbc00383e304223eec078410da6de1abc323844d07c611cc01b807902190fd61fa840e88330b8418b440f80060ee49b784a701e20f9c1f18037040244bc8f343f580060ee49b784a707ea09ac19643f588e640f41f143b980064dbc29a42eb87720bac60743b98d3a30e4117430987364c9c19d8149879e1ba443c410d821a129c25486af014e084208cc667054d043623980f10e5e0ee2001c003023226fc8a2890702920fd408683b510b504be61a93f2821b0fd408c89bf0006241c009812f021906fe01981bf0275059617d8ba8825f14c4884816519a1043608c89bf00060cbc4838015124e004c75983f50292030481e9019228a0c2436b86e7119237fc1e4810d1f5604bc019812102ca144c6688559257604542078419289a008220cc02b0a8213643ce879f1f2e1ee466e918b0b01103e14e8d74821b000c08c9145137e241c0a48309065e005449383f5002604340b28cd10a9e141c09d93510b2611a20b2ca8302c904361fa8119137e000c483914502920c2436b88c907921b9c1978015124e004c759851709ea04342a78cd0821b04644df8003120e00544be83f502920cbc060903d20324514043810d18d225ec9898675083249e430b840e8833106426c879d1f2e1c143818e7b0ab6311c5e54419987615042ad8c3087eb052408c89bf0006241c0099145188a10c44bd808719a10c2695f8fd710b50526184870b029106de28f879b0f8e0d5c2f94149800604641848149137e241c1de8013036d0ce620c90eb04ed06de8848cd1218206da0a4c3090e16000c08c903d20320f8c184832f067226fc48380130292084401980f1218212ac668847b08fe50ca078c0f10e820fd47a983fb1e910526097859702910ce608c8003207a26fc86b864886230bec53343098006046481e90190e1a4514036832f01820cb44df8907002a148c4be85ef061246d487e86e709f214241f583111f9e10dc36086751bfe0ce42f683e30eea37fc3ca8a990fea13ec81a8c0a867337fc19c85ed8bda008219ccdff0e3a1e6c1c487c7067217ce5d38bb71aaa2ee2188c27702760c4472493c8861317bc001870d207a40641f1832f065a0c240978fcf024210dc36080f100421d041fa941507264d7c7924437865e000c0908033025e2fa2078c0f11c2d0c262f78119137e000c48380150e1a148c4be903d2032451413b8309062225ec2dc83e3119210dc25481488bdf04644df8003120e1c34291903d20320cbc19681e1228a09ac2f783c1236a43f427c850902763b844bd86ad0cd517be1f185ef0d7211ca2f7c617002a25f41f180c10a2e048c35c85f30ebe2ecc2f7833d09b21e8c3d287c70ffa49142e48bd28be70f8c3af8bb3067a2e9c5db87bb177d0ff6343868f12f503c60788f4f07fa3d1a1fac40707ea3d9a2f7c75f17660f3c1e58bc8889323e41f18e171ef63d6476991b508922eac4ca45ed87261c722dacfe3190515e617d8f048a8330ec5378caf177d04668a28118877309b41dc4511959e1a5432488f91e85143633c8c4e88cf192447c8acf0d2a3d7a199d473058d0b9e32488f91b0104c627984fb1885046608c870b026109a60a28e40826340f4001813104d240646229243065a241c0f985b905cd09a60158119203237fc9938333203237fc37f87790e261efc015832d03c209a46008b4f0a62332a134c7ab272618bc52a4131a07a09a40018131073640646ff87ef1f2e119c27fcbfd1906215c63e446786ae2f349d58bd084d304c41cd8003203237fc134802b066509a6001813120320cb40f9846704d200044bc85d71271119e6ff84670a1a13fc89c8d1a8a1b16cc28f89791a8d13fe93c8d1a88cf2f945348c2b1ea22eda1c7c6e10e261eac7f187bf079e3032134c269120d04c60019019026223e419681e1071d0b16993851f067504c6001901902621b8401587130f7e13cc19681e11fc647f41624409925e333a19dc3910726)))) (q (q (ReplayFast.packedGroup 6 0xefa2efc5f30bbe0cb40f980bb000637142fc85b91f4e0f1c19780dd1fb62fe4023804d0d6611a21e3c70b078e07cc19780e9054e17b22fcc1f30dee37141a483450b72040410a8e708beb373c2dc92a08be70cb40f985ef0006177c02b86f71b8a16e45e7832f1fb6375493c45ef865a000c0f980bb0bde26fc6e2870b1a5917be196800303e637142ef80bb054e17b420289470e1648522f6c32f1b8a16e400585e3219a163469645e1871241122bec68b0cd914a628b92788a47003c1ef80bc881f251c207801687fb0ff404b4411802e10ec4ab43e197f2012c4a38f65002d02ee00180bb0a46000c05d8411065a07cc1f085290af3003c2de92a08a530cbc0f984f981ba1bdc752826687c3000c05d832f04fb037427c416181ba005c7eb8e928177000c0b086f5044206841a285b301762f0c10a88fc82c3104413e89ff0006058413e8057065a07841f044b796723a7404943e18f5617ec2d0836d14410cfe552918284fb000c20885170dee45bc52180fd04fa085410c8e0721fa005a13ec0d50afa0cc20b0c4110a2e000c0b089bf065a0cbc0f98dc5124e16e449f894682c3104400180570bbe0cb40f081f31b8a167c2dc816115ca17ec13e416187c2000c02b84110bbe0cb40f98dc50b721b6c28b85e1067e05840db85e319f90f8619680030dee0f8419780d9096d0f8600184110bbe0cb40f98dc50b72078428b8ccb0a5226ec455857907c1178e05b893e8bc31b7c29489bb115619ec9b245df8006164e19681f3065e03548b78dc5042a251a2c0c1f31ba23734738457d81ea231c12f81388a47068427ec5b3254113e60db92a089e7251c950433991e20ce2063c32d03e60cbc06c9243018e103c80044b79c9e23da238c20f086f16842f4442194020fd42408d5c88231024001440b8cf63de2204c05724f10ffe248842087fb1b6c54843c785aa13e21ded073077a3e321dfc9bf078e3f6a1d8c3b1096d0ef613d813f12c105ce0b99366835306a40d78a7c8773320460f8c7d28f631721d6ca8d0fae31d21d5cbe30d022de440b439b897222f44f942e79f160b9a0eed05503ba0cea1c5c6e128190d568da913b2406441a19dd38d0546245a19cc947209101ce0e28a7719d639bc20580728547021c15188608613156433a8e3685cf085c9cf42e1a24e4e7a162d1b5217a19aa15bc5a31e3109ce10d8272804b00944d042a7a36a278c00a8436851b2e5427e944484cf145c87b42139532112a0e0cdff042607020dbc5bb018d063ea2f831682cb4afc00b410d97fa0a14595410b9cea11aa078c02b0d2a4c9c17340c7928e0ee40258bf880d746d44f183c107d62802001c06b0e16000a004cd7d1ba21542001c009018e0cb41978003205229fc0359341040207848a2936f01e222944bd8077006e192447c8acf0bc60432078c0f10006031c19780d9065a26fc4a3902900d64d04100914515ca4dbc004864911f20594989810b006e099c96583ac82170cb410083e303e625f413b89c1021503c60638003065e036419689bf128e2b94004902914fe01ac9a08201228a4dbc32488f902ca4c4c1f180f1133e0adc1d48e7682174514117831700f202b4392833881e3130c36e85e31f76042c0789203051a1672078c3e301e213d438082a68217042c74540c78012031c34a8003114a0e74993903d05cd031e001832f01b20cb40f9800900d6063c5728fe50092011c04b81850db61b5c063418f80060cb419780d9001e039410081e1205245141ce8009182e23e40b2818f26260f8c0db8f2483fb159c4bb41b7826237fc0db82e0831f0b1418441799dc63a8c1588db482cb00240fe410d9452287c5038165138500260018009137e0cbc57280d91f690026035800323fe45141969029065e40f40f980d9140605e40048ae51fca11c4023807100fa061418b818f1bf247d4086418f80fa01ec038804b0de615f436d8fd50c22490c12f84088013003c1f6800882f3000c19780d9065a07cc81e91450de601ac60b804b001e011c026807d00fe2fec0bc85f5021b063c452810c82f315f436d90df1afd01ae035800326de26fc5729029065e29fc8a2801b0b7205e433582eb15160ef429a851285d70554263843b0aa9042e0858e2c854f38ac0858e868543022c89441fd87ea00dc175417980d6000c814914500360cb40f989bf15ca07f438683fd12fa05e421986b30d6a11a40308df882f301ac001914500364dbc1968201205214d40fe870d0d120f8c0bc92cb006e12a4208417980d6000c814936f089a14d419789bf0702338c0bc835483fb1ab4386410d80960e744c588b91242263c99391d680d7000c1d5914500061c34003810d03fa01ac4529327002a0e7415382a1079222d49b78dff07160cec94189ab0a46168430e88fa86773d0c776861d0896148c5ff42a1802a0a9c452839d26de3f1c993838b07fe22d494189ab079e148c30e8f2480d7451403541fd8e1a04341ce80030c2e1914323833b03fa01ac452839b05420f249b783b7076a37fc1c586b908d2018427983bf250626aca068523965a32149268bd689e709ac9dc803685431c341cd8003002a07f4086806b054e229419d86470c8a185c1ce936f07160ffc4d583cf0d72118c1de8f1d19d20a842f282651d710ffe7938eed079e112a1cdc0030e1a07f4086806b0c8e) (q (ReplayFast.packedGroup 6 0x43fa0f9c35317ad070617193a0826b1b7c3f3412b83ce17ea086c6db0cd5031e19681f71b9d02ee1168cc3055901ce6698718806f0d4c56d4003800600dc11086f3068a08544dc8036807b18bc2e04037806e02ec01e89bf0006451481e832d03e61bdc6fb807326de098c6ff894721a20b3c4e88acf10b20e2438e4073807a26fc001832d03e637dc37b903d228a00dc0398b8722423a9442d4073807a000c4df832d03e637dc197892703c2030481e9145006e02ec1df89470bf2164c7cf8101012209741308385070245d413d8669200e0e241cc807320da1b02039cdff1ae6201c37f879b0f4a1d743e382b9009e01ac6b081c11aa101ae02d846880cf0a6482a403d806e019c035800320520cbc81e832d0dee03640f9803d0e160b5480089270a6a37dc75292bf21fa19546a7944f08d6127c0819276807b02ec0358073065a07848a2903d1bfe031c3898c890f7e386c01e40c7a07a23e2039c067000640a48a2806b006e01cc063403d97fa31f45958c8105f600f2035d36f00cf000c033806b207a0cb42f78bf7000501ae001806700d6451401b859300e70f1c196406780d6000c8a280bb0dee0cbc0398d9f065a043410e826100ce013403f8001042a24844c5869f0269019e001832d03e61bdc01b914500ce0e6c7ed8b1910aa1842086c003065a07cc37b8037228a0d141a48b11042a41a4033839b1632127c146846a80e70cbc06e8037000609f403580bb09e604ac6ed8981124225e44ad896f0dde0e44438406b8006451405d806b0d2a2b3c37b8d9f021a01cc19681e104021c4c3f787bf1f2e13fc47c8212821b01ac00191450dee367c05d8acf0d2a00dc13e88f90c923bf4950810d0b3e0cb40f085fa84fb080477942139c363222035c003228a164c37b832f04fa112c10e868f0db61bdc07480b3068e0e840d2806b256d059642d80bd02c9052e8298712806f00dc0a5832d040207cc8a289bf15ca4dbc05d80031bee16e486883c082c34ea487a81848297052c0019145006e0cb496981f303c20cbc060903d26de40a405d813107c60fa42008535089a084c777414b806e052c0018593065e0cb406c81f31b8a48544a3414b806e02ec8ff870b207a0cbc19680c103c20a0a01bc0bb006e26fc196832f228a07840f9820101820ee46e880030dee37dc2338ff70b7a43f40a58f9f251e145c0988dff15320bba0a5c03700061bdc19689bf03e637dc10084670b7a43f48a289d11fea2e1c7528ff7027e44841dc8401065e030403680bb2032058489d84f7038a445c1a4850b123a097c13081a90512052c64583ac88cf00dc001832d137e07cc6fb86f7077223dc0ad83850cd242ba1e0c3e30262119a1dcc03700060cb40f99145065e0cec4df8dc50b72373c100905504f603040f080bb1a5a1c2c6ff813111f2178c3cd85b516561d6c7c342ef8bc6310a095c4bb11e20bbc06e88fc806f00dc00183b9065e04ac81e8b870a2a290c10c821d078114564a585ec8257000c8a28037065e01b406080bb0772130481e859302560f8c0988667054e37244ae91c08773000c37b8037065e03742ef88f10b020cb201bc003207a0ee430283b9000640f401b8bf68897000c4ef834887730cbc01b80030dee45142c9893b065a17e407489df043a02dc8c18aa513c61452095c0bb23560a0a039c6e30896326a01bc0370006406437b914501760cbc060806d207a0ee437080730e16142c0d485f30b42187409545f397fe2a2448d8c6080e71a5456788f90c922f3c0e2850b03523a2a01bc00320321bdc05d903d065e2f3c95080c101ba167c2dc85bb128e0f749638fe500e200042548037025601ca1f4c3b90dc20fa21dcd3e307710a0e6ff87950f36205c3e384ff0bc60a0c9b085f28d5f1b847f5469d9be6022c691468f843208746f94667838a113429a850b035239ca095c6e1100e1e6c3a187c71bd2306c5328bdf025630522f9cd5b184d178e403879b0f4a1f1c2e386cf0b42135c624418f80963e2c4a3818e821b0434640418f831e09ba2efc9eb257e413a285c1c50a150fa67f083e88af30a5c199450b938627e44d08f0114310e3e336866f0b7210f205dd145207a02ea0d0c3d71fb502ee05d838f0c8a068400186f5044209021c7c0030dee0e3c197832d0bbe3fdc05a89bf03e6005c95f80bb21a20cec4e883891d4a015c285913b04ce33b2285c5df00060e3c37b89d107120cbc1968ff7016a26fc0f9801721fa249c02b8f9f251e142c28b8cec871f177c00180bb071e178c2f9800d0af117ce80c936f0dee0cbc06e80671f7621542f983d30c234afc23545f3802e39c410c85f31f79019e19780dd26de1bdc47e83d308da0cb4834806704c22c441a245e381761c2c00186f701760e3c2f19029065e0364196921511fa07cc49385351bee43f46a786550d72513c0818fbb27ba1c3a2f1c0030c2214d4197893b0bc603a232ad2bf0c0d18462ef80030c0b17bc19646039f3a3f6a2f9c6bd04dd0e3e00180bb071e1bdc80c870b08120cbc06e8dd511fa3f5c1334401a8c64484884438f8006177c19681e10bde015c200838f13fd17be0f9916f148603f410e825f21ea04cc5c383c08803420436486eb0bf610021e0c6f722de03f410a8aa51bee249c00b83c10a2917b6a3191211cd5177e19681f30be6177c19785ef26de) (ReplayFast.packedGroup 6 0x1e8c295423f865a08fa36ac3d109ad08fe11f86df0e261efc753894e847f13dc11f87e7000a205211fc4f706c21d7c02b92790a2e03f48b78389031e41bc33a8559250a1b547ec823f0cd520566a48b408fcf13dc27e8c2316011d7e02b875e8f7719d49d0462d87223d1227bc62d09ed1ece13d93e88c5b000c316890d0f462852316c70b0006220c50a86df0f2a201c3f18799184641fc01585b30c5a0f3436247a38a4a1eea3cec5b31a1108de2d087bf0f8a08dc8e94785810e0b942be478383d617ea3bac59f0d891dbe781866c8ebf49e428f929a8e8351f45a4473b8b762612397c00300751c9600690328cbb004c32e471f80063daa38cc2031d191c562dc8d74897b12f445e470f8dc6451a380c6e314611bee9178af08df326fc477428d80e22ab20c8c28d217d01060c880408d7b35f44bb4479811636c20cec479033919563238a40857f027c15f42f785ee299a2c0c8731b5610f216ec0d9066109b614c913110c23c0c4cc4005865a09b416e8845024e16ac2ea80050b02178e5a085fd14851606002826d05ba0cb44228ce1024e16ac2ec83c90baa0fa41b2851f248a03f43fa87fd211a1e7c3de84d9018204e40998531034e511c9d34529834e16d216ec00504da2c0c16e436791e212ec1b34419897647a216ec26d000a0cb416e8275024d0d4628f83cb0ca90b76002826d065a16ac1f492790bc6176213ad0630c8616041108e6504ea029420c426d800a0cb41a88529000e1af414382d31602275c13686eb0df2253c33b82dd109d14ae1b0933e85bb0b7429546f98a521a7c00245e38bc64fea376ce7f1559178e9a3853101fa0f6c00790b085bb0f5c25c852d0bc5088e11182dc8d8b498439a85f38cea37d21a8c6bd0d8a0d44295c32d0a5614942f946c58a520014196869c8d7b14a42ef8004848b0dac122469fa8fa41ec48045df8a5e177a34ec2d109fd1a3e2d686711ede318a333c51f1395195636f87950fea48fc37e4605a722049a064cd231dbe15b42ce84811a2d031626c9309019203144cb45298a520cb44e5851f06a117ce1b089ce8a530cb41f486110a520e242f983e90e1649e422486f90dbe1c72224c51f089114a6196800507d214a43028611a7f649e2302c1fd0bb114a600283e9268e3fec07e889b0a520d6a2fcc0fd0a6204e22f9c0050f0e4d1c2d6947d1bed17be36d81da8bdb12e41eb85e3927e24022efc4b922aa2d0488385bd87ae138a11dc64f047516d607e81328b03190c7644515897214bc37b80fd0f09139e25c84e722f513fe91984b90a5a139e456893f01cd0d6e84e928e847740e42ea41fd81fa14c4682418f8dbe1ba438e40f78dee4bc48c14005865a03dc9a58357000a03dc19683e9114a1d4459a8787031e21141e48883051607f4729823b121907f63a888451ff64d1c1e488e3114a51f40fe84fe831f0cb47b18750800b001445280f6800b001407b832d07d21e1c1e4818f09ce14543a88b35121a3d8c1ad423b84763e4228acb3b203a149451e44e7831e0014729835086b7220c74b823b25460a2a1a8c3e924f1063e3c383c9000a03dc19683e90dda0d6c1a8818f09ce46ec3a88b351ec61bf411d888289cf407429289ce831f0d4437687870792001407b832d07d2001c0c786fd0fea1fec3c1871709cd001607b88a50a2a03dc196947d0f0e1d444e28e97203a00143c393471d2e16b42c0869c800b238c1e4800509ff147c27f4593853e06f22c0d47d0f0e00142d68e971ff64d1c6f9808b1cfe36c2002c155070200144748d708a2b001c07b426d8bb2400c593423b8ff61c5c3fa87830475063e1968e5681ef0cb408b826d031e00ac2d68f631d2e145427989ef0a2e00ac2d687871d2e0b141ea83d928fa0cb447f83ad0526005c4e293af01ee144c2b7856d011914560158e971ec61e1c13683d9031e0f242d6832d09fe13ce21a92df10e62804246808918d50f8614c88fe80631c7c018426d865a045c136818f00561e1ca3c85ad065a3d8c74b93471ff613cc2c084c107c20b32279c02b1a4601e403482cd05e241fc441867b28b909b61968117005616b40c7878707ae51f41998297002e13cc28b9479225e0cb47b18e970a2a348c03c8069138a0b34136948e87c339fc1f08a011c0a02240ae85568b0301a41fa83e089e70cb408b802b065a0fa47b18e9709e5063e015912f065a063c32181168a2b332c386450b8de637820c7c02b225e063c32384f7865a1d42173c7830fb1063e19684f7031e4c9209ac71d074e04d20c7c4f70a2e0cb4015912f0f0e16b41f486df22e20f5c327907f11062cd433d818f1dce24320c7c2c524660b9c691808b00f215b44cc8513169a02cc0c742e78972332c8848dc91cbe0b9c4c24421886a108496f44ffa0fe220c47188d123e63e4227bc32d07d213ce92287f31f2e1fec38b907f110612fe33d84bf241d139e015890d11062cd411dc7d90476134620f84d0844748a41118ed689a319d48b14467a1660622225c51f26111006a3e802a87d3185c8978660878f0dac26843c181b207dc4438ea51af21d3a1dfc36b135d0ee695f874e875b0a5c47f42ef966236f216ac00312e10ae674a8df0851b000c8644289a36a43c433742838a5e139a13eca3515a6015454f4263800621d212ec3d510b508b6001938e84272b846b742019fbe))) (q (q (ReplayFast.packedGroup 6 0x9861308b9f18f1112e10c80570d3a112c23286eb2102147c6e0902688cb09bc63c444b8dc20f3c63c902724f219ec2038cd488530d841b58aae85cf1f1c370879a8433015c10c901d05ce4e9c062836500ca146c21492450fea29b43e1879f0d9e0f3c2e2940303c20304215442985ce088e7b5822314850d1e9388309043a172a184c30d235e07c437b830901f2064c83680131fdd0c26032816122dd0b9e10c901d05cd086602b8219274e0d1c16883650a360f3c374924529121fd441487c30f3e112c80784d90d9e1714194916f07120c245a143479ed608fa10cc05704320034005800f258e2d04308421981fa1bdc041805708521194386830d0432290c07c8347043a41b41c48ce50d81086604184290e1a0c3407e85e10bd209c416382191bbe17243328df68bc3015c07e81e10f56253c04880fd05a210a402b84650bd6172433a85f10266097c2f093e08be343d48b745eb9a1636cc29191828bd3087430a45c99b4a4c4c8c18017098a148e1d08aa50112347a232c2d127f510a61688057047e07849fd8b1687ff45545a084890a5e145465e819927c2097c82043c18dfa1fd43e191d31ab209861b08b5a8107020c13085bf1fd9098637b846507fe0cb40fb81e1065e020c02b85bf0dd217242148d2f089a177413084f70a460f022eed219115e378a2e6c6f7065a07dc197893b13be231482383488b9316fc06e864d1de24a8410a85f1109911961ff832d03ee0cbc38f916f042a380c49391ea87ff020c093808307fe015c2df850508ca19342dad3a706ca4fec1e786e9248a522c3fa88290f861e7c2d9868725be112c80794030d9e17141948b428a0b178c32644658106015c06244298b7e020c32643ff810616fc32842618dea277c2028b3f016e17c436e40c585ae4e9c3ff83648107020c38585bf0c920884041800300ae2c6c4eb80c504c20d464e5826f8a3e379a130c6e90dee015c68e8345129e0e241ff420f82022cfa062c00316360b4c02b8287018a08fc5cf89cb0a5a113a062c003050e0f3424a85bf03c207c42e487c70f861fec3f186a50cea49145cf90830a2e272c4a78d531caa4462041c00300ae020c10793fb04c214ac4e58535079e09bc322830d160219742d086eb254652243fa894f0f861e7c2e281e1235e0b1c50d80c5052e3842137c00300ae33044eb42618006083c9fd80830dee015c2df870d061a007c521826104ca08744f791af04de03e450d916f20da071c1c485b5240a342c2ac83df011e118a137ca430e1a0c3413082c71bbe086410e85bf0006007c107916f1bee0e8455286db0b7202249ad917e841f020c001805706a20b4c29585250e1a19141868b01248a168437587fb0fa210a416690b704de083c10e8219152e17ac2f4894f07ca19d450d9313002e0cfe080833f219910a600182d30dee015c0f081f104c248644a788e50b9a005a1a8cb4122aa0b442fe85048107020c173c05700061842041c3510006015c80e852b050e14941e680830006015c2df864913ae17741e686210926149437492450ab611943c687f508520b9a1a8c003047e0984521823f03c214ac1a88286810719140418b0091d30a64421887691cb1c541e98433058211aa44dc3a11135063e5b68b690cf6063a1d3ca91290202320c7d45d074e063a106d3c10866013403291af1a9a083246fc79d095d23262d9917d0d0e45343f3805d085e2f1a463c3d30866118a461c5bb0cd923060328be123a922f614b8aec91730a4c938406188d219ac33880611b2922ae0a8838485d70bac23f48a783e23f4468145d7a2ee1b6c2eb47e7914a1f9a416c21b04151af64b586bc8e7b12f473c45e78e261cf42fd43ff8cf246fc4ed83ff102d0fce92287fb0e2e1f443fa87c30dd216843098aff0cf60fcc2f342a5811610bc41682a4914b05440698182905b10bc24084628fef3f341cf47e7a62619b414f80168baf10d496f8e8f02aa30f44bf44eb930e20b209ac633026a000c9be90190fee50a492241359d020d5c27585d7149e1c2c44186e124660d844e2802b118204d48a18d910cea0a7c33641358dd204d22ebc6e10f2a205c2eb88e30e16220c1b0802b1666215c68e828a847b05148e84093847a024a184d045061248122f2cf2d0bca3afa1dec3bd25be1de433a87e690ff0a6498788cd06fe0afe15082be90f310d401184c1257642bc8ae819f10f211a403181150d16344243cc6b31a2241b2438c299273d21b643684a090ab12c427241ed883e07b2428c0231085211e33a9118908710d4439912b0db62632349c2991cba1a4c9cf4729845a45f2275c4eb0e52000c25ac3570969112e1e7844a89d718cc3948003047e07849be8b171fc6145c1e483d1078e038c275483b865e08b482a4839a3a633d43e047298e522cd2141c3c905051ca6319823f03c21ca21a8c6e9079a149443c423f800a08fc1a8883900064cb241cc005047e0d444c84835883e20ae13d867086a30cb41a848158dee2f3a3f3c81f188d0d461b0823f000a0d4436f8a4516fa124c29293a286a30d4411f80050eaa205452b435186c2001411f8b670eaa015c1a8475f8432290a11fc32d047d13de1b6836b135108fe11f84f70ebe0a1c67087a396360b423afc23f06c235b45a9423f865a1d7c11f84f700ae18448aa855916ae41ba3afc32d047e) (ReplayFast.packedGroup 6 0x63c04c8b1b00fa01ec007800b001a26fc29880fd258e226c947418f8132020c58d8001001e002c00692c71682063c4a440998756026437b80fd0ebe14c48b781bf206215b42898fd907d63782213c3df08c50ebe5cc861917250eae04c870b16360eac04185bf11f2000c1e786e1281a0c945c943ab8b7e23e43d180831892313c5f586ef0cf6215c40c87c508e2290a1a3c3cf064b1b847f1871306521efc3d090e8831f0f3c370940d0b82146463840998132078c0c74309861a0d1a0f1c61d079e0e2a0c7c099079e020c58d800318e22e4c28c842680df191403740998f46020c3868c3b0b7e2d5c04c8131031e0c3458d8c4908ca187437783ab0e0e313440e83090f7a29bc07f81ad080e16120c7cb5700062dbc07e8b21146e07ac6248465127a1bbc38d409981061e8c3868b571876000c5b780fd0d4208cc0c782ab163631242d0861d0dde29c46118c4d18220c2453781ad08ca1c1c40b881f103a1f0c3b887810f7a17141d7858503c20c940f1809914364fa45f544658ab2156c94b8c3086130c3445c8308831f000c5908a37189218740c740c58dea088406244178cf63352152d289054a105c7ff444f8f821f0c7cb87e3097d112e5ab8c870dde34ac3838c2118cd109e3708a990652150220dc79b0fde1c5c7cb84be880b3e1454e8c7687f3486c19943f38e4a005a0f8c1f117cd0e960f591fd0f821d8418f828527d109165c28b611c6229320f7c6e1031e5034596418f8dc214fca068b92810716fc041818f001a0914103832d048a07bc093424583de063c00182d283df063c00680830b7e07bc103832d048907be041818f00060fcc3d181ef0a3e0e942df800d0416011c025923d047e376c84585311b390fce00180570c22063c478807b0a290f060f583518dc2179a0c7c18f06a2000c1f983c10106015c2df836d06d621d437b8003097248cc7b980dd0792256453889b287e7063c1a88003010616fc196832f03c237644439321214a075c37480570dc20db41b586f7068a0e2438e87ab0cea19b44d943c1831e0d44001805706da0dac4d6927886a3063c09383c106a20fcc4e5805704dd0fce919869d0d62039a1a8c18f00ae0d440c783c100ae1b842968f73079250342278b0087db1c2c4eb43c1831e14ac19bc05708350bae25c917505d6054c690418f810616fc0c7824194860866001896c831f020c0c785bf01d235b41b2418f8b7e020c074805704322c6c385927906c2147c0c742198b7e020c074812580ae1842074c0e905a208648a140e98972407437b8191047d03163228240816f06ec070903b1949020e19b804b016e03140018125018a0cdc1f6807d065a000c00582150fe242a486e805701060cbc038905d0dd201fc0238049016e07842df84f7078203a42ee870b030a145c3c984da878302dc19b800f0b7e3fc2092cddb02490cde05b80c50b7e112c1e08337065a07dc19780030dee0fcc20289df0b9a2cfc6fb899d1a02163455043f3a002436c1dc433780ae0314196844b03c2000c2df836b12563f8a05bc0c5000602dc0258047009a01140928c2f016e03141f6832d00061ba40f084f71baa356205bc0c5065a07dc19783f3016e4dbc06c9001066e1bdc5ae8ea50e9d0cde06283ed0dd20cb40f0800300ae109c27b40b787e603141f686e9065a07dc197808300ae11941fc80e913be24ec05b88c50712113429a92050ab20cda1fcc1c5065a07dc0f0832f00ae373c30183d30a2e48644918e770e5e33cc37b90fd07f239f2232c3f3018a0fb4374832d03c2000c02b84f70896109e21385dc8897031419681f703c20cbc27c8057162d0fce062832d03ee0cbc1f980d92002251c061444983ee23946e743f387da0314001832d03ee0fcc6a585cc87e7031419681f70be90fb6062832d03c2000c02b83ed078208543d583f306d622621f9d0dd012e489c42643c1818a0cb419781f707810fb6062832f065a07dc02283c181aa3edc38f424f8432082210ec039208108661128a428063093c01840c58106031409382d3041e0864062805716021c2c4eb821d1396147c6f5421d8dd63dcc1e4867b07e6184c3c487c107f61ed45d04219818a0b4c09380830432083e11089150362083c6814219818a14ac29281270106015c58085a1206a1fd43e1821913960f3c94685c513ae07848914219818a2c042958525206a1fd43e18d55050e1fec38b86eb0b420b4c0938057043a01941e089d7061a46bc0f09219043217121e0c49b26c24eb4355421d818a2c0429581270106032c10e89d7061a440c06282d3160214ac29290350fea1f0c6aa828700ae049c065821d13ae139c25c86eb0b42078490c85c5129e0f2443c88e525f6340c059806704c3460c0488522843b149481a87fd0f7a126c0d685888433253c1e488e5114d031604180570b7e086410e824501fa0314298822306ca147c1e78f5907be00541f68e068447290c1128d26818b087410c8057044603142da821d00ae4e9c10c852504460d9492383cf0a4a1f0c3cf928d201e136436785c506524eca111d3a7048a12e48aa855915ae18848a182d6843b2c6c10cc2190e16088c10c870b043203f429881bf0106015c2df844b203a06ec91e892527ce15bc046821d0bd215949f08b9d03c20f948da8737218e392c339874f04c21bac27d84490781)) (q (ReplayFast.packedGroup 6 0xda4512418f83c217ec2cf92a0812b17ec36785a1012905b61b489c282c32bdc1b48a2882733e4c03340d1865a024a04ac51d24fa3122049c03d010602540b68083007a10dc0b08ab50c6e1b842df86511732217c0498b930dea088c5b78dd3079e0bac3898ef90fc6145c3d0859f0d9e1a9c26b867501fa0304305860d116a034409c4161807a05842df818f0e16163a0c7c083007a063c1a39358831f10dc0b9c22305a105b63858161807a020c0b0816d0c6e2ad20b6c03d274e05b421b80830dc240741ae8adb268a1c4c3e387a1277505b621b803d01061b849d3883302da0d740b986ff0e264a1c3df87a1052a4eec6938ada82e700f49d386e101061c4c3d087bf1d5a10dc2df8161095e05cc41491fd27260f2486a8ada82e73474238416d86ba16fc01e843702c2020c0b98833274e1b8437f875d0ed61de40b68acb035a0c7c1c893e9060609ec17882c7049e12ba0b6c35d02d905ce2df803d02c2163c04184af22fa09ec1ae86e1243a2b2a0b6ca35153e2b2c0b68af482c3063c141803d274e1c3421b80830b7e05cc0b086f7203a290c8b780f916de0ba41a8882904920b5ca1e87c10f9a07b45bd855b102109268368e4282c305cc01e818f050610dc04186e1203a058441485a30f5629c43f781e107920d8ca1841618106063c0b98437203a2dbc141870d02c250c475482ea82e700f4041818f156a1c3414193a7086e1b8452681ad02e645bc1c48327049105ce01e93a70106063c52681ad156a1b845a8839102e6092641487ab04920c0a0b9c083007a4e9c0c78b51149a0a0c386817316de08f45bd887902de0b5a11ec3910ab608f40a28cf682e7020c01e818f16a20e4452682830e1a10dc2df9155168214bc2828d5f09120c9443c8172864b2dec65e81451c8d063e1418437031e0ca419241ed82aa0e140f690ae864b00f441485a301061b8480e9359064a08dc3d587ef07920b5c0f083638f9a197a194c18f007a0a0c386843706520d463a3829922d644ac0aa8a432722411c00a85bb15da1602194c18f007a0a0c3868437010640740b082d7046e4d620b0c0fd00ca45bc588816105d22e743c2418f807a1c3414193a701061b84419818f06a220a43d586ff03c20ca43a287d7288206b409f804f07020b341c482f10d750d4601e8437064f1d1c14c912b10ce290c9c89047002223a4a3c41e9a50e207a0c7c03d274e020c41982830dc207a4414818f0f5507a6041803d050607a437087950dfe0c9c1a841e9a74e20cc370818f83d20ca456581ad0722063c1788302850700f4386808305062ad458481e705ea1b841b1844f003617ec7d085a104f645f45c9444f83ce0bd43708b5107221f2c2ff8aa90bf63e8440b8f44850710dc386803d0506020c2738ead08fe006c227803d010616fc554853f0bf6205c521916f0712259c91488c9026111fe01e808309ce11fc41f882888ff020c01e84e71d5a1b8455483c10dfe0c9e2fd8817064e1de423f444f886e4074141c083007a3ab421b8283089d139e1ae8a9e86c72c245c286e1149a1eac40385fb0bfe1ebc2cf86cf0b422e4c8a6917d0d0e107c13d927527ee0d8a141c3511fc60304141447f86ba2b2c31693e888e34eec56d444f86a24d641ae80cf146910de01e812686c72d8496f8b7a86172e141b18a18846f0f4419240938c621bbc33d82370fca1a9c124809285d7459c3678ef88217113c8e940998216129a01ec00301320b4c01e42bb861a368c895916b0532017c1cc820f0af909b6895916b072e083c136830b11e5083e0a8894683c705145bd418f831e260c0f082cd058e013c13d81772266434a0c7c7630ed21d843a190d302ee09ec8334147915a3a62037c6c90b463774383403d8106000c04c803d00de0eac38581470106000c04c84651b4e1b8460241478106000c04c8da70dc20f3c317814710de00fc192852113b1051e884919d083e2014143406f807a1c2c0418003013200f40378465246614b40a38083000602646d386790b4612e40c780e71e320a1c56b873c80df00f4385803d1ee60f2404c80030106369c27e80c500de1bbc33d8e330f823e5c3da93ab086e0e2465b41bf88661d3a0a3c6e10f3603146d3806f028e19dc3bd83ea8323107c56f403d8106026401e81910006031400181e3075506460c8870d0106000c04c803d018a33ec37086ef25420bac143820f08ca1a040df82bb1881083e00184b9018a33ec2df85b910da083a175c0830006026401e8c2301890aee3a6886e8323020c0018099007a03143778cfb0dc206442328681037e310400e82bb10dd064638680990006020c01e80c518460a1c67d8191041f21bc0dfc55b0c3a1bbc3708795281a41c43dc83c904ce06c61d491a0832312e443c9175032211fc8898260832321e417540c5944a0d7c5c9406f9b4e0ebc30c835f144900f60418003013233ec37086f50442064401e86450d1a245438987a1018a237459f839707320404499863b15f22a0403740c58106000c04c80c508ca1b840d8820f0dc2271c1af839116de2c24351900e807b064404c80030106369c22681bf007a2dba0c8c70d0b7e02643228190841f27c44ec8a0d138506c6322820e8323088425c86f5041e06440d84465a7de17fa1f5c9c306be2c221d5cdd7140d06fe1af803d140d063e0598a368133) (ReplayFast.packedGroup 6 0x904092816d8c8605b413a4125824a093a135c1fd0cba09aa127c06f0482093c3af853101fa07f432e826b054f06ec09b892527ce381c493932e84d7349c07e853101da17e400b8e07076a176413585d285071d7c69385310506481c82081bb01d90a0e00b946d07aa09ac2ec424f80de09046d380c50c46093c143827f892a0984278841684c314b42f68f72849f369c06283eb049213c433d862326c90926296888c848301bc01e8477171a1c2c01e93631636320c115cc7d11f2106a092c70b00dd03e6311867b116101be07c806f0a5605cc092422786c24eca110c6470d064242102ce7f21cd07b62d6899883bb1a042ff41db886a396a0d8d2450ffa1ef41b08cdb23422dca0d5c36b04fd03e619b806f80de034463b80f9007a31bc320906302da2ba41029075061505b611089150d6242b207cd3a718e200f46378b850dca191c3418cfb22de37dc1c485ad2359020e2d2882080df020c01e816d171a13049c4808300de130437b8233024e03f40ed4091a0da11a2041c06f0466020c048800702da2dec526855b01f213c4754941681f303e4093416d86ba01ba07fc65d01eb03b40514091807a33bc037408381a201bc1198aa680df034401e808300de2e3455a8b990c8e1a0c0038a4d0dee130404884f116de3aa40b78b61282e51b42ac80172712040494a40918dee191c3418d2702da2404a3189d90a2e04042d58355035641848c18b930ab20e240eb406f810600f40378aef0dee13047d693890c0901be04180f5012206c400380ff1636077432386830dee01bc9c6815b057103fe226853501fd01be03786470d061bdc15c41dd8b5a518a0d8c6e501a2369c58d87ef1f2e112a08ccfa90cca04648264091810603d425d816d0a5e1a7c0d8864702121a0c00b938906aa04040488601067d06c60688da681eb00f40688c830dca03d46219363163631f40d88c8116ae488a0d8c03d1636216426081b122de0e244c68c1f02de41c44b18a84836300f458d885927c60a9c809918681eb00f40b99362810703440418ab517322dec01e8b8d000e06c428b8ea90a4e03d44ec41b1807a2e340038a4d035a46843dc81b109e21e520d8c03d171a001c52681ad23421edc7cb855b0c8e1a0c084801720f604042ff8a3717c62e4a07fc3ab038a032c07792108107034401e808315ee2bbc5718007146a049c0d881ad0ab61b9407f94770f722b4c3cf907915b6033c6e541b18a322b6c07cc3ff20c6177a041c6e501a206c404180f90a2e14640ee86470d0603f458d8d050cba24642e990ad09860d6a07ac6470d06042400b8cd31d8203d452390a683bb313c58d85de81f303e438641d78dde3d5207cc6470d06001c37287950f7203e453a8e31182a03f458d946d18c2005c8c1907b0712488c63240f98dca1e5440b87b90c8e1a0c003855b256203e4a36801701ea28dc0eb907b23060e2483887091a561b2c4d58c571511075ea368ec10d2d03e6a0b8a64810700f462e8083025e145437b8b1b01f221649f18822810700f43ca87b901062c6c42c41b18dca034401e8da710de156c9b18007019606c428b8527089a3ad44fc81ad092640820d8c03d26c6001c065886f0ab61b94a0b418f918e34820b6d1b706ce17b2085c623083503a601e8a5701d24e5a06ccb8d150a310c1af901d143d0346350870c812716b496f40838362208a037c01302021314130403d8106024c0378001065a078401e90dd01a100f6049806f001a00f4041832d03c2000403e822b042a213404b80d18f56262a037c0930b7e01bc068832d11661c7a068c06f012600f42df80d1021603645e18d4c81b30cbc06c832d1bb2429459f86f51d8a3fb4499410b81a201bc049810b163e0cb419781f7124e277c59f86f5133a34042c68aa282c32bd4a058ada82730f3c357410b81a201bc049803d0b7e2c7c43a40d180de024c01e80830dee0cb40f080d10216063c09c410b95e612dc3858af681a3024c085832d03c20cbc06c806f007a1bdc04185bf0e1625640b086290c96130c49380d11a9a074c18a803b0485042e0b6803d012601bc04185bf0e160cb431481e1021505b637b806f012600f42df816d10ea48cc06e84b912b105b62e6832d0892205209cc70b0217058456780d11e6e0922081d45f184903460858af280df024c037832f065a07dc49380d11c0647ac38f40d1812601bc19681f701a20cbc493810301b23aca081c103012601bc19681f701a20cbc37b89df127637844ce85351a25040e049892d01a3024c037832d03ee0cbc49386f703c200f404185bf0206173406c8959095e03443d582488207024c037832d03ee0cbc49386f703c200f404186e10b7e03744ac84af01a21cfc12440d18f562bd204ac5b9027101be04985bf048201bc30b870d012600f42df80d11bb21bdc0b6832f110e075c0ea81d3068a0d240818095044e45f400d83a082db01bc068803d012616fc04a887501061bdc01e816d012616fc68e8b6303da0cbc0ee92a083db1b843f787610c6e28d45658af514a22b8a0c7c61f03d905b60b68a9e812b16fc257406f812616fc120870d012600f404185bf0dee063c9b7832d065e07846ec80c1110e429499081d7068a518c1c4809522fa2aa42fd881700dd02560f08094831f063c068424986d2289a0c7c093007a16fc0c7887483db))))) (q (q (q (ReplayFast.packedGroup 6 0x46e418d86d10ab2156c1bd9065178906766f2847904a906460c88bcb050a06ac8b287dd0eba06c40f0819c83630a147c341ab883e10948848bc4833b19e48b287db0faa1e643f19083092a188c31e86a917ae2b24159857b0792114a0c8c6a10aee1c320b9c70b17b904be371879a824f000ca1541259b76434c0a2827b24e22962085c1eb03ce2d140018ac881ff20843ca86cf0fc6459c35484130d4d03365d280fd019a205c07f919d17b5033618f896b12161dc43ea8b8127d204fc13d85510aa6258436c841f17b647b40668bd3161e2bb40fc82b881ff1d9c5d293271e0e1c242ac92b481fb19d433c867b17b634ec5eb40f981c206ec0c440f7800630b206cc0e124d9032e06580d914f9032e0658003170a12e480d902481b312f44b780d9002e032c001917b02ce039c07b875f179503de0018335121903660658003170a45ec06b902481972ba406583691431032e80c8b85069e003c5e540c5886a21942eb874f054902a604380750631029669c83fb1a79028e00182e3273e0ba41bf4071a73e01be16f837e807b02a418c402f80ee4392007c02f038600bc007806f018a011c006807100f600f4933800328de028c10a91410b564e244df8125165e02945fd832d0a024174a3e807f00fa001c34d87ed0ba2166c23940c5805e00f403780a322822fb2052c1c90765028e001802f00fe01f403d8071255608543f8406f85a600ba01ec02f007a21241af836911ae000c44a402f814600bc03785ab200901be01780a3178601bc5218e030431028e01780a300060cb40fd80d909a9028e01782d500df00bc001803d00de2bbc1b48a1e80df0db41df402f80de00f406280f9005e032c05181bb0a62240c07e81fd208208747df880f014a4e140c282c9033a03da051c0ff00de00f406280f9005e032c051812f0c8200bc07c80c500de00f406580ff014604bc16b8127021504be07e85310b56088c0e685d2824f125407c802f007a032c2d586170bc613c40d5880719aa1e541e587990cf21f8c3628828814703f429885ab0dea092411281f90146342c6f040ff818a03e4017853101fa1a7407f40ed8d22318a062c0c5213203b4062870d00de418c0fc81b081db00bc06293a7024e05cc0d58519025e1bbc07e86f70bde01bc9c8801103f2068c0769463230642340c883890266156c4a941cd93f6028a0d8c5ab1bed06ae1b293588323093c539412f88522bf2085c227154d03e6017812681b31b6c2d780d881eb068c00b40d98dee26f400b40cb835633c2062c02f007a06ac017824080af3f7c1fc402f818a1c2c06280f5000e03d406c8057018a01bc01e8b772736407458d83090a4a032c7dc89912546124c1e587f50ff61ff43cf878b0f7a136420e9447018200bc29440f581b201bc062830d01ea07fc4228a33197e191c00282cd0b5e2ac411091fb01f103d601e80d900ae2ddc58d8fb92736149495187fd0f7a03f47e586f70362349494a40d9818a03d400380f502ce0314037803d18de11dc5bb80d90612146460f8493021632042d388011016064462e410b818a00f45bb875f00de0c2460f849302ce036428c8b1b05764f8c42c8b071746156435e8c5c81eb01bc062830d01ea07fc4228a33197e191c16685af0b622ac48fd801701f31b04866848d0ca903d601e8c6f150a2e345bb80f5183e05cc065812f0262033c96c8e3081eb00f4062806f16ee2c6c63e8c6f035a2e3416880cb025e033c0748c5d10f24a5c640855919bd03a607491a0818b01bc38680f9018a042c0ff884501ea00144eb8b01049207c457689cb129e09ec6c7410b84760316037870d01f208ac07a80c51b5103d629880fd0376341407a9136818b01bc386810b050e08ac42280c50c4609fa085c06f0456211407c80c50cf607fc0f891af15da1194178827b0c461a9c7c4938681f31c3403780f900ae08fc0ff8845000a042c1248b01039a272a11fc0f9047700f452b8b8b16361d7c7dc8d270196147c5ab945081f31c34037822b108a042c07c8da8821714c43af826a81f3042c037822b108a1c3414380c509fe13c407c410b80de08ac422870d049208ec0858da8847714c432e8260821713c408580c4845700f423b8b9716ee2c6c11541f183e216b46fb412588ea226a07ad04104ca290a074d0231b95032e9cb8c42818b2c0406240bf86fa02fa037c03d00de0494065853101fa03a40d59249000a0894699865d0476001c07a40e980de032c3af80fd0a622c6c15380e900de032c2988125047e1d7c1058b1b04d503a603780cb163614c432e80e904c307f414140e9824a015c01e80e91f72073628f81cc849f0d845a1416d8a66427c66985bc826f14cc75a40cb824a00f452b80cb000e04944eb8125024e00f452b816d160204dc143867b0dd201bc427851f04c2272a09bc12500ae093c92287f31f2e1fec38b84be8197049403783ed024a04dc13a828701961b7c11f81e1062109d612784090249093e092803d14ae049c28b8eb50ccd04de1b089b6824b09d4127812500de049c298890301fa49240dd901d14e604dc2789359096603040698e95100e1e949ea84d685d703841ec926c84eb093c092806f024e09d42989249044b03f49748a43044a17f4703427580de049412781270a6203f42ef80fe847703f411d424f824a090601e8cf0824b) (q (ReplayFast.packedGroup 6 0x21cc1bf87e922d621843498f950d31044e2d6875905321e1c1f0886928f10416007839c81ef003c96540b98d0220e2049c3950cb500ee093870b28b200ec221843d21ce44bc04580790112121c34786c126e2482415e8fcf01260c4c1c087232016000c48b83430e9500eea2c812701721b042438663087e1754343803b03a6003c663403b824e02e436086630baa5164026803b01ee12ec98f810503f61b746c58fdb0a0e2a6a082c12701721b0433180f728b2366c243843f0d0e00ec00785d506fe19d4385931f0ab212ec08981050e1220743de855901fa243450a80d709ca145c9584113870e08d4993862727a10416026810481ef049c05c86c128b2198c5bf403b801e049c05c86c10cc6174c385931528b2366c1bf8487087e1a1c8d18289000e3364889851709c214bc0e2803b216e01b4519811280771c2c09380b9000e1b04a2c8487087e198c2e991a31b360dfc98a8cd90a5e07142708517009a045c07b803a822f17541bf800722261b043438289015e044c2be8157215904168568116817351643858139262a15340ae80b90b5647a471a81050d0e477a082c43f090e2aca05cc0b902ba04e4385931528b20134082896b02aa42b409193a5150e10fa091c1f9002d04160ae8105061a05d2082c0b902ba04e4a2c804d020a048c8e0911328b21c2c543843f2016059c9d2412382ae42b484741058172057409c870b262a51640268d8d1b16023c2d691a28173057409c854d0e164c54a2c8127009a02e46c68e0902b23a546c58017215a174c04781d5210a0a24a2f900d0266041448f812307cd04ce8a98d8d033a1394099819f0343003c3a8419f8a2e2e14526824516c206b43dc8493192e1e52099c00f02662b9a0ced11f01cd02e60ae920928b21ad4631843f017207d40fc93a4817351640ae920902721ad4631843f011201e42a6870b262a013472f801716ea32d48b980b902ce4e940bac20302e7003c08b41679f9e000c09980fc82bb04e43859315009a175489786d712ca057474a80b920c10576a2c83db0bb504e60ae85d5027205762d683c482731ad409c4105a8c6041209cc5d30702482463187212345049e385813921ce44bc23d92c10b5a02c425d86dd024e074ca3186f3198d049e007813921ce11ec2d6912f258202c4093931f0e22001c0b3801103aa0dfc0ae4167827216b4873847b258202c425d8127263e1b7437983b71fd212a405680a7101200bc0268e7f1cbe430c05a80b902b6145c11781138486044c4da89a71362269431383950bca411209ccd850b161d22093c5ad0a8e049c27a86dc824f11ec87392c10b5a02c48cf83b7009a1acc87385ad0cda4dc40d08ec101f9046600792b881cb039407080fd801e30b2062c00f00550286007828a8127001c030c1d50416000c9904041921610d40208bdd229a2f5c0308b0f01261d045e985a1021603f43578bbf079212ec250409380c201045ee80a1086a03145df80fd17a6024c6f28119002213040ed40fd80c22c3c0208bdd086a45345eb85a1021604e2062c0a100c22c3c0208bdd086a45345eb895507920f645e985a102161aba030c04117ba018443c40a180c2175c5d28167086a01045ee914d17ae001c3778bd30b424c9c07e8b0f024e042c5a2831f01422efc25d913b02ea3142050c0611796175c5d2831f086a01045ee914d17ae001c5e985a10dde042c554925f0d5e1ee425883c9099a2d52030c17300831a8403080a10081018635084350b5a067c43285d90e9e0314030819c833f067c020ca59008201842eb419f87b22efc371919d1796008468c40a197ba2f4c0b384c105ce02841e48e3317ae16cc46740a1a2ea45740cf8559086a242c9da88651ffe4a245e984910142023451d8ffd17ad064627984208317161c6c54125a2da045a07fc6d10f66259a07eca590e1601945e58879178a156c07e8003061a2d148d78da324e207845d2932704f60a4c092831f0ee61de407f910f0eca207c33a898305b2209c06086fa81fb242c5e98ac901fa4f0410684330d6a36940c58aed1a9a08220c5cda50866242c14c92090856221c1ae8b4481fb2b2403286bf0d7212946d1927100724c9c1ce82e30c6e4b42066c6e50cf21b0c3ca87ef102e1d84384853b170101063509327174a049c5a2818b00821564066870c808303f40938b45063e443c384827b102e207c3b88781170204fc4b08041161e0194938818505e222ea0c5cba5024e2d1437293271762062c2ac85671796125c92d87950fde33e48108517102e1d84260813f035e1c24869855513da19d433c827b083e406c5ed87f9177e318c1e88bd28317049c5a286e50fde1d848328b8081ff03dc9c14061886a45dc7478c3d0db61644030404197b60a1433c80ff03222ec45e981b1008206ac5df86e3031646220d5cbdb0cf20a140c88bd3035603fc1248bb0808319e4142819117a606ac07f8bb107920f640208bbe8323042c317821281ff19e40c882b717a501062bb82850cf2241437191890f361e5437f882101fe1f4c40b87790da20bcc17e831b00820dea0d8c19117620a1433c86170c4618f45eb8ac90b56351400185d3177e13c41e482fb01fd06ae0c88bb1050a19e45e5849b0356221483b86a517ae2b2430b85ab18da174c5df802107921c3a0d5c6790fc61f843b887d51f2e) (ReplayFast.packedGroup 6 0x56676e8172822b030423b802b0fae236a085c3fd12c223640e640db82162f4a057c4bd002d02663f78f97036233745f18a8d189a1464a0b4095812a30f438580230132056c05780db1c7e0b1c08a812328da1ae481f4115812a1c2c011815d02b2019404c911102b63acc0b180af012a1c2c011815d187a056406d885100c61c2c08a88a30ab2302401581b10dde11dc8384147a286051a0b1c70b10a202bc04a802302ba018c61e815901b60454451802b013238fc163815b0ab2000c0b1820306fe280c90183891c7606c4377864d00ca1b041618491095e203c1088b230a2e2c1c63a4101861a05ca06dc095222d02be04a870b0046057461e80630522445c04640998aaa4c046e84095885a056402680951c7e06941234095813210c40ac854b009a02547fc8016812b02541634099813210d40ac8445086210b42a5804d0022398454183851c9638fc1488063094a0b348448d7101b6518c37b8101015e173c100825f167d036e3858a83002239846b881c524e6518c37b85cf21b502660ac8431085a152c026918d1eb6066471f91af24e23fe4148801720da036c04c41599afa05649a785530a9e131c704910b037e0c1c007939e837f154c2a784c71afa36341f9816302e5057661e8469185e076c83641599b1a210c047842d086205740ac8e3f02c7382400b837d03ee0b1a0aec4311b1a03561c28095852a005a020c00f020e27b45a2804117a645b45878ac9121602541969019205207840fd8bbf14b22c4c37180d505ea299c5d8843304b903560078b45020e27b480c8bbf20521b8c196890b065e07ec589833b14b2078458782e105ea01dc5339069159a2ec204ac00f22da2c3c564890b174a0cbc196902901c603540f081fb1b162efc371809517b60a140ae40958dc6242c74a8a59174a2c3c2078bb105ee2f7464c83b708762f140b19327073a0f2c1344041801e2d14564810713da0894587902900822e94196832f1976078404a8bdb0b4617ec30f84230361010600786e1121601045ee863105fe089c5d89019177e374c0df879b23521f8c1e48f3109221a9c2318bdb0cea10cc6d28b12844f0bfc31886e11b31010600786e100822ec43ca8817044e003c37087ef0ec21e6c3e38371264e0f440df82510d5e32e407f8bda80830dc400793272052296480c8bbf00821c2c5e540418dc2003c0d6823d178a01045ed879b06061f1c12b89748453037c88293b8844b003c5648637001e27b41128227a0322efa112c00f02165082083c10701f9088e0208bc4843b3c0c72e41f9893618bc39341bf8dc23f8c4038ef903c21e94929419f9f5609dc416827881fb067c07e41b98b5a21cc0fc947f0876005a0d9c4a3206d066e007888282bb0bd47d04153a40205720a7c5a50d02024a09dc00f176a0d341a98b6500062b52049c2850642024a096c12d027635ac1258eae827709641268cfe825b3c6c69a82531d41049e8b5906881d744d42ce40358166048401a800301d5049629b92c0823f0ab411440f5801e238c00183c6819b26fc032942f019a3fbc0fb820b15d9033624f84a52062338a054c5d7003502660378e428117188c441407587220332037c00700de02a404591d51eb602d4024807502460f541dc4075800e022c8ea8f5b016a026402491af205a2cdc07a8e950bb20f548798017052a01d207ad1af05b6022c7ad91d5016a02a404c815509821caa054c007011647547ad80b500921b6436b806f01ea46bc59b82db0152053c08f842d1dca193c8f48124823f4f0471c854e8153001c037808b1eb601248ea80b50dae03d42ec83d5002e0a548d78b3721e640b404c8075873e066c03a808901524f2c00193c1043a23042cb813a81eb001c037808b23aa3d6c05a80990092019409183d5159a1d3c07a93cb073d03d604591d51eb602d4024800700de0534093870c80df022c8ea8f5b016a01240328aed24e207e40ff812301523fbc566942500de0e7a04cc09928fa048c45e801681330f540df408ba132022ca3e80650b362fcc93d82931c79022e0328225036606e44f0809925ba11a493183d501ea061c08f81f903fe048c0a881530446509c0459271000e00f208fc065030e11a457691af0856393442e842d10fa0aa40a88fee81eb089408f812d037201944f0809908d24b741ea926301a6048c5768fef051e20c40d991af1c9a120c2894099844e03d4007809881eb08940dd80071c8a019407a80d308cd026611281bb000e39141138491037206cc0d3806504562bb48d7902d05b6200c75880990792243447193af0b121ee43cf9309222a2342115c0650ba2048c55b8d56844f0f542d785d903fe05ca112c00701fa000c101885c84471fdc566853c843b12b49e041178eb2045a10cd45f26d5085699b86b51961084e2598840841b0544a178bd905b9082e14a829f059d07f621286c283e71b2c41141b1801e0a2c0d8800315e507c600782a083b70a4416441d38de2156c39341cd82b610420e4c6f1072a208a0e1c55b202e17cc62041b1801e07ca0d7c87122560bb46d741ab801e2b0209cc6e50f2902961c681390149067e0018118833b003c471417594b2033c5df4167801e1d520b2c425194d05761d78b8c8087010c3964139882a100c7944133802e3f5c0b2412785220a5402d8fee822f16b442182992262))) (q (q (ReplayFast.packedGroup 6 0x6dc08140c3801e2422005c0030016004c06388d2815f1c2c06640a5853244ac8b58e190cdd01fe001819a80fb01fc03e807f0006092428f800f026a03f49dc81e100fe000c0a4824880ff003c07e901d026901f6319861080cf012c026807d00fe073a02bc2690a5a3dcc9198067111a0f5c38580570b5a01eca3f80d70b0e332c064407ba8fa048c2bc801680af019c3858f7307ae14b49198269001e12e401588a900ae01ec2ce80eb1fce415c28782750de63b7c150848b20be2b3c9938d431e7610547a0407b80ae003c2968067111a3dcc454835900561c2c9198269097244b48608935122e426c071807b14ba09e434a8acf07024c9c0618f3280f712e485c8fc280af019c007852d111a3dcc454870b07ae48cc13484b90ab215bc2c8891700f6441c28185ab108a015c62c90ef002d01ee015807b04f20e0499380af014a328a057c79520e2205c378870904ca2f6a052cca107f6327a03dc02b264635c41c093270149019e38580a11eae48cc7b9852d0972019c517845b00f612647f980ea80f734747b980a100ce116c517804d0a5a09a47ab9233001e12e48da864901d60f9c06e80fd2286099c7e783ac80cf0284919852d04d2003c033804700c601ec2b6856f011a02bc6d68a3b01bb1b5c2dd8d9101ba03ba057c00f04d202847ab923300ce01ec2b789170a5a011c6b8838100564c9c28881691b2e03f203dc0a11ee6118429684bd04d23d5c919800f0972167407581950a1e09d47ec86f31dbe0a8482f82c501e1019e007826901423d5c9198f730a5a11a42c8893500f64cd4033802a80f7028423482691eae48cc7b9852d001e24d499a944b00ce02bc025807b10ee04a2057c0a1097a003c25c80af01aa0e7499385110de63f7c0cc406780ce06dc0948671052e02ba050c26b01fa038c12180a30a5e308c05086f309723b6c271427985424b2c5688e4b21c60b2213ac5130fbe143a135c88b01f9090e0b38243171909a680e80fc83c7078c5a84267a12a0b32132c67918062dac5ee425f802a16ec14b825e84c34b2c9b5425f8cda345433840dd8b7203747ed81b706723f9403d870b0ae906a651a81ad15d100960d480248473521400d412b8b42187c095412d84724ce409640ef84be22b407783f1220e12e4687425f84be03ba12ec25d14f1097e25c89c8843316b433681ed07ea086212ec01100163f04855425982a2251c1bf8e190cd9095e2d0878284ab458c1ce803a84a7156c62d4251872a3eca127c00f158e0d5c57b424d801e1152089d47d0225008e1ae8022826704cc609411f8bee047a09bc25b026d092e00784b48493003c1e34247801e41fa122c00f1af5090e00787768483003c9be423f801e274a11ec691104d08ee00788d0846b012c2c9422f84ce11320dbc5b3036d08ae2d581a31a8d089e28b913e844b1e9c63140ff872203fa108c8df0b1d080638b87970f8e37a41e6877483df40c489541db9f0e22047bc41cda7ee20d49ec41bf801e24320dcc30703b5044e0dc8112833f066c191800300462bda0ccd21b0595058e0dd80fc82bb260c0078ba481b7036c58741598b461aba099c0191fb9045632b85fe821719e42ff40cb85c6412c16340c38056234450a842525f102a60ba8b448147003c50a40958dca288a011c3530081006604a80190e16008c26084a0812b026400c80950e16030a04cc0990032025438580a90046003c42d84350862073400b80a31b16341a051c0a30d72032c23640a38146032e834807712f5028e01580a3000611b425286bf00720cb400181e10486058457740998032464c04c870b0046006425d84a1012a030e054819910b5026607180fc8033006404c809fa03203f204cc173012a1c2c011801907a612ec1ec886d039a3bc4385802300320f4c25d83d910da000c31a8559012a0f2404c8617001e11dc015809e8133006425d870b00460f4c1ec886d000606642aa813f0c6a2a0c04a80a9039a005c0df86bf20da0a6c451821704e200ac27684e5022a032a00cc0950e1602a40118019013210d48a6810b053e04cc14e8fab261a37444c68e6107764c4ca3186ad045d02663858023003202540e68221000613c41e480990c2e19141ef801507761bb42ac809f018600aa04fc1ef03620d2c640409982b2006400180950e1602a40e68023044202642348d5d013e1b040cf92c4813305740ac8c3d0e16008c00c8095039a088400184f101521acc83683df1146005401586ed0ab222d404c415d82b21c2c0118019012a073411080a900c205741ef889d0401057635c8d5d1bda0f7a0acc01900060662099c70b004610d40858c3d08d20a74836401982b2057404a870b0152008c00c84350216058c14f8c3d053a3744836917508d2056c7d5813309ea136a00cc159003208420dfc0950e1602a46ae92c5037d084604a81cd02b21c2c011801704031bb41dd8095039a1c2c05485591bfe280ca31802b01310736008860082b3057404a870b00461d040ac889d0c022cda0acc70b004602543a08ff702b605620ccc0950332023a0aec0950e1602a435c815d1aba01dc0078173273e0cb42e8806082bb185c1e48095086a0664047832d03c217440ae41bf894a4ff42344199898215cc21a843113aa2b7437b915882c71c2c0118435021638dc61e829f051a1a2a0aecfe30355) (ReplayFast.packedGroup 6 0x10947cd86cf0cb10016007800480d702f46fe403b937e1d1c14c81ef00761c54144842f0d12127c2474063852e2362004c4351ba200240358063074d03d62a7814e81c34c7c0a740d3937e06cc111849d085e181a039c0030451013e03f824e806300c419180fd009e223c0ce404f81fa14c4018804f0e1608fc07e923d0376034c7ad807300ca05340aa80e1093a016c772940081c312649c240d386461c2c0cd807d014618bc11b404f864603f4069804f0339034e29980f4809f003c993803101fa01f41a68ba503760c8c37087ef0e261e6c3b087a10f2e36ec09f884b030a3d6c060804f01460f4436a8c5f08ae12c477a814e806b003c5304031806203f403e8531064608fc019c00f006a00ca04dc70b033500ce0dd88a5247a06240c1813d029a00cc04d82cf04b2251c3f3820b23c236540f44035806a1d9c0a7403581c2067406086e1006900c619180fd247a06ec007807d0dc21c2c993839d0a6203d40ce80f90182034c018814f006b1c4c3d083cf18bd00c60ce807d0ace44242ce841f08ba124401880a3025e0f4486c4031898244242b3870b020e01f4223919d0862128c22d8b890a22005c1e780350de6486c7ef8db51a6e05e40188ea281f3119c85a8f1081eb49bc0d740e5827e45aa06ec0dd0df1036616382932141031637287ee80fb06ac001824280e701946d1826d060a21c201dc9bf22560a640f78e3b090900ae1e58734800b00ec002870b01c9001601580c5007601cca3e85ad01f203640028135033601f407a86e90796125428f878d16e2213c1f282470cea190c555413583ea05b407e40d981f2031403980d9026e03f206cc0d924f2147c07a40f9807603960728525037d039693c80d9807618e40cd80730cc200ec30b83e90c4e0004062824703ea16b48a694590a1503160d0803b80761ba406280f50a3e4202062c0032032090201dc0c5000601cc30b863f0c7200ec127407380e6059c319826f01e901f60518003049501ce0b3813501ca059c03e8135005603f42998c7b01f206ec06c923d111e1b6c517880d030619c4039859d053e15220b3c167000606aa0abc617042100262b581570011070686180fc823f047c0e0425585320dfc9cf82a105da0e3a124c275188d08ee03281b9137e30bc048927104ce05341cc92c8829f008c007814f0476000c53541af81c23c420a7c00f178a0d341a98b7b00062b8a057c14f015e06ba111d03106fe0e0414e814d0119083e33a867b04bd072e2dd8011053e388c43481ca83d31c2c0dd85310b3a127427593130e2a130c7c189fc810b000c0078ac9070a04fc1bf838900e24e7c96582c905da07a4034870b1b5e46645748ae31616314c04241e9801e01c40018ac906fe0e24385801924e22ba45718a3503d202120bec38510c20cc416382cb061e05f441e801900d1075e1e886ae839b40a407e41c5801e02c20cac6230c7206c20c0c50d189905260a491d0822b0e442ad86ff1f5e208c1298779083e1b3433a8375223204520b7c4a70dca05bc65440f180ce1d64078405f80be44ac818916b041e36aa0b7c249037d053e14c8194807745b400780030f3a00ea08dd437104504668b6828a8227045c089410984462f6a01bc3350e16190408486e3006e000c0df8845044a3514003812316c201b4647849325960a842548c90806f04243719141006d0426084817320c607ec2d583531142351a084d0630de21c2c00181bf03ea23b44118b7b1ba242e205fc17301631c2c0d8800315920e4c058800704fe06a454f810915c602fc1ce8acb029e2bd42d683bd116e09f40368db7205e364a05fc27f000e1c2c04c832d0ba202fa084c00307262ba42ad81d7152a406468640bf800606a451a8ae915a622dc036827d02de2b6c05f8ae32326030407181c5112102fe0c08d2a8163000c8b680bf0006001c51a870b15d2228408c832d03f62c4c058946d15b605bc56940bf801e00ec003870b0a2e0cb401188a115922ba451a8caf0ab2156c57189112386153ca2c8d8b1b1a35dc594403b804600ea058c10913e500ee385803b0a4a343428f9019027500ee0079185001e00ac87383c9065a07ec0f085ad058a02ec20081cd0cea3e04631866b28b239fc1358255016200ec14e8fdb02364c4405f426b801e00ac2d6866b28b20cb40fd84010e16268c5898534839b1b7c2d6870b000e0d5c5498ac3157e28b40e686270a4a2ae48219045157a026482c402784d6009a147ce9f05150a3600381c683af06c457481a903ad0a2e00788f4850f0064545808e850b0c3ca0c4283865a05ca13fc64722da05ca13cc5ad0532307213ac81b0e2e2f02135c3f70bc90896001819c8187030c3984199892e3b543cd81990cea1d6c0f0822484cb19e433d85ff04bf4e840d8424989362d7a011c23306d6008a10ec31d0ae1086699d843e842b0f3c0ce41cf951e19e45464199892e1e1c89783c90c2e1fe42688cd4832b01bc9388aed061a08520b4c6e30dfd05269578c9282231894088412396c2293402a8b088187003c09180c306c20dac45f80031111048e1ab80c28227044c2374103a73204ca078c299022e0862077c70b037d03760aa9199041a0a546e880d516ba28aa061c0c3069a23ac0018023113d033633d824e8193003c87140c780be01948cd814d02a20a64987821d04be)) (q (ReplayFast.packedGroup 6 0x20ac1bc417f8a2e2234754417d800e01f20afc3910f621ebc3bc881d22be51d413d86cd041e1c12004c43503222d3c51d8008829315642ad8973029d03ce0c0827701e60412072caa9106e205c8088149083e03942a2414990e644ac2d98389275606c2040c1050de2020403782a5092e02e40c0875904ee0e545d1857704d23aa2040c1bb01021ea413b40b98ab621ac0a482a509e209bc25980b900de06ec0408c3304ed02e60a4826f0ab6282403e40818102060405c814990d60a942ad849b001e09d437881d303f2185c9bf8d4500f902062ad86a105760a64007820f04ea1bc4381881710362aa438b807d022e03c41158081054902e613784f10ab619e4429943704a500660c0828b00fa11dc2d1814903761e543cd87b90fa6057c13d8019029e324c152870b004a06fc0d68ea9234100660a4828b00fa060423b879b0f8e006438580b9026609bc470943d03c2185c0bdcdef02e5057e005837e8293002c1bf800b22c2053c385813304de08e40df827b00ba052413a839320fa04fc96441498016057c8b0814f0e1604cc13781bf03020a2c03e85a3070208ec09f81490549057e005870b011e4c541c0412784ee043e1288105801e09d2080c389072244ac13b40b7816e03f206ec3230339032e7d891b88193003c15440b98172011602282a481730c8c05140af8a663f02052c003048901160018044810b0d34126400980c6002400b4071801644aa035c023044501a6538818080a71df415d404d806a07ba025c31f063a090a01dc023036500e609f9492801700ec025805300721c2c0268019004a05f44318861070a002c0af404d801e0132029c27f051d0136026804a8077003c01c804b0076013602692cb04d201a2026c03900e100ee38a805300760294026811900fa02bc035807183724e7a035c1cb009a117c00b806b016a049a029c30f23c9012e01c805300960404163404b80a6012c01c870b071201c4042827f04f102168be81b100fa007c0f084f1010a168416a86ae810b45f40d886ef0b42078406286af0bf61bfc838871d1f2e301c2ac86751a5644c40a785b9233636349438d030c3501c6025805303c20604145807d014623840ce4053809600e41c489bf010a05f41c281e1040607dc03e805301ba054400b800f04aa06040388423036101c630f80b880a700e4025800f00e20982025c0390096008c042404b8072012c03e934d02e5012e00c814f00721c2c025818122fa06c430e85a1042a067402981e10b8a1f243d28a4b037d014e142803b10fd012e3858653019100e614c80390b520cb40808039853206041be827b00960a2c03e8039029e043c4a0403984f60a640c0803900960a2c03e82810145012e01c870b05320df41728003001e0e8c15081a50e22014c0a7804b0209014e2a989890aa1012e0c085370ab6110474d80458046084201cc70b05320df4172804507123d6c00c814f0192000c00780cb07464c4496581a5020a156c07e8039009606a40d78e01067a3962025c04b023201f413d8299030200640a7855b052a18dc109817b0e0e205c3e187d51ade4a6488e81e10792107c79e805282f71bc4135852f073504160118266819300640a7828b004a11dc38987a1037e01f4525819c808b065c0648044815709fc38c828a813b1c2c055828c808b04143858197008a071c04e82c906fa003c4124045808a0a24385838903e20bb41728397185206e43609271058e0464814817f02f6185c0f08ff9041201f47178645002606c45fc80b9030107c607e804503e22f1a144c70b032e02ac0e3822f05ca49c4017422f801e0e8a0a3c023030504ce14580a1004b0a2c00f8269030201f423b86ff0f36201c3e387d30f7a009416e8133002a051a012c019029e0a2486a8025045e46840df428987922ac48fe8a7103c2185c31b82df061a4c34144928704cd0b7e2d186c124aa0b1a16ec46b185e21ea136c34d04850606007818104d906ae42281b08303008c1a681ab000617fa002c005030100c60028030806b001401a4085800a0212107c005041d071600281c4816300140584109800a042201bc005006d02fe00280be84cb00141324123800a048a054c0050151073e00281ce835300140d441e3800a078a06dc00501b50576002815c804b0014012419f800a067a020c005008105d60028174836300140d8427d800a09f216bc0050f1d0586002816085ab0014a1842d3800a1012098c00502610b4600282ee859b001456742c5800a4c9a161c00522910af6002885e8577001447642b9800a239a15bc00512150ace002836e855b001460842a9800a2ec2153c00516290a960028b60853b00146134293800a306a144c005146909de0028b5084eb00145a2426f800a2dba136c00517b509ae0028bbe84cf0014574425f800a2282125c0051641091e0028bca848700145d24241800a2c3a11bc00517b908a60028a62844700145654211800a2b4a0f7c005161107a60028a9e8377001452641b3800a2ad20d7c005159106ae0028af48343001452c4183800a2b6a0bcc005189d05b6002894482cf312c1e781eb2279042e085819a827b1d5c13b413786fa4f6a06cc2bb04d902666b18b051c7e0362043c099107501de2d9809700ee021c14e876e826b1b746d58873068221cc14c91a481f32cbc44b40bd8cf2) (ReplayFast.packedGroup 6 0x1204307821b0137427c07e403780fa18bc017803680ff00bc586807d0c5e00de03f858e805f009c01786f30972000401b83d70b56182201bc0270c2e00dc1ee402f804e0f4c01780010136086c0e0409b804e1bcc1ec807d08b645340c085a307a600bc000861701361acc862409b80fa000430b801121860f247ba86ae806f1acc45a402f805e009c30b807d02e60f24007879d030246ac0ac402f804e008c50281af07260d3401b4027804e026c01781be804f02fc04783d9014602fc04783d901362c3400387110002027455880c30516042c30b868319a6009c0d886ef079203cc0c0858b14461a04620855901e9042e37281bb024606b464640f38922382c0d092810481030e0b980bf804e0c8c0018040805f000c0d8808f0c560714057402787260cd40d8809b1f86185c047862b07b22c340178711017e0e8c3418231004e120435b84a9014e04f2057c6230c56093a04dc1b1011e03f4385862b0c46093c000861709d1023e0d8861d00f9014601181c480871fbc80881c3202e1bbc20f914d036100ee00c81ef0076048c047819b05f61fbc99e8f9704f6003c13a819b188e19d4132403b8086026c00c81ef05f61a84057813f03760ae437f87ef0f023e5c0798141021e042c33e867f041e09ec99e816b00a2160c0618393020e1db401d410f988e0412079c7ef1f2e1e6c3e986a103de056c08a810f0bfe107c079893114724622057c08f015e1fbc7cb81490209043e0cd8675021619ec08741498336311c97786750216043e0d8810f223102be37f8779015e052c13b40af803207bc021808f033605240d380fd0576057c1378533015e167424881cb02163b520afc01903de010c047819b0292069c07e87ef20220bec88d841f0a6216742488ed5235219d4085862f22c601f20a4c0190f2a1dfc0f78583001e050e1c98274811f1c2c021c1bb037e06b402182770286057c3ca87ef0fae1ee480880c100460524027808f0ab646848e88c190a2e2154137408f811e02e407a408f821e023a0a4c1bb028600640af814903dd057e0dd81bf003207bc46a82a482b7043c08a4143827e050c0aac0b9022d050e0a181be829306fc3ca87e309363e3c9d1862f02fe01f20a1c795102e156c088d1c70209010e0dd81bf035a00640f782b906e21e5438986ff0efe205c3df87450ef2008c1c885830606003c17c82750de23e34190902b188e41cc979827b05ae0abc880855d0abe19d4021813f0286052407f817718c60a943f5807d099e156c05c8111083e0ec49ec414fa57e00a20a5d0730209049e29b8440823f14dc22141178aa2053a08ac553029d044e2aa814e8223155c0a7410f886a053a081c439029d040621d814e81e315a40a740ef8ace053a072c15b029d03660aa814e817b131c0a740bb8992053a05cc4c1029d017ea3e8112808f011c02f40998516040a04bc47b0431022e4df80d88103047c05d403b80460aca01cc00f011500ae370814a803b025c3f340198056066c00480710031002600e800908ee00ac0cd8277007206fc01d814f017a0e4403e82bb0f2a1e6c3f79071102e1f1c3b0814901fe0a94050826f05aa232c357861703c202640bd401d84ee00740c081dd036202040a7800908ee1fbc3b08795102e01f42d180b9017a002423b87130f9e0c8408240b987221b2c369870714f60dda040c00908ee0e4401c81bf03e6045200ec02b033603bc00e814f001211dc12987ef07120e4461b944304ed00e6015809a803b00740c080bd001211dc05c401d8056066c004847700fa194c00c827707221e543f7801d0e3a205c3b0841f007100ae350802b0216002403e81810b4611dc3cd87d30f2a205c00782750de20944065827680731c24366855900720dda015c00908ee1e6c040807d0576039407885b30c5e0804152802b108610d45a78cd504ee12449db8427083209d2078c00908ee1e5440b81b10cf6040490740e58102466c13b800908ee1fbc3b080e5041e09ec07840e58102466c13b800908ee1e5440b810e8103002423b87ef0ec203940c08081041e09ec14c827701e33e34082408181ca02040c040e5801211dc03e879b0c5e3cc205cc1010e39020604081bf00ae053c004847700fa09bc259879501ca045a040c14f001211dc05c855b03021e5440b942d0362020433a8c41017b1bc40824081801211dc72e827700770724082402b8d4219d433d810b1a7606c2004c11903360024422803a801306c401580090d4203c40c08695010206cc33d86a1057a0442040c1ff030206c433d86a1054a02045a384f1115205ba040c14f1d5605945114063908a05ca015c063005613c43f787610f2a205c13b800f04ea0e5466b406380ae018a015c14f00560a2c0cd808100ae06fa015c14f04ee13c413784b300561c2c0df83911046045437781b08057066c13784f100120a940a78277025e201c3cb87d30f5e02f4093867522c6107c015412789e21e5408bc817024d02f60cd8181021607f405e83731f49002600481810516018c0cd811709e21e5440b89690209045e15d9467015e03f2031c28b0e19002603781bb0b5a0024385827f037e05fc4d1814909e2505a004c5ad00de066c00481bf0102053c0318d2f0321002603782bb022e09dc0cd85ad037600240a781e30722057c02b84f104de1fbc88d8761083e)))) (q (q (ReplayFast.packedGroup 6 0x169403186e5058a1c72013c07f00ee0cb40418121001e04a40598e9507ae005c01381df027a0b6c18b402787b2020c80e911301f6003c09480b31d2a0f5c00b81d90436085c0d881ed011a060416686950b4a018c26f86e50a0e1424070811f091e12440138cd5009d020e059826901cd01fe007812901663a5448c828280ef435407e401180223fe40ea886121f501ae0a190130075018e0c0827503de09dc0ee809280c309040f281ae80bb0cac011831d035d016e43090fb070900a60d880290301013e191819a808b04fc06c907304ed00be0d08247015201fca20401d800601aa00ac00f002a00cc00a8353069a07340d94015807a08cc027801d008e1b8c3cd87170eb6005401785ad00c60bec01f81e103ea0ad40ed827b0c2e22ac1028670807f44bc74b8617081606c2017c015005e0074023803d001e06043718063008a19e49b28ed5032a185c2d585d30792104c01f4045846e0d4c027403d800e0052014c2cd0105007600a8005000e1c3405b8015000e1c3417580fc80371b2403e86f1033a036c0eb4015800a007401e802f003626fc00a8d2f0052078403e8813036100a60d8801d007a001400d807d0dc20cb44df802f100e1ebc00a8045008e1bbc014811b23a100a600e81be802b004400a8028808b007403e8063000a26fc00d81bd0b72016c02281be80b7187412b404580fa00bc55488171a564a840a1403d800a007400d803d2626016a01ec01d008a011c01e870d000a006c03e868703620f3c257838a80b7016c00e8045007a00144df820715b205ca02dc01d008a011c0178005137e006c03e86e10022388c14f8957027e107c82d4045803a1c3400289bf00360114359805d118e063c00881bc808b4c4c0de8235118500ce01181ae805316ec014401d803a0114002808902a200cc0a6870b005e01841964033806600760e6807d000a0b3c4df870b00c61b84134804700b61fbc5548f970fc6022c03b85b3047a38f4082807d000a0b3c62380fd0cea0072019c00502e600bc03e80b701fa028c02380330966089a014c017053e2fe433884870051018603081b717f20dfc33882ed105e1d4c2438699078600a2045c19b0362054c205408987020e14172808b01122a0c117408b800a0e042cc80f7251502260028089070a0114017870b0b3a06d404585b30b7219a47f88893011e0f8c0988bee81170e041c282e50746388c4df8df68113166c7b64045805e022401880448113060403e800508b2018c21286e1100e1c4c4a087990f7e022415883cd08ad02262d194530b85018e002806300060132037c6810dde020c51c871c80c7001401181e880bb231c0de823504b2388a02dc4cb0b7e08fc018803c808f08940a340438ab6405c12982d9083e211a01ec003037e00f400184f1033a001400d870d137e00bc07e8e23008616e40c9403d800604fc0df819d007a00be06c802e807b156c429402f937e00f402d8e23005e011c05d8016808f00bc71181170b2a011a02dc00500b61b6c36b8adc80b700f402d80ef00dd016e01e805b000a017408b8c3f0b2a06141c2935d2012392c1c0405d807a016c00280bd070a3fdc9c6843f0536082c8048e3d00fa06143c885d880b7001404480f100de107c0818483090e0e048ac8181271a0e2439c940f036100f6002801b00b600f4081806f02261234086405b80ba0e1201ec005003600bc711803d008f029c00b403d978e03f2017c0bd0202044a012c241046e091c0cc82a8800b018c012870b137e02740a68151000a04dc0178181015a016c1cb80470116368c01e83190312251c658899909de1bd434c9333026a1374069811d01f1016e4df8753196100be04e8025000a04dc06c814d027e1c2c031807d0ca6003c15083a321c644941749271024e00bc02b85a305560dc433c805b017e0aa47cb8249018a0844001801880b719e4212854312a23c5477d8ecd0ac615840b6830103a100be04e8025000a04dc0a6800f21c649c41d182e90ca61c2c150912500c60e240a880d9137e08dc14e8425069a503c00c81b100063adc9df4005800a015c0124005a2560dfc13d829100c601f4012870b013a03640028181029a04fc4df86e1232a168c37091810e66107c017805b278100160c085a30dc21b2c2598179000a2e0c3e9881b0e0614e48c040bf805e311c15440ad937e031c466409d804a058c0c28063004a0e14160832d00620062012c02501b202ac3864025804a45ac012809d0157002c1c0409d80c601f40c085a30156034401286e1053a109452f8384804b1c3409f8025015a0a4c064839320fa0272056c00b015a44ac0c040ad80c601f400585a3015a1eb43e991db192502b6212914f26ae09a409d40ab804a1c32031d16d00c602ac8b680190eb206040d882cd0b4a1b94410827b18121b9491040a7914a03f204ec2690559024631186a680df036408a402580ca002c0dc89bf225608e4012820d07023fbc0a6906c804b002c8958025050e26fc03281b900de02443a78089029a061c7ad8bc712990096005912b10c6009204dc1e11d2e036a03fc24100aa0aa201bc3cf00f900be33c829c804f01fc000803707ae009c07e909f002207ec84b4027806e009c0b983d700fe000430b802f015a029c04d81f504e500be017803707b205cc01383d700fe000430b84ab08fa) (q (ReplayFast.packedGroup 6 0xe4c371801303d2001c10881690ef21c7433a802b048a00b437192f31f1a060413d866f18c6107c9f5807c8057000c00a80df04464fe409f8f12800f004c07e802b000e01ca015c0030046004c0f481830dc60c8c02083930de2091483886ff0ab21de4015802d8022088a015c3211e26515c7a8813f02b60602009c0030046060c371832300820e4c378825f01fa002c08c8e03044601f4009802b048a41c46568f510ab204fc05e81168057019406f8187027e32b2009c00304be380c00986e30de208440b483d10ef21c747c6867504f62fe401481e127720cca006c005001900860078242802f003c136400b8042001400b802b00160e04072837f04f601f40c0923901723acc0d886810e6500ae007802d00060c8c02080050e16008403e86e1005604fc00b8181005a00d400080030066012413383cf0c6e29c2024c55b183100d6259800104d600ce363813a805b00ac09f8005003200b43858b4b0ab6214c0ce402d802e00143858132805702ac002401780e20016007803325960014010802d0532019c03e8035261e4dac0f081cb0e2a005c8b58693016a06c4197801900562baa01ac035057e00ca01ac033005a0a646d1886121c500ce895802d8002003c0cf802100fa06042d186e1000a1e6c3f787130dfe1f4c7cb87a10e8a19e48dc827b005a00649de890f019e00bc1c48383027e0ea40b8402f8dc21c743658c72805b000c06586f100650086010916d00310086191828b0646017c0c080190dca1e543f788170f9a05cc72881aa80230054008401f84de000c0a3401180221c2c007800d06461b94000801f0042456c017402180020034191800f0022007c05481a1048e06b40b9802d04d60adc1108021098a03a408480e50ca60264089402d84d61b9403e80db100e1c4c3d2876502ce4f7a013cf6320c6060491181b0803f0d3400640118022013c0064011801e003401a8001001a0c8c37287130eca0d34054801f002201f431783c0803f018402e401184d60c8c05486e50f361c5c38987a10eca00440f093df227a10342038f8e80230bec74b81b10cf60242006c01f033e003400f801100060b4418a8027137e0124371802c809300340018001028d00b600182d103621fbc3cd8f970e2e008c06686a7188e185c31481af212644ba013c1b103020b3434a8c9d168d00460068011217226fc6c14011804e003421186f3137e004436e85b7162600b2008c4c501720044196402d801a00041314027801a1bcc2d985870dba02e4116805a803f00344df8027003e00b4394401f804e003400f85ad137e0cb426a80230161007e3858027001a0004043801e8073156408a401f8362000c024807d0b4237fc3cd87c7003e00e2024c1b100fa16846ff80030c3e186c0c181e904ce084413e88070e020f443a186af03c20cc406081770afe2a6201cc1830256092a013c00d065a06044df800d004e00b403e800103c21eac001863702c100467fb8011054643ea016c42320c616ac0c54027801a00040d88051030237fc5a3401f9196170c15381e70421003600084f10076156413780099ba6205c0884001801a12e48ab8027001e002403e800101b6007c014c1590301007e004801f1a3a023a013c009003e023c0138d1d0301009e0148001004e000c1a681ee805309a4004807d0b46009c00186e1001e1abc0f58028804f007c007800902ae060403e8637035e00040f484b922f6138c06083c9043a027c0d940018012007c0008027014212f407e8e0302e5009e004801f011e1bcc0008617097203f4016917b09c612f47e08d9701ae340c10d8e89004e087c8ef827107de0c3434d402d8012028200fc0fd005a00e4004852f014245ec80c90d507a6035c024801f1a0605ca016c03903c2002403e84b9013e42fc379802d0361012602b870c807312e407e852f22ae00e407e8053009200247f1807c80a703f4004807d0a5e0284934917b21aa450c1e4802700d10126004852f21aa0f2412e800900fa0b0c1c58ef1036100e680a80fc80531bc40354027a4d20a5c6c882cb08be19c2004c009001b14bc07e4009a2f603f486a83d701ae038c004800f001a014c856400d81c605ca004c009001a03f429780e31a0a24640b9400d801a134c07e400d801a03f407180a3092a066a006c0fd001e450407181b1033600e420b8b8f0dca050a004c009002a0024059800f097229fc86a83d7001a51f42d680170e760a7c85c8081042e24640f6400d801e002453f800d0b6200a2006c00f001229fc86a83d701f60484071852f004e02cc25c800d0092182485c85070a12296c04c843f012e121c16680eb05a63da46b384031ef900360c0800f001229fc86a83d70242038c2978027016612e4014800d1f5a035485c85070a1201b40d880e1023e018c0378055012a06ea037c2a50dca01ba02ac42500aa370c65984031b7d018e0f78095054d00a686a83d7137e430a013c0b304b63a548b84009801e04a405984b900ee0f641eb801700fe0cb4041901d02420024013806d217206c4698864f015e0b3434a8dc7025a09f2013c1a32282193a004c07707b20cb4041901d00fe02cc1eb80270666002403d884504f61b94014402780ee0f641968083203a444c03f800f025202cc74a84b9004e01e426f90b90dce141c0d883f501c204948b18181059a) (ReplayFast.packedGroup 4 0x5c00380130646012c1628019069a1b94120921f0fde1d84a3a813f27d209ec3ca881710ae06c43cd879703020aa400e86e7004a006c6f280ed029d009615480b9022e044c077841f048e009401b87d8803b1b940b4812f0e3a1de43cb86750cf6434c0d8827b0b66318c339807d083e0f44228853e8033001c00b8013069a013c37287ef00463e5c0d7885703622114018870c802f09b4009c013002a007413b4013839a006413a8007033613c43f787611f1a09ec3ca881706e20b5c1078250800f001c278870b002e06fc3ca87ef102e1d84013803d04ee003c13a81c9238e0114009402789e200ec2ac8110802f003c014800709e2005c37f876b004e0d3405489828053001c27880170fde1d849a287c70272205c014802d009a00d40be4027802e0dc41628029000e13c40f08173069a009c06d40178052004400b40298016005c003802d09e21fbc3b08795102e0c7c9f4827b02e60a2c7ae807d03c21abc07f8028806b07ac1d285c701fe0602019c00f058900b6003819d005a0f3c0be402d800e05cc016870b079200cc00384f1006a0f3c28c807d0d0a078440387130f4a1d949ef80cf000e021201ac1bb007606b42ac851924ad00ce00381be805b001c0ce402b819e0212009c55902a9001e0018323004603f402081830de2))) (q (q (ReplayFast.packedGroup 3 0x1c0028015003602940dd401b808e00140c086e30cf21e5440b8c4700421bfc3bc8795102e0e44361871d0e12107c366855928ea04fc0a28114802b1b8c0c086ff0ef21e5440b80150cf21b8c3ca88170066033c19186e3100e1e9438e93ab0d9606c426b83c902e6443400bc02f00f900560c08229039e0e445c080750d861c2409f841f0071001600380050021004e007801500260c8c00b819c803309ec3dd81b0802f001c00983230336004c0258017058a0064372834d04820bec1ae921f035e060438987950fde1e6c08386bb0eca205c80887610eb6215ca3a81b1031a006c22381090136010c02c815c8037) (ReplayFast.packedGroup 2 0xd340b9804d007e036a006c0030646004c04280030dca002c40387a50f2a205c37f8779000a002419180cf069a003c0b982c50486434c9d5827b0362083c74b801680130374001c01f0026001c00686e300121bfc3bc8003000a008c0208223276e2cf400c8f8c80131b8c009803b0ab20022002c0470026)) (q (ReplayFast.packedGroup 1 0x24002800d00161bfc1a6876b00560572006c0050026000c372800f069a05d4389876500220572002c003000a078400681e10dca0c8c3ca87e3001e) (ReplayFast.packedGroup 0 0x8007033e004c00186e50646)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok43683 : (runProg 6 (evenMask 217) (s43683,get4 s43683 0) p43683).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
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
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3951 := (m.poolC true [49] [2, 4] 1 0 (by decide))
  have Z3959 := (m.poolC true [52] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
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
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [57] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 30] [57] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6257 := (m.poolC false [12, 30] [57] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6489 := (m.poolC false [20, 54] [57] 0 0 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6573 := (m.poolC false [30, 34] [57] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6585 := (m.poolC false [30, 43] [57] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6669 := (m.poolC false [36, 54] [57] 0 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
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
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h32 h36 h46 h54 h63 h64 h66 h89 h94 h100 h107 h124 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u96 := (R u32 Z1606 32)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u127 := (R u63 Z3211 63)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s43683 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z3866,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z905,Z4863,Z905,Z905⟩,⟨(R u36 Z1826 36),(R Z5582 u124 124),(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨Z2652,Z7199,Z2652,Z2652⟩⟩,⟨⟨(R u71 Z327 71),Z4124,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1028,Z5043,Z1028,Z1028⟩,⟨(R u71 Z2013 71),(R Z5858 u124 124),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u63 Z2836 63),Z7480,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u107 Z535 107),Z4356,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u32 Z1202 32),Z5202,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u107 Z2230 107),Z6806,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u63 Z3231 63),Z7698,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R Z699 u94 94),(R Z4704 u124 124),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R (R (R Z1496 u89 89) u94 94) u125 125),Z5399,(R (R (R Z1496 u89 89) u94 94) u125 125),(R (R (R Z1496 u89 89) u94 94) u125 125)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6920,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3619,Z7851,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3914,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z952,Z4894,Z952,Z952⟩,⟨Z1874,(R Z5745 u124 124),Z1874,Z1874⟩,⟨Z2671,Z7276,Z2671,Z2671⟩⟩,⟨⟨(R u71 Z364 71),(R Z4184 u124 124),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1070,Z5073,Z1070,Z1070⟩,⟨Z2070,Z6581,Z2070,Z2070⟩,⟨Z2878,Z7521,Z2878,Z2878⟩⟩,⟨⟨Z574,(R Z4416 u124 124),Z574,Z574⟩,⟨(R u57 Z1248 57),(R Z5275 u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u36 Z2257 36),Z6826,(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨Z3372,Z7771,Z3372,Z3372⟩⟩,⟨⟨(R u71 Z748 71),(R Z4749 u124 124),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1603 u96 96) u127 127),Z5425,(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨(R u57 Z2509 57),Z6971,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3710⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4018,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z977,Z4944,Z977,Z977⟩,⟨Z1921,Z5776,Z1921,Z1921⟩,⟨Z2693,Z7362,Z2693,Z2693⟩⟩,⟨⟨Z440,Z4256,Z440,Z440⟩,⟨Z1108,Z5096,Z1108,Z1108⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6749,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R Z2927 u118 118),Z7604,(R Z2927 u118 118),(R Z2927 u118 118)⟩⟩,⟨⟨Z603,Z4578,Z603,Z603⟩,⟨Z1385,Z5323,Z1385,Z1385⟩,⟨(R (R Z2318 u46 46) u61 61),Z6854,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3455,Z7793,Z3455,Z3455⟩⟩,⟨⟨(R Z805 u96 96),Z4781,(R Z805 u96 96),(R Z805 u96 96)⟩,⟨(R u65 Z1701 65),Z5481,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2581 u54 54),Z7022,(R Z2581 u54 54),(R Z2581 u54 54)⟩,Z3775⟩⟩,⟨⟨⟨Z288,Z4067,Z288,Z288⟩,⟨Z1000,Z4976,Z1000,Z1000⟩,⟨Z1963,(R Z5830 u124 124),Z1963,Z1963⟩,⟨(R Z2745 u61 61),Z7442,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨Z479,Z4302,Z479,Z479⟩,⟨(R u71 Z1165 71),Z5168,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2177,Z6773,Z2177,Z2177⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7642,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z649,Z4656,Z649,Z649⟩,⟨(R u32 (R u28 Z1407 28) 32),(R Z5371 u124 124),(R u32 (R u28 Z1407 28) 32),(R u32 (R u28 Z1407 28) 32)⟩,⟨(R u63 Z2415 63),Z6872,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3546,Z7821,Z3546,Z3546⟩⟩,⟨⟨Z864,Z4805,Z864,Z864⟩,⟨(R Z1763 u66 66),Z5543,(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨Z2620,Z7074,Z2620,Z2620⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3875,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z914 u66 66),Z4876,(R Z914 u66 66),(R Z914 u66 66)⟩,⟨(R u36 Z1830 36),Z5711,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨Z2659,Z7239,Z2659,Z2659⟩⟩,⟨⟨(R u71 Z331 71),Z4131,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1041,(R Z5049 u124 124),Z1041,Z1041⟩,⟨(R u71 Z2021 71),(R Z5869 u124 124),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2854,Z7487,Z2854,Z2854⟩⟩,⟨⟨(R u28 Z549 28),(R Z4363 u124 124),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨Z1215,(R Z5206 u124 124),Z1215,Z1215⟩,⟨(R u107 Z2235 107),Z6811,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7703,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z4715 u124 124),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1553,Z5404,Z1553,Z1553⟩,⟨(R (R Z2480 u46 46) u64 64),Z6926,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3649⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3974,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z964,(R Z4901 u124 124),Z964,Z964⟩,⟨Z1897,Z5761,Z1897,Z1897⟩,⟨Z2675,Z7288,Z2675,Z2675⟩⟩,⟨⟨(R u71 Z368 71),Z4196,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1075,Z5080,Z1075,Z1075⟩,⟨(R Z2078 u100 100),Z6685,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R (R Z2902 u54 54) u64 64),Z7557,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨Z581,Z4532,Z581,Z581⟩,⟨(R u28 Z1302 28),Z5298,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2261,Z6831,Z2261,Z2261⟩,⟨Z3382,Z7777,Z3382,Z3382⟩⟩,⟨⟨(R u32 Z770 32),Z4757,(R u32 Z770 32),(R u32 Z770 32)⟩,⟨(R u32 (R u28 Z1612 28) 32),Z5456,(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,⟨(R u57 Z2525 57),Z6978,(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3735⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4028,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u28 Z981 28),Z4948,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1925,(R Z5781 u124 124),Z1925,Z1925⟩,⟨(R (R Z2713 u100 100) u124 124),Z7369,(R (R Z2713 u100 100) u124 124),(R (R Z2713 u100 100) u124 124)⟩⟩,⟨⟨Z456,Z4275,Z456,Z456⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5100 u124 124),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u121 Z2128 121),Z6757,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2939 57),Z7612,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z621,(R Z4584 u124 124),Z621,Z621⟩,⟨(R (R Z1391 u89 89) u92 92),Z5333,(R (R Z1391 u89 89) u92 92),(R (R Z1391 u89 89) u92 92)⟩,⟨Z2334,Z6858,Z2334,Z2334⟩,⟨Z3491,Z7801,Z3491,Z3491⟩⟩,⟨⟨(R Z809 u96 96),Z4788,(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z1712,Z5490,Z1712,Z1712⟩,⟨(R Z2586 u54 54),Z7038,(R Z2586 u54 54),(R Z2586 u54 54)⟩,Z3782⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4092,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨Z1009,Z5015,Z1009,Z1009⟩,⟨(R (R Z1974 u110 110) u118 118),Z5838,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨Z2764,Z7457,Z2764,Z2764⟩⟩,⟨⟨(R Z488 u66 66),(R Z4306 u124 124),(R Z488 u66 66),(R Z488 u66 66)⟩,⟨(R u71 Z1172 71),(R Z5176 u124 124),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2187 u110 110) u122 122),Z6785,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7656,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z653,(R Z4665 u124 124),Z653,Z653⟩,⟨(R u32 (R u28 Z1411 28) 32),Z5377,(R u32 (R u28 Z1411 28) 32),(R u32 (R u28 Z1411 28) 32)⟩,⟨Z2429,Z6879,Z2429,Z2429⟩,⟨Z3569,Z7826,Z3569,Z3569⟩⟩,⟨⟨Z879,Z4809,Z879,Z879⟩,⟨(R Z1791 u43 43),Z5548,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2635,Z7078,Z2635,Z2635⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3879,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z940,Z4883,Z940,Z940⟩,⟨(R u36 Z1834 36),(R Z5715 u124 124),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2663,Z7261,Z2663,Z2663⟩⟩,⟨⟨(R u7 Z335 7),Z4160,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1051,Z5057,Z1051,Z1051⟩,⟨Z2030,Z6081,Z2030,Z2030⟩,⟨Z2863,Z7500,Z2863,Z2863⟩⟩,⟨⟨Z557,Z4392,Z557,Z557⟩,⟨Z1227,(R Z5233 u124 124),Z1227,Z1227⟩,⟨(R u107 Z2239 107),Z6815,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3323,Z7714,Z3323,Z3323⟩⟩,⟨⟨(R u7 Z720 7),Z4735,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u63 (R u32 Z1557 32) 63),Z5409,(R u63 (R u32 Z1557 32) 63),(R u63 (R u32 Z1557 32) 63)⟩,⟨(R u128 Z2488 128),Z6934,(R u128 Z2488 128),(R u128 Z2488 128)⟩,Z3665⟩⟩,⟨⟨⟨Z162,Z3984,Z162,Z162⟩,⟨Z969,Z4916,Z969,Z969⟩,⟨Z1902,(R Z5766 u124 124),Z1902,Z1902⟩,⟨Z2679,Z7298,Z2679,Z2679⟩⟩,⟨⟨(R u1 Z398 1),Z4236,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1082,Z5084,Z1082,Z1082⟩,⟨Z2083,Z6723,Z2083,Z2083⟩,⟨Z2911,Z7571,Z2911,Z2911⟩⟩,⟨⟨Z590,Z4559,Z590,Z590⟩,⟨(R (R (R Z1339 u89 89) u94 94) u122 122),(R Z5310 u124 124),(R (R (R Z1339 u89 89) u94 94) u122 122),(R (R (R Z1339 u89 89) u94 94) u122 122)⟩,⟨(R u107 Z2275 107),Z6836,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3388,Z7785,Z3388,Z3388⟩⟩,⟨⟨Z780,Z4763,Z780,Z780⟩,⟨(R u1 Z1668 1),(R Z5462 u124 124),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u121 Z2542 121),Z6990,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3741⟩⟩,⟨⟨⟨Z261,(R Z4044 u124 124),Z261,Z261⟩,⟨(R u28 Z985 28),Z4956,(R u28 Z985 28),(R u28 Z985 28)⟩,⟨(R (R Z1945 u46 46) u54 54),Z5817,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R (R Z2718 u100 100) u124 124),Z7402,(R (R Z2718 u100 100) u124 124),(R (R Z2718 u100 100) u124 124)⟩⟩,⟨⟨Z461,Z4287,Z461,Z461⟩,⟨(R u7 Z1135 7),Z5143,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2151,Z6761,Z2151,Z2151⟩,⟨(R u57 Z2946 57),Z7625,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z631,Z4634,Z631,Z631⟩,⟨(R u28 Z1398 28),(R Z5338 u124 124),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R (R Z2344 u110 110) u125 125),Z6863,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3519,Z7809,Z3519,Z3519⟩⟩,⟨⟨(R u1 Z823 1),Z4793,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1729,Z5496,Z1729,Z1729⟩,⟨Z2602,Z7062,Z2602,Z2602⟩,Z3789⟩⟩,⟨⟨⟨(R u71 Z318 71),Z4100,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1018 u92 92),Z5030,(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨(R u7 Z1987 7),(R Z5845 u124 124),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z2770 u118 118) u125 125),Z7463,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨Z493,Z4316,Z493,Z493⟩,⟨Z1182,Z5184,Z1182,Z1182⟩,⟨(R u107 Z2219 107),Z6790,(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7665,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4676,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1447,Z5390,Z1447,Z1447⟩,⟨(R u107 Z2438 107),Z6892,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3591,Z7832,Z3591,Z3591⟩⟩,⟨⟨Z891,(R Z4824 u124 124),Z891,Z891⟩,⟨(R Z1814 u100 100),Z5567,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2643,Z7111,Z2643,Z2643⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3883,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z945,(R Z4887 u124 124),Z945,Z945⟩,⟨(R u36 Z1838 36),Z5734,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨Z2667,Z7267,Z2667,Z2667⟩⟩,⟨⟨(R u7 Z344 7),Z4176,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1058,Z5063,Z1058,Z1058⟩,⟨Z2045,Z6341,Z2045,Z2045⟩,⟨Z2874,Z7510,Z2874,Z2874⟩⟩,⟨⟨(R u28 Z563 28),Z4407,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R Z1233 u96 96),Z5271,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R u36 Z2253 36),Z6820,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3337,Z7728,Z3337,Z3337⟩⟩,⟨⟨(R u71 Z740 71),Z4745,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1591,(R Z5415 u124 124),Z1591,Z1591⟩,⟨(R u128 Z2499 128),Z6943,(R u128 Z2499 128),(R u128 Z2499 128)⟩,Z3677⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u100 100),Z3992,(R (R Z190 u66 66) u100 100),(R (R Z190 u66 66) u100 100)⟩,⟨Z973,(R Z4935 u124 124),Z973,Z973⟩,⟨Z1911,Z5771,Z1911,Z1911⟩,⟨(R u36 Z2683 36),Z7334,(R u36 Z2683 36),(R u36 Z2683 36)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4248 u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5091,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6731,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u128 Z2921 128),Z7597,(R u128 Z2921 128),(R u128 Z2921 128)⟩⟩,⟨⟨(R Z596 u92 92),Z4568,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u28 Z1346 28),Z5319,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2306,Z6849,Z2306,Z2306⟩,⟨Z3446,Z7789,Z3446,Z3446⟩⟩,⟨⟨Z795,Z4769,Z795,Z795⟩,⟨(R u65 Z1694 65),Z5468,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2550 121),Z7007,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3759⟩⟩,⟨⟨⟨Z269,Z4059,Z269,Z269⟩,⟨Z989,(R Z4964 u124 124),Z989,Z989⟩,⟨(R (R Z1950 u46 46) u54 54),Z5824,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7420,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z472,Z4296,Z472,Z472⟩,⟨(R u7 Z1148 7),Z5152,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2162 u46 46),Z6766,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u121 Z2956 121),Z7634,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z641,(R Z4642 u124 124),Z641,Z641⟩,⟨(R u28 Z1403 28),Z5367,(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨Z2401,Z6867,Z2401,Z2401⟩,⟨Z3528,Z7813,Z3528,Z3528⟩⟩,⟨⟨(R u65 Z849 65),(R Z4797 u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1755,Z5503,Z1755,Z1755⟩,⟨(R (R Z2611 u118 118) u122 122),Z7069,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z3806⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4108,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1022 u92 92),Z5037,(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨(R u7 Z1995 7),Z5853,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u63 Z2827 63),Z7469,(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨Z525,Z4340,Z525,Z525⟩,⟨(R u32 Z1196 32),Z5193,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R u107 Z2223 107),Z6795,(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨(R u28 Z3081 28),Z7672,(R u28 Z3081 28),(R u28 Z3081 28)⟩⟩,⟨⟨Z679,(R Z4688 u124 124),Z679,Z679⟩,⟨(R (R Z1471 u30 30) u61 61),Z5394,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2459,Z6909,Z2459,Z2459⟩,⟨Z3596,Z7843,Z3596,Z3596⟩⟩,⟨⟨Z897,(R Z4857 u124 124),Z897,Z897⟩,⟨(R u36 Z1822 36),Z5573,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2647,Z7167,Z2647,Z2647⟩,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3868,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z908,Z4864,Z908,Z908⟩,⟨(R u36 Z1827 36),(R Z5584 u124 124),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2655,Z7200,Z2655,Z2655⟩⟩,⟨⟨(R u71 Z328 71),Z4126,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1030,Z5044,Z1030,Z1030⟩,⟨(R u71 Z2016 71),(R Z5860 u124 124),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u63 Z2839 63),Z7481,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u107 Z538 107),Z4360,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1205,Z5203,Z1205,Z1205⟩,⟨(R u107 Z2232 107),Z6807,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7699,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z4712,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R (R Z1497 u94 94) u125 125),Z5400,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6923,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3620,Z7852,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3951,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z954,Z4895,Z954,Z954⟩,⟨Z1877,Z5747,Z1877,Z1877⟩,⟨(R u36 Z2672 36),Z7278,(R u36 Z2672 36),(R u36 Z2672 36)⟩⟩,⟨⟨(R u71 Z365 71),Z4189,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1072,Z5074,Z1072,Z1072⟩,⟨Z2071,Z6585,Z2071,Z2071⟩,⟨Z2884,Z7531,Z2884,Z2884⟩⟩,⟨⟨Z576,Z4522,Z576,Z576⟩,⟨Z1288,Z5287,Z1288,Z1288⟩,⟨Z2258,Z6827,Z2258,Z2258⟩,⟨Z3373,Z7772,Z3373,Z3373⟩⟩,⟨⟨(R u71 Z749 71),Z4752,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1604 u96 96) u127 127),Z5426,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R u57 Z2512 57),Z6973,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3712⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4020,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u28 Z978 28),Z4945,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1922,(R Z5777 u124 124),Z1922,Z1922⟩,⟨Z2696,Z7366,Z2696,Z2696⟩⟩,⟨⟨Z450,Z4260,Z450,Z450⟩,⟨Z1114,Z5097,Z1114,Z1114⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6752,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u57 Z2933 57),Z7605,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z605,Z4580,Z605,Z605⟩,⟨(R (R Z1388 u89 89) u92 92),Z5324,(R (R Z1388 u89 89) u92 92),(R (R Z1388 u89 89) u92 92)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6855,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3456,Z7796,Z3456,Z3456⟩⟩,⟨⟨Z806,(R Z4782 u124 124),Z806,Z806⟩,⟨(R u65 Z1703 65),Z5484,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2582 u54 54),Z7023,(R Z2582 u54 54),(R Z2582 u54 54)⟩,Z3776⟩⟩,⟨⟨⟨Z289,Z4068,Z289,Z289⟩,⟨Z1002,(R Z4977 u124 124),Z1002,Z1002⟩,⟨(R (R Z1971 u110 110) u118 118),Z5832,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨Z2757,Z7453,Z2757,Z2757⟩⟩,⟨⟨Z482,Z4303,Z482,Z482⟩,⟨(R u71 Z1167 71),(R Z5170 u124 124),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2183 u110 110) u122 122),Z6779,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7652,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z650,Z4658,Z650,Z650⟩,⟨(R u28 Z1408 28),Z5374,(R u28 Z1408 28),(R u28 Z1408 28)⟩,⟨(R u63 Z2417 63),Z6874,(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3563,Z7822,Z3563,Z3563⟩⟩,⟨⟨Z873,Z4806,Z873,Z873⟩,⟨(R (R Z1764 u66 66) u100 100),Z5544,(R (R Z1764 u66 66) u100 100),(R (R Z1764 u66 66) u100 100)⟩,⟨Z2623,Z7075,Z2623,Z2623⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3876,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z915 u66 66),Z4877,(R Z915 u66 66),(R Z915 u66 66)⟩,⟨(R u36 Z1831 36),Z5712,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2660,Z7247,Z2660,Z2660⟩⟩,⟨⟨(R u71 Z332 71),Z4136,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1044,Z5051,Z1044,Z1044⟩,⟨(R u71 Z2022 71),Z5969,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2855,Z7488,Z2855,Z2855⟩⟩,⟨⟨(R u28 Z552 28),(R Z4364 u124 124),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨Z1220,Z5212,Z1220,Z1220⟩,⟨(R u107 Z2236 107),Z6812,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u128 (R u126 Z3304 126) 128),Z7704,(R u128 (R u126 Z3304 126) 128),(R u128 (R u126 Z3304 126) 128)⟩⟩,⟨⟨Z705,(R Z4716 u124 124),Z705,Z705⟩,⟨(R u32 Z1554 32),Z5405,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2485,Z6928,Z2485,Z2485⟩,Z3656⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3976,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z966,Z4905,Z966,Z966⟩,⟨Z1898,Z5762,Z1898,Z1898⟩,⟨(R u36 Z2676 36),Z7290,(R u36 Z2676 36),(R u36 Z2676 36)⟩⟩,⟨⟨(R u71 Z369 71),Z4200,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1076,Z5081,Z1076,Z1076⟩,⟨(R Z2079 u100 100),Z6714,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R (R Z2904 u54 54) u64 64),Z7561,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨Z583,Z4540,Z583,Z583⟩,⟨(R Z1313 u30 30),(R Z5301 u124 124),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R u36 Z2262 36),Z6833,(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨Z3384,Z7778,Z3384,Z3384⟩⟩,⟨⟨Z771,Z4758,Z771,Z771⟩,⟨(R u32 Z1614 32),Z5457,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u121 Z2535 121),Z6980,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3737⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4036,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z982,Z4949,Z982,Z982⟩,⟨Z1928,Z5783,Z1928,Z1928⟩,⟨(R Z2714 u124 124),Z7375,(R Z2714 u124 124),(R Z2714 u124 124)⟩⟩,⟨⟨Z457,Z4276,Z457,Z457⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5113 u124 124),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2136,Z6758,Z2136,Z2136⟩,⟨(R u57 Z2940 57),Z7613,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z626,Z4624,Z626,Z626⟩,⟨(R Z1393 u89 89),Z5334,(R Z1393 u89 89),(R Z1393 u89 89)⟩,⟨Z2336,Z6859,Z2336,Z2336⟩,⟨Z3495,Z7804,Z3495,Z3495⟩⟩,⟨⟨(R Z810 u96 96),Z4789,(R Z810 u96 96),(R Z810 u96 96)⟩,⟨(R u36 Z1723 36),(R Z5492 u124 124),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2589,Z7053,Z2589,Z2589⟩,Z3783⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4094,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨Z1012,Z5017,Z1012,Z1012⟩,⟨(R (R Z1975 u110 110) u118 118),Z5839,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R (R Z2766 u118 118) u125 125),Z7458,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R Z490 u66 66),(R Z4307 u124 124),(R Z490 u66 66),(R Z490 u66 66)⟩,⟨(R u71 Z1174 71),Z5178,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2188 u110 110) u122 122),Z6786,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨(R u57 Z3020 57),Z7658,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z654,(R Z4666 u124 124),Z654,Z654⟩,⟨(R u32 (R u28 Z1412 28) 32),Z5378,(R u32 (R u28 Z1412 28) 32),(R u32 (R u28 Z1412 28) 32)⟩,⟨Z2431,Z6883,Z2431,Z2431⟩,⟨Z3570,Z7827,Z3570,Z3570⟩⟩,⟨⟨Z882,Z4810,Z882,Z882⟩,⟨(R u107 Z1802 107),(R Z5549 u124 124),(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨Z2637,Z7079,Z2637,Z2637⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3880,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z942,Z4884,Z942,Z942⟩,⟨(R u36 Z1835 36),Z5727,(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨Z2664,Z7263,Z2664,Z2664⟩⟩,⟨⟨(R u7 Z336 7),Z4164,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1053,Z5058,Z1053,Z1053⟩,⟨(R u36 Z2041 36),Z6257,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨Z2864,Z7503,Z2864,Z2864⟩⟩,⟨⟨(R u28 Z558 28),Z4396,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R Z1229 u96 96),Z5262,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u107 Z2240 107),Z6816,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3325,Z7717,Z3325,Z3325⟩⟩,⟨⟨(R u71 Z733 71),Z4736,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u63 (R u32 Z1560 32) 63),(R Z5410 u124 124),(R u63 (R u32 Z1560 32) 63),(R u63 (R u32 Z1560 32) 63)⟩,⟨Z2489,Z6937,Z2489,Z2489⟩,Z3670⟩⟩,⟨⟨⟨Z184,Z3986,Z184,Z184⟩,⟨Z970,Z4918,Z970,Z970⟩,⟨Z1903,Z5768,Z1903,Z1903⟩,⟨(R u36 Z2680 36),Z7301,(R u36 Z2680 36),(R u36 Z2680 36)⟩⟩,⟨⟨(R u65 Z415 65),Z4240,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1088,Z5085,Z1088,Z1088⟩,⟨(R u57 Z2089 57),Z6725,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u128 Z2912 128),Z7577,(R u128 Z2912 128),(R u128 Z2912 128)⟩⟩,⟨⟨(R Z593 u92 92),Z4562,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),Z5313,(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨Z2281,Z6837,Z2281,Z2281⟩,⟨Z3390,Z7786,Z3390,Z3390⟩⟩,⟨⟨Z785,Z4764,Z785,Z785⟩,⟨(R u1 Z1672 1),Z5465,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2544 121),Z6991,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3754⟩⟩,⟨⟨⟨Z265,Z4052,Z265,Z265⟩,⟨Z986,Z4960,Z986,Z986⟩,⟨(R Z1947 u54 54),Z5819,(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨Z2719,Z7407,Z2719,Z2719⟩⟩,⟨⟨Z467,Z4288,Z467,Z467⟩,⟨(R u7 Z1137 7),(R Z5146 u124 124),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2157 u46 46),Z6762,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 Z2947 57),Z7628,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z632,Z4635,Z632,Z632⟩,⟨(R u32 (R u28 Z1399 28) 32),Z5363,(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,⟨(R (R Z2345 u110 110) u125 125),Z6864,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3521,Z7810,Z3521,Z3521⟩⟩,⟨⟨(R u65 Z840 65),Z4794,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1743,(R Z5497 u124 124),Z1743,Z1743⟩,⟨(R (R Z2607 u118 118) u122 122),Z7064,(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩,Z3801⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4104,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1019,Z5032,Z1019,Z1019⟩,⟨(R u7 Z1990 7),Z5847,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z2771 u125 125),Z7464,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z514,Z4330,Z514,Z514⟩,⟨Z1186,(R Z5185 u124 124),Z1186,Z1186⟩,⟨(R u107 Z2220 107),Z6791,(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z7668,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4680,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1461,Z5391,Z1461,Z1461⟩,⟨(R u107 Z2440 107),Z6895,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3593,Z7833,Z3593,Z3593⟩⟩,⟨⟨Z892,Z4849,Z892,Z892⟩,⟨(R u36 Z1819 36),Z5568,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2644,Z7144,Z2644,Z2644⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3884,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z947,Z4889,Z947,Z947⟩,⟨(R u36 Z1839 36),(R Z5736 u124 124),(R u36 Z1839 36),(R u36 Z1839 36)⟩,⟨Z2668,Z7268,Z2668,Z2668⟩⟩,⟨⟨(R u71 Z361 71),Z4180,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1060,Z5066,Z1060,Z1060⟩,⟨(R u36 Z2047 36),Z6489,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R Z2875 u127 127),Z7513,(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R u28 Z565 28),Z4408,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R Z1234 u96 96),Z5272,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2254,Z6821,Z2254,Z2254⟩,⟨Z3341,Z7732,Z3341,Z3341⟩⟩,⟨⟨(R u71 Z742 71),Z4746,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1600 u96 96),Z5421,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R u128 Z2500 128),Z6950,(R u128 Z2500 128),(R u128 Z2500 128)⟩,Z3701⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u100 100),Z3996,(R (R Z191 u66 66) u100 100),(R (R Z191 u66 66) u100 100)⟩,⟨Z974,Z4937,Z974,Z974⟩,⟨Z1914,(R Z5772 u124 124),Z1914,Z1914⟩,⟨Z2684,Z7336,Z2684,Z2684⟩⟩,⟨⟨(R u65 Z428 65),Z4253,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5092,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u121 Z2115 121),Z6733,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u128 Z2922 128),Z7598,(R u128 Z2922 128),(R u128 Z2922 128)⟩⟩,⟨⟨(R Z597 u92 92),Z4570,(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R u28 Z1347 28),Z5320,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2310,Z6850,Z2310,Z2310⟩,⟨Z3451,Z7790,Z3451,Z3451⟩⟩,⟨⟨Z797,Z4774,Z797,Z797⟩,⟨(R u65 Z1695 65),Z5469,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2551 121),Z7008,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3760⟩⟩,⟨⟨⟨Z270,Z4060,Z270,Z270⟩,⟨(R u28 Z990 28),Z4972,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨Z1951,Z5825,Z1951,Z1951⟩,⟨(R (R Z2741 u54 54) u61 61),Z7421,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z473,Z4298,Z473,Z473⟩,⟨(R u71 Z1158 71),(R Z5155 u124 124),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2164,Z6767,Z2164,Z2164⟩,⟨(R u121 Z2961 121),Z7636,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z644,(R Z4644 u124 124),Z644,Z644⟩,⟨(R u28 Z1404 28),Z5368,(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨(R u63 Z2404 63),Z6868,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3531,Z7815,Z3531,Z3531⟩⟩,⟨⟨(R u65 Z853 65),Z4799,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1760 u66 66) u100 100),(R Z5504 u124 124),(R (R Z1760 u66 66) u100 100),(R (R Z1760 u66 66) u100 100)⟩,⟨(R (R Z2612 u118 118) u122 122),Z7070,(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩,Z3808⟩⟩,⟨⟨⟨(R u71 Z324 71),Z4112,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1023,Z5038,Z1023,Z1023⟩,⟨(R u71 Z2007 71),Z5854,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u63 Z2830 63),Z7471,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R u107 Z526 107),Z4344,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R u32 Z1197 32),Z5198,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u107 Z2224 107),Z6797,(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨(R u28 Z3091 28),Z7677,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨Z680,Z4696,Z680,Z680⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5395 u124 124),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2461,Z6911,Z2461,Z2461⟩,⟨Z3613,Z7844,Z3613,Z3613⟩⟩,⟨⟨Z899,Z4860,Z899,Z899⟩,⟨(R u36 Z1823 36),Z5574,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨Z2648,Z7193,Z2648,Z2648⟩,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3873,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z911 u66 66),Z4865,(R Z911 u66 66),(R Z911 u66 66)⟩,⟨(R u36 Z1828 36),Z5709,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2656,Z7223,Z2656,Z2656⟩⟩,⟨⟨(R u71 Z329 71),Z4128,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1032,(R Z5045 u124 124),Z1032,Z1032⟩,⟨(R u71 Z2018 71),(R Z5864 u124 124),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u63 Z2840 63),Z7484,(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨Z540,(R Z4361 u124 124),Z540,Z540⟩,⟨Z1209,Z5204,Z1209,Z1209⟩,⟨(R u107 Z2233 107),Z6809,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7701,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z4713 u124 124),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R (R (R Z1498 u89 89) u94 94) u125 125),(R Z5401 u124 124),(R (R (R Z1498 u89 89) u94 94) u125 125),(R (R (R Z1498 u89 89) u94 94) u125 125)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6924,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3644⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3959,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z958,(R Z4896 u124 124),Z958,Z958⟩,⟨Z1879,(R Z5748 u124 124),Z1879,Z1879⟩,⟨Z2673,Z7283,Z2673,Z2673⟩⟩,⟨⟨(R u71 Z366 71),Z4190,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1073,Z5077,Z1073,Z1073⟩,⟨Z2072,Z6597,Z2072,Z2072⟩,⟨(R (R Z2899 u54 54) u64 64),Z7538,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨Z577,Z4524,Z577,Z577⟩,⟨(R u28 Z1290 28),(R Z5290 u124 124),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R u36 Z2259 36),Z6828,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3375,Z7774,Z3375,Z3375⟩⟩,⟨⟨(R u71 Z751 71),Z4753,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1605 u127 127),(R Z5429 u124 124),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u57 Z2518 57),Z6975,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3713⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4022,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u28 Z979 28),Z4946,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨Z1923,Z5779,Z1923,Z1923⟩,⟨Z2699,Z7367,Z2699,Z2699⟩⟩,⟨⟨Z452,Z4272,Z452,Z452⟩,⟨(R Z1123 u94 94),Z5098,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6755,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u57 Z2935 57),Z7607,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z609,(R Z4581 u124 124),Z609,Z609⟩,⟨(R (R Z1389 u89 89) u92 92),(R Z5325 u124 124),(R (R Z1389 u89 89) u92 92),(R (R Z1389 u89 89) u92 92)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6856,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3458,Z7798,Z3458,Z3458⟩⟩,⟨⟨(R Z807 u96 96),Z4784,(R Z807 u96 96),(R Z807 u96 96)⟩,⟨(R u65 Z1704 65),(R Z5486 u124 124),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2584,Z7029,Z2584,Z2584⟩,Z3778⟩⟩,⟨⟨⟨Z293,Z4080,Z293,Z293⟩,⟨Z1006,(R Z5010 u124 124),Z1006,Z1006⟩,⟨(R Z1972 u110 110),(R Z5833 u124 124),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z2758,Z7454,Z2758,Z2758⟩⟩,⟨⟨Z485,Z4304,Z485,Z485⟩,⟨(R u71 Z1169 71),Z5173,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2185 u110 110) u122 122),Z6780,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7653,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z651,Z4659,Z651,Z651⟩,⟨(R u28 Z1409 28),Z5375,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R Z2423 u43 43),Z6876,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3566,Z7823,Z3566,Z3566⟩⟩,⟨⟨Z875,Z4807,Z875,Z875⟩,⟨Z1765,Z5545,Z1765,Z1765⟩,⟨Z2632,Z7076,Z2632,Z2632⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3877,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z916 u66 66),Z4878,(R Z916 u66 66),(R Z916 u66 66)⟩,⟨(R u36 Z1832 36),Z5713,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨Z2661,Z7257,Z2661,Z2661⟩⟩,⟨⟨(R u71 Z333 71),Z4148,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1046,(R Z5052 u124 124),Z1046,Z1046⟩,⟨(R u71 Z2023 71),Z6041,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2857,Z7490,Z2857,Z2857⟩⟩,⟨⟨(R u28 Z554 28),Z4380,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨Z1221,Z5218,Z1221,Z1221⟩,⟨(R u107 Z2237 107),Z6813,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u128 (R (R (R Z3315 u96 96) u124 124) u127 127) 128),Z7707,(R u128 (R (R (R Z3315 u96 96) u124 124) u127 127) 128),(R u128 (R (R (R Z3315 u96 96) u124 124) u127 127) 128)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4722 u124 124),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u32 Z1555 32),(R Z5406 u124 124),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u128 Z2486 128),Z6929,(R u128 Z2486 128),(R u128 Z2486 128)⟩,Z3658⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3978,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z967,Z4906,Z967,Z967⟩,⟨Z1899,Z5763,Z1899,Z1899⟩,⟨Z2677,Z7292,Z2677,Z2677⟩⟩,⟨⟨(R u71 Z370 71),Z4224,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1077,Z5082,Z1077,Z1077⟩,⟨(R Z2081 u100 100),Z6715,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u128 Z2909 128),Z7563,(R u128 Z2909 128),(R u128 Z2909 128)⟩⟩,⟨⟨Z585,Z4544,Z585,Z585⟩,⟨(R (R (R (R Z1336 u89 89) u92 92) u94 94) u122 122),(R Z5305 u124 124),(R (R (R (R Z1336 u89 89) u92 92) u94 94) u122 122),(R (R (R (R Z1336 u89 89) u92 92) u94 94) u122 122)⟩,⟨(R u107 Z2269 107),Z6834,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3385,Z7780,Z3385,Z3385⟩⟩,⟨⟨(R u32 Z774 32),Z4761,(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R u32 (R u28 Z1623 28) 32),Z5458,(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,⟨(R u121 Z2538 121),Z6983,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3738⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4040,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z983,(R Z4950 u124 124),Z983,Z983⟩,⟨Z1931,(R Z5784 u124 124),Z1931,Z1931⟩,⟨(R (R Z2716 u100 100) u124 124),Z7383,(R (R Z2716 u100 100) u124 124),(R (R Z2716 u100 100) u124 124)⟩⟩,⟨⟨Z458,Z4284,Z458,Z458⟩,⟨(R (R Z1128 u94 94) u118 118),Z5138,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z2138,Z6759,Z2138,Z2138⟩,⟨(R u57 Z2941 57),Z7622,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z628,Z4628,Z628,Z628⟩,⟨(R u32 (R u28 Z1395 28) 32),Z5336,(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,⟨Z2339,Z6861,Z2339,Z2339⟩,⟨Z3501,Z7806,Z3501,Z3501⟩⟩,⟨⟨(R u1 Z814 1),Z4791,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u36 Z1724 36),Z5494,(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨Z2590,Z7056,Z2590,Z2590⟩,Z3784⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4096,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨Z1015,Z5018,Z1015,Z1015⟩,⟨(R (R Z1976 u110 110) u118 118),Z5840,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R (R Z2767 u118 118) u125 125),Z7459,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R Z491 u66 66),(R Z4308 u124 124),(R Z491 u66 66),(R Z491 u66 66)⟩,⟨(R u71 Z1175 71),Z5180,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u107 Z2216 107),Z6788,(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨(R u57 Z3022 57),Z7659,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z657,(R Z4667 u124 124),Z657,Z657⟩,⟨(R u32 (R u28 Z1413 28) 32),Z5379,(R u32 (R u28 Z1413 28) 32),(R u32 (R u28 Z1413 28) 32)⟩,⟨(R u107 Z2432 107),Z6886,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3586,Z7828,Z3586,Z3586⟩⟩,⟨⟨Z884,(R Z4811 u124 124),Z884,Z884⟩,⟨(R u107 Z1805 107),Z5562,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2640,Z7080,Z2640,Z2640⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3881,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z943,Z4885,Z943,Z943⟩,⟨(R u36 Z1836 36),(R Z5730 u124 124),(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨Z2665,Z7265,Z2665,Z2665⟩⟩,⟨⟨(R u7 Z337 7),Z4168,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1054,Z5059,Z1054,Z1054⟩,⟨(R u36 Z2042 36),Z6313,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R Z2872 u127 127),Z7505,(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R u28 Z560 28),Z4400,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R Z1230 u96 96),(R Z5266 u124 124),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R u107 Z2241 107),Z6817,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3326,Z7722,Z3326,Z3326⟩⟩,⟨⟨(R u71 Z736 71),Z4741,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u63 Z1566 63),Z5412,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u128 Z2490 128),Z6940,(R u128 Z2490 128),(R u128 Z2490 128)⟩,Z3672⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3988,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨Z971,(R Z4919 u124 124),Z971,Z971⟩,⟨Z1905,Z5769,Z1905,Z1905⟩,⟨Z2681,Z7303,Z2681,Z2681⟩⟩,⟨⟨(R u65 Z418 65),Z4244,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5086 u124 124),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u57 Z2093 57),Z6726,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u128 Z2913 128),Z7586,(R u128 Z2913 128),(R u128 Z2913 128)⟩⟩,⟨⟨Z594,Z4564,Z594,Z594⟩,⟨Z1341,Z5316,Z1341,Z1341⟩,⟨(R (R Z2294 u100 100) u124 124),Z6838,(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩,⟨Z3413,Z7787,Z3413,Z3413⟩⟩,⟨⟨Z788,(R Z4766 u124 124),Z788,Z788⟩,⟨(R u65 Z1689 65),Z5466,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2547 121),Z7001,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3756⟩⟩,⟨⟨⟨Z267,Z4056,Z267,Z267⟩,⟨(R u28 Z987 28),Z4962,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5821 u124 124),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2731,Z7412,Z2731,Z2731⟩⟩,⟨⟨Z469,Z4290,Z469,Z469⟩,⟨(R u7 Z1141 7),Z5150,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2159 u46 46),Z6764,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R (R u57 Z2948 57) u61 61),Z7630,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z635,Z4636,Z635,Z635⟩,⟨(R u32 (R u28 Z1400 28) 32),Z5365,(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,⟨(R (R Z2346 u110 110) u125 125),Z6865,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3524,Z7811,Z3524,Z3524⟩⟩,⟨⟨(R u65 Z843 65),Z4795,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1744,Z5499,Z1744,Z1744⟩,⟨(R (R Z2608 u118 118) u122 122),Z7067,(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,Z3803⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4106,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1020 u92 92),(R Z5034 u124 124),(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨(R u7 Z1992 7),(R Z5848 u124 124),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2825,Z7465,Z2825,Z2825⟩⟩,⟨⟨Z522,Z4332,Z522,Z522⟩,⟨(R u32 Z1193 32),(R Z5188 u124 124),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R u107 Z2221 107),Z6793,(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨(R u121 Z3059 121),Z7669,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4684,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5392,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2451 u127 127),Z6897,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3594,Z7834,Z3594,Z3594⟩⟩,⟨⟨Z894,Z4852,Z894,Z894⟩,⟨(R u36 Z1820 36),(R Z5570 u124 124),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2645,Z7163,Z2645,Z2645⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3885,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z948,Z4891,Z948,Z948⟩,⟨(R u36 Z1844 36),Z5738,(R u36 Z1844 36),(R u36 Z1844 36)⟩,⟨(R u36 Z2669 36),Z7270,(R u36 Z2669 36),(R u36 Z2669 36)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4182 u124 124),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1064,Z5068,Z1064,Z1064⟩,⟨Z2058,Z6529,Z2058,Z2058⟩,⟨(R Z2876 u127 127),Z7518,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u28 Z566 28),Z4412,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u57 Z1239 57),Z5273,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2255,Z6822,Z2255,Z2255⟩,⟨Z3351,Z7769,Z3351,Z3351⟩⟩,⟨⟨(R u71 Z745 71),Z4747,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1601 u96 96) u127 127),Z5423,(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨(R Z2502 u110 110),Z6955,(R Z2502 u110 110),(R Z2502 u110 110)⟩,Z3707⟩⟩,⟨⟨⟨Z194,Z4008,Z194,Z194⟩,⟨(R u28 Z975 28),Z4941,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1919,Z5774,Z1919,Z1919⟩,⟨(R u36 Z2685 36),Z7344,(R u36 Z2685 36),(R u36 Z2685 36)⟩⟩,⟨⟨(R u65 Z431 65),Z4254,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1103,Z5094,Z1103,Z1103⟩,⟨(R u121 Z2117 121),Z6744,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2923,Z7601,Z2923,Z2923⟩⟩,⟨⟨(R Z598 u92 92),Z4574,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R u28 Z1349 28),Z5321,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2313,Z6851,Z2313,Z2313⟩,⟨Z3452,Z7791,Z3452,Z3452⟩⟩,⟨⟨Z799,Z4777,Z799,Z799⟩,⟨(R u65 Z1698 65),Z5470,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2556,Z7012,Z2556,Z2556⟩,Z3762⟩⟩,⟨⟨⟨Z271,Z4062,Z271,Z271⟩,⟨Z997,Z4973,Z997,Z997⟩,⟨Z1954,(R Z5826 u124 124),Z1954,Z1954⟩,⟨(R (R Z2743 u54 54) u61 61),Z7440,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z476,Z4299,Z476,Z476⟩,⟨(R u71 Z1161 71),Z5165,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2166,Z6770,Z2166,Z2166⟩,⟨(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),Z7639,(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125)⟩⟩,⟨⟨Z646,Z4650,Z646,Z646⟩,⟨(R u32 (R u28 Z1405 28) 32),Z5369,(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,⟨(R u63 Z2409 63),Z6869,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3534,Z7816,Z3534,Z3534⟩⟩,⟨⟨(R u65 Z856 65),Z4802,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1761 u66 66) u100 100),(R Z5506 u124 124),(R (R Z1761 u66 66) u100 100),(R (R Z1761 u66 66) u100 100)⟩,⟨Z2613,Z7071,Z2613,Z2613⟩,Z3809⟩⟩,⟨⟨⟨(R u71 Z325 71),(R Z4114 u124 124),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1025,(R Z5040 u124 124),Z1025,Z1025⟩,⟨(R u71 Z2010 71),(R Z5855 u124 124),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u63 Z2833 63),Z7472,(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨(R u107 Z529 107),Z4346,(R u107 Z529 107),(R u107 Z529 107)⟩,⟨Z1198,Z5200,Z1198,Z1198⟩,⟨(R u107 Z2225 107),Z6804,(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨(R Z3092 u64 64),Z7687,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z683,Z4700,Z683,Z683⟩,⟨Z1487,Z5397,Z1487,Z1487⟩,⟨Z2463,Z6912,Z2463,Z2463⟩,⟨Z3614,Z7845,Z3614,Z3614⟩⟩,⟨⟨Z901,Z4861,Z901,Z901⟩,⟨(R u36 Z1824 36),(R Z5575 u124 124),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨Z2649,Z7194,Z2649,Z2649⟩,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3874,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z913 u66 66),(R Z4866 u124 124),(R Z913 u66 66),(R Z913 u66 66)⟩,⟨(R u36 Z1829 36),Z5710,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨Z2658,Z7231,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z330 71),Z4130,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1038,Z5048,Z1038,Z1038⟩,⟨(R u71 Z2019 71),(R Z5866 u124 124),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2852,Z7486,Z2852,Z2852⟩⟩,⟨⟨Z546,(R Z4362 u124 124),Z546,Z546⟩,⟨Z1212,Z5205,Z1212,Z1212⟩,⟨(R u107 Z2234 107),Z6810,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7702,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z4714 u124 124),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R (R Z1499 u89 89) u125 125),Z5403,(R (R Z1499 u89 89) u125 125),(R (R Z1499 u89 89) u125 125)⟩,⟨(R Z2479 u64 64),Z6925,(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3645⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3966 u124 124),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z961,(R Z4899 u124 124),Z961,Z961⟩,⟨Z1893,(R Z5750 u124 124),Z1893,Z1893⟩,⟨(R u36 Z2674 36),Z7285,(R u36 Z2674 36),(R u36 Z2674 36)⟩⟩,⟨⟨(R u71 Z367 71),Z4192,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1074,Z5078,Z1074,Z1074⟩,⟨(R Z2077 u100 100),Z6669,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R (R Z2900 u54 54) u64 64),Z7553,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨Z579,Z4528,Z579,Z579⟩,⟨(R u28 Z1291 28),(R Z5296 u124 124),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R u36 Z2260 36),Z6830,(R u36 Z2260 36),(R u36 Z2260 36)⟩,⟨Z3378,Z7775,Z3378,Z3378⟩⟩,⟨⟨Z758,Z4754,Z758,Z758⟩,⟨(R u32 (R u28 Z1611 28) 32),Z5454,(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,⟨(R u57 Z2524 57),Z6976,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3733⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4024,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z980,Z4947,Z980,Z980⟩,⟨Z1924,Z5780,Z1924,Z1924⟩,⟨Z2705,Z7368,Z2705,Z2705⟩⟩,⟨⟨Z453,Z4274,Z453,Z453⟩,⟨(R (R Z1124 u94 94) u118 118),Z5099,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u121 Z2126 121),Z6756,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2936 57),Z7608,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z620,(R Z4582 u124 124),Z620,Z620⟩,⟨(R (R Z1390 u89 89) u92 92),Z5330,(R (R Z1390 u89 89) u92 92),(R (R Z1390 u89 89) u92 92)⟩,⟨Z2332,Z6857,Z2332,Z2332⟩,⟨Z3470,Z7799,Z3470,Z3470⟩⟩,⟨⟨(R Z808 u96 96),Z4785,(R Z808 u96 96),(R Z808 u96 96)⟩,⟨Z1706,Z5488,Z1706,Z1706⟩,⟨(R Z2585 u54 54),Z7036,(R Z2585 u54 54),(R Z2585 u54 54)⟩,Z3780⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4082,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨Z1008,Z5013,Z1008,Z1008⟩,⟨(R Z1973 u118 118),(R Z5835 u124 124),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2761,Z7456,Z2761,Z2761⟩⟩,⟨⟨(R Z487 u66 66),(R Z4305 u124 124),(R Z487 u66 66),(R Z487 u66 66)⟩,⟨(R u71 Z1171 71),Z5174,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2186 u122 122),Z6784,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3018,Z7654,Z3018,Z3018⟩⟩,⟨⟨Z652,Z4660,Z652,Z652⟩,⟨(R u28 Z1410 28),Z5376,(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R u107 Z2428 107),Z6877,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3568,Z7825,Z3568,Z3568⟩⟩,⟨⟨Z877,Z4808,Z877,Z877⟩,⟨(R u36 Z1771 36),Z5547,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨Z2634,Z7077,Z2634,Z2634⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3878,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z917,(R Z4881 u124 124),Z917,Z917⟩,⟨(R u36 Z1833 36),Z5714,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨Z2662,Z7260,Z2662,Z2662⟩⟩,⟨⟨Z334,Z4152,Z334,Z334⟩,⟨Z1050,(R Z5054 u124 124),Z1050,Z1050⟩,⟨Z2024,Z6065,Z2024,Z2024⟩,⟨Z2858,Z7499,Z2858,Z2858⟩⟩,⟨⟨(R u28 Z556 28),Z4383,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨Z1224,(R Z5220 u124 124),Z1224,Z1224⟩,⟨(R u107 Z2238 107),Z6814,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3319,Z7708,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z716 7),(R Z4724 u124 124),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u32 Z1556 32),Z5408,(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨Z2487,Z6931,Z2487,Z2487⟩,Z3663⟩⟩,⟨⟨⟨Z141,Z3980,Z141,Z141⟩,⟨Z968,Z4915,Z968,Z968⟩,⟨Z1900,Z5764,Z1900,Z1900⟩,⟨(R u36 Z2678 36),Z7295,(R u36 Z2678 36),(R u36 Z2678 36)⟩⟩,⟨⟨Z386,Z4228,Z386,Z386⟩,⟨Z1079,Z5083,Z1079,Z1079⟩,⟨(R Z2082 u100 100),Z6722,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨Z2910,Z7566,Z2910,Z2910⟩⟩,⟨⟨Z587,(R Z4548 u124 124),Z587,Z587⟩,⟨(R (R (R (R Z1337 u89 89) u92 92) u94 94) u122 122),(R Z5308 u124 124),(R (R (R (R Z1337 u89 89) u92 92) u94 94) u122 122),(R (R (R (R Z1337 u89 89) u92 92) u94 94) u122 122)⟩,⟨(R u107 Z2272 107),Z6835,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3386,Z7781,Z3386,Z3386⟩⟩,⟨⟨(R u32 Z777 32),Z4762,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),Z5459,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨(R u121 Z2541 121),Z6988,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3739⟩⟩,⟨⟨⟨Z247,(R Z4042 u124 124),Z247,Z247⟩,⟨(R u28 Z984 28),Z4955,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1937,(R Z5786 u124 124),Z1937,Z1937⟩,⟨(R (R Z2717 u100 100) u124 124),Z7392,(R (R Z2717 u100 100) u124 124),(R (R Z2717 u100 100) u124 124)⟩⟩,⟨⟨Z459,Z4286,Z459,Z459⟩,⟨(R u7 Z1132 7),Z5142,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2145,Z6760,Z2145,Z2145⟩,⟨(R u57 Z2945 57),Z7623,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z629,Z4632,Z629,Z629⟩,⟨(R u28 Z1396 28),Z5337,(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R (R Z2342 u110 110) u125 125),Z6862,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3505,Z7808,Z3505,Z3505⟩⟩,⟨⟨(R u1 Z817 1),Z4792,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u36 Z1726 36),Z5495,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨Z2596,Z7059,Z2596,Z2596⟩,Z3787⟩⟩,⟨⟨⟨(R u7 Z317 7),Z4098,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1017 u92 92),(R Z5019 u124 124),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R u7 Z1986 7),(R Z5841 u124 124),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z2769 u118 118) u125 125),Z7461,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R Z492 u66 66),Z4314,(R Z492 u66 66),(R Z492 u66 66)⟩,⟨Z1177,(R Z5181 u124 124),Z1177,Z1177⟩,⟨(R u107 Z2217 107),Z6789,(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7663,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z663,(R Z4668 u124 124),Z663,Z663⟩,⟨(R u28 Z1418 28),(R Z5380 u124 124),(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨(R u107 Z2434 107),Z6889,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3589,Z7830,Z3589,Z3589⟩⟩,⟨⟨Z885,Z4816,Z885,Z885⟩,⟨(R u107 Z1808 107),(R Z5564 u124 124),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2642,Z7081,Z2642,Z2642⟩,Z3840⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3882,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,⟨Z944,Z4886,Z944,Z944⟩,⟨(R u36 Z1837 36),Z5732,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨Z2666,Z7266,Z2666,Z2666⟩⟩,⟨⟨(R u7 Z338 7),Z4172,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1056,Z5062,Z1056,Z1056⟩,⟨Z2044,Z6329,Z2044,Z2044⟩,⟨(R Z2873 u127 127),Z7508,(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R u28 Z562 28),Z4404,(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R Z1232 u96 96),Z5270,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2242,Z6818,Z2242,Z2242⟩,⟨Z3335,Z7723,Z3335,Z3335⟩⟩,⟨⟨(R u71 Z739 71),Z4743,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1590,(R Z5413 u124 124),Z1590,Z1590⟩,⟨(R u128 Z2497 128),Z6942,(R u128 Z2497 128),(R u128 Z2497 128)⟩,Z3675⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u100 100),Z3990,(R (R Z189 u66 66) u100 100),(R (R Z189 u66 66) u100 100)⟩,⟨(R u28 Z972 28),Z4921,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1909,Z5770,Z1909,Z1909⟩,⟨(R u36 Z2682 36),Z7304,(R u36 Z2682 36),(R u36 Z2682 36)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4246 u124 124),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5088,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R Z2105 u43 43),Z6728,(R Z2105 u43 43),(R Z2105 u43 43)⟩,⟨Z2914,Z7587,Z2914,Z2914⟩⟩,⟨⟨(R Z595 u92 92),Z4566,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R u28 Z1342 28),Z5317,(R u28 Z1342 28),(R u28 Z1342 28)⟩,⟨Z2295,Z6848,Z2295,Z2295⟩,⟨Z3422,Z7788,Z3422,Z3422⟩⟩,⟨⟨Z791,Z4768,Z791,Z791⟩,⟨(R u65 Z1692 65),Z5467,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2548 121),Z7004,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3758⟩⟩,⟨⟨⟨Z268,Z4058,Z268,Z268⟩,⟨(R u28 Z988 28),Z4963,(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5823,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2735,Z7414,Z2735,Z2735⟩⟩,⟨⟨Z470,Z4292,Z470,Z470⟩,⟨(R u7 Z1145 7),Z5151,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2161 u46 46),Z6765,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 Z2955 121),Z7632,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z638,Z4640,Z638,Z638⟩,⟨(R u32 (R u28 Z1401 28) 32),Z5366,(R u32 (R u28 Z1401 28) 32),(R u32 (R u28 Z1401 28) 32)⟩,⟨(R Z2347 u125 125),Z6866,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3527,Z7812,Z3527,Z3527⟩⟩,⟨⟨(R u65 Z847 65),Z4796,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1746,(R Z5501 u124 124),Z1746,Z1746⟩,⟨(R Z2610 u122 122),Z7068,(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3805⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4107,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1021 u92 92),Z5036,(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R u7 Z1993 7),(R Z5850 u124 124),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2826,Z7466,Z2826,Z2826⟩⟩,⟨⟨(R u107 Z523 107),Z4338,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1195,(R Z5190 u124 124),Z1195,Z1195⟩,⟨(R u107 Z2222 107),Z6794,(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z7671,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4686 u124 124),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5393,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2454,Z6900,Z2454,Z2454⟩,⟨Z3595,Z7835,Z3595,Z3595⟩⟩,⟨⟨Z895,Z4856,Z895,Z895⟩,⟨(R u36 Z1821 36),Z5572,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2646,Z7164,Z2646,Z2646⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3886,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z950,(R Z4892 u124 124),Z950,Z950⟩,⟨Z1871,(R Z5741 u124 124),Z1871,Z1871⟩,⟨Z2670,Z7273,Z2670,Z2670⟩⟩,⟨⟨(R u71 Z363 71),(R Z4183 u124 124),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1067,(R Z5071 u124 124),Z1067,Z1067⟩,⟨Z2059,Z6573,Z2059,Z2059⟩,⟨(R Z2877 u127 127),Z7520,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨Z573,(R Z4414 u124 124),Z573,Z573⟩,⟨(R u57 Z1242 57),Z5274,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u36 Z2256 36),Z6823,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3353,Z7770,Z3353,Z3353⟩⟩,⟨⟨(R u71 Z746 71),Z4748,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1602 u96 96) u127 127),Z5424,(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨Z2507,Z6957,Z2507,Z2507⟩,Z3708⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4010,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z976,Z4942,Z976,Z976⟩,⟨Z1920,Z5775,Z1920,Z1920⟩,⟨(R u36 Z2686 36),Z7352,(R u36 Z2686 36),(R u36 Z2686 36)⟩⟩,⟨⟨(R Z436 u89 89),Z4255,(R Z436 u89 89),(R Z436 u89 89)⟩,⟨Z1105,Z5095,Z1105,Z1105⟩,⟨(R u121 Z2119 121),Z6748,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u128 Z2924 128),Z7603,(R u128 Z2924 128),(R u128 Z2924 128)⟩⟩,⟨⟨Z599,Z4575,Z599,Z599⟩,⟨Z1384,Z5322,Z1384,Z1384⟩,⟨(R (R Z2316 u46 46) u61 61),Z6852,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3454,Z7792,Z3454,Z3454⟩⟩,⟨⟨Z802,Z4780,Z802,Z802⟩,⟨(R u65 Z1700 65),(R Z5471 u124 124),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2560,Z7016,Z2560,Z2560⟩,Z3763⟩⟩,⟨⟨⟨Z287,Z4064,Z287,Z287⟩,⟨Z999,Z4975,Z999,Z999⟩,⟨Z1957,Z5829,Z1957,Z1957⟩,⟨(R (R Z2744 u54 54) u61 61),Z7441,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z478,Z4300,Z478,Z478⟩,⟨(R u71 Z1163 71),Z5167,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2171,Z6772,Z2171,Z2171⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7641,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z647,Z4652,Z647,Z647⟩,⟨(R u32 (R u28 Z1406 28) 32),Z5370,(R u32 (R u28 Z1406 28) 32),(R u32 (R u28 Z1406 28) 32)⟩,⟨(R u63 Z2411 63),Z6871,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3545,Z7817,Z3545,Z3545⟩⟩,⟨⟨(R Z859 u89 89),Z4803,(R Z859 u89 89),(R Z859 u89 89)⟩,⟨(R (R Z1762 u66 66) u100 100),(R Z5540 u124 124),(R (R Z1762 u66 66) u100 100),(R (R Z1762 u66 66) u100 100)⟩,⟨Z2619,Z7073,Z2619,Z2619⟩,Z3823⟩⟩,⟨⟨⟨(R u71 Z326 71),(R Z4116 u124 124),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1027,Z5042,Z1027,Z1027⟩,⟨(R u71 Z2012 71),Z5857,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u63 Z2834 63),Z7474,(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨(R u107 Z532 107),Z4348,(R u107 Z532 107),(R u107 Z532 107)⟩,⟨(R u32 Z1200 32),Z5201,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u107 Z2228 107),Z6805,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),Z7697,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨Z689,(R Z4702 u124 124),Z689,Z689⟩,⟨(R (R (R Z1495 u89 89) u94 94) u125 125),Z5398,(R (R (R Z1495 u89 89) u94 94) u125 125),(R (R (R Z1495 u89 89) u94 94) u125 125)⟩,⟨Z2472,Z6917,Z2472,Z2472⟩,⟨Z3615,Z7848,Z3615,Z3615⟩⟩,⟨⟨Z903,Z4862,Z903,Z903⟩,⟨(R u36 Z1825 36),(R Z5579 u124 124),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2651,Z7198,Z2651,Z2651⟩,Z3864⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p43683 ok43683)
