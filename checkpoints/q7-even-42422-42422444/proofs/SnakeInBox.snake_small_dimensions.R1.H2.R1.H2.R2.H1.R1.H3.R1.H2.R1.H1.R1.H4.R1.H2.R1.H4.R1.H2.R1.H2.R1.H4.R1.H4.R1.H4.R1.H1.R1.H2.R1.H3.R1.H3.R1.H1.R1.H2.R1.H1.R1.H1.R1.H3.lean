import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s18195 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 8412670159695316156468) (lf 286725) (lf 286725)) (node (lf 1387137825643986964) (lf 720658410730946582) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 129758144315562) (lf 9371765728147973521432)) (node (node (lf 5436219409) (lf 1053942375477100598) (lf 5436219409) (lf 5436219409)) (node (lf 14295801989) (lf 8781650082664010203198) (lf 14295801989) (lf 14295801989)) (lf 17114587327) (lf 6715425576528734748700)) (node (node (lf 1286173) (lf 8855464088253328293964) (lf 1286173) (lf 1286173)) (lf 14497259668) (lf 3441009) (lf 6715425583125804515368)) (node (node (lf 100616656707747) (lf 1053967664244621402) (lf 100616656707747) (lf 100616656707747)) (lf 1144037465621446862) (lf 139647037456474) (lf 7822239236948668891180))) (node (node (node (lf 4630814725) (lf 1080962874132348980) (lf 4630814725) (lf 4630814725)) (node (lf 991287) (lf 7010555469509138186272) (lf 991287) (lf 991287)) (lf 69826572574823) (lf 8855392002071987912728)) (node (node (lf 86321931657349) (lf 9150639002936354357302) (lf 86321931657349) (lf 86321931657349)) (lf 14497136836) (lf 3195163) (lf 8633895967397272535068)) (node (node (lf 14966579355) (lf 1026937269984641108) (lf 14966579355) (lf 14966579355)) (lf 53332287348761) (lf 3416479) (lf 8633895973994342301736)) (node (node (lf 7046832169) (lf 9150612004428334268512) (lf 7046832169) (lf 7046832169)) (lf 140752589619360) (lf 8486204919017992585240) (lf 7896161321232462676012))) (node (node (node (lf 1630343) (lf 9372062981116543303732) (lf 1630343) (lf 1630343)) (node (lf 4228341815) (lf 7969849215037097885734) (lf 4228341815) (lf 4228341815)) (lf 1657386792661942320) (lf 1143997876692271128)) (node (node (lf 118208171548823) (lf 1116994970223067194) (lf 118208171548823) (lf 118208171548823)) (lf 44535388921869) (lf 3211591) (lf 954848888949997596)) (node (node (lf 1008894837821505688) (lf 8634112170965712289876) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 123709622493337) (lf 1053925884748972056) (lf 9150539916047970631720)) (node (node (lf 129205167022243) (lf 9372063008604333998182) (lf 129205167022243) (lf 129205167022243)) (lf 1892455) (lf 9150341748868272947224) (lf 1144008871808548908))) (node (node (node (lf 112710479093893) (lf 9371864823832450269238) (lf 112710479093893) (lf 112710479093893)) (node (lf 13624713411) (lf 8781505959779352690736) (lf 13624713411) (lf 13624713411)) (lf 2089143) (lf 9372062965723380514840)) (node (node (lf 88520954929301) (lf 9371900864724097204300) (lf 88520954929301) (lf 88520954929301)) (lf 14966972619) (lf 3391845) (lf 9150593952646429409308)) (node (node (lf 125906229436579) (lf 8412724221582542372950) (lf 125906229436579) (lf 125906229436579)) (lf 794701) (lf 954863185621057590) (lf 8855473075661373751336)) (node (node (lf 3288719399) (lf 792708308187611144) (lf 3288719399) (lf 3288719399)) (lf 62129454243881) (lf 8486313005409049673752) (lf 9150404814656219037748)))) (node (node (node (node (lf 1204357) (lf 9150539922645040398388) (lf 1204357) (lf 1204357)) (node (lf 3691405351) (lf 8191102048734865047574) (lf 3691405351) (lf 3691405351)) (lf 15906726093) (lf 9371783742546483036184)) (node (node (lf 10805715081) (lf 8412724203990356328502) (lf 10805715081) (lf 10805715081)) (node (lf 8412670172895966150788) (lf 8781623065464292442182) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 17249067249) (lf 8264952078723155656732)) (node (node (lf 88521223348365) (lf 9150621000632472748108) (lf 88521223348365) (lf 88521223348365)) (lf 1761367) (lf 3359091) (lf 810740297943646248)) (node (node (lf 1035920284480454790) (lf 1053968763756265562) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 1144036915261587614) (lf 1117018060974129252) (lf 9371765739143089799212))) (node (node (node (lf 10000375941) (lf 8486511179185817124916) (lf 10000375941) (lf 10000375941)) (node (lf 434201) (lf 7969849211738563002400) (lf 434201) (lf 434201)) (lf 132507192090831) (lf 8265105198911463276568)) (node (node (lf 117108257235077) (lf 918836584605384762) (lf 117108257235077) (lf 117108257235077)) (lf 14497136776) (lf 3375405) (lf 837755298638151708)) (node (node (lf 8191210140627843104918) (lf 1117009263874228308) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 66526426865689) (lf 3441023) (lf 7822338313941447966760)) (node (node (lf 97318121824393) (lf 9371981940512506298464) (lf 97318121824393) (lf 97318121824393)) (lf 1876069) (lf 6641584554839210524696) (lf 8634031084182186917932))) (node (node (node (lf 11342585993) (lf 8264979114614571089974) (lf 11342585993) (lf 11342585993)) (node (lf 140200551866527) (lf 8191246172719034187814) (lf 140200551866527) (lf 140200551866527)) (lf 140753663541484) (lf 9150593950447406153752)) (node (node (lf 7896026202252887867526) (lf 9371981919621785370682) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 44535388872717) (lf 3244363) (lf 8634031075386093895708)) (node (node (lf 11208532131) (lf 8855491114249139077204) (lf 11208532131) (lf 11208532131)) (lf 16711950553) (lf 954848891969896476) (lf 1035920280117788712)) (node (node (lf 1053944578930204834) (lf 7010438362724686807048) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 61029808136231) (lf 7895981166252251250712) (lf 9150611975841031946284))) (node (node (node (lf 918828891648401540) (lf 8412670160794827784246) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 55531042086981) (lf 1071953475720249392) (lf 55531042086981) (lf 55531042086981)) (lf 1144050660230742198) (lf 7822176177757792567324)) (node (node (lf 972865490711134356) (lf 1026932871938129996) (lf 972865490711134356) (lf 972865490711134356)) (lf 16040845519) (lf 3359079) (lf 9371972895929856196636)) (node (node (lf 99517145063557) (lf 9371972927815693402198) (lf 99517145063557) (lf 99517145063557)) (lf 630813) (lf 1053942377423388726) (lf 9150666016837537234984)) (node (node (lf 3288703017) (lf 909801898499457032) (lf 3288703017) (lf 3288703017)) (lf 66527500738601) (lf 9371756720948718764056) (lf 7896125296833490157620)))) (node (node (node (node (lf 1335431) (lf 8412679166894570913844) (lf 1335431) (lf 1335431)) (node (lf 12282290327) (lf 7969849206241004863510) (lf 12282290327) (lf 12282290327)) (lf 16175177901) (lf 8486421091800106762264)) (node (node (lf 10403094675) (lf 9371954895824997842998) (lf 10403094675) (lf 10403094675)) (node (lf 14430036163) (lf 8781623067663315697738) (lf 14430036163) (lf 14430036163)) (lf 17248952545) (lf 9150395794262824747036)) (node (node (lf 87971467526284) (lf 8265105231896812109908) (lf 87971467526284) (lf 87971467526284)) (lf 12617996333166656897046) (lf 3375481) (lf 8855247895680004816936)) (node (node (lf 2751782949) (lf 1080992560946430042) (lf 2751782949) (lf 2751782949)) (lf 6510223393) (lf 1117024658043895920) (lf 7896125292435443646508))) (node (node (node (lf 13221798021) (lf 9371954894725486215220) (lf 13221798021) (lf 13221798021)) (node (lf 991257) (lf 972865487422292000) (lf 991257) (lf 991257)) (lf 140203773485287) (lf 8855401009271242670104)) (node (node (lf 117110136348821) (lf 8265096210403906191418) (lf 117110136348821) (lf 117110136348821)) (lf 113813212455107) (lf 3375413) (lf 7822338307344378200092)) (node (node (lf 6509830169) (lf 8634085149367948017748) (lf 6509830169) (lf 6509830169)) (lf 136903762043093) (lf 756688309341978648) (lf 8486421100596199784488)) (node (node (lf 92919873962120) (lf 9372026976508780085344) (lf 92919873962120) (lf 92919873962120)) (lf 1603336999258325028) (lf 7822176175558769311768) (lf 963864884297777196))) (node (node (node (lf 221195) (lf 9150422830154240180278) (lf 221195) (lf 221195)) (node (lf 516145) (lf 8781650069469870669862) (lf 516145) (lf 516145)) (lf 140753663525040) (lf 8855464059666025971736)) (node (node (lf 1677910037) (lf 9372062984415078187066) (lf 1677910037) (lf 1677910037)) (lf 112713499443340) (lf 3359063) (lf 1008892084881145884)) (node (node (lf 1351717) (lf 9372026969911710318676) (lf 1351717) (lf 1351717)) (lf 9150593986187843240088) (lf 819754097288069172) (lf 8412724196293774934056)) (node (node (lf 1351106279510409228) (lf 8191075019440519381000) (lf 1351106279510409228) (lf 1351106279510409228)) (lf 16040911015) (lf 9371720692151699734552) (lf 7527091336166825705524))) (node (node (node (lf 1695889) (lf 9371900852629469298742) (lf 1695889) (lf 1695889)) (node (lf 14295802051) (lf 8781541996272953114686) (lf 14295802051) (lf 14295802051)) (lf 17181909208) (lf 8486258964412544385052)) (node (node (lf 1269787) (lf 1117004865827717196) (lf 1269787) (lf 1269787)) (lf 5839167571) (lf 3309929) (lf 8855491083462813499420)) (node (node (lf 125906229436549) (lf 9372026971011221946454) (lf 125906229436549) (lf 125906229436549)) (lf 69825498701911) (lf 1008922873824018516) (lf 7527082324569524437036)) (node (node (lf 132503030833321) (lf 855760901994168332) (lf 132503030833321) (lf 132503030833321)) (lf 1630363545429098570) (lf 7896026202248525037592) (lf 8486421107193269551156)))) (node (node (node (node (lf 1597603) (lf 1008905279020679220) (lf 1597603) (lf 1597603)) (node (lf 3691421721) (lf 972859989864153110) (lf 3691421721) (lf 3691421721)) (lf 8855504637150434525356) (lf 8265096191712208519192)) (node (node (lf 117108257235091) (lf 9371972910223507357750) (lf 117108257235091) (lf 117108257235091)) (node (lf 15503909063) (lf 8781650096957661364312) (lf 15503909063) (lf 15503909063)) (lf 3482023) (lf 7896026204447548293148)) (node (node (lf 12819112095) (lf 8855401042256591503444) (lf 12819112095) (lf 12819112095)) (lf 53332287348821) (lf 3473785) (lf 819747497198403624)) (node (node (lf 7046766631) (lf 1144046255204073562) (lf 7046766631) (lf 7046766631)) (lf 140752589668568) (lf 6715317487938654404632) (lf 8486421102795223040044))) (node (node (node (lf 581639) (lf 9371972909123995729972) (lf 581639) (lf 581639)) (node (lf 12752216234) (lf 792723701350400036) (lf 12752216234) (lf 12752216234)) (lf 1144046262788341966) (lf 1026904284635807768)) (node (node (lf 1237015) (lf 9371900854828492554298) (lf 1237015) (lf 1237015)) (lf 128656686547147) (lf 3547567) (lf 8486421093999130017820)) (node (node (lf 123705863938201) (lf 8486529211176512684116) (lf 123705863938201) (lf 123705863938201)) (lf 16711885015) (lf 963853892201398296) (lf 8412670153098246389800)) (node (node (lf 58827831877675) (lf 9150639028225121796196) (lf 58827831877675) (lf 58827831877675)) (lf 15839568036) (lf 8412471985918548705304) (lf 1026915279752085548))) (node (node (node (lf 81000834017453136398098442) (lf 8265060179407863906358) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1597507) (lf 8781505956480817807402) (lf 1597507) (lf 1597507)) (lf 2040023) (lf 9150620972045170425880)) (node (node (lf 18143619751945) (lf 8486457149184428113996) (lf 18143619751945) (lf 18143619751945)) (lf 1695823) (lf 3375457) (lf 1144000075715526684)) (node (node (lf 99517145063587) (lf 1053959967663145046) (lf 99517145063587) (lf 99517145063587)) (lf 745557) (lf 1035926879402246196) (lf 8486529186987256873000)) (node (node (lf 1062946280693907620) (lf 7453232278088559411208) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 62129454243941) (lf 7896017195049270280216) (lf 8412535051706494795828))) (node (node (node (lf 113260302041222) (lf 9150548930943806783542) (lf 113260302041222) (lf 113260302041222)) (node (lf 14295867589) (lf 104460584615998) (lf 14295867589) (lf 14295867589)) (lf 210015244632126) (lf 774704903854850076)) (node (node (lf 102815008776339) (lf 8634085144969901506636) (lf 102815008776339) (lf 102815008776339)) (lf 5704818709) (lf 3457387) (lf 7527046293573482151976)) (node (node (lf 8412526040113556504708) (lf 1080987063388209242) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 140202833862871) (lf 1008923973335646294) (lf 8264952087519248678956)) (node (node (lf 131953275011216) (lf 6125039690877872898070) (lf 131953275011216) (lf 131953275011216)) (lf 131407546245291) (lf 8486322012608304431128) (lf 9371864822732938641460))))) (node (node (node (node (node (lf 548869) (lf 8486457135990288580660) (lf 548869) (lf 548869)) (node (lf 1482916) (lf 8781370837496880168982) (lf 1482916) (lf 1482916)) (lf 130857655943338) (lf 7822257240352062128152)) (node (node (lf 9731940489) (lf 1080963973643976758) (lf 9731940489) (lf 9731940489)) (node (lf 15369543813) (lf 1071961172301643838) (lf 15369543813) (lf 15369543813)) (lf 140203773386943) (lf 7527082315773431414812)) (node (node (lf 88521223397525) (lf 9150611993433217990732) (lf 88521223397525) (lf 88521223397525)) (lf 118761551593620) (lf 3457393) (lf 7527082322370501181480)) (node (node (lf 127004935774371) (lf 1080989262411497562) (lf 127004935774371) (lf 127004935774371)) (lf 1144037465621446814) (lf 1035951068658057312) (lf 8264961094718503436332))) (node (node (node (lf 9463472261) (lf 1116991671688183860) (lf 9463472261) (lf 9463472261)) (node (lf 8120623145) (lf 7969786161343779700768) (lf 8120623145) (lf 8120623145)) (lf 69826438324327) (lf 9150539907251877609496)) (node (node (lf 99516339658901) (lf 9371999931821271629878) (lf 99516339658901) (lf 99516339658901)) (lf 118760544960648) (lf 3162407) (lf 8855256896282189807644)) (node (node (lf 12819095703) (lf 1035944469373599828) (lf 12819095703) (lf 12819095703)) (lf 66526426882073) (lf 3359103) (lf 8855256902879259574312)) (node (node (lf 7046766601) (lf 9371972933313251541088) (lf 7046766601) (lf 7046766601)) (lf 6913040483) (lf 8633778871607937433624) (lf 954857685043019820))) (node (node (node (lf 9740061023700435124228) (lf 7527109351664846848054) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 8523341883) (lf 8191210143922015158310) (lf 8523341883) (lf 8523341883)) (lf 1657386792259289136) (lf 8412724187497681911832)) (node (node (lf 118209782161559) (lf 9150611983537613340730) (lf 118209782161559) (lf 118209782161559)) (lf 5167996997) (lf 3227975) (lf 8265096193911231774748)) (node (node (lf 1008894837821505680) (lf 8855473099850629562452) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 16711885013) (lf 1080947482513244184) (lf 8486466136592473571368)) (node (node (lf 102266125508770) (lf 9150666053121420951658) (lf 102266125508770) (lf 102266125508770)) (lf 61029942616135) (lf 9371702677753190219800) (lf 8855446056262632734764))) (node (node (node (lf 112711552966797) (lf 7896161326730020814902) (lf 112711552966797) (lf 112711552966797)) (node (lf 13624729795) (lf 972874283515314224) (lf 13624729795) (lf 13624729795)) (lf 1892567) (lf 6641584557038233780252)) (node (node (lf 88520954912905) (lf 963882476483821644) (lf 88520954912905) (lf 88520954912905)) (lf 16040714443) (lf 3424613) (lf 8486529180390187106332)) (node (node (lf 99517413531813) (lf 8486511197877514797142) (lf 99517413531813) (lf 99517413531813)) (lf 794653) (lf 963870384875814966) (lf 9150620980841263448104)) (node (node (lf 4228243495) (lf 7969849198544423469064) (lf 4228243495) (lf 4228243495)) (lf 66527500754985) (lf 8633886957998994522136) (lf 9371765743541136310324)))) (node (node (node (node (lf 1335429) (lf 9371900851529957670964) (lf 1335429) (lf 1335429)) (node (lf 4228309031) (lf 7010555464011580047382) (lf 4228309031) (lf 4228309031)) (lf 15906726061) (lf 7822338305145354944536)) (node (node (lf 11879587985) (lf 8634085132875273601078) (lf 11879587985) (lf 11879587985)) (node (lf 1630279) (lf 999907975907491910) (lf 1630279) (lf 1630279)) (lf 17249067233) (lf 8412526031313100505116)) (node (node (lf 87971467575444) (lf 9150639015030982262860) (lf 87971467575444) (lf 87971467575444)) (lf 52232775721031) (lf 3391859) (lf 8264952085320225423400)) (node (node (lf 1035927981128999046) (lf 1080990361923141722) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 1843297) (lf 1117019160485757030) (lf 8412553061706957799468))) (node (node (node (lf 11074117765) (lf 8634085131775761973300) (lf 11074117765) (lf 11074117765)) (node (lf 991285) (lf 855771897110446112) (lf 991285) (lf 991285)) (lf 140203907735783) (lf 8412679151501408124952)) (node (node (lf 117110136316053) (lf 9371864826031473524794) (lf 117110136316053) (lf 117110136316053)) (lf 14497120392) (lf 3391789) (lf 8264979100320919928860)) (node (node (lf 1318945) (lf 1144030862041104468) (lf 1318945) (lf 1318945)) (lf 66526963769369) (lf 3473791) (lf 918826689000734760)) (node (node (lf 97318121808009) (lf 8855491120846208843872) (lf 97318121808009) (lf 97318121808009)) (lf 55531981545509) (lf 6715371531134182948888) (lf 8855392013067104190508))) (node (node (node (lf 11342651529) (lf 8412553067204515938358) (lf 11342651529) (lf 11342651529)) (node (lf 139650796044470) (lf 909818391173873702) (lf 139650796044470) (lf 139650796044470)) (lf 1153054011731837104) (lf 9371954879332323426328)) (node (node (lf 7896026205551489900678) (lf 8855491099955487916090) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 5167947789) (lf 3211601) (lf 8855392004271011168284)) (node (node (lf 11476967587) (lf 9150639019429028773972) (lf 11476967587) (lf 11476967587)) (lf 15101272217) (lf 1008892087498440732) (lf 1080956277062582312)) (node (node (lf 128655344099490) (lf 8191029983444245594120) (lf 128655344099490) (lf 128655344099490)) (lf 13208364209916567371846) (lf 774702704831594520) (lf 9150620983040286703660))) (node (node (node (lf 918828892453707908) (lf 8634031089679745056822) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 11953868503918561476612) (lf 8781532989073698357310) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 2039929) (lf 756690505345335324)) (node (node (lf 972861642219094152) (lf 1035940071327088716) (lf 972861642219094152) (lf 972861642219094152)) (lf 62128917192781) (lf 3408231) (lf 8634112140179386712092)) (node (node (lf 125906229469349) (lf 9150621006130030886998) (lf 125906229469349) (lf 125906229469349)) (lf 1826911) (lf 1116992772206690358) (lf 9372026945722454507560)) (node (node (lf 7583703085) (lf 972852293282758664) (lf 7583703085) (lf 7583703085)) (lf 66528037642281) (lf 6863008534118911098904) (lf 918833286070501428)))) (node (node (node (node (lf 1597575) (lf 8486466143189543338036) (lf 1597575) (lf 1597575)) (node (lf 104465886920854) (lf 8191210135125922136086) (lf 104465886920854) (lf 104465886920854)) (lf 15906676941) (lf 9150503878454858579992)) (node (node (lf 10403111059) (lf 8634103147273783115830) (lf 10403111059) (lf 10403111059)) (node (lf 15503777987) (lf 1071975465952673872) (lf 15503777987) (lf 15503777987)) (lf 1157564758855909600) (lf 9371756723147742019612)) (node (node (lf 6375596059) (lf 8412679184486756958292) (lf 6375596059) (lf 6375596059)) (lf 122609976533143) (lf 3408249) (lf 9150395800859894513704)) (node (node (lf 3288670247) (lf 1117021358502264922) (lf 3288670247) (lf 3288670247)) (lf 12986944728738332016672) (lf 1144050653854679160) (lf 918828888023990316))) (node (node (node (lf 7231862348606289805445) (lf 8486529193584326639668) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8120508441) (lf 8781623044573571514400) (lf 8120508441) (lf 8120508441)) (lf 131407411994831) (lf 9150548914451132366872)) (node (node (lf 117110136283269) (lf 8412670162993851039802) (lf 117110136283269) (lf 117110136283269)) (lf 129206509478091) (lf 3391803) (lf 918820091930968092)) (node (node (lf 123705863954589) (lf 8855446078252865290324) (lf 123705863954589) (lf 123705863954589)) (lf 119311441764505) (lf 810731504870522904) (lf 9150503887250951602216)) (node (node (lf 96768366002312) (lf 9372063005305799114848) (lf 96768366002312) (lf 96768366002312)) (lf 1603338648727093284) (lf 7895963151853741735960) (lf 8265105209906579554348))) (node (node (node (lf 614411) (lf 9371783759039157452854) (lf 614411) (lf 614411)) (node (lf 516129) (lf 1071947978162110502) (lf 516129) (lf 516129)) (lf 203416228479026) (lf 9150611964845915668504)) (node (node (lf 2214797335) (lf 954875277229064268) (lf 2214797335) (lf 2214797335)) (lf 129756131049612) (lf 3490135) (lf 1026906483659063324)) (node (node (lf 55528357437477) (lf 9372062998708729348180) (lf 55528357437477) (lf 55528357437477)) (lf 6376087627) (lf 963869285364187188) (lf 8486511172588747358248)) (node (node (lf 97318390292645) (lf 720650714149552136) (lf 97318390292645) (lf 97318390292645)) (lf 131407143297191) (lf 6715425574329711493144) (lf 7822239241346715402292))) (node (node (node (lf 1302663) (lf 8265105215404137693238) (lf 1302663) (lf 1302663)) (node (lf 15369543875) (lf 909831585313407038) (lf 15369543875) (lf 15369543875)) (lf 2105581) (lf 9150341751067296202780)) (node (node (lf 85232590831888008332066826) (lf 1144026463994593356) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 6107619411) (lf 3359083) (lf 9150638988642703196188)) (node (node (lf 6641602578041397330052) (lf 1026943867054456922) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 69825364451415) (lf 1035944471588290644) (lf 7822230229749414133804)) (node (node (lf 132503030800529) (lf 8781505939988143390732) (lf 132503030800529) (lf 132503030800529)) (lf 1630363545429098538) (lf 819738701105381400) (lf 8633995059783214399540)))) (node (node (node (node (lf 873787397950718084) (lf 1026919677798596660) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8120623157) (lf 1071939182069088278) (lf 8120623157) (lf 8120623157)) (lf 1957999) (lf 8412670144302153367576)) (node (node (lf 99516339626131) (lf 8634112154473037873206) (lf 99516339626131) (lf 99516339626131)) (node (lf 8486466157489704943750) (lf 1071975465952804952) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 3178761) (lf 819740900128636956)) (node (node (lf 14966595743) (lf 9150548947436481200212) (lf 14966595743) (lf 14966595743)) (lf 66526426882133) (lf 3539321) (lf 8264961092519480180776)) (node (node (lf 57727112241161) (lf 1144050653250650202) (lf 57727112241161) (lf 57727112241161)) (lf 123709958062240) (lf 7822122132363240767512) (lf 8855355984270085161004))) (node (node (node (lf 1122439) (lf 8855473082258443518004) (lf 1122439) (lf 1122439)) (node (lf 12752216218) (lf 765703203097755686) (lf 12752216218) (lf 12752216218)) (lf 1144045712696983758) (lf 1053925882802683928)) (node (node (lf 47832447000599) (lf 9371909862027747311674) (lf 47832447000599) (lf 47832447000599)) (lf 128656686538946) (lf 3195205) (lf 8855355975473992138780)) (node (node (lf 123705863938193) (lf 8855464092651374805076) (lf 123705863938193) (lf 123705863938193)) (lf 14564384921) (lf 1008889888475185176) (lf 8486457129393218813992)) (node (node (lf 102815948431523) (lf 9150666049822886068324) (lf 102815948431523) (lf 102815948431523)) (lf 15369535652) (lf 8486258962213521129496) (lf 1053936877918961708))) (node (node (node (lf 112710479126669) (lf 8412634131997808754742) (lf 112710479126669) (lf 112710479126669)) (node (lf 5033730115) (lf 8781650071668893925418) (lf 5033730115) (lf 5033730115)) (lf 2039991) (lf 9150638986443679940632)) (node (node (lf 2214797321) (lf 8634031101774372962380) (lf 2214797321) (lf 2214797321)) (lf 5436465227) (lf 3490145) (lf 8412724189696705167388)) (node (node (lf 125905424130211) (lf 1080981565830021206) (lf 125905424130211) (lf 125905424130211)) (lf 745549) (lf 1080962875676033076) (lf 8855464068462118993960)) (node (node (lf 1062946280693907596) (lf 747672311913824264) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 66527500755045) (lf 810731501850624024) (lf 8486322028001467220020))) (node (node (node (lf 1140957193) (lf 9371909859828724056118) (lf 1140957193) (lf 1140957193)) (node (lf 15369609413) (lf 1071961172301447230) (lf 15369609413) (lf 15369609413)) (lf 210015244501054) (lf 8486276978811053899804)) (node (node (lf 86871888846994) (lf 9150593979034708475980) (lf 86871888846994) (lf 86871888846994)) (lf 12544182333624451366932) (lf 3539307) (lf 7822194198753371848744)) (node (node (lf 8412526040113757855876) (lf 1117015860944044122) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 123710025162911) (lf 1035945571099918422) (lf 9150395803058917769260)) (node (node (lf 131953274978448) (lf 7010483406417541988374) (lf 131953274978448) (lf 131953274978448)) (lf 131407411765419) (lf 8633895965198249279512) (lf 7896161325630509187124))))) (node (node (node (node (node (lf 548899) (lf 8634031088580233429044) (lf 548899) (lf 548899)) (node (lf 1482900) (lf 7305658333195195957270) (lf 1482900) (lf 1482900)) (lf 16175177963) (lf 7896044216647034552344)) (node (node (lf 10805715085) (lf 1116992771199811638) (lf 10805715085) (lf 10805715085)) (node (lf 125908377247941) (lf 8781623064364780814404) (lf 125908377247941) (lf 125908377247941)) (lf 1153061708313116862) (lf 7822230220953321111580)) (node (node (lf 88521223397517) (lf 8634112166567665778764) (lf 88521223397517) (lf 88521223397517)) (lf 14295793812) (lf 3482023) (lf 7822230227550390878248)) (node (node (lf 127005875314855) (lf 1117018059967332442) (lf 127005875314855) (lf 127005875314855)) (lf 1144037465621381278) (lf 1117015861950873696) (lf 8633895976193365557292))) (node (node (node (lf 10000343173) (lf 1144013269855060020) (lf 10000343173) (lf 10000343173)) (node (lf 8120623129) (lf 7305766425083811184672) (lf 8120623129) (lf 8120623129)) (lf 132507192090855) (lf 9371900836136794882072)) (node (node (lf 117108525703317) (lf 9150666024534118629430) (lf 117108525703317) (lf 117108525703317)) (lf 13289160840) (lf 3227943) (lf 9150404801462079504412)) (node (node (lf 14966579351) (lf 1053958868151517268) (lf 14966579351) (lf 14966579351)) (lf 66526963769429) (lf 3383707) (lf 9150404808059149271080)) (node (node (lf 97318121824421) (lf 8634112177562782056544) (lf 97318121824421) (lf 97318121824421)) (lf 7181475939) (lf 9150287705672744402968) (lf 8265096202707324796972))) (node (node (node (lf 11342520453) (lf 7822257256844736544822) (lf 11342520453) (lf 11342520453)) (node (lf 8523341879) (lf 8781505954281794551846) (lf 8523341879) (lf 8523341879)) (lf 132507192107185) (lf 8486511163792654336024)) (node (node (lf 6715326495144419672198) (lf 9371972912422530613306) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 42336231399437) (lf 3293511) (lf 8412670146501176623132)) (node (node (lf 1008894837821472912) (lf 9150621005030519259220) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 14564368537) (lf 1116976279532273688) (lf 8855401018067335692328)) (node (node (lf 128654404575394) (lf 9372063010803357253738) (lf 128654404575394) (lf 128654404575394)) (lf 61029942616103) (lf 7527046284777389129752) (lf 9150593961442522431532))) (node (node (node (lf 774704907479523460) (lf 954863182601158710) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 111063963566275) (lf 8781623053369664536624) (lf 111063963566275) (lf 111063963566275)) (lf 1892535) (lf 6715371533333206204444)) (node (node (lf 720660063086346376) (lf 9371909871923351961676) (lf 720660063086346376) (lf 720660063086346376)) (lf 14966972615) (lf 3457381) (lf 8855464061865049227292)) (node (node (lf 95119098552453) (lf 8855446079352376918102) (lf 95119098552453) (lf 95119098552453)) (lf 696397) (lf 1008906381149601846) (lf 9371981909726180720680)) (node (node (lf 7449468967) (lf 855758702970912776) (lf 7449468967) (lf 7449468967)) (lf 66528037642341) (lf 8855247886883911794712) (lf 8264979113515059462196)))) (node (node (node (node (lf 1597573) (lf 963869282344288308) (lf 1597573) (lf 1597573)) (node (lf 4228309015) (lf 7305766419586253045782) (lf 4228309015) (lf 4228309015)) (lf 16175177957) (lf 918817892907712536)) (node (node (lf 1812127763) (lf 8855446061760190873654) (lf 1812127763) (lf 1812127763)) (node (lf 12027736546106338197510) (lf 8781650087062056714310) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 17249018097) (lf 8486313007608072929308)) (node (node (lf 87971467575436) (lf 9150666036628746534988) (lf 87971467575436) (lf 87971467575436)) (lf 52232775720983) (lf 3424627) (lf 8412526037910170271784)) (node (node (lf 1035927981061849222) (lf 1117019159478976602) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 6510338129) (lf 1144040758250029158) (lf 9150422824656682041388))) (node (node (node (lf 13221601413) (lf 8855446060660679245876) (lf 13221601413) (lf 13221601413)) (node (lf 335897) (lf 8781505950983259668512) (lf 335897) (lf 335897)) (lf 132507192058063) (lf 8486466127796380549144)) (node (node (lf 99516339626117) (lf 7896161328929044070458) (lf 99516339626117) (lf 99516339626117)) (lf 1663051) (lf 3440941) (lf 8855274910680699322396)) (node (node (lf 2214830105) (lf 8412724220483030745172) (lf 2214830105) (lf 2214830105)) (lf 123709622509781) (lf 3506559) (lf 8265060171711282511912)) (node (node (lf 96768366002340) (lf 9150639026026098540640) (lf 96768366002340) (lf 96768366002340)) (lf 1603338648727339076) (lf 6862945483724127797272) (lf 9150539918246993887276))) (node (node (node (lf 6198790635083801870468) (lf 8486340043499488362550) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 139650796044446) (lf 999890383050244134) (lf 139650796044446) (lf 139650796044446)) (lf 132507124990128) (lf 8486529178191163850776)) (node (node (lf 7896026205551422750854) (lf 9371999934020294885434) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 112713566560397) (lf 3244369) (lf 9150539909450900865052)) (node (node (lf 11476983971) (lf 9371999948313946046548) (lf 11476983971) (lf 11476983971)) (lf 136904298930329) (lf 1116978478555529244) (lf 1116985074618417192)) (node (node (lf 26941055131661) (lf 675614717875765256) (lf 26941055131661) (lf 26941055131661)) (lf 13208364209916567371814) (lf 8855211858086892765208) (lf 9150666019036560490540))) (node (node (node (lf 1187975) (lf 8855392018564662329398) (lf 1187975) (lf 1187975)) (node (lf 11953940561512599404548) (lf 7969885257028256448574) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 8121032793) (lf 8264898035527627112476)) (node (node (lf 972865490711134344) (lf 1053954470105006156) (lf 972865490711134344) (lf 972865490711134344)) (lf 12396644407632502292496) (lf 3424615) (lf 8855473069064303984668)) (node (node (lf 99517413499013) (lf 9371981935014948159574) (lf 99517413499013) (lf 99517413499013)) (lf 53332690034775) (lf 1144014369970962486) (lf 9372062974519473537064)) (node (node (lf 7583703081) (lf 8781623031379431981064) (lf 7583703081) (lf 7583703081)) (lf 13282196226605860044840) (lf 7527091320773662916632) (lf 8265060178308352278580)))) (node (node (node (node (lf 1335443) (lf 8855401024664405458996) (lf 1335443) (lf 1335443)) (node (lf 450613) (lf 855766399552307222) (lf 450613) (lf 450613)) (lf 15906676909) (lf 7896161310237346398232)) (node (node (lf 86321931657363) (lf 8855464076158700388406) (lf 86321931657363) (lf 86321931657363)) (node (lf 14430101703) (lf 122052770775120) (lf 14430101703) (lf 14430101703)) (lf 3187075) (lf 7527091322972686172188)) (node (node (lf 10805829787) (lf 8486466160781729382484) (lf 10805829787) (lf 10805829787)) (lf 999917878962077846) (lf 3424633) (lf 7527091329569755938856)) (node (node (lf 57727649128487) (lf 1144042956669141082) (lf 57727649128487) (lf 57727649128487)) (lf 123710025179297) (lf 6198808653873847435288) (lf 8265060173910305767468))) (node (node (node (lf 73735) (lf 8855464075059188760628) (lf 73735) (lf 73735)) (node (lf 1414164371814629418) (lf 999887085186564128) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 1144046262788374758) (lf 9371909843336049639448)) (node (node (lf 6641530511650192507012) (lf 8486457139288823463994) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 129206375243971) (lf 3440961) (lf 8265060165114212745244)) (node (node (lf 123705863954585) (lf 9150593983432754987092) (lf 123705863954585) (lf 123705863954585)) (lf 15101272279) (lf 819738704125280280) (lf 954855486019764264)) (node (node (lf 96768365985928) (lf 8855473108646722584676) (lf 96768365985928) (lf 96768365985928)) (lf 130307497435301) (lf 756688306322079768) (lf 9150548925446248644652))) (node (node (node (lf 1155085) (lf 7822338321638029361206) (lf 1155085) (lf 1155085)) (node (lf 401441) (lf 792726999885283370) (lf 401441) (lf 401441)) (lf 2089209) (lf 8634112137980363456536)) (node (node (lf 1677910025) (lf 8265096220299510841420) (lf 1677910025) (lf 1677910025)) (lf 1062962225558880396) (lf 3211615) (lf 1080949679992815644)) (node (node (lf 55528894341157) (lf 1026938369496268886) (lf 55528894341157) (lf 55528894341157)) (lf 6107521051) (lf 1008905281637974068) (lf 8855446054063609479208)) (node (node (lf 95119232770189) (lf 6272640657369000624136) (lf 95119232770189) (lf 95119232770189)) (lf 15503777959) (lf 7527082313574408159256) (lf 819754094268170292))) (node (node (node (lf 1695879) (lf 8634040096878999814198) (lf 1695879) (lf 1695879)) (node (lf 117111747289283) (lf 8781560010671462629438) (lf 117111747289283) (lf 117111747289283)) (lf 2097388) (lf 7527046286976412385308)) (node (node (lf 102815008792731) (lf 8412724216084984234060) (lf 102815008792731) (lf 102815008792731)) (lf 5704933445) (lf 3391851) (lf 9150666010240467468316)) (node (node (lf 8412526040113757855906) (lf 1035951066443415642) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 105784551419033653416149022) (lf 1117009264881107028) (lf 7896017206044386557996)) (node (node (lf 97318323159184) (lf 8781623033578455236620) (lf 97318323159184) (lf 97318323159184)) (lf 1630363545428901930) (lf 8264961083723387158552) (lf 8855355988668131672116)))) (node (node (node (node (lf 872488965) (lf 1035926877187555380) (lf 872488965) (lf 872488965)) (node (lf 450601) (lf 8781505947684724785178) (lf 450601) (lf 450601)) (lf 62129856929895) (lf 8486457120597125791768)) (node (node (lf 117108525670547) (lf 9371981917422762115126) (lf 117108525670547) (lf 117108525670547)) (node (lf 14564253833) (lf 1071978764487688286) (lf 14564253833) (lf 14564253833)) (lf 3211529) (lf 8264961085922410414108)) (node (node (lf 10671579287) (lf 9371909876321398472788) (lf 10671579287) (lf 10671579287)) (lf 48934106603545) (lf 3187075) (lf 8412535045109425029160)) (node (node (lf 3288670245) (lf 8486529217773582450784) (lf 3288670245) (lf 3288670245)) (lf 1153045214564909216) (lf 702645110793535512) (lf 9150503889449974857772))) (node (node (node (lf 1237127) (lf 9150639001836842729524) (lf 1237127) (lf 1237127)) (node (lf 12550750362) (lf 792724800862027814) (lf 12550750362) (lf 12550750362)) (lf 62129454063665) (lf 1080947480969560088)) (node (node (lf 100615582834835) (lf 1008908577555562554) (lf 100615582834835) (lf 100615582834835)) (lf 1679437) (lf 3227973) (lf 9150503880653881835548)) (node (node (lf 123705863905425) (lf 9150611997831264501844) (lf 123705863905425) (lf 123705863905425)) (lf 15101272277) (lf 1026904286984699928) (lf 8634031081983163662376)) (node (node (lf 129204227498147) (lf 9150639029324633423974) (lf 129204227498147) (lf 129204227498147)) (lf 129757741613220) (lf 8633832914803465977880) (lf 1080958476085837868))) (node (node (node (lf 112711552868493) (lf 8633995060882726027318) (lf 112711552868493) (lf 112711552868493)) (node (lf 5033746499) (lf 7969849220534656024624) (lf 5033746499) (lf 5033746499)) (lf 2089191) (lf 9371999915328597213208)) (node (node (lf 5972959257) (lf 8855392030659290234956) (lf 5972959257) (lf 5972959257)) (lf 5436465223) (lf 3514795) (lf 8486511165991677591580)) (node (node (lf 99517413499043) (lf 1117010363385856086) (lf 99517413499043) (lf 99517413499043)) (lf 745501) (lf 1116991672695062580) (lf 9150611973642008690728)) (node (node (lf 1062944631225090188) (lf 8781397851398063046664) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 57731273498665) (lf 8264952076524132401176) (lf 8633895980591412068404))) (node (node (node (lf 5435957261) (lf 1008906378532306998) (lf 5435957261) (lf 5435957261)) (node (lf 13758931077) (lf 972881980096708670) (lf 13758931077) (lf 13758931077)) (lf 1720444884026638398) (lf 8855211860285916020764)) (node (node (lf 102265051635858) (lf 9371954907919625748556) (lf 102265051635858) (lf 102265051635858)) (lf 119311307415701) (lf 3375473) (lf 774711500924616744)) (node (node (lf 1368103) (lf 1144037459110920282) (lf 1368103) (lf 1368103)) (lf 140202833862863) (lf 1117010364392734806) (lf 9371756731943835041836)) (node (node (lf 3691421747) (lf 7305631311597431685142) (lf 3691421747) (lf 3691421747)) (lf 130857723322570) (lf 8855256894083166552088) (lf 954862083089530932))))) (node (node (node (node (node (lf 1106053) (lf 8855392017465150701620) (lf 1106053) (lf 1106053)) (node (lf 12148048020) (lf 7969741119849947774998) (lf 12148048020) (lf 12148048020)) (lf 15906726117) (lf 9150422813661565763608)) (node (node (lf 11879456909) (lf 1144014369366687798) (lf 11879456909) (lf 11879456909)) (node (lf 125907840311429) (lf 999907975236288582) (lf 125907840311429) (lf 125907840311429)) (lf 17249067257) (lf 810733700873879580)) (node (node (lf 86322065875085) (lf 8855473095452583051340) (lf 86322065875085) (lf 86322065875085)) (lf 118761551593620) (lf 3539313) (lf 7896017203845363302440)) (node (node (lf 819747502366670982) (lf 1144039658134208602) (lf 819747502366670982) (lf 819747502366670982)) (lf 9371954918370892693662) (lf 1144037459715145824) (lf 9150404810258172526636))) (node (node (node (lf 11074084997) (lf 8412724202890844700724) (lf 11074084997) (lf 11074084997)) (node (lf 434217) (lf 855771895499833376) (lf 434217) (lf 434217)) (lf 140203907735787) (lf 963853889181499416)) (node (node (lf 99516071190661) (lf 9372062982216054931510) (lf 99516071190661) (lf 99516071190661)) (lf 118760544960648) (lf 3309863) (lf 7822257242551085383708)) (node (node (lf 14966841503) (lf 1080980466318393428) (lf 14966841503) (lf 14966841503)) (lf 53332287332377) (lf 3408255) (lf 8264979106917989695528)) (node (node (lf 92919941079177) (lf 8855473106447699329120) (lf 92919941079177) (lf 92919941079177)) (lf 7181492323) (lf 6346436649659320827928) (lf 8412670155297269645356))) (node (node (node (lf 92919001391241) (lf 7896044233139708969014) (lf 92919001391241) (lf 92919001391241)) (node (lf 105015911309471) (lf 7969885243834116915238) (lf 105015911309471) (lf 105015911309471)) (lf 141303419363505) (lf 8634085116382599184408)) (node (node (lf 7895918115861830975622) (lf 9150620990736868098106) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 5436448837) (lf 3195211) (lf 8486457122796149047324)) (node (node (lf 1008894837687255184) (lf 9371981933915436531796) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 136903762026649) (lf 1143997877296545816) (lf 1008898681950912552)) (node (node (lf 128655344107691) (lf 9372063014101892137072) (lf 128655344107691) (lf 128655344107691)) (lf 57731273252903) (lf 7822194189957278826520) (lf 9371954890327439704108))) (node (node (node (lf 918820095555379332) (lf 8265096208204882935862) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1613893) (lf 999895881279586352) (lf 1613893) (lf 1613893)) (lf 1761463) (lf 7527028272577902870556)) (node (node (lf 7969714099905612644488) (lf 1008918473160212556) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 16040714439) (lf 3539301) (lf 9150611967044938924060)) (node (node (lf 125905692598437) (lf 9150593984532266614870) (lf 125905692598437) (lf 125905692598437)) (lf 696349) (lf 1035927978913873974) (lf 8855491090059883266088)) (node (node (lf 1450033) (lf 8781505937789120135176) (lf 1450033) (lf 1450033)) (lf 62129454227497) (lf 9150395792063801491480) (lf 7822338320538517733428)))) (node (node (node (node (lf 1204359) (lf 8265105214304626065460) (lf 1204359) (lf 1204359)) (node (lf 3691307031) (lf 855766397941694486) (lf 3691307031) (lf 3691307031)) (lf 16175177933) (lf 8412634115505134338072)) (node (node (lf 10134659219) (lf 9150593966940080570422) (lf 10134659219) (lf 10134659219)) (node (lf 13893165251) (lf 1071965570348154950) (lf 13893165251) (lf 13893165251)) (lf 17249018081) (lf 8633886960198017777692)) (node (node (lf 86321998758028) (lf 963886874530332756) (lf 86321998758028) (lf 86321998758028)) (lf 52232641372183) (lf 3252619) (lf 8486313014205142695976)) (node (node (lf 1384489) (lf 1144040757645852762) (lf 1384489) (lf 1384489)) (lf 6510288977) (lf 1117021359509012586) (lf 7822338316140471222316))) (node (node (node (lf 11074183301) (lf 9150593965840568942644) (lf 11074183301) (lf 11074183301)) (node (lf 991273) (lf 8191327234213792120864) (lf 991273) (lf 991273)) (lf 140203907735759) (lf 8634040080386325397528)) (node (node (lf 117108525670533) (lf 954865381624414266) (lf 117108525670533) (lf 117108525670533)) (lf 99739700883462732043010058) (lf 3522861) (lf 9150422815860589019164)) (node (node (lf 6509830173) (lf 8486511196778003169364) (lf 6509830173) (lf 6509830173)) (lf 14564384981) (lf 3539327) (lf 8412634124301227360296)) (node (node (lf 792726454291169416) (lf 9371999954911015813216) (lf 792726454291169416) (lf 792726454291169416)) (lf 1603338648727339044) (lf 7527028270378879615000) (lf 9371900847131911159852))) (node (node (node (lf 106507) (lf 8633913996089433210934) (lf 106507) (lf 106507)) (node (lf 139650796011678) (lf 999890383721447462) (lf 139650796011678) (lf 139650796011678)) (lf 140753663541424) (lf 8634103130781108699160)) (node (node (lf 1253401) (lf 9150666026733141884986) (lf 1253401) (lf 1253401)) (lf 129756131049668) (lf 3375445) (lf 9371900838335818137628)) (node (node (lf 93469629776035) (lf 9150666041026793046100) (lf 93469629776035) (lf 93469629776035)) (lf 16711884953) (lf 1116985075625295912) (lf 1144006672785293352)) (node (node (lf 1351106279510458404) (lf 7010483398720960593928) (lf 1351106279510458404) (lf 1351106279510458404)) (lf 16040911047) (lf 9150359763266782461976) (lf 9372062976718496792620))) (node (node (node (lf 1302673) (lf 9150539923744552026166) (lf 1302673) (lf 1302673)) (node (lf 13758931139) (lf 891817186803892286) (lf 13758931139) (lf 13758931139)) (lf 206716307046488) (lf 8412471988117571960860)) (node (node (lf 972865490711117960) (lf 1080976068271882316) (lf 972865490711117960) (lf 972865490711117960)) (lf 12396716473473078771728) (lf 3457383) (lf 9150620974244193681436)) (node (node (lf 125906229502117) (lf 9150639020528540401750) (lf 125906229502117) (lf 125906229502117)) (lf 69825498701915) (lf 963886877550231636) (lf 6715425585324827770924)) (node (node (lf 97318390276241) (lf 1071931485487693832) (lf 97318390276241) (lf 97318390276241)) (lf 61030076604459) (lf 7822239225953552613400) (lf 8412634130898297126964)))) (node (node (node (node (lf 1597587) (lf 9371909858729212428340) (lf 1597587) (lf 1597587)) (node (lf 3691421737) (lf 8781505945485701529622) (lf 3691421737) (lf 3691421737)) (lf 15906480301) (lf 954846689926742040)) (node (node (lf 99516071190675) (lf 9150611981338590085174) (lf 99516071190675) (lf 99516071190675)) (node (lf 15503843527) (lf 999917871512141912) (lf 15503843527) (lf 15503843527)) (lf 3318163) (lf 7822239228152575868956)) (node (node (lf 10805829783) (lf 8634040113371674230868) (lf 10805829783) (lf 10805829783)) (lf 1777753) (lf 3449251) (lf 7822239234749645635624)) (node (node (lf 2751782921) (lf 1117024657037197402) (lf 2751782921) (lf 2751782921)) (lf 141302345441441) (lf 6641530511643681980440) (lf 8412634126500250615852))) (node (node (node (lf 319495) (lf 9150611980239078457396) (lf 319495) (lf 319495)) (node (lf 1414164371814629402) (lf 1071944679627227168) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 1144046262788374734) (lf 1008889885857890328)) (node (node (lf 7822122132367603810436) (lf 9150539925943575281722) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 1053955576194228418) (lf 3522881) (lf 8412634117704157593628)) (node (node (lf 88521223381137) (lf 9371954912317672259668) (lf 88521223381137) (lf 88521223381137)) (lf 123709622509721) (lf 954846692946640920) (lf 8265096200508301541416)) (node (node (lf 1400875) (lf 9150621013826612281444) (lf 1400875) (lf 1400875)) (lf 15839568068) (lf 8264898033328603856920) (lf 1008900880974168108))) (node (node (node (lf 81000833945388945089052676) (lf 918834385582129206) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 175926021586976) (lf 855777394668585002) (lf 175926021586976) (lf 175926021586976)) (lf 2040039) (lf 8855473066865280729112)) (node (node (lf 5972893719) (lf 8412670172889455689804) (lf 5972893719) (lf 5972893719)) (lf 129756131000460) (lf 3318163) (lf 1116978477548650524)) (node (node (lf 95119098552483) (lf 1035945568885227606) (lf 95119098552483) (lf 95119098552483)) (lf 794715) (lf 1026919680147488820) (lf 9150593959243499175976)) (node (node (lf 97318390243469) (lf 6494001586253917896712) (lf 97318390243469) (lf 97318390243469)) (lf 130857387475110) (lf 7822230218754297856024) (lf 8264961099116549947444))) (node (node (node (lf 1695903) (lf 8855401025763917086774) (lf 1695903) (lf 1695903)) (node (lf 125907840311491) (lf 972881979022901310) (lf 125907840311491) (lf 125907840311491)) (lf 210015244632158) (lf 7822194192156302082076)) (node (node (lf 102814874558611) (lf 8486511192379956658252) (lf 102814874558611) (lf 102814874558611)) (lf 5973385285) (lf 3441003) (lf 6641602578033813061672)) (node (node (lf 8412490009117514285188) (lf 1053965465221333082) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 123710025162959) (lf 117656804606038) (lf 810742496966901804)) (node (node (lf 131953275011240) (lf 8781505944386189901844) (lf 131953275011240) (lf 131953275011240)) (lf 131407546245323) (lf 8412535036313332006936) (lf 9150503893848021368884)))) (node (node (node (node (lf 4630585349) (lf 1053941275965472820) (lf 4630585349) (lf 4630585349)) (node (lf 450585) (lf 8781623041275036631066) (lf 450585) (lf 450585)) (lf 69826572574827) (lf 8634031073187070640152)) (node (node (lf 117110136283283) (lf 8855491097756464660534) (lf 117110136283283) (lf 117110136283283)) (lf 14564237449) (lf 3195149) (lf 8412535038512355262492)) (node (node (lf 12819095707) (lf 1008922871206723668) (lf 12819095707) (lf 12819095707)) (lf 66526963769431) (lf 3219847) (lf 8486322021404397453352)) (node (node (lf 3288670217) (lf 8855464099248444571744) (lf 3288670217) (lf 3288670217)) (lf 140752589668512) (lf 8412417942723020161048) (lf 9371864818334892130348))) (node (node (node (lf 1368199) (lf 9150666023434607001652) (lf 1368199) (lf 1368199)) (node (lf 1564735) (lf 8781442903887011250214) (lf 1564735) (lf 1564735)) (lf 1657386792662138928) (lf 1116976278525394968)) (node (node (lf 100615985504407) (lf 1026922976333479994) (lf 100615985504407) (lf 100615985504407)) (lf 44535388921925) (lf 3162439) (lf 9371864809538799108124)) (node (node (lf 725166411895472272) (lf 9371972926716181774420) (lf 725166411895472272) (lf 725166411895472272)) (lf 136904298930389) (lf 1035911486239457304) (lf 8855392010868080934952)) (node (node (lf 129205167038635) (lf 9150666050922397696102) (lf 129205167038635) (lf 129205167038635)) (lf 129757741613220) (lf 8855193843688383250456) (lf 1116987273641672748))) (node (node (node (lf 95118293049477) (lf 9150503894947532996662) (lf 95118293049477) (lf 95118293049477)) (node (lf 13356277955) (lf 855780693203468336) (lf 13356277955) (lf 13356277955)) (lf 2089175) (lf 9150666008041444212760)) (node (node (lf 5972893705) (lf 9150539935839179931724) (lf 5972893705) (lf 5972893705)) (lf 13893198023) (lf 3375461) (lf 8634085118581622439964)) (node (node (lf 125905692565667) (lf 1144031961552732246) (lf 125905692565667) (lf 125905692565667)) (lf 794709) (lf 1144013270459334708) (lf 8634112146776456478760)) (node (node (lf 1062946280693858444) (lf 765686710423339016) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 66528037642343) (lf 8412526029114077249560) (lf 8855256909476329340980))) (node (node (node (lf 5435957257) (lf 1026920777310224438) (lf 5435957257) (lf 5435957257)) (node (lf 15369674949) (lf 8781623061066245931070) (lf 15369674949) (lf 15369674949)) (lf 141304358887615) (lf 9150359765465805717532)) (node (node (lf 102265185853586) (lf 8486529206778466173004) (lf 102265185853586) (lf 102265185853586)) (lf 14497259716) (lf 3408241) (lf 9150359772062875484200)) (node (node (lf 88859811084653856798556166) (lf 1035953265466703962) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 140202833862815) (lf 1144031962157006934) (lf 7527091331768779194412)) (node (node (lf 3959873587) (lf 8191075027137100775446) (lf 3959873587) (lf 3959873587)) (lf 130857723322538) (lf 9150404799263056248856) (lf 8265096207105371308084))))))
set_option maxRecDepth 524288 in
private def p18195 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc00081e3006d000600280010935078e0f281e31406120c4fd43c3807a00ec1e183c513950f0e25d84c1017615e41e283c2898301cc03684bb019e051401d84c1078a2742260c4bb08b6134225dc45508b601cc12783c900ea00fc01e8339069e0e1c2a38535048a284a24ec40d076d09b613684bb0939013e260804e8793010401d82a8878701cc036803b019e04c40a289d0857f0afc1e2845508b6115c039803f007a11c4246824f0786159c2c68a12878b01d4039845908aa0e1a15fc4d9068601cc22a807506720e1c18b845b08ae165c0398075070e00f401d85670b0615cc2bd8b5f05e204ac15f43c380ea010401f83c108720f145278a49078629421e2c3c915160f1454643c9878e0f2454e4597808200fc54a8a87078e293226cc34f09b11636122858c89b3116c29a853b08aa151c03a8073007e00f4127824514260e1c198835f0a6d13460988564857f0e4c15f8ac2899304c42bc44bd8a6e04c42b842db82de080a15fc4d109b109ae16d82bf00a609ac25e84c8889f1694115859681c30384063444d889a11cc2274b73845a08a43894b71846217f2572c10d15ca0442196c37909160cb41cc4b6f8bf20f6c2fb4b6d86862b425b5c3a507592da623982b305a52c9e20f83a5164e0fc25b3c09f040d2d9620e83a707e12d8e139828300352bce0048af296c3054c0f481d0948712e428044cf899e13441884a139426083c5214b5f817627fc06d89ca96bb2a9423c4b5b881a11d25acc04b01d52d5e1a2830096ab106c23c4b53865a0c025a8c3a5075d2d3e1bc839c969b0e541c34a3d814e081a4f0c08b023601e20e9c1d30296070a0cfc19f13c2065c51e49db8112009c28e419f8342064c0cf89da8a47148c2884b45807a2d125a5c3a507612d2621f84990a312d1e1d183a711252d16020831487a70f4c0c64b4388120ffa066c11d012603325a0c3f3167f08fc0db8238967b021c0344b3b8372107c52c4b3980c6044255dcabb16721c4c1f3883696730fac1f2870c957720fc38883e910690d361a68aba966f08345034b3587460eba599c3cd166313a426f4b2f848a11ea596c41f08f12cae13c83069653101423a4b27875a12e427b4b25891a11d2591c40d08a113ee27d84af153d2c8619e8300963f09fc1834b1d892211d258dc49107412c6602580ee962f124427c4b1582720e6a589c33d05fd0fd620f83f49623012c1554b0f873e2c3609d813300f12c2e0b58202961309fc17f4b07867a0e62582c1bf07fd14560df82388577145427b42b985720aec13082d68983127c260449b80ae126c01a40678046019a581c41705a914961a5839a8a432aec0a1451f840a05d228bc48b066a14361bc83988a130b9414d45058812100227cc40f08e913b61978ad0870710a403c42af811e0332146c037000a015a0bfc25f053505e6091808f018903ce204847481c7005410281788073123423840258112038c012851c800700e40014043814e0e0a01ac0350085014602880f280af00e41464037806e05fa029c053055d013e027805680b3013c02c44e38a2e143226ec51709d912e628b84e28957148425544b7897212da257c4b9095d136e26e84da89e7141427c44ef8a0a13ba272c50509c9114e292845289e3149427944e98a4a13a226bc4d709e112ee28f84ba88a714242294b018106008c28e418d807e06320c4c03f0311062e01f818a818b00f406240cb807a032a066c03d0199032601e80c8818f00f40634aa3807e2a8a57fc48b08e92b6608b803d01c22b6257ec49308e92bee20b82ce8537010414d4af982360e2257bc3710f612bd613782ce95e7005c1444af18eee08ac3df4aef829205da576c8830442265a25fc34b0741126e25f849a898f147c263476b8ec21d9c211876a95d7022c1d0401380260aea570c2db006a2b82009c01300f100b601680648a1f0984152450b8a42142c22944bd8a1e12f2259c5210965013603780730099145628b851489a7134c26e852c95d321ac1af888a95cf0dc423d4ae5812203fa291c5250a4611ea346c7bf06e61ed224bc083092d00a60378028894b143c252449f8a3e127a33dcaa509bd129e115881e894700b403444978046019224ac67b0d1a055437140038946129c24a84970936131400180428987143c2614ae385c20e22570c25d05190136012804c95bf16fc20f85c28007000c1464add83b22b6e0a681ca8a3b00ec02644a18a3e128225fc51d097d2b6604780c489eb149c0bdc52109e905d60ba800b02f52b5e04980fe805300a40324187807e05240c34ad5807e05240c445038a5610fc24cc4990a052b4e23c8aa7954e11ba568c27905fd2b3e0518204959b04dc052810a95970ccc564c0a506012b1e05582048a1b14342294ac5811607d2268c52509a12b0e19080bb06212b0611e8abf82960712484c2df04c60aea480c901157e0f641f28908957f24341ed89069203240c48083df11fd2af639488df07d2235a55dc48f08e12ae603a801a956f0b8415d4ab585d201e2559c08f016d051e0368073028505060a3806f02812ac61a484708707025c0ae801a87030e0c03b8380955f05c40b0801a955b05340e14aab8a26138629084e09553105c23a4aa78a222a962928522888707ac221423583fe090411a4aa3829a0632550c221045e1c8a54fc1eb039d) (ReplayFast.packedGroup 6 0x238c220838f0686115c21a8a9891c70d840f5879286633144198836111c531f61b088ee98eb31d462f8c5098f70d5c6374c79814a31de1a2830698eb10345924c6f98de08ac4bd845b18e7085443e4c6f84fe08ac62f8c6e98e30dcc23b4c6f86b6314410a845b10b10cc619882fe98db08ac5de4c6b84fe1272093c12704752e4e2098b9291ab247c1ad88d498d3104c57e4c6786e20c7c2414c65988a30ea630c87d06b6216262cc215045217d225ac34718b112b60f584ad096a2a7c0e881b700aa08e4088823f182531162098c448d931b241af8c608d931b244984c6385ae125c15246c986c61b22630c3670dbd2e561af8357124913a64bb893089cb0e8c2b984df09ca2a9427485191702066c1858b9498bf104c1db4c5d820603ea546c45b1519316e1b0835711d93166052830698af207c1ab882a92ab0dbc4aa4c5586c20d5c4744c53845218fa628cc5106b60d5c47d4c5192f60d844784c4f910a09144cd4ab195620c1416b8107047931364c2835713411b86626897b06ba1b82626c35706c61b5a625cc4906ae0d84118860c98931fb41ad88188ba7088411885d2988f08c42f04c45850a0eda383c22f0e0d2ed65da80910479310e4128357106131060e2823c987f206c1ab88268d1330fc344835d103130fe1ab83630d0d30ee61d835706c223ca61ec88906ae21fa61dc8fd06b625f261ccaab08dd25861b9896082b7056c1dc415f82be0ee261bc82f06c61a4261acc350d7a0d843704c3586d20d8c47d4c3398660d841b186b6986723d41b486da986330c43f683690d1130c61b083630d0530be3f783690d1530b6115880497cb103c5f24c2b86ba1ff2491c92306b62362614c92b06b62382558cab10389309e432835710cd1b0e3d183570f491b06360835706ba1b0a360c91f06c61b02612c35b11bd308e4948357126930863fe8c1f86b61f9a60ec7ff18370d5c3fe4c19842a220260bc359132530562078b24982704ac12b4c0b86ce302a5a7c40f169d30465c6882e981f0d641b288e8981b0d641b287ea92ef0d641af897698170d641af86d098130d641b288f28bd308c42f44c07884611da602c35f06b225ea601c2270e99300602582a897ff0d944784bfd86b20d7c40c4bfb86b20d941af88e697f30d641af897c97ef0d644cd4bf586b22092042c08500c92ed611e8bb501f52fce20d844c97e30d9435e4bef86e211da5f6c3650fe10aee15d83f097d70d7c34e4be984561a925f3c3630ffd2f96246844897c70d7c3704be186be1a225efc35f13412f760f9807897b70da446b4bd986d21f9a5ebc3650d6d2f561b286828edf08843b74a0394061ffa358cbd517ae1ac41b086c297af0d8c1b488d497ab0d941af83670d692f4e366836911bd2f465d08bbf977e20225d0c22b17412f3e49b824510cd2eee1158bba977b08544474b7596ea08ac5de4bcd97661a42331c22b0cc52f2e0f8816703b127f611589fc90bf085442f4bc9836a2f1e03381de978b089c3994703845e1c0a5e1c2e308752f0610a822b10dd2efe10a886e977b089c3ab4bbb842a1a925dcc21511092ede389821d0fc12ed612382389767089c339464f8462193a5d8c2290ca52ebe03b824e8b470b8c226412f825e168a5d6c2310c7525561b8895489ef13dc25c8b6a8e0b08bc382497f884625fa44ac22111292eae1148660975309ec0014ba7891e11d25c2cb85105d2e9627884fc974720245d0c2210fa52e7e11087d4973b03d40864b9b8462177a5ccc267000506460c883cc972f07c40d64b9587be11ba5c9c27b076d2e460b383b8971f10841ef8ad2971b08843eb4b8b84421f7a5c4c3e5087d2e1e1718436970b0d5c4114b8382ce0efa5c0c42108ed2dfe4a4842112812df620f8423134d2dee20f84231285243e1b78371121d2de620f842310752dde248844892c70dcc4b14b758e1608bc4174b73842a21aa5afc22f0e19198e1178662969f122423a40cb819603b25a6c2150ad512162448484966710744a34ac3883e0f942414ab182960ef2553c34907312a5620f8ad2951b08544454a8b8456085444b4a87844221a234fc2210d3d13ce279852b08f1294613d82a4949f08bc3884a4d884211e2524c11500f1280e1158934850f0a1c16b49ff84421a024fec2210fb927e63ef8221107d185618f861493a3179c11085d2939708842a840e3811e038a1c2c3d9070909ae12d826a8b3708c45b9459782362d322c6c48b169d160e24884508af7103c22841e596a60792070c11701c115ce1ec8b348adf123c558456788e62c1a26cc34f08e1134619782fe899f0d0c17f44c986760c52157c4070771032e06582af01dd130630b835d0b3512f604381d703f112ee521843e80cf020c033449b829605da241caa708ed05360a681c4878b102415a83fc83f7022c0a281f503f600de2488036878705240c6438587462cd42108b3285f70c74190832312690afe15f8571063e15ba15fc325063615e20f2c03d00820c5403a807308be0e120f1c1b90469066e21083ca81b3108403fc24508f100de2088474800b0e8c1d64003882e018c16b400187920ce425d83c301aa0f0c039806d0976033c0a283c9062e0afc020803b000203641a182a5097a099c26482f1099e0bea000c07f00ea01cc020803f007a27fc50089fd13f20e1c0cd82dd078e)) (q (ReplayFast.packedGroup 6 0xd5c5cf45d39596174a5cfcb9f045630f25cfcc3d173e306c63d823118f2176a60dcb9f1835310e6328c82987b0d5c3d88021173e208c114863f18f231425fccc5310452e7e634835f173d2f7e0ac816900351b0e11086c2979f088438c4bbd95822e860818204973f1ec456783570c2f08c430b4b858442114a5bec2210e2d2d761158824967f08c43204af784621892555c22b10151ec60108c050f612a6620782d6926f107c47184f507e51ec60108c2283fb07f419887b1126e280e5018a8d8456209a501c331159e190e1188642935b08844bec22b0fb125661158800926f07f40108331127a0cc40108bde926708ac5fe490f996e2a7a448cbbd105d1dbe115876e90e708ac5cf442b891210ac224485f90be1fda3e3cbb910451f161ac87be8f87087c65347bb932e2d3c47844f789ee32e20fec45f03f912ee1108231159e17ba23ecacf097508061ed83e90ea507f623e87b10042280c0fe822b08c2008423e87b114062e340fec021135a1f144b3882f02aa07f4230888e83fb07f410047b186be1ec23dbc1f308991ec6010847d170a11845d0478384561dca31dc46f15562d4223ec63b08fa1e0c23083590f611ece194831b0c511ec6110887c8f0711f40108c048d8708c42f9463b86be11f227ec23109d30d642f9447d959e1184010847d0977088410f862288fb21bc229c2310bdd0086010833108a611f422d888889632d7427e447d88a60084198847d159e087c321447d842a209a229c02108a611f4546882a88fb31a4229802109d1114e22c847c85f30f9c0f684bb16a108061d282f108a6137c2588b4b05f2080226dcbf9126d11f622d802109b611f454c8c4888fb008426d845508b611f2296c01518e911f660a83a50a5a1de43e387b70f661f0c3c1841f05e601fc23e85288a5b14b40f5863b0d86107c3d88155071a01fc6388872871b0e9429384e1095605ec5a581d1071a0fc23d8c7d700fe14ac24c843f07b21e9622b88288d87224410a88308c7731cc40c44db98d2234c634845b09b5172e3db83590f49136e0108455159e305465080f5049e08e40db84db0b960d645e745cb90fa09144be44db99520d64488893706e6136a296c88d042a20b2030c0610221141e10f85dc89c72df464789b089b724cc49b841f088112d644182190c7911f60fe84e2888332e427a847c80430d5c220802106c21fac10a845b10ad1106010839398d2234a135c1ed04d50e4627f89590a0d09ae1f3843e8043116460a8331004209ac1ab898284d70084198845504d62b3c1ab83311036116c61e426b998a0d5c4aa87b90c722604098841f08ee149c29784ab096e2cfc114881a80433054010826b07220d5c5678821042a116c441439187220d7c63c86c2872307ac1af8393072231e45ca439398f2243a1c6c05504ce0ab4168426b8042305422a8cbf19922b3c1af8357188624ac4ca8155014a12d41d2826719620ec2010cc15197a0e3401083570f79008657b835f06ae172c3d887bb02620c841d2841f072211dc293852d09c205ec26d83f1072610f45b583af004209aa1c6ccbd182a0d5c1c68cb50c7a31a41148820871b11541c681eb06ae331c31d8391883e11dc293852b0a5e05ec24c84b7197211040db839104ae08fc11c4cc7998e31a45ca4cc783d6107c64684770882149c297839112b312ac25b8b3e871b07ac1ab8371071a256420f844109fe141c25584b7198d256e1b7837112b5331e3138131167e08a46254cbd88aa331c62183571979331e1af835718d224aa59fc1eb04ae2cfc6634cc986ae2662663ccad153d33161ab898699870d5c1af87a295ef0dbc57b4cc1814a0d1c1804cbf86ae1f02313c36f06e2189a65ec2290c8113ce2798cb8997708a410a82270b5532e61d283f2996f2d4425784e6996b0d7c1ab892698370d7c60d4c3d842a30f2659c2150be532c625c84ac98f309e463c4caf8bae087c3e9463b903e08a431d4cad82a2080a655c22111191c561178714995321f410f8636994f2b3c32d4ca5959e191a651c107040d32865608202993f0dc45c04c9d92a2301c4a14c9b924e07ac3d14c999726234a64bc41f00fd325610a88869927093c11d4c9183d610fa47ec93706ca23f2647c41d1351323627e8aa508ed2cb613d82ce87eb13fc27e817b154a0fd459f8b2c97f70d9440447e786be0d843f347ed8ffe0d943f648df86c2237a46ac36511f50cc65c9833111a72fec46a836106ae234a645c221045e1c02143c41300c20a1a644c2270b81274663289d0990f00ec01e80ec970b0d5c4944ab18216033407444cf818e084a198c27f099e31a45c283311562118463d8c10990b0e9c20e83f29907179c10f87e098d302c41024b85899e2e12625cc4b104a0db440b4c4b86e20dbc4064b85866231a418280b1014a312c5c24c818462177263fcc7f0bba0c8c4074c7f86560c7c2ec4c7d98f63122634c49d18d131ee1b083570fd531d607b8c40866309fc1984c6f826e044404180e686630cc422a8305014a0cc42308c658456085411485fe9563104c5584acd814a043c6208acd001601a262dc36106ae215a5a0c215044e1c9254cc21518c1238e20f8476866309fc19884d107010cc6632827f06610e3e1d38423168211e2198cc7b045631bc63a8c5f18fa316c20f833106e211dc295849918a2) (ReplayFast.packedGroup 6 0x13e41968461121b2434256802102722b32486c90d004126464c8822b067d287e56580a50272287c066810a93232bdc19f898b00a62b444c887f296930f6c1f2883a93232b444c883e508de144c2708b6b04ce0bfa4c8c82106b61fd2486c341095b11ac11889d0867f0084256849109f22bdc4c5860d02720cfc485cb7316911fce3f9835b103d1fe6412835b0ff1183658d8020895b0cfc5cf890b00a62e7c19f898b15ee2d244c88bad060e099c5a584b90c1a0d6c3ce84ad12192eb64c5833f173e014c5a480a516e52eae23983a0973f014c57b8ad08023004403c4b8b8266040c6494acd814a2b341838111019a31bc2514a1f814a03a219fc45b0042014c2478af7067e2a4c50f83a096e708a431f835b0c252d26411835b0fed2cfe2cd85e695ef014c578c33d00412b0e037824e9217264c1ad890a932326440aa835b0f7d21065d5884095270084649812702660e7a544c13907410cfe029833f133700844ca80111882266c50fc1030601266e24583a0932b122c1cc83a106fa2c3219fc02100a6262c19f834108c2310a4c8c79d02aa1fda1f8c3a507e1262e63480528c1b1efc2568996829b05344cd44cb86b20d9442b42bb84561dc2029c4cb06b2014c15d860d0995185e1158c0c8c1b1834010822b092208c419885da8c1b008424884f906ca0d641188acf0c19132e15d80530c2e014c3be84cb0456307a30bc0210c2e2b3c24884f906b608c43054617959e185a441c35910e51df611587fc86a708843bf42bb80a60aec1a9863d04560d6441043539106014c15d83530efa129a4a4c359103d1df64c5822b07ca1df454a82511291262e11583e503d625245fa4353985a0d4c55548838576014c441822b08c22e2a441c2bb00a6262c44144a786b2129a4c5c98b044208ac23087dc931711ac1ac8af103d608ac1ac83e508de146424c843f083a117440e4883985a1e0c1f281eb045611bc28c8499087e107422e88028c7b08ac40342bb8576014a25dc92706b623721a9c3e508de146424c851302f60e94561841f087e0fc41a98c9a85770aec25d835911062b3c31e494797be080a441c35911062b3c5d6488387ca0d644a387c1083e11bc4418a94928f0f941ac81eb159e252459f4883847e144c60d82388c7b08c431e44bb897611841108231159e17ea25dc46105760d6425d8221110512ee1f28cad0c750aee15d8acf0462187a15dc3a50976251c3d187ab0f5e0f94561841f08de0d4c15d4947959e251c1f281eb15ee252620f8b4908dd251e11886208977118425d4517844221b2286c34b163513ee5df84fb06b2208a27dc3591771133e5b9880488330cd458d4209883211d2029c0530412116423e44c789161432104c05308b2082423b8c17098e132e58b8020898f082423b84c706b2208c10a84671109131e3e2846705b30d644cd8c4f05b2265a23bc953004211dc58b894e88ef11dc4048215098d11de3d6894b08ee131e233886e893f09bc1684477848a0b6212ec2291011082628b802080a7014c23e856f0041014e104805304b90fd607a8126871b012c1aac34b05550c46188847684bb0974179cc17129509760108b1700b209741ac814d8f7e265c0f5841f029a208c0aa838d08f208fc11c81b709f632e20a6c7bf0a5a0b6411f8c4f047608e456780f5029a133a16cc41f03d611e4656838c84bb246c3d6894f12520dcc415815102aa080c404405997ee254a029c021182a014c12e83591292253402c842108ae250212ec3590042097416c8021182a2464179837316ae04e431084d308b621b2176c41f191a0d4c1fa42d9883e305402cc48f057a0e2c0808349154e2d5c5cf811b07120b8417482d915222a4c1aa8081143e0bb408284cb13ea07ac24f805884bb008460a89510f5e07ac5cf841d08ae251a029c021182a265412e899100a6108422b898884bb26540108c1500a6108c20f84571315014e2478aa716ae046c1c482e505d20b8416c8349057a0e2c5cf8a9115262a24040825d05da014c26384ca973f123c1a48aa716ae046c09d838905d207e45324995804230544ca89990f8207ac2478349154e2d5c08d813b07120ba40fc8a65083a115c4c74b57891e0d241d047bb80e20e22104c20908aa11f623e8359184911f65ff892884131154104835908c221bc10a847d1011082615e899312521efc4ae83a505e2118422e87bb110a26340f583d9083a10fc27f85010a16137410483cc9407092407a823a866304e425f41fd86fa01e2010c1fd06622e7c0108a03134120e6115883892f708ac61f491f86b221f226dc0a516ad07f626d81fc91f708a432447b1881e09e416741fd80422e7c3d8897b03fa0d6c47d822918f21922415c41f03d60e3423b47b18f62136e11581fd90562e7c0fe8c3d0462136c2ee482b98d207f65cf81fd105630f41188ca483fb07f45cf8bfd0ffd07f66088c3d03fa2e7c48f8203159e05446248c6516a2137c55284f1071e0d646294c6598920f6c629832908c61912629c463125d247e6088c3d173e2b3c48f83290c6d31263d9891106461862608cc3d173e080c56781510c760f6c11882210c8a11942fa44db98f231220fec1fd173e0084634883108c230420fecb9f03fa136a61ecb9f004230f441744d381762cbc188c4d3062130f663487b0983706dc0bd8cb8973f))) (q (q (ReplayFast.packedGroup 6 0xf43fc853b08b611542b28587107e0d3c2648579049e0c2c1228a10907f116c2b2845500e6010401e820b049e28323fcc45b043e15923eec34f0a751f4e2058b048d830c2415f8575063216122fdc063160515a660586c08acf10545c1415f882a057a070c08f01c1121658e802085330a6419d82a8890307c40b181b4885f13841d941fd83fa11543fc415b876e056c5b141fd8bf607f424584be84d31a841ae888083fb15a422a88a104d2120444f82310bf604d409e842f03fa1212240c45f08aa228422e889b07be1f4c28984e1045e08ac39087dd040605440b58573112509a6240823f08aa228422e889b08be04ac245847504d2159c44f426987be09a43e9c23108de17ec18b87d304560c0405587dc84d30f7c289851b09c212dc4158785082a105c4498b4710ba0eb41338269162621aa415c1eb04ad159e207885d06ca159c435442f885e01e2406c16304051fe611888a08fe710ec22447d390d60c6c43a45238a4611ba3e2c071086d094e03b84368107020c034413784a6297412a8a2881ff01bc09b80fe8f8731b45c647c1895a310a3dec181029d17ae12185ea8f7710940e544fb803603dc11d44e989f608ac27447b5814a0d0418047ab978a1fda0e7c1b9039d1ea63d488df12691ea61af88d48b03160447e40ff81fe04323d0c131145d1e0e08e80c683eb18340fa477d80e207d20a5c14b03911dbe08e809301891c96130801a8e0f01bc3dd4311814603aa05cc0b90621190632087ce8e0b234412088a68e0308bc11885c28c6f18dc55743f389e20fca37bc22b0e0919064e281b911a118de04d82048c5f08ac37b462983861002313c09b0035093601f824c8c430494076461f817a039a306c0710875182621d844c8bd308ac383458186be0d84470457f8b0e16041b6857e813b006c04e83008ba7018c16945c98146081a2e3c841045617a22d5c243048a211a129c25104a6288a2d4c2410c11166e313863706e618a2296c64106da18d227dcb3f0b363222274c59b045e16a2267c4cf043a087c2e044cf8bfe08b439244c78462088411785aa894f08c4300447b8e82089c40441a1848a090c428419f833e068c0d0819913ad11de65d8701043e16a2236c07100ee05121d2c2431499093601e8073049a084a1c8c2ed16822eda179c83f03da1c4a176c22b191506a65de820282ab3024614414d86d60e62008c021162e014c18b8ad10021041609c8524802300442338053020a05340d482f3094e30b20a6c05300220414230814d02aa1e0c18d822b0ee905560aa8359063608ac40641558efa055431e42b185ca0aa20aac2b115550536008846102aa116c0a683590f590556008805303520552170c47b06360ca431742b986461882158c1eb083e0bb45c4415585e60414230814d06b2254c404894f123605541b9882a8353116c0084105862e008410182051582040c08383a1073611cc009401180a60c5c01081a90922103c1d0839902660044649810500270b4c15c82b1156d004601081330276103c1be80130022041416941a980a606a41708c6900420c5c50f84ac85c306a4263876f098e06a402989fd00420e4409c82e10a4a0dac1d2846b08da11dc267835915d9133e47182f70a4e13845b5447786b22d721d2c4fb08d6086c5d14391872211ac1d284ce87230c5c1c882e108ee14b401084e90bde08542eb44e989d2171c1cd44e98266324c062810509d2171e1b5822509f721b43e9887102aa20aa274c399062a11cc48482d2898f014c0d48acf170a0ca411084e885c30c5c56882e1062e00842638379168a2652263c48b06620e4225ac4b506360ca42e444b58f420c8c2e3439188ee0e4223dc9170646187a1c8c39104561fea23bc46b074b0ca44e84391864608ac2eb42e1862e280c010848b07320e841be813b174200420d4c05303520b8418b8ad109f50b861c88053062e008424782e106022e2c1d042e185c206a41c883a508f61ea21d2c3a50042123c5ab8aa702660dac1278239036e11dc1d283590f7a24dc3e044778f5e24dc3d542e180a60c5c5688459072206a423b82e108f725241ac8c1885c311dc010848f16ae2a9c09c813306d62a4c082838905c2093c168823904ce06dc23d81551696139c25781cf03d60d6425a447b874a0d644108937104911de2678021091e2d5c5538457027204cc1b58a93020a0e24170824f05a208e413381b7195e05545a584df09ce2a942578a9f19390e460d4805308aa0c5c4cd84fa8023004462042d9819a039a0d4cc6900a60c5c0d4839108b211dc16c87c311410b6616c87c487eb0a441544391804211ec1d0839b08e60fd4649838905c20e4465182d288f700840998b8b040e0e46127833f957e08e20d4c02118d2014c18b848b098e0e84095813908aa07ec0d4894b12de0c7432d41fb8f5a1ed418e85ce835331a4029845503520cfc1ac894f03d60e4421f841d03f50cfe22a81a906b2253c1ec81fb88ba25120d4c92912ba0c7431f4053867e08ac02980211322124427c833f13162b3457885d308ce18340d4846f0a2614442708aa503f6040c183826716d61fca0fdc021092208ec11f839906d611ec3fc41a987b6008424884f908ea183409c81330ace0e2417482e5089a0aa40fd81a907ae1fc41ad881c8ba7174c010849109f22432566c0210922) (ReplayFast.packedGroup 6 0x13623cec28b0541178e2f1856f10791e6e13882fe8f330294077468f869603ba2f1c68f0462178c40f83590f6a2012347c81f06ba1a3a136c16704d9140e0f583df0842140c5c0479793f2085411588a48f2b1e544df842313851e5620f842113791e464e089c7083a2712053c4a1014e08123c7c27b093918d648e83290c691e0e21c83fc88e311c4228411f823e093a3bfc0a301dd142e20383bc83ff07fc285477186d62e02225cb5507fd11161218ae680fb111c2228474809f12340f8844a803b01f400e804f15c11d860dc8c848eb70ddc1cd475981560c02386c09101f51c162488b288df31f0c44846e98032070a30cc015001205da30ac98712fe2602195c0ad040d0c9e09e852485f70bec193832906562442193c2fb12ce0bec193891a8bd70db44b8437192ae0dc44ba45d392f2256c4cc43198ba6192431183190c65174e2e987b30c31174e19286148abf099c2b0433386660c02252c16d0166081a251c55f06ce0d8c49a4401980a308a1f9c473059d045608a8205012231721e3c4170ba50e9e20e83a707e506d62f5824503690bbe20b82d6859b10d421c82e308010a3616684a283c3078416e83c70102133426184a505190a6e173829a834f05240d381888103020421e82ee8d83011415540b7805e02da355c2310c9918ae315822904621fda354c6e906ba261a0ecc41103e20762353c8c90482227233dc89904822312325c2450486212a2d4c245048621320dac5a90bd5062e0da818a8bd717ac30041a183421c121e1c221113106d61e181b48c57184c11585d48bbf08ac38645c584561c3a106c20d1425166e11e811f0471161e09a839a8b0b04d41ce457f90e2090445c45799176090443d457786ce0da446c450d82721432136c27b04d915d613f83ba8ae30cf458d456d84fe2c4a254c40508750fce0e781b907e612a20c2c185036515964ea83ef13b9158e0b185c88ac330e45b5455f97c61b322adc36306be1b122acc55906ba0d6435345598d520d9c45745578aae22f41b186a88aaf0d741ab86aa8aab0b5c1698267055a2c9a2a9c27905ad07660b181d886eb080c102802f06e91546311835f0c911536118822b0bbd14ee0f8857a8a6f0884351452d929e0f644a244e5862e0aa2269c6ef07b21bd2238c12708910f86194862a877f089c41b43b9827a0e821c3c59b0a5a192a1bac1bf038205da0f7c1ef03bd0ba60dc890e858b059c20a83b8850b0a1417f412785d22782041c121024d008e011808284db104c1df425b8b4a08842cc407b83ca198201ac96b0cb20c744a2401f803e096c162826d00f600d21a9c37506a61d743b483d90ec50dd61ba83870eb60f7c3ac438787b60f943b0437587c60fa41f589b486a70d4c4dd83e1136d0d4e1ee83e7137d08de0ff8236869310541db414588162e9a049c0930f050226044814485bf0b7c131829a868f023c06442bb844208ac3e840c3818603b210cc2190f3a0d4c15d421986a61dc41ba847108b61dfc1a4878f068e08642e2434986ea11c41af83490f290dd62478795091a1e6c1af878f0686115c3cc83d905fe09fc3cb4353870e0d4c3ce8b0b0f2e0dd4246879b07b2115c3cc437586a61e7422a879f06ea1dfc2388459062e1e442b7834f06861e542e2878f06e20bc426944d588e60ee21a9c37506a51286250801a896b1244583429980960a621c3c6f906ea08743bf437586ea116c3ce4375870e2c2c3cb83e506ea1e6a1c3c6f907c60e1a250c097040910de0558c7686eb116c3ce83750f2e0f6c1c3c4650f310dd6206816b077107ee25a81fa8643028c637405186ea014425084d4861310842b98a4317110afe1ef84e483cb293433d8572806300c43924187881e105c0fb4147834e061a05ac3fb086d01d62058b90801f109c2254007800e115422c85550001001e072807506120c7c003822b0aa5001e15f814701ca01d4184832b064a0c5c0078007190e02d40f28536857f01d4184832101ca0cac18f8317057e2b2429c432181ca01d4184832b064a119c1108561159614d2184c55d01ca01d418b803d00760c240a385570afa0c840768544861301d42ad831701ca1b041908ac90a8901d62a8853b000215742ac853b00021544072807506be15d203ac5510a76157c03a83450aa214ec000855d0452151203ac075061201cc1c3800101ca01b41af857506c615345648545028a1e822afc5510a7600042ad453b8aa2039429d855b08aa116c22c830d042a154a2adc55d0afa155e2338b4c8a77154407283090aae157429d855988c22d322abc0e506e2115422d855f042a15b22a8c22b0aa203944e5846708c2158c2a9455181ca010401f803d007608ac110855108ca118410985590abe08fc2918b8f07b6156c2ab840d076e294413f87e68ac70dc42af455581ca15fc1b8836f0aed152e2a383710a7114ee2c983710af90c362b183710ad90836106820b14110396186858501ca14ea19ccc391669039618685850a960ce401e803b01ca2b3c0a3454b861a16141158555014602ac2a583670ae114ee118853a867308ac2aa430d861a00fc01e858700020dac19c8579008228141858a07069e1fe429d430d88b61594000836b067215e42c38041007e0c3c18680bb0fba291a2c3c58708b615922c3c20f0b0d0ce619c8b448b0f00041b580730082)) (q (ReplayFast.packedGroup 6 0x8bc23280bd04020d2c2eb850d0b8a1cbc1b4866e8b8b11ac1ed83e90ce20da4398420188ca2444117820108ca1d442e28acf06c619ba100c465040211ac2e28acf06c619c22efc8ff0ea20d7c39c45c58b8a16241f185de8b8b0f6c1f485c492231934487c3db07d208c42dd464d84621932471c019001a05da049c09304251ce649c83e30e711d4647187508c9b16e41f1864c921b0d14600486390c625ca47fc3db07d2080447ec35f0e7523ee1b2892c8e5f23fc1f1872e91c70f8c4ce48df8dc60812336c66d07d21b6a45ecacf0ad120d61af86f69067091c03c479996020a923acc49100f22bac22646e3816620ca31ac35906be22f2312c491081e11222ecc0c7040904d609a80ec8baf1244207852108e22c6a18cc3190bae0c8c3fd431986360ca42ec429583e20c6209ec63506360c8c31240fd86ce2f8205ec0bd07b60f9423286e3017a0f9423283db052a03f44a1858502791b9609c879881fb02f41ed83e508ca08ac5a48acf06ce1bb2048c09101f90a5605e83db07ca119414a86e38462195a14ac0bd07b60f9423289a7052a0d8c3764295959e04f61158b4881870cd402580c3027a04d419a8079052a30022c9c335009604e406140bd8dc6164c3284097809616442c780bd012e006a2c9c6e30eb21b942c9822b106a16141b3893a812f025c5ac4833813e006a371c3df08ca1d6437183df0d56164c1ef822b106616141b389388a9708c42cf43b98696122c2a583b891bb0c8c18d861a91930d9c39c481186ce0d6436947ef83f20c9e38383268eb311943ac8651159e189a3acc3df0d560f7c56785888b271d644bd8593159e194611886508eb3164c4bd8acf07be1194355472586c20d7c46b468b8456204231bc22b0d15164e2328592817b012c2c780bc8b2718dc1ef8593133918de31b86e4817b164405e801a8c6f0d8c4cf4627845620d22c9c3630dc516460c081590361163e0b48a3c8b17156c1b386da8087081402182028b1308ac41943f3856a0fca225c23f089516161a087588afb025c103456b837213ca2aec13902160474074454f886601e22a5c37f0b0915260dc8cb887730ee403c454780e201dc09f454593d6035450c441d837210746428ba51921150e0c0801a8003000455a45418002292229fc0010fdd02660008098882b000420a40a78002029a238c00108e114f60008bdc8a730004587438380020e0a018c0010061128600084a0824f0004093415b8002056a27dc00109f514d600087248a67000431b409d80020272298c00116c513c60008b0c808700040214079800201e200dc00100350f26208842a876300dc3828052871f2aa407980108623028c59c40ff80b603fa186c30d16a1077620b806303b90c3646484e6857f08ac2f1424d812e04c60008946801f101400740e5881611d2063c001015a189a039c08f018d01b64e680db1401010606a80d313a500fe2488b5a807b1074648403b88363242003c063082e077a000c00107920d141a580e5000e2b3c1b1835f0a9100060008041007e00f401d806d042608fc0398231045a08a42a7855d08ce080c23284610afa05440b5858b0b2609342c483a303ca164409883b104ce0a92098c4df154a13c4573838f01ca1c142c74073807a00fc000806d042608fc2a2822f045614c4299846704061194230853902a205ac29f8547049a14f41ed82bf166a150c26f8aa509e22b9c1c780e50e0a1502036c06d044208c429a406d8ad6087c2a2400188b611542b7845901ca0004186806d043e152a036c45911ba01cc036803d00760d3c188813091bb15bc00348d587460f641d648d19476065c4ef487986862c222c3c3370b0d206662588791031232625781ce918b0a4c15048bb86be24f2453c1e903da1f3218cc4110b050c1e19e830685f70bec18c4897914e225c117871c914f088410e875c8ccb199410e822f0d49199633282210ce52296365836911b9228611785948dff1da40f586fe834f11940c44147828e11940d3411b8742046c1cc489d89160e62161c4e102f62dac1618b648bcb08ac2f24899881606f41ff489182c6081a43dc4e313550ae618d82b890f320c41b9880e90c725844d1467190c619cc1ed867090c70f741f486ee90bf2f4c1b38bf0902f205c18d880a8f971f243e687cf03ca1f2a3cac79510be17fc18d85f090bf0c7419488788f2b17bc431832310dd1e46649824a88a311cc54440878f2a1e42016c49108a20b4c043802c801f12240074415882a0edc0af8b62805b0b4c01682ce8f7b06f43de4851830206c2426c3451655212e18b80e8908f09ec402450b84f6142a420c1f1164520fe5f486808fdf055c0b2801a8f4308c42eb470391f620ba11bc241046d1b7e1158b5e889f113c36f82310d211b7e114844e877f0efc3ae467b84561c0a323c22b0fdd04be15d885e825b04bc36f812d0c8d179611885e48c97192c33d40a98a9a194c114883681330264054801a83c303cc3d04195832a078241ec33d15a10b8e20782ce816b0b8c05a481f891e2a9a402c407076d047608e8ad68c53101431440e38012038a3fcc4c7099d1f7620a8bca8f8f21cc3e347d187f62afa3e1c41316591486248839882631484065412f826204ba199c0ab06651ece0528345163d178e2f18c568f432aa4010479f855605fc15444d9891a) (q (ReplayFast.packedGroup 6 0xd944308241115517be38b8b170bdd210e110824310860d9442245ef803e045c2868231044217b41b285ee8e2f1c5c42cc01f107708843bfc77f10b20d94433471790761c5c08b8acf08d6118c1a8885504de231242ac20302b2176241dc01f08d61d623bfc36106be21523accbd106be1be238bc01f08d6225c11083e90e2e0d7c38d472d959e186600f84c6894f012c3bf421b8442129a08bc21b022e1cb441d8491067a15c42c2811b027e151c3ac80490c3120ee396875f9076007c110875f06c60da442c472d8e5a227235fc8e10d9e0d9435f48e186ce0da4470489d803e215a396c01f0cda175c1a586dd846208842f783670b3119b600f866584421b7443383630d2d045e08b8c6b107619942b88ac51139199661983e90cca0d8c1b086668ccb30cc1f4866d06d21cb208bc01f0cca2e4c08b48dd8b160fa446e48e98442007c36e87168ccb007c235866506ce088438b48dd82862af41b486c482870d9c5eb41178c8a088c2c540eb809602ac1a280ef01d6045c0a1411f8406047c46cc33f0405227619e8571164211340128619879e0aa205bc203040a186405b48578442191210dc01f043608ac15d836913fd1d7e34a83610d39086e00f846b10762f4400f836713fe007c10d83670ebd20ee20782790f620b5c24b865792120a92322c64510aa0da434b464586ce0d9434a458b8cae0d9c322455b8ab6162a397c2790e5e1ec238bc01f10d20fa438b480184421c7a3fac22116e11aee3fa86bb06b61b523fac36906ba23ba3f8c46b0f2d1e860b585c88ed7261c1b689688ecf0da41ae88568ecb007c256475f84561a0235bc6d306b61ada3a9c2210c851d461ae88e88e73104c57f472986ce0d9435d471190ca0d6c42a411f823e2b0236ec36717d5190e11885f68c5b0d6443f45e1803e0bb22e5c22b18610df61be813f00921e7a224c02302210ee65e381ae8467330c2e540fd84ee317a04bc34b012d029e015802f0221025e1dc837d113900fe07e8be70d09007e2308097003e029c115827f0466119401f83df0ada20a41b08c450fe100fe04b801f014e09fc119803f0bca0ed613f804b0c59029e118822b003e00fc04b8465014e0ed41ef8b0b10050ed65858806814f119404b801f04560ed41ef80a7012e007c5858097003e08ac23283b507be0d7c414838d04f62fb21dac449007e025c00f822b04f62c2c1da4449812e007c119822b007e025c5c983b586ca1fd2119c16b077505c616f82ce814f2c2c2f0406b889223dc1b2892e803f025c321856d003e00fc2328233007e119439c801f807e11943888643012e0ea41018acf069605bc0b88467014e101c20983b5040a01ac0fb822f086a1ca436e8a8514ca27d412a8a33004a0a9c4f682df003e2a42053c711012e080c0b083b7002e029a3a2c35906ca23ba3a1c27b0f862014397c90905411b76397876b083e1b72394c72907be1cec18d87428e531cfc18d87448e23025c5c9861e8e1f0d9437b46ed8b620d642da46578e520da4334464586ca199a321c03f012e1194321827f0dda1912119c3eb07c608cc32b4645807e11943228465007e08ac38783df0e211bb621b8c5f18d21d441f583e30dda0da44834751807e119439cc2310b760f7c2df472f8ece0f7c3af46dd87be1d92321c03f08ca190a338c3510f3d190e32183eb07c6250c1af89a68c8b0fac1f1822b1075190e32183df11fa1d4a321c75506be1cfa316c3450555187e37b83650cf50de611587a0807f025c01f83788c3b1c1c1cf461b86ba0da4475461186d218aa2a5c0710f3d0ede29883b68833025430f4379812e31ac3c788d284030b7c168407780e201dc0a1409788c2025a05ec379066a148204bc419012e152c39c8200812f025c20c80bd08ca0f6c1008c690e62124409c83410741080620c80970402119405e854b0c1f12442b8833d0236151c29e84a98b0612a4226454b817a11941008097018605fa20cc54b083218b405e80970a1a19c411883650c1d10662a580bd012e0804232841902fe18421f0c8dd07c2244a308c2310c211066118861a824f106409383988c37025c100854b018618462cf83670c35152e05e809708ca0f6c2a5850d0c5a1b7411883650c210b96172891506461872316c0bd162e025a2a5c3db017a025c10084650c8605fc2a586dc85cb0ca418d862c82ff12441a58c01162205fc17283988c870f6c04b820108ca030c36e8201012e030c232854b87b608c42a545a186ca1ae22a5c3670b4100b6312840f178600b2224c35f06c22362213c2df18c50c0e2028489084e112204bc3030a96190c181854b0c8a080404b8a8c8a971cbc322830306c6152c39cc22b18d22e6a397c645060608041a2864d18a9191618186450c860c0c322872f159e2a32397c3030c8a162e2c5892c8c8b1914181822b06be2004567855a8c8b0c0c32246718462186a322c23106be186a04ec27101390c0e18183db08ca19c411886448ce30c0c397846507b619c4398c22b188d19c663483630ce11cbe18183db08ca0d7c36ec2310c3919c611885a08c9b09e458845c586be200a181c22b07b611941818acf10520d7c26d880286070f6c100846506061b74414809706ce24ba181c2010b8a1a2404bc3450156025c13883028b8b0f6c232836306be1b1a100c46504021934232890f0403) (ReplayFast.packedGroup 6 0x14ea0c1cacf03050fa618d83e88a77119403387f48a6f32ac1af851689f726bc1af894c894f0d5c1b186d2891312241b383590d351226432835d0d2d019e2328066886f0c5c1d082fa87d709bc1524233843e1742053c2431529019e0538acf00ce088427e845283b708cc0ed8977037218d20edc1db037222bc1ab88b087730884124cc2706be247a0edcb951261060e1268017023e080c560824901f5029e0338007014e1b7422e838d0532099c11083b903062dac2b084e103b613fc1b3878110e2107c64843b9891221a20c1c6a106ce21aa075c2210f29029e332806798d21194033845d023d019e0338585011702ac1a2804b163203ac04581b307aa2432033c0a7162602f40ac8066817b09c43718b20814f119404cc221046216641b185f480cf060c0e3814e800f007c05e83df07d6088400380670e3e2c2c2f74067803e10dc04c8067000e11ac1dc80a7072210dc04c800700ce0ee4190c34b064110de00f80670442001c5c9877e80cf026400387b3086e019a04cc765003e131c5858007844202f41f583e5003e1c7427d8007069614dc1dc8139094e26b2003c221017a007c1f28007111214dc1af80988a6f13ec05e801f04420f944be80ab109a21fc1ad885a89f7007c05e83e50ea513e61a58139094d12862e28828886f0d140558b1e8643129404a845102b5078e4a688b903c61eba053c1390146042c08880a706962e4c23182db00d2033419040bd800e007c2358797000e007c11080bd111a10dc634835f10d910de0038221003e02f444683630d4500562508015026102f605e84370b0a2b3c1dc44c981562d4a19dc04b16220cec144437f86960dfa252c04b02721a3a087c10f08da1502195c26f10a9075e0eb8b3c814f029c1954437800e007c3fa43b980ce0ee45c98b0b086e0fac2c54437803e001c03383b916162a821dcc01f000e10dc1f283b909130d9c34f4437800e007c1dc83670a6d0fd635186f10cfa078c356424d849a0812091c0cb024603b21f4c22110ed0ee6110809880cf0ee4033822b172615b40d743c98d6e0da43a842b9857224641948630877308ac00f89ff0442007c1b187d686ff09ec588432590060c6c40941df86962c620edc69706361a620ecc3570d6906ee36385770b4106be0d78bd50d0906be1b38bd882df1ca4452416d864a0c6c40740bd803e001c3f8408f81de023c0764099803e21b41f2886880cf001c00f846b0f2e0f944d64007800e0264634801f00ce05b405e8099091213e41bf83b882db007c05e800700ce02641dc81f106fe1ec422685a3087504a639784ed04f21ec41a282d705be1e6204cc5e1017a019c16287ec80cf02f400380670132080c0ae816d0c321284138843681f3092c0a0812881331784033c0bd101a019c003801f0e5e0d142564067817a07c40038411089a03e40ed809902c606bc6348066813302f40f880f90822001c00f809907e903e600380f918d2007c00387e701f302f40f88007082203e40b181d9094a2d9c0ef81bb0036019c1498271054903e605e81f10822001c00f8bc90133055c2568009868a0c041a2879b0131001e05e816f01f22ea400383e9078e07c429d844d0b46122421d400781f205bc05e800304de007c00385e1040605742ec400787920f1c03181f1000e11342d181570a7e00240ed44a983e2058c0ec8adb035903e6254816f01f21cb2240c23b01ea01e207cc0bd101a12a2004c017001213ec56180f901ee1e4411e8119090112a600f846b17a20d9415d448183aa043220ac2a905560a4c14443b985b60fa21bfc1f108220ee40ec416f817a05bc406837e87eb2b740d6437f86fe1d921dccaa302c60ee21bfc16f009602f400f848108d60df64418bd0835f2b740d741db83e210440ef81db02ae1eea0b7c619003e02f41be816f05d903e611d80f900f10df6474834b0bae23720b7c41502de15f208bc5a90d4d03060608083099102f605e811709b602f463583f4822f19b405e84a9022e1d7c19684b5067a15c40bf837f06f91c960f98049031519b643080bd895212245ad80bc8c5b303c46b835b1241177e3168868817b045c05e85df0a1a22aa2efc859169e12a205ec117095219b405e880102fe22aa0a1c1431189092612488d88317062c0d943e9803e0fa2254c4a918d612a42068b1d0bbd0dc60b083b7002e14ca1b7c37106de258a32bc5310939177e469878f095105ce5678172895312a42ef811718d21fb22efc5df07eb045c455433b86760fd22efc4a9003e23842ef804b10aa195c286883a8caf103c1378657059d177e08b84a90a1a177a307c72511f623d2254c4a90c1e2c2c08b886709222274254460f822e219c24884a9164610345bb87f305ce183c3b2489d964610340fa8b768c1f0d2c60081f48953219c08b88e1113a12a42c2860e895315c44778547158a12a2477c0ab0a3e081a46ec46b11b9227608b8867005a2272470c1170fd923165ed86c48d8f15dc36348678cda31ac08b88670c1a19b43f680eb1157007c110823116dd183630687b68fdb007c3f64427881e13b413c84270f61219e336886198d6200600f811707d311ac1f447ed935a0f6c2f7c22104561f6a1f4c897003e0f6c1f48800822f045c2f78c690bde045c00f87e789b612b22f7c5ef081a2c7464c85ee8e2f1f9c3f642418afe))))) (q (q (q (ReplayFast.packedGroup 6 0x2442b443e98b4a0d8c32443b180aa128a037c06f03150cbe1f287f48123080c0ac80f10406024429142fd94ae297c0e689f081230ec4101816306860cbc04885330356113408f842508d103e651a825514cd0246102820302c60cbc1a183b105fa0fa424b8049053a051c54c834701220e0407c85350a2d0fa619783e887630ec429bc2030a470564102879b0dc50ec6101816b02c605641a1832f0926081417e853300920a740a3852308ea1b8c08f83b108d1148e2498523040a0d1c048838101f214d424982088a6b114c2344533865e08141f4c2fd0686080c0ac83e90dc5148e07980550dc10fa61f482a4818b038c06242418482091432245218b3e0d7431c40df81be284406a89e281bf035c06f89c88a370d8c473451780aa30d227ec35d11e113b651280d31419132e50780d3144d036e26580db01a62722265c9fb01aa273a264c653044217da260c27507e70fcc23a406f80de07e207dc0fb192505e63b78179047512ee10f86a4887b288421e8a26895b28540698a2a8907188c1b2861286830d0449e436d8842269208ac23b019a0454076432986da0ca2229c54f07ad068e0e981a2885b070c0d1416f8bfe0dcc1064143828605bc0dd81e50d7d0a5e03c829705511046260836706b216721fbc2b50a090f561e8854f009206ca153c1b307aa0a9a1fac93b06b2260a1f8c6ef06ce25121b7c63b166a19521b6c3f106da0f644aa876a86db0dbc4c7836d12d90fc61f883d910c50fc61b789a887df253c1ac899687d30a4c23443c395b208121decb290c110ee61c38a9681c327ac06d854501c228c21d8c26507ee0f5a1d5ca3101a6286219fc387067d0df634687ce86e718cc31f83730cc10cfe1c08a96802b0ad400a420b89360ffa0d1c2cd07fd01b6036820f04162842036cb3714810106020806c832f065c19f819906f9065e0d1819711a2294c1f78a4a86fb15944ec433f93d2277c1f789ee86530ca419f40bb923602ec437435586ce0d6436b434186ce1b9a19fc96513620dcc2e9432992b617ac2e94323840608140178ab28623249c1ae86ca860f1d1425d42eb8c361ae216cc36106b60da436842998baa0d6c2ed42878d9e0d7449541cb85320da40e5426984d20da41ad867884d319d41ae8792846f08dc34383590d0908de1b38c2a83ff1a4c1b3880a83fb19ac1ac866882e722fc1ac88b2824b2044490835d0d8902f61ae835b0d690156110812504d200ae110812503fe0a1c16c8125044208dc0fe88a303fe04e4003889302e602f405182d710d600ac0888785002221d402a8b17109e0c6c44f824308de2e3c289889b0956019c5b0872085b30494110885d06b62202143c9fd045e1e843904237824a088411b885d03fe31e45744237844204941b0888a82e727f4092c221046e122409282eb08260b6413d81ff0f860dfc5d48287020a2adc00c817307790bae110823705e90aee128843e846f0b642b6812483df2b2c11b412585b208840ff812503de177c16c812503fe0aec11081ef091200ae19b80a305d600ac008855c85d70b5c17a42bb83fe088416c812503de12240ff822105b204940f785df024a0b640ff800705d507be05580bd109a07ba05ec4c9107a02f2092c22103fe11ac09282bb06f90bd62658710857711ac565883f06d213b415d412585b208840ff846b05ea2f441b38125107d0bd623587e7107e0d7443942eb8272028c2e4810b02a20334425863a85cb1a741ae887c85b30b6411081ff05ca039c12442e585b208840ff846b0eb21be41b18c79107d0b661108c5b18c1086e1758442823b086c1b2835f11f1039e055884c80570cdc09c80a30b1a0444085802301ce0474103802b00d22b0c19f42d782720c4205ec341015604e4088810b017a008c16c42ad92e60d7436d42998d060d6c343416d82da1fec18f87fe85130b7c151412588d60e4409c834b009603b406581250a49096e0908ae2817b0c1c05e815d040d08de09c80a506822ac2119c0030a6a0f1a028c35900a1086e46d8361126107fe11084fd0442114c11084ad18d2079c118835d0be507be3b3869506b61a6a0f3c46b0462096a0ecc1d90d65078e1a086e482270dec2c3404f8822013a028c11300a10076160801c806b0b9401a41d18a66080a0e5c35d0fd5060e0c1831b065218120c1c603064622b2075c26f05ad017620b805d03dd022e0e581dc80cf2034585846501d6019c04585850922012c1a5835518020a4c2c78289081e12fc2388520811703ac0458acf0cc9022e0758c69011503c605e8b1281d7019c078818303a22c5c23180eb03c60ec442b41e3950e0d94110885a83a3060c03380f10922001c231845d043618942bd80eb083610b40f381d109060dac29c86dc83a3001c075846f0a2605ec1e181d110a6228c2a4878883a3001c07583c308de144c0bd84b3095608dc0f1823304ce0bd454c82e300aa0ab40e883f1075607fc466421b8922001c075846f0a3612dc10d884315a6106c291844d06d6079c609839e81d711ac075418381e2019c231845d030508de00383c30ac2087c32e418398d2124419e85710732151c57c40f1877231a404c406788ca14ec033800705322b1c29b83e908de144c27084b30306001c44a851706ce0fd405185c9027205440858b5101e2227c11b88ca87d30fa428b42998532) (ReplayFast.packedGroup 6 0x3041548069009201bc18a837706f601e2037c76f07860432034c1d70046062a02bc22105e9007602b880d023e115c0148c6910aa0074060847c803b00a402b885500d60814101816916162b3c4068c6908ae118c037801d078a0a4c5c5815107ae051c272834700d2036c152849704ce020200ec06f00ae080c0b48b0b00522b3c4068855040a01ac22b8463079e0d1c21984f107820304034823b003a03d4024854e818309bc05ac40907e50076080823b0472036c08380b5092e0072034cac3049e01a45ce406f80522b3c634845708c614cc42a820302a22c2c149806f07ae0f140a382a504ce08c424b808188de144c27083b30c5901be02b8029047e08ec07a885505262b3c634845708c614cc10181511616153c02482a504ce08c424b846f0a2610bc264405780522154149806b08ae00a4037802b0342080c406814b040a02c42318b0b159e038c125805701020f5c28b814701bd0206040841b0f8a094c0608147052d03060d0824b01f614d41c5819480af2034014820300de0204231806b08ae2b3c1028b0b01c602c401581a10296096412583c10716063c060814707ae106c07d805702560e541f781150f0e0df410641158342016423c852f096e20aa07dc65b0c0e194c330856b0b9d015e2658057095903060d983d10a2e036c1cb83eb041102060d283d70f8a07e2037c29304b200a410280b108c620341018b0b159e038c0ac824b00d6115c1e0838b031e01bc0a381ab07ae106c21984f103860fdc011810d07aa048404080c10f2a087c106822106e50206011824b062e097c04080fb02dd020612584cb095a045402bc4ed05ba015c26284c309ae13341f68081087a034c5054115860e0f9408a406f80522034035806f026604ec229854f054a2ab4130840280df115c2318029040a02c45678b0b101a080c071806f155a0f44287840281f706d4125849705fa2b4c2e8406f84960f0408081b303a60a941fb84bd00dd0306125813680df098403781b5003a125c241401d93ca29cc5378a79003a27c2037c24b008201bc06d4091856a0f1a035c02900d631a442a880d004202441e288d2812300a4035880d004203ec048840516490246014806b101a00841028c69022e01c4048823b090203040838b6911a5045e22b80fb80d600a4406802110aa080c07d8123080a1c941c180f5047a1f4457a822481f700a4035849303c20e4a060c23907f211d2048cbaf087101ae01488550122030408b84a9018200a4048811718d21edc00680170032092c0e480fb03b62f9401c845900d20d3c22b80c9040601ac5418a5913e6285c10781cd04c229d41608a7a80d7160403584230239083e1258a8314d629644f98a1704c60d940e6c219039a29840d581a513ce291406a820f0bd9098e3bf82cb043e182a0edc0290122030408b853a81f700a404880c1022e00ac63481a117ca03ea08bc019080a0ffc40681c28183024411283c50052098c63480c1061203f41258a83022e0ca41c08a80822f0f140158459065d03060148c69012208941e28263061200a46348541012208941e2802b0342098c00c808b01fa116406082e3022e192c374831d0516080c0a881db07460f2c59883ae863b31a41e2802b034203f422c86e9002e0c740edc3290702076c52d431d88b2030454d8a8f069e06d40648a1b01a60c3c51b8a9d08da165a184c30906be21ec271836d09f50c262128b7b16fd022e0b1808a84c70894048802904de0a4c132845704c50b8e18e8acf03690a9e49c893f084224ea131c26118d20f5c2318203159e0d440a381a5054d097e2a0836506b222a412188f2812300a418482630122215412f854705c61582048c02910aa00a4184826305ce00641e98c690a9215940488457087515963148163172d158614984348a930c2417382930871098e13188548a8f17ec2a2c85506571ba41fb430986121514014832b04491516014826510a90c261128309182a00a41128855056a14ee015832f98d21002184c02910aa0ad45c34225872600a2038c07108710456112864281f71604122877e818316ac2bc409180561ea2037c64b065e0682014c09100de203408a80c1049a0c2412f8205002e0b4401480fa86130304048824d061209bc150442592a22ccc4a6430986120d2c048441584421222184c091051f2b1c2b44115818201bc048880d0b1e005408f40c1812201bc29d80c10696012c1268017022a03ea060c24d002e030407d4123884a047a08cc1eb0611030614880c0822b045408c812280df2034037424184c60a3c3c1406f961609040378b170122163c0378ac70482105419dc34b067605fa20ac09100de2b1c2c783b180960d2c20a4241812201bc1208505158e15bc02a835586aa24a41ae86cc84832c2c0488ac70762090465681428763024422b8ac7076115062bf8243048a21121d8c85710bd01be04883b10096115c1a78459007201bc06580770f3d14e60c681b0876314e41d8853b01221416101816902b20054282453b8a721ac2282c1c30a0914e65638090892f0cbc2644091892e15bc04885390dba188c1b385a480f7197c32c807b0ca514e6048821f091114d610f879481c7038c064419594fa29745208a77032a29b2299c795048a04f2291c055086a021c53f80d7142d145e32d86070cbe173c59d8660892f)) (q (ReplayFast.packedGroup 6 0xec0158041007600ac02b846b00ca2c5c18b82fb159e163c0258b110b221e7c1378077011e2ae2032c03b0056103c58e802b007601a4207801500ae007c235835100f211843068065040a026c098826f02e20a82034c03b02fe22f2032c0650d92156c2af8a9880a7081404f84d104e204c2015c02b00a60c5c29b405380ae0054029802b18d2007c1018151022a0f22029cac7005500d61b58c068057015c23380dd0406054400a8057003e00ec0148acf00561244028846b062e07ec01a818305c204f41f083990486108c0dc836b08810146316803188de144c270863b166a24141b28940805711ac17d860f0c760472014c0310076015c00f80150406054406e86b1092218340158317005100c610186b102d201a401d402b8206049200ac20302b200ac10280d300ae119c2358053007600ac0188b17040a00541018057003e0d4417d833f01c2051c03e824700e602241d5403180ae119c015803b0062010663484268063014c01580150076015c00f846b162e0d4417d8545064605041c08051077100ae101803b00ae0104233803118d200ac102806b176901f6049823a80d70564371806b00fa06cc17f829d04ca0fec226407d8356101403e82a505be0ff2015c057006231a4101815900a600ec202801f0056160c102806b05fe0c5c5f98080805700ec018805700a6080c2338159080a06ac0e9820507fe01ac223802a8063015c1018467002a00ec202846b0062160c469403182b210140d580b515e600c41fe8b1d085219c205ac1ab080a0aac58e83508083005410180530076101402b801f034a051c05a8c69163a05042338211070203e40208386816b080c0a381a500ae005401d8405003e11ac05a84670b060d4417d854b14c6094412a8a7d146211b441940b580ae119c01d820302b2035c0a381a5002a11ac202858306a20aaa00ac0b5040605a401d8405049a005457a40b5958e00ec59484910169035e57980310c5102062378511154a155c61d824308f101b6195801a80a70c0c01dc20302b2014c102806b00a600ec18b82fe80a7015c2328057007603740298467195a0202029c06d159e014c101820502b20322029c05708ce00ec06e8acf0ad20c5c101815100a6163c5678327049a01941378201054103560ac8202816b2b3c358406d8076015c101815108c201b4233808188d604f41f081fb0572046401a406d80ae00ec101816908c20544567824d08ce01b400a83c500e2019424f406d8102049403680d7023206ea040cc29063623941ad895e80a715640408243028500ee02b846500ae00ec634801f00a6080c102815102b203245da80d3036e11bc28984ab0d762a7c13440538076015c101815901ba035400f815100a631a408a80b481ab0544634801f158e08142378511154a146424c851309c204241d98b350dc60cac35d826901aa0baa084c6a90d56045c3284101867a2c1c3838028816b08c429040a798720eba029cac70077015c2328057014e080c0ac815102021764230801f0076014c237851909320fd40848c9102360a9a01dc01f08de144c28c8499016a0fd4316810900760f1205ac4e107662cd413380b501f5046e1ac8614822f0e942108c910f150456237851309c208c41b7410180ae029c1018151159e007c0808545003e040c0b9810908de144c25583f503d6073c32741098f4e0d643dc410388de18ec28984e1166a26241ac8940820303ec19c862c81f7248c1ac836511d5029e05380f384621042053c057014e08141018151003e2ed40db846f0a2612ac0368a9f01ad029e02b846501ba015c00f855901ae02040538243171e06ec282898906ba1baa071c42119210376230805681030a1c1b3808081af0c441b383590da901b606b836706ba1e8a02bc01700da015406e80c518d2015a06fc289059d037603680d1882a16140f3835d0d8501b602a846b00da03740688545107503766348ac70131036e13c830481af19dc1ac867881ab0b1c22140c588122bfa036c01701a2280c5678c69040621540ac80c508be0bec1a888d3049203cc1e2843108fe063403640d38dc6102426040d1851e0262065c491067a00a2064cc41011a1c3205dc363111d02360e2859a8117000c13388d48107018c13782ee81030d6436c407984fa1b02037c2390b36093a035c2710dc501a61d8833a80570a9416f829b05ce006431487f28053046c09f83a0803b1884065401780d6005c58b801700d615bc0148c690e0a00ac23e401780d600742b7801708d10126634847c802f005c014806b040a2b3c0bc8b8b10aa0cd414883150eb6020c154804900f101461d580d701ba280200bc02910aa01ac01484f9003201a40288891039200a4015806b0ade0684125801d086a021c4fb80170102145c06480d1142d01460148069005601ac2b781a118d20064125801d014602041a3805105b6022c241802b010e10d450b852300de034c14f8a2d150629ec535810912020b244f94051805615bc0d0824b010e10d41a38a17071604040e485170a4601bc05d80d3053a28b453d8a7102060e5416e8a1d150202341878050810300a4034802b00d615bc0d0824b003a10d40438019066a203453f81c90a2e148c06e83c3145901be50b80d513cd01a6035856f003a11a401488550052080c0b48acf101a007403583350522) (q (ReplayFast.packedGroup 6 0xcc04e818102ae1ef423082bf0b8e108c022405f800600fc235844f107a1842001c465007e000c05a835f06f1000e01f811d08d613a400181f10e62007c08e846f0a3213bc1d1846b09d2029c0a881ad02fa2fcc1e64003807e02d4398801f08de144c27083a308d613a42f28573075a0544133805f00060d8c227405f80be038201fc46508ce04ec01f812502720d2c09e8063097e043458a83c70916096a09ec46b01260d9426d86f6827700fc09281378696012c033c06716290496092803f026e04ea024c04915f504ee235809306d2198a092c125007e04de41e8130824b03840ab8009024900fe233803e815f136c2e5403f807e04dc00f80af01ad00fe01f813789b6048c2e54109845e1cf204cc09b046500c623582fb013211bc2888aa50a26138407d836500622cd40848915125e111445a413387ee09d415a81d505a9022e23583790bca1cc4062836508de18ac28984e1011502be057846f0a26138411581330941032e2758527019504ce5cc8004822b08ac08a4131845608da01fc22b007d049600a80ba815f08ac0b6405f89b60054235862b06c202d2022c2ff029e099c0db84f68067017c0b28045050202bc019409d813a0bfa091c279068a0bfa08ec22b18fd018602581e280b7102416983fd00b6000200dc061023a006a08fcbfd1839047607b809502150466149824080370f145a181c100350186050806081a3088408780d1044208ac08c411b83260e12037c1bf00dd0466340835d0fa9045e1ab874a822b201c18d8814821f0b941b183570d3504262058515037e112a081c2210e2904061158c2e811308c404440fb846208bc2d740f984622282070c2030191036e1d184b909ba064459a40cb97020c2c0cd40c785b2076205ec3570179024e33d87aa812302442328093077502d61158c80812709fc1dd80930406035a049c203012609cc14180db062e031c10180910272038406580b481c3012c20c85430361034e1b283788197164c30f40938406036c0708091018e1184049834b01a60dac2378511154a032a070c8d3018e080c235850d01a90376115880281b711ac06a40d784561c5a06ac37906ca18aa069c13909aa0e72065c15501f62e0418340c78aea031a064c22b0395031e10180ba818b08ac18c40c186ce113a05dc22b035d02d637b831b0bd102ce1838155171e03ea04fc2310b7a169c2dd85bf0ec216b204cc46b002e00543804093855e001a048c2af00a90236117858a811308bc2dc4081914e1bfa00bc461002d0096012857080f306e452a402b802a0dd200bc017159e00aa013c027033d005e03c86e1045e005402e8079002e0ccc04c407980f2005c196835480f3005400b832d00f101ce3a6835b0e650066078801900e5015e02b836909f901e602e82230911005e22e801680d301a42d940738406057446f400d801a1422024c2df0541005e00b8073009101de0b08656802f08140558015099e02ac00b4073802a0814015848b069612fc012807280db08bc5be406b8e660da43394069863616c202ec1fd06ba0d9c39a4053804a0e82024c665094501063a083650e6500ee3ab83630ce500b625382ac805700542678017898e005600b84650029005e00a845d002d0056015845b002900ae034801580562c2c4068049002a00b463488550182004401d402d8056080c0ac8205101a032400a820302b2081402480d306a900ae0208049005a0054015880d040a2c2c10180ad013605440ac806d00a62c5c2004053810e014c4e388cf0f9a26ec4e182430ad5014e043805d00a601ac03b89c1137a090c27940778ae6137c2738aa5095e0e9454f87ce80d7021c02e80530c82090c3e581e5037226f2029c8c70f1a01dc1ec8a43192100ae406802b00922d3c02080151616080c0a8805280bb230c4db87c900ba26e2029c05307de0d644c688c10f7e264c02ec1eb074d014e45b8081128900ae0168049018a15140b1856300550106634802d80a6010402e880d002a0124035802d0945014e4068079008300541aa8053002a0d54020820302b202ac02e8015011211cc08086e0811303c457e404180d6203400a820702a205ac044804080d7005403583550092203404f80b301aa01b2035c06b0113036c0244079884e0122020c07907e202041b386e70dea19fc02082e90de502063d6893d129e252c0f583d9061901e63578367116d01de46388c30ae6233a02ec01500ba0d52039c0670731017602e80e7009101ae00a835480bb118400a805d07d212ec10f80ba80bb00541aa883d0093017400b845b0091019e158879e8093019c00a804880bb0174634806680d3115400b406780ce005c22d8069002a019c00b845b040605640324069802a217a033c05d08aa080c0ac801500cb03c461a405d88aa005423e40578d7a0d6c36b405181960cf42a540418dde0f64373403b927a0d644c24015901a0052015c05d00c607740de802b0122031a015c10f022100a60258538802b2c2c01d801500ce10142158465002d0056014805700560814101801502b200ec064820302b2023423081a9004212441cf83770a7a0ef2014c0150056080c0ac8205007600a42078485019100a6015801504060564102802918d20322014c01500ae00ac10181510076007c2358029159e06a40108491086e0142015c05708ce) (ReplayFast.packedGroup 6 0x1eb448d8945116e252c5f784f50ec1009e22d8003189900961158a4e801708bc317400586c20d7c1b1845b00061b9c49e8903045231e4329400381ba0014567845b0006038c0558354800b1194233803b08b6037400b800500060ea40128c6904060544005802706a6038458b8040804f00fc58b804102360d94116862280170ea400280dd004a080c0a882050076116c00b80030e0a03c41a980710016102c0ae81a7004e1f4c01582cc804f102c0d1819f1602276c0268ae480171c14056801715de07dc005819f08e6276c30e851c804b00ec22d800500060ea40718027005e0d4c07080e706ce1d040128050805f116c00180dd002e0014017820302a200dc01fc0f1010e01c417c80f8805f116c00180dd002e00141d4803f040602dc01788e3004a2bbc24d8b1700d603e40cf877d03ea0adc0cb403f810207dc06f40278076116c0028003075200fc1a98405004d00fe01d805308162c7406e820302ba00140c481510076116c00b8003075203c4038803f0646084c11f822d00f5014e071803b01ba116c00b800500060ea410180b702a21c14078805300e31db405f876280a71c140fb802f15de005c005819f08e60cf4029402787520d4c07080e701820d9c3a0400b83ee002c0bb8189004d002e00581490416067c038851c823708b430940e187ba038201dc45b0006037401d8acf158e128a07cc22d0cb5038611686588077116c06e8005000600ec63480e1045a154201dc45b000a000c01d822d07d103c63b4822d0cbd038e10280dc81bf10d40438a6881bb116c06f80e301ba000c078882309160cc41ae869081e3037407180df09160cc407c40df81c6037422d8005000603c408d80df021a024c3da8bfa81bf1c4c28682f307522aec0ba80df0ef5046e22d800301e21a441ae882281e3038c06e845b000a000c07c80f10235046608c847a8237045423d8359180503c6078847b021a04661b28092821b0d2c09c841700c60b4c0868b1500260acc0908467071103c663c80f0822b31e401840f98006001422d8bb306ba300a079c3690125038e001845b01ba038c4178c3706c21fdc63c800c81e3024c1ad8c0281cf19cc1ee86ee81c7116c0028b750006038c002845b16ea039c06e836118f2024a073c45b000a000c5ba83631765038e1af847a81c31d5c1af874081bf054c0fb8a3881bb116c00284e881b7036c39b83590e8d036e1ab835f0e69032e1f3842101b6140421f819d023502fe05f8b34818f26cc1af8952817b102408c82b504c9001622d8003002a001405e808b81160d645fc40c1892215c423884b4817b02f4002801500062fe41ad883d0c5502f60018015000a029e381835717f1022e12e862280b31544114882f001b0d7c404400588c2029c22d800308ca030c0bf8005001a04dc1b384d2801b001400680a708ca030c001817f08b60d644c6838d04ce01641aa808b132d001600680a708ca030c0bf845b0006254c4a2894f0a5a02fc05e8004817f137c2708aa509fe027205ec267071902be2588c90814f116c053409d88420272053c00d0006100204ec2bb1499017e05f8134801b0034004c04b014e0022006c09d015e025c233805f0096003202fc46700bd02be04e800308b61ed402b40a782ae214204ec09d068a193202ec2d900b9027622d800318a1003613c800c810b02742ca405d818e02f428d4003800601740428015046208bc07c809d86ba16d2042c00300ba00546348231045e1bb202ec00300ba0de4115823106b2176a02ec22b000608c402e8b1304f20a6202ec003016a08ac118804986ae176a001c46700050066418835f1015000e001822f00322b3c01ac01500b9006600180e70031000e02480030dee08ac11783590e1100361a580df054611cc22882df097e0e64168800d0109000e0248003013a122c1988130800708ac232804b00920064001801f013a0d2c0bf8035022a0c9440b83a3014e138446a826705ee037c3b98473029a140a053c42109fe032c6488774806b000c1a5822b003e0ea423785130a3214442708499154a029c05785e306ce2d445b5826701be11cc228839903fe00d424a40af8696102406f8267000a0d6440e40a784560374555877301c618f204ec049013324cc1158c1c80bf012c0c2834b0bae1fba024c123003300640248acf00bd012600c80488117001426f8aa50ee20412024c6170456308200ccac70032000c01880c880872de42f140318272029422481e280332b1c05740038006010c101815d040a00bc04c8031003203ca021c0310006005407d80030062006400a8231045e0d942d840318062000c021846701160d2c13784650091022e0018acf0032017e00a808c803300c400c8002807f05740784031807e000c00a805f082e03ec0188c690139017e001820302ba081402f8c69013600c4017823280bf022c001803f0406054400f805f014e119c0a0846b05f60d4431d812d1461029e2358017002a11945548129092502761b480f88117000c101815d040a00bc0458c69013608cc018c003007e007c101846702a2005423280308117000c101805f0ad2057409988de80bf00fc0018015008b03e41b480fa807f000c019c205015622f2001c46708ca00fc001846b09d2007c14a803306f2022c0604033807e1cc402f8003067a11ac01f84e9003e)))) (q (q (ReplayFast.packedGroup 6 0x56c0158256810301b422d882e80fb0124001821f0fad01ee0368457105d0086036882f08ae008203bc245015d00860398077105200dc41685e30ef2107403380210d1101de036882f10f20102039c06d105e01c601c834f004d01b6235806b80061be2012c02500061c6c10a870a804b000c10e82270fad0026004802480cf000c424806b0fca01b4033406b802a000c035406d802a1f9410a884880d7212410e872680d312344204067842e1c9a024c0670ade0122033c0510bcd012602485dc80cb16bc1ad85b480c3000c0974045882e0112006c00300190166051851f0b91009e013800318b2016402980270a0d01660298027002a016410e85b680b3087c029c0270006014c02c8c590fae08b400a871a80bf21e400c4059804e000c0878027008231a41ab80030faa08a4029c01900a60d0c00184550c02014c22c85f1004e17d401c84570bfa17e417f8c9f04ce149c27088d510f217da029c027008101462358018804f15bc00cc027003101362858090802f115400b404580c61552021c00317a2005403640418082000c10a82488083047c00a80db00060874124403f8006225a013c015004d00f60018bd08077000c4d64037905a0f644134031905a07ac3bc402f80060bb2016c0030721005e00b8390804f000c3fc401f8006034200cc0030f8100364428357111e0d641ae886f0d4a00340f785fe801b033c63487c0801307b40f485cc8007119c001400588aa005a001c465000a000c5678203040a026c0068077001100360068005002a000c5678c690012074400c822f046201a200cc203159e00240b082db002a0814230801f18d211bc289851902f6126400c80fb004e08bc1b281090e7e1bec01e873a804f2b3c6348205002a080c230800905b6058400f846f0a2605ec00c8ad5004e01f411f80b2804f080c203816105b610b200cc01504ee104c07580bd020e08bc620809e801b00140018acf0406081404d800900ee001400a8003159e080c102809b08b6118400481d105b6058407e808103ee00342988805086a021c00a845b031201cc0cc8a3e801b02040fb83b7080e037a001c0050006009c00a808d000a000c013800d002a02ac0224003800a000c22d802700320584032885e804f2e4c00140258b7e07ac2d3401984060012006c2050009000e002845b001200540018205015600341178005040a02ac0018340801b23243374009802a000c22d80890eba08b432940058012116c002800300320d24004845b004a024c001801904fe0d9400640258012116c0018019000a09ec1a440198dbe0efa006c6f708f5002600282c50006116c0048025003200341b28646801b000c22d802506ca240a004c00d00120012012c9591279006600680050006116c012838d04f211840868341003218da012c00d08b6000c0168c79004a009c001800d08b600b40128c79117500b6001802c804b2a344d0400d800a00340b3845b004a02444854025800a09b4006c00308b602a2005c48715510016233800b000a000c36f800d004a19ec01787b30e1d00be00580c9004b002c002800317261b7a002c00d000a00941a5804b02fe061402f81f3052d009600680050696012c0178025027210645d5815a804b002c002802f004a15b405d402f804a0034002800b0006191c017806106ca2562017c00b00060402012c00d009600141a5800b00060dfc313868b071a09e4012895908ca18dc18d82f10b12025c09c8105107203b41b584210171009613c801986ce2562006c00b000a0034001854d08d615b439c80d4801b002c00280030a9a00640068491081a160c19a812716ed0036005846b000615342328731000a1794006862b0ada034a006c00b08d6171c00f800d08de144455285190932027200cc00b08d6000c2a68005004a18ac00c840d0182034a00cc00b08d6171c00f80050006153400c846f0a222a9428c84990bca119404e8730804b002c0018b930a9900662b680c4801b002c001854d000a0c5c142800d0189002e017800b000a009422d80190062046200ccb93003100960058024805f0064005845b172603cc5e6402588b613a200cc00b0006116c1df400d866a1d0a005c0050016116c012801906420032015c12b011d009622d808b0033002c2b6800480170014001800b08b220dc0618bb08017000c002800b003220dc5d8804b08ca000c5d8834b00cd00662b7800480170014001856f00161b9a006cb9310bd002e1ae8984800b000c00280190dbe002c635878f01ad002e002801908b62dd401288350032001422d8b7509d2000c36f84670bd20c7c00f846f0a321264005800d0436024a00cc00508b6000c1df8b7509d21b841af87b308f500361a28284800b00140068019016a0ed404c401988c20062013c35f12b1006600680190056009c24e401988ce003422d802b005e171c1da8018805f00ac002800d08ca007c1af8361004e20140218c670ff631143f4402b84560012013c27b04fe1c5a006c005000625ea002c45b000600144d0802f0e05001622d8003000a20dc00680a6800b009c22d8005005600be1da84008057127413f8058804f119c013400d876a0032013c46108ca009c01783b508b600dc0158021094500de013802f076a116c402827b0f5100be013845b06c218ac62280588057021c1af80c7129e) (ReplayFast.packedGroup 5 0x116006821f008900d626c8024806300c40128007198200c403a8024806300ec0364013891e039403184170026207a012c00d000600c40128015179d00c60428024800f001c018856f0049001e0188087006a001a045c21500f500d61b18034810f000c0874035800600c434382150d3500c60068035010e2db400680150061021600a8084810f0054043808481130054039c00d00e5021e0018015001a2f3a042c00d0e99020664b841f007101f600686fc80f70034384407982720cdc1cd4077959e0062029c00d001d00f61ac803c80570f6401540398a561264135402f924a107c4934017802a00f2006c21d002e08bc006401780a6005c5638074802f089c0c780030076012401787e108ae0d3c00b87db00721f8c3ef80cb0fb221e403ac34d008100be0c7802e80e7000c38c407180061f52036c003196500160028455004901a60368069104901b600180150e9e0874443406980063252033c03b0091001e10a800680cb010400180d118d211ac035846b06ae009202fcc79003100ee10f80cf00a5009e01d8027106d013e10a8052808b012400a800a806300c4333835b0cd500c61ae83690e55002e01880098012021463480408013019c007804f0b72017c00483d900d10026033806d00be019402785b9010a123c1c785ad0b7a011457f800b038e061c2d3800900f10116033800f00da017c032804f0b720214247838f0b5a16f42e18adf008a090c2b585a680db01942048ba700bd01a622b85ba80cf017c60a806480bf01442e0404f803215bc02f8040801f003c08b8754806f000c41f40178006005a018c00308ed00a60018102804f000c545402580061f1a010c3d90585003e01085bf043e003a010c34d0ed2000c550400f80061c8a003c06b0f4a000c0188021004a009c41783df000e0f8c416800f03e21c2a013c029006100960128031009e019c417845910310096018804f0fae00944188b2f0a4e05ec033882f00d200dc013406980ce20bc010807502be159c2f18069105a32140db853104da08f407b8c3080cf00841ef800707c60f6c41681bf00da1c2a027c8310fae00c40108067009e01fc29384b3046a08740db870b005220bc1ef83db105a01b63ee882680531f5c10e870b07820084013803702be059c014403789b200da027c8310042106c210882d004a013c37c403180d60104018883100e220b400187d701b2149c29484e109ba21e41a18827074623540cd82670f3900c622a806a8057108403b402180fa01b4417802108aa20c2010c06d105e0d3c039882d006201ec41480210ef2108404087d701b2091403b852f004a00dc25b804b080e)) (q (ReplayFast.packedGroup 4 0x1942358019022a010c000800f86ca0022000c46b0032000c09c834b00aa00041d4800f005a1494025801d01da023c089831301fe2b9402d828d054500062358019003e0194002846b005a0d2c000400588d6000c03b80d08003000c00281390222042c07480ef01ea033402380230022006c0008078800b0014052803c804b0d64002401d8272012c00e8104804300fc00a802680272db4009883d00c9004e02f883d0dc1003e00a806501a2014416b8058801311ac03080150051001e0278048800b001400a8007001a01cc10f8acf0011001601880670062001440d802510f21ff45fe834d004900160028089000a00c40384005804a00140348031006a004c00780211041003e0068025000a00bc01a801500d2003c01584570e9100be009801500f900863bb802b005d004e01280070026018c20b8ba70aa60102009c013002a00c401a8821004a001403487eb0072178c64b8527004200ba01cc013002a00c4012814518f900be22b881c8027004c01a8052802700c400980450115004e0178025000e010424780e500260014034872b010223b2017c035004a00140348031057a0d940368075008a010439a848f01ca00bc01c4075806201ea022cac7008901b60128007104201b41834039807201fa036c0b106860c0201ac031006a) (q (ReplayFast.packedGroup 3 0x5c00d40038076001a000c0010026000c0048bc1000900260028367177500160068005002a00241b3800e800b00441b380048037003400240018002015a008c0010ce5003e00088088013000434840058e8200060018055000211ac0108005108e00241b4800f044200da007c00300aa00042358021009a101c1b8846b0032000c000802100aa101c016884702b6002404a84a506c201aa000c46b0002000c00c806500aa03441a580e50916003c03780a30ab9003e001800101a20194235801902720d2c016804b03be023c0f180a10086003c041853f0272077403184170a4a020c1698233156e0fec44c4001803e) (ReplayFast.packedGroup 1 0xc000834d00823304009805c8007000c0028015001a00ec019800a800b15bc000c001000a136c00c4005804a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18195 : (runProg 6 (evenMask 217) (s18195,get4 s18195 0) p18195).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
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
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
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
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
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
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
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
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h46 h54 h64 h69 h87 h89 h94 h96 h100 h104 h109 h116 h123
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u122 := (R u123 (R u121 Z2949 121) 123)
  have u125 := (R u123 (R u121 Z2954 121) 123)
  have u113 := (R u123 (R u121 Z2955 121) 123)
  have u105 := (R u123 (R u121 Z2956 121) 123)
  have u59 := (R u123 Z3018 123)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u30 := (R u62 (R u46 Z3193 46) 62)
  have good : Claims4 f s18195 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z5376,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z7200 u116 116),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,(R (R Z2770 u113 113) u125 125),Z4812⟩,⟨⟨(R u7 Z344 7),(R Z5484 u109 109),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u100 Z1753 100),Z7795,(R u100 Z1753 100),(R u100 Z1753 100)⟩,(R u123 Z3256 123),Z4937⟩,⟨⟨Z652,Z5740,Z652,Z652⟩,(R (R (R Z2185 u105 105) u110 110) u122 122),Z3828,Z5073⟩,⟨⟨Z945,(R Z5824 u109 109),Z945,Z945⟩,(R Z2448 u109 109),(R Z4646 u109 109),Z5212⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5394 u109 109),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u32 (R u28 Z1401 28) 32),Z7435,(R u32 (R u28 Z1401 28) 32),(R u32 (R u28 Z1401 28) 32)⟩,Z2830,Z4865⟩,⟨⟨Z477,Z5504,Z477,Z477⟩,(R (R (R u100 Z1865 100) u104 104) u116 116),Z3443,Z4962⟩,⟨⟨(R u71 Z746 71),(R Z5762 u109 109),(R u71 Z746 71),(R u71 Z746 71)⟩,Z2249,Z3875,Z5098⟩,⟨⟨(R u28 Z988 28),Z5841,(R u28 Z988 28),(R u28 Z988 28)⟩,(R (R Z2506 u104 104) u110 110),Z4746,Z5268⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5417,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u32 Z1554 32),Z7601,(R u32 Z1554 32),(R u32 Z1554 32)⟩,(R (R Z2902 u54 54) u64 64),(R Z4882 u109 109)⟩,⟨⟨Z526,(R Z5564 u109 109),Z526,Z526⟩,Z1928,Z3644,(R Z5013 u109 109)⟩,⟨⟨(R Z807 u96 96),Z5779,(R Z807 u96 96),(R Z807 u96 96)⟩,Z2281,Z4034,Z5155⟩,⟨⟨Z1067,Z5868,Z1067,Z1067⟩,Z2613,Z4766,(R Z5291 u109 109)⟩⟩,⟨⟨⟨Z291,Z5463,Z291,Z291⟩,⟨(R u65 Z1692 65),Z7704,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u123 (R u121 Z3057 121) 123),Z4903⟩,⟨⟨Z573,Z5716,Z573,Z573⟩,(R u71 Z2018 71),Z3776,Z5040⟩,⟨⟨Z899,Z5796,Z899,Z899⟩,(R u62 (R u46 Z2362 46) 62),Z4330,Z5184⟩,⟨⟨(R u7 Z1135 7),(R Z6837 u116 116),(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2673,Z4794,Z5325⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5380,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u28 Z1343 28),Z7224,(R u28 Z1343 28),(R u28 Z1343 28)⟩,(R u126 Z2806 126),Z4825⟩,⟨⟨(R u71 Z365 71),Z5488,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1763,Z7829,Z1763,Z1763⟩,(R u126 Z3292 126),Z4945⟩,⟨⟨Z689,Z5745,Z689,Z689⟩,Z2189,Z3833,(R Z5080 u109 109)⟩,⟨⟨(R Z966 u87 87),(R Z5828 u109 109),(R Z966 u87 87),(R Z966 u87 87)⟩,(R Z2453 u109 109),Z4686,Z5221⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5398,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u32 (R u28 Z1406 28) 32),Z7457,(R u32 (R u28 Z1406 28) 32),(R u32 (R u28 Z1406 28) 32)⟩,Z2854,Z4869⟩,⟨⟨Z481,(R Z5534 u109 109),Z481,Z481⟩,(R (R (R u100 Z1869 100) u104 104) u116 116),Z3527,(R Z4971 u109 109)⟩,⟨⟨Z754,(R Z5766 u109 109),Z754,Z754⟩,Z2258,Z3883,Z5138⟩,⟨⟨Z1002,Z5846,Z1002,Z1002⟩,Z2560,Z4752,Z5273⟩⟩,⟨⟨⟨(R u100 Z186 100),Z5424,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z1595,Z7615,Z1595,Z1595⟩,(R (R Z2925 u104 104) u116 116),Z4887⟩,⟨⟨Z543,Z5580,Z543,Z543⟩,Z1937,Z3665,Z5017⟩,⟨⟨(R u65 Z840 65),Z5783,(R u65 Z840 65),(R u65 Z840 65)⟩,(R u100 Z2285 100),Z4082,(R Z5167 u109 109)⟩,⟨⟨(R Z1074 u69 69),Z6755,(R Z1074 u69 69),(R Z1074 u69 69)⟩,Z2632,Z4775,Z5301⟩⟩,⟨⟨⟨(R Z296 u69 69),Z5467,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1729,(R Z7732 u116 116),Z1729,Z1729⟩,(R u123 Z3069 123),Z4911⟩,⟨⟨(R Z595 u92 92),(R Z5726 u109 109),(R Z595 u92 92),(R Z595 u92 92)⟩,(R u71 Z2023 71),Z3784,Z5046⟩,⟨⟨Z904,Z5806,Z904,Z904⟩,(R u62 (R u46 Z2368 46) 62),Z4354,Z5190⟩,⟨⟨(R u32 Z1193 32),(R Z6872 u116 116),(R u32 Z1193 32),(R u32 Z1193 32)⟩,Z2681,Z4798,Z5364⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5384,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u123 Z1387 123),Z7261,(R u123 Z1387 123),(R u123 Z1387 123)⟩,(R u126 Z2813 126),Z4854⟩,⟨⟨(R u65 Z418 65),Z5493,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u100 Z1793 100),Z7839,(R u100 Z1793 100),(R u100 Z1793 100)⟩,(R u126 Z3304 126),Z4950⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z5754,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,(R Z2212 u59 59),Z3858,Z5085⟩,⟨⟨(R u28 Z972 28),(R Z5832 u109 109),(R u28 Z972 28),(R u28 Z972 28)⟩,(R u46 Z2469 46),Z4722,Z5259⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5402,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u32 (R u28 Z1413 28) 32),(R Z7484 u116 116),(R u32 (R u28 Z1413 28) 32),(R u32 (R u28 Z1413 28) 32)⟩,Z2862,Z4873⟩,⟨⟨Z485,Z5544,Z485,Z485⟩,Z1898,Z3563,Z5002⟩,⟨⟨(R u32 Z777 32),Z5770,(R u32 Z777 32),(R u32 Z777 32)⟩,Z2271,Z3978,Z5143⟩,⟨⟨(R (R Z1020 u92 92) u116 116),Z5851,(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,(R (R Z2585 u54 54) u58 58),Z4758,(R Z5277 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5429,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u32 (R u28 Z1611 28) 32),Z7631,(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,(R (R Z2930 u104 104) u116 116),Z4891⟩,⟨⟨(R u28 Z549 28),Z5586,(R u28 Z549 28),(R u28 Z549 28)⟩,(R (R Z1972 u104 104) u110 110),Z3716,(R Z5029 u109 109)⟩,⟨⟨Z864,Z5787,Z864,Z864⟩,Z2291,Z4254,Z5172⟩,⟨⟨(R (R Z1102 u30 30) u54 54),Z6790,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,(R u123 Z2657 123),Z4783,Z5316⟩⟩,⟨⟨⟨(R u71 Z322 71),Z5472,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u100 Z1740 100),Z7781,(R u100 Z1740 100),(R u100 Z1740 100)⟩,(R (R (R Z3123 u92 92) u116 116) u122 122),Z4916⟩,⟨⟨Z599,(R Z5730 u109 109),Z599,Z599⟩,(R u57 Z2086 57),Z3799,Z5051⟩,⟨⟨Z910,Z5815,Z910,Z910⟩,Z2407,Z4562,Z5197⟩,⟨⟨Z1221,(R Z7007 u116 116),Z1221,Z1221⟩,(R (R Z2740 u54 54) u61 61),Z4804,Z5368⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z5390 u109 109),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u28 Z1397 28),(R Z7288 u116 116),(R u28 Z1397 28),(R u28 Z1397 28)⟩,Z2821,Z4861⟩,⟨⟨Z470,Z5498,Z470,Z470⟩,⟨(R u100 Z1799 100),Z7850,(R u100 Z1799 100),(R u100 Z1799 100)⟩,Z3335,Z4957⟩,⟨⟨(R u71 Z739 71),Z5758,(R u71 Z739 71),(R u71 Z739 71)⟩,Z2243,Z3862,(R Z5094 u109 109)⟩,⟨⟨(R u28 Z979 28),(R Z5836 u109 109),(R u28 Z979 28),(R u28 Z979 28)⟩,(R (R Z2501 u104 104) u110 110),Z4736,Z5263⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5407,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R (R Z1495 u89 89) u94 94) u125 125),(R Z7520 u116 116),(R (R (R Z1495 u89 89) u94 94) u125 125),(R (R (R Z1495 u89 89) u94 94) u125 125)⟩,(R Z2876 u87 87),(R Z4877 u109 109)⟩,⟨⟨Z493,Z5550,Z493,Z493⟩,(R (R Z1921 u69 69) u109 109),Z3620,Z5007⟩,⟨⟨Z797,Z5774,Z797,Z797⟩,(R u100 Z2276 100),Z4014,Z5151⟩,⟨⟨Z1032,Z5858,Z1032,Z1032⟩,(R (R (R Z2608 u113 113) u116 116) u122 122),Z4762,(R Z5286 u109 109)⟩⟩,⟨⟨⟨Z271,Z5457,Z271,Z271⟩,⟨Z1659,Z7659,Z1659,Z1659⟩,(R u123 (R u121 Z3047 121) 123),Z4896⟩,⟨⟨Z557,Z5712,Z557,Z557⟩,Z1977,Z3758,(R Z5035 u109 109)⟩,⟨⟨Z892,(R Z5792 u109 109),Z892,Z892⟩,(R u62 (R u46 Z2354 46) 62),Z4294,Z5178⟩,⟨⟨(R Z1124 u94 94),Z6812,(R Z1124 u94 94),(R Z1124 u94 94)⟩,Z2667,Z4790,Z5321⟩⟩,⟨⟨⟨(R (R u71 (R Z333 u69 69) 71) u87 87),Z5479,(R (R u71 (R Z333 u69 69) 71) u87 87),(R (R u71 (R Z333 u69 69) 71) u87 87)⟩,⟨(R u100 Z1749 100),(R (R Z7789 u104 104) u116 116),(R u100 Z1749 100),(R u100 Z1749 100)⟩,(R (R (R Z3233 u59 59) u61 61) u64 64),(R Z4929 u109 109)⟩,⟨⟨Z637,Z5734,Z637,Z637⟩,(R u46 Z2154 46),Z3806,Z5062⟩,⟨⟨Z915,(R Z5820 u109 109),Z915,Z915⟩,Z2433,Z4594,Z5201⟩,⟨⟨(R (R Z1232 u87 87) u96 96),Z7189,(R (R Z1232 u87 87) u96 96),(R (R Z1232 u87 87) u96 96)⟩,Z2749,Z4808,Z5372⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5377,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R (R (R Z1336 u89 89) u92 92) u94 94) u122 122),Z7201,(R (R (R (R Z1336 u89 89) u92 92) u94 94) u122 122),(R (R (R (R Z1336 u89 89) u92 92) u94 94) u122 122)⟩,(R (R Z2771 u113 113) u125 125),Z4816⟩,⟨⟨(R u71 Z361 71),(R Z5485 u109 109),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u100 Z1754 100),(R Z7796 u116 116),(R u100 Z1754 100),(R u100 Z1754 100)⟩,Z3257,Z4941⟩,⟨⟨Z679,Z5741,Z679,Z679⟩,(R (R Z2186 u105 105) u122 122),Z3829,Z5077⟩,⟨⟨Z947,(R Z5825 u109 109),Z947,Z947⟩,(R Z2450 u109 109),Z4654,Z5215⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5395 u109 109),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u28 Z1403 28),Z7440,(R u28 Z1403 28),(R u28 Z1403 28)⟩,Z2836,Z4866⟩,⟨⟨Z478,Z5505,Z478,Z478⟩,(R (R u100 Z1866 100) u104 104),Z3498,Z4963⟩,⟨⟨(R u71 Z748 71),(R Z5763 u109 109),(R u71 Z748 71),(R u71 Z748 71)⟩,Z2252,Z3880,Z5099⟩,⟨⟨(R u28 Z990 28),Z5842,(R u28 Z990 28),(R u28 Z990 28)⟩,(R u57 Z2509 57),Z4747,(R Z5269 u109 109)⟩⟩,⟨⟨⟨(R Z164 u36 36),Z5420,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u32 Z1557 32),Z7602,(R u32 Z1557 32),(R u32 Z1557 32)⟩,(R (R Z2904 u54 54) u64 64),Z4883⟩,⟨⟨Z529,Z5575,Z529,Z529⟩,(R u46 Z1929 46),Z3645,Z5014⟩,⟨⟨(R Z808 u96 96),Z5780,(R Z808 u96 96),(R Z808 u96 96)⟩,(R u100 Z2282 100),Z4038,Z5160⟩,⟨⟨(R (R Z1070 u69 69) u87 87),Z5869,(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,Z2619,Z4767,Z5295⟩⟩,⟨⟨⟨Z293,Z5464,Z293,Z293⟩,⟨(R u65 Z1698 65),(R Z7728 u116 116),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u123 (R u121 Z3058 121) 123),Z4905⟩,⟨⟨Z583,(R Z5717 u109 109),Z583,Z583⟩,(R u71 Z2019 71),Z3778,Z5042⟩,⟨⟨Z901,Z5797,Z901,Z901⟩,(R u62 (R u46 Z2364 46) 62),Z4334,Z5185⟩,⟨⟨(R u7 Z1146 7),Z6852,(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2675,Z4795,Z5326⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5381,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u28 Z1346 28),Z7239,(R u28 Z1346 28),(R u28 Z1346 28)⟩,(R u126 Z2807 126),Z4849⟩,⟨⟨(R u71 Z368 71),Z5490,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1765,(R Z7830 u116 116),Z1765,Z1765⟩,(R u126 Z3293 126),Z4946⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z5748,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,Z2194,Z3835,Z5081⟩,⟨⟨(R Z968 u87 87),(R Z5829 u109 109),(R Z968 u87 87),(R Z968 u87 87)⟩,Z2454,Z4702,Z5229⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5399,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u32 (R u28 Z1407 28) 32),(R Z7459 u116 116),(R u32 (R u28 Z1407 28) 32),(R u32 (R u28 Z1407 28) 32)⟩,Z2856,Z4870⟩,⟨⟨Z482,Z5541,Z482,Z482⟩,(R (R (R u100 Z1870 100) u104 104) u116 116),Z3528,Z4972⟩,⟨⟨Z758,(R Z5767 u109 109),Z758,Z758⟩,Z2261,Z3884,(R Z5140 u109 109)⟩,⟨⟨Z1008,Z5847,Z1008,Z1008⟩,Z2570,Z4753,Z5274⟩⟩,⟨⟨⟨(R u100 Z187 100),Z5425,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨(R (R Z1601 u87 87) u96 96),(R Z7621 u116 116),(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,(R Z2926 u116 116),Z4888⟩,⟨⟨Z544,Z5581,Z544,Z544⟩,(R u46 Z1942 46),Z3690,Z5018⟩,⟨⟨(R u65 Z843 65),Z5784,(R u65 Z843 65),(R u65 Z843 65)⟩,(R u100 Z2286 100),Z4094,(R Z5169 u109 109)⟩,⟨⟨(R (R Z1075 u69 69) u87 87),Z6761,(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,(R Z2634 u59 59),(R Z4776 u109 109),Z5305⟩⟩,⟨⟨⟨(R Z298 u69 69),Z5469,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R Z1734 u36 36),Z7775,(R Z1734 u36 36),(R Z1734 u36 36)⟩,Z3071,(R Z4913 u109 109)⟩,⟨⟨(R Z596 u92 92),(R Z5727 u109 109),(R Z596 u92 92),(R Z596 u92 92)⟩,Z2044,Z3786,Z5047⟩,⟨⟨Z905,Z5809,Z905,Z905⟩,Z2401,Z4362,Z5191⟩,⟨⟨(R u32 Z1197 32),(R Z6879 u116 116),(R u32 Z1197 32),(R u32 Z1197 32)⟩,Z2684,Z4799,(R Z5365 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5385,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1388 u89 89) u92 92),Z7262,(R (R Z1388 u89 89) u92 92),(R (R Z1388 u89 89) u92 92)⟩,(R u126 Z2815 126),Z4857⟩,⟨⟨(R u65 Z424 65),Z5495,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u100 Z1794 100),(R Z7845 u104 104),(R u100 Z1794 100),(R u100 Z1794 100)⟩,(R Z3315 u96 96),Z4951⟩,⟨⟨(R u7 Z720 7),Z5755,(R u7 Z720 7),(R u7 Z720 7)⟩,Z2233,Z3859,Z5086⟩,⟨⟨(R u28 Z975 28),(R Z5833 u109 109),(R u28 Z975 28),(R u28 Z975 28)⟩,(R Z2479 u64 64),Z4730,(R Z5260 u109 109)⟩⟩,⟨⟨⟨Z87,Z5403,Z87,Z87⟩,⟨(R u28 Z1414 28),Z7485,(R u28 Z1414 28),(R u28 Z1414 28)⟩,Z2863,Z4874⟩,⟨⟨Z486,Z5545,Z486,Z486⟩,Z1900,Z3591,(R Z5004 u109 109)⟩,⟨⟨Z788,Z5771,Z788,Z788⟩,Z2272,Z3986,Z5146⟩,⟨⟨(R (R Z1021 u92 92) u116 116),Z5852,(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,(R (R Z2586 u54 54) u58 58),Z4759,Z5278⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5430,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u32 (R u28 Z1612 28) 32),(R Z7632 u116 116),(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,(R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61),Z4892⟩,⟨⟨(R u28 Z552 28),(R Z5709 u109 109),(R u28 Z552 28),(R u28 Z552 28)⟩,(R (R Z1974 u104 104) u110 110),Z3722,(R Z5030 u109 109)⟩,⟨⟨Z877,Z5788,Z877,Z877⟩,(R u46 Z2297 46),Z4278,Z5173⟩,⟨⟨Z1103,(R Z6791 u116 116),Z1103,Z1103⟩,Z2658,Z4784,Z5317⟩⟩,⟨⟨⟨(R u71 Z327 71),Z5474,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u100 Z1741 100),(R Z7785 u116 116),(R u100 Z1741 100),(R u100 Z1741 100)⟩,(R u126 Z3201 126),Z4919⟩,⟨⟨Z621,(R Z5731 u109 109),Z621,Z621⟩,(R u57 Z2095 57),Z3801,Z5052⟩,⟨⟨Z911,(R Z5817 u109 109),Z911,Z911⟩,Z2413,Z4570,Z5198⟩,⟨⟨Z1227,Z7008,Z1227,Z1227⟩,(R (R Z2741 u54 54) u61 61),(R Z4805 u109 109),Z5369⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z5391 u109 109),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u28 Z1398 28),(R Z7292 u116 116),(R u28 Z1398 28),(R u28 Z1398 28)⟩,Z2825,Z4862⟩,⟨⟨Z472,Z5499,Z472,Z472⟩,⟨Z1817,(R Z7851 u116 116),Z1817,Z1817⟩,Z3351,(R Z4958 u109 109)⟩,⟨⟨(R u71 Z740 71),Z5759,(R u71 Z740 71),(R u71 Z740 71)⟩,Z2245,Z3864,Z5095⟩,⟨⟨Z980,(R Z5837 u109 109),Z980,Z980⟩,(R (R Z2502 u104 104) u110 110),Z4741,Z5265⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z5409,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R (R Z1496 u89 89) u94 94) u125 125),(R Z7576 u116 116),(R (R (R Z1496 u89 89) u94 94) u125 125),(R (R (R Z1496 u89 89) u94 94) u125 125)⟩,(R Z2877 u87 87),(R Z4879 u109 109)⟩,⟨⟨Z503,Z5558,Z503,Z503⟩,(R (R Z1923 u69 69) u109 109),Z3633,Z5009⟩,⟨⟨Z799,Z5776,Z799,Z799⟩,(R u100 Z2277 100),Z4022,Z5152⟩,⟨⟨Z1054,Z5860,Z1054,Z1054⟩,(R (R (R Z2610 u113 113) u116 116) u122 122),Z4763,(R Z5288 u109 109)⟩⟩,⟨⟨⟨Z288,Z5458,Z288,Z288⟩,⟨(R u1 Z1666 1),Z7686,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u123 (R u121 Z3048 121) 123),Z4899⟩,⟨⟨(R u28 Z563 28),Z5713,(R u28 Z563 28),(R u28 Z563 28)⟩,(R u7 Z1981 7),Z3762,Z5036⟩,⟨⟨Z894,(R Z5793 u109 109),Z894,Z894⟩,(R u62 (R u46 Z2356 46) 62),Z4302,Z5180⟩,⟨⟨(R Z1126 u94 94),(R Z6816 u116 116),(R Z1126 u94 94),(R Z1126 u94 94)⟩,Z2668,(R Z4791 u109 109),Z5322⟩⟩,⟨⟨⟨(R u7 Z335 7),Z5480,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u100 Z1750 100),(R Z7790 u104 104),(R u100 Z1750 100),(R u100 Z1750 100)⟩,(R (R (R Z3234 u59 59) u61 61) u64 64),Z4932⟩,⟨⟨(R (R Z647 u69 69) u109 109),Z5736,(R (R Z647 u69 69) u109 109),(R (R Z647 u69 69) u109 109)⟩,(R Z2160 u58 58),Z3809,Z5063⟩,⟨⟨Z916,(R Z5821 u109 109),Z916,Z916⟩,Z2434,Z4602,Z5206⟩,⟨⟨(R (R Z1233 u87 87) u96 96),Z7193,(R (R Z1233 u87 87) u96 96),(R (R Z1233 u87 87) u96 96)⟩,Z2761,Z4809,Z5373⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z5378,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R (R (R Z1337 u89 89) u92 92) u94 94) u122 122),Z7220,(R (R (R (R Z1337 u89 89) u92 92) u94 94) u122 122),(R (R (R (R Z1337 u89 89) u92 92) u94 94) u122 122)⟩,(R u126 Z2800 126),Z4817⟩,⟨⟨(R u71 Z362 71),(R Z5486 u109 109),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1755,Z7814,Z1755,Z1755⟩,(R Z3261 u125 125),Z4942⟩,⟨⟨Z680,Z5743,Z680,Z680⟩,(R (R (R Z2187 u105 105) u110 110) u122 122),Z3830,Z5078⟩,⟨⟨Z952,(R Z5826 u109 109),Z952,Z952⟩,(R Z2451 u109 109),Z4666,Z5218⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5396 u109 109),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u28 Z1404 28),Z7454,(R u28 Z1404 28),(R u28 Z1404 28)⟩,Z2852,Z4867⟩,⟨⟨Z479,Z5506,Z479,Z479⟩,(R (R (R u100 Z1867 100) u104 104) u116 116),Z3501,Z4964⟩,⟨⟨(R u71 Z749 71),(R Z5764 u109 109),(R u71 Z749 71),(R u71 Z749 71)⟩,Z2254,Z3881,Z5100⟩,⟨⟨Z997,Z5843,Z997,Z997⟩,(R u57 Z2512 57),Z4749,Z5270⟩⟩,⟨⟨⟨(R u100 Z183 100),Z5421,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨(R u32 Z1560 32),Z7604,(R u32 Z1560 32),(R u32 Z1560 32)⟩,Z2908,Z4884⟩,⟨⟨Z540,Z5576,Z540,Z540⟩,Z1931,Z3649,Z5015⟩,⟨⟨(R Z809 u96 96),Z5781,(R Z809 u96 96),(R Z809 u96 96)⟩,(R u100 Z2283 100),Z4042,Z5162⟩,⟨⟨(R (R Z1072 u69 69) u87 87),Z5871,(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,Z2620,Z4773,Z5296⟩⟩,⟨⟨⟨(R Z294 u69 69),(R Z5465 u109 109),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R (R Z1706 u105 105) u113 113),Z7729,(R (R Z1706 u105 105) u113 113),(R (R Z1706 u105 105) u113 113)⟩,(R u123 (R u121 Z3059 121) 123),Z4906⟩,⟨⟨(R Z593 u92 92),Z5724,(R Z593 u92 92),(R Z593 u92 92)⟩,(R u71 Z2021 71),Z3780,Z5044⟩,⟨⟨Z902,Z5799,Z902,Z902⟩,(R u62 (R u46 Z2365 46) 62),Z4342,Z5186⟩,⟨⟨(R u7 Z1148 7),(R Z6854 u116 116),(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2677,Z4796,Z5333⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5382 u109 109),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u28 Z1347 28),Z7258,(R u28 Z1347 28),(R u28 Z1347 28)⟩,(R u126 Z2809 126),(R Z4851 u109 109)⟩,⟨⟨(R u1 Z398 1),Z5491,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1788 u36 36),Z7831,(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u126 Z3301 126),Z4947⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z5750,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,Z2196,Z3837,Z5082⟩,⟨⟨(R Z969 u87 87),(R Z5830 u109 109),(R Z969 u87 87),(R Z969 u87 87)⟩,(R u46 Z2456 46),Z4706,Z5233⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5400,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u32 (R u28 Z1411 28) 32),Z7460,(R u32 (R u28 Z1411 28) 32),(R u32 (R u28 Z1411 28) 32)⟩,Z2857,Z4871⟩,⟨⟨Z483,Z5542,Z483,Z483⟩,Z1871,Z3530,Z4976⟩,⟨⟨(R u32 Z770 32),Z5768,(R u32 Z770 32),(R u32 Z770 32)⟩,Z2269,Z3885,Z5141⟩,⟨⟨(R (R Z1018 u92 92) u116 116),Z5848,(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,(R (R Z2581 u54 54) u58 58),Z4754,Z5275⟩⟩,⟨⟨⟨Z188,Z5426,Z188,Z188⟩,⟨(R (R Z1603 u87 87) u96 96),(R Z7624 u104 104),(R (R Z1603 u87 87) u96 96),(R (R Z1603 u87 87) u96 96)⟩,(R (R Z2927 u104 104) u116 116),Z4889⟩,⟨⟨Z545,Z5583,Z545,Z545⟩,Z1957,Z3691,Z5019⟩,⟨⟨(R u65 Z849 65),Z5785,(R u65 Z849 65),(R u65 Z849 65)⟩,Z2287,Z4114,(R Z5170 u109 109)⟩,⟨⟨Z1079,(R Z6762 u116 116),Z1079,Z1079⟩,(R Z2635 u59 59),Z4781,Z5310⟩⟩,⟨⟨⟨(R u71 Z319 71),Z5470,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1735 u36 36),Z7778,(R Z1735 u36 36),(R Z1735 u36 36)⟩,(R u28 Z3091 28),Z4914⟩,⟨⟨(R Z597 u92 92),(R Z5728 u109 109),(R Z597 u92 92),(R Z597 u92 92)⟩,(R Z2052 u36 36),Z3787,Z5048⟩,⟨⟨Z907,Z5810,Z907,Z907⟩,Z2402,Z4366,Z5192⟩,⟨⟨(R u32 Z1200 32),Z6880,(R u32 Z1200 32),(R u32 Z1200 32)⟩,(R Z2691 u36 36),Z4802,Z5366⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5387,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u32 (R u28 Z1395 28) 32),(R Z7263 u116 116),(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,(R u126 Z2816 126),Z4859⟩,⟨⟨Z467,Z5496,Z467,Z467⟩,⟨(R u100 Z1796 100),(R (R Z7846 u104 104) u116 116),(R u100 Z1796 100),(R u100 Z1796 100)⟩,Z3318,Z4955⟩,⟨⟨(R u71 Z733 71),Z5756,(R u71 Z733 71),(R u71 Z733 71)⟩,(R Z2237 u105 105),Z3860,Z5091⟩,⟨⟨Z977,(R Z5834 u109 109),Z977,Z977⟩,Z2487,Z4733,Z5261⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5405,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z7486 u116 116),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,(R Z2873 u87 87),Z4875⟩,⟨⟨Z487,Z5546,Z487,Z487⟩,Z1903,Z3616,Z5005⟩,⟨⟨Z791,Z5772,Z791,Z791⟩,(R u100 Z2273 100),Z3990,(R Z5149 u109 109)⟩,⟨⟨(R (R Z1022 u92 92) u116 116),Z5854,(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,Z2605,(R Z4760 u109 109),Z5283⟩⟩,⟨⟨⟨Z247,Z5454,Z247,Z247⟩,⟨(R u32 (R u28 Z1623 28) 32),(R Z7641 u116 116),(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,(R u123 (R u121 Z3045 121) 123),Z4894⟩,⟨⟨(R u28 Z554 28),Z5710,(R u28 Z554 28),(R u28 Z554 28)⟩,(R Z1975 u110 110),Z3752,(R Z5033 u109 109)⟩,⟨⟨Z882,(R Z5790 u109 109),Z882,Z882⟩,(R u46 Z2304 46),Z4286,Z5175⟩,⟨⟨Z1108,Z6806,Z1108,Z1108⟩,(R u123 Z2659 123),Z4788,(R Z5319 u109 109)⟩⟩,⟨⟨⟨(R u71 Z329 71),Z5477,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1743,Z7786,Z1743,Z1743⟩,(R u126 (R (R (R (R Z3210 u94 94) u110 110) u122 122) u125 125) 126),Z4926⟩,⟨⟨Z628,Z5732,Z628,Z628⟩,(R u46 Z2141 46),Z3803,Z5054⟩,⟨⟨Z912,(R Z5818 u109 109),Z912,Z912⟩,Z2423,Z4582,Z5199⟩,⟨⟨(R (R Z1229 u87 87) u96 96),Z7033,(R (R Z1229 u87 87) u96 96),(R (R Z1229 u87 87) u96 96)⟩,(R (R Z2743 u54 54) u61 61),Z4806,Z5370⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z5392 u109 109),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u32 (R u28 Z1399 28) 32),Z7369,(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,Z2826,Z4863⟩,⟨⟨Z473,Z5502,Z473,Z473⟩,⟨(R u100 Z1853 100),(R Z7852 u116 116),(R u100 Z1853 100),(R u100 Z1853 100)⟩,Z3352,Z4959⟩,⟨⟨(R u71 Z742 71),Z5760,(R u71 Z742 71),(R u71 Z742 71)⟩,Z2246,Z3866,Z5096⟩,⟨⟨(R u28 Z981 28),Z5838,(R u28 Z981 28),(R u28 Z981 28)⟩,(R Z2503 u110 110),(R Z4743 u109 109),Z5266⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5413,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R (R Z1498 u89 89) u94 94) u125 125),(R Z7586 u116 116),(R (R (R Z1498 u89 89) u94 94) u125 125),(R (R (R Z1498 u89 89) u94 94) u125 125)⟩,Z2897,(R Z4880 u109 109)⟩,⟨⟨Z522,(R Z5559 u109 109),Z522,Z522⟩,Z1924,Z3635,Z5010⟩,⟨⟨Z802,Z5777,Z802,Z802⟩,(R u100 Z2279 100),Z4026,Z5153⟩,⟨⟨Z1056,Z5864,Z1056,Z1056⟩,(R (R Z2611 u113 113) u122 122),Z4764,(R Z5289 u109 109)⟩⟩,⟨⟨⟨Z289,Z5460,Z289,Z289⟩,⟨(R u1 Z1672 1),Z7701,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u123 (R u121 Z3055 121) 123),Z4900⟩,⟨⟨(R u28 Z565 28),Z5714,(R u28 Z565 28),(R u28 Z565 28)⟩,(R u7 Z1984 7),Z3763,Z5037⟩,⟨⟨Z895,(R Z5794 u109 109),Z895,Z895⟩,(R u62 (R u46 Z2358 46) 62),Z4306,Z5181⟩,⟨⟨(R Z1127 u94 94),Z6817,(R Z1127 u94 94),(R Z1127 u94 94)⟩,Z2670,Z4792,Z5323⟩⟩,⟨⟨⟨(R u7 Z338 7),(R Z5481 u109 109),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u100 Z1751 100),(R Z7792 u116 116),(R u100 Z1751 100),(R u100 Z1751 100)⟩,(R (R Z3235 u61 61) u64 64),Z4934⟩,⟨⟨(R (R Z650 u69 69) u109 109),Z5737,(R (R Z650 u69 69) u109 109),(R (R Z650 u69 69) u109 109)⟩,Z2177,Z3826,(R Z5065 u109 109)⟩,⟨⟨Z917,(R Z5822 u109 109),Z917,Z917⟩,Z2435,Z4614,Z5207⟩,⟨⟨(R u57 Z1239 57),Z7195,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R (R Z2766 u113 113) u125 125),Z4810,(R Z5374 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z5379,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),Z7223,(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,(R u126 Z2803 126),Z4824⟩,⟨⟨(R u71 Z363 71),(R Z5487 u109 109),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1757,(R Z7824 u104 104),Z1757,Z1757⟩,(R u126 Z3291 126),(R Z4944 u109 109)⟩,⟨⟨Z683,Z5744,Z683,Z683⟩,(R (R Z2188 u110 110) u122 122),Z3832,Z5079⟩,⟨⟨(R Z964 u87 87),(R Z5827 u109 109),(R Z964 u87 87),(R Z964 u87 87)⟩,Z2452,Z4670,Z5220⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5397,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u32 (R u28 Z1405 28) 32),(R Z7456 u104 104),(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,Z2853,(R Z4868 u109 109)⟩,⟨⟨Z480,Z5508,Z480,Z480⟩,(R (R u100 Z1868 100) u116 116),Z3505,Z4969⟩,⟨⟨(R u71 Z751 71),(R Z5765 u109 109),(R u71 Z751 71),(R u71 Z751 71)⟩,Z2255,Z3882,Z5108⟩,⟨⟨Z999,Z5844,Z999,Z999⟩,(R u57 Z2518 57),Z4751,Z5271⟩⟩,⟨⟨⟨Z184,Z5422,Z184,Z184⟩,⟨Z1591,Z7614,Z1591,Z1591⟩,Z2913,Z4885⟩,⟨⟨Z541,Z5579,Z541,Z541⟩,(R u46 Z1935 46),Z3663,Z5016⟩,⟨⟨(R Z810 u96 96),Z5782,(R Z810 u96 96),(R Z810 u96 96)⟩,Z2284,Z4046,(R Z5165 u109 109)⟩,⟨⟨(R (R Z1073 u69 69) u87 87),Z5872,(R (R Z1073 u69 69) u87 87),(R (R Z1073 u69 69) u87 87)⟩,Z2623,Z4774,Z5297⟩⟩,⟨⟨⟨(R Z295 u69 69),Z5466,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1712,(R Z7730 u116 116),Z1712,Z1712⟩,(R u123 (R u121 Z3060 121) 123),Z4910⟩,⟨⟨Z594,(R Z5725 u109 109),Z594,Z594⟩,(R u71 Z2022 71),Z3783,Z5045⟩,⟨⟨Z903,Z5800,Z903,Z903⟩,(R u62 (R u46 Z2367 46) 62),Z4350,Z5187⟩,⟨⟨Z1182,Z6855,Z1182,Z1182⟩,Z2679,Z4797,Z5363⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5383,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u28 Z1349 28),(R Z7260 u104 104),(R u28 Z1349 28),(R u28 Z1349 28)⟩,(R u126 Z2812 126),Z4853⟩,⟨⟨(R u65 Z415 65),Z5492,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u100 Z1792 100),(R Z7832 u116 116),(R u100 Z1792 100),(R u100 Z1792 100)⟩,(R u126 Z3302 126),Z4948⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z5753 u109 109),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,Z2207,Z3854,Z5083⟩,⟨⟨Z970,(R Z5831 u109 109),Z970,Z970⟩,(R u46 Z2465 46),Z4714,Z5258⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5401,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u32 (R u28 Z1412 28) 32),Z7483,(R u32 (R u28 Z1412 28) 32),(R u32 (R u28 Z1412 28) 32)⟩,Z2859,Z4872⟩,⟨⟨Z484,(R Z5543 u109 109),Z484,Z484⟩,Z1893,Z3534,Z4977⟩,⟨⟨(R u32 Z774 32),Z5769,(R u32 Z774 32),(R u32 Z774 32)⟩,(R u100 Z2270 100),Z3886,Z5142⟩,⟨⟨(R Z1019 u116 116),Z5849,(R Z1019 u116 116),(R Z1019 u116 116)⟩,(R (R Z2582 u54 54) u58 58),Z4757,Z5276⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5427,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1604 u87 87) u96 96),(R Z7630 u116 116),(R (R Z1604 u87 87) u96 96),(R (R Z1604 u87 87) u96 96)⟩,(R (R Z2929 u104 104) u116 116),Z4890⟩,⟨⟨Z546,Z5584,Z546,Z546⟩,(R (R Z1971 u104 104) u110 110),Z3707,Z5020⟩,⟨⟨(R (R Z859 u89 89) u113 113),Z5786,(R (R Z859 u89 89) u113 113),(R (R Z859 u89 89) u113 113)⟩,(R u100 Z2288 100),Z4182,(R Z5171 u109 109)⟩,⟨⟨(R (R Z1098 u30 30) u54 54),Z6784,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,(R u123 Z2656 123),Z4782,Z5312⟩⟩,⟨⟨⟨(R u71 Z320 71),Z5471,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u100 Z1739 100),(R Z7780 u116 116),(R u100 Z1739 100),(R u100 Z1739 100)⟩,(R (R (R Z3092 u58 58) u59 59) u64 64),Z4915⟩,⟨⟨(R Z598 u92 92),(R Z5729 u109 109),(R Z598 u92 92),(R Z598 u92 92)⟩,(R Z2055 u36 36),Z3789,Z5049⟩,⟨⟨Z908,Z5812,Z908,Z908⟩,Z2404,Z4554,Z5193⟩,⟨⟨Z1220,(R Z6883 u116 116),Z1220,Z1220⟩,Z2735,Z4803,Z5367⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5389,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u28 Z1396 28),Z7264,(R u28 Z1396 28),(R u28 Z1396 28)⟩,(R u126 Z2818 126),(R Z4860 u109 109)⟩,⟨⟨Z469,Z5497,Z469,Z469⟩,⟨(R u100 Z1797 100),(R Z7849 u116 116),(R u100 Z1797 100),(R u100 Z1797 100)⟩,Z3326,Z4956⟩,⟨⟨(R u71 Z736 71),Z5757,(R u71 Z736 71),(R u71 Z736 71)⟩,Z2242,Z3861,Z5092⟩,⟨⟨(R u28 Z978 28),(R Z5835 u109 109),(R u28 Z978 28),(R u28 Z978 28)⟩,Z2499,Z4735,Z5262⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5406,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z7488 u116 116),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R Z2875 u87 87),(R Z4876 u109 109)⟩,⟨⟨Z488,Z5549,Z488,Z488⟩,(R Z1920 u69 69),Z3619,Z5006⟩,⟨⟨Z795,Z5773,Z795,Z795⟩,Z2275,Z4010,Z5150⟩,⟨⟨Z1023,Z5855,Z1023,Z1023⟩,(R (R (R Z2607 u113 113) u116 116) u122 122),Z4761,(R Z5285 u109 109)⟩⟩,⟨⟨⟨Z269,(R Z5456 u109 109),Z269,Z269⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),(R Z7658 u116 116),(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,(R u123 (R u121 Z3046 121) 123),Z4895⟩,⟨⟨(R u28 Z556 28),Z5711,(R u28 Z556 28),(R u28 Z556 28)⟩,(R (R Z1976 u104 104) u110 110),Z3756,(R Z5034 u109 109)⟩,⟨⟨Z891,(R Z5791 u109 109),Z891,Z891⟩,(R u62 (R u46 Z2351 46) 62),Z4290,Z5176⟩,⟨⟨Z1114,Z6807,Z1114,Z1114⟩,(R (R Z2662 u113 113) u116 116),Z4789,Z5320⟩⟩,⟨⟨⟨(R u71 Z331 71),Z5478,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1744,(R Z7787 u104 104),Z1744,Z1744⟩,(R (R (R Z3232 u59 59) u61 61) u64 64),Z4927⟩,⟨⟨Z631,Z5733,Z631,Z631⟩,(R u46 Z2147 46),Z3805,Z5057⟩,⟨⟨Z913,(R Z5819 u109 109),Z913,Z913⟩,Z2432,(R Z4590 u109 109),(R Z5200 u109 109)⟩,⟨⟨(R (R Z1230 u87 87) u96 96),Z7144,(R (R Z1230 u87 87) u96 96),(R (R Z1230 u87 87) u96 96)⟩,Z2748,Z4807,Z5371⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z5393 u109 109),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u32 (R u28 Z1400 28) 32),Z7394,(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,Z2827,Z4864⟩,⟨⟨Z476,Z5503,Z476,Z476⟩,(R u100 Z1859 100),Z3373,Z4960⟩,⟨⟨(R u71 Z745 71),(R Z5761 u109 109),(R u71 Z745 71),(R u71 Z745 71)⟩,Z2248,Z3868,Z5097⟩,⟨⟨(R u28 Z987 28),Z5840,(R u28 Z987 28),(R u28 Z987 28)⟩,(R (R Z2504 u104 104) u110 110),Z4745,Z5267⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5415,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1553,Z7587,Z1553,Z1553⟩,(R (R Z2900 u54 54) u64 64),(R Z4881 u109 109)⟩,⟨⟨Z525,(R Z5560 u109 109),Z525,Z525⟩,Z1925,Z3642,Z5011⟩,⟨⟨(R Z805 u96 96),Z5778,(R Z805 u96 96),(R Z805 u96 96)⟩,Z2280,Z4030,Z5154⟩,⟨⟨Z1058,Z5866,Z1058,Z1058⟩,(R (R Z2612 u116 116) u122 122),Z4765,(R Z5290 u109 109)⟩⟩,⟨⟨⟨Z290,Z5462,Z290,Z290⟩,⟨(R u65 Z1689 65),(R Z7703 u116 116),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u123 (R u121 Z3056 121) 123),Z4901⟩,⟨⟨(R u28 Z566 28),Z5715,(R u28 Z566 28),(R u28 Z566 28)⟩,(R u71 Z2016 71),Z3775,Z5038⟩,⟨⟨Z897,(R Z5795 u109 109),Z897,Z897⟩,(R u62 (R u46 Z2360 46) 62),Z4310,Z5183⟩,⟨⟨(R Z1128 u94 94),(R Z6827 u116 116),(R Z1128 u94 94),(R Z1128 u94 94)⟩,Z2671,Z4793,Z5324⟩⟩,⟨⟨⟨(R u7 Z341 7),(R Z5482 u109 109),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u100 Z1752 100),Z7793,(R u100 Z1752 100),(R u100 Z1752 100)⟩,Z3246,Z4935⟩,⟨⟨(R (R Z651 u69 69) u109 109),Z5738,(R (R Z651 u69 69) u109 109),(R (R Z651 u69 69) u109 109)⟩,(R (R (R Z2183 u105 105) u110 110) u122 122),Z3827,Z5071⟩,⟨⟨Z940,(R Z5823 u109 109),Z940,Z940⟩,Z2437,Z4618,Z5211⟩,⟨⟨(R u57 Z1248 57),Z7199,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R (R Z2767 u113 113) u125 125),Z4811,Z5375⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18195 ok18195)
