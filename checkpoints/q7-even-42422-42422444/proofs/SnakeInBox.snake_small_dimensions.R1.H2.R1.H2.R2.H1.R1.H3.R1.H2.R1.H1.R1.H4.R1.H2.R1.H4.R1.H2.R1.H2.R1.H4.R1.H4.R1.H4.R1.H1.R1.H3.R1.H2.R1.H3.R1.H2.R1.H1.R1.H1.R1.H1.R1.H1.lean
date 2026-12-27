import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s35520 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 15301927012) (lf 155653) (lf 155653)) (node (lf 10847144907794593103878) (lf 123159664394326) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 44535388921869) (lf 137999044263944) (lf 44535388921869) (lf 44535388921869)) (node (lf 974947) (lf 107756703186952) (lf 974947) (lf 974947))) (node (node (lf 86321394720901) (lf 112159246762060) (lf 86321394720901) (lf 86321394720901)) (node (lf 11215908654132681342992) (lf 864790091615698996) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14430134419) (lf 1130517865612050452) (lf 14430134419) (lf 14430134419)) (node (lf 991297) (lf 972854491231731724) (lf 991297) (lf 991297))) (node (node (lf 5704491029) (lf 810733703289798684) (lf 5704491029) (lf 5704491029)) (node (lf 8120639541) (lf 123151745351738) (lf 8120639541) (lf 8120639541)) (node (lf 136354006221012) (lf 1130500274499485732) (lf 136354006221012) (lf 136354006221012)) (node (lf 3326257) (lf 972862187813158934) (lf 3326257) (lf 3326257))) (node (node (lf 86322065875085) (lf 119858847760436) (lf 86322065875085) (lf 86322065875085)) (node (lf 97926681079912863791333380) (lf 123153758814280) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906676963) (lf 1130534361507938372) (lf 15906676963) (lf 15906676963)) (node (lf 3359079) (lf 7969786163542802956324) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1204359) (lf 98960878764043) (lf 1204359) (lf 1204359)) (node (lf 90068884532267569981440010) (lf 126459138850916) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1062963875027648652) (lf 138001997414408) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 2056419) (lf 936839987327189000) (lf 2056419) (lf 2056419))) (node (node (lf 385055) (lf 1026940568519524363) (lf 385055) (lf 385055)) (node (lf 3959873587) (lf 9150566944242804670516) (lf 3959873587) (lf 3959873587)) (node (lf 1098995421161226388) (lf 138001863180310) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3227913) (lf 7305793435686459179020) (lf 3227913) (lf 3227913))) (node (node (lf 5838659603) (lf 954848888547246108) (lf 5838659603) (lf 5838659603)) (node (lf 35738356244535) (lf 1117012562409111610) (lf 35738356244535) (lf 35738356244535)) (node (lf 53332690034775) (lf 1130507971215212582) (lf 53332690034775) (lf 53332690034775)) (node (lf 3244351) (lf 891803990382395414) (lf 3244351) (lf 3244351))) (node (node (lf 6375858207) (lf 12214681654) (lf 6375858207) (lf 6375858207)) (node (lf 56630687899719) (lf 1117004865827848268) (lf 56630687899719) (lf 56630687899719)) (node (lf 15504007335) (lf 1130525566220091472) (lf 15504007335) (lf 15504007335)) (node (lf 3506547) (lf 7969885243834116915238) (lf 3506547) (lf 3506547)))) (node (node (node (lf 4630683653) (lf 954863185889493046) (lf 4630683653) (lf 4630683653)) (node (lf 95119232770189) (lf 94565114003500) (lf 95119232770189) (lf 95119232770189)) (node (lf 13893198023) (lf 1130493675819008012) (lf 13893198023) (lf 13893198023)) (node (lf 8523800679) (lf 882809985133166600) (lf 8523800679) (lf 8523800679))) (node (node (lf 1695903) (lf 125353654730852) (lf 1695903) (lf 1695903)) (node (lf 99517816152213) (lf 864791188845625398) (lf 99517816152213) (lf 99517816152213)) (node (lf 9076798002144061571270) (lf 1130496975293464602) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3326231) (lf 693635708623208468) (lf 3326231) (lf 3326231))) (node (node (lf 3825377289) (lf 8043744272225569259548) (lf 3825377289) (lf 3825377289)) (node (lf 35738356162593) (lf 9150539929242110165056) (lf 35738356162593) (lf 35738356162593)) (node (lf 1008928926708973774) (lf 1130525563669954602) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3457357) (lf 972886377069330454) (lf 3457357) (lf 3457357))) (node (node (lf 6644097059) (lf 119859653066816) (lf 6644097059) (lf 6644097059)) (node (lf 40136939708425) (lf 8412724221582542372950) (lf 40136939708425) (lf 40136939708425)) (node (lf 58830516477995) (lf 738671705165299720) (lf 58830516477995) (lf 58830516477995)) (node (lf 126452897726475) (lf 7674737348549831868472) (lf 126452897726475) (lf 126452897726475)))) (node (node (node (lf 4899086345) (lf 105562176995392) (lf 4899086345) (lf 4899086345)) (node (lf 7449468971) (lf 963864886713696300) (lf 7449468971) (lf 7449468971)) (node (lf 15101206735) (lf 137998641578004) (lf 15101206735) (lf 15101206735)) (node (lf 16712130745) (lf 972891874627551240) (lf 16712130745) (lf 16712130745))) (node (node (lf 14027202705) (lf 119857237147676) (lf 14027202705) (lf 14027202705)) (node (lf 105015777091751) (lf 963870384271835190) (lf 105015777091751) (lf 105015777091751)) (node (lf 53332287332425) (lf 138001057775648) (lf 53332287332425) (lf 53332287332425)) (node (lf 3227943) (lf 7969759133148945661972) (lf 3227943) (lf 3227943))) (node (node (lf 85232590957989897477251082) (lf 11543314476) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 6644359235) (lf 963882476215304264) (lf 6644359235) (lf 6644359235)) (node (lf 6913040483) (lf 1130525564609478712) (lf 6913040483) (lf 6913040483)) (node (lf 3359067) (lf 882806686598234144) (lf 3359067) (lf 3359067))) (node (node (lf 10773132750418740527108) (lf 1032264) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 58829979607107) (lf 1117012562812010586) (lf 58829979607107) (lf 58829979607107)) (node (lf 69826438324271) (lf 93461307113480) (lf 69826438324271) (lf 69826438324271)) (node (lf 12214919222) (lf 8191327254005001420868) (lf 12214919222) (lf 12214919222))))) (node (node (node (node (lf 548871) (lf 15435874315) (lf 548871) (lf 548871)) (node (lf 127005875364007) (lf 136353804124246) (lf 127005875364007) (lf 127005875364007)) (node (lf 12248998395249496195084) (lf 137999715434504) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 811059) (lf 122052099178504) (lf 811059) (lf 811059))) (node (node (lf 95118293049477) (lf 981902375571374166) (lf 95118293049477) (lf 95118293049477)) (node (lf 1369129474381414416) (lf 1008905279020531764) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 48933972369477) (lf 137999044263958) (lf 48933972369477) (lf 48933972369477)) (node (lf 3195139) (lf 7305604284502109274124) (lf 3195139) (lf 3195139))) (node (node (lf 117108525670547) (lf 8043600157037493141532) (lf 117108525670547) (lf 117108525670547)) (node (lf 136902151184567) (lf 954875276826345530) (lf 136902151184567) (lf 136902151184567)) (node (lf 52232909840411) (lf 1130511269615927332) (lf 52232909840411) (lf 52232909840411)) (node (lf 3473717) (lf 107756703186966) (lf 3473717) (lf 3473717))) (node (node (lf 86321998758028) (lf 12080463924) (lf 86321998758028) (lf 86321998758028)) (node (lf 125908377247941) (lf 8265096220299510841420) (lf 125908377247941) (lf 125908377247941)) (node (lf 15906676933) (lf 1130517868967493702) (lf 15906676933) (lf 15906676933)) (node (lf 3391851) (lf 7674728330355460833316) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1335435) (lf 963869285632622644) (lf 1335435) (lf 1335435)) (node (lf 95669055742090) (lf 15435907174) (lf 95669055742090) (lf 95669055742090)) (node (lf 6376005711) (lf 138002668584968) (lf 6376005711) (lf 6376005711)) (node (lf 1859763) (lf 882798990016725000) (lf 1859763) (lf 1859763))) (node (node (lf 1187979) (lf 119856096428122) (lf 1187979) (lf 1187979)) (node (lf 12282388643) (lf 1035926878798266420) (lf 12282388643) (lf 12282388643)) (node (lf 48934106488855) (lf 134704133701654) (lf 48934106488855) (lf 48934106488855)) (node (lf 3293453) (lf 693635708220522516) (lf 3293453) (lf 3293453))) (node (node (lf 1543675913) (lf 85769021095964) (lf 1543675913) (lf 1543675913)) (node (lf 96111964126363120197550110) (lf 1117019159478976570) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 69825364451415) (lf 1130517866820010022) (lf 69825364451415) (lf 69825364451415)) (node (lf 3178821) (lf 972874282441244694) (lf 3178821) (lf 3178821))) (node (node (lf 122058542669978) (lf 589882) (lf 122058542669978) (lf 122058542669978)) (node (lf 98531217821732469624815622) (lf 9150548947436481200212) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577781927) (lf 666609712007053320) (lf 16577781927) (lf 16577781927)) (node (lf 3449251) (lf 7969876238833885413418) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13221601413) (lf 1035927978913873974) (lf 13221601413) (lf 13221601413)) (node (lf 792728653582860428) (lf 864785694911365164) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 16040714439) (lf 1130504670935449612) (lf 16040714439) (lf 16040714439)) (node (lf 7986798647) (lf 999903577189629960) (lf 7986798647) (lf 7986798647))) (node (node (lf 1140957193) (lf 136347495776267) (lf 1140957193) (lf 1140957193)) (node (lf 9002839869819446395028) (lf 8486367065097252634678) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1108007568621101254) (lf 1130511268944838682) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 3277083) (lf 7231817312605183361044) (lf 3277083) (lf 3277083))) (node (node (lf 5972959241) (lf 9150566931048665137180) (lf 5972959241) (lf 5972959241)) (node (lf 4362543153) (lf 8486484164185122619456) (lf 4362543153) (lf 4362543153)) (node (lf 1008928926440472734) (lf 1130511270421233712) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3244369) (lf 999913472794427414) (lf 3244369) (lf 3244369))) (node (node (lf 15235063971) (lf 12885770304) (lf 15235063971) (lf 15235063971)) (node (lf 48933703852101) (lf 1035945570495938646) (lf 48933703852101) (lf 48933703852101)) (node (lf 1630361895557480490) (lf 855765297221763080) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 918820090991050759) (lf 7969930289725995352120) (lf 918820090991050759) (lf 918820090991050759)))) (node (node (node (lf 352267) (lf 119852807815179) (lf 352267) (lf 352267)) (node (lf 11879702699) (lf 1008900882987483180) (lf 11879702699) (lf 11879702699)) (node (lf 15101206673) (lf 137998641659924) (lf 15101206673) (lf 15101206673)) (node (lf 2056429) (lf 1071975465952673800) (lf 2056429) (lf 2056429))) (node (node (lf 1812111379) (lf 10469851164) (lf 1812111379) (lf 1812111379)) (node (lf 9076653869361651925158) (lf 1035927978309894198) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 5973385289) (lf 134703462531104) (lf 5973385289) (lf 5973385289)) (node (lf 3162411) (lf 7969849205141493235732) (lf 3162411) (lf 3162411))) (node (node (lf 120407060603027) (lf 123156845821996) (lf 120407060603027) (lf 120407060603027)) (node (lf 15235326147) (lf 1008922871206674504) (lf 15235326147) (lf 15235326147)) (node (lf 15504023779) (lf 1130514569895690302) (lf 15504023779) (lf 15504023779)) (node (lf 3490139) (lf 936853181466918944) (lf 3490139) (lf 3490139))) (node (node (lf 99517413499013) (lf 126457528238156) (lf 99517413499013) (lf 99517413499013)) (node (lf 99740291233317385788735498) (lf 1117015860944126048) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040911023) (lf 107756703105032) (lf 16040911023) (lf 16040911023)) (node (lf 12885426187) (lf 8191327255104513048646) (lf 12885426187) (lf 12885426187))))) (node (node (node (node (lf 548899) (lf 1032203) (lf 548899) (lf 548899)) (node (lf 1035927981531652230) (lf 14630600794) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 130305886871749) (lf 134701985955848) (lf 130305886871749) (lf 130305886871749)) (node (lf 2056437) (lf 882795691481792520) (lf 2056437) (lf 2056437))) (node (node (lf 7526974222789667537028) (lf 1008923970718318603) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 106114751766673) (lf 7896125296833490157620) (lf 106114751766673) (lf 106114751766673)) (node (lf 1531270608053633044) (lf 137999849668630) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3285391) (lf 882782497342226444) (lf 3285391) (lf 3285391))) (node (node (lf 117110136348821) (lf 85766739279900) (lf 117110136348821) (lf 117110136348821)) (node (lf 136351858475188) (lf 112158642372666) (lf 136351858475188) (lf 136351858475188)) (node (lf 1558295504352788506) (lf 1103496268921569316) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3408183) (lf 122052099178518) (lf 3408183) (lf 3408183))) (node (node (lf 2214846487) (lf 105565330604086) (lf 2214846487) (lf 2214846487)) (node (lf 1026937276964839618) (lf 963882478899740748) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 9003074083391570215076) (lf 1130525565549002822) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3539307) (lf 8191246171619522560036) (lf 3539307) (lf 3539307)))) (node (node (node (lf 1597603) (lf 1116991671687872523) (lf 1597603) (lf 1597603)) (node (lf 26941055131685) (lf 1032298) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449731147) (lf 138003608223752) (lf 7449731147) (lf 7449731147)) (node (lf 2007269) (lf 936845484885409800) (lf 2007269) (lf 2007269))) (node (node (lf 1695889) (lf 1035951068658057312) (lf 1695889) (lf 1695889)) (node (lf 31339638579237) (lf 100060390441014) (lf 31339638579237) (lf 31339638579237)) (node (lf 103367511432038939215151174) (lf 134705073340438) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3244303) (lf 855765297221779476) (lf 3244303) (lf 3244303))) (node (node (lf 3825475607) (lf 918820093004709916) (lf 3825475607) (lf 3825475607)) (node (lf 106115691372719) (lf 136347898544186) (lf 106115691372719) (lf 106115691372719)) (node (lf 105785658223678075989245982) (lf 1130500274902138922) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3260743) (lf 936849882931986454) (lf 3260743) (lf 3260743))) (node (node (lf 6509830161) (lf 15435874362) (lf 6509830161) (lf 6509830161)) (node (lf 127008023109831) (lf 9150611997831264501844) (lf 127008023109831) (lf 127008023109831)) (node (lf 135805189808295) (lf 765688905285599240) (lf 135805189808295) (lf 135805189808295)) (node (lf 3187075) (lf 7674737344151785357360) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1105927) (lf 116553870163979) (lf 1105927) (lf 1105927)) (node (lf 1062946280693858444) (lf 7822338316140471222316) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 53331750395977) (lf 1103490769752735756) (lf 53331750395977) (lf 53331750395977)) (node (lf 16712130743) (lf 972885277557686280) (lf 16712130743) (lf 16712130743))) (node (node (lf 2214731785) (lf 98966515908636) (lf 2214731785) (lf 2214731785)) (node (lf 31339772698647) (lf 100064014434358) (lf 31339772698647) (lf 31339772698647)) (node (lf 48934106603593) (lf 1130522264061280282) (lf 48934106603593) (lf 48934106603593)) (node (lf 3211553) (lf 828743699054985236) (lf 3211553) (lf 3211553))) (node (node (lf 1269787) (lf 1035913684658733084) (lf 1269787) (lf 1269787)) (node (lf 12953567408) (lf 8412724209487914467392) (lf 12953567408) (lf 12953567408)) (node (lf 6510338129) (lf 1103496269726875696) (lf 6510338129) (lf 6510338129)) (node (lf 3424597) (lf 855768595756744730) (lf 3424597) (lf 3424597))) (node (node (lf 12013887651) (lf 14227767368) (lf 12013887651) (lf 12013887651)) (node (lf 12101460473106039095364) (lf 8412724223781565628506) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 1941677) (lf 936830091722391560) (lf 1941677) (lf 1941677)) (node (lf 85770967695388) (lf 7674737351848366751806) (lf 85770967695388) (lf 85770967695388)))) (node (node (node (lf 1400971) (lf 9060728904) (lf 1400971) (lf 1400971)) (node (lf 11745452199) (lf 94566456573996) (lf 11745452199) (lf 11745452199)) (node (lf 6107603027) (lf 1130500273425743892) (lf 6107603027) (lf 6107603027)) (node (lf 8523735103) (lf 7010429357724455305228) (lf 8523735103) (lf 8523735103))) (node (node (lf 10403094675) (lf 7084324429206577840156) (lf 10403094675) (lf 10403094675)) (node (lf 1107989974220161190) (lf 954868679756480570) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 8120967257) (lf 138002668584992) (lf 8120967257) (lf 8120967257)) (node (lf 3326251) (lf 7453376399873705295892) (lf 3326251) (lf 3326251))) (node (node (lf 981870491076804746) (lf 136350985551916) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 14161633475) (lf 981902372551442504) (lf 14161633475) (lf 14161633475)) (node (lf 15504007331) (lf 1130534361105285182) (lf 15504007331) (lf 15504007331)) (node (lf 3318163) (lf 972885277557686304) (lf 3318163) (lf 3318163))) (node (node (lf 810742502000967812) (lf 117661971955796) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 981897982156300482) (lf 1117018060370149476) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 1958097) (lf 118753161560072) (lf 1958097) (lf 1958097)) (lf 13691347020)))) (node (node (node (node (lf 1204357) (lf 981879282806915079) (lf 1204357) (lf 1204357)) (node (lf 58827831894059) (lf 126458870415456) (lf 58827831894059) (lf 58827831894059)) (node (lf 1062963875027697860) (lf 138001460477960) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 2056439) (lf 999889283538255880) (lf 2056439) (lf 2056439))) (node (node (lf 139271) (lf 117656804900950) (lf 139271) (lf 139271)) (node (lf 864788446912544912) (lf 8486457135990288580660) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 117112149942421) (lf 138001057775638) (lf 117112149942421) (lf 117112149942421)) (node (lf 3350935) (lf 7969786150348663422988) (lf 3350935) (lf 3350935))) (node (node (lf 954862087519248530) (lf 864776895194464284) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1414164371814629418) (lf 117656200593466) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1126021967331868826) (lf 1130534359360454692) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3473723) (lf 882795691481792534) (lf 3473723) (lf 3473723))) (node (node (lf 4228112411) (lf 117659958689846) (lf 4228112411) (lf 4228112411)) (node (lf 8412670172895966150788) (lf 1008918475173527628) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 13208400242012121219110) (lf 1130522267282505802) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3482023) (lf 7305793449980110340134) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4630585349) (lf 100064886734902) (lf 4630585349) (lf 4630585349)) (node (lf 1351106279510458404) (lf 9150404810258172526636) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14027448523) (lf 1103466580496564236) (lf 14027448523) (lf 14027448523)) (node (lf 8523817079) (lf 891813885987192840) (lf 8523817079) (lf 8523817079))) (node (node (lf 1302663) (lf 123154631475296) (lf 1302663) (lf 1302663)) (node (lf 1387137825643986964) (lf 1035927976698921014) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 122610110881991) (lf 134700509429786) (lf 122610110881991) (lf 122610110881991)) (node (lf 3211543) (lf 936830091722407956) (lf 3211543) (lf 3211543))) (node (node (lf 5973155863) (lf 8486457122796149047324) (lf 5973155863) (lf 5973155863)) (node (lf 105565935485086) (lf 105561572573248) (lf 105565935485086) (lf 105565935485086)) (node (lf 123710025162959) (lf 1130512369530224682) (lf 123710025162959) (lf 123710025162959)) (node (lf 3490121) (lf 936856480001851414) (lf 3490121) (lf 3490121))) (node (node (lf 2617548835) (lf 12885491776) (lf 2617548835) (lf 2617548835)) (node (lf 1035945575865442438) (lf 8412697199984778100822) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 2040039) (lf 936825693675814920) (lf 2040039) (lf 2040039)) (node (lf 3408255) (lf 7453367412465659838520) (lf 3408255) (lf 3408255)))) (node (node (node (lf 581639) (lf 9329000506) (lf 581639) (lf 581639)) (node (lf 4228259887) (lf 9150503889449974857772) (lf 4228259887) (lf 4228259887)) (node (lf 12396644407632502259728) (lf 1130517865075179532) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1117028512710705334) (lf 972886377069330440) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 5436088337) (lf 10469572636) (lf 5436088337) (lf 5436088337)) (node (lf 93696104730989123407855654) (lf 7896161326730020814902) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6510288983) (lf 137999849668640) (lf 6510288983) (lf 6510288983)) (node (lf 3178789) (lf 936830091722489876) (lf 3178789) (lf 3178789))) (node (node (lf 50031738724379) (lf 98967589650476) (lf 50031738724379) (lf 50031738724379)) (node (lf 4765294659) (lf 1035933475868033088) (lf 4765294659) (lf 4765294659)) (node (lf 15101313240) (lf 1130534360165761072) (lf 15101313240) (lf 15101313240)) (node (lf 3359063) (lf 882795691481792544) (lf 3359063) (lf 3359063))) (node (node (lf 29140078338083) (lf 15301640264) (lf 29140078338083) (lf 29140078338083)) (node (lf 50033081294923) (lf 1035947768177016922) (lf 50033081294923) (lf 50033081294923)) (node (lf 1957999) (lf 84664140349448) (lf 1957999) (lf 1957999)) (node (lf 11543863340) (lf 8191327250706466537534) (lf 11543863340) (lf 11543863340)))) (node (node (node (lf 80999653353768227677749252) (lf 1026932874287022156) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16040452263) (lf 1116991671687921716) (lf 16040452263) (lf 16040452263)) (node (lf 14295916739) (lf 1130511268542185492) (lf 14295916739) (lf 14295916739)) (node (lf 1040505) (lf 7674512144379207122956) (lf 1040505) (lf 1040505))) (node (node (lf 14161240211) (lf 774704906270769180) (lf 14161240211) (lf 14161240211)) (node (lf 4362543159) (lf 1035933474257109050) (lf 4362543159) (lf 4362543159)) (node (lf 136904298930391) (lf 138003608223776) (lf 136904298930391) (lf 136904298930391)) (node (lf 3178801) (lf 7674755343157132083220) (lf 3178801) (lf 3178801))) (node (node (lf 18143888236557) (lf 12080185396) (lf 18143888236557) (lf 18143888236557)) (node (lf 46734412161093) (lf 1008926169741606984) (lf 46734412161093) (lf 46734412161093)) (node (lf 195719848542244) (lf 1130517868833275972) (lf 195719848542244) (lf 195719848542244)) (node (lf 3424613) (lf 972891874627551264) (lf 3424613) (lf 3424613))) (node (node (lf 8412526040113556504708) (lf 126458065109076) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 981896882577490058) (lf 134700106678280) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1941681) (lf 90162369658888) (lf 1941681) (lf 1941681)) (lf 14362435670))))) (node (node (node (node (node (lf 286725) (lf 15301640203) (lf 286725) (lf 286725)) (node (lf 10847144912193109417990) (lf 125358687682646) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 42336231399437) (lf 16441933832) (lf 42336231399437) (lf 42336231399437)) (node (lf 974931) (lf 108856349032456) (lf 974931) (lf 974931))) (node (node (lf 95118293082253) (lf 981901273039798283) (lf 95118293082253) (lf 95118293082253)) (node (lf 1369121227842879504) (lf 9150449850652492824628) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 14698569875) (lf 1103500665894404116) (lf 14698569875) (lf 14698569875)) (node (lf 794689) (lf 6272586616372495335436) (lf 794689) (lf 794689))) (node (node (lf 5704687637) (lf 819740897981153308) (lf 5704687637) (lf 5704687637)) (node (lf 8120705081) (lf 7114129466) (lf 8120705081) (lf 8120705081)) (node (lf 136354476007638) (lf 1103483074781839396) (lf 136354476007638) (lf 136354476007638)) (node (lf 3375413) (lf 90162369658902) (lf 3375413) (lf 3375413))) (node (node (lf 86321998758028) (lf 123157382692916) (lf 86321998758028) (lf 86321998758028)) (node (lf 117111747289283) (lf 1117018059967332424) (lf 117111747289283) (lf 117111747289283)) (node (lf 15369789637) (lf 1103492972668338246) (lf 15369789637) (lf 15369789637)) (node (lf 3408231) (lf 7969822192339821985828) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1335431) (lf 954862082686615563) (lf 1335431) (lf 1335431)) (node (lf 96218878664867) (lf 15301689444) (lf 96218878664867) (lf 96218878664867)) (node (lf 1695823) (lf 134703730999304) (lf 1695823) (lf 1695823)) (node (lf 2056403) (lf 972868784883023880) (lf 2056403) (lf 2056403))) (node (node (lf 647199) (lf 1035947770123173978) (lf 647199) (lf 647199)) (node (lf 12282405043) (lf 981883683269722164) (lf 12282405043) (lf 12282405043)) (node (lf 1098997070629994644) (lf 134703462531094) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 3178765) (lf 7969876222341210996748) (lf 3178765) (lf 3178765))) (node (node (lf 5838921751) (lf 963856087936204828) (lf 5838921751) (lf 5838921751)) (node (lf 69823350956091) (lf 119855223881786) (lf 69823350956091) (lf 69823350956091)) (node (lf 69825498701915) (lf 1130511269750145062) (lf 69825498701915) (lf 69825498701915)) (node (lf 3277119) (lf 972868784883023894) (lf 3277119) (lf 3277119))) (node (node (lf 12819095707) (lf 136351656640566) (lf 12819095707) (lf 12819095707)) (node (lf 56630687883331) (lf 112158642618444) (lf 56630687883331) (lf 56630687883331)) (node (lf 16040911047) (lf 1130534362313244752) (lf 16040911047) (lf 16040911047)) (node (lf 3252619) (lf 8191246172719034187814) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4630814725) (lf 963870385144250422) (lf 4630814725) (lf 4630814725)) (node (lf 97318390243469) (lf 1116987273641410604) (lf 97318390243469) (lf 97318390243469)) (node (lf 14966972619) (lf 1130494775330652172) (lf 14966972619) (lf 14966972619)) (node (lf 8523800663) (lf 891817184522125320) (lf 8523800663) (lf 8523800663))) (node (node (lf 1695919) (lf 1117019160485757030) (lf 1695919) (lf 1695919)) (node (lf 101716973625493) (lf 7822284278442500816950) (lf 101716973625493) (lf 101716973625493)) (node (lf 999917878962176198) (lf 1130500273828397082) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 3408153) (lf 6125012668180596998164) (lf 3408153) (lf 3408153))) (node (node (lf 5972860937) (lf 963856089278496796) (lf 5972860937) (lf 5972860937)) (node (lf 4362592305) (lf 954868682575216704) (lf 4362592305) (lf 4362592305)) (node (lf 8265145767599913156766) (lf 1130534359763107882) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3490125) (lf 999907975236206614) (lf 3490125) (lf 3490125))) (node (node (lf 11208532131) (lf 123158187999296) (lf 11208532131) (lf 11208532131)) (node (lf 48933703852103) (lf 9150593984532266614870) (lf 48933703852103) (lf 48933703852103)) (node (lf 1630363545429098570) (lf 747678904554258440) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 10470121500) (lf 7969885253729721565240) (lf 10470121500) (lf 10470121500)))) (node (node (node (lf 9740205138888510980100) (lf 105561572507659) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 4228243495) (lf 981879283881033772) (lf 4228243495) (lf 4228243495)) (node (lf 15101206733) (lf 1103466581033435156) (lf 15101206733) (lf 15101206733)) (node (lf 16711884985) (lf 999913472794427400) (lf 16711884985) (lf 16711884985))) (node (node (lf 114361021636748) (lf 123155772080156) (lf 114361021636748) (lf 114361021636748)) (node (lf 135802505339063) (lf 981884781439172662) (lf 135802505339063) (lf 135802505339063)) (node (lf 66526963769429) (lf 138001460477984) (lf 66526963769429) (lf 66526963769429)) (node (lf 3260711) (lf 7305739396888977145876) (lf 3260711) (lf 3260711))) (node (node (lf 85232590957989897410068490) (lf 116559775957036) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 13356277955) (lf 1117004865827602504) (lf 13356277955) (lf 13356277955)) (node (lf 7181475939) (lf 1130511271360757822) (lf 7181475939) (lf 7181475939)) (node (lf 3391835) (lf 891813885987192864) (lf 3391835) (lf 3391835))) (node (node (lf 99517413499043) (lf 116561923440716) (lf 99517413499043) (lf 99517413499043)) (node (lf 99739700883462732043010058) (lf 9150612004428334268512) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 13503516619794991923246) (lf 96760244649992) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 12214951990) (lf 8781623064364780814404) (lf 12214951990) (lf 12214951990))))) (node (node (node (node (lf 286731) (lf 1138794) (lf 286731) (lf 286731)) (node (lf 819750800901554310) (lf 14362329174) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1495237412451287052) (lf 134701314785288) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 679987) (lf 765702099425329160) (lf 679987) (lf 679987))) (node (node (lf 112710479093893) (lf 981902372551442443) (lf 112710479093893) (lf 112710479093893)) (node (lf 106114751783085) (lf 1116991671688036404) (lf 106114751783085) (lf 106114751783085)) (node (lf 1531272257522516036) (lf 16441933846) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3219847) (lf 8781343810401557757964) (lf 3219847) (lf 3219847))) (node (node (lf 117110136283283) (lf 819740901202378780) (lf 117110136283283) (lf 117110136283283)) (node (lf 136902151184565) (lf 1035940071326974010) (lf 136902151184565) (lf 136902151184565)) (node (lf 1558297154224275530) (lf 1103490771363348516) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3506485) (lf 108856349032470) (lf 3506485) (lf 3506485))) (node (node (lf 10537304204) (lf 136351522422836) (lf 10537304204) (lf 10537304204)) (node (lf 117111747289221) (lf 9150539935839179931724) (lf 117111747289221) (lf 117111747289221)) (node (lf 15906676901) (lf 1103500669249847366) (lf 15906676901) (lf 15906676901)) (node (lf 3441003) (lf 7969876235535350530084) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1597579) (lf 981883680853491723) (lf 1597579) (lf 1597579)) (node (lf 94569476931722) (lf 136354877866086) (lf 94569476931722) (lf 94569476931722)) (node (lf 7449747535) (lf 134704670638088) (lf 7449747535) (lf 7449747535)) (node (lf 1728691) (lf 972870983906312200) (lf 1728691) (lf 1728691))) (node (node (lf 1187975) (lf 119855828156506) (lf 1187975) (lf 1187975)) (node (lf 12282388627) (lf 1116991671688314932) (lf 12282388627) (lf 12282388627)) (node (lf 47834326425623) (lf 138002668584982) (lf 47834326425623) (lf 47834326425623)) (node (lf 3326221) (lf 81366008119316) (lf 3326221) (lf 3326221))) (node (node (lf 3825393685) (lf 1116978477548503068) (lf 3825393685) (lf 3825393685)) (node (lf 96114251527134608856825886) (lf 126452293746746) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 69825364451407) (lf 1130522264866586662) (lf 69825364451407) (lf 69825364451407)) (node (lf 3162439) (lf 855785088431357974) (lf 3162439) (lf 3162439))) (node (node (lf 2214846493) (lf 14227767354) (lf 2214846493) (lf 2214846493)) (node (lf 98531217821735768226848774) (lf 8412724220483030745172) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15503777959) (lf 693631310173929480) (lf 15503777959) (lf 15503777959)) (node (lf 3473785) (lf 7305793455477668479024) (lf 3473785) (lf 3473785)))) (node (node (node (lf 11074183301) (lf 100064887128118) (lf 11074183301) (lf 11074183301)) (node (lf 1062946280693907620) (lf 963864884029227052) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 16040845519) (lf 1130507969470382092) (lf 16040845519) (lf 16040845519)) (node (lf 7986667575) (lf 891820483057057800) (lf 7986667575) (lf 7986667575))) (node (node (lf 2214731789) (lf 9329164394) (lf 2214731789) (lf 2214731789)) (node (lf 1098977826827436180) (lf 864791191127326774) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1108007568553951430) (lf 1130512368456482842) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3293467) (lf 7305604288900155785236) (lf 3293467) (lf 3293467))) (node (node (lf 5973155873) (lf 981870489130188828) (lf 5973155873) (lf 5973155873)) (node (lf 106115691389105) (lf 981890278997311552) (lf 106115691389105) (lf 106115691389105)) (node (lf 1004422578034032798) (lf 1103490772168654896) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3342673) (lf 999917870841004054) (lf 3342673) (lf 3342673))) (node (node (lf 11476983971) (lf 136352327729216) (lf 11476983971) (lf 11476983971)) (node (lf 44535120437257) (lf 1117010363385987158) (lf 44535120437257) (lf 44535120437257)) (node (lf 13355938164155175485482) (lf 882786895388639240) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 954848892238331932) (lf 8191291218610912624696) (lf 954848892238331932) (lf 954848892238331932)))) (node (node (node (lf 614411) (lf 123154362794056) (lf 614411) (lf 614411)) (node (lf 11879702695) (lf 9150611975841031946284) (lf 11879702695) (lf 11879702695)) (node (lf 1008921229322190992) (lf 1103472078591655956) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2007277) (lf 666609712141336588) (lf 2007277) (lf 2007277))) (node (node (lf 1812127763) (lf 136349911810076) (lf 1812127763) (lf 1812127763)) (node (lf 1107989974287311026) (lf 100064014712886) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 8120901717) (lf 138001997414432) (lf 8120901717) (lf 8120901717)) (node (lf 3195179) (lf 7305793440084505690132) (lf 3195179) (lf 3195179))) (node (node (lf 711654513434574986) (lf 125355869110316) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 13624729795) (lf 116555346772040) (lf 13624729795) (lf 13624729795)) (node (lf 15369789635) (lf 1130517868430622782) (lf 15369789635) (lf 15369789635)) (node (lf 3539291) (lf 972881979022753824) (lf 3539291) (lf 3539291))) (node (node (lf 125906229502117) (lf 13691076684) (lf 125906229502117) (lf 125906229502117)) (node (lf 113813212455107) (lf 123153758896224) (lf 113813212455107) (lf 113813212455107)) (node (lf 131407076245678) (lf 108856348950536) (lf 131407076245678) (lf 131407076245678)) (node (lf 12886040640) (lf 8191327260602071187536) (lf 12886040640) (lf 12886040640))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1138814) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8486322024707295297670) (lf 136354072559706) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 112713566560397) (lf 138000520839176) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007267) (lf 891802890870751240) (lf 2007267) (lf 2007267))) (node (node (lf 7527046280383705464964) (lf 1008923973604081750) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12953460909) (lf 9150503893848021368884) (lf 12953460909) (lf 12953460909)) (node (lf 1531272257522401300) (lf 138000118136854) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3293443) (lf 891789696731185164) (lf 3293443) (lf 3293443))) (node (node (lf 117110136283269) (lf 85769020981276) (lf 117110136283269) (lf 117110136283269)) (node (lf 136352328261814) (lf 116556688949306) (lf 136352328261814) (lf 136352328261814)) (node (lf 122610245066907) (lf 1130517866685792292) (lf 122610245066907) (lf 122610245066907)) (node (lf 3359035) (lf 765702099425329174) (lf 3359035) (lf 3359035))) (node (node (lf 4228128799) (lf 12214403126) (lf 4228128799) (lf 4228128799)) (node (lf 954875284410613892) (lf 981896877409255500) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1892455) (lf 1103512763877933126) (lf 1892455) (lf 1892455)) (node (lf 3285391) (lf 7969930278730879074340) (lf 3285391) (lf 3285391)))) (node (node (node (lf 7158066364012550996100) (lf 98965107228724) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26941055131661) (lf 16644030584) (lf 26941055131661) (lf 26941055131661)) (node (lf 6375989319) (lf 138004682096648) (lf 6375989319) (lf 6375989319)) (node (lf 2007253) (lf 972874282441244680) (lf 2007253) (lf 2007253))) (node (node (lf 1302667) (lf 1117015861950873696) (lf 1302667) (lf 1302667)) (node (lf 29140480991253) (lf 954863182198292534) (lf 29140480991253) (lf 29140480991253)) (node (lf 103367511432038939215151126) (lf 138003608223766) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3260687) (lf 882786895388655636) (lf 3260687) (lf 3260687))) (node (node (lf 5972959255) (lf 9150503880653881835548) (lf 5972959255) (lf 5972959255)) (node (lf 106115691372703) (lf 954868679756546112) (lf 106115691372703) (lf 106115691372703)) (node (lf 123710025195735) (lf 1130504672948715562) (lf 123710025195735) (lf 123710025195735)) (node (lf 3293511) (lf 972878680487821334) (lf 3293511) (lf 3293511))) (node (node (lf 6510092321) (lf 868410) (lf 6510092321) (lf 6510092321)) (node (lf 963883583311200390) (lf 1035944470984310868) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 9076870067985174806694) (lf 792710503452475400) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3219847) (lf 7969930285327948841008) (lf 3219847) (lf 3219847)))) (node (node (node (lf 73735) (lf 117653516009483) (lf 73735) (lf 73735)) (node (lf 1433647) (lf 7896125292435443646508) (lf 1433647) (lf 1433647)) (node (lf 101553310987325458780586000) (lf 1130512367516958732) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16577781975) (lf 999906875724562440) (lf 16577781975) (lf 16577781975))) (node (node (lf 3288473609) (lf 100066027552796) (lf 3288473609) (lf 3288473609)) (node (lf 30239992635415) (lf 7822338321638029361206) (lf 30239992635415) (lf 30239992635415)) (node (lf 66526426882133) (lf 1130525562596212762) (lf 66526426882133) (lf 66526426882133)) (node (lf 3244321) (lf 855765297221861396) (lf 3244321) (lf 3244321))) (node (node (lf 50029859676187) (lf 1116978477548781596) (lf 50029859676187) (lf 50029859676187)) (node (lf 106115624272048) (lf 9150593972437638709312) (lf 106115624272048) (lf 106115624272048)) (node (lf 53332689952801) (lf 1130517867491098672) (lf 53332689952801) (lf 53332689952801)) (node (lf 3473749) (lf 882790193923620890) (lf 3473749) (lf 3473749))) (node (node (lf 15235113123) (lf 14362001480) (lf 15235113123) (lf 15235113123)) (node (lf 12101460469257547055112) (lf 8486511200076538052698) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 15906676941) (lf 972858889278226440) (lf 15906676941) (lf 15906676941)) (node (lf 85771236130844) (lf 7969885257028256448574) (lf 85771236130844) (lf 85771236130844)))) (node (node (node (lf 1663115) (lf 954875280248963148) (lf 1663115) (lf 1663115)) (node (lf 12819226795) (lf 1116987274044571692) (lf 12819226795) (lf 12819226795)) (node (lf 6107619411) (lf 1130504671472320532) (lf 6107619411) (lf 6107619411)) (node (lf 8523604031) (lf 7231790286609372577804) (lf 8523604031) (lf 8523604031))) (node (node (lf 12013707411) (lf 774704902646890524) (lf 12013707411) (lf 12013707411)) (node (lf 1515577) (lf 963875879145439290) (lf 1515577) (lf 1515577)) (node (lf 8120901705) (lf 134704670638112) (lf 8120901705) (lf 8120901705)) (node (lf 3375405) (lf 7674737328758622568468) (lf 3375405) (lf 3375405))) (node (node (lf 981871590588432522) (lf 11543756844) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 15235375299) (lf 1008923970718318664) (lf 15235375299) (lf 15235375299)) (node (lf 1035953273856082082) (lf 1103490773510832196) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3514795) (lf 999906875724562464) (lf 3514795) (lf 3514795))) (node (node (lf 1026919682631049378) (lf 119860995244116) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 8043708269824413548682) (lf 1117019159881777254) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1958065) (lf 122052099096584) (lf 1958065) (lf 1958065)) (lf 14228185172)))) (node (node (node (node (lf 1335429) (lf 94565113888779) (lf 1335429) (lf 1335429)) (node (lf 90067113590792198824411146) (lf 15033253984) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 936861435992506508) (lf 134703328296968) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2023651) (lf 828753594659684360) (lf 2023651) (lf 2023651))) (node (node (lf 253969) (lf 117656200593419) (lf 253969) (lf 253969)) (node (lf 1466419) (lf 9150539922645040398388) (lf 1466419) (lf 1466419)) (node (lf 119311307415701) (lf 134702925594646) (lf 119311307415701) (lf 119311307415701)) (node (lf 3416479) (lf 7231952416195958210572) (lf 3416479) (lf 3416479))) (node (node (lf 954862087049461892) (lf 8043645193033766928412) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1414164371814629402) (lf 1008926169741606970) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1126021967331803290) (lf 1130496976098770982) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3506491) (lf 972867685371379734) (lf 3506491) (lf 3506491))) (node (node (lf 6375596059) (lf 123157516910646) (lf 6375596059) (lf 6375596059)) (node (lf 1026937276964839556) (lf 9150611993433217990732) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 13208400238163494748198) (lf 1130525565817438282) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3359091) (lf 7674728331454972461094) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1409392645) (lf 864791188308672523) (lf 1409392645) (lf 1409392645)) (node (lf 1351104630041640972) (lf 819749698637578284) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 14027448519) (lf 1130488178260787212) (lf 14027448519) (lf 14027448519)) (node (lf 8121147495) (lf 936849882931986440) (lf 8121147495) (lf 8121147495))) (node (node (lf 1433735) (lf 125351439925259) (lf 1433735) (lf 1433735)) (node (lf 1387139475112755220) (lf 100062672142390) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 135804653084887) (lf 137999044313114) (lf 135804653084887) (lf 135804653084887)) (node (lf 3227927) (lf 972858889278242836) (lf 3227927) (lf 3227927))) (node (node (lf 2214764553) (lf 954848890023739420) (lf 2214764553) (lf 2214764553)) (node (lf 864796144030826654) (lf 8412634137495366893632) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 123710025162911) (lf 1130514568553513002) (lf 123710025162911) (lf 123710025162911)) (node (lf 3195211) (lf 972885277557686294) (lf 3195211) (lf 3195211))) (node (node (lf 2885984291) (lf 112163071557696) (lf 2885984291) (lf 2885984291)) (node (lf 8486466157489704943750) (lf 981902373625217110) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 2040037) (lf 81365337014280) (lf 2040037) (lf 2040037)) (node (lf 3506559) (lf 7674728341350577111096) (lf 3506559) (lf 3506559)))) (node (node (node (lf 1368199) (lf 136347495383051) (lf 1368199) (lf 1368199)) (node (lf 7449485359) (lf 918828890439909420) (lf 7449485359) (lf 7449485359)) (node (lf 12396644407632368042000) (lf 1130525561656688652) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 2039929) (lf 999907975236206600) (lf 2039929) (lf 2039929))) (node (node (lf 5436219409) (lf 112160655638556) (lf 5436219409) (lf 5436219409)) (node (lf 93696104730989123407855638) (lf 8412670160794827784246) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 66526426882121) (lf 138000118136864) (lf 66526426882121) (lf 66526426882121)) (node (lf 3195173) (lf 972858889278324756) (lf 3195173) (lf 3195173))) (node (node (lf 50031738740763) (lf 100067101294636) (lf 50031738740763) (lf 50031738740763)) (node (lf 5033730115) (lf 1116998268758081600) (lf 5033730115) (lf 5033730115)) (node (lf 15101313232) (lf 1103486374658949176) (lf 15101313232) (lf 15101313232)) (node (lf 3408215) (lf 972867685371379744) (lf 3408215) (lf 3408215))) (node (node (lf 55528357404707) (lf 15435874376) (lf 55528357404707) (lf 55528357404707)) (node (lf 50032947060803) (lf 1035947769519194202) (lf 50032947060803) (lf 50032947060803)) (node (lf 69826438324327) (lf 2147663880) (lf 69826438324327) (lf 69826438324327)) (node (lf 12080701492) (lf 7674737355146901635140) (lf 12080701492) (lf 12080701492)))) (node (node (node (lf 81000833945388945089052676) (lf 1026932871938015243) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16040583343) (lf 98964502691892) (lf 16040583343) (lf 16040583343)) (node (lf 14295916691) (lf 1103490770289606676) (lf 14295916691) (lf 14295916691)) (node (lf 1040481) (lf 738667307118805004) (lf 1040481) (lf 1040481))) (node (node (lf 945853788618653843) (lf 7527082315773431414812) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 8120639543) (lf 105560230330426) (lf 8120639543) (lf 8120639543)) (node (lf 136904298930389) (lf 138004682096672) (lf 136904298930389) (lf 136904298930389)) (node (lf 3211569) (lf 7969903248337021779988) (lf 3211569) (lf 3211569))) (node (node (lf 15944730714125) (lf 112162266251316) (lf 15944730714125) (lf 15944730714125)) (node (lf 55530505183301) (lf 1117012562409111624) (lf 55530505183301) (lf 55530505183301)) (node (lf 1603336999258325028) (lf 1103500669115629636) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3457381) (lf 999913472794427424) (lf 3457381) (lf 3457381))) (node (node (lf 1026919682631049348) (lf 136353669906516) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 981897982089117834) (lf 137998641561608) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 15906513073) (lf 91262015504392) (lf 15906513073) (lf 15906513073)) (lf 14630871130))))) (node (node (node (node (node (lf 548869) (lf 15301959780) (lf 548869) (lf 548869)) (node (lf 88859811120685952352403462) (lf 126458199326806) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535388872717) (lf 16844587016) (lf 44535388872717) (lf 44535388872717)) (node (lf 974899) (lf 114354578259976) (lf 974899) (lf 974899))) (node (node (lf 112710479126669) (lf 1026937272333533268) (lf 112710479126669) (lf 112710479126669)) (node (lf 11215908654132681342992) (lf 864790092957876276) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 8043744303020015894674) (lf 1130525562193559572) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3162371) (lf 7010456379322219577356) (lf 3162371) (lf 3162371))) (node (node (lf 46732801187861) (lf 7084369465202851627036) (lf 46732801187861) (lf 46732801187861)) (node (lf 106115288719541) (lf 136347495497786) (lf 106115288719541) (lf 106115288719541)) (node (lf 136354476007636) (lf 1130507971080994852) (lf 136354476007636) (lf 136354476007636)) (node (lf 3391797) (lf 101158828113942) (lf 3391797) (lf 3391797))) (node (node (lf 10537353364) (lf 125356405981236) (lf 10537353364) (lf 10537353364)) (node (lf 125907840311491) (lf 8456585288) (lf 125907840311491) (lf 125907840311491)) (node (lf 15369789605) (lf 1130514570432561222) (lf 15369789605) (lf 15369789605)) (node (lf 3424615) (lf 8191183121224739258404) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1597575) (lf 954862086377865268) (lf 1597575) (lf 1597575)) (node (lf 783720904639398026) (lf 136354743648356) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5436465227) (lf 138002265882632) (lf 5436465227) (lf 5436465227)) (node (lf 2056371) (lf 792726996127137800) (lf 2056371) (lf 2056371))) (node (node (lf 647215) (lf 1035947767908483083) (lf 647215) (lf 647215)) (node (lf 12148170915) (lf 9150593965840568942644) (lf 12148170915) (lf 12148170915)) (node (lf 1761367) (lf 138001997414422) (lf 1761367) (lf 1761367)) (node (lf 3195149) (lf 7969885229540465754124) (lf 3195149) (lf 3195149))) (node (node (lf 84023517546408279781031942) (lf 981870486714122268) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 69823350956087) (lf 123153758814266) (lf 69823350956087) (lf 69823350956087)) (node (lf 69825498701911) (lf 1130512369261789222) (lf 69825498701911) (lf 69825498701911)) (node (lf 3350935) (lf 792726996127137814) (lf 3350935) (lf 3350935))) (node (node (lf 14966579355) (lf 12214845494) (lf 14966579355) (lf 14966579355)) (node (lf 98530627489893313900199942) (lf 1117004866230616140) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16040911015) (lf 1130534362850115672) (lf 16040911015) (lf 16040911015)) (node (lf 3375481) (lf 7969930279830390702118) (lf 3375481) (lf 3375481)))) (node (node (node (lf 10000375941) (lf 981884783653765174) (lf 10000375941) (lf 10000375941)) (node (lf 130304007577765) (lf 94566456180780) (lf 130304007577765) (lf 130304007577765)) (node (lf 16040714443) (lf 1130496974353940492) (lf 16040714443) (lf 16040714443)) (node (lf 8523800631) (lf 936853181466918920) (lf 8523800631) (lf 8523800631))) (node (node (lf 7600842271574581133446) (lf 126452897923174) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1098979476296319140) (lf 7896071254737473241142) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1108007568621101266) (lf 1130504671874973722) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 3162395) (lf 6272586620770541846548) (lf 3162395) (lf 3162395))) (node (node (lf 5973155861) (lf 9150548916650155622428) (lf 5973155861) (lf 5973155861)) (node (lf 4362592289) (lf 9150548936441364922432) (lf 4362592289) (lf 4362592289)) (node (lf 1008928926708973726) (lf 1130504673351368752) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3178833) (lf 972888576092618774) (lf 3178833) (lf 3178833))) (node (node (lf 11476967587) (lf 125357211287616) (lf 11476967587) (lf 11476967587)) (node (lf 44535120453641) (lf 1008923972731666518) (lf 44535120453641) (lf 44535120453641)) (node (lf 1630363545429098538) (lf 792714901499052040) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 810733704162213916) (lf 8191246182614638837816) (lf 810733704162213916) (lf 810733704162213916)))) (node (node (node (lf 106507) (lf 112159246352456) (lf 106507) (lf 106507)) (node (lf 7449468967) (lf 9150566939844758159404) (lf 7449468967) (lf 7449468967)) (node (lf 123709085556881) (lf 1130488178797658132) (lf 123709085556881) (lf 123709085556881)) (node (lf 1121531563521802424) (lf 1071971067906097160) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1204243) (lf 125354795368476) (lf 1204243) (lf 1204243)) (node (lf 105015642841255) (lf 981884782781349942) (lf 105015642841255) (lf 105015642841255)) (node (lf 6510288981) (lf 134703328296992) (lf 6510288981) (lf 6510288981)) (node (lf 3309863) (lf 7674674278363839266836) (lf 3309863) (lf 3309863))) (node (node (lf 87421711769747) (lf 117659287601196) (lf 87421711769747) (lf 87421711769747)) (node (lf 13624713411) (lf 112158642372680) (lf 13624713411) (lf 13624713411)) (node (lf 6778806339) (lf 1103490773108179006) (lf 6778806339) (lf 6778806339)) (node (lf 3440987) (lf 936849882931986464) (lf 3440987) (lf 3440987))) (node (node (lf 125905692565667) (lf 119860458373196) (lf 125905692565667) (lf 125905692565667)) (node (lf 99740291179273090748661770) (lf 1026943868799320160) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13503584176538181550126) (lf 101158828032008) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 1138746) (lf 7969930297422576746566) (lf 1138746) (lf 1138746))))) (node (node (node (node (lf 286739) (lf 16644104312) (lf 286739) (lf 286739)) (node (lf 1035923583015338118) (lf 123159932829786) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 114912724082885) (lf 137999849668616) (lf 114912724082885) (lf 114912724082885)) (node (lf 1666396739890462770) (lf 792723697592205320) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 112711552966797) (lf 981902375839809622) (lf 112711552966797) (lf 112711552966797)) (node (lf 11879702701) (lf 98964502806580) (lf 11879702701) (lf 11879702701)) (node (lf 1531272257522515988) (lf 16844587030) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3227907) (lf 765688905285763084) (lf 3227907) (lf 3227907))) (node (node (lf 99516339626117) (lf 819740902544556060) (lf 99516339626117) (lf 99516339626117)) (node (lf 105565532897460) (lf 112157300195386) (lf 105565532897460) (lf 105565532897460)) (node (lf 1558297154224275482) (lf 1130512369127571492) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3522869) (lf 114354578259990) (lf 3522869) (lf 3522869))) (node (node (lf 1302559) (lf 12080627764) (lf 1302559) (lf 1302559)) (node (lf 125907840311429) (lf 954875279644983372) (lf 125907840311429) (lf 125907840311429)) (node (lf 15369543845) (lf 1130522267014070342) (lf 15369543845) (lf 15369543845)) (node (lf 3457387) (lf 7674737337554715590692) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1335443) (lf 981883684142137396) (lf 1335443) (lf 1335443)) (node (lf 95668988559498) (lf 15436071014) (lf 95668988559498) (lf 95668988559498)) (node (lf 5302214727) (lf 138003205521416) (lf 5302214727) (lf 5302214727)) (node (lf 9224480056518695862450) (lf 882802288551657480) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1302673) (lf 119856096591962) (lf 1302673) (lf 1302673)) (node (lf 819754100241744018) (lf 1116991672091082804) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 52232641372183) (lf 134704670638102) (lf 52232641372183) (lf 52232641372183)) (node (lf 3162383) (lf 765693303332192276) (lf 3162383) (lf 3162383))) (node (node (lf 5972877333) (lf 85770363273244) (lf 5972877333) (lf 5972877333)) (node (lf 96114251527134608588390430) (lf 136347495776314) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 105784551419033653416149022) (lf 1130525563401519142) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3211591) (lf 882806686598234134) (lf 3211591) (lf 3211591))) (node (node (lf 4362346525) (lf 14630469690) (lf 4362346525) (lf 4362346525)) (node (lf 98531217821735768159698950) (lf 9150593983432754987092) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 127008828350631) (lf 76967961526280) (lf 127008828350631) (lf 127008828350631)) (node (lf 3506553) (lf 7674728336952530599984) (lf 3506553) (lf 3506553)))) (node (node (node (lf 13221666949) (lf 100064618856502) (lf 13221666949) (lf 13221666949)) (node (lf 1062946280693907596) (lf 1116987273641525292) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 8781650092566125297862) (lf 1103489670241091596) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16712130791) (lf 909834881834975240) (lf 16712130791) (lf 16712130791))) (node (node (lf 3288473613) (lf 136347898544139) (lf 3288473613) (lf 3288473613)) (node (lf 1098979476296204436) (lf 864791192469504054) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1777753) (lf 1130514567479771162) (lf 1777753) (lf 1777753)) (node (lf 3490077) (lf 7674539170375017906196) (lf 3490077) (lf 3490077))) (node (node (lf 5973155849) (lf 9150593952646429409308) (lf 5973155849) (lf 5973155849)) (node (lf 106115624272048) (lf 9150566950839874437184) (lf 106115624272048) (lf 106115624272048)) (node (lf 1843297) (lf 1130512369932877872) (lf 1843297) (lf 1843297)) (node (lf 3375445) (lf 1071975465952673814) (lf 3375445) (lf 3375445))) (node (node (lf 12013854883) (lf 12885934144) (lf 12013854883) (lf 12013854883)) (node (lf 48933166948361) (lf 117656200757334) (lf 48933166948361) (lf 48933166948361)) (node (lf 1941733) (lf 891794094777597960) (lf 1941733) (lf 1941733)) (node (lf 981870490002604060) (lf 7305793463174249873470) (lf 981870490002604060) (lf 981870490002604060)))) (node (node (node (lf 1155211) (lf 125353386082376) (lf 1155211) (lf 1155211)) (node (lf 12819243183) (lf 1026915281496997932) (lf 12819243183) (lf 12819243183)) (node (lf 1728595) (lf 1130494775867523092) (lf 1728595) (lf 1728595)) (node (lf 16779215084) (lf 666609712812425228) (lf 16779215084) (lf 16779215084))) (node (node (lf 3422773267) (lf 10470015004) (lf 3422773267) (lf 3422773267)) (node (lf 1107986675685277862) (lf 1116992771602710582) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 66526963769417) (lf 138002265882656) (lf 66526963769417) (lf 66526963769417)) (node (lf 3244331) (lf 7453367392674450538516) (lf 3244331) (lf 3244331))) (node (node (lf 8043492070650799079562) (lf 126455380754476) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 14161600707) (lf 1117009263874179144) (lf 14161600707) (lf 14161600707)) (node (lf 15369789603) (lf 1130522266477199422) (lf 15369789603) (lf 15369789603)) (node (lf 3162463) (lf 891820483057057824) (lf 3162463) (lf 3162463))) (node (node (lf 125905692565637) (lf 136353133035596) (lf 125905692565637) (lf 125905692565637)) (node (lf 120410416455883) (lf 1117015861346893920) (lf 120410416455883) (lf 120410416455883)) (node (lf 1958125) (lf 111055640641544) (lf 1958125) (lf 1958125)) (lf 1105992)))) (node (node (node (node (lf 1106053) (lf 864785690750451719) (lf 1106053) (lf 1106053)) (node (lf 1400875) (lf 14630764634) (lf 1400875) (lf 1400875)) (node (lf 130305886871693) (lf 134702522892296) (lf 130305886871693) (lf 130305886871693)) (node (lf 2007251) (lf 936838887815544840) (lf 2007251) (lf 2007251))) (node (node (lf 7527046286980976582794) (lf 1035945571099918422) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11879686289) (lf 918833288486420532) (lf 11879686289) (lf 11879686289)) (node (lf 119311307530437) (lf 138000520839190) (lf 119311307530437) (lf 119311307530437)) (node (lf 3318163) (lf 7969732107153134878732) (lf 3318163) (lf 3318163))) (node (node (lf 810733704834072708) (lf 1116978477548388380) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 136352328261812) (lf 981902372551442490) (lf 136352328261812) (lf 136352328261812)) (node (lf 122610245001371) (lf 1103500666968145956) (lf 122610245001371) (lf 122610245001371)) (node (lf 3391803) (lf 792723697592205334) (lf 3391803) (lf 3391803))) (node (node (lf 6375612447) (lf 112162400469046) (lf 6375612447) (lf 6375612447)) (node (lf 1026932878448541828) (lf 8412724216084984234060) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 61029808136231) (lf 1130534361642156102) (lf 61029808136231) (lf 61029808136231)) (node (lf 3309935) (lf 8191327236412815376420) (lf 3309935) (lf 3309935)))) (node (node (node (lf 872488965) (lf 98964502642699) (lf 872488965) (lf 872488965)) (node (lf 24741897609229) (lf 9150395803058917769260) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449731143) (lf 1130484879725854732) (lf 7449731143) (lf 7449731143)) (node (lf 2007221) (lf 855785088431357960) (lf 2007221) (lf 2007221))) (node (node (lf 1433739) (lf 1117015860944044043) (lf 1433739) (lf 1433739)) (node (lf 1387139475112869924) (lf 963870381587251254) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 122610110882003) (lf 134706147213334) (lf 122610110882003) (lf 122610110882003)) (node (lf 3293455) (lf 891794094777614356) (lf 3293455) (lf 3293455))) (node (node (lf 3825393673) (lf 918820094346887196) (lf 3825393673) (lf 3825393673)) (node (lf 105565935550638) (lf 963875879145504832) (lf 105565935550638) (lf 105565935550638)) (node (lf 123710025195727) (lf 1130507971483648042) (lf 123710025195727) (lf 123710025195727)) (node (lf 3342663) (lf 972881979022753814) (lf 3342663) (lf 3342663))) (node (node (lf 87046201075363972919820304) (lf 16643981370) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1035941177349128326) (lf 116556689129556) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1892581) (lf 882782497342062600) (lf 1892581) (lf 1892581)) (node (lf 3416479) (lf 8781623053369664536624) (lf 3416479) (lf 3416479)))) (node (node (node (lf 188423) (lf 119852807700491) (lf 188423) (lf 188423)) (node (lf 3288719403) (lf 8412634126500250615852) (lf 3288719403) (lf 3288719403)) (node (lf 12396576851988690042896) (lf 1130514566540247052) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 16577781943) (lf 1071964470836232200) (lf 16577781943) (lf 16577781943))) (node (node (lf 5435957257) (lf 10469457948) (lf 5435957257) (lf 5435957257)) (node (lf 34638307581975) (lf 9150503894947532996662) (lf 34638307581975) (lf 34638307581975)) (node (lf 5973401685) (lf 1130534358689366042) (lf 5973401685) (lf 5973401685)) (node (lf 3293473) (lf 882786895388737556) (lf 3293473) (lf 3293473))) (node (node (lf 32437539397651) (lf 85770363551772) (lf 32437539397651) (lf 32437539397651)) (node (lf 12953518256) (lf 1008911878103760960) (lf 12953518256) (lf 12953518256)) (node (lf 123710025179345) (lf 1130522265537675312) (lf 123710025179345) (lf 123710025179345)) (node (lf 3490133) (lf 891797393312579610) (lf 3490133) (lf 3490133))) (node (node (lf 8338730055520019054755) (lf 14630469704) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12101460473106039095304) (lf 9150593986731289870426) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 15906676909) (lf 999880487445102600) (lf 15906676909) (lf 15906676909)) (node (lf 11543085063) (lf 8191246185913173721150) (lf 11543085063) (lf 11543085063)))) (node (node (node (lf 1155085) (lf 963882479503720524) (lf 1155085) (lf 1155085)) (node (lf 16040452267) (lf 7822239241346715402292) (lf 16040452267) (lf 16040452267)) (node (lf 14430150867) (lf 1130507970007253012) (lf 14430150867) (lf 14430150867)) (node (lf 69826438225983) (lf 7305577262904345001996) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 14161191059) (lf 8043555121041219354652) (lf 14161191059) (lf 14161191059)) (node (lf 3825655861) (lf 981890277923356730) (lf 3825655861) (lf 3825655861)) (node (lf 123709622509781) (lf 138003205521440) (lf 123709622509781) (lf 123709622509781)) (node (lf 3457325) (lf 7969885233938512265236) (lf 3457325) (lf 3457325))) (node (node (lf 1286173) (lf 100067638165556) (lf 1286173) (lf 1286173)) (node (lf 8338874188302428700867) (lf 1117010363385823304) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1876069) (lf 1130512371275055172) (lf 1876069) (lf 1876069)) (node (lf 3375461) (lf 936857579513495584) (lf 3375461) (lf 3375461))) (node (node (lf 1026915284114751620) (lf 123159530176596) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 927853687049044106) (lf 136347898544234) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 16040730801) (lf 84664543035400) (lf 16040730801) (lf 16040730801)) (lf 14228217940)))) (node (node (node (node (lf 1597573) (lf 94567329153068) (lf 1597573) (lf 1597573)) (node (lf 90068884478223274941366282) (lf 136354475212896) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1062963875027697804) (lf 138001863180296) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 2023635) (lf 882796790993436680) (lf 2023635) (lf 2023635))) (node (node (lf 385041) (lf 117657073336406) (lf 385041) (lf 385041)) (node (lf 3691421747) (lf 954862085505450036) (lf 3691421747) (lf 3691421747)) (node (lf 1098997070630109380) (lf 138001460477974) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3449251) (lf 7453313345080875483148) (lf 3449251) (lf 3449251))) (node (node (lf 7822230220957683957892) (lf 9150449837458353291292) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1414162721943142426) (lf 1035947767908483130) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1126020317460381850) (lf 1130500274633703462) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3522875) (lf 828753594659684374) (lf 3522875) (lf 3522875))) (node (node (lf 4228112407) (lf 125356540198966) (lf 4228112407) (lf 4228112407)) (node (lf 1630279) (lf 1026932873683042380) (lf 1630279) (lf 1630279)) (node (lf 16040911075) (lf 1130534361910591562) (lf 16040911075) (lf 16040911075)) (node (lf 3391859) (lf 7969876236634862157862) (lf 3391859) (lf 3391859)))) (node (node (node (lf 2483134469) (lf 100064618414134) (lf 2483134469) (lf 2483134469)) (node (lf 97318390292645) (lf 864785690750566444) (lf 97318390292645) (lf 97318390292645)) (node (lf 14966989007) (lf 137998104789004) (lf 14966989007) (lf 14966989007)) (node (lf 8121147479) (lf 972878680487821320) (lf 8121147479) (lf 8121147479))) (node (node (lf 1695879) (lf 1117018060974129252) (lf 1695879) (lf 1695879)) (node (lf 101716973740197) (lf 1116992771199549494) (lf 101716973740197) (lf 101716973740197)) (node (lf 135804250415303) (lf 1130493676758532122) (lf 135804250415303) (lf 135804250415303)) (node (lf 3277079) (lf 999880487445118996) (lf 3277079) (lf 3277079))) (node (node (lf 3825475605) (lf 9150539909450900865052) (lf 3825475605) (lf 3825475605)) (node (lf 105015575691422) (lf 918839885556187200) (lf 105015575691422) (lf 105015575691422)) (node (lf 122610245099727) (lf 1130517867088445482) (lf 122610245099727) (lf 122610245099727)) (node (lf 3260747) (lf 999906875724562454) (lf 3260747) (lf 3260747))) (node (node (lf 2886000675) (lf 116561118134336) (lf 2886000675) (lf 2886000675)) (node (lf 44535120453701) (lf 9150566962934502342742) (lf 44535120453701) (lf 44535120453701)) (node (lf 16644882660) (lf 693635708220506120) (lf 16644882660) (lf 16644882660)) (node (lf 3539327) (lf 7969876246530466807864) (lf 3539327) (lf 3539327)))) (node (node (node (lf 1630343) (lf 9329164346) (lf 1630343) (lf 1630343)) (node (lf 3154468903) (lf 9150539918246993887276) (lf 3154468903) (lf 3154468903)) (node (lf 123709085573325) (lf 1130534357749841932) (lf 123709085573325) (lf 123709085573325)) (node (lf 1693419988264353848) (lf 1071965570347876360) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 11879456909) (lf 116558702215196) (lf 11879456909) (lf 11879456909)) (node (lf 93696104703966975552176150) (lf 8486457137089800208438) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 5973401673) (lf 138000520839200) (lf 5973401673) (lf 5973401673)) (node (lf 3162407) (lf 999880487445200916) (lf 3162407) (lf 3162407))) (node (node (lf 85231410240267290920763402) (lf 11543199788) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 5033746499) (lf 105561572851776) (lf 5033746499) (lf 5033746499)) (node (lf 123709958062288) (lf 1130512370469748792) (lf 123709958062288) (lf 123709958062288)) (node (lf 3424599) (lf 828753594659684384) (lf 3424599) (lf 3424599))) (node (node (lf 55528894275619) (lf 868424) (lf 55528894275619) (lf 55528894275619)) (node (lf 58829979623499) (lf 1117012562409242714) (lf 58829979623499) (lf 58829979623499)) (node (lf 61030076833871) (lf 90162369576968) (lf 61030076833871) (lf 61030076833871)) (node (lf 12080021515) (lf 7969885260326791331908) (lf 12080021515) (lf 12080021515)))) (node (node (node (lf 81000834017446539126980612) (lf 112157300195339) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8781505959783715651750) (lf 8265006135112823734324) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14698602707) (lf 1130512368053829652) (lf 14698602707) (lf 14698602707)) (node (lf 1040449) (lf 765688905285681164) (lf 1040449) (lf 1040449))) (node (node (lf 1220629) (lf 8486313007608072929308) (lf 1220629) (lf 1220629)) (node (lf 4362543157) (lf 105561572507706) (lf 4362543157) (lf 4362543157)) (node (lf 1117015867454570708) (lf 1130494776941264932) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3244337) (lf 7969930269934786052116) (lf 3244337) (lf 3244337))) (node (node (lf 18143888187405) (lf 116560312827956) (lf 18143888187405) (lf 18143888187405)) (node (lf 55531042054213) (lf 119855223881800) (lf 55531042054213) (lf 55531042054213)) (node (lf 1603336999258325028) (lf 1130522266879852612) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3506533) (lf 999917870841004064) (lf 3506533) (lf 3506533))) (node (node (lf 1368103) (lf 14228111444) (lf 1368103) (lf 1368103)) (node (lf 1679437) (lf 16441851912) (lf 1679437) (lf 1679437)) (node (lf 1712305) (lf 101158828113928) (lf 1712305) (lf 1712305)) (lf 15033491552))))) (node (node (node (node (node (lf 286727) (lf 15436144742) (lf 286727) (lf 286727)) (node (lf 127005875298467) (lf 14362165334) (lf 127005875298467) (lf 127005875298467)) (node (lf 1495239061920104516) (lf 134701180551176) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 811091) (lf 118753161641992) (lf 811091) (lf 811091))) (node (node (lf 112711552868493) (lf 116556688949259) (lf 112711552868493) (lf 112711552868493)) (node (lf 1369129474381430800) (lf 954862082686779444) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 1744981) (lf 1130534358286712852) (lf 1744981) (lf 1744981)) (node (lf 3187075) (lf 7231817308207136849932) (lf 3187075) (lf 3187075))) (node (node (lf 99516339626131) (lf 7822239228152575868956) (lf 99516339626131) (lf 99516339626131)) (node (lf 136901614297269) (lf 8456306746) (lf 136901614297269) (lf 136901614297269)) (node (lf 1794139) (lf 1103489671851704356) (lf 1794139) (lf 1794139)) (node (lf 3424565) (lf 104457765650454) (lf 3424565) (lf 3424565))) (node (node (lf 10537353356) (lf 126455917625396) (lf 10537353356) (lf 10537353356)) (node (lf 125908377182403) (lf 136347898544200) (lf 125908377182403) (lf 125908377182403)) (node (lf 125909316706469) (lf 1103496271203270726) (lf 125909316706469) (lf 125909316706469)) (node (lf 3359083) (lf 7305793448880598712356) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1204363) (lf 963869282075574283) (lf 1204363) (lf 1204363)) (node (lf 783720904639398026) (lf 15301853284) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5436465223) (lf 134704133701640) (lf 5436465223) (lf 5436465223)) (node (lf 1859795) (lf 828755793682972680) (lf 1859795) (lf 1859795))) (node (node (lf 81605370723245044590002182) (lf 119853881704459) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12148170899) (lf 1008905281033994292) (lf 12148170899) (lf 12148170899)) (node (lf 52232775720983) (lf 138002265882646) (lf 52232775720983) (lf 52232775720983)) (node (lf 3244301) (lf 8781559983183671934988) (lf 3244301) (lf 3244301))) (node (node (lf 2214780949) (lf 1035913683047874588) (lf 2214780949) (lf 2214780949)) (node (lf 69823216705591) (lf 126450951569466) (lf 69823216705591) (lf 69823216705591)) (node (lf 52232909938767) (lf 1130514568285077542) (lf 52232909938767) (lf 52232909938767)) (node (lf 3547567) (lf 972870983906312214) (lf 3547567) (lf 3547567))) (node (node (lf 14966841503) (lf 12885426234) (lf 14966841503) (lf 14966841503)) (node (lf 98531217785703672605851654) (lf 8265105231896812109908) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16577781959) (lf 1130534363252768862) (lf 16577781959) (lf 16577781959)) (node (lf 3408249) (lf 7969786166841337839658) (lf 3408249) (lf 3408249)))) (node (node (node (lf 11074117765) (lf 1008906381418037302) (lf 11074117765) (lf 11074117765)) (node (lf 130304007577741) (lf 864785693569187884) (lf 130304007577741) (lf 130304007577741)) (node (lf 14966972615) (lf 1130500272888872972) (lf 14966972615) (lf 14966972615)) (node (lf 7986798679) (lf 972881979022753800) (lf 7986798679) (lf 7986798679))) (node (node (lf 1187857) (lf 126452293746699) (lf 1187857) (lf 1187857)) (node (lf 1098979476296319124) (lf 8043645207327418089526) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1108004270019068102) (lf 1130507970409906202) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3195163) (lf 7010456383720266088468) (lf 3195163) (lf 3195163))) (node (node (lf 3825475593) (lf 963856090620674076) (lf 3825475593) (lf 3825475593)) (node (lf 35737953509409) (lf 963875881829974080) (lf 35737953509409) (lf 35737953509409)) (node (lf 1008928926708908190) (lf 1130507971886301232) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3211601) (lf 972891874627551254) (lf 3211601) (lf 3211601))) (node (node (lf 12013838499) (lf 126456722931776) (lf 12013838499) (lf 12013838499)) (node (lf 48933166964745) (lf 1026938371241181270) (lf 48933166964745) (lf 48933166964745)) (node (lf 1630363545428901930) (lf 828743699054886920) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 819740903416971292) (lf 7674755362948341383224) (lf 819740903416971292) (lf 819740903416971292)))) (node (node (node (lf 221195) (lf 117656804573256) (lf 221195) (lf 221195)) (node (lf 7449600047) (lf 9150593961442522431532) (lf 7449600047) (lf 7449600047)) (node (lf 14027432081) (lf 134700106776596) (lf 14027432081) (lf 14027432081)) (node (lf 2056411) (lf 999917870841004040) (lf 2056411) (lf 2056411))) (node (node (lf 1543675923) (lf 126454307012636) (lf 1543675923) (lf 1543675923)) (node (lf 855785096552530086) (lf 1008906380545622070) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 66526426865737) (lf 138001863180320) (lf 66526426865737) (lf 66526426865737)) (node (lf 3326247) (lf 7969822183543728963604) (lf 3326247) (lf 3326247))) (node (node (lf 120407194837147) (lf 119858310889516) (lf 120407194837147) (lf 120407194837147)) (node (lf 14161584323) (lf 963886874261880904) (lf 14161584323) (lf 14161584323)) (node (lf 7181492323) (lf 1130512370872401982) (lf 7181492323) (lf 7181492323)) (node (lf 3473755) (lf 972878680487821344) (lf 3473755) (lf 3473755))) (node (node (lf 125906229436579) (lf 125358016593996) (lf 125906229436579) (lf 125906229436579)) (node (lf 99740291233317385855918090) (lf 1035951068054077536) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 16040911055) (lf 104457765568520) (lf 16040911055) (lf 16040911055)) (node (lf 12886007872) (lf 8191291226307494019142) (lf 12886007872) (lf 12886007872))))) (node (node (node (node (lf 548883) (lf 16644137080) (lf 548883) (lf 548883)) (node (lf 1035927981061849222) (lf 126458467762266) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 114912724082829) (lf 138000118136840) (lf 114912724082829) (lf 114912724082829)) (node (lf 2023669) (lf 828752495148040200) (lf 2023669) (lf 2023669))) (node (node (lf 6346382602072256233604) (lf 1008923973335646294) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12953460911) (lf 7822338320538517733428) (lf 12953460911) (lf 12953460911)) (node (lf 12544182333624451366932) (lf 137999715434518) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3252619) (lf 855760899175350284) (lf 3252619) (lf 3252619))) (node (node (lf 117108525670533) (lf 864776894657544220) (lf 117108525670533) (lf 117108525670533)) (node (lf 1116998273120780468) (lf 1117004865827602490) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1558297154224209946) (lf 1130514568150859812) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3359031) (lf 118753161642006) (lf 3359031) (lf 3359031))) (node (node (lf 2214846491) (lf 12214288438) (lf 2214846491) (lf 2214846491)) (node (lf 125908377182341) (lf 9150548943038434689100) (lf 125908377182341) (lf 125908377182341)) (node (lf 130307497435301) (lf 1103503967784779846) (lf 130307497435301) (lf 130307497435301)) (node (lf 3506539) (lf 7969885242734605287460) (lf 3506539) (lf 3506539)))) (node (node (node (lf 1597587) (lf 1026919677798285323) (lf 1597587) (lf 1597587)) (node (lf 1417261) (lf 16643981418) (lf 1417261) (lf 1417261)) (node (lf 6375989323) (lf 134705073340424) (lf 6375989323) (lf 6375989323)) (node (lf 2040053) (lf 891809487940616200) (lf 2040053) (lf 2040053))) (node (node (lf 1433745) (lf 1026943869403299936) (lf 1433745) (lf 1433745)) (node (lf 1482805) (lf 864791188308705334) (lf 1482805) (lf 1482805)) (node (lf 65426780905495) (lf 138003205521430) (lf 65426780905495) (lf 65426780905495)) (node (lf 3211535) (lf 828743699054903316) (lf 3211535) (lf 3211535))) (node (node (lf 2214780937) (lf 7896125283639350624284) (lf 2214780937) (lf 2214780937)) (node (lf 96114251522628260181950494) (lf 8456585274) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 105785658228184424664121374) (lf 1130534359494672422) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3227975) (lf 891813885987192854) (lf 3227975) (lf 3227975))) (node (node (lf 6509830173) (lf 15033172026) (lf 6509830173) (lf 6509830173)) (node (lf 127008023044291) (lf 1008922873220038740) (lf 127008023044291) (lf 127008023044291)) (node (lf 131407143297191) (lf 738667307118723080) (lf 131407143297191) (lf 131407143297191)) (node (lf 3539321) (lf 7969876242132420296752) (lf 3539321) (lf 3539321)))) (node (node (node (lf 13221798021) (lf 105557411708939) (lf 13221798021) (lf 13221798021)) (node (lf 1062944631225090188) (lf 94566456295468) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1712209) (lf 1130511268005314572) (lf 1712209) (lf 1712209)) (node (lf 16712130775) (lf 936856480001851400) (lf 16712130775) (lf 16712130775))) (node (node (lf 5435957261) (lf 94568469331996) (lf 5435957261) (lf 5435957261)) (node (lf 1499191) (lf 954863182198407222) (lf 1499191) (lf 1499191)) (node (lf 53332287348821) (lf 1130517866014703642) (lf 53332287348821) (lf 53332287348821)) (node (lf 3178785) (lf 765693303332274196) (lf 3178785) (lf 3178785))) (node (node (lf 10330573028833030750228) (lf 1008892086894460956) (lf 10330573028833030750228) (lf 10330573028833030750228)) (node (lf 12953567416) (lf 981890280339488832) (lf 12953567416) (lf 12953567416)) (node (lf 53332690018385) (lf 1130514568956166192) (lf 53332690018385) (lf 53332690018385)) (node (lf 3391829) (lf 765696601867157530) (lf 3391829) (lf 3391829))) (node (node (lf 15235080355) (lf 13690830920) (lf 15235080355) (lf 15235080355)) (node (lf 48933703852041) (lf 1117010363788755030) (lf 48933703852041) (lf 48933703852041)) (node (lf 1941709) (lf 909808493555515400) (lf 1941709) (lf 1941709)) (node (lf 1116978477548142599) (lf 7969876249829001691198) (lf 1116978477548142599) (lf 1116978477548142599)))) (node (node (node (lf 1269899) (lf 7114129419) (lf 1269899) (lf 1269899)) (node (lf 16040468655) (lf 1116987273641803820) (lf 16040468655) (lf 16040468655)) (node (lf 5839167571) (lf 1130496974890811412) (lf 5839167571) (lf 5839167571)) (node (lf 8523735135) (lf 6272559594774731063308) (lf 8523735135) (lf 8523735135))) (node (node (lf 5570256915) (lf 774704901707366428) (lf 5570256915) (lf 5570256915)) (node (lf 1107989974287311014) (lf 105557948629050) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 6510288969) (lf 134704133701664) (lf 6510288969) (lf 6510288969)) (node (lf 3309867) (lf 7674728321559367811092) (lf 3309867) (lf 3309867))) (node (node (lf 981871590655615114) (lf 11543593004) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 15235342531) (lf 116556688949320) (lf 15235342531) (lf 15235342531)) (node (lf 15504007363) (lf 1130525565012131902) (lf 15504007363) (lf 15504007363)) (node (lf 3277151) (lf 936856480001851424) (lf 3277151) (lf 3277151))) (node (node (lf 125906229436549) (lf 13691240524) (lf 125906229436549) (lf 125906229436549)) (node (lf 120410416439491) (lf 1035953267077333092) (lf 120410416439491) (lf 120410416439491)) (node (lf 16040960209) (lf 114354578178056) (lf 16040960209) (lf 16040960209)) (lf 1138760)))) (node (node (node (node (lf 1138821) (lf 918828887084204043) (lf 1138821) (lf 1138821)) (node (lf 58827831877675) (lf 125359358771296) (lf 58827831877675) (lf 58827831877675)) (node (lf 114912724033677) (lf 138001057775624) (lf 114912724033677) (lf 114912724033677)) (node (lf 2007219) (lf 972867685371379720) (lf 2007219) (lf 2007219))) (node (node (lf 7527046286980775231620) (lf 1117010364392734806) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12953460881) (lf 8265096207105371308084) (lf 12953460881) (lf 12953460881)) (node (lf 119311307530389) (lf 134702522892310) (lf 119311307530389) (lf 119311307530389)) (node (lf 3326211) (lf 7969759128750899150860) (lf 3326211) (lf 3326211))) (node (node (lf 954848892909928580) (lf 85770363158556) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 34638576050203) (lf 1008923970718318650) (lf 34638576050203) (lf 34638576050203)) (node (lf 1126021967331868874) (lf 1130525563267301412) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3440955) (lf 828752495148040214) (lf 3440955) (lf 3440955))) (node (node (lf 2080595991) (lf 116560447045686) (lf 2080595991) (lf 2080595991)) (node (lf 1026937276495052932) (lf 9150593979034708475980) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 13208400242012121219142) (lf 1130517869235929162) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3342703) (lf 7231952430489609371686) (lf 3342703) (lf 3342703)))) (node (node (node (lf 2483101701) (lf 100059450884107) (lf 2483101701) (lf 2483101701)) (node (lf 26941055082509) (lf 810742499382820908) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449862223) (lf 137998104707084) (lf 7449862223) (lf 7449862223)) (node (lf 2023543) (lf 882806686598234120) (lf 2023543) (lf 2023543))) (node (node (lf 1695883) (lf 123154363039840) (lf 1695883) (lf 1695883)) (node (lf 1387139475112869908) (lf 981884780365168694) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 119311441748167) (lf 138004682096662) (lf 119311441748167) (lf 119311441748167)) (node (lf 3326223) (lf 909808493555531796) (lf 3326223) (lf 3326223))) (node (node (lf 5972877321) (lf 7896161312436369653788) (lf 5972877321) (lf 5972877321)) (node (lf 105565935550622) (lf 1116998268757803072) (lf 105565935550622) (lf 105565935550622)) (node (lf 123710025195679) (lf 1130511270018580522) (lf 123710025195679) (lf 123710025195679)) (node (lf 3457353) (lf 891820483057057814) (lf 3457353) (lf 3457353))) (node (node (lf 1335331) (lf 1032250) (lf 1335331) (lf 1335331)) (node (lf 1035945575395639430) (lf 1117009264277127252) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16711999717) (lf 909804095508938760) (lf 16711999717) (lf 16711999717)) (node (lf 3383707) (lf 7305793459875714990136) (lf 3383707) (lf 3383707)))) (node (node (node (lf 319495) (lf 119856096297018) (lf 319495) (lf 319495)) (node (lf 3288719399) (lf 918828889097732140) (lf 3288719399) (lf 3288719399)) (node (lf 12396644407632502292496) (lf 1103496267310956556) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 16577650871) (lf 936857579513495560) (lf 16577650871) (lf 16577650871))) (node (node (lf 3288604689) (lf 105563585773596) (lf 3288604689) (lf 3288604689)) (node (lf 65424633159703) (lf 918834387998048310) (lf 65424633159703) (lf 65424633159703)) (node (lf 53332287348809) (lf 137999715434528) (lf 53332287348809) (lf 53332287348809)) (node (lf 3326241) (lf 891794094777696276) (lf 3326241) (lf 3326241))) (node (node (lf 50029725442067) (lf 1116978477951549468) (lf 50029725442067) (lf 50029725442067)) (node (lf 1597507) (lf 1026926276613275712) (lf 1597507) (lf 1597507)) (node (lf 123709958062288) (lf 1130525564072607792) (lf 123709958062288) (lf 123709958062288)) (node (lf 3539285) (lf 7453250302382673575962) (lf 3539285) (lf 3539285))) (node (node (lf 1351717) (lf 15033172040) (lf 1351717) (lf 1351717)) (node (lf 1663051) (lf 1026940570264436826) (lf 1663051) (lf 1663051)) (node (lf 15906480301) (lf 1071938082556772360) (lf 15906480301) (lf 15906480301)) (node (lf 11543085067) (lf 7969930293024530235454) (lf 11543085067) (lf 11543085067)))) (node (node (node (lf 42334217805837) (lf 981896874993221643) (lf 42334217805837) (lf 42334217805837)) (node (lf 12819226791) (lf 819754096684089396) (lf 12819226791) (lf 12819226791)) (node (lf 14698586323) (lf 1103489670777962516) (lf 14698586323) (lf 14698586323)) (node (lf 14093884494345342271550) (lf 7453151215494289850380) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 12013756563) (lf 9150359765465805717532) (lf 12013756563) (lf 12013756563)) (node (lf 66524279136309) (lf 1008911876090232890) (lf 66524279136309) (lf 66524279136309)) (node (lf 136903762043093) (lf 134705073340448) (lf 136903762043093) (lf 136903762043093)) (node (lf 3506477) (lf 8191246162823429537812) (lf 3506477) (lf 3506477))) (node (node (lf 18143888236565) (lf 105565196386356) (lf 18143888236565) (lf 18143888236565)) (node (lf 1613893) (lf 117656200593480) (lf 1613893) (lf 1613893)) (node (lf 195719848542276) (lf 1103496271069052996) (lf 195719848542276) (lf 195719848542276)) (node (lf 3391845) (lf 972886377069330464) (lf 3391845) (lf 3391845))) (node (node (lf 1026919682161262724) (lf 125358553464916) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 981897982156300426) (lf 137998104625160) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 1941713) (lf 972862187813158920) (lf 1941713) (lf 1941713)) (lf 14362402902)))) (node (node (node (node (lf 1138823) (lf 819754097556504628) (lf 1138823) (lf 1138823)) (node (lf 90068884532267570048622602) (lf 15033417824) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1062962225558880396) (lf 134703462531080) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2023603) (lf 891803990382395400) (lf 2023603) (lf 2023603))) (node (node (lf 253959) (lf 1008926169741606923) (lf 253959) (lf 253959)) (node (lf 3959857203) (lf 963869284760207412) (lf 3959857203) (lf 3959857203)) (node (lf 1098997070630109332) (lf 134703328296982) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 3178761) (lf 7674674273965792755724) (lf 3178761) (lf 3178761))) (node (node (lf 954862087519248516) (lf 864776898818342940) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1564735) (lf 119853881704506) (lf 1564735) (lf 1564735)) (node (lf 1826911) (lf 1130504672680280102) (lf 1826911) (lf 1826911)) (node (lf 3211583) (lf 882796790993436694) (lf 3211583) (lf 3211583))) (node (node (lf 6375596055) (lf 126456051843126) (lf 6375596055) (lf 6375596055)) (node (lf 47834058006599) (lf 1035940072937799756) (lf 47834058006599) (lf 47834058006599)) (node (lf 15504007367) (lf 1103500669920936016) (lf 15504007367) (lf 15504007367)) (node (lf 3473779) (lf 7674737338654227218470) (lf 3473779) (lf 3473779)))) (node (node (node (lf 4630618117) (lf 918834388602028086) (lf 4630618117) (lf 4630618117)) (node (lf 97318390292621) (lf 1035922479140782124) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040730831) (lf 1103472078054785036) (lf 16040730831) (lf 16040730831)) (node (lf 8121147447) (lf 999900278654697480) (lf 8121147447) (lf 8121147447))) (node (node (lf 1433759) (lf 1117018059967332363) (lf 1433759) (lf 1433759)) (node (lf 101716973740181) (lf 100064014319670) (lf 101716973740181) (lf 101716973740181)) (node (lf 122609976631495) (lf 1130494776270176282) (lf 122609976631495) (lf 122609976631495)) (node (lf 3293463) (lf 1071938082556788756) (lf 3293463) (lf 3293463))) (node (node (lf 5972959253) (lf 954848891365916700) (lf 5972959253) (lf 5972959253)) (node (lf 1581121) (lf 7896161332227578953792) (lf 1581121) (lf 1581121)) (node (lf 122610245099679) (lf 1130522265135022122) (lf 122610245099679) (lf 122610245099679)) (node (lf 3342667) (lf 936857579513495574) (lf 3342667) (lf 3342667))) (node (node (lf 3422871587) (lf 117660629778496) (lf 3422871587) (lf 3422871587)) (node (lf 48933166964805) (lf 981902374967394390) (lf 48933166964805) (lf 48933166964805)) (node (lf 61030076604459) (lf 81366008102920) (lf 61030076604459) (lf 61030076604459)) (node (lf 123154362793995) (lf 8191237175415384080440) (lf 123154362793995) (lf 123154362793995)))) (node (node (node (lf 1140924421) (lf 1026926277485690944) (lf 1140924421) (lf 1140924421)) (node (lf 4228243499) (lf 954857687458938924) (lf 4228243499) (lf 4228243499)) (node (lf 14027448525) (lf 134700106694676) (lf 14027448525) (lf 14027448525)) (node (lf 16712130777) (lf 936859778536783880) (lf 16712130777) (lf 16712130777))) (node (node (lf 14026940557) (lf 117658213859356) (lf 14026940557) (lf 14026940557)) (node (lf 105015777091763) (lf 954863185017077814) (lf 105015777091763) (lf 105015777091763)) (node (lf 8120901719) (lf 134702522892320) (lf 8120901719) (lf 8120901719)) (node (lf 3211559) (lf 7969732111551181389844) (lf 3211559) (lf 3211559))) (node (node (lf 85232590831888008332066826) (lf 105564659515436) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 5570617411) (lf 1116998269160849472) (lf 5570617411) (lf 5570617411)) (node (lf 15101264080) (lf 1130517868027969592) (lf 15101264080) (lf 15101264080)) (node (lf 3490135) (lf 855785088431357984) (lf 3490135) (lf 3490135))) (node (node (lf 55528894341157) (lf 16643981384) (lf 55528894341157) (lf 55528894341157)) (node (lf 58829979639883) (lf 119855224012890) (lf 58829979639883) (lf 58829979639883)) (node (lf 69826438324303) (lf 91262015422472) (lf 69826438324303) (lf 69826438324303)) (node (lf 12080734260) (lf 7969930296323065118788) (lf 12080734260) (lf 12080734260)))) (node (node (node (lf 81000834017453136398098442) (lf 1117004866834595916) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1450033) (lf 8486367063997741006900) (lf 1450033) (lf 1450033)) (node (lf 14430134467) (lf 1130514567077117972) (lf 14430134467) (lf 14430134467)) (node (lf 991329) (lf 792710503452557324) (lf 991329) (lf 991329))) (node (node (lf 3557007381) (lf 9150395794262824747036) (lf 3557007381) (lf 3557007381)) (node (lf 66524816023605) (lf 119852807815226) (lf 66524816023605) (lf 66524816023605)) (node (lf 123159866687700) (lf 1130496975964553252) (lf 123159866687700) (lf 123159866687700)) (node (lf 3309873) (lf 8781623037976501747732) (lf 3309873) (lf 3309873))) (node (node (lf 1279039888305635348) (lf 117659824472116) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 55531042086981) (lf 1117015860944044104) (lf 55531042086981) (lf 55531042086981)) (node (lf 195719848296484) (lf 1130525565414785092) (lf 195719848296484) (lf 195719848296484)) (node (lf 3539301) (lf 7969759141945038684196) (lf 3539301) (lf 3539301))) (node (node (lf 10846928735012479320070) (lf 119861129461846) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 44535388921925) (lf 16844505096) (lf 44535388921925) (lf 44535388921925)) (node (lf 130857723101360) (lf 104457765650440) (lf 130857723101360) (lf 130857723101360)) (lf 15033524320))))))
set_option maxRecDepth 524288 in
private def p35520 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x33746618c471a0234c46ab8d4f02f2142411a88f48c8b015416c8645103208c41198c408c8b015432242d9830e199c6228cff1982336c69d8d41046e05e428488f4801302cc83c82d91925001e13b805b0012070c531800904ee421c85f818d034e068c0034349826a3012003c06d215a42d40e1804700b608346a2825b0b5616d40fa822f000e0154863834919f2364421a90c4a18f33840978c16869310dc02a825b216a431460280d3069241d2862c0d7068e41d2003cc8d193232cc06b8347086e001a861c6bb21831e8c3584d4599ba32540988d44a17f09dc82d50bd84b642cc83a46ff8d2a1bfa85dd0b919a6067c64450b9832e066c65946e9800a0e9a003c25b0cce0a0483a86f9000e015402c868719263294374901b043a42de2df8ca6a16b019c0348cc0a167036c0698c28801309dc0048339067a0b841aa50af9982065c6494009801220566478cd7025e3022004c0090133337464a812f18250026843827700da42b400490af0376068c0d3818d018219a4125805b0462298c04c8355066a0b3c40a409980da199c04c80d701b62064678907f19d9205613080690cce205465d8c8d19f203ac02a84371032029c67686b120361a3c67586bb216312b4092481584c201a485886f90d0e1ab4374821d21660d1c40a8a490bbe029a859cc991ac2015421b80a6a163098414150af9926336c68481311a65342613b805b14c70b84105481984c201a433384310b7e298c10e86eb0d161abc05380d71976142467c42d9805a422c01886670182069c1fd8c95191e32246538cb3046216fc2848a628013006c334827700da42b4125805b210e189430882d905c2081c162869b10321c446498a2301260ff400480c120b5288e056905a801301b4018866707f600b48458277215a33040cb801b00b6023c0628175034e002240cc69b0062006c03686690c4218444c485ff01be024c22f8417076a27742c8881903be288a40ccd0918120f046864711842e26dc2ed89b08d3725bc4b985db12d90b66016908b0062006c334827700da42b412581fd0cce0c7c19a9065067a0cfc049808f018206340d383fd02ea0fec1aa82f305b232546498c8d1966323c6448ca704b601a406b84370a1208c440c907485b319a41258055001219142df82d91341191613080691a9e343c6768d9b0462035c21b907485b3199c2df896f1366284451882a10c8a0b64388869b0e2a0c6c2848d170462355a004ccdb1a6233046a08d3b01ae096c03380eb086e142400450ad839608b2855c1bb00d2105c2078d811b3a010c1ad8012a1530d2c853c2e106694296167833f2139428e80a8280a143095c02b80a720ea1ac419f868f066a1b8416781fea13f09dc176509d850240540ff509b8f661b1a84cc669212f0934128807104e642560e2822ca1271a1c3a284549fff0ff4333901b0826103c6ca8d811b4601642138359077a1b246d384430a8e152c2a684a51ffd1cf63d8872a8d93109c02c819b014e1ab435886870d1e1d1439784530a420e92348c7b30d5d00260af86c70d921a2c34886af0e7a029c00483e2a123199c0b7c06f02dd41c6838817900da3172847c335067a09b41aa50698c4a186402d82ed20d142360568298a117068c82a5089825e32da843ccb719f604bc61950858d7a420e3c986e2a1031edc3cd507980e241e283fc40f07ed401e0399006a0fb1a5437247898f6a1e2283dc6e5014e1a5435a507984e608a20fdc4631b4507ce0f9801b03f5027e050809f20ef06f40ff5075850241ce05386f90f621ab2838c17502ee05e46438c5d20df0114047506d8cce10cc217906b9b2a406c6ce5069817202ec19e506792e219e44b95065815a02bc19e506380b609dc830c1c30415417e24d811aa0bb016c13b81c30419416e1aa8338a0b301741b18336a0af007401881f0a0ab199c829c06f02e50cde3118619076a0edc22384c4866b0cdc05f8334a0a309ec2f5904f81820ce2820d0410e25073e31984f70cc907360e681cf0c5905fe0ac817ea09b1e9c382c7b50e09412631a9048a097191c1d084b0a0930a8c1635047834e0ce40618548a08b194431783090cc9410e0e380328e1f1edc38750418f6e1c0a81fc47109190b6e09182daa07b119c2ff47518f521d4281dc6630abd1da6286831b0e371da43b9871aa0731d343db8760a06f183c336469d8eba142c34e8764a06b1d343acc7b70eb140ce07f82b68e0f1ea4383503186a240be14b828f018940b6239850ca05717b43364573805a00bc2b950298c961364813c1230965409631086130cd908961398224a04709c4113502188de122a80fc019005e0e4a80ec2c101e6045280dc07308820dac1fd5019822a00b40fb50178506405636e87b10df11cc639887930d79404e02e844120230ed4807c59f0b4e18b2806c0b7017a00ca0e3c1c7039218b2805c05d08820eca804c0731862401e22183faa00b112c06250038c36189c2625001884a115a3b6c7b10ed93ffe1d2845309931cac3d887448987132430e84c29ffb30942848c309ff301cc1b28ff89ff710ec2a2c05d06c60ed22a0c545018215027fcc40d08720fca7fbc1ef03ce00ca7fac6230c2a19b22e3c3dd0b8d3fce3d387778f6a1dda7f8c5d70cd905b607c816c9fdf11e423d80329fdb1484239850a89af135c22883a107a1) (ReplayFast.packedGroup 6 0x26cc51890b10636268414f830513112d761fd8d68948f0cfc5ae913b165d29065208a710646291a89ecafb16bb44f4190832716b944f65758323159544ee1928abaa27319a489bc4630bfd44d614f82b4a26735a42188d70a22701bc889512b83460cf2889c22b045200b405f905497d719fc5f550e78d022fd2865c06f0cce03c40c08170a1630a84193831a92cf04bc0948c68813f027c84389732226259a82dccc10b7e3332478cffd1801027e13d88f1013e09fc82d49678cf225c2478c27b013e09fc06085eb0b4a432a3ecc4ad0fab03ac86147bd84aa095c68d452b80aa350469c88f1033e42c204fc27f013e443413d852b0f7a068c19e82e122151ef6333896712ba061446781590f7514ae04f827f221a1ef4333896712ba1d8429580450f76061c0ac88ce8f7b199c4b3897304f6030421f844b067a156c17089690a4634b2295c66712ce257404f827f221a09ec3b087bb02b2233c29585ea8f7730048958cba8ec303c4845452b84fe027c886818721f203f43ea87d70fb225bc333896712ba25cc2ec82f3063e14ac4ac811112c643dc23887bd091a1d543a687730f6e1eec3b0851f0a4625a42ad846301be024a3b0c6770c0a1d823dec4eb0b7225c23b0c7130ec20c64285825507be41ca295c29f056e1c3438187270f6e1e443de871306320c6c12a815b20e614ac1ef86770c02170a632c1c3225d30d605680b320dd1a6e34d8c65186a05dc61d4c6582fa05e4632469b98d232ec0bd8c3c82cb23e433c88f6813f027c34d907921f2059400c908b216a439a898c12717f5059683c8165211642d434d90f9013e439e16c90a094c7298c2f550a1981e405e3478cda85b309ec12b8057037a428421185eb0b26405c86641658d3609ec87c809f04ae07f402b90790cce1894311802d004e00bc89880ad0182069c2f583fb0b2605940d1808f216a03ec89790e705b144be16181f0a1cf199c4b3896f20e60f7c8734165804e00bc33380c107f6095c0fe805702ca42d44b3896f20e60f7c8975131805e009c34d827b21f2027c12b81fd00ae41e43338339067e259c4b787d720ea108c1ef85eb07f6164c897d0e71a75027e34d827b04ae41e40c6809b223e0cf419c82cf067e428c04f512d99da0644653469b92de28a484390790d36447a87bd0f71912063c646511f99b60644649469b84ae07f402b86670c4218642df869b0b26441e2d9901b21cd28a613f8a288d23087405386910dd543d63408a4899ff33fc87a8c44945328a4843910d220e447c2188435221d447e843910d1452441c06b911f181e01a4343511f80e209cc114822d045e00b40db908b2142019c600510781ae441c0388273045208b484c8023005a00c4845911f2242019c895c12f1911447e3338423085610c421b83fb1b2e366c06f81a70189441e88f9107086210d48939129825e329a893c667203644960978ca4a247199c69d901b1a71447e034868ea20f035c343868f825e324a343c05704b6029c358868f0dc21ab434386f9220d28a68868057210e096c00386670c42186487c911f19da406c2d98ceb086a16544048a292242336c3889072a23f015c12d806b0862029c35686b10d0e1a3c37c86e1223e336c890c07104e608a4116822f036e428288fc05704b6441e8839076a23b199c1fb90fb07fa00d403d511b80ae41dc10185951a7144668609076a22f1e8c3705115992631bc0948c0ea22716e434d4cff846e08cc67f51118f461a82887c667184a406c610510d800e442e6488cd9025e3032884c5bf1a4d441e1678335067e0a1a882c667086210d4693901b1a49430e02a80a721860492881c7b70e2544061b28420a1ff034c06690b320fe2fda87ec0c1067943ee333807320360fdc629840f1b1143e606b80d318092d6e5ad867916b943de0c88197197543d61188c40a1e7349c2ca8d849033206403e50f18f661a92839d073050543be694907f188543b61679076a1d7199c65f8ccd0b2a406c66550818c1a42043ba466f8cde2f7a874c047011d1a2e117806b00ae1abc358868b0d1e1b1c39d86e104060804167800d0022419419e815f07c602d40ba83fd00ee025462250c1a1821b82873cd27184a43340699016a1cb063c0bc90e3814e01ec870c6ad0f621a8a86fc0490125437601a869500c6080434f80110d0e1cac1d3507f887241fa374c431086a361234cc735014e1a6435b46958dba1b9434386950d3e1ccc37450db8d1e436635880a6a1af029c35686b10d0e1a3c34f872f0dd31ba403150d5814e0e9c35890d38f461cba868c05700b23492867c1b7045943360de8200a0ff01b4333907ea197189430c82ed06aa0cd2864c35d095a0eb2863c02d0459431602b81ff20ee06dc69890bf84e608b285eccdd1893064464a46458cce10c421a83479a9e406c6a64009a0363642003c007213241e48438009068e1912478c0e501d6422c66046459a66336c0988c92868f421c0038009213209dc32283550672068c0c38c49068e0d268638c98868f08cc1a48c8d19120d1c0bc88f0869304c41a450ad9996406c6664c49989230f40988c369a8b42f42158c2894c7108c83a48f580f20a0440cc6a50f661bea322d087000e3514004d09920f209dc02d866705c20cd419e820b067e02cc060818d034e068c01881b70386061c1fd80090c8a)) (q (ReplayFast.packedGroup 6 0x2fc02986670cd20cd416786bd19da142402f825704ba099466e8cdb19f6461461e85f519e2107420089e480bf014c07586bd19da14242178067031a030405c91b70dca1dc435a86930d7e1b2c053812502be43e402f84a5095a05d4675917303720ecc1ab80128d7b063406080bf0166199c80d83fb19d600c4256822d024a336c35e825d210641da8ecd1890c4a186418f82d505e2475e4d291d58646263a371c2d504c61b8c67a51d3837a0c5c8e6c22f04351b8e0758067031a014c33391cd19d6474c67885550a82129409286bd0f261b8c8db51d3831a014c33380d5078a109c05390c30d5a12943d885410e8a47462a68458a39b019c0c680530cce406c25c8ced0a820f7c2aa8cf101aa029c35887a30dc246da8d0c66723420c841928b22958f199c5638b4f064e2bd28e5c29306a1472618b8328a38312942a68540a0db00d483651a78b2617aa836c17900f131a66a191771a3120ee41d91a72312469c0d29179239245648368c68a2b3199c30c862300d201940358cdb188a34ec891901b20fe12b4265855b1a7a154c4484c69a2f2469c634812f19b531a68d381a3031a02cc0298667238204d48ac812f19c2338c8e68c6904be00d407880a702e21ab40ba87b10d4601e411782352396335a8e0c0d121f203248e08cdca39f097c12a8d46a39b30f48658c68a383054438980d101aa33c461e907f238233b28e5c1c3227e44ba8e4d1a7034a46ca8e3c0c1017e10b42188d911b4e16be2d785eaa38b16fc6cd506d886e457c83651c384ce350a8e0c5bf0bea33ea8dfc341050d46c60978ceca34f20ec0a88713034a068c0c680531922323464e8cb322f203448d18c9300d2097c05386b10f461cbc8d382cf237e329c2df91b0a37f030405f80b90166014c333901b07f63294018835706ca084c6508593237b0f041d351bb8b2608328d3c1a51966468c0d18c9d107632448bc8c9304be3234068818d00a601a405386b30f261c8c8d38c9506820cb433a91b1a2be32da8d3c1a51966468c0d18c9d107632448bc8c9304be3234068818d00a601a405386b50ee21e5405f80b9234e323c0e1820d0b2646c42d28cb6a373154c22c51b18cea17928d3c1a51966468c0d18c9d107632448bc8c9304be3234068818d00a601a405386b30f261c8c0a88713018202b405f80b30cce19a40eb915f196e19d42df832d194e0cfc1fb83fb053200bc127808d02e1457e06080bf109f16942f5483b834a068c0c680bf00a6213c8af8c8d193a32cc0688263234620ec8d380a70d621e8c3709161817e02cc83b81ff219e324a41dc1a322be32741318c8d01a2213c312861903fa0bc40298351192a0d0441d91b0a2bf457c8b0919f81a243e466e5161909e06940c680c10166014c333919f04c645640978c6919f2432c0788c3d02e201940ba91b70dca1dc48b051b7817e02cc83b81ff236b433c66d515f834a457c8d9c12f19f146a621b906ca2bf467c42781a30c4a18640fe82f1025e457c4d250c1a182080a8d0c66715ca0c8c55b486399da406c675484fa342068c0298c8d193a034413191a906a2466c1a091b1109e0c9c43151b1991a068c64e8341034a32cc8d1818d235f029c35687b10df20a1a8d4c1a51966468c0d18c9d04c6323406881510e26063406080bf0166014c33391a7014e1ab43d886a3235230dc01a915918c203c40b8817500f601e41fe822f07ee444c6538c93080216fc8d6ccab0bea32da8d5c33f045e0a628d4cc8d219604ec63051a780d2019464991a5a30a30da8d1c667085e10cc653901b194946860d182d52339467e0d1919d825e338a8cdcd4705aa32528ccc26d2255465e5238afa8ddf1dc43774d019a0234c484ac071212946568ac8c68a323464466a5177838a45da8c9c7b10e8a11628c8c3171a8531c60948c70a31f0714126518d84d2346a8c5c7250e6946260978cd8a30f063c66c518580da08fc11451838cf224b2826d04d2269460687080a6a2ff011c12081c503e145f60c6909121ed45ee69883171a8d45e6038914ca2ef01c411e822aa2b304a48ac4d098386342267accf5185945d618b815c98e704a4639517381a2032466e8cd721d230f28b8d1110d4d45be23985210a1945b62908be4a2d7016c8305169834609b419c516780d2086a8b2d05501e2062a89fc06f0cce00640258047227d458e134822ca2c31ad435480a7085210bc219911d19d9457e33a915d8be633ea8adc5f3196d1c563da871492cf4154078896718c2456609d8c8ca2af0d2c8aaccc5028e32ea355c74b0e4a1aaa8a9ccd122a304dc64450e980da037412190e8a29f0b841a8514d839609c4116493b81fe040c49d514b8dde004c3b88692a29332cc33a8cb6a28f09ac1054beb97d62fd289fc18b02e133d667a8c8d02922ffa67ac13702663012616ccaf19ea04bc616506184d641824e4c34b06691d8e3da876293671ad40534713936628c4389831f06460c9c4e489a1069e0c2489f4713a2761c4c65d8761191a31a40948c048e271c4c89d914502762ffa8a2cc890ec23182389ca310cfa1c4a3a7c7b50e9d1c4e89d89c90e2604c40938cc50ec231ca89fc679145d42c633d8a1a8e2726cc17990b10e2644fc3db8a2f0e060c2c4c4812722870a7c15b513b99c644ec64e5141853e0c6a89fc679146144ee0978c18a163) (q (ReplayFast.packedGroup 6 0x1abc3d986eb0d8e28f405680b3240a0c5c8ff81632402003c0068c4f043608bc04791fb078a3162902c17523fa20ec02f9179216a47940c68053236e470c05386ad0f621d1405680b31a7a336c1e28179188a011404883fd035e114a901c3fd08a5465602f9179107642d48db91c323ca063402980a70d5e1ecc3758159147a47fc9008175240646540bb812f18c1480e41d805f22f242d4647812f187a336c9018cd6991f324c61b8c8f240730d48e6c1bb239948060bc8cdb19ae06ec11a821a989f017c8bc91b72386479451e883b216a063405680bf017201340228c452356313a8ffc17500be0c7c41d80bf0172189430c81c321d20834105869b009616d40fb82c305d547f62fe8a3ca3f720ec02f9179216a47940c68053236e470c05386b30f261c8c35887a30e5e28f405680bf01720e9c8fcc5930653084414c82cf067e0ca28d5c053014e1acc3c987230d621e8c39786af0f661bac1e08359074e164c1068211036e0b3c10d91ab065147de00d820ca3eb188c28f8619073a132c3338b23163214248f9c4ad194d47c602f9179107647be389905b19a947b662a8c5d0a1247ae2df83e88d1f017c8bc868ea3d3199c33a85091295470e12f91c2a3cf1ac43d1872f06ae00c402983c123760e9a8f2d1b7086a42268448cfaa3c70fec69d491182f224428afc5bf0ce22cba1f0c25f062e003c008816307c2088251eca3d19ba04bc64a4a3d80be457c51e50d780a6435a51eca3d00be001c67191e500be45e400391ad147a20ec85a818d00a633ec43180a70d6232ec66d83510f460c5c57e8afb0e5e16fc8f151e580be28f4003834319c5478e43180c10166014c33385db19da406c1fd8ceb06ae0d941d383c119cd478680d8d9aa3bb19f45ef4c65895a430a5aec05f22f234d441d90b5018202cc0298667006e06ec009821d06ae16fc5ae4a3d9076017c8bc90b5031a02fc05c80530cd246dc00385ff06a246b451e822f049609340e1907f041a16ac3749075068229060978c9c8dd31ba46ca842d1b3928f641d805f22f242d40c68053025e32746498a3d148208c46324a41846628f61a08a3d148241d452485df19a9476635680a698cb319402f51bda0fe35a2632c12f0276051c61b8c8f18c232640238c64947b0d0418b8a3ca36f457c02f51ada39e096469a51a5814e41cc35687b10df246fc69a82311a09468e85a8cc1231306f437150ad8cce10bc21990aca2c3168c6a6515d878a11628adc3171635449e0bc855311c541b6836826504ce3482836cd2f04c635c2004c0091b3540561a08b4e959708bc141479d8bfa34f236ec0671a46310c01c817900f517762ca91bc865716fc58f405f8656017c41d818d017e02cc0298c89192232cc03386a923461774649822d00621b7465b82650f3a1b8c06980c9234a32523cec0c10172164c2ca83b519491b7602f883b19120cac65980b30182199c05f85dd192608b401883fb194e142464891a30d52019c0c680530bd6164c36e86e304ae32542fa8c8d1956156c2a98a0c8dc741ec10045dd80be0cac65991a319221aa441d8c8900ce063406080bf00a609742ee8cb70bd6164c10086e50ee21ad405386dd81a6035464a85f51955177602f8c9104ba0cac65991a31076322433385dd194e1424337c5bf0cdd177641d8c8900ce063406080b300a6199c80d83fb194a0d5c1b2859519420f041d3872f0f461ac405380d119190cae02f8c91034e327464686250c320bc41958341148e468464a915b0d5220ec644806704c603440c680530bba1b943b886b5014e0f7c21a9127194d177613181ff06420c944db432b80be3244354883b1912019c0d38c9d04c6323406886250c320bc40c680c1017e014c333832b0402164c2ee85eb192a32dc2ca8ca52036329c21880a70d5a1abc3d887b30d461bac3ce8c93062e16fc11045dd8d5220ec6448067191a034464e818d00a609fc1a8913d202a32dc2ee91d88d5302fc05981b7037a08b4649432b80a6017c0d38c9d107632246488c8d01a21b8c13186dd0f621be4195828723350cae02f8c8d01a220ec64480671922069c64e8263031a014c37287710d6a029c37087a30e421bb4354879d192606f418b832b0442177c8ad479d907632240338c8d01a202fc0598229230a08bc8368c368dc7019c131818d018202fc059866722c21b9436e86e10ee21ec43d186b50df21c840538329062e324c1168229006208bc1fd8281194e325421884252359017e0c680bf00a6189430c812f23121e7402f831f04c60b5417891dd159603248ae86e3236e30f437091850f46336c39091c8a2bb0c7c41d81a895970c7c41d81a9031a0b5413191dd00ce014c37191b70dca1dc435a80a722ba218e3338431086a218a371c2d523ba0c7c1a88ac70dc62b2a8efc6930405477641d8cba80bf04bc02f8ce2a3b716fc69a51d984ca014c06991aea02b095c06080bf0bd6164c1008693a02a0a1a02fc12f210633e43ce9189107632ec349805f04ae097466e8cdb236b0a4c83c405f907632ec033818d018202fc059805300be0b44670834b19ba034c8ec8cfb0bd6164c14386fd0f461b8410090cd2369476666e843722421a1c66d479d825e20ec8ec90830f3a32ea841c1a719c51e7609791d919f20cfc3498ce28d971ed435ec79d0c191a4e0759189025e) (ReplayFast.packedGroup 6 0x33b469d8d9701a201c48a68275045a0f1469381c504c6343c41dc0a7006e0556358911100c5017e41d815501a6032406a805f198630ec667907f0bea47c28a5c5ab077144962d78d4d0bea3622838cda7095a32da830c6230c320e7426586671a6a324c6a08d43095a19d45df4ce798b641fc6d04cd798ba41fc6d1468d9ade35ac6258509237902766a08c451a7a142483f8d3a80bf055406980d100be337404e90a919c102760aa80d1019230f406a8cf120fe33b402f917919b646dc67d85bf0cce338c04e831706b62c7c67383db082e2c3204ec15501a2032461e80d519e241fc676805f22f2336c8db8cfb0b7e034c66e809d107642d405c86250c32338c18b8c8d01d61a348b98cd7030a070c121804720c244bc175468d80a600dc0dd914b0441055602f883b018202fc33381550d1a332c80d85af23e135c66b78ca18cde35a263cccb71ae203ac51ec31702c51a3634681551076017c8bc90b5031a030405f80530cce32840d38a41236e28f4892901b18f2467436387b30d5e41c4053519d82be05840758317193928f68db8ca1034e1a340aa80c10cce31e451e8c35203641c66309133062e2c8c58f85df025e33ea61acd9519d61ba4215817921f528f663c91b7017e030402f81551942069c520868d147a20ec8bc90b5031a02b40298667014e1abc3d986c70dd61cec8388c35203645d40758163062e46728bacc9d194e0f848f54c359ace0c5c61a4ca180be45e48db9207236e017c51e815519421a3441d9179216a063402980a723fa1acc3c9876f0d5e1ecc39d86eb0d8e42d40c680c1015a199c8ba816102be003c8e383171ace35c480d91eb1ad1471e35987930ede1abc3d9873b1a6a448c66d8d411a860f8c33a83fd0a5e15342a9846b1a7945d60c680ad0166199c0ba917520e2471c6b38ce3203605dc0bc8d6918ea312c2df804507ce0ff404851c78cce0c5c61a8b23163e406c8e2c675238941c667d8d7120e20c5c1178163001a086a8bacd3519b635046a18675035e14ba35bc6b7014d457e33a832f059e08442c985e4a2530c5c8af50ab99661424653468d82aa017c06080bf0cce471c0d38a410d1a449480d85af18c204bc8554c61996e10c46534a419482097c1308d670b5e35c2520d1791a6a34e42d791c28d1b1a348e381a702aa20ec02f9179216a063406080bf00a6199c05386af0f661b1c3758c61203616bc63c8a4102ba00340758221216e32da520d1c718f2069c18b8a4119c531866528d391ace03ac8ba468d98c246dc34690ab90c633ea346c05f22f205548418a3d107642d406080ad00a605e4346842b086243ec894468d82f202940ab815916ba41c462e842507be0f6411782431b462c3410f8d1921561bb43d1868ca107448c2188d4298c3471c0d3805f22f246dc6308c8fa386482a630d1c7236e05640ba8155147a20ec02f9179216a063405680b300a6199c05386af0f661b1c375873b18f230d480d8c6119f6420c67683e10b7e0f9410f83fd00ee08bc04a8c3c98c305640ba8a3d1076017c8bc90b502ee05e40978c61186e43a46474c3582ea33ac0bb817918fa314c8748c35239a34328f2d179202d471e8e391b3a36632ca8e3c6670a12449480d91aba25233b2892c15520d744946754ca1818202fc3338ca1235236448e391e0994316bc2fa8d91085236225aec66720d51a6e3338d671ade406c2848d688d1f448c2848d4082ab20ec02f9179216a063402991b723ca055466a8cc10d36098405341558d1e46dc02f91790cce05546508b1f16ba069c69a8d71240a16fc6b44b5d8cce055465091e5236e28f441d805f22f242d40c6805323fe029c8fd8b5d01d617f48d58afe82ab055434791e5236e20ec02f9179216a06340298ca123f6029c90691ff873a199c30c8623099647fc84351fb8d1e28f441d805f22f242d40c686af0f661b1c0af80eb193a323485491fa994347948db883b00be45e485a818d00a6328490480a6a41b069c905cd3504c235c2904c05f22f2481e8438261202d32863478ca1034e29048414ca1947a017c41d81a92152338409791e500be030405f80b90166199c6598509194e0fec8f383651941481641d805f22f242d48f2818d00a61a3c8db8d711a6a098405380c1017e02e4059866724030fec8f383651ac505560aa8b5ca3ff09846498d41095a2eec2f08bbe96bb2d7451e805f23fb42a4670812f23f7051c64c4ce199c204d46464b5d82ea1a3c8f291b7147a20ec02f9179216a06340298d351ae2338c130817702f2029c63a8c4b0d5e43a461a87b31a0a08bc34486eb16b91a3e8f291b71076017c8bc90b5031a014c8e180a70d1e1a6a8a4d0b50cce47ec591816301d645228fdd191062e324c6a08675095a14c234dd1e5236e017c41d80c1017e02e4059866723e20fec8f3836519911a3e02f91790d1e1a6c8fe883b00be45e485a91e5031a014c8db91c3014e1abc3d986eb0d8e0c5c0ae800f001a03ac10d822f23f646ae1e28caaa32b126c2824c7980be45e4347c68f19b5313e1fe83f68d3720ec02f9179216a47940c68053236e470c05386af0f661bac3638a3d015a02fc05c80b302ea4654627869b23fe0c5c8d58163001a03a410d8c79045e012404751ff99b605dc6374c4fa32a05d48fe883b00be45e485a91e5031a014c8db91c3014e)))) (q (q (ReplayFast.packedGroup 6 0x346c132868f237a01cc33380c307ee0fec1fe835706ca46dc8d9409d8d76017c19e82cf0a56324a03fd1bd00e6007c8d4819b00ce014c333866923ce030c12983f707f60ff4018801d06ae0d9403f917904d61a3c69b8d31236e00e41e080d3013a029c03a86ad049a1ec4351872900fa0e0467f857503e901fe8de80730cce479c06183fb0062094c9078269045601fc88ec0d301aa311e623907f1aa501fe117801f0c32199c8de901b00e60fec1b283f72352066c03380530c46029c35687b10d3e484c33a9223089e41fc03f8463164a14842658b1880ff019c02980a70d5a1ec435180730cce0fdc1fe815900fe447462185952221488e33485fea427014c6ca8d8100720f04031520fa37a01cc33391e701860fec1ab83f707fa094c00f868f1a8646dc90980c90139479e8de8073003e46a40cd806700a6199c90d920f00b645e434791c3014e48847fc84391a6e479c1fd5221a2f234f41e291a900ce066c02991c3014e1ad43b887950d5a1ec43a28d430cea17942c9805b00e6199c1068031243f0fe490ec3fd08a9486e039805f018e034c06480d5013a08b401180c50872354c8c28c58a41f007c18f906d0cce46f480d80732352066c03380530cd2029c35687b10d46483c9098229045a08bc01883fb07f210e41fe92178bfe461490b9219806a01f290bcc591886314c1e292158b2a435a909c675003e46a4033819b063e41b402980a70d6a1dc43ca868f1a3648462ca85e4a41f01cc033805f0cce350c114822d045e00c40e283f91a320ff47ff803700fa3172888c0a70d6a1dc43ca85e496032c046a748d58aa62c92376c05300e245341168d27004600c40db82650dc6164c1da90f282ab014c83b401f80ce017c0298667003e23549078073203611141fb91f107f636441fe8d4106ae0d946bf8039078205546d0907f18b603248d2825304de09e46ab8d2d046606f410d806322221bb28d2c073088a199c8d2415580ce014c06a84270992094c13d8d6f03320552264c42701aa17ac2c9845509924832907c8d52409482e212805306ba482a906c05324170f141d35209831e33e2903c69320ed481667c812f2155437e11790de9a2f014c8a6822d1a5a0714131883b1a2d23562f888d4a3ff014c21990db23f5311e06980c9188d47ee029872f0dc20e9c1e090cd1a4546ce284819b00ce014c04e91231a6e032401a843323fd235646a827b04a6030c05a85090cce46cc34d8d691ad60fdc1fd83fd06ae46da8d9c8d504de094c06180b50a12066c03380530cce46cc80d83f707f60ff41ab836523f6354c6c48d7901a610cc01c91ff878205560aa80a6a3f7066c033805301aa10a48db80a71aea1ab41e59092a3eb0f0486b51b380a6365c6a780d508522c5e05386ad0f621be4580c343050d23562f888d49253199c8d948d59252007c02f86670cd2235458b85eb237a01cc80d83f707f600c4012801d06ca0314210808701ba156c2da81f5240a2c041e283c11af12c06583852316012c5e00f85090c32188c22484451b0a132c85591f5095a148c2ad8b1691ab14240cd806700be199c46a85eb23f601cc1fb91f107f60ff469e8d35224600941ab8339205e46dc69885a50f7947ee02f8d691b2e34ec19c80d5085201c48a682291a4e0a4c8908d4e91ab019c0a880b7084611146b48d971a7603548a68d272242353c8c28c5519da061c0bc88d4925317c449451b380e646961fd802523fd4676038822d004647ea494c31f00be199c3348929042a097c8ce8073203611141fb83fb0bd60ff40188025003a0d5c1b280c50842031c04380dd0b6a07d48d2906aa33b24a412f85090336007c03380532156365c07580d50852029c35686af0d621ec43d987a30e8a1b1c375872f0dc205748ce85eb0b2647346c285af1a4e0b540de8204a33b365c21480d5016e02f405884491b0a0f148dd91b3043524a6284819b00ce199c494919d00e6111401283faa3ff199c03991ff07ed47ee3348071045208b406281c523f546960cd806700a610cc8db8cf1234a354a8e6c42901aa014c1e284590a420eaa8ddc053036e00440de83a72376349a8d9c1750cd208bc8d9808f012a012420c51b39b2e10a4334841d18aa01dc588852308a541be0ba80b1016e05dc0bc8c7f20de31528cec5090336019c49491f1233a448a494cd971a7610a4038914d045a45cc0db91cc803f007c8d946c9804a031200fc5f1003e019c3338669237a01cc22283f707f60ff41ab8365084201d4494825304f61a34364869a925319a48de80730cce11141fb83fb06ca10841ab801d004a00c41fe91f12036007c02f85eb018a021c06e80850b6a07d480b92051252344c6b591e31aa5481634d8d0d1a9a478e118809ea37b14248d890aa803f14243338317237a008c00f8025017602f411691e2925305641e291b7043224a28ffc467018946f6284815b00ce017c3348317237a1a3c038914d04ea08a411681b7038a47c46c291cd087603142fa91fb81be09428f8c07104ea08b40188667088a0fea8e6c0531b0a365c693844901aa10a413185eb238f164c37151bd862e056c8cec5f108661424033805f0cce19a48b98073088a0fdc1fd83fd00620d5c1b2842100ea46748db809d04ea08b28dbc0670d9303541e286c8a33b094c12c80c5045a0374698517380a6) (ReplayFast.packedGroup 6 0xeb490584a51a7a47d621e854aa113007c6bf9088a39b152c07582d5237b12948614c698d621e8c3708d4300e24534697831f20da014c63481b903fe0b5465b4d7f889635fc8c2c279109d35fe333805f0896152c2f9910d1afe457c25c90ef22e734fc09b8c92a2bf449c6c284250be23622893c42d084e44762f88d96a21b09641318d1c9aff017c225819900ce014c05386b10f461cbc3708d7f221a34e486b8275234d4436333844b0a9612940cc806721de346c03f8c92a1df09d42d185eaa1af014c6928d3900e209d411681b7040135fe333805f0896152c252854700a62c9c1ae83ad074a164c1e383c50bd609d4623cd3d0aaa34fa593c5f122e501fe07582d52185007e333801f00fe2c9c80d8d911afe311c1978d6f24121a366d3868d04c210d40338053037a339e2ca86e2865f311c0338199062e0cba623c0c901aa339a197cda704c2199c80d8d91086a01cc02980a70d5a1ec4351832f1aae48446d0907f08721b7462d432f8cce406c6238da71b2210d41308053014e1ab43d886b10f461cbc37090d700b61acc3c987230d5e1ecc375874500be09ac3648da121de48342c9820d042206dc16782210bb60cba877c0730cce0d5c90f50d79b4e09846c880531a5a06f42ca820505aa32ca6bfc01f00fe369c3338b272036364421a807300ce35048a68d2d04ca165486b83db1ade06646bf50d780fe350459380d3243609a46ab4d7f988e199c80d90d71b21311e333901b1b220f041e28d7f1ff23682593c07f240923562ca8b268d3709a48c2468d9a5a001c85485dd9ac2051c67c43db80ce017c0298071229a09cc696822d067a09940db82cf03fe1b943b886b52412029a1c0d21900f20f6c0abc157002501fe00f805f237a01fc2ee83810d36034406480d50d1a09dc39480068d3701fc00f91bd0bba0e04843826100e646a40cd806700a6199c05386ad0d621ec43d186a30e8a1cbc46a80071a8e1a6c6278d6b188e1a3236ec2330db9235600f91a900ce066c03f91bd0bba0e04843826100a6029c35887a30e5e1ab43d8874500be09ac36490ef221a017c36486672036489c46a8c4f80e6014c6274d1f878a01cc02986671a3d43be02f826b0d92019c0cd826102b243bc886cd6b21521ca46afc1471abd43be1358053014e1ab43d886cf0cce406c02f91f500a6436e05386ad0f621d1435887a30e5e01cc627c667078a116422a852107fa0e941ab83f88703066c0338317070209ac88e80730cce0e0406183fb006209ac12f91a900a6029c62786b30d6a19d43c987710e461e5419785e5059e016c2c9820e87030e0406480d5224e335a1c0c25f00be0e048f392229a3f48341d583570a42480c1fc4c4fa352097c02980a70d5a1ec435186691ab2436c039866719ae368c623c23308721b766279218870346a402980a70d6a1dc43ca86b30f261c8c02d915f00be1b248d48053014e1acc3c987230d621e8c39786ad0f621d1402d8667203636546d18381065e0b3c343859304211a1e02980a70d621e8c39786ad0f621d148e645dd80fe46f400f86dd1a3e177406980c901aa1a341368c468bbb007c8de807f0dba347c84380730cce030c1fd836506ae094c80d91a90336019c02980a70d621e8c39785dd04da1a1c8ff85952219177600f908700a61a6c69085dd1ac5347e039866701860fec1b2835704a6186480d86210b6646a40cd806700a60c5c68f80a70192035487d8cd70cea2cac2ca90ee9a3f449c35887a30e5e46a40298d951b0226dc1e0852907491b768de805f0dba034406980d5188e1ca63648cf08dbb01fc00f8729210e098433391bd203601cc8d4819b00ce014c05386ad0d621ec43d186a30dc2347c3439211241e41fc7fc843907ee0fec1fe835723f6165436e8cd8a42319a486dc44f0bfd1a1e8438d671a4a1a1c6a64d1f803e46a4033819b00fe1ca4843826100a6029c35887a30dc21cbc35687b10e8a186433391bd203618842d9805f0d92485c9138d1f1656436c46acceb0ab6235268fc0670336098402980a702b2484468f52278cce406c02f8381244b359c19c834b1abb33ac0a38d5ca42f483c6c452118d5a1ec4367805f242247d68fa855319d5347e02f8d2106720d2c66c81471a3d484635a87710f2a098490846c980e6199c364520f84c2017c0298d291ad606f42ca833d059e08128facd6706720cfc0da8cea8e53007c8de807f0336019c18b91270e51479e21c8928a36f0d948d9c0dd0841449e33a89b6a1b716541e28cffa3723362394c7290192035466b47299a5e06f412f8667203601cc8d48053014e1ab435786b10f621ecc3d1869f0e8a1bac397821b0e523564909823306ca317420983f88e53199c80d8d9500e646a402f89b70702368c364c43901c21a3e36483fa8703014c1e280730cce14a429183a508a60d5c1fe83f880ff479400f807f210e46f403991a90336019c33383810d1e030c129827304d20fec34d8d211a8e0d942ca80d323ea358a347c381003e421c8de807302a2199c90d822d00620fec21c868f04b6099468e8d29230a310c2ad8187224e3362347c66700e608b401883f907fa0fec21c8229045e406c8d4819b00ce014c33480a70d5a1ec43519216870301fc33391bd2036007c8d4819b00ce014c6a18d1b1a6a09941c0921b21b602721c0c01f1a86)) (q (ReplayFast.packedGroup 6 0x19c02980a70d5a1ac43d887a30d461d1439781fb1aea00e42d78acb148e353457d90fb046601f257dc3cb08a5291e039866707f60d9401283f70cd209ac36491b3018916be0ae80730cce007c22183fb06ca406c02f854707ee0ff41ab854b094a080c12f80670332014c05386ad0f621d1435887a30e5e07ec110c07f194907ee0298819074a0f1c1e08d7d0aaa35e20aec01f00be199c0ae84230a9608840fd8d850972366465343d984f216ba0fdc01f04060574110866700be108c2a38317086210941ec83df161a291c0fd827920bd291e18f86250c32291c2f98cb71a5e0b541788aba948f0c7c312861905e2291c1a88afaa0df0d0457d505f8bd6118c2d18d8884430e742168427223a1ba20aec203003e017c333815d044244a46c28447194e152c25c8d99826e3662110c15d0406097c00f805f0cce087c2a584a51b4a4614565822100fe329a6d2c66700be087c2a58d95196e12e409b8da48443199c00f805f043e151c2a6854b094a080c12f80670332014c05386af0f661bac35687b10e8a0c5c56581bd04420f7403f8cb7200217c46554d2380a6471a03fc19900ce01fa10fc447089636520aec203062e007c02f8667043e44a40ae854710b219c45834859878e0f146cc85551b2d0576101825f00ce066402980a70d5e1ecc375821f2252216402d85d90d621e8c3978317003e19a4061843d1b2e0f148dd821b045e17fc05880c300b6019c0cc8053014e1acc3c987230d621e8c39786af0f661b1c0ae91f924190576033800f02ba41bc6764859843e0e74101825f00ce066402991291a4e43cc8c4421f803e216410f8d9d1603112c8c2421f8406097c033819900a6029c35887a30e5e1abc3d986eb0d8e007c02f866707c2087c06182790a96151c25283a5078e0f14691485990b2080c12f80670332014c05386ad0f621be4580820304be019c0cc8053014e1ac43d1872f0d5e1ecc37586c70d5a1ec43a286f9062e085418f801f07c2417c69f827d0be2354c8df8cf090b3080c12f80670332014c05386ad0f621d1400f805f0cce45c4135821f1b3a112c2f885471b2e15348ae421f80b6080c12f80670332014c05386b10f461cbc35787b30dd61b1c35687b10e8a0c5c00f805f0cce0f8469f83c5241620641d2859307fa0f7420084a523ee216410f854b045e02c4225809318b945c68b885f31b3945c6101825f00ce066402980a70d621e8c39786af0f661bac36386ad0f621d1418b801f00be199c1f0905f188e34fc2a5854704de12946d183a50aaa42261e38da4a0bf017c0298667078a20641d283dd094a08842a581bd089634ba69fc05f00a6199c623854b0a8e12941d283ad078e164c2f58d239b4615546d24c47887a112c6d1481980a6199c1e283a52382114a101c199003e019c333820307ae01cc80d844307ee0fec1fe803106ca311c48c91f1045a08ac134822f1a462d746a68d75085600e487d881920bd348e333901b086a109c6c08cd7242600e48b8807c923301cc333844307f60d9402f83d7063e05448918d37086a109c1e08d431a7a41fc8d28c45030e09bc66d835102f234c41a08918988f199c02f84430a96129403983fb06ca0d5c018901b063e014c623914d23e208b48368269014e1ab435887b10f461a7c39792131a4647fc6924d2380a60e941d683c10b2a348a623c66700be110c2a3854d00e60fec1b2835707ee0ff41eb8053224634dc62383c10e561cbc3d887a30e8a1ac422980a71a7a094c8d291c28407007c6bf9089040610c48d88c60840742241338199003e019c02f80530cce029c35686b10f621e8c3a2872f040645e469d8d2b1a72111c649854b097204dc69f4d2ba2f2014c333835d1a56311e02f80530cce152c2a384a5074a0f1c1e28c469a5710f469e83c506870e9425291d10a81080e84482670332007c8e681570406007c0cc806706862b2e02f86671a4a111c648854b097204dc695434380e2099c02980a70d5a1ec437c805f0cce0d0c05d80c30a9647fc25c8d5524062b2c11552038d621e8c3708053006206dc1008593066d35566aa8137192947fe03886b10f461b8435687b10df2099c0298d4d20be08bc11581b703fe0b54652505f84ce0a0a1a1c07100be199c114822f0686111c2a58547233a0e0625c855e86871ab43d886f904ce35341a182808407099c033819900a6029c35887a30dc20e741c08d2721e6080c16a8ca68703019c02980a70d621e8c397805f0cce0d741c08d0d0186152c2a384a5074a0f1c1e28d0f9a5615546944d0d80e21abc3d986890d5a1ec436c869f00ce014c114822d045e006c01681b7038a33f401b801303c2018c07482af078e0f046368d2b20be348a1c0c35d00e2014c05386b10f461cbc02f86670b2a0eb4252854b018608b40db86e282af01c40338053014e007c02f826922ee1a6c114822d045e008c0db815718820e046c24c418cce111c2a58547018a12e4070855e87031abc3d986890d5a1ec4351806700a6343462980370701055e0338053014e1abc3d986890d5a1ec43518c41006e339c6938c4306ba055a673c05319cd310635787b30d121ab43d886a300ce014c6878c4106ba00d40abc15700f1473613380670332014c05386b10f461cbc02f86671a76346c8fd8d39088e473464951fb80be014c333835d0b2a) (q (ReplayFast.packedGroup 6 0x33d23eac05f11e51a962f890868753055c35291850faa001c1d447d582ae007c333805f0a96151c0a986a5230a421c2159179089e1294033826b07520cf41678afb0abe12e469c8ca504c21f52352c44f00be19a435283a90bfe23ce31286190e6b09b419c833d0e030d2c17646a582a6055c2f986a504a617ac2d1916104ae3492352c1570be6054c1d485af80be014c13d8339067a17ac19f82cf0b26168c8b091df1a490ea60a9801f0cce017c0ab854b02ba056e6b384b9193a04dc6b64153803e199c02f81570a8e05740a985af02b646140038b0d0292338a0adc5af02a60e740ab801f00ce014c31086190752421c2d984350d4e07ec39787a30d62029c0c7815b19b216544d843a98b5e054c333801f00be055c2a3815d0e6a1a9421683a9078e0f0442c8b0d00e60fec13d8365125235e21d4c15702a616bc39a86a5085a007c333805f0a9612940ae81510cd20ea413d82751ad6351c6b48d3520fe312c126818719c605e411988f287531cd402f80530bd6164c2f88d6b1aa633ac19c83a9067e1c0239ac5f11a52095c6a946a58b5e054c00f866700be055c2a584a50a8e057402986a5078e2c3413d83390bd60cfc2c985f119d6354c1d687018e6a0a1c392870099d70d5c1ae8cd71b2d2c366b585551ad91a9600f866700be055c2a584a500ce014c35280a70d5a1ac43d887a30d3e1cbc1d28913800a018a352c15b135116be0a98667003e017c0ab85470a9a152c252815d24220fc61e2842700a60fc413d8343074a0d5c1ae8cd71ad1054e1ce8667003e017c0ab85470a96019c02986190c46054c52385af0be6421c374872904c22bec05389130d4a365a489c5bf12252bee0a890f692270d74135805b094a017c02986af0d621ecc3d1873b0e5e0f941d283ad07fa0f042c9820d003600a4018874901c2157c6bc84f507251ca68bc86670a8e152c30c86231a7a1a962aa84c68b5f054c135805f0cce007c0ab8547148e45e42a6854b094a05740338053084e0f141f890870b5e35a469d833d04c233b4167818f0faa329a2d7c05302ae007c333805f0a9612942a3854d078a109c35243f1884e17ac2c98afa82a7055c0ae801f00ce017c02985f3210e10d41f88b0d0d4e1cbc3d186b1014e063c0a98ced19c6116e136872882a7055c2f99087086a019c02f83f1161a014c00f86a70e5e1e8c35880a702a6056c0c7872b0f621a8c0a883d70b5e116c03a803500f60f740c389128d4f10d41ce866700be152c252854700a61a9c1ab835d19ae43cc42c83aa99af199c622c07307f52c36129826104ca41b419c8d1b1a520d2c03880e1161741a406246a7886a199c02f854b094a151c02983a5075a0f1c2ca8d0e87e3055c2f99087086a199c00f805f0a8e15342a584a500ce014c1e286a707e22c2c2ca8b0d04c2461c0534b0b80a6055c00f866700be152c25285470a9a17cc84383c516152c361ce866721e6165403983fb1a3600c48b14b0b886a2bee1a183aa87e310d41ce86670d5a1ac43d887a30e8a1cbc22983a507560ff41ab83f121e51a9e1e281570be6421c21a8667003e017c2a3854d0a96129402986a586ba0e941a1d1930e55055e00f8669087a112c2ff805f0186057400f8447244a007c225843d0cd217fc02f80c302ba007c21e81571ad60ce41a58d5f19e1055e00f844323560d0c00f844b210e055c1e286a48687007c22191ab0846019c00f844b210e055c130805302b6029c35887a30e5e1ab43d88745078a199c1ae83428d4b16fc5814157803e112c21e866902ae17fa0fdc25b04ca34720abd1e502ba007c22590870886111c21e8423018602dc033805f00a6188430c85b303f61a9c35281570d36346c13291fb223e1a620abc157031e30f2352c66900ea100420e86a48d4f34ec6b4822905260ce2352cb0d1622176c58541fb82ba007c21180c300ce017c0ad81590d4a07ec0ab869b1a6a0ce41a58cdb028e34ca0abc01f0896421c2218423188a055c62146a5803e112c8438443084634ec693815784ca055a0fdc03506ba100403d86a70d4a1e8c3d9872f0e8e20620aec01f00be189430c831f02ba031c06880d30192035466e845b062e30f403681fb11aa1d2487d8ced19b217cc1788c8d19f62aee16a88ef8b7e2aea46ac43d088e36220fdc15d01a2032406a8c3d00da034c66e845b062e031c02f81fb0e9216bc83f8cf08e93016c13580c483f7007c22181fa8b5f0e7431086190be616cc6768cfb19b216fc46a445b99b61a6c61e420398b21a6c69e41fb82ba035406480d3003e10f46238d971aa6316434d91291a790576101831702ba07ec2d7845a8d0b10ac8c28b5c88b701cc333801f08860fec1b2901b1aea017c2a3854d07ee0ff410a81510cd21a142f98d4d08b643ec03a8233049a33ac0c3817911dd116e01c80530796018c35087a30e92116a342c0730cce110c1fb901b07ae2d7421584631b1116be0fd801f02ba110c101831704be10d421385af230a01cc333844307f60d941ab805f0a8e0fdc231868492230f1c1e08d7c8d0b019c0298d291af206f401c83c100c61a7c3d88685002603ac65545af80e6199c00f844307f60d9402f83f700ce05446c08fff19ae0f0467d8187122107ee333801f00be057422185470a9a152c252807307f60d941ab83f707fa406c101825f0332) (ReplayFast.packedGroup 6 0x54407080dd040633c40c3817923d10d0e0cc806700a6029c35787b30e761bac363801f0cce368c6348b5d01c20c5c0de83e107c6215c0b0821b07fa01dc0ba822f012a3172110c01f00be199c31086190b6635f4110859511462c745ed83170cea343c6a040358332055c00f806700a6199c05b80c30be641b405386ad0f621a8c36c834317a610ec6d08da30cea2c8c18b8d3d040645dc1168229006a344c00d802d036e08bc0f08079055e03fc0ba811519010d0e0cc806700a6029c35987930ede007c33386210c320e742d983431a5a34bc1c0c6750a622f6c1d08b7c868706640338053014e1ac43d186e1018602dc00f86670686165458e8bdb062e0c9c33a8d41219e08121a1c19900ce014c0538221803e199c6d38c6902b70c5c3398b2282af0e041108d2102ae017c3338b0b0a96151c2f984a50a9a056c1e283430cdd2c2e00f8067088e112c2218d67210e35a42ca835d2416310c39683a38f661cea110c2210703109c21584250be62d72110c157089e017c33383a30a96151c2f9906d07020882489c07104d20312110c66700be152c25285f300ce066402980a70d621e8c397866f0442349240cc07307ed19be02983c502b90e8e0cc8157003e019c02984470896110c83680a70d5a1abc35887b10f661e8c3a2873b0e5e0e8c6928d271a5e0d7458588188747019c0cc8053014e1abc3d9873b0dd61ab43d886a30886111c06180b7003e0e8c1e2821f1b0a244c1f383e30b7e001458643a380ce066402980a70d5e1ecc39d86eb0d5a1ec434f86190896188422385b30886007c3378d8512260e8c1f1466f80ce066402980a70d5e1ecc363801f0cce19bc18b8163163a03ac2ca8cb68cdf019c0cc8053014e48546344157803e019c029866702ae19bc61e8b931ade34846b3819b00ba406c6b485f320da421c05386af0f661cec6998c42987b199c214842500112e4e0cc866f02ae007c033805f00a617cc83680a70d661e4c3b78d7d19fe199c80d80670332014c05386af0f661cec00f8c3d1b022e4c18b8b231abe0664033801f0d5e1ecc3638c7897271acc3c9876f0d5e1ecc39d8199003e019c5c98c689b030174033819900a634ce1ab8011238e0ed261ec66720361abc3d9873b003e019c61e8d33062e2c8c1d48d5fa3d6357a699c66720361abc3d9873b003e019c6348d330cea2df26bec6671b22365433a8b2311560c5c69c8d0f84d2343a6bcc053014e1ab43d8869f00c6000c3714d0f80e208a4593c295018919be0ab801f00ce014c33380b70186108c5938d6f1ace066c80d84491ad241b484380a70d5a1abc3d887b30d461cec62180051a1e19bc69a4d0f8d3608a4625822f080201f2621d1eb07c634d4200869b18952c9e2118157003e019c029866703322c9c83680a70d5e1acc3d987930e761dbc5e9901b1886314c6878b93062e47ac5918d5f8cea366a5c9c44f0cce19a469986750a5e11441f18b9322461a6c20e4d339b3635041f1869b0802316a687c15700a6007c593842300ce066483680a718a62f4c35787b30d8e1acc3c9876f1a1e1ad43b887950d621e8c37080bd06ae003c00881631a6612941db8593040a0c9c2f24d338332108c03f85311965314e35787b30dd61b1c0cc806716ba31a41f08c529a1f06642118cff9a5a33ac6974c438cce406c35987930ede1abc3d9873b0332108c00f8c3d18a6310c675c67519c715442974c438332108c06180b7003e019c6214c538d5e1ecc39d86c70332108c05880b7003e019c5ae8c6907c60c5c1fe83ff080205846c08c5d02ea01240484c439a2e366c8f58d408a6319d42984c3d8d5a1ec434f83a297a7007c3338d911b2a19d450a4b278332108c06180b700ce11142248d851a4a098c05386ad0d5e1ec43d986a30d8e1bac39d891307c600141f08b0d9a721a6c1148c53045e01f2489c263016202dc03383fd07fe10046ba8c530d36012469c91d301250e8e029891282af007c03380530cce188430c839d084e0f140ab85f320da16cc1d18d6f1a42421c0cd8595014e2f6c35686b10f621e8c3a2872f08b214940ae43a382ae17cc836842700ce014c0cc83a3014d2c2e8f584011a361a6c62149298cea2f6a1d1c053084e0f141ce85f30d621e8c397815d0d5e1ecc36386ad0f621d140cc86190c4216cc33383a9074601cc90e83f68747113c2ad83c5084e0e8c906859519fe34b21d4c44f0ab6007c3338da719f631a42a9915a8747007c0338667001e0d741d1815f19da06bc5e9415d873a0e941d5835706ba335c8798d9c82af0f14213839d003e019c02986670c4218640ab8d6f1a42066c2f9908720da16cc2ca80a717b61ab435887b10f461d1439784590a4a0eaa0abc3c5084e0e74227806700a606642f9906d089a029c0ab80670332014c05386b30f261dbc35787b30d8e030c05b801f02a245248388d17045a12b40db8ce71921055e35887a30e5e1abc3d986c70d5a1ec43a28199016e0f14213801f00ce014c33383a507560d5c00783f902c6057c1fe831708a631a40d7859519b1054e02986af0d621ecc3d186c70e5e0e94063c199003e019c007835d02c60c5c593401f80be007c0ae8153018e034406980c901aa338c66e8c3d04da0ce40368cf1069610f458541538752054c333801f00be055c2a3854b11e60e046c448f38aaa))))) (q (q (q (ReplayFast.packedGroup 6 0x95c8d7415b8896030c05b83c5003e019c333815b1ade345c6a08329862e26b20adc0c3016e0f1401a806700a60ca40ad822d038a15446908d471a0a095c41d4551878a00d40338053221a029c35687b10e8a154422c4329888a02c405b83c5006a019c02991cf014e1ab43d8874508b211541ed83fd1ad2351c20083ff20e6312c86f8d6282b7111401a806700a634c469a8259014e054c2568c92806b007c02f866704fe00d402d826b02b6108c19488d5224a421c21887cd01c2031445685df11512356194842304d60e7421687cd0d9217d437447cd948e365a194c423084e10ac2128b5d07b2291c6c2415b95f60ca401a826b22f2016c13f801f02a2017c333815b12224494843901711aa038436480c500da22a40c385bf0f9a33b40bc8c549223235421d906a91ab33c40978caa90b323542f0868d0dda1e74394832a8f3b35ac21d8d668e53199c18b867516451bb62f08da308763652346cd3d087634e22f0c43f089236220adc329006a09ac8bc801f00ce017c333839d02b60cf416786ed0be6421c42c80eb0bc21a342a58729094a098486146ed82b600d402f826b067a0b3c1949179003e019c02986ed210e21642f0868d087a110c69e8d9704c21e7239ac735014d17861ce86190c46147c26585e090b300d402f826b065245e400f806700a632ac64986c904c2329c3cec0a711561cd61d186ae8bc3019c33380eb095a2eec5df85e121851bb61ce80670cce1864311844b087e0ea42ad84cb1a7a32ac1d580eb095a2eec10c90c282b70ca401a826b22f2007c033805f00a6199c0ad85f3191e029c35786b10f661e8c39d872f12221cd4489832f0a8e291c376885906ba22ac69f4735806a09ac194815b0be6016c00f805f0cce1e7418b8b2310ae19d406280e11b45056e194803522f2019c029815b0752323c05387351ad610f46b747358d5e1ecc39d8329075200d48bc801f00ce1cd4197843d0886311c4558d968753112c21f8da082b70ca401a826b22f2007c033805f00a60ea464780a70d5e1ecc39d815b122334d46b590870d9222ac6b4415b803e199c0ad879d865200d48bc879c8753199c21f8d6b02b634f2194cafb065247f401a4329865200d4135805b003e017c33389110752461452090871ade359c80d8c4102ae35a2520c26b22f2016c00f805f0cce0cac2a58da5148e28f418b8b1f10ae16fc6208d84947b34e425c91728657199c6c88d411b4e406c18b832b1b350ea60338053065200d413589111482029c8bc801f0cce17cc1d48d35210e359c80d8ca092230ca401a9179003e019c02f8053078a24442f98c8f014e1abc3d9873b122634d484388ab148e35a2489c6b10f461cbc35787b30e761b1c01a9179003e019c02f80530cce0cbc2a584a5148e0e94376800f14790cbe00f80671b4e350419788ab1b352446194803504d645e402d801f00ce014c33385f3191e029c35787b30e760ea469a9087115635a4039920087531acc3c9876f0a3e00d48bc801f0cce0ea433a8b230a5e0c5c2a98cda865300d48fe832891e711246ae48ab86ba47aa451c3a5001e0d740928ca68d1b1a346a043ab8cce2c8c58d852516290ca619483ab03320f842238d6687570ca401a91790be6007c33383ab1a6a359c843901b088e35c21d5c03522f217cc647806700a6029c35987930ede0ca400f866718a633ac1d58317163e2c8c2df85db163a16ac6c884431b090eae6a084471a710ca657d803522f217cc647801f00ce014c05383ab0d5e1ecc39d83291ade421c2218d6906ba310a194c03522f217cc647806700a6029c35987930e461ac43d1872f0d5e1ecc37586c7075602c4135805b003e1cd418b8163001e0034906821b0b2608bc1944735a2f2350422186ed8d621e8c39786ad0f621d148bc8d2b1a750eae1e285f3003e019c02980a70d621e8c39786ed210e147c1ce86670c32188c2658c9d095a2eec1d585db177d1bb6227839d0a3e11341e2801f0cce1bb418b8afe8ddb113c01a826b24411b666b38d3902b636421f0c199033635ba1edc01f0cce054c18b85251645031e35887a30e5e1abc3d986c7241648340638d68806b017c31286190e6a00d2110c3db1a81057686080a682af199c03891db115100d60ab80350bfa35aa01ac157003e017c33386250c3200d40ae85f304420d0c80d82f118c2369488282d515ca177c57143438cce108c02f8547003e05443748d8920fe3fe42aa81871aea30d46c683cd12490886333842300be151c00f8151073a10d43748da30d923fe42aa82691222464457f415d8846199c2f991a91b4e10d421891e11af900d60cc815700ce014c01a82210be641b405386b10f461cbc0ae86a7159600d40ab822100be17cc83686670a8e152c252807f11e632aa0aec66700be152c252854700a6368c6d2855521120572110c01f0cce188430c80b7018610f4223844b0886311c46a8d291b2e16cc2ca8bd9163a2f6c2df8323239a2d241498228806b055c00f805f0cce00d42f982211a5a34a4697867501c22c8c45588ad018a0c5c8c642218332019c0298157006a17cc83680a7003e199c110839d20360d0c1f08317163e471459143e18cce406c1ce805d0332019c02f86d907c2448c13486ec8db336846a080e112250f8602e801f00be199c33a88ad07c20314134879c87c3) (ReplayFast.packedGroup 6 0x1e8c37086af0f661bac36386ad0f621a7c0018035073a488c0aa83d9062e3484843859521990f6630c86210b66007c0338667163e2c8c42b816302c22c7400680e902ea176c10d8c87242608bc119804d18ba0eae06f808e82ab03bc83680ed0006019c02981551a4234d484380710b2a0e063718347836e08ac117907282ab007c01a800101de488c30c8621073a16cc076806700a641b405386b30f261dbc35887a30e5e199c0aa8d2f1a36086435383811a59086606184391a1a0d746934155803e03bc30c8621073a16cc076806700a641b405386b10f461b8435687b10df2000c0aa807120e60a1c11791a104560b3c0db81fe82ab0e743338d432236165458e832717b500161168005045103be07785f10002007c33383291ad503be2f88003000234a469e8d6b04c601c413a822d04520664002c1b7045e03ba001c001006a007c02f86671aa6000c10c8d59000a35340aa843b051234c42df8a10851309cc8ce4005800e34746ac86670c4218641ce85950b66283a001c001006a354c03380531a8e066410c8d5904ce029c35986b50f261dc43b78795000a353421d805d1a8e35641338199003e000c6ab80c78a6219d425285e50b260ee2002c0351a8e066403380530432356413380a70d621e8c3978001003e00148bc80c71a6100166ac8d53000a10f43534219806a00042f88d52800300d400f86670c4a18640008423014a109c2158425187a2d7434285af0512406c6b48d27043235fa144c42b084e10945ae8c3d003e199c6b38d8523e20ca448c421985e2329c18b82d5156d055633383468003113c01a8669000217fa0a9c4a500fe32da077c06700a6029c35887a30dc2007c83a81ff059e4682001c05f0cce152c25c8d548003000c02f800104f60cf4077918505c223ca077c03501de054c2d787bd04ae43bc692415380be09ec19e82cf00ce014c22584491a4a364412b819b2242029c88c8d3881df353422490ef07b216bc1f48d308003000c00f8667000245e48c2844b08921b62000c00101db06640cb8c9c8003000c0a98155003e019c02986670002359c690901b21de095c6b48d35014e06f43578d230f6617ac363873b016a02bc839822f046608c46258d05008e024c04783fd02ea0f9c10b81608003000c0a985d9003e019c029866704b2029c35787b30d8e000418b8b1f1646058c00680ef01da086458e85670c82165c36587828433168c6918d248003019c029800302a6096405386b10f461b840aa82191a72000402e85a307960ed41b18d36843309d487785eb0b26435a0aac01f00ce014c05b80c3089611241f08d251ace098c05386ad0d621ec43d186f90dc241cc143822f234208a416790771a71054e2ec8035003e019c02986671a8e35340cc901b089243bc6a783d91a6245ec68e910d037a2c7c5918d23014e170458e86af0c821ecc2cb86c70f06058c3da80ef01da1af2001c44f006a19a400185fe800b0e7430c86210b66199c6a38d1d1ab2355c33a859517b5000e0a983c5003e199c001827b0bd616e45be867916f5000e0a9918500be199c001819907c2152c2a384a50a9a0fc2001c3c5006a019c0298003239e029c35686b10f621e8c34f872f0dc2055418b8d2120ee018c00283a5024632720aac01f0cce2bfa063c06700a600d48e780a70d5e1ecc3638215003e45ec0b180eb1929000e01a81550006443412b8d20800705540a983c500ce014c053800123e209d48d380c68003019c02980a70d621e8c37086af0f661b1c35687b10df21a7c00f8d1b1a6a018c000800302c607fc190828682ab00d46a38d3123e235fc2a88d5682a7113c01a86690bfe112c85c8445089605548bc80c3078a0e7401a801f00be014c33386190c46054c19c833d067e0b3c17084cb05120eac12a83db1776086458a43ab878a00d40338053014e1ac43d1872f0d76228c1ed85dd075647ca1edc8d51aad0a261ce8d411a76324c1ae852b095a1b048c583a482a7111422581550162030c05e80b7078a00d400f806700a6054c8e780a70d5a1abc06387b10f66164c3a286c723ee116422a83fd0512366c6b78401062e316c0b0817501210a2635887a30e5e0f1400f80530cce0f6c6b4835d05120e920a9c445089605548bc83c5006a007c03380530cce34d46a08d3104b2029c35681530f621d1422c82898a4a2df20aac44f006a19a40aa85fe83f707ec8434155818600d402f805308960554050819b07c234b46ab8339067a0cfc167815b240e35020adc0c3016e08b411481b7045e42720aac44b018600d4033805f00a6056c19e82cf02aa34b46ab8257014e44644544155806a0a2410a81550d431ef41f4c25d1a390556144805f0186056c19e82cf06720cfc22283c5006a019c02980a70d621e8c39786e10d420eac0aa8d268757019c02980a70d621e8c39786af0f661cec35687b10e8a0f1400f835d24160fa41d28593094a298c10b84590a9a0eaa350c0531a9e0d7448842898186017c0ad8339067e111405b83c5006a019c029883b045a08a40e2822f11521cac12b8cfd006e018c35087a30dfa0a22395c0c3006a014c6a78d0106ba00dc031869f0f621cac488c3a511ab12b464a48a9818602dc02f8339067e20ec114822f00a6029c35887a30dc241d402f80c3067a0b3c05b90c51a3920ee0298d311a36)) (q (ReplayFast.packedGroup 6 0x86482d844319a6080c49442198002014c34d90dd1875080e0008cd5197e16541ce86190c4216cc13380d5089e108c029800d089a334c33a88c702c7029c35686b10f621e8c3a2872f1a3d0296037909102e6008407880a50189058606880d519e1056e0948c8080130004225800d088a108c05b805f0cce00246668d9b1a4e05cc65380e505aa3192052c0dd031500d60948c6e803f000402f8667199634e486381728013000438983dd001100360ce81a11965002603583c500a6001605390930d59000e029806b0d32482a000c00101a2034c66e80030002034402f826d06720d2c67040038002034c0688cdd00be007c00080d30192035400185fd0cce188430c8d531ad6368c10183170e522c7c5918da10b7e176c6cb8b1d2036110c3e685b28007000c21f85f50002034c02f8667003e035400283291a8d000e00080d50192034c00f86671aa635ac19482028003007c02f80350006108c05280090002421c003816102c610d4144815b210500062f880350002000c004800d0846028c00f80670cce354c8c28d2905b226b410b8a10801b1764211805f000a1a940064009800600d400f8667001208640b0821b062e2c7c59185df06a233ec110c34115e9086e0018219235200043339133210e35bc80d8435068508662f880090006108c000801f0cce189430c8d6b230a0c5c6948cab05aa0bc455b409da3422b1a004c003000200d400f86670c4a186404e91a902c2421c21a8431210601c48a6800906860d44431901b05e235a41a08ac68013199c0044163800646a400086671b46368421a84310686406c6cb41618c8a356204ec003002234d404e912307ae10bc6bf8d40813b10cc89389191a81004621191f121de457a002cd531a6209d48ce4003806a007c00180050022421c00381fb013a056e02986670c4218644d68a151422176c10b85bf220e283a0abd01b0b65027601a80050022001c0fd90870006000400f806702a2017c02986670c421864006809d0512346c50a8a110bb6283c2d9839d224642bc053868b20e502760008003000a003401a8011000e07ec843806700a610f404e80a70336088204ec05f000a030c19e82cf06720cfc0008003001a10ec21e80350022001c0fd86b10f4602740aa82191a490556029815a801b34f4139800c80230014001800100be09ec19e801104aa05542f882cf00ce34a48c28cab0bc20ea4075819718c90556001801104aa017c00280ef84f60cf41678339067e031e02992068023001413d8003000217c4006c05f067a0b3c19c833f00a634f4038914d20f208b4694822f036e095c84e40058006000401a801f00ce014c33380ed000a45e48d680a70d5e1ecc36386eb0e76031c0778155001a35ac8438d67203635a40ab85bf23d60f9c007801107fa057c10e8175045e08cc62580df0129003642c91ad01da019c333831710ae058c0b09223001a03a40758175043608bc119823121f645d4195415581de031c00080ed00ce014c0018035000a45e48d680a70d5e1ecc39d86ad0f621a8c00f866702aa35ac84388ab1ad201cc83f84390dba312a0aac0ef018e03b40338053000600d40029179235a029c35887a30e5e1abc3d9873b0dd61b1c00f805f0cce0c5c58f8b2310ae058c0b0800f001a03a40ba821b045e08cc118922302aa0cac39485db065e0eb4252854a8657321c62e8d1900960eaa0aac667003e0c5c42b8b2300ce02c421e8439065e47b433a808f190e012c68c40ef818e0004076806700a6000c01a800522f246b405386b30f261dbc00f8d3501de216469c815500b6452a0aacd43003e129451e8531065503be077800522f234d406380ed000600d48d6801f00be05541c0d1a106a22b1a0aad17900ce199c16790611926152c07591bc81df00148bc80011a7a34d406380ed00ce014c0018035235a029c35987930ede1abc3d986c7003e054421e9148818f0004076806700a6000c01a800522f246b405386af0f661bac363827901de05540638d6a82ab000400f80670cce0c5c42b816302c200340748175043608bc11982310be2320462c8d13230a012c058808e81df09e48bc8d3d018f10fc4274005800203b4001801f00ce014c33380ef20da029c35686af0d621ec43d987a30df21b1c375873b0dc2055400280c71ad6359c6909087203635a486691eb0b260d6c7fd8d62818f007c000821510b241b407680670cce0c5c58f8163001a086c11990fb018e054e8848d2e818f03b4033801f062e199c5918053219a0f8463c400582aa0004076806700a603bc83680a70d661e4c3b786af0f661cec35687b10d3e000c01a801f00be199c0028d6b1ace1e746908d3500ba406c8ce8d69015e031c7fd8d6300720d6c03183e3079a0ff41dc8d6d08d6129425c854d0a5a35ba063c0710b260e02002c155000203b4033805301de41b405386b50ee21e5435987930ede007c0028d2f1a4a2b2c694805d0876031c696400582aa03b4033805301de41b405386ad0f621be4001801f0cce0f6c00283d90176030c2c98153142a0f8633385db163e0c8c14341539b2a054c1dc43db82aa03bc0018035003e199c6a1912307ae4734195867506a2405466d43d980e2029c35687b10df2057437182cf036e4684115822f05010016038800500050556076806700a603bc83680a70d62) (q (ReplayFast.packedGroup 6 0xbc16c8d250b460ed216cc003001203241d3806f00be467c3338173004203c41d48275005e443488a83d9076a0cac0de80691a4610bc16c43a98bd6168c1ec43a7a21a000402f8667199a332c1d3854b0972454a1d3c00100d6330c0698053001a334c8568b1681930a0c0644329833a064c6464289992204a4636428380be259a064c009000233348c280030002330c02f86670c4a186465f80c90a8e0a0c668855519120bc4667835119760b541e2834115810a0e00091508193000465f80c904ea33040de842d00d60964069871300a6199c00680a70d5a1ac43d887a30df21d1437085f105060a1c0ff8ccf042e0c941e2845507ba2c8a064c35d00021c4c33385f1199e0f1426483dd13a90026001805f0cce02dc22480c902e603c41ec8003018602dc333805f019205cc01680bd001216941064161a39e46b46984009816e199c02f8003019205cc078843f0012056e0ad8caa8013000c886843f02c2030c05b866700be03240b9802d045a03c488a80690c4a1864178800907010326000844b001a10fc0b084490846014c6618ccd199e334c665825900d60f1405386ad0f621d148dc8cba8007000402f86670006331c64e806f003f05cc078812918e9000e2f9805f0cce19a400f800322f209ac052828902c6113c03983f707f646dc3a44003803e000402f866700060324039901b07f6332c01781728193000c2f9801f00021c4c02f8667019201bc0b980a501e209a41d483291a76086e333806f00be05cc07880010e2616fc88a42198cce01bc02f817301e20ea2064c00100be332c0b1805d1a1d000e2f9906d003e000402f80530cce000c2a584a501920f5c03983fb006200bc1ab905519aa32fc8758435075a1ccc3b886e522c6000402990cd1981032600f866700be000c2a584a50be641b44b3839d0dd200040298cd5197e33340b1859506ba45dc1d68cbd0e6606e43b886e50401000e30c85f30c420e742d9906d003e000402f80530cce003400183d700e60fec017835706ca41546648cd519a643ac1e084350cea0e9c463872f0f461ac405380c902c241fc61d40038c3217cc310839d0b6641b400f80010e26017c31286230dd2000c1ed80a505e2132c134821900d20f842df90f31b36329c33a821a87c3199c037805f02e603940068cb720e234bc16a90c301a233ea1edc6190c420e742d9800100be333c66a8cbf19a6058c07086750b2a01c413488c50189000e2f9839d0dd20004006906d003e1c4c02f80530cce189430c80d5000601bc0b980a505e203c4134821905b201a405386b10f461cbc33783a9095a42da001c0d5073a1ba40008cd5197e33342ca8002814b199c0524163800247ba00fc5f300021c4c02f86670186007c10f800d02c645e48e183e10dda1a342df83db1b0a10ec6cb43e1818602f42f991790512199c05b805f02e600b4072821f08460e748a382cf07c21b240b08da1195634f4256806921850f862fe844c85130004389805f199e3354364905a82c7000400f821f018602dc2f9805f0cce058c1448173005a03c4116832f07b7406c3648d888513333c21d8cca843f030c05b80010e26017c333843d188e110c6678d9702e616fc016822d1a79058e30c85f30c420e742d9801f0186017c31181630d92368c6948da10b2a19d465584cb043712b45e44163801a17cc83680c3016e017c333816302e600b4078822d065d086630c8621073a16cc6a082890435058e21180c3016e00043898cd5197e333482d806b0d3608b461d81b70192339a00fc0c3017a02dc2f9805f0cce058c00f800d043e45e48e1821902e600b4078820d07b6113c2d5844c843f058c00f800d0be641b41f0401f818602f405b80010e26017c10f8c410886007c2df8d8487c3030c05b805f0cce08640b9802d01e208b419783dba0360f66652812918f90cbe0008713222a0ea4194c5bf0655086606a8423018602dc000871300a6199c6658cd52036416c66691770d3608a40358cbd187608bc05380370802438403e4163818602f405b85f300021c4c02f8667043205cc01680f1045a470c0a9820d0b26058c22183d9065d058e2f9821902a602f433380b700be05cc016839d018608342c9822d238600bc1e280d5089e108c029800d089a0fe41fe8329089e0e74226800d018602dc333805f043205cc016822d238603c406a842300a6058c03480a70d5a1ac43d887a30e8a1cbc68f82d882c7030c05b866700be08640b9802d045a470c06a8423001a188c30c839d0996350c6a08c930cea12b444d868682a7030c05b866700be05cc016822d01e2000438981630886054c1ecc19d196e329c1d5c5bf1925054e8e180010e260cbc14481530b2a0ea665b83438252321a197c0d50846000c195cca7025231fa0b1c6250c320bc41ce80c3016e199c02f8173005a08b48e180f1005e0f1406a844f0846014c006844d07f20ff416c816306534184034800485b332cc0948c8482c7470c06a805302c60a2403490da8513350c2ca8d1a82c70e7430c86210b66470c06a8053043601a40b1421b9a86346c649867505aa2ba210cc0d508460004389805319aa099c10c9179216a416c221800d19a6029c33a86ad0d621acc3d887a30f261d14397876f189e338a10cc00119aa099c1e2839d01aa108c38986670c4218642d98cbf0b2a) (ReplayFast.packedGroup 6 0xd0406b913d07be031c648805520e9031e02b9074814f189430c82f11a3a35648cd834502b5026e312861905e20d4488680c7014e336466d8cfb191a0b5404d40a7813a0664033834101ae44f41ef83a700aa029c35987930e4605542df81631a3505560cc8d2f1a860b548e440c785b245ec8cb407f8002309400580a5018e02640aa807f02e70004602416385aa056e3388acc80ff44340008c0d210e066403380d700ae10c41a080010cce056c2a584a500fd056e0388001018610f4114822f1a8905560058351014a00043338c33180a23c461883410cea2d3a063c00b06a2029407080c681df10f42ff40e1800230cc6078c050b7e0c5c83740c79a6244a46ac40a5801602940388275045208bc008910d0332019c04c8001181a301487c8057068241d2052c00b0c4a18641a882f121420c5c0008c0d182630145ff834105aa2aba051c001184901fe03f8bfe814300043338c0f1826301447883170441002e3dd80011832000461285f320da189430c82f1001645dc34d818700ce00043338c0d17fe30cc6028c0917ee015c16a8431007a05e4065890b21ca0f74484400b8c4a186417885f30015026e18b88ee801700040058c0e80bf038421e80c4806b460403e400b862e002a00fc903064a243a005c001181a2ffc55d8c32801317f42af40038002301406c8c288003017c001800b000209dc004801f21ee056c22180a4803f0024000801f00050026001800100be09dc19e82e106720d5400480030002017c13b9179014a080c0ad844b210d00260009179001642ec58081628003017c333803500e600040b9802f07f6110c0ad4001806a01cc004800b01360284001800100be199c65f8cc3014633041398339067a08b419f82cf006205541fd40a3801200046618cbf0cce00d480d8ccb07ae002c051809b0142000c38980530c42186406390870b6643ac388896d219a426434a907f078a333a063c00b01360284001805f01dd00d6001805f0cce00d40378173005a42fc063832e8407002c0008713223e16fc89640c78006017c004800b0136028418f86670bb209ec19c833d067e0b3c88f90bd02b6112c35285470a9616bc2a684a507e2031c694415b8016056c097819f19f1056e6468195196500d6004800b01360284001800100be014c65f8cc3006a01c483c8273045a08bc19c833d036e429201ac0010016026c050800300be058c0778cc0803f0324003400b8506017c005800302b6007c01a415b8006017c06880d508b6467a01ac28300160024333901b0006000402986210c3232fc6658cc304ae00d484385b3086a16548d188092241002e001800b02b61d84001805f04ee0cf41708203026a31ca101c00300be09dc19e82e1000245140a08c9882b7000c005805f003f09dc19e82e100024552005c0030c4a1864005801f233e054e8b487012331007e06880011975002e001805f0cce189430c800b04a60ce419e801f00de05cc176802d069608b43509016803f000c02f82530672000465f825722ae330a005c283001200046618ccd197e002c21884250d4a333a005c001199a01ac001805f00a6029c89086b102c633043d1827b0dc243b419e40098faa000e0008003193a331c333806f00be007a001c0030012002c8bc816101920ca4333901b00e6000402f866902b6332c0b9802f02a60fea0adc66700e6017c029820302e6467c01780f107f60fe4211843908860ff40ad80a700d2324c8ac8d4082b71ab43d8874502b60f1422a42038002017c02986671986322485a8cd501a610d405386b10f461cbc1018cd706ae0d9466483c1074a1294256854b19a5080e3348153887217fa064c4452309002e19486670012406c039800100be002c665817301e20f62005c0030012443401a8667203601cc02f86250c32188c005817305e200bc1fd81530872110c6558d291b46368426582d50cea12b4570400ba21a00d41eb800100a633546618cbf21d610d406991a30192335c1b28cc9078235e434a800b040103260008cd5086a0f5c8758cbf0cce406c30c86210b6610e422180c9199e080c45240358cce406c000805f00a611148f88cd7005e0d9482a8cc91986332c85a80390782034c031869f0f621ab405384270be2333a004c009043245e40b1866700de017c0b980f10656002410c917902c6199c037805f02e603c4000871322f200d210cc32900060024836821f0cce01bc02f817301e20cac004906d0006087c10c821b0862421a10dd1130cce01bc02f817301e2467c10d806b0511086e6388c948433086c10c421f800233540b18cc3199a32fc0358431043e034c038800100a6029c35887a30dc2322416a834703fd0cbe0b1866700de017c0b980f1065d00d61d380350b7e0d0a1d3c3ab196d0b666a78d310b7e3562144c22f00a641ca10fc193197503260388053018608b40db86e30402003434a83c5043d002600491850652000c00480c9074e01bc02f866702e603c414480090cce017c00180c9074e01bc0b9802101e200bc16c83b507b10e064af895d064625ca16cc0090cce017c16c854b094a000c06483a700de467c0b980f1075209d4072910d00a6164c88a90cd00d206f43728d230ee21afc1c08ca705aa04921c0c6250c320bc400180010e260f7c1c042d98006002406483a700de017c33381730042)))) (q (q (ReplayFast.packedGroup 6 0x3af425c8eb48f47194418383468f430374049479f811a062a3cec26d06791e6e1aa805f0abd1e662b08578823f03c40b54119823e006408c479788ee0ea23cac4f70f011e4e27d87808f1b0dac1da439b8cce19b21c8c391003a0e6a3c3c0df01251e16024841306ca0e4a3c1c53105691e0623b83da8ef71d3c3bb85770c0e122a3bcc477074d1dce32b82ea8ee311d41ed46f3893e1bca3b7c38907651d7e82091428ebb113c26685568eab148c287474b80ce01ac39684710eca1d44246474984e60ce23a1c10f074d1d062b6856b00651cfe1468b268e7704441654739852617fa39bc29f06391cce03580690e63158c2e4472f82220f6a396c4710a211cae139912a8e5300640f8472786c60cba392c04901211c8e40c910118891c86161804b03ed1c76878872c8cdf0154256866f0e62049229ec53d08fa0eda388c5d7083d05b6289816c8e1b11f429983b68e0307cc0fa82a5058d1be6283854a8deb18cc33641558dea04a40aa46f59d6e04dc77d46ed80da0622375c5d10cd91ba61b7836d0c591b9e21d83b48dcb09b414c46e385460b12370c02d02291b762fc866c84df09bc14c46db818611aa36cc5fb0cd91b362e8824e80bf09b40d3805e8d8b069c36246cb822e047c07982c48d930d641d245e38b9e19b222dc6e708b6178a363c367072d1b1613d90048d83111c19746bf853e0c6235ec03103ed1aee21d832e8d6b0af40fb46b3887611aa358c5f70cd91abe05780ad06711ab62dd81f28d5300c41ca46a7838e07d2352c62f0cd907e601681f88d47061404746a1859e430a0adc59102b5114e3a284528a5b14b4226469b8a9a141234cc58d03e51a5e06f841701251a561b1839686cf0da41b3862c8d1b1c3c381468b819a00f411b868a85df162c33642e785ce187c177468b80ca23d201ac06500691a2602b86e282bb015c0ae468781964392342c05d202119ce1b5901284ff09fc908466f885e432219bc05d066d199602590188c8b0004478460d809644ba2f2c0af1445178633390088bbb00047fe406380a6018a0ffc05703fd01f6032807c843b01a410e415f80ce057a03cc06500f10f9603583e4874b01641d243ad80b20eb2102c0570409080602b8200824b015409243e380d60f8a03dc06500f517063d487848b5f1ea43ae45978f521de22c8c7b123b11546393871c8a631c9c386452d8ee61d7a295c7730ea914763b987428a371dcc39c45198ee61b3228bc7990f1913263cc874089471e6439b44a18f321dea1fdc7b707f5127e3db8786893b1edc3c0445b8e4a1e5a22cc7250e950fe63d983f888ab1ecc36d444d8f42183221fc79f0c190fee3cd860c80271a5c00943f98d12004a1fbd15f0dd10fd602d9146839f193c0e743f380e2408a112c07104490fc6025901c87d301cc1f9409780da025a049c06d01250b2631a82c8859718d4165420b80b6082a1f3c07307e90f8603983f88427016c109420f80b6083a106c05b0419084602d8210845b01c4116422780e2089a114c071045108ae038822a87b718cc24f43d98cce14621ddc6670a350ee6333851c876f199c28b43b580ba0ed2048c06d0121023e036808e812b01b404a43b38c6216421d5c63309450ea6319849c874f18cc25042c78c6a0b1a166c63505990b1631a82c4868f18bc332416d80de05b20b5c06f02d505c60378170868b01741db434380ba0ee2197c05d076502761eb809c86570004887432986d6402a16cc00118610a260008c2885070004610425380023072110c00117fd087e0008bfa843700045fb42198f321bd2101c5d30cd9058e2eb824a82b71d1422b415582863d120a9c05d0775031e37087a30e41027600586250c32054c005809d066a46d404e80c702aa002c4e4866715c600045ff8c1705a230320aac7bb001609b404e833d034e2724855850919f204c46b040e18e4a1cfa04ec6190c4a0bb4167809d001609b41a58339034e000433388f102a9027604e800b04da0d2c19c81a721ee01ac06391770d3641e41178001180230144788c0917ee03ac01e8179019601e40af86a30f621b12063c001018d0276005826d06960ce40d380c121ee02843338c91191232343548cb3215610bc070809d02ab47745a540e1801609b41a58339034e32248558c8d0cce1a6c0c38c3702f2246c33e894a813b01ac64983a704ba17d42f58cab0b26036483d82048017000460c809d01c245e41a8800b0002304c5ff8c05068244c40008c0f182619a486580f117ee093482a8233034a29243398c3081c3000460c86250c320bc404e8351000230346098bff180a0b541a08990813b002c0a88713013a45e40008c25018f303c2f985bf1865027689d800b0c4a1864178809c8143015402b8c90813b0544389806f0002199c6068c25180a2ffc02b826300d6064c16a85f3186610c42df8c0f222645dc34d8269045a08bc6048bf7005a032c01e803520aa0f740d28ae50cea30c2005c7bb000230640008c25001602741a880a0814f070c0fa40a5884a10c46d140a1a2f2000460980a11602038204ed13b014617cc0059179000230cc8948c0e813710bc2188da680171eec005913a80ff09d42f5400b814601fc05f80b300160d4405286250c320bc404d8229013a336467d8c8d05aa475c0ad409d845e189430c82f1013a44340cc8067014e) (q (ReplayFast.packedGroup 6 0x2c7e02e8fc51cb604d47a14b0b8baa19b257dc1030925201e3f68b0b09522c7c4038afa963f017473383c51fd12c767a0812f1eed2c2e3fe84d91616193c3fb4b018ca20c1c5804b1b856e20942bb4afb817a02e402e8b1b0a9112a62548afa89873c6c70b812f1eb512a658f84a9100e130c585cb0b163a21ae435888f09de219a435c4d909ba21aa58ec05d08ea131a585c7fd09ca1fca403c0bd0172193c2a444c3900e0c242548b1f098637c458580bd017201743278b1b898e11f42a344c3963e130c7a3812f1ef1130e2548b1f00ba17dc261864f1fea131a261c62f017a02e45a5854289532c7c58d8f4b098612a40978f7c96372c7c2618b1b095205247884b1b89862c7c09b84a980ba399c6f984a91cb5130e58f805d09862c72403cb1f068e2c7c5dd805d0986193432887f70fda1f8440383a116352eee05e80b9123215225a4cddb027237f258fcb49163d2d765a78b5d17762efe6e381311b752eee09e8b93824e37925aecb4f1bb636fc0958dfc969f2d3c0a3812f02763aba5a7cb4f1da204d47554b4f825205047824b49817a02e42a3866316912d2e33386b09693199c31786b115fd2c9e0a081291e612c7e16c862f0cc61ac458f4b23825204bc76e4b1f9f963d2409a8e62963b226433d888e90e321c433d886a9637017402d8fc51e860b447d14b17825e04ec75c4ac78206450c385852b158d2c5651e9142961b04bc7b14b0b8fee048c3f047db8fc20bd43ed4b0180b60a8c1764aff95fe3cc471d812f1ec92bfe57f8def0262381257fc147026a3c32296c6470a5a412a57dc7fd0d061f9a57ac2570d112b8e0dc826504012b3622483b4959702c405785ea9577104c1f4c36507d12ade074817b02bd144e2899052955f07341054a47832e03ac0924a2386e618b222dc5950b7e06f422d820093ef0bf44c549c9830e062c07890529253145c3b3449f893e1c0a488c5310f5e1972465c4751173195c31648ad86fa22762b185769127180c3028a46911b0dec2bb485d830e0614022809290970a9c08582ca908f175c046824c908b012404b47838ac615e43c1877e9087050479648418c66178a41cc4f9123120b616a80b501660cf41a7481d8cf222e2226c44d0f9714ac24542d585aa203c3e5881f0cf220723e9c5cf0fa520a62bc882589421c2240fc06d00e20a4c4e4480b853a40ca3fdc29d056d1f2e16a880f0f9619e442e47f989ea1dc23fac4eb0cb91fc619e83508fcb1c1489a47d380e601b4231841c8f970b544078a110fc61f943e587d30fe2085c05a80b3067a212c48847f180e2232c3f8817902f63b3a3f8c8cb00da01c473781771d191f96039806f0cda185449483b90f861fec036806f02b230e4631817d19711f8e05a80b300e60cf400547cb955e0c6c2e7807300e201bc3e187fb0fe2202c0ac89f68f8f14ac3d6865c85ab284416a47c58b9a19b21ddc06d004e005c037811b03110b5616a87c306160eea3cac4f70ee10eee07f87de85ab0b543e1431b80e601bc51142d58fca1f8c1dd8027002e0c2c08a806d00de0c6c09182d50f8a3b040ac87f90f2a1fea3e2c1af026604bc44984f71ba50b563f183bb004e005c18581150f260b521ddc027002e0c2c08a82f300da01bc3e283bb10721f1c40f8841053e0adc385852b063620a4563884300e611c4422870d1576211a3e2c7c5020203fc41247c58f8a040c3e543bb8fea1f0c1dd87e49053123409981371b7d0eee013801706160454036806f07760c6c3fd81591b7a04bc760431b9d5239ac0bc8eaa85ab0bcc18580b50052082c18d84f9016a02cc038806f067a0b544168eb085ab01bc41482d5113a22b2414cdc9026e3ba218dc2a100e201bc41482b70e060c6c416812305aa223444ec1591d8520b675683171d5120a6037882d105205640918ea886370a8438791030636056444682db8c960b6a1ddc027002e0c2c08a80b505e602cc039806f12360eec1dc851f08da0cf41508ab71052227415b83270e163ac46e4852b026e1232563c46f09aa123255dc4e5035e198c76d4ab78c96048c26a8101096640d42464aaf804e005c08b4a47891a290615b8a3d8a621d5a511c477077128460368a0f80de061a4fbc21707ba3d5a4e4c5d10499259e10b831d0b8a145c38c48cb80da01c40378e831e9e05f4762484b90960c9c46548ad915a0c9c42249138ac615e2488c06d00de244c4888ed302f63a3a3e9c6790fa5244e4898f5092bb18d43364929804e005c31a86330239246e039806f08fa0ee248cc64f068d244e763817d1d0924460bb81791ce1243e13881cb0419242e13588f092130124049490393ee278c1bd89d091eb111c34241d383a2074c31648f380d209544d948f183860832477c1b903c12356208866c918f0f647fc48c59f7a0f2c7e448ab88920d0a43cc4f50e5f11d4397457d8ac615f2436c04f0d8d2196436886506fa21e2436c37f06f221b2454c40107fe39ca452c7510f1505560aa88a50252050c7a685bf1e4d229645281371d5a16fc75f48a59dc216fc77f401381c2004a451c05d0985218e28483e290b30f3c1e58f3a90af012c08d484f8b7e0f9241dc07104e603123eac0f720a51f3602780328f6f15bc3dac6550c59031e12f81bd05aa0814063832c8f670ecc2e985d5012d1ec622383428f1b11043c647a99d76) (ReplayFast.packedGroup 6 0x228c7038e611be2154c256888e802700e41af80130f8920ce0ef82bb0ffb20942bf47c587820f1c2c087fd06c116060df8d7a86c30f1c1e083c50002367c4248fde86bf004c01c805d06be0d841e781371e7d0d8602e80011fca362c1e588491fb90d7e01c801300ba2c7401c83cd00021604000805d1ae61ac201cc01300ba00e41af83610f8a396472b83c91c96017460f88488f8b00e41af87c5185639841de88491ca11f1601c835f07860efc7278c2710910d86009803906be0d842c0c1bf0d61116e22a86fa86c31ac402e8c2b183e0efc60d435f817a02e402e86230c32199c263854a85a7121404c41bf804a00543198631072d00e602e8e5b1cce0f0c0df8e62802700e41b080130aaa06fe16c8c2f0d6102ae24d845a80270d840df8025002a0b4c00982d91cc60ef41af8e52802706fc1b082d300260ef401280150b0202ac1a4835f1c6d160602d8025002a442c1af8e1c88b7160460240ab817a02ec0128021002a008c22d87c50936046c60282c319ae121440a822d0016092c055880da3c642823e2c4b104a619b222dc4270b021f14714825d0bda20fc72a845b1c991f1605d80230ba2089a2c0c49b177512c601080150c6a18cc08d4485817a016c0128cd70243027405140ab81323044336401386c20a24613866d0b9e0b4c1b081bf007238ec242849b1c9e125c27a86631bde016c71080bd0156009400a84b10a0e160408882c3012238546dc80430372004c1f38e5e802701941ac8051085a100c43a83e30242004a2c0c021002a04542c087c50a2a06043e8ce5f080636e23e2c0bd004a0f9c1dc458190fe19e444044b186c206fc01c8e3b090a13d405e80b90a9512163318c270512008400a811b0a0219b415f84bb096a2eec3168e4f0b02173c432887306f62212169c36100ba396c0df802500420b4c2588497096a1212258c2d306c2017401c8e5b037e017471c8c1f050602f405c8021002a152c27a84bb023619b415f862d0b0201745dd8e4b0b9e219448142d386c2017471c86630072396c29982d306c2017471c8663101a0d8402e8deb099a06fc71c80391cb6380c33185330246140431e865d0f4e1e943828759096219e415b884d1066044418287d1035a21821b0c0390f8a0d823fec0010d611f161e083cb0002017434f85551b1e1ac234fc05d1e7e04bc7ba4361837e0d8401c44af9eda0f147b7435f89360d7a1b0c001004a00541b0849b072e0e4c101c63104050d8602e8361078a2f621b0c36109573ce40978f6e86c3155479e812f1ee50d7e1cb83930ba630120e0c6330f8900e65fb8039116619e445b41bf837e01746e68eb5025e3b5a0dfcbf70ffa06fc1e383c503810b5e3c0854a838307045918ebc8383070458b8ed88383155475d812f1db506fe0df81c1007213e46e983bf05ae372a0e0c1bf1baa2fdc0e083bf1b960b5c27988b285af2fe410f87f90d3d07065fc821f1ba61ff43fc85551ba21a7c39e41bf9baa06fc01c886b0a06374a0dfc05b1b8636ec6e380bd00a236fc0998dd30aaa374439e8427077a036433182d3074212ac25781bf05ae0704032806b00ce36a46e78dbd0a2a2aea16bc05b1b86099412b8dd70be637120e0c191136641f416b41bf9ba6371c331805b1b8606e40e081bf1b821dd43d2858d0af6197445e42d7824608120dfc1c1037e0fea169c899112d003e2ca826521b2434c1d6800f06c20d7c86182d705a619741fd87a4982f374c1e18dd0913319e444c4bf78a9a2fda606c5f71819304e3588e3a981f189c30d84c6981b3014604c6330d613016010801512ba046a3d6c51b0f591a1e03386869803009400a86330c620e5c63b4bff9e5a04bc7b04bfb87823eea5fbc0390cfe20325edcbdb1eaa05ec7494bdb82fa05dc74444b18c1618142584bd99e6e04bc7b64bd38c621f125a5c5890cd91ea609d812f0f512c7e02e8f0b02523b5a580c5d7011a108241fc0bd004a20fa438c8711b7e36a40bc8dbc90e321c46d6817b1be921c60be81771b55219e0ef857e909319b4421c025002a173c2c48394907f173c1f3480780c638e23f9c5610aed12a6149835480c70f141e58fb68073201c254862f00ba016c01080150cc600e458082e720d2018c08d88710cda2eec39e87f310020ef471c812b1bd5200671b812b1bd11fce1e5812910851cf602e873d0fb70f141e58eea8e7b01741d2cdcd077a372a031c8070cc612a405e80b909ee15244388b1f078a0ef471f8df31ca604ac24d8dd48073201c33184a900ba00e403187ed078a0f2c1d28141026a3ad424d8f36874b01747978fb70252126c7714063900e00e427b83a5107a018c43343a5900e00e427b8663095201743fe84510fee018c41f85b90b9e21241d082831c7225743ed40638246201c27b80bd017215246f940398072018c4038025002a16ec1cb86630fda1f843f9880106fa38dc1688de880c712a42dd88070cc6009400a83970fda01741e283cb1f6e018c09a805d1e6e0f143f64063804a00540314039900e198c254862f00b6442c5a584a517a600e41d281351e3e1a7e5dd866c874b016c01280151f2e018e2dd83968073016c01c8f1d025e3d7201cc0390796035402e805b026a3c84031842706b21a7c39e83a497a7016c70d8ddf026237ea38ec71d00f52eee01280150b120e5a5a5c4ff100d))) (q (ReplayFast.packedGroup 6 0x46a619c01d03ed30c607e82b6985f11fc0194c298a561df2612c44504ea3062610c9290a21307601d8034983308b40188c44982f1e9c382874f056e182c2464c138cc637f2606c55302b53016240862c980311c4396903909152fde33c891e97e7036c00248c5918a38f25abc45f16a311142ff4aa7954e19f43418be4954f2d5c33d8b5094fb1cdc82091348b97159c2ed85ca93ef27dc553867d14f92f661c68bbb83da0eca5a0c4630ab52c9e27084e317052c8e33c8b4093ef1a0c33d8a84899f138427184cf16e923be5d68679175d232e33c894e917719e4553486f8c160ada40dc6390c7e29da40bc4e109c62a2a3d4c67915091a86010866c8cdf05243d4428781b60a1a063c19d018d17960cf866e8157015c05545e1860627da256c633119510b601b88ee84ff176413f405180760142169c0dd0bc902f600085e0804b019c333806b199a406c6658069198245e465f91f119aa188430c8b228047199c0b8802f02de030462281a30015008601180bb045a008405c9055216a08843dd80eb00ba0a0c0128667017a3114051842d05a6016c8858257095a0b642a584a5032e002c87c86a10679144e0d2851282db06940b646f790320f9c23b8365074d1bce03380690e6d08ee3ee881700d6019403486f31036173445d81df04761bdc28e840b06f621ba379c7dd0ba21734032806910061f5c379880303be1f5a591c5950b66202258fc5b7101121f622384b90e4d206e2e8881a90f7077c11d48178b9a205c2e7887a902f173c2e8806500d2205c0ef887d0de708ec3798732963b13ec1a34abb84d608424d9c02d003207da479c62b05d9230e06f8094917b112c45bc1a70a8d22ce025811c9163191c31e864317e505160a28dba915f195c32a834491470dfc1be89ce8a2703e42894899838a07d244bc47707b122560d2811e911f033c2158034911315c4019488186c61aea43fc5a315990fce0e583f290e7233c47281df11a1210e024808e8d3f374c09a8eba8a9f135426c81bf89be2eb200ac13b1e1d003e00780150a9e1a7c1e081bf04421ac20dfc1bf193d1a7e0078221002a2ff434f866c8f7f14246f6469f90861a7a2a7c00f002a153c4218015001e153c0df82210cd9153e43f83c1078a3ce21b0c633036318bc282400f801e04a42a787bf001e0d840938173036221cc2aa8e0918062202439c00f0a9e049c44448658c2a183c26541b18cc6140c07e8663036214122a7c00f024e05cc2a7484d88e2122a400c1b915e9150e28385428fef07c41d946efa2ce1bbc47947bf801e04a4007812d185630b400a87bf1ca20ef43588e608f83187431582f08f7f210c4264361801e0d2400a83611bca325c1e286b1164d0d86007812906c230540078349002a20041de8c1286c3003c0948c1506c112ae1a4866c802b003c25580fd163e0052255c00f02760052028c17d00a102ae03481bd07f10146065807a8073195c1784015801e01746f581271c05004e31383a6801f004c01c80ab095621cc00785f700a2005443284ad0cc6303439ec5050a0606c623a83a680a3003c2558349182a1ac2007c4ab015601740078e391c6e0ef471d400f815612ac39e88730072004c28f805d00b6014433185050a061fdc24b888909961864329888f001e39747258e1f1cae10dc13280d90aa61efc0e088af06f6056a007c0ab09561cf401c86630026147c02e88730a06141424b84cb0ca6223c44484a50fee133402d843310fe003c1de85531c3a39542ca88b0801f016c0288e211cca165445888c30f8206c4007488f817a02ec2f5488980ba22167008e05077a380a439c4ab00260054439805d0506220628f86b10ab521ce009851f10e62202435c25710d5220600984ad09560054336487f9bd221d61de8dee8e7b1cf46e844ad8a3e02f405c805d004a008431186190cce088466b9055099612b43228888802b008400a86350c66046c5fc48738bee156a435c25d1c491a7e1108bfd1bd20ef43588dee895712ac34f800100ba21ac63d866c90d70004258866c90c33fd41d3469f90c20f2c25585f70d3d218625580ab00ba3db402e812f1e6d160609784ae89570f141e080ab0956000460086b11ddd12ae1e283c1000202ac60684aa894f163416540ab894e00e4009851f00ba160424d86630a0202ac424c6230c32132a055c039015616023fbc195033e376a2c0c21f0a9d116622c845683ff06e40ff454f837e2122253c1bf06c30d24424435f86be38e41e68fb686bf0f1c1df8e368073004c28f835f06c2129c2a785570071153e28f88a30aae21aa253c05d0a3e228c72b8e591bd6153c2538557111d0d8628f88a300ba0d842c083cf0fee3cfa2c0c05d16390d7e430835f078e1602430c35f000201744308ca30d6121861af80130a3e228c3fb800100ba362c358458180020f042c086b08fef129c3fb484d985630b4336435f802621341af886090cb0174141866c90c3147c05e80b9004a00842f884b10d62335c82a90bb001628a404c484d8026147c451805d1b9a36ec6e984ad077e372c435805b1b8601746e68025002a118c2f883951bae16d4426435f86be17f402e886110ca3bd41e78ef290cb0f1c1e28efc90c3017460b8dcc909b165444a483f878a3f223e2c3cf1f810d7e258835e890b361c1e58d7286bf121436e40398a3e) (q (ReplayFast.packedGroup 6 0x358e5a888189ac319ec4eb407f8b6a01fa6afc655017618b2558c323156133061b18af0934f26944db8321139926464d391d5132113c62788cc0955727f44268a1494cf29e410b8aaa80ff01fc0248a6701ba024c209829904d604841014d5d8cae30126acc1070065299e03f85cd0c62299c1b28413121202c466b866c95e30a94153803281770aa46ac40b980b602ec05c4a6780fe1a5c2e686038c0617fa52ecacb0bfd1a5e024869689c3293453384e114b9180e2e686310c0619b217fc2ff0cf22bc203fc58d00fd35661558032934f0c9419389a694ff003c3f64603a0a2002a2f0c603091501fe04685cd0c6201fc1b2839b07c101fe024807f00da17343188d59070e19b401090871aba0c541a48af10602178453f4d5d82222a026acc049011a1734318839300623564125822d0cda09cc0054d59851a0834090866c99a314945de4bad859a0b2c151831289db13b46688bac9503212c16582a5006529fe53f8a8096532cb42ed8b289aaf0444166407f8b9a01fc2f9824a80ff1734318807f018211143a4800b0cd9355632b8481055618b26a7c4730a52412a5c3cfef006604241ed44d3970e353c2694039917a00e42a04bb7811a107217fcbb705fe28ca5dbcb5f06022a1217fc2ff13192ad6191832515692e1e5c38bb709c22fb26a7c4e709c62e026a3c2fd131933562728cd495e317844e54ac395e20c9c5614cbd997a25d417c89769a8b03cc07a862c9a87198c7dd4b3f88a22cfa05cc0b906720b9a6a0c0c50106272269fc31505cd2f2631d8bc8967f0de42708fde902f0c0440b4b3581060a441264b33966613a459a4b33967e13745994b3589aa2cd25d4cba909d213545ba472388c6157a1f5c41d0e460fac8034b6b89d613cc5b54a4b89be13cc5254ba9975213745b647fd8ffa0ad253bc2fb14ed34ae79c8de9078a3cda34ec64b08e60f74294869d1a5534f6649888c9a77158c4464d3994b2077c5494d3786c60d1269ac5630b851a3e222868e9a670f745c74d2b8a5234aa4ffc46f13fd34c60918f329a5f196c591433b84da0cea696c7a70cb934ae23990269a3f0dfc68f4d298d62157a693c6ab08ad2cde5c3867d166d1d6e3ad884c9a4b0bcc1624d2386160d3a690c0b10a95347e1be8b6288bb119422e80c4985330a415a4cbb999a32ea494d02f06a9143e2e189290a1d346e329862d111315bc4444d19994200ca68bc383074d344e02783951a1f00c40fa4d0d8b9e10822cbc59719f11bbe0de82550ddd341651e84909a03077c4b94c29904a15f23adcc290af912ce15b875b09651a3e039868e99ff17e41aa4cfd82a2061267dc51b0ef932f617e8cbc99f3158c2e24cf183be1e0a361c7050d8533b600d802d023533ae22283711889339e49485c299c71244614889c880f0f742034ce1898a131c223854699b706140c38045023533660818a4099ab13bc26c8b6699a713a426a8b7299a313bc5b64ccf818211aa659ccb31fd933362218818999711fc3164cc988722062600c3d706ee10625d7c4730a4240a2552c3dd17e12a5e22183e695171d442464a89803600c41c94a8787ba30023dac6310ad21ed240bc2fb12e9153e80d84c089db13942748b7e89a713c45d744cf899e2a2c55284e11535133e267881709da2a1a267ca8909ce2a5a0dfc1bf099e13c42a78ba8837f06fc2698cc8837f06fc5d344d389a6139c5b94cc996fe13445e14cc79e6638f40948ee69987140c1d44b4b8c622d2a660c4df09e62dca376c06f0dd932fe2b681d4997b0bd44c84cbba036132a620cc41083d30c61b283e68c1711b43058c31074d32e623a84f707511d6e382875a996f0d941f04cb38b5e1d92655c045011d2fa632d8be89773148c5dc4ca783be25a2652c02f003a0452650c6550ae218b264ec5290a462f0a64ac6270c3a325264cc08b0716108264ac2070b652f062948bc099273fcc32e4c91809a0e52524cb3d00ee29225cfc6390c762e7a647c6530c59323606b8800991311dc643c04f00960e9a1b9c5cd06e532162e786a48e73173440c83e10872111439c83729903174439c4c7f88de1f2e1be88ad0f961df2600c379180131f60ef895e891b040c2464a2394462402627c8bb189d31e621c8c7897d7013c1cb477b86fe1dea5f4cbeb0cf22fa263cc463103131de05880c305312906520849298eb040c629cc530ef931ce1bf889c98e30dfc2bb4c6f853a0ad2636c65505d931a62b1882898cb118c2ab4a7f94fe2a12631c5d90bfd31860238096944719e447f437186e2288a62eca730cf6299a5b2c37d16c90dce018801d06e52fc62b385db0b8522ee33f88ba919719fc4654b97972e19ec5d247f797e219ec5f1437386e60d943fb4c5b87260eca62cc04701212fde3408bf694ff176c53f4c5581be0242629c52b092523be477867b0cfe2eda5f4c67b17d1313e556867b15492d4621c8b50989710e41f34c4786d611041f34c4384f617fa4d0c2f713413106622843908412ee62928bb88e870e2c3a145978f16165c44e4c3d81e2045238dc115074d0c7638d831c964730f433e8b22987b2d0c3408bb696b72d6c33e90e6987730ec33f86810cf22d5261dcc3b0cfa1a0c5f64c3b96be19ec5a94a83950630e634087a895072ab433e8a82986f00b4017822d0186311260cc0bf0182306261ac02f003a) (ReplayFast.packedGroup 6 0x2efa744c02f072909c6018802f055a0d9a0e5c1cb04e2082a0a9c44106d6054a742c1f3014e3a0e151830500960b1a5aace8316aa06bc48f4e83836606b44a74e7386ca2a5a738c5d1049539be08287fa9ccb04448244e5f8c56187c2624d918c6a364272ec33306a5394e24084c69bf70c148244df5860a1b8a67cc5630942145c67c85789bd3199c4ae454fa00e153a0afc04f0da503a6074818f02bd378e0978f1a8d4317b43504ddf853e0fea67cccf903ae08541254dcb8c6618b424b82ca850f096c1434bd98bae2f623b7c5d30edd0a4680d800a85170a4414580c4922324448a14dc3809a407c08b4db981fe450a6d6c7770afd143623981590a190e4e0268392988709b46214183809201340c14dab80da01cc20f4da7898e36966b484c49abb02ec6ae4da38276049c6f14da188e212426cec1a7067114f61db83b90a7a06940624d9b88ee11ec8294cd18bd208b264ec04d02352f5664e8cd117a9366648d84830065365e0608d959032002a142c56d0509332e23f83749793195c66548b191622f22146c24f04a20a341164d9185461eda6c7c3eb0aad363633c868109e62ce211cc21704712e4e5a78dfd1726371a03fc07f1b1336246c08a329b1319e433e89ca893f127c2e24d858132027c10d4d818d0227326bfc5330ab135f61c38479074d30163298c04850b1734142426984d23f3a369c0730da534ce6998fa71d3208d47c04d339a6608c411b8e969a673a541198f7e9a4b02640058cdb901a205214cc0a9016a0a62134cfe10cea3f8a114c269045122e623e88b8999f19b48b2818686e70dcc1f34cc7815a333a606c0bf21191b9635786e484df2b2c137407f80fe1734318866d030e062c60687612395027e83c809f04664282606c6310cda188437f8c0d0765316e0e2822a981b061c0c58d750ec218341a74bbd8256331a55dc679094d04ae34f8141025637c2531c1a320a524a610b8a7c8e5300b43944785977a34cc5e546ff8042061c0c5806f1aea03c43b0804d00161b4e1b28032894f0c044c643f79ad609ec87e4285803600c462d4015802a3b6c6e9812f1d7502ae149825080ff1734318806d00fe02ac25383f70cda0a14010804703d635bc2ad855f0a0214ec29c902f12520d442ff830504f60cf2253c5cd0c62044433686230c4a129c1d343f781560fdc2e686310cda05cc2828c2d0da6052c1a446d38c62173433682c3027e087a1fbc0ab00fe0a162e686310cda0a143128d24802b0b4c00a8df085a7049c0948e06815701fc2e68631015619b4310866705a60ecc3b780490e72002c1fb8a63102a0d2c04c880d0daa35d40c290f7093628a42f8855e87ef01fc31885cd015619b4333862105a61dbc39c83f68893263433c898a87ef01fc31885cd0cda002c31083b300921dbc531807f0c62173433680a300d6002c31083b3070e20542da833f0696026487c880d045e092c36a890f1aea442c22490f701420cdc12b83f720e90b4e03f86310b9a02ac3368abb0dfe0b4c03f86310b9a19b40b9854d22fe42840348623067e05d41a58d090132442c3de90f900ae06f43c28181062243dc1678331145206d436986cf222e16441028423234d2aee03f86310b9a19b455d82f3069e0b4e169917f214201a4023866702e612a41aa81f1012600c40e18d7507fa442c09087bb00ae097483f8c45017a063c14480030846303255dc07f0c621734055866d06921bfc1a580991576112467a4abb8c4606043c2c58d074d11260b986670c32188c3dd818f0a0628a42da8d6b117a112426546ff8c621734336917f214201a4333913b0016097c1eb907f0e720cac14483fd011a0e2402c842706e6094c05e83bd0342001600180048157173437f85b501560bcc03f86310cda18841d980490f0a002c05182d300d62aec2a684a906aa35bc0499079051e17cc090828900060ff48509087014a08341308d75044243dc02a815a95771e1400586670c32188c1798505185a06fc1aa812115760ccc67046ff80fe18c42e6866d0cce011c05582f30dfe1ce40058a6385a612a404946ff8c6217343368047011a07c40168d7519b502ae03f80ab05091bee06e8a5c8dab0a4c125835109db09cc11644d389a619e427642858b9a16d419f806d02ea18c4336862100420d2440a83b30f0a002c1a5809902e643e437d81850f76063c11080eb14c615340da86d10daa426c37f815f0c8a2034117808304960a14362890f03f5203683c880c94c718643119195185a06fc82c84c68df71e14005908b1aea407c046822b101902ae03f833f0b9a18c4023917f0cda16340b98349214216d4055806903021eec0c7831110ae00b40f88221045e0a4c02a809906a2095487c8a290662298a10ec5bf0439039619b84c6815745fc023833f0b9a18c4336866704a60d24850821f008235f40f8822f011a0a4c39c80990016028c12a8d0906b6442c0c290f921160a1407280ab0df535f60c28d75806200b43339053211603046b8ccd7001501fe03f85cd0c6235c43368621076635d41618d7982e60d2409882209aeb087c0b98127044135c617f8d709a4302b46904d718b9a18c43368315069135be23187869adb09dc1064d6b84f617aa6b4c4470769359e7188fad07823ec2241c48302d2359c54b83b89acf0edc1ec83e702d240320b3c16707b1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2ba60a3813117f92b3623a8acc87d30fa4595832115d12ae61f4832506462ae262ec4bd096e18b25a4cb491c0e3d9c09a8f0e96932d2409b814d1e0930fe09b814302923aaa534cd111a0e101461f423398ba19e433f8a68846308cc11a82311cfd08ce73d82331e2937de05d87729be7195c262450b88e6142a5ffcbff028e04d478448a991523bba6f7cdef1df2100c73c4def880a0ffc73b4ded8ab614126f1c5b30b79378633f8a168733013c1cc4b27809218c43198b26823b013408e4b2786ca2c9a6ecc62f0c6a0a4c18a86350c5e0a4c17f8dd91bbb325c0978cde9bb30a4c6ebc62f0c6a0c5417f8c149bab0e4423185049273012434a48fd9272040c47e4dd38cfa23b26e7c103020224026e6cdcd036606bc46b4dcd938606b44714dc58d0619ec4e64937841a0bc2490c921126e13a4491492189ba13544904ab1864a2ac26e0cadf16260c845a14b1996322b841908b4698fb25dc63e89c48ed305643b446ed82221bb26d9c5d3071236aa40ec67f10391b3603680710d99339e00b802903ed142e1ee8ce70a1536c67af812f1e552f6e0368071049a01b400b8071005217540fb824882d72f6c0b54daf9b6237046d782311b65370611982351c1936f623a84f5098d36ee24d8396844f462c1134db19b62382c11b8e24855b00c401782ac9b47174435240138712004c3b74d5d87723a341db4bbb8baa0e3c5dd4d51878a342a69ec6330a01035606a80d31aa134e633c89fc8d7b013c35e8396994f329c50b4d278c120ad2649c13f0286300a618c679127d15de840857698430f341e78d7697c7021c1284b2788260e62392c4170e4913860d38558899f18d43178633099e18c427081df17622c9c5f146958c6218cc34a4bbf927a040c47f4b938caa0bc22e3c50f07ba171c3038c208a1f0f742874acd959a132a5a7c08304a10b962d98ac905ca18b257cc4b906512b2613b8aae912b0ee444a83b6956f38541e38f8c8d53006c3544a9f808a025a46ac0450066042404b48c787963eba43ec38907511efe6ae80328edb2eb418a428180a60a0222dc0d308b51a2e334824b1a49116e06b80db1c090a0602a80591bd507860698255037600dc118828108b607821a0c34104b21a2a36bc1c30e411b46319839a8d6f011c3c3452f9ae20d9400545098ff213d418cc04d07510a8619382a106310f6607880f507b11166231841887d32d6457c8327159109d613b820a844f064c06c86b6844b09d4116417788760d0a0b6c16d02f605dc748416d9d0e05f47a9416b9cea3b5c0bc8eca829728944c581df12e103a61618664813f027c0748133026238f2074c09f1bca052c6f8409f8292051c0978f3280f701ec0a48de280f7385c0998ddc807700ec03a807b02d603a400580992132027a074c0e90de905ae24d800881d303a401d413d80560e52074c49b019717dc2af407b8076126c51c855e80f3071c390405183a6089a01dc16d027e00540b6816b024e116431980790aaa21f4065833f0a9a37bc1108deb084e00ec0c78dd900f637b42008d2700a101ee46a84430a2a0fa201dc03b019606d4368909b21e201ec1fe84011bda110c1f485070a2a2adc6ec4079892a05b409e80cb02d600ec2a6833f024e11643fc80650c66156c4408df31bd62e4c0ca8059086606d436886cf213643c42c8807901d2376411782210db2368c12c82331bce378439582e3044903a66f9815101d2231c3df4459827605b60b5816d0abe13ec28484590ab6157c43e8a9e88b3032c0b5816d0abe156c43e833f0a9a37446e684271b7606440da845907fa10047398dce88b3116436b450980ea062c8c1892a85af110c1f4416d80ea062c31982d702da12542aa821f18622d3a16bc7f91102032c03a818b02d60cfc2a68bbf031e06d4367876d05ae37342978559112e3bdc27d8ff91de210bc284452f8aaa052477a42d7867e032c0b5854d177e063c0da86cf0eda01d40c582d70a5e1554649452f8a9a156444b8dd509f63fe421985091b9d0b5e297833f019605ac2a68bbf031e06d4367876d00ea062c16b8559112e13ec7fc812f031e3af475b84330a110b5e3fc8555087a069c16b4c939ba62d8e0998dba8a5f087c5b145098a12252433c852e9863068c0b783b71473103451c4b8f8cf2282a112c1d3044905ae0ba863302d605e453686b0949b29346fb812f1e0105b62ac816d07b52d8e3198b4f8db20d4258bc395005e0452536c0230f7529360a481331bb128e621c8c3082d718cc2af84fb093629b458b816b0ba2173c526807716c505ae319855f09362c5c2ad887d02fa05e40ba8dbd034a28e42ea85d702d528e62af855b10fa126c31984f509f629b458b817d0196019419f81ab169e2a7c6e68dd11b76016421385890b9e17b42fc8a391bae371403b825b20e928e65c78b9b024628e41828d3903e6370258bc17d043e19b254fc12f162e0f1475a4a6d82fa157c24d821f0c6619b433c855f093605f47478b4f0abe13d41bb8a6d0c02181431f863d15c20c1454f82b70e1212842c48577178d29b62af84cd06ee29b20b5c16b173b00647444a6d8ba2173c2e68b9d00ee293c5368a710ac634f25cecba3173a158c64985769b7b3b2c76683c51b793a3e1798cfe9d1b06940b54ad593d201dc4b64a39947201dc56a4bbf9d5204bc6de4b4f969e) (ReplayFast.packedGroup 6 0x3c02f4f13801e40ba788c00f1fed031600780c48067003c0194f0d801e3fba696c5d712b91dee3bd8d2c9a3f175c3524a3d8f32276a246c471020628f42464b838bae02341274b7f81fa41225b6cb6d1a3e2e0a5bacb7f16e93c2e2e984209ab3003c0868d589b6b240c6da4f0987823e6a782c5d312b931c663882ca9e030444638873a9def044477b873a9dff173c4ae4bf9825e049c5fc4ed189d604047684efb822e0b2a53fc2c3002900861e08f74801f29fc179800f00422ba477cc6dd06a912ce091829d0965135626a90209def18ac1ed4ef182220e9a03acdaf1a6604dc03a4c718c560e9a41ecddb025a36fa007c00f05e629fa3f6c4a118e11f9e0468bbc8fc3044405cc3a70c560b1a007c0b90fce1f843f682f9001d1f8641e800f0fce0be43f0464d8c9a0d1a775c5d112b91da6239876883a709cc0e9468d8162024a16ec68d05b93ba665389829dcf001c6b84457800e002a03ec07d08ad0d661de835896bf255c4a4852912892d360598338968b0ff41ad46ab968a2d7c2948b4c8c7318f431c407d8d5601f2771c679143d2f267f783a686b30d6477147bf97921efa771c059086a4352770c679126926ee34089ba9dbb22cc08e83b297cb11a42ff49058936046200fc01f120a245a5e0cbc117c93b6e291852116ed3b66826865c981f303c8014ed39a0226325f9c42b17e52dfe25284f109b22dfa768c37f18a631c25bac4f116ea13bc5e14ecf834a110c82a8ecd805e335a765c41d1086106237bcca50ded22362b0888c9ceb3adc2d9487d90fa189c3b74da58b76193c23a84f7197239d450783831b4905be0d2816e9d8f2ac4583413d802e04f2758c53b1be537266e481371d61310e62183389d8b09ec19c493f927e139c4964dcf9b9e24fc07f8a9c981f35a460742779d1e09dc4794df7816a02ec6fb401f803e24167628905123d37de32b909f1bed24161938904977f11d41d445458b3e151258acb15207d2a6e5df810101fe2a6a6bfc4f51afd3b16191832112193b0e3148eb8806b033401a4ae195c2271273ac64f098d39c6519867b143928f651e82b895c30bf44c241d38c3e185c312862b03a518e631f863915c136165ea8be08a7f190429f4483805a120a364c4270d91328684c8d8488b3173c22c4ba9852639c2458c65b116102ae2e880aa8a1311d4284472581be1c9236ac5d10da914f623e853c96fb0aac17644838032120a169c12d05a522e633388b8916318e44584b6796ce2ea25bcc2a919412d5e2e78b5696e30d8c73a452596e22df42928b7891030ca4440841c9d83012c8214ebf822a04640268796882701241b284130729145628a900691e718744794e0b834219d48884b499692382c1e383c3077e393a5a4cb491d7e0f341e48e569d7f3f6c1e78e4a96932d247ee4807900e3f0275ec4fb0aad33ee08781091111135e67d84d69cfb13dc5074e358ba21bd2350c5d105261a8405541d5840e075220ac415152d36c627d83da8f371e6c1a74cfd8bae1bd266ac0fd19f932262dd839096932d247f246a78cce11dc64486a699a70e441cb8049083920962bc88251d752e9e6d88e348b33194c263453f8ace176c2cc41678a7e059a5b3c4f309be13ac5b34b6999aa334c5b484dd174d36ee24d82368d2301a43484231809a36ea03ac075046239f2647c569191d0ab615686e8829f048c0a74ebb853e0ae275cc2eb05da09dc0e64e1b9eba3c740978e1a842709dc1094e73872a19841b34d2786160b1430f8346998315846384a0f88ea1dc41d4804d072a0d8c26349e783be1ddc3828d270af11a860f981f70ba2463a258c44b034e061c50784b113ce01bc8178e728963062c25886a0941f09ec6ce49e7941e1b123fec29f0ff910e6221843880bb0174660435b88620d6a481ce4f08023932451c8a31206279a11bc04d186a0e5a03ac07504623c4c11b8f249d6f1ba41974ead803600b408b49039206228c1bc89d89d57043408388889533013436348578586215a451c8a3120523f647e810101fe2a62754c321064e2ce2431c42f10c536460c380450309338e1bf8ce2985f03d46174d198546364468c4e998ba21b4262ac04518a91b0e0228090829f03fc17a814f0d861fea74bc6e906893a5633f8b98958b2ad45624bed97aa2fb2706c5d11c193a4e016801903e9350e6a18fde9d232bc4165438b87160e9a741ce831be92ef62eb825088730d94622440f8872103c40c412b977a04ac7488eaf02863792748c137025a371a747c61d0c560baa585c63116153a1e149834c9cb3399c73486751c8d2d2670583cb1cb1016e02d8e86813f027c5a44e8d962a124a5dbc5d5076505360a88736828b07a408982ca8117022c1c5841e8273175c5db412b825604e40a681449d13104c65b484f881e1e1c00e8c4a86b70d6c4274e8783861f3273fc4b91cf7168c45546b5809e163435a87cc9cf3242c8b585b51d0939de2da890a839b07341064e6d86c621fa07cc0f701f216c62d685b10c5932561548c9519410876130821c8d930ef436441d383a608b2735c5ab041936a67368da9025e39aa73ac36d074d08161029085148d09660c982590b2139ce2f880e28f9b0d9c3e64e258ebe4502706c5cf10b9382e7058e51078a3f7a705c3bd07823982683c2c520922cae025811695d32ba460181351915)) (q (ReplayFast.packedGroup 6 0x233e4b5896f119e314c4b1496992e619ec4b45019999240361aa8fb3858a17e480c4fa5a0520cba0e9ccc903a60c2c2808b67185a3baa0e9cba91d0e074c1624fa196ce30b47cfc6350d61231e4638fb299933e7c1858cc916ce140400a4f9f96ba332616182c109522cac2dd8501013d17ee23185fb0cda199c66481209e13286433d8a2c9c473c247114f998096071c3168ec10ad607d2784cf9d07963e9276dd029068539367118fa1078a3e92577ce4d15dd343e68783969cb345ac831834c9c5700bc00e8116818f38ac7118df11c8e39640634e55854631b270fc5a70dd2403475b4e1582be0d940f383969703384c70a83bd1c212bbe70f8e208a4b2bbc2928edb1701387e70e83bd1c3d393672683cb078a3e62726cf091f3d38be71683bd1c5d38a67148e550b7e393279fc3cb07823cfa81ecca1069940e6026804f05990a1e7308e33050e39a281ac4dd141140ce21e855897f7111c39342d5860a0b5234eca09134628cc34e8a12900f0a2412983bd050516262c48387071e16344ae8a81093630b2031c80700c62fec71d438b89360e0c1c54bc389de13745e14a81860a0b5454047c58f8a38ec1e18e388f8b0f1c3e24f559bea0a8c7aa5031861637d41518651066223c4176502f9e720b1a813c12314113ef68138fbc932f265c09189f098a70404456c37d18a622b2031c063077a38da814c0c321f9409e71e83c11f85304e6098e069a6b199c5854c018eee1e2444e8c011a69363e2318d8ea0471edc4448d5e88cb023c232855e969f01c4036824e8d9b1b3439f8b4f018935f66be8c71071e2a02748c1e31d2131fe26d8c7e87170e2c163502189d634ba244c4891139407615a86050cb94066312895ca0230d2471a4f9781fe0aea6d9c67916792efe329847509ea2efa3b7c76f1b663e5c0094f4586da0ea21c5c62b0715303e2b48c0e9d3f173c74f4e798c363d126f0c2931cf11fde6f087f681eb126407a480b85ea202a7adc4631a19120e01784829a2f11e468b4e7d8cd20a3268cc64f1cf9341e31a8d1897e70a8c683425b84b62fca353c6330d4d096606b825891ab01b446a48958c560afc808411f912a0f9c060811f1eb5405e2138c8c872718b41b3849907252c261be837b16112d3605a8b4c9237199c48d847d1a3540560059013a03610e426550119a2e0e2e1528f3907162bc23cec1a70f391e8612187a09d7f03c475f4bc186921bd25dccbb917813dae13281bd0b7e1a4255cc5d11ed62ea21f4cab907d13bee018802f003a07d477d500b869e069c265447f88fe131a573c62b098d138e57384e315bd402616282cd021a2bc2705c0af015a02c419e8f14886f10dc70550059d260b2a595c2c5058e3a4c5954f1d854a3c724a8c67912a13ffe7b5824a9ffb0e3c1c380329fef32841a84bbf977e0ebc2634ff38ba637a27f7c1191b513f962af869703153f866b089e09fb719e47e5c67f143d3f268588a309f8f19e44d24fc5870e2e1a7dccd45022d3ec6023804b031521be298886e9f4f12047b64f4d870e3d327d1c34f0ab2017c2af40f581ea32727cbc56b0ada3ce27a6c569071e3d327c0c65b05fd14de29b855a9eff11d427a8eb09ee73d3c0054ce1834e33827b6c6571b4d3b160d18ec49ed731641264c0f8ad6303a233c46708be03127b3c78d0dce106a2b9c5731aa90c0e18189c49ecb00c400e81f49ebf00640494be78cfe2f9a7aece8f03992f4623a84ca97832f045e84f5b912e110c44a416788fa059a7abc2a3060a37d474282e8912b11dc44a4f559d0a0bb27a9c67f1dd13d46319866708ee18b27a7c12119413d363198f0d1abd360633c8d809e9319e44e64f3982263ce22a4c549034a0ee2795c24b1e560932606cdd918193d1631385ad09952efe2848bbe86330c641ed4f438a1213d45dfc395177d2dde2798b769e7b10ec75b4f39821600ca79bc33301893cc623f8d1a96e72dcc4ef4d0588e234148a14ec789ea2efa754c4f50ab136461aa834f09521e740d381a30ab62d040c38d910f0d2dce33c89e095df1494291852916e52b4633c868116712b0604681868f3728443cd855895630c8456083211d522bba190cec706422ac45684a979e6a391c0978f6a8def1bdc54b431d842e0c72795c04703ed3c0e37486849d3f0a5c81e431d87ba11cc0ac831d0a213a7626f863d122303fc488414f835e13640a743d987b23afa74dc0fb071600ca6fcc3a718e211ec23c81e903c600ca03dc07b1bf23d6c09b8f029bf301ec6fc4db7853e33c21ffcf471e760ffc7a244b38c960bd425944019d3e36dc20083ff1d3536de7dc84051d3936d60e381f68fa336d43e883ff080a36da74fce9f1f8e100c7dd4f219e4225e25b0c4df16c13c960ef87fc9e43077c4b04e758c4e18ac73a4f1f8346061278ecead05952f2606e8094801f003c5e447bf801e1efa760c00f1d8137de0078df699f7003c67d479b801e1e6a748c00f1d2130be0078c2e9113003c4444d1b801e346a755c00f1d5534660078d189e2b003c81847cd801e1f3235ac00f0d69057e007815e9abf003c6af4741801e1d0246ac00f11a90a2e007828a9b33003c6cc453d801e14f2369c00f0da52e1e0078b8695e3003c578445d801e1172540c00f150102ee00780ba9a83003c6a0483b801e20ea39fc00f0e7d1b1600786c480bf) (q (ReplayFast.packedGroup 6 0x4446ab838b058e344c3128da2846b02e42808111031601fc0248269072a0d8c11a426982220614376884107060e2c3cf8d7503ea2a0211ac111030a01fc31a8b9d046a344c375908b239508d603f8111031601241ca83691bf61aa4664873b0c4a187c1f786f48403031c05c820106160d1c2dd86190c3e321416381110721080606380b900fe08040888ef705a20f6a100c0b900fe031c5b38391185a3bfa063c0b9018e080411a830b0b721f843d881770ab613fa11ac3290172140428186ed02223c045b884591bf2062c7d8868d065d080606386350172080418585b90fc213fc1aa834f051e40c410885fb0ab6069c84742018172140403f86ed02223c041d38df90c3a188c3138fb112ba029c1f740c78172031c3f0879b16d230b44ae85f9069a08d410085b90f463b6a100c235018e02e43f0879b16d230b44ae85f9069a3bac5e98201085a4124134442d846a031c05c87e10f362da4616895d0bf20d341008eeb17a6043423282699eca3e9211ac0c701721f843cd8b69185a18d43588b491fc105565a48b72818f080431a80b9067e0c1418582c300fe0eac2de8b670b2630b44ae8eeb0d6217b42e78f6516e6316c5a483290b560cbc2239029018e055445182691461080631a80b9067e3c046938b6700fe30b44ae86b10bf217b42e78b7303a72d242de85930b56388c4518f8b1ca23f8c7d78ae304ca034c34941c38b7601fa05cc0b905aa074c10082c3046a070c26683db07560b463118479009e21041ca423583ce16340f7800e838702e410082bd05860b5418281d30386013c11a81e31d320a4c7758f0d00460a1c1c18e9a850f32dc005909920ca316211ac1d301720c2c16a82010386013c2de8e931eca344c053889911120ff42e788410142442c8508de902e2186401287bb185a088412e8235032e140c2a6828705060ca439380b11d950a1e1448619073a109c2d9815b0be642cc04c41c383a602e410082c306160c1431a83a70756188c4ae86230d620a1c0e18cc8850f17b428186270c4618742de83ef1cea111c2ad42358be21aec2d94201840202e41858b72840302e41858bc3046a074c05c830510960b5418582f30402126c24a85890596189430f8629054a22544ae82d106523574695828685a333241f7428793da1a745174201846a074c61682871dd60802143c84117a61aa2100c23503a6212c05c82d51ffa074c05c82d510ea30b44208235108a212c185833f0c6a0abc2de85930632257435883db006617e42f682bf06c60d9c20d85a91c9a06e410086df222e115437e8287085a08ac699423581720c2c0e98635046a133416884f0846b074c05c8235003600c4540830b060a18d42b585031bc6169c74c80ab1dd60f8436190650015169e31a80b9046a00c42b5830b0a06378c53585bd1896169c333880707c216ac0908d248b4f18d411a803103a602e42b5830b0a06378c62582a514d616f42b883051b9618dc2d385251c7a0bcc41f4c4b8d6217f46258d2494d717342b683b28ad708d461680b900620c1431a895d0d6217e45a4832f20520d4211ac0b905aa074c43a8235099a0ea211ac6d501720c2c0e982d510ea330c05c830b03a60b542b5884b060a18d46388113057e378c04b8d8f1c3e1bd440a8253043608ac850823514b20dec5354e1f8b7a19a42fb8e1f0a4a38f68138f9a9bc7178c22c84630652201a6c7c2f31a5718e441fc65d0f4e1ddc695456b8b9a0ecc314856b107d34ee33c8a2684032b8c10082571f6934ae33c8a27146234ec4f748758c5611e441fcf3905951f163e2883e88cb029c7c943ef8bda378a0e3c3ef018902e61aa8fb3095221d441681d3038e02e40278d2b1c7a013c68984651b1d34ae24d8e21058e34a63128bd28173071c0e9863501720b461d486231a5102e60e384a903a602e4160810b10ea20b431a84fb16e639646f5849709f61c047aa834d19422f4c7cc85bd0b4e2bbc0318f9b05a214966958f3f0a493e6e7e389a29eab39646f58f551eca2f4c1298289013a0ef41954f559eb63d541f085f90da13d5672c81210bf21bd243ac1d3038e12a46fd870110ea126c6c7858d1a25363e2e786d11b1d21d61518f5517a616d430c887505d93d5625481d31f360ea430e8f549f37074c0e384fb09523a147c9ce550b7937ae2fd835490eb4174485834c8e0343a41aa41c7838e4032292c8751bd5071e0e3850309e230b470b8354838f12a40e981c7068e16ec30e86190c3e3d9464282c702260e541d441c78b7212a42dd8f65068a12a42dd8f9303a6388432f86a70c6a1c042a0852505b2071c2dd8f9a8e0316ec710865f0c6a201c7d081c78036071c24b87009f4316ec7108f9b83ea044c05c4f938bfa3a8a5bac67b13c113c62788b749c7b079c1c38af09c43013c24d8700978713cc81a4af195e240ba278c4f11785387670e8e21079a3e6a70ec3cf079238723f8c0af015a0a5c3f8483f9f8620fc71e4ea386160d5270bc6350db933261fa827506a1074e80c830b0a022d9c6168bd303a5106e70b8f93078a3e3a0e9d019061614045b381d308360054629c2bf009a3bec1cb441ba0320c2c2808b6719923c745b981d30456314c00a85bd0a022d242d3859f06522d9c61686351f72011420d88a320ce3e2c7d482351d45314e80c830b0a023e824b1c04d072d) (ReplayFast.packedGroup 6 0x3e8a0e9c4f503a5045e08b8097032a02e425481798c4a0b14380903d0c4a0b1462d90a10e0205cc174858d043629b40bc866904a600fc2fe85f30512108484384050f9224d449885df04c21a1a174c2e906660a3c31282c50e02199c30c86690c463d942d48e850242479c1f0854f1c421082174c625058a18641748e771ead045e04b81950c4a0b1c162804b01720d548b581210ad6073c25d8ecd022d15ae04b81950c4a0b141aa90e9058e02e43f186670c3219a431185fb197615ac80d85050936108422f8589207917ee00580a3194245ac04e45ed93ea148c4f945a985462caa2d3cfdb1ce116762fe84208b1716342de4589a0163c4a2c0c3c11f1912ee8148d2285ab3c4c1da900a80bb40e402e41959c2e0652134ce1d1c45065604b835482ab05540ca83cd079e3eb20cace31079238b20aac8c71c65025e05c830506160b540aa819504d2025a1f7c667203618643118555099509a623187231c162d045b984b90a7614e44038f130a5e1b1489c4097832a055404b830b017207bc28281110c460e9c3a1830b00fe09a20f7c72f09a630b20cac155012e0b541858305017207bc43c81ef0cce188c30c8cbb00160d2c04c817320ca01fc5b9839107de06542ad84b9100d06562aa82d9032a17c451443ef82e615643628a29057b064411041ef8cce188c30c8cbb001640a4832846b0696199c30c86690c4601fc2ff85bd117a168c26541559dfe05520f4c6d9067a156a0e9c6d90abd055670b809702aa0c2c03f4155812e05541c8811105aa0c14775818b1c1624220aac305012e055418580b903a614141a886351f3e156c25a84bb159214cc0d384b90cda0b543758e0b10ba16f41f78a630faa3aac80241d388ea3bc20aac35106163e7c2de80b9012e1cbc2af84d3067e18d40aa85a319022dcc0e982bd05863a4c7d881851236298a0aac30b02a9025e18580b9012e0d2c0f486230c32199c0058cbb0ad607bc2c08439081a0e246f645818c4219a41d982c321d23d6c39e41ef8016199c80d913b02e6008c0008b730b0214bc21c8365081a104c22282d90ab608c414490870cea21c40f745818bfa201a2b5d01b098d119624d8dc284d709ac557433d8a7614e478941ef8aa6253a0f4ce17012d032e0278d0e812f032c18281e903de07ac04b83511fee419404741e985aa0c2c18280b90b7a025c01187bb0132188c329835102e641940c78a290b461b1426540979dfe025a0b6c7d11c5227aa04bc0cb02da07bc0f580971fee162c4ae416d81960b0c05c816d0ff20e441a882bd05aa0c2c31a85bd067a078c0f485d108ca17fc2ce85a308aa201c5b9433d817205b41858635019631847fb86b107ce0cf45b943e78a72156a19ec0cb18c218d40b6833d1fee1ac41a88e931eca133405c82c30ff20e440eb83e70e1a298c2ad84b902d6228c47288dd11d21d6c470446588d213b455c433d81960b0c19e801488b31b142ff433d819605b405c830b05861fe45b984f309d227ea0b6c30b02da0cf428284d3185a2f4a19ec0cb02da07bc2c681e705860b54007416d81960b0c185816d05a31414168416d81720c2c2de865301960af416a83050c6a05b45ce8d130d521f3474c828682db02e423a80cb05860e9a0b5c16b10e20f040b68da9067a05e47644455980a3cc401944338fb63bbc1e08ef2885310cc2148e568427149422a812904260cf222ac885024e0e92216c3cb078a3eaa1d2c3a51ba10d366f788a91dd90cf676a83c11dad084e09d812f1d660f0475a40cb8172032c1098f050ba61dbc7f986230c32188478e83b32026002c11ac4ed0d15084e0658213046a02e419e8d2905950cf62e684f51b860ecc3108bd2846b032c10980b90b6a173460783b3046a370c165861f15ce39b47fd85fe846b17342da8ea90dea0e1c6b486191b79032e109830b0c6a08d478e80cb0bc6118c31291390b7a2dcc16585a319a2201c0b18c52819708d478e821301960cf416586250c3e18a431a86b106160c1405c8cc912ba0fbc25c855a867b18d410980cb06160c1405c82351e3a2dcc15f84cd07220d4481486d509da3bec1f38d250d62156c25c853b0a4a0cf405786c30722228c46785811b5d032e11a83910196228c12940cb8426032c4ae4235842602e427a8723042602e41858bbf0b79084e10982350596189477f42a5805e0e5a11ac30b046a14142698c2d1dfe084a11ac21302260d4418285cf108237a4011917d20ca02646509029004a023c87c8a2902c61b5413d88bd0bd6072c8f881b705b2164c88580a3085e2bd2109c30b04260b5411a85051afa0d34109830b046a0c1416582a5199218944ae83770c52187c5b984cd07de0e747e487f7113a1df428d83d1085a114433f89ec885b3b8c50e434d861608d4282821318e108d61858213046a0b462698014846b02e410982cb0f020d4430f862b19c2397a109c30506a20b4418582350a0a044c42580b908ea0d4415f82d5042508d611a830b09a6370c05c834d181e0e2e2e683b2869b228c79d8e51025e3dc211ac351060a08d4168d0650d8508d6089884b017211d41a882bf05aa0c2c109c6351942346c5e985bc840337d419e40c79e8e21646f840b9818e080411a85bb018e02e41008235061640e42dc82d107220e5c1aa834f190a00c41b281212062084a168c30b0dda)))) (q (q (ReplayFast.packedGroup 6 0x1de633c8dce8e57061c0c580f114c5162614e829f131d0ad67ed82b50e560abc2c442b58cf20ad43bc89b711da174437a8e9914da056450a47798ef219e439589ef11da27f4518810518e6338c437877e8d3b23b434e89fc8e57017426d46058e56061a2c4c4ab056a196c2e882930952472c1888331066616242de85e708c217fa26fcc810bb233e226dc67913190dfe1ee80a2856b212c6fa87790cf20dfc42c8d0109b6296c4f387a70cfe2e6441f877f0a620ad415d860501fa19743fc84df172120fe4898ba289b719e47e586790ef22164680884b1bea0dfc26d883f13ce1e9c438877f0a620ad415d860501fa19742668fe5075521c62bf857906ee180476387db0cb920fe680883f0efe14c489a8a4489b7212c6fa87790cf20dfc42c8d0110e2279c3d384db0efe14c415a82bb0c0a03f432e87f90fb5136e489857f0af20ddc3008ec709b61972438cd0111f220fc3bf85311f2d20fe41f857e90b319e44258df513191dee27a855e8bc3244c4c4437f931a34041bf8b8d0bc21dfc2988103057517865b2857e86ff2634680837f13ce1e9c3bd877f0a620ad430286c30cb90dfe52f837f0bc215fa416c4eb0edd1dee416857e8bc31df429584eb06fe17843bd4779895634ea115c84511862a7c04a87790455212e02e84ab0cf225cc51389a5131a18fc4f387a70cba13cc4f0483f86f6293a416c37f06f62dba0b6c90100ee2a5208bc11702d91fde0ef896c863718c4333831b08ee1e5c5bc8f4c895716d4255463b8c763b6236fd0330abd12ae36f84ab06e61f8e3438f808f430e8475244db8cf2136a255c4ab06e6363226dcbcd09b62e12255c67909560dcc34388b10cba1e9c382868115fa2a146dc891e89571e841b984ab0d0e196c3f08c3a8fb7137c5bb47d58cf243d23e4c4731bbd1e861b986870cb60bfc34383732042196c5418b230ede2fda39ec0c3209d129e31386211d850dce32d807f06e60a4c25346cd88ea0e1c7b644a78d9a0dcc34384ab1792129c26686310b9a16d43e887c914961cf43d046cd8d9a129e32d807f094d1d6e7af89c8894f16d41b982930d0e1d6c33c84a70faa18ec5f347d58cb619e433f8c4f11962444592475b8eb60dcc2e68bc90c6219b4310821b02e600ee01d83b28eb71d6c3e3c6310b9a1f523adc5cd06ee1a1c318839b0cf22aec343875b155618ec3e343738b6a0dca154c099102a028c0b9910b051201ac15e8425191908ae2ad855f09ea34820eac2a903a9074683c83f3045607445c943738dbe0dca36ac4ad0a050dce1b985d504a21b5400d8a6b01221c9452e47d188ea1f6c3b843738d0e1f442e68b5106e51f863fc847509ea1f6e6528f6c8fab0ecc310866c8fa334945e9475b91fa2ecc3ad8aa88f9313cc26f89228f4313cc5b0479f97763f123b7c1050eb7224c60b865c89571a4c34385cd0c62196c18884aa8e7b01dc10d866c8e5f21344a5470d860229da03ec0cf00f91c060e98ab107420fa2132c265111d1bf632b84c68dbf196c03f46cd8cf21b0a365cc770bfd1b0e27984eb16dd139e273884c8d3b3b4427586010ef51a4e33c82fb85f62692346c67b142d1a1e02e8d808ceb19f45194285850a08aa329c1850316011c0564637961e0f74590445d88ba157a2fdc2a30595177e47589ed00ee25c22e3c37907423a822d4c0470f4116262e886cc8ad705642e3454f8ac6159c510453d88e227fa25dc145058a078c57842e983160ba40c2442d9ace10b471744af838e2db2210c077161d101662a855e87270afc1c940dd985e1312047c08f01ba0f9a1f7c02b072e36aa174c049015904d609a82e9036625321f3cacb17c90ba609a891c85ab2214010c4af07960082166c2cd029204cc6f342cd9bfe04dc78342c1893609aa147c44b0a950a2e7b88f790796381a135ce2b12c50656145826b03290a2e7e68e41078e3f3a135c3cd077e390a056c18b012602b4829420196522cc20e9cb19158a0c9c55a8af2838f071c0e98bb083df37045618323064a2aca0f4c917162201dc52241d386f20df45cd41c786f60df45c54135835e06b45a94131974e04d40a381311bcd04d678381351bfd065672383c11fa505e68b68bd682cf2e5c33c8e948173059c0e3853c812f2f545f68d850a422f3a02ec0b90c6a025c02e81d31bea3a0c0bc8a1106aa0d3c199833103d219a466780dd0f42031422e83e682f302e40e9865700ba025c73282a31bea06540bc8ea31bc20bb20e9c05d012e02e40e9879b06aa0d3c0f78625211e0b1429d916b0ab60fbc09041ef80ba02e40e9809703d318d450881e906a9074e02e80970172065431282c7022205e42dd8097095202e402e81950c4a025c163811102f20b143f186190c463d942dc80b91d46348c81482d482f314140f7416d97560de45ca411786f60df45c4405d812e12a408b809700ba05e405c4117812e017431282c50cce186431180b90e0217ec80d834f2016423a02ec09706aa017408b8097017218d41a7833303a6195c1518e831bf637d431a8bf31f72009c176890b0ad239e42d485390515017604b835517a60a4c08b805d0172025c41682e916560b045ae405d8172025c08b8293105a0ba41a786350bc60a3c16682c5040240a4315861f201609ac83c8c4700ba1b2c6f5801d05aa16d45e485f311462ffc0b642e989ea) (ReplayFast.packedGroup 6 0x11bc3f0822982320bcc5ae415b8b7a173c237846307fa15341798355091a0d3c6428f130be608a4843817300060a2415e90a108460a04130806902b5123e55088ff146a2a4c53c898914ce15aa0a9c7b102a60d141b683b6891b054c0bb8d370831122e3288b1c88df3f6c2378e7086371e5c18d86cc88df01bc2dd838c87a714dc40a438d8d1a289a17ec385071a02ea086c27b0b6501be086806f028f1ea40a342b185460bcc16341478cea272a086c05d02190506596895317962f7414f8768821b1ea4037898b00de0bfc17984a90f5201bc17f857503e604344fd810312e2077c4da8ebb104a1c2c303852b09220df44ef410d80de1ea44b881df05e618cc245406f821a0bcc037805d0ca21c32037c10d002e02dc036802b00de15d417987df05fa1fac82281411072284427d87c302321fbc197839702d5050608687ff0cf6204a086c2f30aea19440a38839068e13ec2dc810d0562133424684930eea166c1be87f30efa146c295888108de0e84247814107a51236333862f1df1122e1aa85f911090ac61798651028e0d1c27d85750b720ac4086c2a3021a1dfc0f186e285630bcc0a388390ca216e4296853d068e1334246857d0eea166c3cc837d0ac2190c24582b10e9a25fc3ac8d4e891b19441a384a9107214f4266857503e612343e583550bf21a944468814891b3c844ea897913520a7c246452d85e619441a384fb099a20e44f9897d13a227c44fc84730ac226ac14f852d0a5227f22bec9c105fa2602249c89512f9051e179814710f2226437181d7209203f44eb89f506fa13a42498753094215f450d489985e621e482480fd028e19441a384cd113219ec4f088ad1461226633d89fc8b37166c4e3489585fa26f2449cc750fe5051e0a382f310f20a8c25d8031054619442dc877e910322044bf488f810e038a43cc14710f2223a440c2fd137d190e320864314091e666a389cc8eeb26e417e89788b370bf44c3449d8cfa2f12086c2a3021a2204164848985da4174175410d854604320a3c489028e1274449410d8dc6412408680a705d912761798651068e13342dc8dc513ae28642b087990eea1df424e852b0b3627d41be88948b3716e450c82a30ca2073c50086470742166c0fe82ec912b2dfc2494893828e223e6e2898305fa270a244c2f303ae1b8c0a3857509112206756877f85d635b417644898efe1a0c774414780ba0bcc2ba904506aa17e42fe862f073612240e781f3110220546428146891307cc27f85410dea05cc144881509120b62440c575110117b62f689fc911b26240ef896e85cf19443178f5d05cd221640a866c91033ba433d8ed2828f15d41c888a31eb2051c7084433994a2dc21d2c433074920b633d88e29037329468b437186e20f823f0c4fb20890d3e199834e8af713d43cd87e0889b0df454742b188e2113442682b10ea612842bd480d89d22bea26bc37b09ae2232268c46f09a21f2a20fc3291102107a3facf871f120f145c044678b9e119c0628b571d951f8e0ac8b048f5f169417347a98fc6017455d450d8a5214321f5c4690b9e02141f5477f8aea31f2122c5d7048a1a4a3adc48101f51c4e038806d049902e605c8d988e1b0a8c5a682ea87df005c1f7469d817e03042f5463f86723a3a31ccd8107f701741fd460b94fe027a29bc80d013113ae1f68ec089c7173c81243fb87f63f6a26fc619206d136e66f8c97025e3052244c5531dd110fe3bf8d8a87f707e432d83111b210fb60188c3285f721743ad905285ef07cc15a41f98cf20bec6c0805d0cf23f2c0fc82f70c66137c33c865b07f6175c336839b09b6122414e863f0f06075c31985d70cda158c14983ed22722ea4384843f0bb2085430583770b2d122631985d70cda008c1cd8abf121a122457244db8046196c4808a7b154612260ac831119890fee26d84df0cf218e451d8db7157d0bde17b84df0cb61224477867909c60fec465448991760bde69c82f709be19e4476867907f61a7217bc679153a07e433c84df10360bdc1f687ab0fe90bde27584630b9e14dc32e8aa30f4e0bdc2ec8c0087f70a7431f85631cde1dbc3848703094212241fd4639853a33c44b944df8cf207e426f85d709ce25543198b2f0cda0e6c389815917bd139e4c48679176a20b44aa44e3921a138c3b78ade89bf2fa427381f9131219e439184cd09ea18e426f865d0f4e279c5228e9d14c11a764168ade8a6f2a7432e87a70e9e373c81f44e78cf2262449d8aeb0c7e1fec29887af16d6197226fc8f91202245c31c81df1db10fb62eb829308c6137a17bc4630a6e1f4c2e78e9f0bfe3b2c1f68f1283f315d40fc428786fa139a0fccd8100ba07e417b828703f21a4c0eb869d053a19e43c18ba28d3b19e456b428783f219e454a41f98d02205c0fc869303ae22143d481f98cf21c34143404b809607e408a42878cf21a4c34e81f305263a642e886f50c460a1c33283a68a1714a428546938d021a4a442c67915fa1ff41bd8ad08d271a4c7a442f792f60bdc4ca46938d260ad46fa8aba90f30bcc25446938d260ad243ac3db06322c5c1d448718b72369205cc02b017121be00d8e908a9700bc7d341d58ae20752004c6672036002c22388b7034e152c25c800890b3345c74d46f788861bda21bc267086d212e1498ab887b30f643c0483f8cfe045a3bfc3c11af5)) (q (ReplayFast.packedGroup 6 0x44d4583413983da0794019410f82da28da086c25703fd02e6188805d062502ce77481b318f9022e3c083db075611ec17440058116001431c85750cb602cc6fd8bad01723a4c35386528173022c05986391bf60a8c73286ed000a18cc2ba85d11bf2051433686210cce32dc0058395214e3c7c19c8b71021902ce0028639007615d405c80b3056a013c1f68394816702cc31c803b0cb60c5480840b98166174404588608167001431c803b0aea07cc15a8d80811702cc24c86330c7200ec088865b0aea001404583150692043c24d86b1072a0d8c3e28ad08117042408781110c66055c2f485e7011502ce08880050c7200ec2ba865b01720ea431180b3056a38d40f940b3875211e40878111062a23cc1038b87016608a205cc111000a18e42ba865b0172055c18a819d005604e20cec1110aea18cc31c803b0172196c0028157062a0d24358819d038a16ac3578d3e838b18e401d81c4833b18e401d80b90222196c2ba8005092e055c18a83490c662de467d86b1033a082473581c580c62b420cec6330222196c18a83490d62043c2d98c470dd6024c20089ba82af043c088803b056a339c0f983ed03ee071467d85d11902081c2d98b350d763d0c35940b98c6618e40878109092e044400285750cb617a42f3808b02220c5424b803b027202e435787ae817300ac2f385e9021e18cc1a48157198615bc01883af017220646654157818a19b42f78e0d034a156a09cca110212043c05d8033040e31b2045c03b056a339c0f984eb07da1a846b880831e6d00162e786d109c6022c32d85930aea0014604845f08c60ff40ba85f10bfa421c04c813907ae28e483f8c4521fe0cac661825304360d5c21a84a5007e1c741d641398016115c7a7808d082e34941d3811103e5001604587430aea18e401d815710820014005813903ea0d2469282e10241001680d83d700760ff42c981d322f21694850828906920cac843806905c2016421a8261227608840ce82a7100e0012153c3d70656016421c8e8905b2086c067843683a7406c2ba85b3184a179c2f98c45108e0e0c7b28f01102a201c79041578c6600c45bc820702ae311480d81d18bce16ca0abcd750076002c09c907903aa0d240f982c30309022e2e786330aea188c315808b193207bc31c8f0d040e0744675815683a3173c64c81ef1e1a188c09c81d103a607520f7c06d00e61072045c47908ea18ac31185cf0c66118c79e845f188a022c0f7881d1e1907be31986390be2325209fc13f17722f1a0e9c95d03e5065609e8b9d0d521ad20bcc67d137104fe5dc8178802b005461f819505a604fc6ed4195987e2d8c6df4143859a2a5a096c991134d02b634189cc803f017418985b900ba007c19a800b07ae44ec380832a803f017418986631f3e017400f8301062607bc09680ad002904b631a82bf022606546428e72815b0cd409684dd03a5007e0f7801f00ba0c4c64283910602198c31a86eb0d4a32140a182a7057e1ac40568b48828717dc0ca401f8286007c27f82b0803f0174189866302860c040f7805d0c6a178c1c8801f0f6205dc2ae414380ba0c4c331805d06260c040f7826b0c6a0afc3588194825b37240a1812d1bcd0ac602e82b0860301744dc867d13c10a9600c82a485df266c0918a0083df01742dd831282a718d41c940ad868a054c00e80ad030902be05786da803f0cd400f41959692198474b401f832a007c1f481ef03a60e8408084e91de90ac600a8b33187e24840d6883c84bb0d7c7de41c188660d12037c05704b900ee01d80b3016a01bc039800b05620ce2037c1c100de0bcc31882ef0dc50ac602e81c1807607043ef8301101d07062dd806f80de201401dc03b0b6a0ac201dc2f30076070415186570dc60bb482e87728563070401d806f05e601741818839154d07060e085b500de0d3c0e085b90605070601d82a305e6070437184890ca20d3c03f846683830bcc01d846f092614b42b58c6100ba070415885cd0b1a19e4340851b0a550ac6237803b0a5a0bcc2498491056215ac0e08c611c5614041a28536838300ec237852d05e6079c151877f0c3207022b5c2f3007611bc29681e70ad515b602e8c3a8ad7174c15184df0efd14f61d080771d4914de4ef8a2b1412177c5e187a08a5b00ec17986e28a572d0c5ac8b47123e2ce452485c71679146e0bb834311561b2a249c1eb0dc51246237803b05e61242158c2b10075124632882a30efe079c371448d944e19e4512446f80760d3c233c06f05e61164181c30314491166151865109121b8a1a7c05d007700ec179834f09520bfa1a7c5bb007601bc17984a915c109760de825d0d2108ae05d80330f7e008c11542fb8ef22a6a13bc5d50ada07941d9422984ee18fa0adc65716f900ee55d803b02b616ec17f403b80760bec03f815a807700ec2da815a80770bcc237803b0af608a2115c2ab0eb500ee17d803b153604645b385010d3d00ee237815b0c620bcc2e6834f052e1164115866d09be188431281730436122401d445988c60e2478590e91956004a1a7c5cd1cba0d4c198834f0456116423480e288b3031423084590ab50d3e1a983311cba17341f3846685f716ec0adc46f00de0bcc0ad88391449056e0ad806f0b7228920adc15b00de2b820adc06f02b628941798cff0c5e0bcc2468355069e0e6c14b82fa891b) (q (ReplayFast.packedGroup 6 0x80a054c08f0a3e017c2dd801700de01c419e807f00ba1734247816f199a16d451583e7012a14ec29c80c50bfe155403b8567015205040f8c21714b223dc53281590a1d01de5d08bdd165a254c537807702b23a2a054c5670b8a1e2c3c887070b8215440548141922a18dc52184211d4d02a6519913522861afc29f81d701fa0c7c0fe8771050a09f2038c01700de16d402f807104de421c5e940718b9a023c66685b50c06023c66685390b9a18c423485f10bfa0c72037c5390a76173439f806f0b6a0f9a037c5bb0a7214ec39f807f011e1734318823c802f023c66685cd0c6201c4036801705a6093a00bc08f0b76005c02f85cd053216d413d908700dd005e03f80a900e2212c00b802900ba07c41b9880e80df18c435885fe80bf017c05b80a90bb2023c66685cd0c620c742da80b5005600a428f85cd0c620834037866c80bf0d6c1ae85cd0c6219b42ec808f199a147c2e6800b00be069c2dd8c430b6a3c4c515807f04020174640853902820d3a1aec08f199a12ac5e985a900690d6e2ec83598c6217342ff8be508c2023c666831d8cda17342dd85ff0c62115c005807f034e3d3c11e88c282830a7c0a08ba517ea2f3c5f08957063a29ca0a0c5db0ce205021a7c9890bb62ab218bc03517a508f61c9883b1ffd023e2dd807f1682118c2e68631011e16d41cd866d09be188c310862500060d3c21c823c811f1734318866d0006023a169c0350cd909fe3738ffb06de0eca13dc0b5016e17aa132ca2b14120e844ef418983122692130c631191d023e23185cf0b1a16d46868047011d096e4ba895b03be267212acc7d0cfa08fe7698a26847b173c20e86fb1d95089e6358c931a29051e0fd805d028d080e54d8fee83f700ec40b898b05ea268a0c0c10101fe29d2078c04501e2060408a41a9928a0e84495419b8b9a18c45e9839b196e0b4c14180a307421e1204dc08d01362e0a0c4c67b1335058e4b88a2f136a052c494898a82c33d4c0a5414d9abe2aba09cc44b1ad503b62a4854081b3141c7fc40c99c1a1a9205ecce709d5029625e84b71e05026e0c48215029901be05e8120807f237407f897c807b000c101403580163d3c8318d09000f00ec1a440038cce070c1fe822f000645e400381e5047a163412084ed044a1c4483683d720360cac868825314da026410d9087086a00fc0768034800f000c8bc81c30046009433386250c42186431183fd0baa08bc1a7838514da20548858057000e094410d8121007a103461280bd0512421c0cd8264800f45e4885805700e2199c1fe8e89010e105c11f800b01460a2404c842501b6095c631908710fe1b1414182d906ba218c0cd8734800718845ec8667038617541178007049e1ecc0b18e89082e428405188150006063c2f981bb014a421c11085bf04c2015434840078baa16341d6818f038643a42ea809b010e08bc03780070cce163420c901b07ae036406490d1013229b4850913b0512000c195910b062e109c37740c98192421a06cd0e9013209fc14440078cce163420c901b21d2008c0128161210e001c0fd81391a9a354c66e8c491a9234742ca80d906b104e68438139031f0af40b941618cce09ec34741398cce163420c901b21a2008c01283fd100e096c144406fa1d241fc0058a6d214202640b980a30be2063c06b9087000e16fc218806f2215026e2ea858d0386008c012866707fa03040c6809b005e31046b88c4521d2069c20c85f104a6428404c817304420b6405190871dce07ec1ad80d700aa46a439a409b8baa16346d581e5038608bc09c83e921d2026c0b083510666016204dc18d017e1884311907f06ea002c05190a1013205cc73581a70be2026c06b908701423dac88541618b1a43a4011802508320f5c1b583f7004600942c690e902c206340d48335059e008c0128001065629b4850809905b20884214800304aa1f620b0c0c10cce150445b84a502c20cac129913b05020a240b98427044e1b221fbc0bf07fa15342ad8d9d0656026489d8281100e0a240b98003084e096422943e98b1a17541d6c59d04990eae60c905487273654336438398d619b21afc0ab1f621a821a7c631076619a431643398c921904576432780ba2b42189c4dd20950c0e24d8c9c85d3048c331827905af34dc0bb80c684f3198c7a0427580361b8210ec21d04ea38141e18e0684eb0f141e38f78843b3dd470183cf1eed083e362806d0961082e283854081c33ec40f84059805e00ac018866700020b5c02c910b00ae082c00580a302420cd483284ed14c601ac04c833f00ba4284435868b037a0fb482b822f01c21b1416c90bb21f210bc83a40e1845e4284843821d0b1a16ec378825300fe03845a2884a8417442c33386210c320074017803107ae406c369832b100e103c2fe85f11942421c2d9913b0b2a0d441f440598cce19a48bc820f04ea0fd410590a10b2644ec005809916a202fc13c806907ae358c87f90870bfe0cac23180590a8e10dc16c42d796e616e44c989db135227744f085db064e421c1fb913a85a7199c2dd8b7b00fe24ac3f18a6c859b16d456542b180760bd44c942a788ea13dc3278cb9070e369a114c307003d07fe05c8e8683db0a7c0f68cd512cd07b610b849f2285074e3d381d70fc9071620d8ab7079e0f0c709419d85ae3fe42ab416d8fb63b1c3614157951a) (ReplayFast.packedGroup 6 0x4ac0f9825b09ba3e3a0c0c3470c32368c48c864d1a6e41140c08575055e0d1c30c862f03e6096c06686b10389060617a829d020215841bb803f163504ae17a84dd1f8504063268f09068e1874095879b02020abc30c85bb190a21d2095c101055e1e6c08c812a820301743268986807f2464080803f03fa27c201fc101068e187c07e82c7030205d401f81fd81fa07f20c0c201030204041a380fd0c3a23746d8882c830304040c083470c3e03f4163861d123241143cd83db13ea080c17a897c8407265c26c8f32840304041a380fd0c3a0f6c4fe4101820604041a3861f01fa0b1c4c641018402040c3cd83470c3e03f4163810111a108061a3861f01fa0b1c08181f683030d1c30f80fd058e41140c0897483fb0d1c30e83da830303f41a3861d07b60d1c30c8c850b7641140818adb159e193456e891915b22b4c26b89f50f36241c1a3861f01fa0b1c822818083ef19ec4c141f1801e16f20f6c6790fb507ae8a189ae83d307ac16241e7851638141e68f6e839f00ec19a41c180760c241a441a9832e28a20cec667214e0a420cdc4ef09d227d20ccc03f0202040c468417b82f6066402e8dd311ad05ee0bd88e111b613ec31183a911d206741bf419991a2236c06684fb0c66003c2dc887110ea239447381c111be11b430e847906f6191c1d0856109ba0d1c2bb8fdd1922065477a82b31f1d05ee27d847702f6003c43a417b819a13ec3d1805d11a635fc00f88d711be0be426e8d3082f325dc4c3830907420ba44ba41718cce0eaa0a0c61b028105be014886e82d70dac2208cd70ce5038630880230cd235d40708243199e068c333913f03ee00f46cb415782420aa20a0c613094d043e0278e14819b27846b089e1019a26a408789d3060225e45b9862f056205042af800f08c616e44ee89cf13b6153c2ed850b03da27544b086670dd50506180897905622dcc4d4810f13a613ec56389d0821f3f845b984f9020b157c3178cf50d6103364f0817916e601744bc80cd020a27447f084f913a60ac456389a8820b03344f08b7309f63582066cb7513ae2dcc822899300ba25e446c880b0e06440c38484a1001e16e44ec89db0ac203347908578819b27840668ba9042a0a844d440cd820a2dcc4f080cd021e264a066c141060225e40eb810505e60334637410f861205e2082c9e102ae0414087415796e627844e88157091635820abcb7313a2073c4e98301028223644bc899305ea03fc09186651d5d05062dd8b72820b23641808979020a2dcc0eb803b0b760aec066c9d90e121284066410f86022dcc4c9810f063e0c844dc8e870d59043e180897911b204140eb829d05721c0c3878b7305620b6c4e988391ac103365b985b9147902a63b2847109ca2a2a020c1df0ac60a7c10b913514fa30a438487030082086428b910310f608e42e285c90d7e03340bd840304ce10c40cc90e2812b3b943318efc811f2bdc33e8b2480ef198c1a440718c66199c33682f3063e1e0407e8477075238940a888970772061c1b2841480df1e4c27d8ebe80db32cc5d7404784e2324200bc1cb20c6092a007c6310b9a0e6c2dd801716b6003c03681c3002e0174023803b09cd011e007806d0386005c02e89891342139a00bc06f002e023c03684ab03ae003c2da8047157619e40388a95151a29ec5518a9d02b22a1a038c76f176618ec589406f8d0e01b200bc017099a1562023c06d001e16ec03f8c310b7601fc047806d09561634023800f0b6a01bc3a984c90a2e3b840388679125a252c1ee840717ee102c22783c500ba1ce4481407186f224b44928aa5124d01be0378ee106f2460a037c679127e1cba036c00f0b6a16ec00b808f145601bc03f807712a624cc495893d129201c41bc8bf10f161e3c3a8851d00d901de03b806f001e16ec2da8a2b13f6277c5098a2f06f204041ee8da1114a2fc203bc08f0b7627b2037c5bb146501b6203875d1099011e00b804700da17f42ad406d80da16d43c685bb011e173431885ff17ca09fc373801d00fe0244169406d802e17c42ad404785062f4a007c5b5002e1734754855b02ee003c14186f4801f005c2ac8ea90b6a16ec047800f008e01b424b85b50b76161405c863100fe19641f88d790c5901b62dd80b916b9011e2558264801f01dc2e68095001e005c2ad8c79008e0c5a007c0170ab631e42e680a9001e01b401a86f4801f02a40eb803b00ee005c2ac84cd0b6a156c75481770b76023c08783a7001e11ec0f381e50f0e01fc0b88141116219743d387050f1201bc0b589510742250c4978941154a251a0a0ca2b035205ac4ef410f802e156c63c85bb011e1734318807f18aa0b4a054c0770b9a02561d986210de901de00b855b0b6a3aa40bb85bb011e1634255819b145501c64a9894907ba24ca037c67902ad017e14791f50bfd005e02f85cd0c62005c843866c802f005c14785b50d39005e00b808f199a17342dd853900de16d4038833d07ce01fc02e809500ee12ac1ac81d70e5235ac1a982f30cf216342c285f11d8e3b742af84cd1b9e36a41a6810f03d22e7c76c4077802e01bc04785bb0b6a28ac038833d00fe17341f3809500be147c0b780a905e600ec519835306720c7c09c867700ee1ee42b387890b8a170c0f88636815316ec00b8071067a01fc2e6808f00de16d41f3809500ba02a42f8877b0bbe))))) (q (q (q (ReplayFast.packedGroup 6 0x26412b820480df199c31086570972401c00582e1117a16ca004cb4f023e03a432b84750936131c6f98363088e35a41ca806f0cce00246b8824b04e622dc0d3845c80df11d431984ad204633ec037412b960217f43f341238fea2e041e58580823f2c2c01d83490b6a047c27a80e9094a04ac00582e1059e028c091822122160484035876101321eec0c790f904ae03ac8618a29084635aa095c0030cce195c23a8cba824700ec1a4800b05c2442c051809d0132095c110806b0cce0b3c10f80e7031e43e48618a29085e00e416c411f8c42000c33385d501d200ec23a877107520e1c65b800b023e0d2437e82e1076237cc00488b7034e1c4c84c84051a821e7c11181e5197d047e23a8122823711d427b8cb902360e1c08f85b702470cdc37e411f823632e427b80e908ea0984366411b8f2a13dc23a83191972046c08a8da3023e023437f411f8cae283a08ac06f0229046e27b87a281e70ebc2de40e98c4a38d2045c28b079e079a044c5a1029901e65aa8679026901be00c8027005a00ec04480790582126c232806f02320b0c1a44079811212041558019004e00b432b8e5301ba152c34a80e9001201e404540e98112152c32b8027003200b406e8e53088e1a5407980e9023226cc394858f0636425c45b87250ef503ce24082ab005e195c6b8877300f3098403c40e98586022a044c02f0032009c01686570112258c118810b1ca6037422380e90cd200246b88cd709da3cac69240e98c66195c729810b0fa21204155900e81171204155803b02b60d242d8408980321204155802f0cae00ec31880891bee056c1a48261039902263188019005e009c0168657011204644828e5301ba1f4460780f28113006424082ab005e009c01686571e72407c0448e5301ba152c22387b519ae000c0048d2481130c1c007919480df18c417e85870f7d01868a78354807f06040388061007e011e3118da2807f00fc616808900c201bc023830b161621d2037cc2d19f9018600a806f0112011c01f818106160bcc822833f01fa09d4652860d01d2046c32581231e3603340458df10b26018409589590fae25ac14e814f0ff6329c0ee811e82570cfc822803f06160604044806f008e09d4652860d01d2046c0918f1b01fa03340458df100c2164c32582f31e1e06bc0958ee9130a200c14e87fb03b2047e08f82dc825701bc01f8f0f035e0334030830b208a0cfc0ef81db0fba260c08f8f2303960fd479381e11e51047e01f80cd00de06042528f0f0dbe06ac1978279073e1a2464682631e520d2c79a411b807e0c2c8228047030202240378275194a183410180e9894a16dc43e80cd068a2354074899512b614f44cf40e9894a048c0958ad51d0101be023803f03021294185904511a6048c00a827500de183478d88730b6e05dc473406f808e00fc03788e3030241144698123002a32bc18580fd11a2022467e80e911c211cc29084b281d300fc1858047194a047c044406f830200fc822804711a6048c00a8caf01120c2c08d88e107b201bc23b8797077205e40748f1b10e6347c37b4179871205ea08dc01501fa00fc023830b11a24114469818108e612cc29488ec811300fc185804702320052023c181008e01c626e80cc808f16ec0cd80470b7227a40448181094a05da023c19b02360e44038819b195e011a045c4a5025605e43fb8a20808f38d4317808b007e0c2c8228661008d046e038819b195e18bc79d88a307521e5c30e862b06e21ac41ff408980e2411401f830b195e368c0f9825b1e3501c601f830b00e226cc0f98c2d002a38d442b4071830200fc185819b208a08042ac855f041a472c01f830b208a06040918975094a0d2c0d3818923ea263c044848300e2046c00a42018302048c822899d03362654252820105dd0836091820384b6130a100d045030216e44cf84d70199066e6168c84830300fc18580e512fe41144cc829d05e6281c67a8da317a625946788a02820b0de440640e5840200fc179904503020394101820d020616ec0828589019a228c0cd8a40841b080c08289f4840734642db82a68303080c07285bb007e0334277854d05e6411468c83911146278c2288d430be202bc2dc81811fc608444fc86e71f3a16547ee420384020394101803f0206121c06684ef05e641144ca829d0b76228c5204203807e040c24380cd09de0bcc1fe845106f22bec3a98757094614c41e89143191203341bc83fd09de15348228b3f0be202bc2dc8fe3042226c42ca8f9c840300fc185862f01ca25ec082898302d616ec68c80cd185a25f41c886b1167d05ae27780cc81e709d41d88475022a03cc6a2816b001208d46b841fd87220e5c0248bbc838b163443640e58b7203920c4c60504910606327803f061641143178059055a11fa072d0450b9e32147fa8059185a03944e9834505060f0c1df828904a617f42f8845f081a105c7738f7281cb411402c861901c904064d98856807f246401f805d12fe017401f81010c9a2464822897502ef0334095c1230742137416b8f40807f04ac1a3861d0c9a246482280cd030205dc17a81891232193401f812b019a0d1c30e818102ee0bd42dd82af0c3241143cd83a91b4604640f9825b1dbd060627484dd075227c20bbc25d02ee2312095c5bb0302276448c864d1a6e411408083470c32368c50182af0742) (ReplayFast.packedGroup 6 0x1bc03cc0c30e7a0ec449b406f86c600c431a85451aa900c645782a300ba00ec1a4819d05e21cf41da832f094a04e2017c01d06c622bc1518635003600a4016802f0c4215c43a081c9068a1e341da86e70d8e1aa439d80b10012173c765402f805a00a400d8363115e0a8c02e8635005e00c454483971e221b8c18385011172317480d819d0016048404c800319b500c601683630c6a3d4424a849b203618b4163816f033a002c7b9908b0d5e0614421402f80360d8c45782a30c6a027c67a8015060e18b416184991e3a01fc1cb401d80de00bc31a836f003a0a8c015803106d601e400587bf06da408c37486510b7a003c1c5850309e2182a03cc06f06de0db400e802f005600c4151805d0c6a00ec03c83490f7e408c39e834280f30dac01882a30c6a0b8c17086e904420484276868b0586087c093817280df01bc02e81710e7a046c17082a30c6a01e4052832e80f30e7402e832b0442027404c811f10fe06a43dd406f829e01bc1448253079230b2037c0130236053c43f817105c20c1c1518635059e05dc060818d034e0ed4197868500de157480182690b2611d426980c7002a0b0c03c815504ae116c097817b02b901e6269805d169a1b945db80791e3a04ac0978e611ca2399c2a9811680f3356403c4177915e0a8c31a817702f223d4262417982ee05e400a417b9cc210ac7344179897e053c2ab811b060e0b0c313814f02e201745a6838b0b7a1d240ea806f1ab237320bbc11b029e017418386c10aae30ea0b8c8af054605c41a285ab05e105c645782a302ee12dc1788179076235c40b841798c6a1e341da800b018607320bbc14f02360c1c02e815b076216f403f800f00de1a1c09a415b82b60ed20b8c2a30c6a31742d68b9282b70a8c2d58b92829f046c21d805d0dce1aec25281391f3d053622a856903e905160b786a28273164c1ce82cf065606746b8809d221602641108257023e1eec0cb8205145206dc0de8cd12141047e762818f1451046e08d811f0b561b9a08fce550dcd046e151803b0692046c08f887f054601742de83b503d21734365411f915e0a8c31a85b90f460d1425b8eb8823716ac63640a986f6113204dc00f187501b633e8a1480d713a466c406989f600fa033c663007d01960a28f0c804b03f404d4013802619e440840138026204433e87e88027004c02e806b00d2019433380252142028c61b817080cb08ec3524013919201744188013117e1ccc3c885510de6216a009c00f023604e408f805d00260194054823b00d6019c0368fed0eaa226c01f84f7110d01b63b585510de600fc036885309ee2142036c03f00d6129403684ff106e070437a40a9807e019c41184f7104e2084239852122de1d942d783130b722022032c06700d601a439687670a2e01944c48733106a20bc2e58b1e80cb01ac03380a90e59004e01f882b01d2004c44584f71106040c42a875f0de5004e074882b00ce01a40a6888310d221543798a7d0e2e1c640eb87070992145c8a180fd00ca004c453873311410196035806510ee1144204823b06ee21820a6cac710a904e608d88b5113e04e4448847300ce01ac02e851113061dac2a886f3135d04e601f84cd00ba13dc4c189f502061d2a08dc11b00ba18bc11d839a823f19ec466411b919a19ec45a4027804e00bc25d8e92821b00ec32e901d0c0220a2077c3311e6d03a60fd862f05e603a41aa8d790db903ae2e7913681d300ec65e408b83d6260a037c06f05160f240f3406f8116380201cd18f04a10026037800908ea321c01c8cfd0c6600e407484750f6e047c7a1811b0ada11d43198039023e195c6da80088073002408f8657007611d431080eb069200e40e881390dae0e9a01cc03b001211d408f834900721b5c170852f074d00e601d800901d603a408f80ef069200c433386210cae16cc39087f900722f42077c475021a04e407784f50df904e633386210cae00ec1a481d105c24052086c6210cae00ec23a8ec7074e03bc1a486d703a103be33386571ae222dc5e840eb8002199c004803b059e11d4252839d075e0ec480d8d7101de3b1c1d388b70ec2009485d822106560d2416c87bb05c210bc0758f7322160484120886b013243e486140ef88ea00246438669023e0e5407781ef0bfa1c4a077c4750012321c08f83950cce406c31080e90c6603bc25d81e3006a0b0c046822a81df11d40048c87023e0e546b8866720360e74000803b059e129407788b7021a36ec110832b043e0d2416c80e700d60b840cf842f1ee6442c0908241082e21ac04c90b32185043623a8df281df11d40048c8709ea3ac43fc845d022a09b413988468013002408d803b059e03bc086876d06910436334822f067e0a4c12591792216205404c810d04ae43e485140ef8ba2002408d80ef04960a4c3fc8c3a81df01bc07484ad0b4211d43198b790cae13b4178406f823e046c2de40098ba2002400d80451cfa1bd2004c6f500123b1c1678475094a205412982210752010c02a806f00620d5c14690cb004a1eec52380eb0d720fe40dc81bb221645e4850406f80760d24333847500de0534803800b05c222dc09c812101dd0536110803b0692199c32b847509962b3416c901b033e002c51482e102420262037c22100760d243338657059e12942c9806f0996406c00582e10ec2442c09087bb0372)) (q (ReplayFast.packedGroup 6 0x17cc2a681f31b26342c048842b006e01f2052c5fd019a18c43178635078a37640f980791a2102263188635045e07cc044409d80f2301a048c0cd004218c4319866b011e315c1e283cb18a2313420f8390811f18c401086330cd6023c0488329127210644518d7681230334010862f0c66361c1e385011b3d023e06680210c5e18cc1e283cb079e023c2808d8a811f00843178633127214046bd40898bfa022411780210c6218bc31986350abe06fc0b08d14811318bc0108d3c810b04bc656402799e604ec641402195d20084042808900e6183c30b82ed06962e4a010c089067e01cc30a85a50b56166414084db0696023c0138c8b0252319c31886330c6a033411b85fd0041009e31786330c6a034409d812f18be328c65a8c9b023210d4133819302ea009c367869b0369023e03986150b322194044862f0c6618d45fe8c0317f204641dd833d0a0902163178635062218c431a8dd903e618bc04240898112376460686350c5e0c3c17f863103e6340c63e825b067608fc1928d5a811300ec31a862f062a37746eb40859a0601e6019814a80e718c431785bc80df003c42084ad1d8e0da47a1406597b6339c1228b4e80b72fac0fe403d815a287a00dc29517c5000e2ea8631103e34d4032801b007a000c0778392800717541498003059a17fa00dc5d50526000c2ff81c30c6202c402d8fff044a006c04880388007070c149800f0baa01bc13b8003015e01cc058822d1ffd000e31880030d6101ce149800f0baa11ac8e580df212d01be0e1858d0e4a02aa032c5bb00c702e4254405b800619b2027c257003901064fa89f7011e040c74640338cf208fa002c6810cf2273433c80331fb601042548009103e003c01d8305009e0ad4080800508d2118407791ca800b003c01d82b500120fb41cc81d70ba232048e58331212a001459a820f0ab5001664082930ba200240078dcf1ffe02c46b585a3074a00144ec404f88c60a4c40f91cb111e00a2020cfdb001e00cc01d8679008213d400a82f7047e07cc3e98463009e156c29985390a760cf44e48f1501d60214107404f8b9e205408c8dcf070501067ed800f0e46017401d82f6806707b401d86790cba18f4505401380260102018c01304b100be00988008057004c1fc40278026164200ec01320e9001632a8015007600743d38679151a04340f686c302da00143fc8509022900763bb87050bc2244c89a8b02802b00741838014803b00542dc8458802b003402e8b37064e003601780150c6a19b40138033058618d400a85e30d26003400e8027060e00cc16185f9085a00ac00785bd0caa18d400a85e3024600c4151805d0ab60b5402784971b96044c08585a11a0e2e4c05a8d9c809f004c2c98501038e12d431685250b4204bc0c88aef1c96405c7274033803a003400a86350d62084a018c00d003a2d24017cf9f002b003400e828304a600541df8c2c802b199c311802b004e0c1c006801d00ba201c2aa82d902e6212428083a70586044400a84630d2500ae01383070ad9009e006803b003a018c1a48f9e802b1aac0d68b5e801b0074151805d004e0c1c00685bd0d0e160c007807f026a05cc01582d10daa0052015c1730c6a4654358821c801b00340138307003a0a8c02e865500561db40188b93040e16d42e88b4f005e39f4209800a805f18d41b3802e80630c1c02e876d0caa0a8c170805d169a164c31a85b50ba200c42d985f10be609442098157153233f40a940318c6a18842b88369005f3ce454c402b8caa0034013801d0546017431a802b009a00bc39d8107006231dc14c88890b6a17cc36385b305c214ba018c02b003a009c006802f020e0a8c39d804d0caa18d401885b5153100c6151862307a600c45c9402f80ba00bc01985b504d500ce0268655054618d4085849900620bc45a683d3204500c632a82a30c6a081c1f985a10da61a2c316402f809a1954151805d0c6a31dc14c85b50be609ac08584991112408c2d990a90a5d00ae00685fa80532d0436280ea801b009c183800d0caa162a006c027060e162c027802705860074151805d0c6a0b3c2c9858d001a0a941cb839101961b1c087802b0bae0a0c110821f001600d405186af01ce090c20b85ff0d8a179416c400d8b1a009c02782c3003a0a041518635005200c411781e300ca00bc0af841306ca2e7407d83fd081a14540198b930412022410f8d712276086c14491790846111400691c3019e3072019c5d700ba13b48b4824c8063013c16182a300ba18d405381f51eca0bc42b885b30be640ac6508d750d5e0512017c0270b1a00a416182a300ba18d40f1802f173a1f34005803521161abc0c28c58805f0a8c032801d00ba216401782e119fa188476285b2805f002c67e4029809e01740148073169a04f40fa800b1a59009e151805d005e195463682eb169a0b14103865500760d24151863500b607141518f4d004d00be151802f05d61944018402f80760d24151805d169a00bc018c5bd0b16003c1649195013d00be0a082a30c6a194417683671ada4174804801b05921e8c24d8fb8803b00bc00e8363115e0a8c02e8635006201bc03c8b4d0f9a00cc02682ca80f300741b1805d054622bc017809d00f2056a04ec363115e0a8c02e809c80df0d8c45782a300ba01bc04ec72701861cf473582f080df0d8c45782a300ba) (q (ReplayFast.packedGroup 6 0x2c42012c02f03f200143d38763001a00cc004801b004a2a54548850d11f5009600d81f90d26074c002400d8c72003400287a70e9e03340128065005d009606d8032801b033400287a70e0a006c00682b503ae36b405491351611006e00d80ed0065006e00d8639000a1e9c3b187150e0a1e9416783fd006600bc041802501ae023423985630aca19e4340895502b240b439b91410a22149c0d0825f065a0f941d1871e81af006c31c80050f4e1c1404187150066009406b800911be006c31c80050f4e1c146dc40d78c7200143d3874f019a00bc1438d38810719e44db4065850e34ba00dc6870c7200143d387890eee1eac01985d7131217840eb806518720a4c5d4801b19f208542ec87310bfe0f5c22f808901de002a032c0330aea0192019c679006629c4343808307f600cc01d80050f4e279c4c4403381060fec00287a70eee15d448981d71bea00ca050c3b7005d023631e87c881071f5434380830c7200ec4f38c3881071e9c002863880730de40664011807219a4149824b22f208bc19f80992216015c12b818f06a243e45148011003900e625486670006020c005901b019a00e42078413100d00e6046866900721c840c5408d8486061c0c582c301c1020e3338669045e0cfc395834b1a12063c041808d0482026405087bd145243e410782d91ac6007421780a280c3000c03040678cce3334005834b000e1e72030c05d00c203a408080670209018602e80e9020204140418a11045e0cfc188829306a20184077842301a2013e0b982bd0132442c05080d7009d04161aa8349048e01f2080c05d06bd036e2e880da80d70334082806b0ea618243f640fb83be0aea07cc58300ed03ce5a480cc810b021464840ab88f215bc05540ed8cce029a012d1352286075c012402180420532075c0211e79038e0108194817b008405e40db80420e6a06ac0212045034e010857281a3008437540cf80423ada065c0210bc5031e0108a98816b008407c40af8042357a055c02105c901460108050814f00847f840a580423512047c0210db1022601086b0810b00841b3407d804219b203bc0210c5901b6556829f166100c60968130805f01b44e08031005e00fc27d89f300ba00bc074803f00ee1334066837900fa040c57d87570a62450c4d6407d80ba260203bc9e500ba03a4017803f00ee3212039c3451a6e3d1202dc387071e02ea029c37b0199007e00a801e805f00bc509403786fa0332018ca150cf62832017c6791429009e1e480cc804300840178027019a00c41e383cd079e01f42318d868043009c0668031079a18c4319802f0042118c1c88137193d0086010866b0bfe39b4610403197fa009c0998c02805f0294013c027185600dc319862f010a307c066802f18360ef40298c26805f009c5fe80730c6218cc0138635005e1af401086310c5e19ac31a8089180d00be2c986310c660e440108c110cd618d420b8049164e17fc613839718461694053842507da302c603802f0322300a013c6310c6600c402d80851af60d8c4b18026810b00dc010866b0972023c2aa8e7b0bfd016e01880cd0796016c042408f8c5e18cc25c84fc810b00dc010866b0bfe39fc6cf405b806e00c402d808519e5016e223861515f212e42aa80ec8063033401b86310c5e18cc018839100b601f41e583c1038e361c2aa883e80fb03343188633072201f402d4031819a00dc31786330062016c04783cb0782014c6c3408f819a016c319807d806e18bc02980ae806300dc31786330156362c01880538aaa1412018c6330c5e1414010866b0bfe18cc31883ef019a00dc67480311b060d94593896317d6038c6288c7b011e1b140be807c806300dc674854d1b0e008433585ff1a96034c3188633054a0fbc1fe80530a3e18d41eb84252002334c3a3874506ae0e8c01883e31aca141c36281a700be0fac08e866e815703341e280ab08c633bc0978ca8815718cc06683c5036200dc30786151b3e10f4231840d098e03b201bc6310c1e18bc3198615015602d406680c7019600dc260805b0722103423183b7012f3f6c04b405b887e0f341e38d72806f032c2ac80ab0876032c06380cd0c6218cc30a803700b60dac1db80a51af6033c09f837d0bd9033e05580cb0876016c318862f01e5016e3078615098a0cba01bc0cb016a0084318863306c6258c5f5805b044e00dc01340cb8c6618c4065862f1baa02aa065c0ab016a032c1b086310c66118c45140cb99ca04bc64f40c7816a32c40978cf6816b183c30a80c71856131405a40c78c5e18cc28084cd0156113c318862f0c6618d4432839d019a0d84231839115d2306c60a84af062200143d683d4816b18bc3198b66815f35cc6bb83c5183502ae010866b0bfe18c431780ab10ca168c2de40ab815618c431780cd091a18bc31980af13f6134451740af8c6619e44fe8c7f146102ae3178b8f1411029e01080d501b63042052c62f0c66134a04ec3cf0199024633e89bc811f3544688408984a201e203ec0211a963594674834118a100de06684f3099d00866ec86310c6a07cc010862f013900862fe8021006e18c431786330cd618d46ec81f3011e107c1c8807d00f229a203ec089019a0084318862f0c66294452c8a5514ae31fc52940378112033401086310c5e18cc31a85fd014a361c24283cf0722362c1fe84fd1bb2) (ReplayFast.packedGroup 6 0x33c4518406980060014505807100d213ec61680ca80d700fc50580e9134a0c346984069943e00fc0564067807e27344f7806513fa0014505807100ce1a0c50f406780061944157848b000613ec6168005141627bc02985b9145a018c0718fdd012e3e3c71a8ed280cb014c0354063800a01ca030c07102d62f1202ec03f000a043a017c003005e198c7c24049812200fe001803f0cc6017407483550692012202dc003030e037c06440598a46028a026c0030c9e147c29184cb0f1a0282025c349011100d600a8035008f017419a4035826200ce02e8015025900be7c88f9501f63862012c5b9000500867f38feb01f6398a00bc5bb0005004e0ac8a4d02fd004600184fb0022011c1d44011800616ec00184fb00d2004400983471c6a188c6d8887504ea00843908e7c8027000c27d861d0c3233f443a40118006007c0088da2801f0ca401640039b12169c009805d00060094074844920ce003c00b848c805b0034050402989c2006200ec009003900461a48011007604b489d4023982638140838e028043105c2af4009801238dc0808fb6801303340768e38800b21c46c4887100060024002802303e50016011800910e200140748021000600a427a80b900f23c5c70781371f0500a6010802301d20024438800300f2123400280290049008e43880228053313c0148782804701746c4402190e2362200dcc910751002600288710b9a051c05c8bc0800b00142dd801b000a00240108389070e01fc422808d005a026401187bb01b6177401a80671a4900b6002865708ea016c07c4021800a11d40048015004200b43e387290e3500b60e18004804300140108475190d00861c787c6803b3eec71d81051f81006e04d8005802a006c27b8063003a001442f867d11810016002801b09ee018c00e8aa6800b0014310862900dd0016004801b09ee07cc65c8005009a018c23a802104aa2052010c65700ee1bf41b180ba803b006c65c837709ee018c00280fd001200ec00e883300b2257a00ec01b09ee018c4fb801b09ee195c507801b09ee32e47bf80630b9e31942318c430d4a14e4297401b800a006c0848009003a3b1c27a8f7f1d52157c05e869701ae061a00ec005001203f4119848d0076313c00b80248037002424680050096021c7638c4f0466077c00e80530036059a00ec021189e123401d81df0cf61ff40414005803a1e5423a83a706ee12343fc803b0042313c33d81df000a30a40124021891a00ec4c18f25135d00763ca87f9001208ca00cc5590dbe1be2009c019002601740cc401981fa0614030803300ca023c04480fd03160614019806506aa0d440d28a1100320074040903b01ae00bc07780b8803b03f40c58061030a00cc032835506a2023c0658093001e0bcc0a89065061237ec0704019806603f40c2806506aa062c0308351011e032c0d2800f1422004c016801901ee01b404980b120ca1be41848dfb01a6008403c801c811f0694007905522263b3c749868a80cb06140d28a111e26110c024800b0696001c81440498bf201f2019c0fd030a01840c5855b1ade213c00c8033011e422c00540338ab603f40c5806116821adc4278d250111004e07e80690006004c0c581850066156c34b83a70c46366c04781a306a100ce03480fd0026062c3fc8185001e144c1d38bfb00922d7402e800300ca01e40f9831103e224241ca88150caa00cc14b80ab06a1019602e85cf00d2000c007807903e6205403e40338bce17a407e87f90026062c50881850066156c28981a5074e031437c8f1500921fc404c806d05be0352019ca110bea11a4231835101de0192009c05d006603fc009403380d21122009c05d00d2288c034800302ca02a4007848d004a051c0098032822328e4322406580ca44ac1a8410f8cfa26fa086c00d07b5042e21e8542819b0ef4066410787860332082c3c1019904061e280cc81f70f1c06640ed87960332072c4e90199038e1d080cc81b7141c1f040d78a0e414a017c535005d02f6299802e814711f401740998cce00ba04bc58d01c5021e026811480cb018442e4063894a039202fc9b30179016633e897280af3d8c3318f76809f36ec5ae4029853e0a74032401d819a0e4406b8f191c2204bc7ac401783be31a407d4011839e0d22001c293103e005c00180a72396426404380288007472c00180110722036c03085d100ba0334149801d0bfe013c5d485bd1366168c45982fb0749013e14985d10bfe1764001848d042a165c012401d802e207c230846901de018a00bc0110ba214142698c2d00f9004674c8017001200442a080970ba20b6403e40118022005c004803b1d3200bc02e8293067e17441178e350002008c00e833300be0d2432282d905c2406c63c8429009d005e74c80171c6900760058d6316a2206c6b84017804a07fc02c802f05260cfc2e8822f2052005c62280992216028c12b805707be43e40c7801c80db05a40174005800a01b2070c00502c5036e00284ae81af00140e340a9800a1f3a046c005101d020e0028b3080cb001455e4033800a2452012c005145d006e40a80ca801b11dc01740058cfe0014771800f1a750016002803b0c71001631c8d8100360ad400680050f4e1ddc0eb80530afd0036340800d003600cc0128db30023004471a40258036003401986811b663a6402e80250cf2)))) (q (q (ReplayFast.packedGroup 5 0xec1a4801d81120072020c0090062005c0008005007600d435e8e0f008202c46fe4041806200ec1a480d080030004044804f013e002457f80ed00ae00c401d84b91f7e001401e804d0081013e018803b009e0414029812f1e5a015e000805680a7000404f8031007600d4029806716b9013e018803b161a3cba025c031018602b405540098062002401d804a8013002402c80c3068600d404f8575006200ec027801c801335e457f8031007602ac056806b06860022035c035013e01642ba804e80b3005c1c6404d80b20132032c03501d20d2402bcb5d013e00d4033403180d600c2020c01500760102011c057004602740838e4280af39147e880fb1fad008e72381011fa5000e011809d0202000a020c0570081008601080651cb6041c7334065813a04047f440498a4214a450f4045804a2bfc04b806f017601940798063002e01b40348c3519da02dc223834501ba01147b3803d114602cc024406595fe025c037828900ca007c15f8005002e031a032c06f15fe025c1448065002e01dc3148841010901de57f809700de0a2400b80f506ee01dc14d80d115fe02e4179803d03ee0adc38484a112d2219c1c64065811a019464e40bb80fe2bfa05ccaff00fe157a059c0e51fbd023611b82bf018d017e2c6805e8073023c01b80390119015e07289f48007015c00140238046000a01fc03f138d00c601f8030816300fc0594041807e0102056c03f0e7902ae173800281533af400140a7807e0e02052c03f18f9028e01f8dcc814320e4001409b807e411a04bc661000502563288002812700fc4e24091807e26fa047c03f1379023601f8b3a810f00fc4bb4083807e0c32040c03f138501fe331800280f313ec00140738cfa00f2037c00315fe0bcc04a806f1de603ec6e8406f8006009457f866300c60bcc04a803d01ca0122036c03f002a011c0968e451fae05247b4406b807e0cd200dc00d00360432034c343076a001461a4067860636ec001865f00cb160c0524053800613343318057182604147b0400f800a2fec007401f803e00d201ec03f007a00fc00b8a2700d2014c4c6879900da01944fe8005141601c4033806a80cb014c01f8017144e01a44f7898d0f320192029c003007e005c513806d00d227bc01a801500a608a40238005025a27f41c880e51f9d01b6001806913de13e427d8a0b13fa00e426a8753094201b42dd8a2680db000c660806c80d3000c2dd806f131a01a4513406f80e627f42e78003006a08a427c806e80e7000c01a8005045101be00180e5185a1a92036c5b9145901a603489fd02060abc07489b7006e341404c80a7136e0a7c15780e912e6) (q (ReplayFast.packedGroup 4 0x6e0068009075202640168365169601f4208801a8043000c02e8a1e803b000c0028007003a0124021401d800e0074051800504163dec7048009013a3df200ec005000202540108009075203cc00e862b00c6011c0674021800e00040018a1f00ba0124002820b0012008416c80630b3e1c9c1b185ab016e030405680450f82060c05740478b5602b417840038012000a022c0d7016a0aac5c94003800601146168088808b15340028044800715340028003008b19ec03040038002025400a8c2d007a011c006810d075203f402f800f008a01ec00181b3002e38d405240478a9a001410585231cce3df40978f4a80871274048401f841601247248fd901f63f52000c005003e0002003c0790abd000e0038002805f001c0174041800e022a01dc007148100d60038b148063001c419402181520124010402b80ea029a013c015008d00766168289004e094a000c0830001002603f8000800f0bcc000c03100760d24000806500390006018803b00020284012834900960d0a000c0250002027c00484a5006200ec00b8041009a12e4003804f00560d24025402b806200ec167803500d20ed41ab8e371bca38fc6e3804300aa067c07381250d7200ac0dc81bb1c36243c713404f806200ec7074007806200d41f6800700960ed2026c0410062) (ReplayFast.packedGroup 3 0xea41ed80fd0036002c00889af00821c2c28c801311c5002e06c80051582002c00c810b0222016a005c00501a2331c014800a8037002400e83a9000a001c00680d90002025400a85fd0d2e1a64692801b087a1be40d380bf00a200ac0a1401d800e188c044401b8002005400b81f3001a000c2ac80211dd201c40248f94801f00240068001000e000c04a8015000a003c311862b0a26366c0758559017e068c4d78a1f0042007c3e083230092005c0128e3511e20294017400f801200541d483db063203c461e86ff0111003600380990111001e0018007143e26bc00e800d000a00241d4800f0036026c01183230101))) (q (ReplayFast.packedGroup 2 0xc451f4015800a040c0728007006a26c2009c00717de19f40054001800200e2008c0010721003e000808e801b00045d9400b804a00fc003c03d000e005c33e8092800f0004003808f0cfa001c00089fc800f001401b80e5112500160398086800702640684001801a00040038003002a0014004800f003a) (q (ReplayFast.packedGroup 1 0x44ec00b80e50196004400080091f9d00160198003802e00940058007000619f40064003802600dc00280e5020600540018019053e00ea00cc007000a) (ReplayFast.packedGroup 0 0xe6000c013800f000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35520 : (runProg 6 (evenMask 217) (s35520,get4 s35520 0) p35520).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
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
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4077 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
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
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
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
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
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
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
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
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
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
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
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
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h12 h20 h64 h68 h75 h76 h80 h84 h93 h94 h100 h110 h116 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s35520 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4166 u20 20) u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z940 u20 20),(R (R Z5158 u20 20) u84 84),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1928,(R Z5968 u68 68),Z1928,Z1928⟩,⟨(R u57 Z2939 57),(R (R Z6785 u68 68) u80 80),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z284,(R Z4550 u127 127),Z284,Z284⟩,⟨(R Z1203 u20 20),(R Z5348 u117 117),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u121 Z2125 121),Z6152,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u64 (R u62 Z3277 62) 64),(R Z6913 u75 75),(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨(R u12 Z453 12),(R Z4951 u127 127),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R u12 Z1410 12),(R (R Z5525 u93 93) u100 100),(R u12 Z1410 12),(R u12 Z1410 12)⟩,⟨(R (R Z2292 u76 76) u100 100),Z6360,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨Z3551,(R Z7184 u75 75),Z3551,Z3551⟩⟩,⟨⟨Z683,(R (R Z5080 u20 20) u84 84),Z683,Z683⟩,⟨Z1735,(R (R Z5692 u100 100) u127 127),Z1735,Z1735⟩,⟨(R u116 Z2587 116),Z6628,(R u116 Z2587 116),(R u116 Z2587 116)⟩,⟨Z3784,Z7518,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4267 u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1049,(R (R Z5178 u20 20) u84 84),Z1049,Z1049⟩,⟨(R Z1976 u110 110),(R Z6004 u68 68),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u121 Z2958 121),(R Z6813 u68 68),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z314 7),Z4627,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u57 Z1248 57),Z5395,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2187 u110 110),(R Z6204 u75 75),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3353,Z7009,Z3353,Z3353⟩⟩,⟨⟨(R u12 Z497 12),(R Z4992 u100 100),(R u12 Z497 12),(R u12 Z497 12)⟩,⟨Z1554,(R Z5564 u93 93),Z1554,Z1554⟩,⟨Z2402,Z6416,Z2402,Z2402⟩,⟨Z3609,(R Z7220 u75 75),Z3609,Z3609⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5098 u20 20) u84 84) u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1773,(R Z5748 u117 117),Z1773,Z1773⟩,⟨(R u116 Z2643 116),Z6680,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3840,Z7614,Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4332,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1108,(R (R Z5231 u93 93) u117 117),Z1108,Z1108⟩,⟨(R u71 Z2016 71),Z6048,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3029 57),(R Z6848 u68 68),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4692 u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1322,(R Z5431 u100 100),Z1322,Z1322⟩,⟨Z2236,Z6248,Z2236,Z2236⟩,⟨Z3430,(R Z7053 u80 80),Z3430,Z3430⟩⟩,⟨⟨(R u12 Z560 12),Z5021,(R u12 Z560 12),(R u12 Z560 12)⟩,⟨Z1614,Z5615,Z1614,Z1614⟩,⟨(R Z2448 u127 127),Z6484,(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3675,(R Z7274 u75 75),Z3675,Z3675⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z5119 u20 20) u84 84),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1822,Z5796,Z1822,Z1822⟩,⟨Z2738,(R Z6734 u68 68),Z2738,Z2738⟩,⟨Z3955,Z7749,Z3955,Z3955⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),(R Z4466 u127 127),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R u7 Z1145 7),(R Z5284 u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u120 Z2064 120),(R Z6104 u75 75),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u116 Z3106 116),(R Z6874 u68 68),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4913 u20 20) u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1372,(R Z5480 u127 127),Z1372,Z1372⟩,⟨Z2253,(R Z6312 u80 80),Z2253,Z2253⟩,⟨Z3501,Z7114,Z3501,Z3501⟩⟩,⟨⟨Z623,(R (R (R Z5061 u20 20) u84 84) u100 100),Z623,Z623⟩,⟨(R u1 Z1675 1),(R Z5654 u100 100),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u57 Z2509 57),Z6560,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3733,(R Z7445 u80 80),Z3733,Z3733⟩⟩,⟨⟨(R Z885 u20 20),(R (R (R (R Z5137 u20 20) u84 84) u100 100) u127 127),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1888,(R Z5837 u127 127),Z1888,Z1888⟩,⟨Z2840,(R (R Z6752 u68 68) u75 75),Z2840,Z2840⟩,⟨(R (R Z4130 u20 20) u84 84),Z7812,(R (R Z4130 u20 20) u84 84),(R (R Z4130 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4171 u20 20) u84 84),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z961,(R (R Z5163 u20 20) u84 84),Z961,Z961⟩,⟨(R Z1946 u46 46),(R Z5976 u68 68),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u57 Z2946 57),(R (R Z6790 u68 68) u80 80),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z290,Z4590,Z290,Z290⟩,⟨(R (R Z1208 u20 20) u56 56),(R Z5356 u100 100),(R (R Z1208 u20 20) u56 56),(R (R Z1208 u20 20) u56 56)⟩,⟨Z2138,(R Z6172 u75 75),Z2138,Z2138⟩,⟨Z3319,Z6925,Z3319,Z3319⟩⟩,⟨⟨Z473,Z4958,Z473,Z473⟩,⟨Z1427,(R Z5532 u93 93),Z1427,Z1427⟩,⟨Z2310,Z6372,Z2310,Z2310⟩,⟨Z3568,(R (R Z7194 u75 75) u80 80),Z3568,Z3568⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R (R Z5084 u20 20) u84 84) u117 117),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1755,Z5710,Z1755,Z1755⟩,⟨(R u116 Z2598 116),Z6636,(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3803,Z7541,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4280,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1073 u93 93) u117 117),(R (R (R Z5183 u20 20) u84 84) u117 117),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u7 Z1986 7),(R Z6012 u68 68),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2962 121),(R Z6821 u68 68),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4636 u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u121 Z1276 121),(R Z5411 u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2198,(R Z6214 u75 75),Z2198,Z2198⟩,⟨Z3378,(R Z7037 u75 75),Z3378,Z3378⟩⟩,⟨⟨(R u12 Z548 12),(R (R Z4998 u100 100) u117 117),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1574,(R Z5579 u93 93),Z1574,Z1574⟩,⟨Z2413,Z6432,Z2413,Z2413⟩,⟨Z3632,(R Z7244 u75 75),Z3632,Z3632⟩⟩,⟨⟨(R (R Z754 u75 75) u80 80),(R (R (R (R Z5103 u20 20) u84 84) u93 93) u100 100),(R (R Z754 u75 75) u80 80),(R (R Z754 u75 75) u80 80)⟩,⟨Z1789,Z5759,Z1789,Z1789⟩,⟨(R u116 Z2648 116),(R Z6713 u68 68),(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3861,Z7663,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4350,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1123 u94 94),(R Z5246 u127 127),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u71 Z2022 71),Z6064,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3033 57),(R Z6853 u68 68),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4715 u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1338,Z5438,Z1338,Z1338⟩,⟨(R Z2240 u75 75),Z6264,(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z3446,Z7060,Z3446,Z3446⟩⟩,⟨⟨(R u12 Z564 12),Z5034,(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R u64 Z1624 64),Z5627,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R Z2452 u127 127),Z6504,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3691,(R Z7284 u75 75),Z3691,Z3691⟩⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5123 u20 20) u84 84) u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1829,(R Z5810 u127 127),Z1829,Z1829⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6739 u68 68),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z4077,Z7759,Z4077,Z4077⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4483 u100 100),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1158 71),(R Z5297 u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u120 Z2076 120),(R Z6112 u80 80),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u126 Z3197 126),(R Z6880 u68 68),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4917 u20 20) u84 84) u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1389,(R Z5502 u127 127),Z1389,Z1389⟩,⟨(R u12 Z2257 12),(R Z6322 u80 80),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3517,Z7141,Z3517,Z3517⟩⟩,⟨⟨Z632,(R (R Z5066 u20 20) u84 84),Z632,Z632⟩,⟨(R u65 Z1695 65),(R Z5665 u100 100),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2535 121),Z6580,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3739,(R Z7456 u80 80),Z3739,Z3739⟩⟩,⟨⟨Z907,(R (R Z5143 u20 20) u84 84),Z907,Z907⟩,⟨Z1897,(R Z5848 u117 117),Z1897,Z1897⟩,⟨(R u120 Z2858 120),(R (R Z6756 u68 68) u75 75),(R u120 Z2858 120),(R u120 Z2858 120)⟩,⟨(R (R Z4139 u20 20) u84 84),Z7827,(R (R Z4139 u20 20) u84 84),(R (R Z4139 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z4187 u20 20) u84 84) u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z968 u84 84),(R (R (R Z5168 u20 20) u84 84) u117 117),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1956,(R Z5986 u68 68),Z1956,Z1956⟩,⟨(R u121 Z2950 121),(R Z6798 u68 68),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z295,Z4595,Z295,Z295⟩,⟨Z1222,Z5364,Z1222,Z1222⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6184 u75 75),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3324,(R Z6938 u80 80),Z3324,Z3324⟩⟩,⟨⟨Z485,(R (R Z4967 u93 93) u100 100),Z485,Z485⟩,⟨(R (R Z1444 u76 76) u84 84),(R (R Z5541 u93 93) u127 127),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6382,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3574,(R (R Z7199 u75 75) u80 80),Z3574,Z3574⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z5089 u20 20) u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1759 u100 100),(R Z5724 u127 127),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2611,Z6644,Z2611,Z2611⟩,⟨Z3809,Z7549,Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4307,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1077,(R (R (R (R Z5189 u20 20) u84 84) u117 117) u127 127),Z1077,Z1077⟩,⟨(R u7 Z1993 7),(R Z6020 u68 68),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6834 u68 68),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z322 71),Z4654,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1290,(R (R Z5419 u93 93) u100 100),Z1290,Z1290⟩,⟨Z2210,(R Z6222 u75 75),Z2210,Z2210⟩,⟨Z3385,(R Z7044 u75 75),Z3385,Z3385⟩⟩,⟨⟨(R u12 Z552 12),(R Z5008 u117 117),(R u12 Z552 12),(R u12 Z552 12)⟩,⟨Z1584,(R (R Z5586 u93 93) u127 127),Z1584,Z1584⟩,⟨Z2427,Z6452,Z2427,Z2427⟩,⟨Z3647,(R Z7252 u75 75),Z3647,Z3647⟩⟩,⟨⟨(R u12 Z776 12),(R (R (R Z5110 u20 20) u84 84) u93 93),(R u12 Z776 12),(R u12 Z776 12)⟩,⟨Z1808,Z5777,Z1808,Z1808⟩,⟨Z2659,(R Z6719 u68 68),Z2659,Z2659⟩,⟨Z3866,Z7713,Z3866,Z3866⟩⟩⟩,⟨⟨⟨Z88,(R Z4383 u93 93),Z88,Z88⟩,⟨(R Z1128 u94 94),Z5258,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2041,Z6074,Z2041,Z2041⟩,⟨(R u121 Z3048 121),(R Z6859 u68 68),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4905 u20 20) u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1349,(R (R Z5453 u100 100) u127 127),Z1349,Z1349⟩,⟨Z2244,Z6280,Z2244,Z2244⟩,⟨Z3470,(R Z7072 u80 80),Z3470,Z3470⟩⟩,⟨⟨Z599,(R Z5050 u127 127),Z599,Z599⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),Z5632,(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨(R u64 Z2462 64),Z6514,(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3710,(R Z7298 u80 80),Z3710,Z3710⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R Z5128 u20 20) u84 84) u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1839 u52 52),Z5817,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u126 (R u120 Z2813 120) 126),(R Z6743 u68 68),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,⟨(R Z4118 u127 127),Z7777,(R Z4118 u127 127),(R Z4118 u127 127)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4510 u100 100) u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1167 71),(R (R Z5309 u117 117) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2089 57),Z6128,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u64 Z3220 64),Z6892,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R u65 Z418 65),Z4924,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1393 u75 75),(R Z5511 u93 93),(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨(R u12 Z2261 12),(R Z6332 u80 80),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3525,Z7152,Z3525,Z3525⟩⟩,⟨⟨(R Z650 u93 93),(R (R Z5071 u20 20) u84 84),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u65 Z1703 65),(R Z5672 u100 100),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2548 121),Z6600,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3756,(R Z7464 u80 80),Z3756,Z3756⟩⟩,⟨⟨(R Z911 u84 84),(R (R Z5148 u20 20) u84 84),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R Z1918 u117 117),(R Z5862 u127 127),(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨(R u120 (R u116 Z2910 116) 120),(R (R Z6760 u68 68) u75 75),(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩,(R (R Z4148 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4221,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1038,(R (R Z5173 u20 20) u84 84),Z1038,Z1038⟩,⟨(R Z1971 u110 110),(R Z5996 u68 68),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u121 Z2954 121),(R Z6803 u68 68),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z303 7),(R Z4618 u127 127),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R Z1229 u84 84),Z5377,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2171,(R Z6196 u75 75),Z2171,Z2171⟩,⟨Z3328,Z6988,Z3328,Z3328⟩⟩,⟨⟨(R Z489 u76 76),(R Z4979 u100 100),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5558 u93 93) u127 127),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2344 u110 110),Z6400,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3594,(R Z7207 u75 75),Z3594,Z3594⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5093 u20 20) u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1763,(R Z5737 u127 127),Z1763,Z1763⟩,⟨(R Z2635 u52 52),Z6660,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3830,Z7605,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4316 u93 93),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5220,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u71 Z2007 71),Z6038,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3019 57),(R Z6841 u68 68),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4672 u127 127),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5426 u93 93),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2220,(R Z6234 u80 80),Z2220,Z2220⟩,⟨Z3424,(R Z7048 u75 75),Z3424,Z3424⟩⟩,⟨⟨(R u12 Z556 12),Z5016,(R u12 Z556 12),(R u12 Z556 12)⟩,⟨(R (R Z1603 u93 93) u127 127),(R (R Z5597 u100 100) u127 127),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2432,Z6468,Z2432,Z2432⟩,⟨Z3658,(R Z7267 u75 75),Z3658,Z3658⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5115 u20 20) u84 84) u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1816 u100 100),Z5790,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R u120 (R u116 Z2697 116) 120),(R Z6726 u68 68),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,⟨Z3882,Z7742,Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4408 u93 93) u117 117),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1137 7),Z5266,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2055 u56 56),Z6084,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R Z3069 u127 127),(R Z6865 u68 68),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u7 Z343 7),(R (R (R Z4909 u20 20) u84 84) u100 100),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1363,Z5464,Z1363,Z1363⟩,⟨(R u12 Z2249 12),(R Z6300 u80 80),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3488,(R Z7077 u80 80),Z3488,Z3488⟩⟩,⟨⟨Z609,(R (R Z5057 u20 20) u84 84),Z609,Z609⟩,⟨(R u1 Z1663 1),(R Z5646 u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R (R Z2503 u80 80) u110 110) u128 128),Z6532,(R (R (R Z2503 u80 80) u110 110) u128 128),(R (R (R Z2503 u80 80) u110 110) u128 128)⟩,⟨Z3716,(R Z7403 u80 80),Z3716,Z3716⟩⟩,⟨⟨Z869,(R (R (R Z5132 u20 20) u84 84) u100 100),Z869,Z869⟩,⟨Z1873,(R Z5828 u117 117),Z1873,Z1873⟩,⟨Z2825,(R (R Z6748 u68 68) u75 75),Z2825,Z2825⟩,⟨(R (R Z4124 u20 20) u84 84),Z7791,(R (R Z4124 u20 20) u84 84),(R (R Z4124 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨Z268,Z4530,Z268,Z268⟩,⟨(R u71 Z1174 71),(R Z5338 u93 93),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2117 121),Z6140,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u64 (R u62 Z3265 62) 64),Z6896,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4936 u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u12 Z1400 12),(R Z5516 u93 93),(R u12 Z1400 12),(R u12 Z1400 12)⟩,⟨Z2274,(R Z6340 u80 80),Z2274,Z2274⟩,⟨Z3545,Z7158,Z3545,Z3545⟩⟩,⟨⟨Z654,(R (R (R Z5076 u20 20) u84 84) u100 100),Z654,Z654⟩,⟨Z1723,(R Z5680 u100 100),Z1723,Z1723⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6612,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3778,(R Z7479 u80 80),Z3778,Z3778⟩⟩,⟨⟨Z915,(R (R Z5152 u20 20) u84 84),Z915,Z915⟩,⟨(R Z1922 u117 117),(R Z5958 u68 68),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u120 (R u116 Z2917 116) 120),(R (R Z6779 u68 68) u80 80),(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩,(R (R Z4156 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4167 u20 20) u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z942 u20 20),(R (R Z5159 u20 20) u84 84),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1931,(R (R Z5970 u68 68) u80 80),Z1931,Z1931⟩,⟨(R u57 Z2940 57),(R (R Z6786 u68 68) u80 80),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z287,Z4559,Z287,Z287⟩,⟨(R (R Z1205 u20 20) u56 56),Z5350,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u121 Z2128 121),Z6154,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u64 (R u62 Z3280 62) 64),Z6920,(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨(R u12 Z456 12),(R Z4952 u93 93),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R u12 Z1413 12),(R (R (R Z5528 u93 93) u100 100) u117 117),(R u12 Z1413 12),(R u12 Z1413 12)⟩,⟨(R (R Z2293 u76 76) u100 100),Z6362,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨Z3563,(R (R Z7188 u75 75) u80 80),Z3563,Z3563⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R (R Z5081 u20 20) u84 84),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨Z1743,(R Z5696 u100 100),Z1743,Z1743⟩,⟨(R u116 Z2589 116),Z6630,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3786,Z7527,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4275,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1050,(R (R (R Z5179 u20 20) u84 84) u117 117),Z1050,Z1050⟩,⟨Z1977,(R Z6006 u68 68),Z1977,Z1977⟩,⟨(R u121 Z2959 121),(R Z6814 u68 68),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z315 7),Z4630,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u121 Z1265 121),(R Z5396 u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2188 u110 110),(R Z6206 u75 75),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3372,Z7012,Z3372,Z3372⟩⟩,⟨⟨(R u12 Z503 12),(R Z4993 u100 100),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1557,(R (R Z5565 u93 93) u127 127),Z1557,Z1557⟩,⟨Z2404,Z6420,Z2404,Z2404⟩,⟨Z3610,(R Z7223 u75 75),Z3610,Z3610⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5100 u20 20) u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1779,(R (R Z5749 u117 117) u127 127),Z1779,Z1779⟩,⟨(R u116 Z2645 116),Z6688,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3854,Z7615,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4336,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1114,(R Z5233 u93 93),Z1114,Z1114⟩,⟨(R u71 Z2018 71),Z6052,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3030 57),(R Z6849 u68 68),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z332 71),Z4702,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1328,Z5433,Z1328,Z1328⟩,⟨(R Z2237 u75 75),Z6252,(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨Z3433,Z7055,Z3433,Z3433⟩⟩,⟨⟨(R u12 Z561 12),(R Z5025 u117 117),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R u64 Z1615 64),(R Z5616 u127 127),(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨Z2449,Z6492,Z2449,Z2449⟩,⟨Z3677,(R Z7275 u75 75),Z3677,Z3677⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5120 u20 20) u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1823,Z5800,Z1823,Z1823⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6735 u68 68),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨(R (R Z4052 u20 20) u84 84),Z7750,(R (R Z4052 u20 20) u84 84),(R (R Z4052 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4467 u127 127),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u7 Z1146 7),(R Z5288 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u120 Z2070 120),Z6106,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u116 Z3117 116),(R Z6875 u68 68),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R (R Z386 u68 68) u80 80),(R (R Z4914 u20 20) u84 84),(R (R Z386 u68 68) u80 80),(R (R Z386 u68 68) u80 80)⟩,⟨Z1374,(R Z5484 u117 117),Z1374,Z1374⟩,⟨Z2254,(R Z6316 u80 80),Z2254,Z2254⟩,⟨Z3503,Z7130,Z3503,Z3503⟩⟩,⟨⟨Z625,(R (R Z5063 u20 20) u84 84),Z625,Z625⟩,⟨(R u65 Z1689 65),(R Z5661 u100 100),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2512 57),Z6572,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3735,(R Z7446 u80 80),Z3735,Z3735⟩⟩,⟨⟨Z895,(R (R Z5138 u20 20) u84 84),Z895,Z895⟩,⟨Z1893,Z5841,Z1893,Z1893⟩,⟨(R Z2848 u56 56),(R (R Z6753 u68 68) u75 75),(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨(R (R Z4132 u20 20) u84 84),Z7814,(R (R Z4132 u20 20) u84 84),(R (R Z4132 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z4176 u20 20) u84 84) u117 117),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z964 u84 84),(R (R (R Z5164 u20 20) u84 84) u127 127),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5978 u68 68),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u57 Z2947 57),(R Z6794 u68 68),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z291,Z4591,Z291,Z291⟩,⟨Z1210,(R Z5361 u100 100),Z1210,Z1210⟩,⟨(R (R Z2157 u46 46) u58 58),(R (R Z6174 u75 75) u80 80),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3320,Z6931,Z3320,Z3320⟩⟩,⟨⟨Z476,(R Z4962 u117 117),Z476,Z476⟩,⟨Z1433,(R Z5537 u93 93),Z1433,Z1433⟩,⟨(R (R Z2316 u46 46) u61 61),Z6374,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3569,(R (R Z7195 u75 75) u80 80),Z3569,Z3569⟩⟩,⟨⟨(R (R (R Z704 u80 80) u94 94) u110 110),(R (R Z5086 u20 20) u84 84),(R (R (R Z704 u80 80) u94 94) u110 110),(R (R (R Z704 u80 80) u94 94) u110 110)⟩,⟨Z1756,Z5715,Z1756,Z1756⟩,⟨(R u116 Z2599 116),Z6638,(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3805,Z7542,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4283,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R Z5185 u20 20) u84 84),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u7 Z1987 7),(R Z6014 u68 68),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2963 121),(R Z6825 u68 68),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4646 u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u121 Z1277 121),(R Z5413 u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2204,(R Z6216 u75 75),Z2204,Z2204⟩,⟨Z3380,(R (R Z7038 u75 75) u80 80),Z3380,Z3380⟩⟩,⟨⟨(R u12 Z549 12),(R Z5000 u100 100),(R u12 Z549 12),(R u12 Z549 12)⟩,⟨Z1577,(R (R Z5580 u93 93) u127 127),Z1577,Z1577⟩,⟨Z2415,Z6436,Z2415,Z2415⟩,⟨Z3642,(R Z7248 u75 75),Z3642,Z3642⟩⟩,⟨⟨(R u12 Z759 12),(R (R (R Z5105 u20 20) u84 84) u93 93),(R u12 Z759 12),(R u12 Z759 12)⟩,⟨Z1790,Z5768,Z1790,Z1790⟩,⟨(R u116 Z2649 116),(R Z6715 u68 68),(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3862,Z7705,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4356 u117 117),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1124 u94 94),(R Z5249 u100 100),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u71 Z2023 71),Z6068,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3034 57),(R Z6856 u68 68),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4720 u117 117) u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1339 u94 94),(R Z5439 u117 117),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R Z2241 u75 75),Z6268,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3447,Z7061,Z3447,Z3447⟩⟩,⟨⟨(R u12 Z565 12),(R Z5035 u127 127),(R u12 Z565 12),(R u12 Z565 12)⟩,⟨Z1637,(R Z5628 u117 117),Z1637,Z1637⟩,⟨(R Z2453 u127 127),Z6506,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3696,(R Z7287 u75 75),Z3696,Z3696⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5125 u20 20) u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1831,(R Z5812 u117 117),Z1831,Z1831⟩,⟨(R Z2745 u61 61),(R Z6740 u68 68),(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z4084,Z7760,Z4084,Z4084⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4486 u100 100),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1161 71),Z5301,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2078 u100 100),Z6114,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u126 Z3204 126),(R Z6884 u75 75),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4919 u20 20) u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1390 u75 75),(R (R Z5505 u117 117) u127 127),(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨(R u12 Z2258 12),(R Z6324 u80 80),(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3519,Z7145,Z3519,Z3519⟩⟩,⟨⟨(R Z646 u93 93),(R (R Z5067 u20 20) u84 84),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u65 Z1698 65),(R (R Z5668 u100 100) u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2541 121),Z6584,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3741,(R Z7457 u80 80),Z3741,Z3741⟩⟩,⟨⟨Z908,(R (R (R Z5144 u20 20) u84 84) u117 117),Z908,Z908⟩,⟨Z1898,(R (R Z5849 u117 117) u127 127),Z1898,Z1898⟩,⟨(R (R Z2877 u117 117) u127 127),(R (R Z6757 u68 68) u75 75),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,⟨(R (R Z4140 u20 20) u84 84),Z7843,(R (R Z4140 u20 20) u84 84),(R (R Z4140 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4188 u20 20) u84 84) u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z969,(R (R Z5170 u20 20) u84 84),Z969,Z969⟩,⟨Z1957,(R Z5988 u68 68),Z1957,Z1957⟩,⟨(R u121 Z2951 121),(R Z6799 u68 68),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z296,Z4596,Z296,Z296⟩,⟨(R u120 Z1223 120),Z5371,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z6188 u75 75),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3325,(R Z6939 u80 80),Z3325,Z3325⟩⟩,⟨⟨Z486,(R (R Z4975 u93 93) u117 117),Z486,Z486⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5550 u93 93) u127 127),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2334,Z6384,Z2334,Z2334⟩,⟨Z3589,(R Z7203 u75 75),Z3589,Z3589⟩⟩,⟨⟨(R u7 Z713 7),(R (R (R Z5090 u20 20) u84 84) u100 100),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1760 u100 100),(R Z5731 u127 127),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2613,Z6650,Z2613,Z2613⟩,⟨Z3823,Z7557,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4310 u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1079,(R (R (R Z5192 u20 20) u84 84) u127 127),Z1079,Z1079⟩,⟨(R u7 Z1995 7),(R Z6028 u68 68),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6835 u68 68),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z324 71),Z4666,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1296,(R Z5421 u93 93),Z1296,Z1296⟩,⟨Z2212,(R Z6224 u75 75),Z2212,Z2212⟩,⟨Z3386,(R Z7045 u75 75),Z3386,Z3386⟩⟩,⟨⟨(R u12 Z553 12),Z5010,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1585,(R Z5588 u100 100),Z1585,Z1585⟩,⟨Z2428,Z6456,Z2428,Z2428⟩,⟨Z3649,(R Z7253 u75 75),Z3649,Z3649⟩⟩,⟨⟨(R u12 Z777 12),(R (R (R (R Z5111 u20 20) u84 84) u93 93) u117 117),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R Z1813 u100 100),(R Z5782 u127 127),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2665,(R Z6720 u68 68),Z2665,Z2665⟩,⟨Z3868,Z7723,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4387 u93 93),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1129,Z5259,Z1129,Z1129⟩,⟨Z2052,Z6076,Z2052,Z2052⟩,⟨(R u121 Z3058 121),(R Z6860 u68 68),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4906 u20 20) u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1355,Z5454,Z1355,Z1355⟩,⟨Z2245,Z6284,Z2245,Z2245⟩,⟨Z3471,(R Z7073 u80 80),Z3471,Z3471⟩⟩,⟨⟨Z603,(R Z5052 u117 117),Z603,Z603⟩,⟨(R (R Z1657 u80 80) u128 128),Z5636,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨Z2463,Z6516,Z2463,Z2463⟩,⟨Z3712,(R Z7299 u80 80),Z3712,Z3712⟩⟩,⟨⟨(R u65 Z856 65),(R (R (R Z5129 u20 20) u84 84) u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1842 u52 52),Z5818,(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u126 Z2815 126),(R Z6744 u68 68),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨(R Z4120 u127 127),Z7778,(R Z4120 u127 127),(R Z4120 u127 127)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4514,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1169 71),(R Z5312 u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2095 57),Z6132,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u64 Z3221 64),Z6893,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4925 u100 100),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1394,(R Z5512 u93 93),Z1394,Z1394⟩,⟨(R u12 Z2262 12),(R Z6334 u80 80),(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3527,Z7153,Z3527,Z3527⟩⟩,⟨⟨(R Z651 u93 93),(R (R (R Z5072 u20 20) u84 84) u127 127),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u65 Z1704 65),(R Z5673 u100 100),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2556 u117 117),Z6602,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3763,(R Z7465 u80 80),Z3763,Z3763⟩⟩,⟨⟨(R Z912 u84 84),(R (R Z5149 u20 20) u84 84),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1919,(R Z5868 u127 127),Z1919,Z1919⟩,⟨(R u120 (R u116 Z2911 116) 120),(R (R Z6761 u68 68) u75 75),(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩,(R (R Z4150 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4239 u117 117),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1044,(R (R (R Z5174 u20 20) u84 84) u117 117),Z1044,Z1044⟩,⟨(R Z1972 u110 110),(R Z5998 u68 68),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u121 Z2955 121),(R Z6808 u68 68),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4619 u127 127),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1235,Z5380,Z1235,Z1235⟩,⟨Z2177,(R Z6198 u75 75),Z2177,Z2177⟩,⟨Z3331,Z6993,Z3331,Z3331⟩⟩,⟨⟨(R Z490 u76 76),Z4983,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5559 u93 93),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2345 u110 110),Z6404,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3595,(R Z7211 u75 75),Z3595,Z3595⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5095 u20 20) u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1764 u100 100),Z5741,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R Z2637 u52 52),Z6664,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3833,Z7607,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4319,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5221 u127 127),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u71 Z2010 71),Z6040,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z3020 57),(R Z6843 u68 68),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4679 u117 117),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1314 u30 30) u58 58),(R (R Z5427 u93 93) u117 117),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2221,(R Z6236 u80 80),Z2221,Z2221⟩,⟨Z3425,(R Z7049 u75 75),Z3425,Z3425⟩⟩,⟨⟨(R u12 Z557 12),(R Z5017 u117 117),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R Z1604 u127 127),Z5602,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2434,Z6472,Z2434,Z2434⟩,⟨Z3663,(R Z7268 u75 75),Z3663,Z3663⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5116 u20 20) u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1817,(R Z5792 u117 117),Z1817,Z1817⟩,⟨(R u120 (R u116 Z2703 116) 120),(R (R Z6731 u68 68) u75 75),(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,⟨Z3885,Z7743,Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4415 u93 93),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1139 7),(R Z5267 u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2056 u56 56),Z6092,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨Z3071,(R Z6866 u68 68),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4910 u20 20) u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1364,Z5467,Z1364,Z1364⟩,⟨Z2250,(R Z6304 u80 80),Z2250,Z2250⟩,⟨Z3489,(R Z7078 u80 80),Z3489,Z3489⟩⟩,⟨⟨Z615,(R (R Z5058 u20 20) u84 84),Z615,Z615⟩,⟨(R u1 Z1666 1),(R Z5648 u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R (R Z2504 u80 80) u110 110) u128 128),Z6534,(R (R (R Z2504 u80 80) u110 110) u128 128),(R (R (R Z2504 u80 80) u110 110) u128 128)⟩,⟨Z3718,(R Z7407 u80 80),Z3718,Z3718⟩⟩,⟨⟨Z871,(R (R (R Z5133 u20 20) u84 84) u100 100),Z871,Z871⟩,⟨Z1876,(R Z5831 u127 127),Z1876,Z1876⟩,⟨Z2836,(R (R (R Z6749 u68 68) u75 75) u80 80),Z2836,Z2836⟩,⟨(R (R Z4126 u20 20) u84 84),Z7798,(R (R Z4126 u20 20) u84 84),(R (R Z4126 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨Z269,Z4531,Z269,Z269⟩,⟨(R u71 Z1175 71),(R (R Z5339 u93 93) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2119 121),Z6142,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u64 (R u62 Z3267 62) 64),(R Z6903 u75 75),(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨(R Z436 u75 75),Z4941,(R Z436 u75 75),(R Z436 u75 75)⟩,⟨(R u12 Z1404 12),(R (R Z5517 u93 93) u117 117),(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨Z2280,(R Z6348 u80 80),Z2280,Z2280⟩,⟨Z3546,Z7159,Z3546,Z3546⟩⟩,⟨⟨Z657,(R (R Z5077 u20 20) u84 84),Z657,Z657⟩,⟨Z1724,(R Z5685 u100 100),Z1724,Z1724⟩,⟨(R (R Z2584 u52 52) u58 58),Z6614,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3780,(R Z7480 u80 80),Z3780,Z3780⟩⟩,⟨⟨(R Z916 u84 84),(R (R Z5155 u20 20) u84 84),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨(R Z1923 u117 117),(R Z5960 u68 68),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u120 Z2920 120),(R (R Z6780 u68 68) u80 80),(R u120 Z2920 120),(R u120 Z2920 120)⟩,(R (R Z4160 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4168 u20 20) u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z943,(R (R Z5160 u20 20) u84 84),Z943,Z943⟩,⟨Z1937,(R (R Z5972 u68 68) u80 80),Z1937,Z1937⟩,⟨(R u57 Z2941 57),(R (R Z6788 u68 68) u80 80),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z288,Z4566,Z288,Z288⟩,⟨(R Z1206 u56 56),(R Z5351 u127 127),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2131,Z6160,Z2131,Z2131⟩,⟨Z3317,Z6923,Z3317,Z3317⟩⟩,⟨⟨Z459,Z4953,Z459,Z459⟩,⟨Z1421,(R (R Z5530 u93 93) u100 100),Z1421,Z1421⟩,⟨(R (R Z2294 u76 76) u100 100),Z6368,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3564,(R (R Z7192 u75 75) u80 80),Z3564,Z3564⟩⟩,⟨⟨(R (R (R Z701 u80 80) u94 94) u110 110),(R (R Z5082 u20 20) u84 84),(R (R (R Z701 u80 80) u94 94) u110 110),(R (R (R Z701 u80 80) u94 94) u110 110)⟩,⟨Z1744,(R (R (R Z5704 u100 100) u117 117) u127 127),Z1744,Z1744⟩,⟨(R u116 Z2590 116),Z6632,(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3787,Z7528,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4276,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1070 u93 93),(R (R Z5181 u20 20) u84 84),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u7 Z1981 7),(R Z6008 u68 68),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2960 121),(R Z6818 u68 68),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z316 7),Z4631,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u121 Z1270 121),Z5401,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2189,(R Z6208 u75 75),Z2189,Z2189⟩,⟨Z3373,Z7018,Z3373,Z3373⟩⟩,⟨⟨Z519,(R Z4994 u100 100),Z519,Z519⟩,⟨Z1560,(R (R Z5571 u93 93) u127 127),Z1560,Z1560⟩,⟨Z2407,Z6424,Z2407,Z2407⟩,⟨Z3613,(R Z7227 u75 75),Z3613,Z3613⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5101 u20 20) u84 84) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1787,(R Z5752 u127 127),Z1787,Z1787⟩,⟨(R u116 Z2646 116),Z6700,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3858,Z7623,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4340,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1115,(R (R Z5234 u93 93) u127 127),Z1115,Z1115⟩,⟨(R u71 Z2019 71),Z6056,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3031 57),(R Z6851 u68 68),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4706 u127 127),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1336 u94 94),Z5434,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R Z2238 u75 75),Z6256,(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨Z3441,Z7056,Z3441,Z3441⟩⟩,⟨⟨(R u12 Z562 12),Z5027,(R u12 Z562 12),(R u12 Z562 12)⟩,⟨(R u64 Z1616 64),Z5623,(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R Z2450 u127 127),Z6496,(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3689,(R Z7279 u75 75),Z3689,Z3689⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5121 u20 20) u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1825,(R Z5801 u127 127),Z1825,Z1825⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6737 u68 68),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z4060,Z7751,Z4060,Z4060⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4470 u100 100),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1148 7),Z5290,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2071,Z6108,Z2071,Z2071⟩,⟨(R Z3120 u128 128),(R Z6877 u68 68),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z387,(R (R Z4915 u20 20) u84 84),Z387,Z387⟩,⟨Z1378,(R Z5487 u127 127),Z1378,Z1378⟩,⟨(R u12 Z2255 12),(R Z6318 u80 80),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3505,Z7132,Z3505,Z3505⟩⟩,⟨⟨Z626,(R (R Z5064 u20 20) u84 84),Z626,Z626⟩,⟨(R u65 Z1692 65),(R (R Z5662 u100 100) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2515 57),Z6574,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3737,(R Z7448 u80 80),Z3737,Z3737⟩⟩,⟨⟨Z897,(R (R Z5140 u20 20) u84 84),Z897,Z897⟩,⟨Z1894,(R Z5842 u127 127),Z1894,Z1894⟩,⟨(R Z2850 u56 56),(R (R Z6754 u68 68) u75 75),(R Z2850 u56 56),(R Z2850 u56 56)⟩,⟨(R (R (R Z4136 u20 20) u84 84) u93 93),Z7823,(R (R (R Z4136 u20 20) u84 84) u93 93),(R (R (R Z4136 u20 20) u84 84) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4182 u20 20) u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z966 u84 84),(R (R Z5165 u20 20) u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1951,(R Z5980 u68 68),Z1951,Z1951⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6795 u68 68),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z293,Z4592,Z293,Z293⟩,⟨(R u120 Z1212 120),(R (R Z5362 u100 100) u127 127),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R (R Z2159 u46 46) u58 58),(R (R Z6176 u75 75) u80 80),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3321,(R Z6934 u80 80),Z3321,Z3321⟩⟩,⟨⟨Z483,(R Z4965 u127 127),Z483,Z483⟩,⟨(R (R Z1441 u76 76) u84 84),(R (R Z5538 u93 93) u117 117),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6376,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3570,(R (R Z7197 u75 75) u80 80),Z3570,Z3570⟩⟩,⟨⟨Z705,(R (R (R Z5087 u20 20) u84 84) u127 127),Z705,Z705⟩,⟨Z1757,(R Z5716 u127 127),Z1757,Z1757⟩,⟨(R u116 Z2602 116),Z6640,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3806,Z7547,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4284,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R (R Z5186 u20 20) u84 84) u127 127),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u7 Z1990 7),(R Z6016 u68 68),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2964 121),(R Z6831 u68 68),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4648 u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1282 u93 93),(R Z5417 u127 127),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2207,(R Z6218 u75 75),Z2207,Z2207⟩,⟨Z3382,(R Z7041 u75 75),Z3382,Z3382⟩⟩,⟨⟨(R u12 Z550 12),(R (R Z5001 u100 100) u127 127),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1578,(R (R Z5582 u93 93) u117 117),Z1578,Z1578⟩,⟨Z2423,Z6440,Z2423,Z2423⟩,⟨Z3644,(R Z7249 u75 75),Z3644,Z3644⟩⟩,⟨⟨(R u12 Z770 12),(R (R (R Z5107 u20 20) u84 84) u93 93),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1791,Z5772,Z1791,Z1791⟩,⟨Z2655,(R (R Z6716 u68 68) u80 80),Z2655,Z2655⟩,⟨Z3863,Z7707,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4366 u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1126 u94 94),(R Z5256 u100 100),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2024,Z6070,Z2024,Z2024⟩,⟨(R u121 Z3046 121),(R Z6857 u68 68),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4731 u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1340 u94 94),(R Z5442 u127 127),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2242,Z6272,Z2242,Z2242⟩,⟨Z3456,Z7063,Z3456,Z3456⟩⟩,⟨⟨(R u12 Z566 12),Z5040,(R u12 Z566 12),(R u12 Z566 12)⟩,⟨(R (R Z1654 u94 94) u128 128),Z5630,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2454,Z6508,Z2454,Z2454⟩,⟨Z3707,(R Z7289 u75 75),Z3707,Z3707⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5126 u20 20) u84 84) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1833,(R (R Z5813 u117 117) u127 127),Z1833,Z1833⟩,⟨(R u126 (R u120 Z2809 120) 126),(R Z6741 u68 68),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,⟨Z4092,Z7769,Z4092,Z4092⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4490 u100 100),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1163 71),(R Z5302 u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2083,Z6120,Z2083,Z2083⟩,⟨(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),(R Z6886 u80 80),(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128)⟩⟩,⟨⟨(R u1 Z404 1),(R (R (R Z4920 u20 20) u84 84) u127 127),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R Z1391 u75 75),(R Z5508 u127 127),(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨Z2259,(R Z6328 u80 80),Z2259,Z2259⟩,⟨Z3521,Z7146,Z3521,Z3521⟩⟩,⟨⟨Z647,(R (R Z5068 u20 20) u84 84),Z647,Z647⟩,⟨(R u65 Z1700 65),(R Z5670 u100 100),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2542 121),Z6588,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3750,(R Z7461 u80 80),Z3750,Z3750⟩⟩,⟨⟨Z909,(R (R Z5146 u20 20) u84 84),Z909,Z909⟩,⟨Z1899,(R Z5852 u127 127),Z1899,Z1899⟩,⟨(R u120 (R u116 Z2905 116) 120),(R (R Z6758 u68 68) u75 75),(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩,(R (R (R Z4142 u20 20) u84 84) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4201,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1023,(R (R (R Z5171 u20 20) u84 84) u127 127),Z1023,Z1023⟩,⟨Z1960,(R Z5990 u68 68),Z1960,Z1960⟩,⟨(R u121 Z2952 121),(R Z6801 u68 68),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z297,Z4602,Z297,Z297⟩,⟨(R u120 Z1224 120),(R Z5372 u127 127),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2164,(R Z6192 u75 75),Z2164,Z2164⟩,⟨Z3326,Z6955,Z3326,Z3326⟩⟩,⟨⟨(R Z487 u76 76),(R Z4977 u93 93),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R (R Z1446 u76 76) u84 84),(R Z5551 u93 93),(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨Z2336,Z6386,Z2336,Z2336⟩,⟨Z3591,(R Z7204 u75 75),Z3591,Z3591⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z5091 u20 20) u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1761 u100 100),Z5732,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2632,Z6652,Z2632,Z2632⟩,⟨Z3824,Z7561,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4311 u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1082,Z5206,Z1082,Z1082⟩,⟨(R u7 Z1996 7),Z6032,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6839 u68 68),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u71 Z325 71),Z4667,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5422 u93 93),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2216,(R Z6230 u75 75),Z2216,Z2216⟩,⟨Z3388,(R Z7046 u75 75),Z3388,Z3388⟩⟩,⟨⟨(R u12 Z554 12),(R Z5011 u127 127),(R u12 Z554 12),(R u12 Z554 12)⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z5589 u100 100),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨Z2429,Z6460,Z2429,Z2429⟩,⟨Z3651,(R Z7261 u75 75),Z3651,Z3651⟩⟩,⟨⟨Z782,(R (R (R Z5113 u20 20) u84 84) u93 93),Z782,Z782⟩,⟨(R Z1814 u100 100),(R (R Z5785 u117 117) u127 127),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u120 (R u116 Z2693 116) 120),(R Z6723 u68 68),(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,⟨Z3875,Z7729,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4391 u93 93),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1132 7),Z5262,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2053 u56 56),Z6080,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 Z3059 121),(R Z6862 u68 68),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z341 7),(R (R (R Z4907 u20 20) u84 84) u93 93),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1358,Z5462,Z1358,Z1358⟩,⟨(R u12 Z2246 12),Z6292,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3473,(R Z7074 u80 80),Z3473,Z3473⟩⟩,⟨⟨Z605,(R (R Z5053 u117 117) u127 127),Z605,Z605⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),(R Z5637 u127 127),(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,⟨Z2485,Z6520,Z2485,Z2485⟩,⟨Z3713,(R Z7300 u80 80),Z3713,Z3713⟩⟩,⟨⟨Z859,(R (R (R Z5130 u20 20) u84 84) u100 100),Z859,Z859⟩,⟨(R Z1843 u52 52),Z5821,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u126 Z2816 126),(R Z6745 u68 68),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨(R (R Z4121 u20 20) u84 84),Z7779,(R (R Z4121 u20 20) u84 84),(R (R Z4121 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨Z247,Z4518,Z247,Z247⟩,⟨(R u71 Z1171 71),Z5317,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2112 121),Z6136,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3231,Z6894,Z3231,Z3231⟩⟩,⟨⟨(R u65 Z422 65),Z4929,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u12 Z1397 12),(R Z5513 u93 93),(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨Z2269,(R Z6336 u80 80),Z2269,Z2269⟩,⟨Z3531,Z7154,Z3531,Z3531⟩⟩,⟨⟨Z652,(R (R Z5073 u20 20) u84 84),Z652,Z652⟩,⟨Z1706,(R Z5678 u100 100),Z1706,Z1706⟩,⟨Z2560,Z6604,Z2560,Z2560⟩,⟨Z3775,(R Z7469 u80 80),Z3775,Z3775⟩⟩,⟨⟨(R Z913 u84 84),(R (R Z5150 u20 20) u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1920 u117 117),(R (R Z5871 u117 117) u127 127),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u120 Z2914 120),(R (R Z6764 u68 68) u80 80),(R u120 Z2914 120),(R u120 Z2914 120)⟩,(R (R Z4152 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4252 u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1046,(R (R Z5176 u20 20) u84 84),Z1046,Z1046⟩,⟨(R Z1974 u110 110),(R Z6000 u68 68),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u121 Z2956 121),(R Z6810 u68 68),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4620 u127 127),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u57 Z1239 57),(R Z5381 u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2183 u110 110),(R Z6200 u75 75),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3333,Z6995,Z3333,Z3333⟩⟩,⟨⟨Z491,Z4989,Z491,Z491⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5561 u93 93),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2346 u110 110),Z6408,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3596,(R Z7217 u75 75),Z3596,Z3596⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5096 u20 20) u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1765,(R Z5742 u127 127),Z1765,Z1765⟩,⟨(R u116 Z2640 116),Z6672,(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3835,Z7608,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4322 u100 100),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1103,(R Z5222 u93 93),Z1103,Z1103⟩,⟨(R u71 Z2012 71),(R Z6044 u80 80),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3021 57),(R Z6844 u68 68),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z329 71),Z4686,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1316,(R Z5429 u93 93),Z1316,Z1316⟩,⟨Z2223,Z6240,Z2223,Z2223⟩,⟨Z3427,(R Z7050 u75 75),Z3427,Z3427⟩⟩,⟨⟨(R u12 Z558 12),Z5019,(R u12 Z558 12),(R u12 Z558 12)⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5607 u127 127),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2438,Z6476,Z2438,Z2438⟩,⟨Z3666,(R Z7269 u75 75),Z3666,Z3666⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5117 u20 20) u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1819,Z5794,Z1819,Z1819⟩,⟨(R u116 (R (R Z2716 u84 84) u100 100) 116),(R Z6732 u68 68),(R u116 (R (R Z2716 u84 84) u100 100) 116),(R u116 (R (R Z2716 u84 84) u100 100) 116)⟩,⟨Z3886,Z7744,Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4420 u93 93) u127 127),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1141 7),Z5275,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2058,Z6100,Z2058,Z2058⟩,⟨(R (R Z3095 u52 52) u58 58),(R Z6868 u68 68),(R (R Z3095 u52 52) u58 58),(R (R Z3095 u52 52) u58 58)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4911 u20 20) u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1365,Z5468,Z1365,Z1365⟩,⟨(R u12 Z2251 12),(R Z6308 u80 80),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3498,(R Z7079 u80 80),Z3498,Z3498⟩⟩,⟨⟨Z620,(R (R (R Z5059 u20 20) u84 84) u93 93),Z620,Z620⟩,⟨(R u1 Z1672 1),(R (R Z5649 u117 117) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2505 u80 80) u128 128),Z6544,(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,⟨Z3719,(R Z7413 u80 80),Z3719,Z3719⟩⟩,⟨⟨Z873,(R (R (R (R Z5134 u20 20) u84 84) u100 100) u117 117),Z873,Z873⟩,⟨Z1879,(R Z5833 u117 117),Z1879,Z1879⟩,⟨Z2837,(R (R Z6750 u68 68) u75 75),Z2837,Z2837⟩,⟨(R (R Z4127 u20 20) u84 84),Z7799,(R (R Z4127 u20 20) u84 84),(R (R Z4127 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨Z270,(R Z4539 u117 117),Z270,Z270⟩,⟨Z1177,Z5345,Z1177,Z1177⟩,⟨(R u121 Z2121 121),Z6144,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u64 (R u62 Z3268 62) 64),(R Z6905 u75 75),(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨Z440,Z4947,Z440,Z440⟩,⟨(R u12 Z1406 12),(R (R Z5520 u93 93) u127 127),(R u12 Z1406 12),(R u12 Z1406 12)⟩,⟨(R Z2289 u100 100),Z6352,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3547,Z7163,Z3547,Z3547⟩⟩,⟨⟨Z663,(R (R Z5078 u20 20) u84 84),Z663,Z663⟩,⟨Z1726,(R (R Z5686 u100 100) u127 127),Z1726,Z1726⟩,⟨(R (R Z2585 u54 54) u58 58),Z6616,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3782,(R Z7483 u80 80),Z3782,Z3782⟩⟩,⟨⟨Z917,(R (R (R Z5156 u20 20) u84 84) u127 127),Z917,Z917⟩,⟨Z1924,(R (R Z5962 u68 68) u75 75),Z1924,Z1924⟩,⟨(R u120 (R u116 Z2923 116) 120),(R (R Z6783 u68 68) u80 80),(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩,(R (R Z4162 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4170 u20 20) u84 84),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z958,(R (R (R Z5161 u20 20) u84 84) u117 117),Z958,Z958⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5974 u68 68),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u57 Z2945 57),(R (R Z6789 u68 68) u80 80),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z289,(R Z4587 u127 127),Z289,Z289⟩,⟨(R (R Z1207 u20 20) u56 56),(R Z5353 u100 100),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨Z2136,Z6168,Z2136,Z2136⟩,⟨Z3318,Z6924,Z3318,Z3318⟩⟩,⟨⟨Z472,Z4956,Z472,Z472⟩,⟨Z1424,(R (R (R Z5531 u93 93) u100 100) u127 127),Z1424,Z1424⟩,⟨Z2295,Z6370,Z2295,Z2295⟩,⟨Z3566,(R (R Z7193 u75 75) u80 80),Z3566,Z3566⟩⟩,⟨⟨(R (R (R Z702 u80 80) u94 94) u110 110),(R (R Z5083 u20 20) u84 84),(R (R (R Z702 u80 80) u94 94) u110 110),(R (R (R Z702 u80 80) u94 94) u110 110)⟩,⟨Z1746,(R (R Z5707 u100 100) u127 127),Z1746,Z1746⟩,⟨Z2596,Z6634,Z2596,Z2596⟩,⟨Z3801,Z7539,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4279,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1072 u117 117),(R (R (R Z5182 u20 20) u84 84) u127 127),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u7 Z1984 7),(R Z6010 u68 68),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2961 121),(R Z6819 u68 68),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4635 u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u121 Z1271 121),(R Z5402 u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2196,(R Z6212 u75 75),Z2196,Z2196⟩,⟨Z3375,Z7026,Z3375,Z3375⟩⟩,⟨⟨(R u12 Z547 12),(R Z4997 u100 100),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1566,(R (R Z5577 u93 93) u117 117),Z1566,Z1566⟩,⟨Z2412,Z6428,Z2412,Z2412⟩,⟨Z3620,(R Z7234 u75 75),Z3620,Z3620⟩⟩,⟨⟨(R u71 Z751 71),(R (R (R Z5102 u20 20) u84 84) u93 93),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1788,Z5754,Z1788,Z1788⟩,⟨(R u116 Z2647 116),Z6708,(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3859,Z7639,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4344,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1118,(R Z5243 u117 117),Z1118,Z1118⟩,⟨(R u71 Z2021 71),Z6060,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3032 57),(R Z6852 u68 68),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z334,(R Z4707 u127 127),Z334,Z334⟩,⟨(R Z1337 u94 94),Z5435,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R Z2239 u75 75),Z6260,(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨Z3443,Z7059,Z3443,Z3443⟩⟩,⟨⟨(R u12 Z563 12),(R Z5028 u127 127),(R u12 Z563 12),(R u12 Z563 12)⟩,⟨Z1623,(R Z5624 u127 127),Z1623,Z1623⟩,⟨(R Z2451 u127 127),Z6500,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3690,(R Z7283 u75 75),Z3690,Z3690⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5122 u20 20) u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1827,(R Z5806 u127 127),Z1827,Z1827⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6738 u68 68),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z4064,Z7754,Z4064,Z4064⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4478 u100 100),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1149 7),Z5296,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u120 Z2072 120),(R Z6110 u80 80),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6878 u68 68),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4916 u20 20) u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1388 u75 75),(R Z5493 u127 127),(R Z1388 u75 75),(R Z1388 u75 75)⟩,⟨Z2256,(R Z6320 u80 80),Z2256,Z2256⟩,⟨Z3506,Z7133,Z3506,Z3506⟩⟩,⟨⟨Z629,(R (R Z5065 u20 20) u84 84),Z629,Z629⟩,⟨(R u65 Z1694 65),(R Z5663 u100 100),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2518 57),Z6576,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3738,(R Z7449 u80 80),Z3738,Z3738⟩⟩,⟨⟨Z899,(R (R Z5142 u20 20) u84 84),Z899,Z899⟩,⟨Z1895,(R Z5846 u127 127),Z1895,Z1895⟩,⟨(R u120 Z2857 120),(R (R Z6755 u68 68) u75 75),(R u120 Z2857 120),(R u120 Z2857 120)⟩,⟨(R (R Z4138 u20 20) u84 84),Z7824,(R (R Z4138 u20 20) u84 84),(R (R Z4138 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4184 u20 20) u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z967 u84 84),(R (R Z5167 u20 20) u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1954,(R Z5984 u68 68),Z1954,Z1954⟩,⟨(R u121 Z2949 121),(R Z6796 u68 68),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z294,Z4594,Z294,Z294⟩,⟨(R u120 Z1217 120),Z5363,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R Z2160 u58 58),(R Z6180 u75 75),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3322,(R Z6937 u80 80),Z3322,Z3322⟩⟩,⟨⟨Z484,(R Z4966 u93 93),Z484,Z484⟩,⟨(R Z1442 u84 84),(R Z5540 u93 93),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6380,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3572,(R (R Z7198 u75 75) u80 80),Z3572,Z3572⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z5088 u20 20) u84 84) u93 93),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1758,Z5723,Z1758,Z1758⟩,⟨Z2605,Z6642,Z2605,Z2605⟩,⟨Z3808,Z7548,Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4291,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1076,(R (R (R Z5188 u20 20) u84 84) u117 117),Z1076,Z1076⟩,⟨(R u7 Z1992 7),(R Z6018 u68 68),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6832 u68 68),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z321 71),Z4650,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1288,(R Z5418 u93 93),Z1288,Z1288⟩,⟨Z2209,(R Z6220 u75 75),Z2209,Z2209⟩,⟨Z3384,(R Z7043 u75 75),Z3384,Z3384⟩⟩,⟨⟨(R u12 Z551 12),Z5003,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1579,(R (R (R Z5583 u93 93) u117 117) u127 127),Z1579,Z1579⟩,⟨Z2425,Z6448,Z2425,Z2425⟩,⟨Z3645,(R Z7250 u75 75),Z3645,Z3645⟩⟩,⟨⟨(R u12 Z771 12),(R (R (R Z5108 u20 20) u84 84) u93 93),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1805,(R Z5773 u127 127),Z1805,Z1805⟩,⟨Z2658,(R Z6717 u68 68),Z2658,Z2658⟩,⟨Z3864,Z7708,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4371 u93 93),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1127 u94 94),(R (R Z5257 u100 100) u127 127),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2030,Z6072,Z2030,Z2030⟩,⟨(R u121 Z3047 121),(R Z6858 u68 68),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4904 u20 20) u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1341,(R Z5444 u100 100),Z1341,Z1341⟩,⟨Z2243,Z6276,Z2243,Z2243⟩,⟨Z3469,(R Z7070 u80 80),Z3469,Z3469⟩⟩,⟨⟨(R u12 Z569 12),(R Z5041 u127 127),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),(R Z5631 u127 127),(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,⟨Z2459,Z6512,Z2459,Z2459⟩,⟨Z3708,(R Z7295 u80 80),Z3708,Z3708⟩⟩,⟨⟨(R u65 Z853 65),(R (R (R Z5127 u20 20) u84 84) u100 100),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1836,(R Z5816 u127 127),Z1836,Z1836⟩,⟨(R u126 (R u120 Z2812 120) 126),(R Z6742 u68 68),(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩,⟨Z4113,Z7772,Z4113,Z4113⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4499 u100 100) u117 117),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1165 71),(R Z5308 u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2086 57),Z6124,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u64 Z3219 64),Z6889,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4923 u93 93),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R Z1392 u75 75),(R (R Z5509 u93 93) u100 100),(R Z1392 u75 75),(R Z1392 u75 75)⟩,⟨(R u12 Z2260 12),(R Z6330 u80 80),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3524,Z7147,Z3524,Z3524⟩⟩,⟨⟨(R Z649 u93 93),(R (R (R Z5069 u20 20) u84 84) u117 117),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R u65 Z1701 65),(R (R Z5671 u100 100) u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2547 121),Z6592,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3754,(R Z7463 u80 80),Z3754,Z3754⟩⟩,⟨⟨Z910,(R (R (R Z5147 u20 20) u84 84) u127 127),Z910,Z910⟩,⟨Z1908,(R Z5856 u127 127),Z1908,Z1908⟩,⟨(R u120 Z2907 120),(R (R Z6759 u68 68) u75 75),(R u120 Z2907 120),(R u120 Z2907 120)⟩,(R (R (R Z4144 u20 20) u84 84) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4211,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1032,(R (R Z5172 u20 20) u84 84),Z1032,Z1032⟩,⟨Z1963,(R Z5992 u68 68),Z1963,Z1963⟩,⟨(R u121 Z2953 121),(R Z6802 u68 68),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z298,Z4614,Z298,Z298⟩,⟨(R u120 Z1228 120),Z5375,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2166,(R Z6194 u75 75),Z2166,Z2166⟩,⟨Z3327,Z6978,Z3327,Z3327⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4978 u93 93) u127 127),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1461,(R Z5552 u93 93),Z1461,Z1461⟩,⟨(R Z2342 u110 110),Z6392,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3593,(R Z7205 u75 75),Z3593,Z3593⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5092 u20 20) u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1762 u100 100),Z5736,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R Z2634 u52 52),Z6656,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3825,Z7589,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4315 u93 93),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1088,(R Z5207 u127 127),Z1088,Z1088⟩,⟨(R u7 Z1997 7),(R Z6036 u75 75),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3018,(R Z6840 u68 68),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z326 71),(R Z4670 u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5423 u93 93),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2217,(R Z6232 u75 75),Z2217,Z2217⟩,⟨Z3390,(R Z7047 u75 75),Z3390,Z3390⟩⟩,⟨⟨(R u12 Z555 12),Z5012,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z5596 u100 100),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨Z2431,Z6464,Z2431,Z2431⟩,⟨Z3656,(R Z7265 u75 75),Z3656,Z3656⟩⟩,⟨⟨Z811,(R (R (R (R Z5114 u20 20) u84 84) u93 93) u127 127),Z811,Z811⟩,⟨(R Z1815 u100 100),(R Z5788 u127 127),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u116 Z2694 116),(R Z6725 u68 68),(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3881,Z7741,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4392 u93 93),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1135 7),(R Z5264 u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2054 u56 56),Z6082,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u121 Z3060 121),(R Z6864 u68 68),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4908 u20 20) u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1361,(R Z5463 u127 127),Z1361,Z1361⟩,⟨Z2247,(R Z6296 u80 80),Z2247,Z2247⟩,⟨Z3475,(R Z7075 u80 80),Z3475,Z3475⟩⟩,⟨⟨Z606,(R Z5056 u127 127),Z606,Z606⟩,⟨Z1659,(R Z5642 u127 127),Z1659,Z1659⟩,⟨(R (R Z2501 u110 110) u128 128),Z6524,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,⟨Z3715,Z7337,Z3715,Z3715⟩⟩,⟨⟨Z864,(R (R (R Z5131 u20 20) u84 84) u100 100),Z864,Z864⟩,⟨Z1871,(R Z5827 u127 127),Z1871,Z1871⟩,⟨(R u126 Z2818 126),(R Z6747 u68 68),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨(R (R Z4123 u20 20) u84 84),Z7787,(R (R Z4123 u20 20) u84 84),(R (R Z4123 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨Z267,Z4523,Z267,Z267⟩,⟨(R u71 Z1172 71),(R Z5326 u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2115 121),Z6138,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R Z3237 u61 61),Z6895,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R u65 Z430 65),Z4935,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1398,(R Z5514 u93 93),Z1398,Z1398⟩,⟨Z2271,(R Z6338 u80 80),Z2271,Z2271⟩,⟨Z3533,Z7155,Z3533,Z3533⟩⟩,⟨⟨Z653,(R (R Z5075 u20 20) u84 84),Z653,Z653⟩,⟨Z1712,(R (R Z5679 u100 100) u127 127),Z1712,Z1712⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6610,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3776,(R Z7470 u80 80),Z3776,Z3776⟩⟩,⟨⟨(R Z914 u84 84),(R (R Z5151 u20 20) u84 84),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R Z1921 u117 117),(R Z5956 u68 68),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u120 (R u116 Z2916 116) 120),(R Z6775 u68 68),(R u120 (R u116 Z2916 116) 120),(R u120 (R u116 Z2916 116) 120)⟩,(R (R Z4154 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4256,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1047,(R (R (R Z5177 u20 20) u84 84) u127 127),Z1047,Z1047⟩,⟨(R Z1975 u110 110),(R Z6002 u68 68),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u121 Z2957 121),(R Z6811 u68 68),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z311 7),Z4623,(R u7 Z311 7),(R u7 Z311 7)⟩,⟨(R u57 Z1242 57),(R Z5389 u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2185 u110 110),(R Z6202 u75 75),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3351,Z6996,Z3351,Z3351⟩⟩,⟨⟨(R Z492 u76 76),(R Z4990 u127 127),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1553,(R (R Z5562 u93 93) u117 117),Z1553,Z1553⟩,⟨Z2401,Z6412,Z2401,Z2401⟩,⟨Z3608,(R Z7219 u75 75),Z3608,Z3608⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5097 u20 20) u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1770,(R Z5746 u127 127),Z1770,Z1770⟩,⟨(R u116 Z2642 116),Z6674,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3839,Z7613,Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4326,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1105,(R Z5230 u93 93),Z1105,Z1105⟩,⟨(R u71 Z2013 71),Z6046,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3022 57),(R Z6845 u68 68),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z330 71),Z4687,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1317,(R (R Z5430 u93 93) u127 127),Z1317,Z1317⟩,⟨Z2226,Z6244,Z2226,Z2226⟩,⟨Z3428,(R Z7052 u75 75),Z3428,Z3428⟩⟩,⟨⟨(R u12 Z559 12),(R Z5020 u127 127),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨Z1606,Z5608,Z1606,Z1606⟩,⟨Z2440,Z6480,Z2440,Z2440⟩,⟨Z3670,(R Z7273 u75 75),Z3670,Z3670⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z5118 u20 20) u84 84),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1820,(R Z5795 u127 127),Z1820,Z1820⟩,⟨Z2735,(R (R Z6733 u68 68) u80 80),Z2735,Z2735⟩,⟨Z3947,Z7745,Z3947,Z3947⟩⟩⟩,⟨⟨⟨(R u12 Z152 12),Z4448,(R u12 Z152 12),(R u12 Z152 12)⟩,⟨(R u7 Z1143 7),(R Z5276 u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u120 Z2059 120),(R Z6102 u75 75),(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u116 Z3105 116),(R Z6869 u68 68),(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4912 u20 20) u84 84),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1368,(R Z5472 u127 127),Z1368,Z1368⟩,⟨(R u12 Z2252 12),(R Z6310 u80 80),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3500,Z7091,Z3500,Z3500⟩⟩,⟨⟨Z621,(R (R Z5060 u20 20) u84 84),Z621,Z621⟩,⟨(R u1 Z1674 1),(R Z5652 u127 127),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R (R Z2506 u80 80) u110 110) u128 128),Z6552,(R (R (R Z2506 u80 80) u110 110) u128 128),(R (R (R Z2506 u80 80) u110 110) u128 128)⟩,⟨Z3722,(R Z7444 u80 80),Z3722,Z3722⟩⟩,⟨⟨Z882,(R (R (R Z5136 u20 20) u84 84) u100 100),Z882,Z882⟩,⟨Z1885,(R (R Z5834 u117 117) u127 127),Z1885,Z1885⟩,⟨Z2839,(R (R Z6751 u68 68) u75 75),Z2839,Z2839⟩,⟨(R (R Z4128 u20 20) u84 84),Z7808,(R (R Z4128 u20 20) u84 84),(R (R Z4128 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨Z271,Z4546,Z271,Z271⟩,⟨Z1182,Z5347,Z1182,Z1182⟩,⟨(R u121 Z2123 121),Z6148,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u64 (R u62 Z3276 62) 64),(R Z6906 u75 75),(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨(R u12 Z452 12),Z4950,(R u12 Z452 12),(R u12 Z452 12)⟩,⟨Z1407,(R (R Z5524 u93 93) u100 100),Z1407,Z1407⟩,⟨(R (R Z2290 u76 76) u100 100),Z6356,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨Z3550,Z7169,Z3550,Z3550⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z5079 u20 20) u84 84),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1729,(R Z5691 u100 100),Z1729,Z1729⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6620,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3783,Z7508,Z3783,Z3783⟩⟩,⟨⟨(R Z938 u20 20),(R (R Z5157 u20 20) u84 84),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1925,(R (R Z5964 u68 68) u75 75),Z1925,Z1925⟩,⟨(R (R u120 Z2928 120) u128 128),(R (R Z6784 u68 68) u80 80),(R (R u120 Z2928 120) u128 128),(R (R u120 Z2928 120) u128 128)⟩,(R (R Z4164 u20 20) u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35520 ok35520)
