import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H4_R1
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
private def s23927 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 819740902141902876) (lf 90117) (lf 90117)) (node (lf 3422871587) (lf 891813890416492552) (lf 3422871587) (lf 3422871587)) (lf 5436432453) (lf 3547567)) (node (node (lf 9195012228) (lf 1008900880974020652) (lf 9195012228) (lf 9195012228)) (node (lf 97318390243469) (lf 7305658332095684329492) (lf 97318390243469) (lf 97318390243469)) (lf 6510272585) (lf 3244337)) (node (node (lf 14027202705) (lf 1053958868151468104) (lf 14027202705) (lf 14027202705)) (node (lf 105015777091751) (lf 1071957877524906022) (lf 105015777091751) (lf 105015777091751)) (lf 140202699612319) (lf 3342703)) (node (node (lf 18143888236565) (lf 855760903269236748) (lf 18143888236565) (lf 18143888236565)) (lf 175926222913568) (lf 140203773485231) (lf 116557561659476))) (node (node (node (lf 1204359) (lf 954848890963263516) (lf 1204359) (lf 1204359)) (node (lf 11611185315) (lf 5682263784414951669772) (lf 11611185315) (lf 11611185315)) (lf 6375989319) (lf 3260687)) (node (node (lf 702640716170477700) (lf 8634085127377715462188) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 4228243495) (lf 6494001593950499291158) (lf 4228243495) (lf 4228243495)) (lf 12691900401952093700120) (lf 3440961)) (node (node (lf 1220629) (lf 8053899336) (lf 1220629) (lf 1220629)) (node (lf 12886417590) (lf 7674728336952530599984) (lf 12886417590) (lf 12886417590)) (lf 123709890896033) (lf 3391869)) (node (node (lf 103914654638221) (lf 5682263782215928414216) (lf 103914654638221) (lf 103914654638221)) (lf 5033746499) (lf 2023603) (lf 116553870016536))) (node (node (node (lf 4630618117) (lf 1008906378532012072) (lf 4630618117) (lf 4630618117)) (node (lf 22542605918217) (lf 7231817308207136849932) (lf 22542605918217) (lf 22542605918217)) (lf 15101206735) (lf 3277083)) (node (node (lf 1433745) (lf 954863184614424630) (lf 1433745) (lf 1433745)) (node (lf 35737416605737) (lf 7674737332057157451802) (lf 35737416605737) (lf 35737416605737)) (lf 999920078253867210) (lf 3293521)) (node (node (lf 84022336846697872777953286) (lf 1008922872817385556) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 103366039781530) (lf 7305793463174249873470) (lf 103366039781530) (lf 103366039781530)) (lf 15168209060) (lf 9060286488)) (node (node (lf 4228112407) (lf 7674521149379438624776) (lf 4228112407) (lf 4228112407)) (lf 1630279) (lf 17114783927) (lf 128649974579224))) (node (node (node (lf 581639) (lf 1053962166686400552) (lf 581639) (lf 581639)) (node (lf 8633859947400709554314) (lf 936849886958714892) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 12544200348022960848916) (lf 3227943)) (node (node (lf 5435957261) (lf 8265096213702441074752) (lf 5435957261) (lf 5435957261)) (node (lf 12282388643) (lf 8781541979780278698016) (lf 12282388643) (lf 12282388643)) (lf 15101305045) (lf 3342687)) (node (node (lf 2214797333) (lf 1008926171352268890) (lf 2214797333) (lf 2214797333)) (lf 12953575583) (lf 1071985919098699946) (lf 9060679720)) (node (node (lf 53330676293661) (lf 8781388844198808289288) (lf 53330676293661) (lf 53330676293661)) (lf 44535120453641) (lf 14093884496544902398014) (lf 123153356161048)))) (node (node (node (node (lf 155659) (lf 9371810766343270563868) (lf 155659) (lf 155659)) (node (lf 12013838499) (lf 7231979435594699227144) (lf 12013838499) (lf 12013838499)) (lf 6241787917) (lf 3227913)) (node (node (lf 221195) (lf 1144008871808401452) (lf 221195) (lf 221195)) (node (lf 792728653582860428) (lf 999900282278887444) (lf 792728653582860428) (lf 792728653582860428)) (lf 5839069209) (lf 3391797)) (node (node (lf 1812111379) (lf 6845808712) (lf 1812111379) (lf 1812111379)) (node (lf 135802102669479) (lf 8781541983078813581350) (lf 135802102669479) (lf 135802102669479)) (lf 9371954918371161129118) (lf 3506547)) (node (node (lf 10478164982626875818004) (lf 101166210834470) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 106115691389089) (lf 16040730801) (lf 9060679766))) (node (node (node (lf 1335435) (lf 981870488727535644) (lf 1335435) (lf 1335435)) (node (lf 56628540153895) (lf 6272559594774731063308) (lf 56628540153895) (lf 56628540153895)) (lf 14027448519) (lf 3195157)) (node (node (lf 253969) (lf 1144008871808794668) (lf 253969) (lf 253969)) (node (lf 11879702695) (lf 891813891356016662) (lf 11879702695) (lf 11879702695)) (lf 52232909840411) (lf 3211591)) (node (node (lf 1946329093) (lf 139646433427528) (lf 1946329093) (lf 1946329093)) (node (lf 12886417590) (lf 891817192172601406) (lf 12886417590) (lf 12886417590)) (lf 123709957996704) (lf 3506557)) (node (node (lf 8117414157133615939732) (lf 7231790284410349322248) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 15235326147) (lf 135255098540210) (lf 94563771711512))) (node (node (node (lf 11074084997) (lf 954868679756480552) (lf 11074084997) (lf 11074084997)) (node (lf 1333091880732491784) (lf 7231844329804901122060) (lf 1333091880732491784) (lf 1333091880732491784)) (lf 5839167571) (lf 3391773)) (node (node (lf 1695883) (lf 1008906378935009334) (lf 1695883) (lf 1695883)) (node (lf 11215908654132681310224) (lf 7305649331493499338784) (lf 11215908654132681310224) (lf 11215908654132681310224)) (lf 6510321755) (lf 3490133)) (node (node (lf 819742003734659206) (lf 1144030862041202772) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1548445) (lf 7674737355146901635140) (lf 1548445) (lf 1548445)) (lf 13208400242012120989734) (lf 85770966990876)) (node (node (lf 10805829783) (lf 7305604282303086018568) (lf 10805829783) (lf 10805829783)) (lf 98530627489893313900199942) (lf 1007723) (lf 981901273039798296))) (node (node (node (lf 1630343) (lf 123153356161064) (lf 1630343) (lf 1630343)) (node (lf 24741897609229) (lf 7674737324360576057356) (lf 24741897609229) (lf 24741897609229)) (lf 117112082825364) (lf 3375401)) (node (node (lf 3288604689) (lf 1008911876090413120) (lf 3288604689) (lf 3288604689)) (node (lf 20669939748) (lf 7305703376888051138596) (lf 20669939748) (lf 20669939748)) (lf 53332690034775) (lf 3359079)) (node (node (lf 10404098780955983101962) (lf 1144034160576233562) (lf 10404098780955983101962) (lf 10404098780955983101962)) (lf 12819292319) (lf 1957999) (lf 116553870278663)) (node (node (lf 87046201075363972919787536) (lf 7305658325498614562824) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (lf 4899512329) (lf 140204243271902) (lf 85766739132444)))) (node (node (node (node (lf 548883) (lf 1008892084880998428) (lf 548883) (lf 548883)) (node (lf 15235080355) (lf 7674728314962298044424) (lf 15235080355) (lf 15235080355)) (lf 1695823) (lf 3178765)) (node (node (lf 1269899) (lf 8634031084182186917932) (lf 1269899) (lf 1269899)) (node (lf 1433647) (lf 7674728321559367811092) (lf 1433647) (lf 1433647)) (lf 8120868937) (lf 3522869)) (node (node (lf 12013707411) (lf 1008926169741606984) (lf 12013707411) (lf 12013707411)) (node (lf 135802505322663) (lf 7305793452179133595690) (lf 135802505322663) (lf 135802505322663)) (lf 6510338129) (lf 3408249)) (node (node (lf 88521223397525) (lf 5903588682303826657288) (lf 88521223397525) (lf 88521223397525)) (lf 106115557105825) (lf 1007699) (lf 8053899271))) (node (node (node (lf 1597603) (lf 85769960865820) (lf 1597603) (lf 1597603)) (node (lf 88859811120685952419553286) (lf 7231790286609372577804) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 14966972619) (lf 3211543)) (node (node (lf 385031) (lf 100061330079798) (lf 385031) (lf 385031)) (node (lf 12819226795) (lf 8191246163922941165590) (lf 12819226795) (lf 12819226795)) (lf 104576584816600607743361050) (lf 3342663)) (node (node (lf 85771907383428) (lf 116556286312532) (lf 85771907383428) (lf 85771907383428)) (node (lf 12684976283) (lf 936856486981271620) (lf 12684976283) (lf 12684976283)) (lf 1925347) (lf 3408255)) (node (node (lf 1302559) (lf 8781316786604770230280) (lf 1302559) (lf 1302559)) (lf 14161633475) (lf 8121147479) (lf 1053942375476805656))) (node (node (node (lf 13221601413) (lf 123151745351720) (lf 13221601413) (lf 13221601413)) (node (lf 10994736874783114616842) (lf 6493992581253686394892) (lf 10994736874783114616842) (lf 10994736874783114616842)) (lf 14295916739) (lf 3178785)) (node (node (lf 1433759) (lf 1053942376416755766) (lf 1433759) (lf 1433759)) (node (lf 106114751766673) (lf 7674593220167616217120) (lf 106114751766673) (lf 106114751766673)) (lf 794717) (lf 3359067)) (node (node (lf 819742003734659206) (lf 119854821228630) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1564735) (lf 8781560015069509140550) (lf 1564735) (lf 1564735)) (lf 109412288167125515646877738) (lf 100059182333963)) (node (node (lf 12819095707) (lf 828750301493461000) (lf 12819095707) (lf 12819095707)) (lf 113263053914246) (lf 893021) (lf 119852807929880))) (node (node (node (lf 40134926082057) (lf 819749695013699628) (lf 40134926082057) (lf 40134926082057)) (node (lf 11068532857727317475340) (lf 7231817312605183361044) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 6376054807) (lf 3244331)) (node (node (lf 10805715085) (lf 1008911877701107776) (lf 10805715085) (lf 10805715085)) (node (lf 1499191) (lf 828759099599880230) (lf 1499191) (lf 1499191)) (lf 105784551419033653416149022) (lf 3391851)) (node (node (lf 120407194837147) (lf 128650914381926) (lf 120407194837147) (lf 120407194837147)) (lf 140200551833775) (lf 13503584176538181550126) (lf 123154362794056)) (node (node (lf 864779649745649808) (lf 7305676339897124077576) (lf 864779649745649808) (lf 864779649745649808)) (lf 99740291233317385788735498) (lf 3187075) (lf 774704902646890524)))) (node (node (node (node (lf 1138821) (lf 1144000075715379228) (lf 1138821) (lf 1138821)) (node (lf 1351717) (lf 8781541966586139164680) (lf 1351717) (lf 1351717)) (lf 7449747535) (lf 3293453)) (node (node (lf 3020136461) (lf 94566053756972) (lf 3020136461) (lf 3020136461)) (node (lf 7449485359) (lf 828750302432985110) (lf 7449485359) (lf 7449485359)) (lf 6510157849) (lf 3277119)) (node (node (lf 14161207443) (lf 1144034160575987784) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651925142) (lf 909828291610361904) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 12986944728738600452128) (lf 3539321)) (node (node (lf 103914386186389) (lf 7231754255613330292744) (lf 103914386186389) (lf 103914386186389)) (lf 869299194305052832) (lf 679987) (lf 85766739034136))) (node (node (node (lf 2483101701) (lf 94562832187432) (lf 2483101701) (lf 2483101701)) (node (lf 100066766635142) (lf 8191020978444014092300) (lf 100066766635142) (lf 100066766635142)) (lf 16040845519) (lf 3326231)) (node (node (lf 81605370723245044590002182) (lf 100063611781174) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16040583343) (lf 7305631313796454940698) (lf 16040583343) (lf 16040583343)) (lf 122610245066955) (lf 3457357)) (node (node (lf 116558702747780) (lf 981901275053113428) (lf 116558702747780) (lf 116558702747780)) (node (lf 12013887643) (lf 1071965575314260038) (lf 12013887643) (lf 12013887643)) (lf 15772442787) (lf 123154362793995)) (node (node (lf 6375612447) (lf 6493929528659879837704) (lf 6375612447) (lf 6375612447)) (lf 5704851525) (lf 8523800631) (lf 116553870278680))) (node (node (node (lf 1105927) (lf 116554004594728) (lf 1105927) (lf 1105927)) (node (lf 129204227498147) (lf 7305703363693911605260) (lf 129204227498147) (lf 129204227498147)) (lf 981901281160872082) (lf 3326241)) (node (node (lf 1187857) (lf 1008911876090298432) (lf 1187857) (lf 1187857)) (node (lf 864788446912544912) (lf 7305766425083811184672) (lf 864788446912544912) (lf 864788446912544912)) (lf 761885) (lf 3490139)) (node (node (lf 18143619768329) (lf 8053899350) (lf 18143619768329) (lf 18143619768329)) (lf 96114251527134608588390430) (lf 130857656139978) (lf 123154362794024)) (node (node (lf 14966841503) (lf 8781370829800298774536) (lf 14966841503) (lf 14966841503)) (lf 44535120453701) (lf 2089087) (lf 139646433148952))) (node (node (node (lf 79791760605869320014209030) (lf 7822284272944942678060) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 97318390292621) (lf 7231844334202947633172) (lf 97318390292621) (lf 97318390292621)) (lf 6510272597) (lf 3440941)) (node (node (lf 11879456905) (lf 116554004594760) (lf 11879456905) (lf 11879456905)) (node (lf 11437512784544503578662) (lf 891813892429758502) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 123710025195679) (lf 3211631)) (node (node (lf 14698143899) (lf 693631316683603980) (lf 14698143899) (lf 14698143899)) (lf 35738356162593) (lf 16040943791) (lf 139646433034247)) (node (node (lf 1335331) (lf 7674638242969750470664) (lf 1335331) (lf 1335331)) (lf 1053955576127045770) (lf 3260675) (lf 9371720694350722990108))))) (node (node (node (node (node (lf 155653) (lf 864776895194464284) (lf 155653) (lf 155653)) (node (lf 6644097059) (lf 909828288926007304) (lf 6644097059) (lf 6644097059)) (lf 5436432397) (lf 3383707)) (node (node (lf 9664798854) (lf 94564845682732) (lf 9664798854) (lf 9664798854)) (node (lf 103915728511117) (lf 7305703368091958116372) (lf 103915728511117) (lf 103915728511117)) (lf 8120967255) (lf 3260721)) (node (node (lf 7674638256168252833928) (lf 116556286296136) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 105015777091735) (lf 7305793449980110340134) (lf 105015777091735) (lf 105015777091735)) (lf 1144037465621479630) (lf 3482023)) (node (node (lf 18143888236557) (lf 891789700288266252) (lf 18143888236557) (lf 18143888236557)) (lf 106115691421881) (lf 1144045712696787118) (lf 123154362794070))) (node (node (node (lf 1335431) (lf 9371900838335818137628) (lf 1335431) (lf 1335431)) (node (lf 11611185285) (lf 5903624713299868942348) (lf 11611185285) (lf 11611185285)) (lf 7449731143) (lf 3293455)) (node (node (lf 774698310208405636) (lf 94566053888044) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 7449468967) (lf 828753600967917590) (lf 7449468967) (lf 7449468967)) (lf 12691900407449786056728) (lf 3522881)) (node (node (lf 1946329107) (lf 139646433280072) (lf 1946329107) (lf 1946329107)) (node (lf 12886417590) (lf 7674737344151785357360) (lf 12886417590) (lf 12886417590)) (lf 123709958095056) (lf 3416479)) (node (node (lf 121506840682637) (lf 5903624711100845686792) (lf 121506840682637) (lf 121506840682637)) (lf 13356277955) (lf 1859795) (lf 5771690008))) (node (node (node (lf 4630683653) (lf 100062403674152) (lf 4630683653) (lf 4630683653)) (node (lf 26940786663433) (lf 7305604284502109274124) (lf 26940786663433) (lf 26940786663433)) (lf 15101206673) (lf 3293467)) (node (node (lf 1695889) (lf 1008906378532274230) (lf 1695889) (lf 1695889)) (node (lf 91880723694654925561987088) (lf 8781541976481743814682) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 999920078253867162) (lf 3342673)) (node (node (lf 84023517438318590189256710) (lf 9371954912317672259668) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 104465551409306) (lf 7674728344649111994430) (lf 104465551409306) (lf 104465551409306)) (lf 61029808136231) (lf 9060401176)) (node (node (lf 6375596055) (lf 8191029983444245594120) (lf 6375596055) (lf 6375596055)) (lf 56629748359235) (lf 17047675062) (lf 8053653528))) (node (node (node (lf 1122439) (lf 119854821228584) (lf 1122439) (lf 1122439)) (node (lf 1417261) (lf 1071957875780075532) (lf 1417261) (lf 1417261)) (lf 121510330671253) (lf 3260711)) (node (node (lf 2214731785) (lf 954868680964603968) (lf 2214731785) (lf 2214731785)) (node (lf 12282388627) (lf 828753601907441700) (lf 12282388627) (lf 12282388627)) (lf 15101304989) (lf 3408225)) (node (node (lf 1677893641) (lf 119854821326938) (lf 1677893641) (lf 1677893641)) (lf 17114341567) (lf 893035) (lf 9329115176)) (node (node (lf 87045020344130017658339344) (lf 6494001586253917896712) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 4899528713) (lf 140204310388959) (lf 1144037459110920216)))) (node (node (node (node (lf 286731) (lf 954848888547246108) (lf 286731) (lf 286731)) (node (lf 15235063971) (lf 7305766411889671651336) (lf 15235063971) (lf 15235063971)) (lf 7315529741) (lf 3260681)) (node (node (lf 352267) (lf 954857684774584364) (lf 352267) (lf 352267)) (node (lf 846773498580123788) (lf 1071957876316946452) (lf 846773498580123788) (lf 846773498580123788)) (lf 8120885273) (lf 3424565)) (node (node (lf 1812127763) (lf 128649974693960) (lf 1812127763) (lf 1812127763)) (node (lf 135802102669463) (lf 828759099868315690) (lf 135802102669463) (lf 135802102669463)) (lf 1144037465621381278) (lf 3539315)) (node (node (lf 10478164982626875817996) (lf 5460866824533992112136) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 106115691323553) (lf 1712305) (lf 9329115222))) (node (node (node (lf 1597579) (lf 1008892085283848220) (lf 1597579) (lf 1597579)) (node (lf 56628540203047) (lf 6493920523659648335884) (lf 56628540203047) (lf 56628540203047)) (lf 14966989007) (lf 3227925)) (node (node (lf 385041) (lf 7822284278442500816950) (lf 385041) (lf 385041)) (node (lf 12819243183) (lf 7305766419586253045782) (lf 12819243183) (lf 12819243183)) (lf 50033349713947) (lf 3227975)) (node (node (lf 5704491029) (lf 981901273039814740) (lf 5704491029) (lf 5704491029)) (node (lf 1573049) (lf 936853188446388286) (lf 1573049) (lf 1573049)) (lf 123709823778976) (lf 3539325)) (node (node (lf 8117414157133615939724) (lf 7305577260705321746440) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 13624729795) (lf 2023543) (lf 94566053412888))) (node (node (node (lf 13221568645) (lf 105561169854504) (lf 13221568645) (lf 13221568645)) (node (lf 1400875) (lf 7305631306099873546252) (lf 1400875) (lf 1400875)) (lf 6107603027) (lf 3440925)) (node (node (lf 1302663) (lf 1008906380142968886) (lf 1302663) (lf 1302663)) (node (lf 106114751783085) (lf 6494001599448057430048) (lf 106114751783085) (lf 106114751783085)) (lf 6241869909) (lf 3178841)) (node (node (lf 86871553228934) (lf 1053958869091172436) (lf 86871553228934) (lf 86871553228934)) (node (lf 12953559213) (lf 8191246189211708604484) (lf 12953559213) (lf 12953559213)) (lf 1925227) (lf 774704906874748956)) (node (node (lf 12819112095) (lf 6051252706886319079432) (lf 12819112095) (lf 12819112095)) (lf 98531217785703672605851654) (lf 1007707) (lf 1008922871206674456))) (node (node (node (lf 1122313) (lf 8053899304) (lf 1122313) (lf 1122313)) (node (lf 26941055082509) (lf 828744804740546580) (lf 26941055082509) (lf 26941055082509)) (lf 990909030104334484) (lf 3457321)) (node (node (lf 5436088337) (lf 105561170034752) (lf 5436088337) (lf 5436088337)) (node (lf 20669939732) (lf 7305766427282834440228) (lf 20669939732) (lf 20669939732)) (lf 69825498701915) (lf 3408231)) (node (node (lf 85232590831888008332066826) (lf 123153356210272) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 17114325175) (lf 69826438324327) (lf 116557561364552)) (node (node (lf 123708011454623) (lf 7674593206973476683784) (lf 123708011454623) (lf 123708011454623)) (lf 5436416009) (lf 140204243271870) (lf 954848888546983964)))) (node (node (node (node (lf 548899) (lf 85768752660508) (lf 548899) (lf 548899)) (node (lf 12013887651) (lf 8781532959386884407304) (lf 12013887651) (lf 12013887651)) (lf 5436465227) (lf 3195149)) (node (node (lf 1400971) (lf 954857687056285740) (lf 1400971) (lf 1400971)) (node (lf 3288719403) (lf 7674737328758622568468) (lf 3288719403) (lf 3288719403)) (lf 5704851481) (lf 3359031)) (node (node (lf 14161191059) (lf 119853613269064) (lf 14161191059) (lf 14161191059)) (node (lf 135802505322647) (lf 7674737340853250474026) (lf 135802505322647) (lf 135802505322647)) (lf 6510338081) (lf 3424633)) (node (node (lf 88521223397517) (lf 6051162634893771505672) (lf 88521223397517) (lf 88521223397517)) (lf 106115288670369) (lf 1007667) (lf 8053899275))) (node (node (node (lf 7158066364012550996100) (lf 1053928082765594652) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88859811120685952352403462) (lf 7305577262904345001996) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 16040714443) (lf 3227927)) (node (node (lf 385055) (lf 981884780365283382) (lf 385055) (lf 385055)) (node (lf 16040452267) (lf 8781541974282720559126) (lf 16040452267) (lf 16040452267)) (lf 122610379350219) (lf 3195211)) (node (node (lf 954848892909928580) (lf 1144030862041071700) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12819259563) (lf 909835988728627270) (lf 12819259563) (lf 12819259563)) (lf 1859779) (lf 3441023)) (node (node (lf 2214846491) (lf 5903633718300100444168) (lf 2214846491) (lf 2214846491)) (lf 15235375299) (lf 8121147447) (lf 954868679756480536))) (node (node (node (lf 11074183301) (lf 128649974579240) (lf 11074183301) (lf 11074183301)) (node (lf 10994736874783047434250) (lf 7305649320498383061004) (lf 10994736874783047434250) (lf 10994736874783047434250)) (lf 14295916691) (lf 3211553)) (node (node (lf 1695903) (lf 954868679756546112) (lf 1695903) (lf 1695903)) (node (lf 12953460909) (lf 7305676353091263610912) (lf 12953460909) (lf 12953460909)) (lf 6510321693) (lf 3391835)) (node (node (lf 18143619768341) (lf 1053965465221333078) (lf 18143619768341) (lf 18143619768341)) (node (lf 69823350956087) (lf 8781587036667273412678) (lf 69823350956087) (lf 69823350956087)) (lf 131407411962059) (lf 9060286504)) (node (node (lf 14966579355) (lf 7231844327605877866504) (lf 14966579355) (lf 14966579355)) (lf 113263053914246) (lf 208915397443676) (lf 123151745466392))) (node (node (node (lf 79790579942186610048679940) (lf 8264961094718503436332) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 11068532859376786243596) (lf 7305604288900155785236) (lf 11068532859376786243596) (lf 11068532859376786243596)) (lf 5839052823) (lf 3309867)) (node (node (lf 11879456909) (lf 105561170165824) (lf 11879456909) (lf 11879456909)) (node (lf 34638307680295) (lf 7305703377987562766374) (lf 34638307680295) (lf 34638307680295)) (lf 105785658228184424664121374) (lf 3441003)) (node (node (lf 10537361555) (lf 139646433427558) (lf 10537361555) (lf 10537361555)) (lf 140200551833759) (lf 110621361574202983892762670) (lf 6845693963)) (node (node (lf 1008894837821505680) (lf 828759097586614280) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 129207314800843) (lf 3195139) (lf 8264916049926136627228)))) (node (node (node (node (lf 1204357) (lf 954848888681562140) (lf 1204357) (lf 1204357)) (node (lf 2751766563) (lf 8191291192222633558024) (lf 2751766563) (lf 2751766563)) (lf 5302214727) (lf 3162383)) (node (node (lf 80999653353768227677749252) (lf 8265123224305089069100) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3154468903) (lf 7305631311597431685142) (lf 3154468903) (lf 3154468903)) (lf 8120967193) (lf 3309887)) (node (node (lf 12013756563) (lf 1053965465221333064) (lf 12013756563) (lf 12013756563)) (node (lf 9076626847213796245654) (lf 1071957878195994672) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 123710025212113) (lf 3187075)) (node (node (lf 103914386186381) (lf 7305541231908302716936) (lf 103914386186381) (lf 103914386186381)) (lf 869299194036617376) (lf 13651140118577370775602) (lf 954848888546885656))) (node (node (node (lf 4630585349) (lf 954857684640038952) (lf 4630585349) (lf 4630585349)) (node (lf 100067236438150) (lf 8781316788803793485836) (lf 100067236438150) (lf 100067236438150)) (lf 1712209) (lf 3162395)) (node (node (lf 1187979) (lf 1144014369366540342) (lf 1187979) (lf 1187979)) (node (lf 1450033) (lf 7674566195271317061658) (lf 1450033) (lf 1450033)) (lf 122610245066907) (lf 3490125)) (node (node (lf 30238650343447) (lf 9371927890719907987540) (lf 30238650343447) (lf 30238650343447)) (node (lf 104466222563498) (lf 936859785516154954) (lf 104466222563498) (lf 104466222563498)) (lf 1859781) (lf 85770966892568)) (node (node (lf 2080595991) (lf 828744803935240200) (lf 2080595991) (lf 2080595991)) (lf 14295802051) (lf 7986798679) (lf 5771952152))) (node (node (node (lf 73735) (lf 1144030862041055272) (lf 73735) (lf 73735)) (node (lf 15772000427) (lf 882806691430170636) (lf 15772000427) (lf 15772000427)) (lf 1744981) (lf 3195173)) (node (node (lf 1140957193) (lf 105561169920064) (lf 1140957193) (lf 1140957193)) (node (lf 1466419) (lf 7305793446681575456800) (lf 1466419) (lf 1466419)) (lf 15101305051) (lf 3244383)) (node (node (lf 2214797335) (lf 139646433280086) (lf 2214797335) (lf 2214797335)) (lf 11732696719070564040734) (lf 130857656139946) (lf 9060532264)) (node (node (lf 1318945) (lf 6125057697579801018376) (lf 1318945) (lf 1318945)) (lf 4899528773) (lf 69826438225983) (lf 1008926169741606936))) (node (node (node (lf 79174032212100) (lf 954857684640268332) (lf 79174032212100) (lf 79174032212100)) (node (lf 103915460059301) (lf 7305631310497920057364) (lf 103915460059301) (lf 103915460059301)) (lf 5839167561) (lf 3457325)) (node (node (lf 14026940553) (lf 981901273039798344) (lf 14026940553) (lf 14026940553)) (node (lf 11437512784544503578646) (lf 909828290939273254) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 140202833862863) (lf 3260783)) (node (node (lf 14698111123) (lf 747674512212148236) (lf 14698111123) (lf 14698111123)) (lf 175926223028272) (lf 17114718415) (lf 139646433034251)) (node (node (lf 2617548835) (lf 8781442887394336833544) (lf 2617548835) (lf 2617548835)) (lf 1053962173398212746) (lf 3318163) (lf 819740898920677404))))) (node (node (node (node (node (lf 286725) (lf 7822284264148849655836) (lf 286725) (lf 286725)) (node (lf 11208532131) (lf 936849886690279432) (lf 11208532131) (lf 11208532131)) (lf 5033730061) (lf 3178761)) (node (node (lf 9664798852) (lf 1053936877918814252) (lf 9664798852) (lf 9664798852)) (node (lf 103915460010125) (lf 855785094202769428) (lf 103915460010125) (lf 103915460010125)) (lf 6510272537) (lf 3309873)) (node (node (lf 1204243) (lf 1144030862041055304) (lf 1204243) (lf 1204243)) (node (lf 135802505339063) (lf 7674728331454972461094) (lf 135802505339063) (lf 135802505339063)) (lf 1008928926708908190) (lf 3359091)) (node (node (lf 15944730714125) (lf 999876091345354764) (lf 15944730714125) (lf 15944730714125)) (lf 106115691421873) (lf 1958097) (lf 9060532310))) (node (node (node (lf 1597575) (lf 1008892084881113116) (lf 1597575) (lf 1597575)) (node (lf 94569074278532) (lf 6051198665889813790732) (lf 94569074278532) (lf 94569074278532)) (lf 7449862223) (lf 3326223)) (node (node (lf 774704907479523466) (lf 1053936878858616876) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 7449600047) (lf 7305703369191469744150) (lf 7449600047) (lf 7449600047)) (lf 1794139) (lf 3547567)) (node (node (lf 1946361877) (lf 128650914381896) (lf 1946361877) (lf 1946361877)) (node (lf 12886417590) (lf 8781541988576371720240) (lf 12886417590) (lf 12886417590)) (lf 123709958095008) (lf 3441021)) (node (node (lf 6936696433977169445004) (lf 6124985639985762959368) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 13624713411) (lf 1859763) (lf 8053391384))) (node (node (node (lf 9463472261) (lf 100063611633704) (lf 9463472261) (lf 9463472261)) (node (lf 26940786647049) (lf 7674539165976971395084) (lf 26940786647049) (lf 26940786647049)) (lf 123159329751184) (lf 3326235)) (node (node (lf 1302667) (lf 1053942375477067830) (lf 1302667) (lf 1302667)) (node (lf 11215841098488869093392) (lf 6125057710773940551712) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 990912328639266970) (lf 3391829)) (node (node (lf 84023517546408279848181766) (lf 1053958868151615572) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1581245) (lf 7674737351848366751806) (lf 1581245) (lf 1581245)) (lf 13208400242012121219142) (lf 123154362794008)) (node (node (lf 6375858207) (lf 8781325793804024987656) (lf 6375858207) (lf 6375858207)) (lf 56630151028807) (lf 25233924214) (lf 139646433034264))) (node (node (node (lf 1237127) (lf 1144034160575987752) (lf 1237127) (lf 1237127)) (node (lf 26941055131685) (lf 7305766414088694906892) (lf 26941055131685) (lf 26941055131685)) (lf 120960574963908) (lf 3309863)) (node (node (lf 3288473609) (lf 8634031095177303195712) (lf 3288473609) (lf 3288473609)) (node (lf 1466531) (lf 7305658340891777351716) (lf 1466531) (lf 1466531)) (lf 14832803997) (lf 3440993)) (node (node (lf 2214797321) (lf 1053962167626055770) (lf 2214797321) (lf 2214797321)) (lf 140200686117047) (lf 7315742765) (lf 1008900880973791243)) (node (node (lf 87046200935750735069642768) (lf 828753600028393480) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 5436416069) (lf 140204310388927) (lf 8053899288)))) (node (node (node (node (lf 548875) (lf 85767678918684) (lf 548875) (lf 548875)) (node (lf 11476983971) (lf 7674701293364533772296) (lf 11476983971) (lf 11476983971)) (lf 12249124504285802479628) (lf 3293449)) (node (node (lf 614411) (lf 8265096202707324796972) (lf 614411) (lf 614411)) (node (lf 846771849111306380) (lf 7305793440084505690132) (lf 846771849111306380) (lf 846771849111306380)) (lf 6510256201) (lf 3473717)) (node (node (lf 10134659219) (lf 8053768264) (lf 10134659219) (lf 10134659219)) (node (lf 105015642841239) (lf 7305703380186586021930) (lf 105015642841239) (lf 105015642841239)) (lf 1144036915530023070) (lf 3252619)) (node (node (lf 10478164980977407000588) (lf 5534653800828964536328) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 106115557171377) (lf 15973613744) (lf 139646433148939))) (node (node (node (lf 1335443) (lf 1008892086491807772) (lf 1335443) (lf 1335443)) (node (lf 88858040197222780681601030) (lf 828743704692031500) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 16040730831) (lf 3277077)) (node (node (lf 647185) (lf 864791192066850870) (lf 647185) (lf 647185)) (node (lf 16040468655) (lf 7305793441184017317910) (lf 16040468655) (lf 16040468655)) (lf 104576584825608357357961290) (lf 3260743)) (node (node (lf 83418980732527781374738436) (lf 1008922871206690900) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12819341483) (lf 891820490707484740) (lf 12819341483) (lf 12819341483)) (lf 1859683) (lf 3359103)) (node (node (lf 8117414155484147122316) (lf 7674512142180183867400) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 14161600707) (lf 8523817079) (lf 100060390408216))) (node (node (node (lf 10000375941) (lf 5771952168) (lf 10000375941) (lf 10000375941)) (node (lf 10994466657705893576714) (lf 7674566187574735667212) (lf 10994466657705893576714) (lf 10994466657705893576714)) (lf 6107619411) (lf 3490077)) (node (node (lf 1433735) (lf 100063612026934) (lf 1433735) (lf 1433735)) (node (lf 11879702701) (lf 828753601639006240) (lf 11879702701) (lf 11879702701)) (lf 761947) (lf 3227993)) (node (node (lf 100065692762246) (lf 9371999948313946046548) (lf 100065692762246) (lf 100065692762246)) (node (lf 12953559197) (lf 8781541999571487998020) (lf 12953559197) (lf 12953559197)) (lf 61030076604459) (lf 1008892087498440732)) (node (node (lf 14966595743) (lf 6125039683181291503624) (lf 14966595743) (lf 14966595743)) (lf 98531217821735768226848774) (lf 1007725) (lf 116556286296088))) (node (node (node (lf 22541129293829) (lf 128650914381864) (lf 22541129293829) (lf 22541129293829)) (node (lf 59926672416805) (lf 7305586274501646270484) (lf 59926672416805) (lf 59926672416805)) (lf 120960574849172) (lf 3162411)) (node (node (lf 5436219409) (lf 981890279936835648) (lf 5436219409) (lf 5436219409)) (node (lf 169328146415636) (lf 7674737337554715590692) (lf 169328146415636) (lf 169328146415636)) (lf 69825498701911) (lf 3457383)) (node (node (lf 10404368998033204142090) (lf 1053965466160939104) (lf 10404368998033204142090) (lf 10404368998033204142090)) (lf 17114325167) (lf 13503516619794991923246) (lf 9060401224)) (node (node (lf 123708011454621) (lf 8781397851398063046664) (lf 123708011454621) (lf 123708011454621)) (lf 1663051) (lf 140204243140798) (lf 1008892084880736284)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1053928081825792028) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15235113123) (lf 7674737322161552801800) (lf 15235113123) (lf 15235113123)) (lf 5436465223) (lf 3244301)) (node (node (lf 1663115) (lf 1008900880974135340) (lf 1663115) (lf 1663115)) (node (lf 3288719399) (lf 7674755343157132083220) (lf 3288719399) (lf 3288719399)) (lf 8120868889) (lf 3522871)) (node (node (lf 10403111059) (lf 1053962166686400584) (lf 10403111059) (lf 10403111059)) (node (lf 7010591510958326464662) (lf 855785096081817648) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 53332689952801) (lf 3449251)) (node (node (lf 121506840682651) (lf 6124949611188743929864) (lf 121506840682651) (lf 121506840682651)) (lf 869299194305118384) (lf 811091) (lf 9329115238))) (node (node (node (lf 872488965) (lf 9371999917527620468764) (lf 872488965) (lf 872488965)) (node (lf 819750800901554310) (lf 7453151215494289850380) (lf 819750800901554310) (lf 819750800901554310)) (lf 14966972615) (lf 3277079)) (node (node (lf 647199) (lf 1008906378532159542) (lf 647199) (lf 647199)) (node (lf 12819226791) (lf 828750302701420570) (lf 12819226791) (lf 12819226791)) (lf 122610379350171) (lf 3260747)) (node (node (lf 116558702747794) (lf 8265123246295321624660) (lf 116558702747794) (lf 116558702747794)) (node (lf 12819259547) (lf 936857586492899398) (lf 12819259547) (lf 12819259547)) (lf 1859747) (lf 3473791)) (node (node (lf 2214846487) (lf 6051207670890045292552) (lf 2214846487) (lf 2214846487)) (lf 1613893) (lf 8523800679) (lf 105558888153112))) (node (node (node (lf 13221666949) (lf 8053653544) (lf 13221666949) (lf 13221666949)) (node (lf 129204361732267) (lf 828753600296828940) (lf 129204361732267) (lf 129204361732267)) (lf 14698569923) (lf 3244321)) (node (node (lf 1695919) (lf 105558888218688) (lf 1695919) (lf 1695919)) (node (lf 11879686289) (lf 7305703374689027883040) (lf 11879686289) (lf 11879686289)) (lf 761941) (lf 3440987)) (node (node (lf 13745439023113) (lf 123153356161110) (lf 13745439023113) (lf 13745439023113)) (lf 69823350956063) (lf 131407411962027) (lf 4832165899)) (node (node (lf 12819095703) (lf 7305631303900850290696) (lf 12819095703) (lf 12819095703)) (lf 13356253318) (lf 1810621) (lf 128649974693912))) (node (node (node (lf 79791760533807327459983364) (lf 819749697026965548) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 97318390292645) (lf 7674539170375017906196) (lf 97318390292645) (lf 97318390292645)) (lf 52232641372183) (lf 3326251)) (node (node (lf 14026940557) (lf 1053947873974894656) (lf 14026940557) (lf 14026940557)) (node (lf 34638307581975) (lf 855785095410728998) (lf 34638307581975) (lf 34638307581975)) (lf 105785658223678075989245982) (lf 3457387)) (node (node (lf 120407060603027) (lf 1144042956669255786) (lf 120407060603027) (lf 120407060603027)) (lf 9371810785588483047582) (lf 17114718443) (lf 9060679752)) (node (node (lf 8265006124671624773776) (lf 7231916385199915925512) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 129207314768067) (lf 3227907) (lf 774704904660156444)))) (node (node (node (node (lf 1335429) (lf 8265096193911231774748) (lf 1335429) (lf 1335429)) (node (lf 3020234789) (lf 8781587002582412951560) (lf 3020234789) (lf 3020234789)) (lf 6375989323) (lf 3211535)) (node (node (lf 95117487743109) (lf 981879284820557868) (lf 95117487743109) (lf 95117487743109)) (node (lf 4228243499) (lf 6125057705276382412822) (lf 4228243499) (lf 4228243499)) (lf 8120770585) (lf 3350935)) (node (node (lf 14161240211) (lf 123153356161096) (lf 14161240211) (lf 14161240211)) (node (lf 9076653869361651826838) (lf 7305766433879904206896) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 123710025212065) (lf 3219847)) (node (node (lf 103914654638229) (lf 8781280757807751200776) (lf 103914654638229) (lf 103914654638229)) (lf 1597507) (lf 2023651) (lf 85767678558232))) (node (node (node (lf 1409392645) (lf 1008900880973791272) (lf 1409392645) (lf 1409392645)) (node (lf 819750800901554310) (lf 7305586270103599759372) (lf 819750800901554310) (lf 819750800901554310)) (lf 6510223433) (lf 3195163)) (node (node (lf 1187975) (lf 8265096208204882935862) (lf 1187975) (lf 1187975)) (node (lf 26941189365801) (lf 828753601236353050) (lf 26941189365801) (lf 26941189365801)) (lf 122610245001371) (lf 3178833)) (node (node (lf 47830836387863) (lf 1008922871609426004) (lf 47830836387863) (lf 47830836387863)) (node (lf 104466222563482) (lf 1071967774337515594) (lf 104466222563482) (lf 104466222563482)) (lf 1859749) (lf 9060024344)) (node (node (lf 4228112411) (lf 7231799291609604079624) (lf 4228112411) (lf 4228112411)) (lf 14295801989) (lf 7986798647) (lf 119852807815192))) (node (node (node (lf 188423) (lf 8053768232) (lf 188423) (lf 188423)) (node (lf 15772016811) (lf 891813890684928012) (lf 15772016811) (lf 15772016811)) (lf 6241820693) (lf 3162407)) (node (node (lf 2214731789) (lf 954868679890862144) (lf 2214731789) (lf 2214731789)) (node (lf 450611) (lf 7674728328156437577760) (lf 450611) (lf 450611)) (lf 14832853205) (lf 3277151)) (node (node (lf 1677910025) (lf 128650914381910) (lf 1677910025) (lf 1677910025)) (lf 12953575607) (lf 130857655943338) (lf 9328967720)) (node (node (lf 35736342732825) (lf 828752500516749320) (lf 35736342732825) (lf 35736342732825)) (lf 40136939708425) (lf 14093884496544902529118) (lf 119854821228568))) (node (node (node (lf 79174032212100) (lf 94563771940908) (lf 79174032212100) (lf 79174032212100)) (node (lf 103915460059277) (lf 7674566191972782178324) (lf 103915460059277) (lf 103915460059277)) (lf 8120885333) (lf 3178801)) (node (node (lf 11879587985) (lf 1008922871206674504) (lf 11879587985) (lf 11879587985)) (node (lf 11437512780695877238806) (lf 936849888703545382) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 140202833862815) (lf 3285391)) (node (node (lf 8043492070650799079562) (lf 765688910721662988) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 175926223028256) (lf 17114718383) (lf 139647305891912)) (node (node (lf 2885984291) (lf 855785093397463048) (lf 2885984291) (lf 2885984291)) (lf 1053962173196812426) (lf 3350935) (lf 7822239228152575868956))))) (node (node (node (node (node (lf 548869) (lf 864776898415689756) (lf 548869) (lf 548869)) (node (lf 11476967587) (lf 1071957875511640072) (lf 11476967587) (lf 11476967587)) (lf 5436383245) (lf 3211529)) (node (node (lf 106507) (lf 94566053642284) (lf 106507) (lf 106507)) (node (lf 846773498580123812) (lf 936849887495585812) (lf 846773498580123812) (lf 846773498580123812)) (lf 8120885321) (lf 3375413)) (node (node (lf 1543675923) (lf 123151745466440) (lf 1543675923) (lf 1543675923)) (node (lf 101717107859607) (lf 7674737338654227218470) (lf 101717107859607) (lf 101717107859607)) (lf 1144037465621479582) (lf 3424627)) (node (node (lf 18143888187405) (lf 1071933685383413772) (lf 18143888187405) (lf 18143888187405)) (lf 106115691389105) (lf 1958065) (lf 6845808651))) (node (node (node (lf 1204363) (lf 85769960734748) (lf 1204363) (lf 1204363)) (node (lf 56628003282983) (lf 6124985642184786214924) (lf 56628003282983) (lf 56628003282983)) (lf 14027448523) (lf 3178773)) (node (node (lf 774704907278172292) (lf 9371999926323713490988) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 11879702699) (lf 8781442895090918227990) (lf 11879702699) (lf 11879702699)) (lf 51133398212635) (lf 3162439)) (node (node (lf 5704458261) (lf 1144042956669141064) (lf 5704458261) (lf 5704458261)) (node (lf 1515702) (lf 882809992917844030) (lf 1515702) (lf 1515702)) (lf 1013431976714698912) (lf 3473789)) (node (node (lf 8117288054694580748428) (lf 828743704423596040) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 14161584323) (lf 1728691) (lf 94562832187416))) (node (node (node (lf 10000343173) (lf 1144014369366392872) (lf 10000343173) (lf 10000343173)) (node (lf 1333091880732508196) (lf 828750301761896460) (lf 1333091880732508196) (lf 1333091880732508196)) (lf 1728595) (lf 3375389)) (node (node (lf 1433739) (lf 981884782378696758) (lf 1433739) (lf 1433739)) (node (lf 11215908654132681342992) (lf 6493992592248802672672) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 1810525) (lf 3424597)) (node (node (lf 84023517546408279781031942) (lf 116556286443604) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1548461) (lf 7453376426261984362564) (lf 1548461) (lf 1548461)) (lf 13208400242012121219110) (lf 9060679704)) (node (node (lf 10805829787) (lf 5903651732698609958920) (lf 10805829787) (lf 10805829787)) (lf 56630687899719) (lf 1040507) (lf 116554004594712))) (node (node (node (lf 1368199) (lf 1053965465221333032) (lf 1368199) (lf 1368199)) (node (lf 26941055131661) (lf 7305793435686459179020) (lf 26941055131661) (lf 26941055131661)) (lf 120960574963860) (lf 3326247)) (node (node (lf 5435957257) (lf 954868682172563520) (lf 5435957257) (lf 5435957257)) (node (lf 1466515) (lf 828759099465662500) (lf 1466515) (lf 1466515)) (lf 1826911) (lf 3514795)) (node (node (lf 1269787) (lf 9371999951612480929882) (lf 1269787) (lf 1269787)) (lf 12819292335) (lf 892973) (lf 100064887242806)) (node (node (lf 87046201075363972919820304) (lf 7231871349203642138632) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 44535120437257) (lf 140203773386943) (lf 139646433427480)))) (node (node (node (node (lf 286739) (lf 981870486714122268) (lf 286739) (lf 286739)) (node (lf 12013854883) (lf 7305793433487435923464) (lf 12013854883) (lf 12013854883)) (lf 12249124504285399777292) (lf 3326217)) (node (node (lf 1155211) (lf 954857685848326188) (lf 1155211) (lf 1155211)) (node (lf 846773498580074636) (lf 7453367392674450538516) (lf 846773498580074636) (lf 846773498580074636)) (lf 8120967253) (lf 3506485)) (node (node (lf 10403094675) (lf 139646433149000) (lf 10403094675) (lf 10403094675)) (node (lf 105015642742935) (lf 891813892698193962) (lf 105015642742935) (lf 105015642742935)) (lf 1843297) (lf 3375481)) (node (node (lf 10478164982626875768844) (lf 5682227753418909384712) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 106115557171361) (lf 1007735) (lf 123154362990688))) (node (node (node (lf 1597587) (lf 9371954881531346681884) (lf 1597587) (lf 1597587)) (node (lf 88859811084653856798556166) (lf 7010429357724455305228) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 13893198023) (lf 3162391)) (node (node (lf 385035) (lf 954863182198407222) (lf 385035) (lf 385035)) (node (lf 11745452199) (lf 7674737329858134196246) (lf 11745452199) (lf 11745452199)) (lf 104576584825608357357961242) (lf 3293511)) (node (node (lf 117108525670547) (lf 1053958868151484500) (lf 117108525670547) (lf 117108525670547)) (node (lf 12819341467) (lf 909834889216999492) (lf 12819341467) (lf 12819341467)) (lf 7181492323) (lf 3383707)) (node (node (lf 8117414157133615890572) (lf 8191020976244990836744) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 15235342531) (lf 8121147495) (lf 100061329932312))) (node (node (node (lf 11074117765) (lf 119852807815208) (lf 11074117765) (lf 11074117765)) (node (lf 90068884478223274941366282) (lf 6125057699778824273932) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 14698586323) (lf 3522845)) (node (node (lf 1695879) (lf 1144014369366786102) (lf 1695879) (lf 1695879)) (node (lf 12953460911) (lf 7305658338692754096160) (lf 12953460911) (lf 12953460911)) (lf 6241869853) (lf 3277145)) (node (node (lf 100066162565254) (lf 1144030862041350228) (lf 100066162565254) (lf 100066162565254)) (node (lf 12684992669) (lf 8781587035567761784900) (lf 12684992669) (lf 12684992669)) (lf 109412288176133265261609034) (lf 85771236081692)) (node (node (lf 10671579287) (lf 6493974564656153624584) (lf 10671579287) (lf 10671579287)) (lf 98531217821735768159698950) (lf 1007709) (lf 1144030862041055256))) (node (node (node (lf 40133852209157) (lf 139646433427496) (lf 40133852209157) (lf 40133852209157)) (node (lf 11068262641749675245580) (lf 828747003763834900) (lf 11068262641749675245580) (lf 11068262641749675245580)) (lf 6376054855) (lf 3195179)) (node (node (lf 9731940489) (lf 8634085138372831739968) (lf 9731940489) (lf 9731940489)) (node (lf 20669825044) (lf 828755801064947750) (lf 20669825044) (lf 20669825044)) (lf 69825364451415) (lf 3359083)) (node (node (lf 10404368998033136959498) (lf 1144037459111116896) (lf 10404368998033136959498) (lf 10404368998033136959498)) (lf 17114325151) (lf 13503584176538449985582) (lf 119856096297032)) (node (node (lf 123708011454609) (lf 828755799051681800) (lf 123708011454609) (lf 123708011454609)) (lf 7181393995) (lf 140203706269886) (lf 85769960357916)))) (node (node (node (node (lf 1106053) (lf 85769960620060) (lf 1106053) (lf 1106053)) (node (lf 8338730055520019054755) (lf 8191246156226359771144) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 6376005711) (lf 3260685)) (node (node (lf 1155085) (lf 1053936877918928940) (lf 1155085) (lf 1155085)) (node (lf 4228259887) (lf 7305604289999667413014) (lf 4228259887) (lf 4228259887)) (lf 8120967241) (lf 3244351)) (node (node (lf 12013723795) (lf 119854821228616) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651925158) (lf 891813893100847152) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 6510223393) (lf 3473785)) (node (node (lf 86322065875085) (lf 6493884492663606050824) (lf 86322065875085) (lf 86322065875085)) (lf 869299194305118368) (lf 811059) (lf 128652189565034))) (node (node (node (lf 1409359877) (lf 1144000075715772444) (lf 1409359877) (lf 1409359877)) (node (lf 95668720124038) (lf 7674512144379207122956) (lf 95668720124038) (lf 95668720124038)) (lf 16040714439) (lf 3293463)) (node (node (lf 647215) (lf 100062403821622) (lf 647215) (lf 647215)) (node (lf 16040452263) (lf 7231844337501482516506) (lf 16040452263) (lf 16040452263)) (lf 121510733373595) (lf 3342667)) (node (node (lf 954848892909928580) (lf 8634058127770183745620) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12819194011) (lf 999907981276201030) (lf 12819194011) (lf 12819194011)) (lf 15772442819) (lf 9060024331)) (node (node (lf 4228128799) (lf 6124994647185017716744) (lf 4228128799) (lf 4228128799)) (lf 4899512387) (lf 8523800663) (lf 105561169854488))) (node (node (node (lf 13221798021) (lf 139646433034280) (lf 13221798021) (lf 13221798021)) (node (lf 11611234467) (lf 7305658327697637818380) (lf 11611234467) (lf 11611234467)) (lf 14698569875) (lf 3277089)) (node (node (lf 7600842271574581133446) (lf 981890277923422272) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12953460881) (lf 891813892027105312) (lf 12953460881) (lf 12953460881)) (lf 6241820701) (lf 3473755)) (node (node (lf 1677910037) (lf 1144037459110920278) (lf 1677910037) (lf 1677910037)) (lf 11732417495893667069982) (lf 131407411765419) (lf 9060401192)) (node (node (lf 14966579351) (lf 7674566185375712411656) (lf 14966579351) (lf 14966579351)) (lf 13826056326) (lf 1802428) (lf 8053768216))) (node (node (node (lf 79791760605864921497911300) (lf 9371765739143089799212) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 103915728511147) (lf 828750302298767380) (lf 103915728511147) (lf 103915728511147)) (lf 65426780905495) (lf 3391789)) (node (node (lf 10805715081) (lf 1144019866925072448) (lf 10805715081) (lf 10805715081)) (node (lf 65425170161703) (lf 882806693175001126) (lf 65425170161703) (lf 65425170161703)) (lf 140202833862875) (lf 3162479)) (node (node (lf 14698127515) (lf 666609718919331852) (lf 14698127515) (lf 14698127515)) (lf 1581121) (lf 16040943823) (lf 9329115208)) (node (node (lf 1008911880453079184) (lf 7305703361494888349704) (lf 1008911880453079184) (lf 1008911880453079184)) (lf 981897982089117834) (lf 3252619) (lf 8633850931400998748188)))) (node (node (node (node (lf 1597573) (lf 954848889755303964) (lf 1597573) (lf 1597573)) (node (lf 10773096719422698307588) (lf 5534689831825006821388) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 7449731147) (lf 3244303)) (node (node (lf 6346382602072256233604) (lf 1008900881376870444) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 7449468971) (lf 6493992586751244533782) (lf 7449468971) (lf 7449468971)) (lf 12691792315561036808216) (lf 3408193)) (node (node (lf 7748434236364146507923) (lf 1144037459110920264) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653868811560468630) (lf 7305793455477668479024) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 123710025113761) (lf 3375485)) (node (node (lf 121506840682645) (lf 5534689829625983565832) (lf 121506840682645) (lf 121506840682645)) (lf 4765294659) (lf 2023635) (lf 85769960259608))) (node (node (node (lf 2483134469) (lf 1144008871808172072) (lf 2483134469) (lf 2483134469)) (node (lf 26940786663461) (lf 828747003226963980) (lf 26940786663461) (lf 26940786663461)) (lf 12396644407632502259728) (lf 3244315)) (node (node (lf 1302673) (lf 8634031089679745056822) (lf 1302673) (lf 1302673)) (node (lf 35737416622121) (lf 7305793443383040573466) (lf 35737416622121) (lf 35737416622121)) (lf 120410684874907) (lf 3244369)) (node (node (lf 47832447000599) (lf 8634085149367948017748) (lf 47832447000599) (lf 47832447000599)) (node (lf 104466222497946) (lf 1071971072872398928) (lf 104466222497946) (lf 104466222497946)) (lf 1613989) (lf 94567060045848)) (node (node (lf 6375596059) (lf 7305586267904576503816) (lf 6375596059) (lf 6375596059)) (lf 116561454579844) (lf 7986667575) (lf 123151745351704))) (node (node (node (lf 319495) (lf 1008926169741606952) (lf 319495) (lf 319495)) (node (lf 15771984035) (lf 909828289194442764) (lf 15771984035) (lf 15771984035)) (lf 5704818709) (lf 3211559)) (node (node (lf 3288473613) (lf 8043735284817523802176) (lf 3288473613) (lf 3288473613)) (node (lf 1499315) (lf 7674737335355692335136) (lf 1499315) (lf 1499315)) (lf 14832853149) (lf 3318163)) (node (node (lf 18143619751945) (lf 139646433427542) (lf 18143619751945) (lf 18143619751945)) (lf 12953575599) (lf 129207784521898) (lf 128652189450280)) (node (node (lf 53328528777233) (lf 7305649318299359805448) (lf 53328528777233) (lf 53328528777233)) (lf 5436416071) (lf 14093884496544902529086) (lf 1144034160575987736))) (node (node (node (lf 79174032212100) (lf 981879282807144492) (lf 79174032212100) (lf 79174032212100)) (node (lf 103915728511141) (lf 828753600833699860) (lf 103915728511141) (lf 103915728511141)) (lf 5839167513) (lf 3211569)) (node (node (lf 14027071633) (lf 116555078336584) (lf 14027071633) (lf 14027071633)) (node (lf 101717107957927) (lf 999900283486847014) (lf 101717107957927) (lf 101717107957927)) (lf 140202699612367) (lf 3309935)) (node (node (lf 1286173) (lf 101164466003980) (lf 1286173) (lf 1286173)) (lf 1441187619047604256) (lf 140203773485263) (lf 116557292945492)) (node (node (lf 2886000675) (lf 882806691161735176) (lf 2886000675) (lf 2886000675)) (lf 8634058124478159274122) (lf 3449251) (lf 8264961085922410414108))))))
set_option maxRecDepth 524288 in
private def p23927 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa5c07483790585325611f82c4992719f41624b858a3e2e12648c379058d323e0e6850c991b15d42f7469b8dbe1a6a645c5d507291ade34e86b68c771c6c31d4c89810e037c135803f0135321e08381530281321604881d318f9320e15b823780ce08da5b1c0bf01861432337c66f04a5188615985828957034428644a78956129c5b140b98c4202e25f3c04500c62f9a640c04916fd31fe0248b7a98fb040463dc42b01ad021602580848c5b1bf43164c7984c60b1263bc37903c531d60458c1698e71a9c30245fb80b602342fd8c5498e318f435443fb812a0fea637c06707ad313e1d08c4e846308c405c4bd585362f52636c10118d131ae35486b38e3a1aca634c093054e035a633c2d501ad2ffe05c8bff02850ffe04a83fe98cb019c15480d698bf06f40448c5e98c710ac286466585ea1992630c4390a19317e0858c5d85ea305a1fdc42707f5316e36f86ff0ae13166304867098ab104c02d83a118a9315e02d8c5587c20f2a30fc61f0171314e04a843307f5187e30f860900ed189631280b898a3016c0ac8142989f15341f84b778a2a2dda2fbc05b0bed30be0ac8c2e8c37186c05c4bd797ae08ba626c05b048200e40394c4b85a60e62624c6090d01301e0ac80e304860a543324bf786f20b225f2c515087d199602d8bf70dbe1994116800f000a2f925fbc05b0c1a18dc603423197ee08c234cc6fd0d312fae05c8beb03d1311e13182d8988b18cc31f46738dbe19ca621c10d18810536032814c988301940eb814a987b01940868c3c987f019461ec1c902951ac634e86b09877081c112461d8c3a02e261cc39306552dde05c843f16ee186a61bcc1903c508d61028234986b01940ea81489867016c06d809b00ea182430a424d81160932618c2c1070130be02d80e3036a078c0a086330ca901f6031804700f9186633986df0c3130b6079828105b1303604780f305023032615c711184930a62e28c278ba61c4439187208cd71c0c3354c258b5a1712369c7230da5308e5d3823f05d12eee2d985c48e271c5438946238c4602e2362c7230d8917862db84ed0bc11cb6397872d177518a6314871d0c0d308621680d697df10e4284466f81722fbc337466d8e3619b260fc0490101307603180fb0105306e0ff854304651986386866098331954304c70d0c11053e032814e9827017c1218c12982f017405c8bff028d305604a83fa977f2efc2e240a3811e028a609c03700e5184e38e861297a32f441624b638b36174c5b187048c07180c2f04c0d809e027a5fec71d0cdd2fde5fe86608cbb017c60645fd81be09ac16245fb8d6202e42fe86248be3197433285f10bf618143578bf68d57187c05c45f78172186c30f85f10bee18143558bf797ee01da608c70d0d55303e33286df0d5d30360ff822e98170e8423a83ce9813042c5fd4c0780e6000c0a04c0580922de203dc04700f5300e04a842701ad30065ff80b897f72fec05c46338e1a18ca5ffc63317fb1c3430f4bfb8c422e440a04bf98172188c16386858bf61a125fbc007079518be38d862e97eb01cc5e7c0b9179e181211ac2b500ce0c0411a46418dfa1902050c08f01412f865f0865c97e706ec0a04bf18e36197231ec71d0c791a9e38d86a697df1c7430e4bed8ca207925f5cbcf0ca12fa605f82d897cf03bc03d4663821a052231ac6350dfa198a5f2c14100e62f8e3178be18e3618125efc65317bb1c743144b8b812a2e2a5edc5fb0cc92f6639886f18e461bc25ebc665017217ec3114bd583fe08b25e9c2c317a302e433e8bcf8e36186a5e6c067056a081411b4bcb80d20e8c1ea4bc9803e00c41124b6f80962dba5e3c5b5178b177c301c72d0c061c7e38f85d296bf1ea424387a68d2b16b45af46018c021a525e1c20f042216a25ddc5ad17752f061758bbf8e221a2639186888bff1c4c2ff86a106f51b8e2e985190dc61c825dec20900651a4e39786928dc71c8c3714bbb8b8e1782345c68b06fa17fc3504bb98e5a1cbc343420b8ba6082c34547078e0e166a363c7150d8d1b4639786d0976f03f416c46d58b361b5438a8706976b0cf419f82e504c12ece38a868a97630e645d7c2d7059e035a5d6c215056609825d5c34d0bad2ea61578260974f16e41a982f8974b006c01783be97470cf41a08093040e0ac41304ba186c60cf2040c06301012e7e088813096eb0eac5ba4b9d8cba1c6c33e4b9b868e0d025ccc0bf018614125cbc34b0bad2e5606180d303e50f4603483d080fb03dc03e4b938d5a2e4637e8634971f0324067803284171c5439242098412082c2d44b8d80d210bc1e84b8b88620ffa5c4c06301fe01f25c3c43901ad2e1621581cd0a092e0e1a38898970307240f94b7f81ee2de25bec10d02652dee03180f900fd2de6031807e96ef1c6c35e4b75812a10bc1fb4b738a42175a5b8c51b0bad2db604a83a516d9141e21483d380d20e8c1e945038a0e034c2814b6f80c603ec03e4b6d884e0fda5b5c42907a12da62e9837b0e421c8c34f4b67869e175a5b2c4cd0b960fbc2b184ad0ba61b445b1c72f0e3d2d862e9867b0e061c9a258c5cb099a0fbc2584b5f8b8a177c3878b5d8e5e1cb2229c11d02f91146228845300652d6e10682af04792d6626485cb09d211342564b5796ae120c24388d896af235424b88e896ab2d54458849711852d5624184871169) (q (ReplayFast.packedGroup 6 0x15d42c64d93855e3646106823697c72f8c0a04d8f8552362a5e3c5c70aca15ac5e34d8d842608542d44d8b840a08da6c4cc0b069e0282635c41b07420f3c63583f09b0f03f41c982d89b0b107c1d08543079d360e2a183cc9b03042c5ff4d7f811a107430d4d7d81be03a44c84a1b8a26145c50d4d7b81fa072c06b4d7981fa35de0e680d69aeb10dc1eb472d8e5a1c3a6b9c403080228c268acd15079135c60ae8a1e8ac30fdc2b04d6f81fe03c451b41698376042c0b44cb5808632d26b6c54d0add35ae04982b101ad18a61f4845f0c5201d26b4c10702162882314c62902592ffe02e8bfe98b331641264d6784ce35960ff824c9ac7015c0194d61852607f4132824e9803073c08a8150828b06d460081449abf2ecc3504d5d86ba0b7c19d4d5b84522bd26acc4e10bad04e62708464826b04e400d81349aaf113c2324d5587560f426a9c64f03193546364872498470b741a98c2306f5353e26e844f08cd3536227846a9a9708641744d4989ce17722a8c70b0dea15426a3c4e31a6d35162cc82ea9a87096c5cd4d418a6215623c9c4df0f2534fe29a8533006534f622784c098cf0b346334d3b868e175a3c9c17709851e1e2be80d68ee71e4c3c384870ee534e612d855a9a6f0d242eb4d3584b60cea699c3631a5d34c6169858c9a5f15d42f54d2d840e09820c5c1e1031534ae215844301ad34a602f86af18222f6c355800b045d349e04780f101ad349600d82249a4701440504d21879631cc03b4d1f839a03fc63d4b9380ba11d438a8b93028d34760c3809a9a370a5c1bc86230d360d5a68cc4e3035d345e01d83dd0796345663980749a270f8c1f48b1e9a23006c0504d0f8976114a667c09b199e0792686c0f90109342e0e082f50281342602880a2993f14e464f4d078506175a682c4e50bad340e2e085e8875f0ebc1d685a89a03022c14e866e99ff0e442eb4cfd88e2050a67dc57b0bd133e60fd8c4d17c32f841164cf7882e186a67ac06503aa035a1c6c38d0bad33ce178814e99e30fac03a8cef8c1e1b0c21f4ced83ae0542675c57f0bd133a62ba855c99cf03440f84ce5853e1aaa671c0d50889338600b80a099bf01340504cd781e6013c66b4cdd86ea0b7c1a04cdb86c2035a66cc2ab03b231f266bc281014533560ec8b8699a70e7c1e44cd18aee035a667c6130ca52e1e15c8b86999b10d41eb4ccb8a62157a664cc1903c9331e1d18cc5886a0f42661c63b02d518660748187007a099c30c4cc185d21a2434f837a997f145c0f240159722005265ec42908890a1614285d69977186c31286050d6201dc65cc007079132de23a814697db186c5f64cb588be04b2659c17f026d31160a18c4502d532c60118224995f07fc3368252995b013c0504cab886e0f4a190c2f10641321e1cf83ca98bf0e241904c57808a0282628c04f01e20a140d0809e989f179c15c8374986703c40514c1b86ee0c8a607c1d5029d302e07a80a28c33026c30c824e980f03fc0f94bf78ba61a8c1be43a98342068c2eb43a787520e9c2d44bf3837e186a5f2c07317c62fca5ebc4cd0dcd1cbe07f8444863b04340a54315862a168418e472b981e0f2a394c05f17ad08c602f82308c07171c30145fb883617ea2f8c0610be11c9e20b8be48e470a5c5fb4721811a313a38ec2a118bd1c6e0308c1a8e2b1074605470d810e30ca34ac5c70d291c1e0da8c8680ff01a403f4703836a3142380c1b5180d1bfe20a8c568dfb014c112407780b601da039c05b00e501d602d807480f3016c03c45518b9215422a7c5c90a9d12b62e584ac82d302240b4422d80be08b2127c08b049d05ae044816a82df02240b743cb80c20f2a04dc08701350f2603083c8879f01841e743cd80c20f320b6c08902d908ce02f8232845f017c117414780ba051a0a1c05d0285051602e8144828301740a042538116094a1f8c08d07e117762e385dc895f172c25745df8b8e177a128c08b04a101ee032807a8def1c5438346e78e461c8233bc7230ced192639186488beb1c342fa46cd8e1a1b32315c70d0c55186e38d861a8d4b1c6c37b46a38d4a1a8a348c6a50d21193e352864e8db31b9c36c46c98dce1b2235dc6e70d751936373864c8deb1c0c37a46ed8e061bb235cc7030d7117e639785f88ddf1cbc37746e98e5e1ba234ec69d0e011b8634e86e08d871a7436146df8dbe1bfa36ec6fd0db91b3e37e86ce8caf1bf432b45f38e3a17ca32dc71d0cb5174e39585d28e4b1ca42e947218e42174a385c7270ba51c2639285d28b371c2c2cd47058e12166a2fcc7050b3500562fc80148beb17d400a45f38be6005261bc0e300b630da654c1bd053a0d5a5eac05f17a92fce085805d17e532860d98ca098df10a463745e18b8e17825d6c09317592ea60498ba896d701a45b543f7812a0fda053c08f014d0fe604a83f887fb02541fe423d80ce08f211cc067047108ee033823a84c3024c130415180ca0542041c0630105027e047809e814b023c052414b80ca052a229c09108a505f6048817c87ab01a41ea43d780d20f5a653c3ab1719329607d8c0496ff012c5bf4b5b80ce2d6a651c16503c930de61b80728cc701943314ca1811204240c08168993f14dc0194c9d8d1a19ee381867a9937090c5fb4c1381ca304a64cc34b050d069e0e4814e829301940e48148834b069c2ea81a4992f) (ReplayFast.packedGroup 6 0x8400b84e309c204ca0cec21f033a139c2918e08833b1d841f1821f1be2139c0348067033a196c540419d843e37c4273806900ca067432d8a6c833b087c0ce8df109ce01a43c1865b15051e0e3b082430f06087a4cecbc10b891e160728243052a186c5ff8605000601ca3c1c4710ead1d866f8821f0ec2139c32d4761843e01a403280631356267c23a806300ce269403489ab0b0a1d844d8419d833a162c37ec0690dfa0f8c54946fd80d2018c4d689aa833b087c27380630046175c3c285230dfa06744ce85f908de0f7c3c1851313ad26761f180691c1a3894120875709021d623c2c4e7019e02f40ce852508891d862a187848eb70f8c1f58b348bf3139c034806500c6275450d89bf08e21e0a10fc21f07c617e239ec1ff0e5117e610f806900ca17e470683e907d62d24557853f02ba386c576465d8536197237ec27f0df917e671585f9043e1d6c28f87611bea338439e4999848233e23b0c21f07d238ac2fc875b0a3e146c4cc899d0a7e1e243a9c7610ea61d5a4cec0e50b0a147c28d80cf00d2019c032802515b62ab45818b4d02b21c0417a8243052a26bc2eb82f11682299c4e3803509ee0cb403983f7162218145a3854d195d26662c2858b00d2019c0328d1315e62a9456a8b250bae14fc0ae80e3036a0a8c574824119f219941788e1516391e2615d82431c1d1d6e03483e91696381c32dc65b0a49087e71585f900d2018c10f8789142a0f943ad8a0e8f13018c1ef83db0eb62842396c72d18491d6e703852b0cb7175c0cec021002e067409843c594020f7c502421f9c561e24034806500c6147c10f8a01137638a44e8421f9c5617e43c48e170a3601a4031821f078a26bc4cd83db13310f16034806700c626bc4cd89950b16161429f8997133a1d6c4c9421f8a3e01a4033806500c60164043821f13d226dc4e683db0b161614239815b036a03744f389e313da14fc14c842313b6051413582f118362fe210fc51f00d2018c50983c513aa037429f858b13be27dc0fd803f047e09ac14a821f058a196c33f43c58a3e14fc2c58585138a11cc3c2808700c601641e2854313b227ec4f081b501ba0a5411f826b17a1284e28f806900c6162c2c28d7d1c66283c2a18a129c6701a403183db1c6627da6bec51f00d2018c2c585851afa27d41ed89f69afb025c043806900ca018c02c82951afa38cc50789bd13a6284c239815b036a108c5ff8e2300220f3a719c063012e35f4034806500460f6c02089bf13aa056c0da8e33199e098c13586fd13bd38ce065806900c6008400b817f030604dc4e48d0f027126be05e8017135d37b611f8dec9c632efc6ce4e07804a005c23183be8f13381c3a1849d0f1138be16f833c95bb2b6c1f08adc9c5b009400b83be9c57385c3c784870f05383603480671c1a2c1a712c3eb15d92a4e1f58a928bf3018c03485f913560194536815d0e861d1e2438746935f36242eb49a384861d622fcc3e300c626bc704806300ca267c7128e291345080e25e8dd48403080c10085f89c53056c713c4730e85389628f89ad87be26b2711c6ad18222e4435580090285388615086649be70f745984ce180d2019c57c858b1be52ae605e8ce09487290c55c81851495290e0c381811485387e03480651536055453d4e1d8b5a177270dc2410e79386614182d89c2f125c24087889b0306ec6c049c7819a032c4e34e1587060c8a4e3c38306e9268638889918d120ba24c7c98f1346262c0c189a0931f263c4c88185138d263e0c38181131d384e7088a009a43004c0028d20899313243014e1187c20f9c596422b989a1814115861a99830b746604a9d88e62a7268bc39f1a2d383e034806700c627a4572cae5048a2bca706c06900ce018c1ef83eb13d11dc6706877108f61e0a706c479091a1db2705cc49058938267048e0b0f0612643b64e0b890a12243b84e098e8a1d042408742938b01a40328063137e26d44e289b90eb7150c11f875a9c0f01a40328063138611cc50b4e0582b626ea701c2330c6a051a700c1f7069a07ca6ffc5d71bfb13941df4dfb84ea0b626fcc345073137de26f85d69beb01a40328063155228040ac8ad695cf090c1208ae69be701a40318a0104862c5a6f8c0cf017a11123a9c4870ea537be30586ad07c20f2400380749bdb0a5439445f18be208ba6f5c2611bd30b7c6f3c347067937960e7814a9bc70e7c1ed83c89bc307ec6efc2a3045d3776025808088d3007c012802b006211442344ddb971e0f426ecc43707a1375e06180c10bce160a6eac3a507ed374e2e085ea81bf0a6406f86aa9ba312a40b74dcf8376042c0a34dcd80ba070c3114dcb876616a26e4c4bd16e9371e14d82329b8b093c33a869d0ad9366e6cd856c9b870ef402985409b8310cc2a983b307f136fe37a86d69b7b1bbc3434d5d868a35726ddc067046e00a406b4db9868a175a6dbc047010136d627185269b6717041b285ec9b63072c6b54daf8a9e2f642ee4dad8a6209542ad4dab86a60df26d4c051014d369e4f28af707ba2be26d2caef15f61534580451989ce14626d1c40115ed29de014823c94df29dc5378183145936860ed81889b3f0b7409282ea9b3b0b7417541ab869a023c04881aa9b371b7c3114d539aa6174a6ccc4db03e506ae27181ed0355365e1f784ac96cb112c2758b64948b061c0c08a449b2b))) (q (ReplayFast.packedGroup 6 0x6740348059187201a46898069019e02f4033806502c60fa45568b03020e304c302862f088a01a40328aad00ce2c0c6858b4116e6147c1978b4b157e06fc67e405987d60fa45a4402383420674034806700462b5c56780cb15aa016406682811592090405e8017014201a4067876109c611143ac843d15bd033605e80170145016603480651536041c0338acf0242387c01b8059004a005c525808701b603340d286150136098c4df8ac9189a07ec30385f317ba0edc0968adb08b60efa0d2c0691496036c0338acf0242387c3048c4d159214fc2c58adb07ce2b7a066c0691496036c0328a9b020e019c56781211c3e00dc06680bd148606bc56c81c105420bd468586650c6e090434d8ac906ae0ddc16c826304ea069456941af819a02f40348387066e2b4c62381a580ce01a456781ff0536036c0438059049a19c430485f5189a2b241db853f15b5032e0ce806900ca008c54d810700ce2b3c09081a11c3e304c14a86050cda18bc6858ad9019606945258a43066e359c56941a5833a06840118069019605fc0908e1f00ce2b3c609860d0d0a0a5412180e5017a005c63c809e819701a40328a9b020e048470f8067159e304c3038bdd006e04b422d8e2d07722b6a011c1a100d2019406581a5004606bc0da83eb155d06be0d0819d02be038c01b806900ce01940d78b07155e2c8c0838c13048618143b8862f0a1e1e3c38141af834206740af80e3006e01a403383e7087a079432a860900e61e240d78c130a7e2c0a0d7c0690a7e2c7a011c02304d206bc3a2828589c6175a0d7c285087a06841f38269034a008c0ce815f01c601643a481b5035e0e1c0f286550c660c8438341af804609a40d0828507ce1d2c0ce8749020e06940af80e3006e048406680690e860ddc39c845b09ca04b40d786270c5a30b4317860b1a1631345754739833a068414283e7004609a43a58749020e06d40af80e300d2016401280170b0e0efc5a08b4d0bae0a8417a841909c62fec21e87388e9701a40338025002e37fc581474980d2019401280171bfe2ab23a1c15f006e01a40da8c2f186e0bd41208b410a7e2baa142c2690046032c0d08069004a005c1f485d71bfa2d22134c1a5034206740af873a834b032c0d0819d02be038c05e806900ce019400b817f030e06041348b07155e29a456081b5013e098c0d28c0d04f22bb45898c4d03f60a6c62c41a580ca01a45578067160e2c8c0d28c13048619943028b450cda0cdc6b28b1284d30fac0d041a580d20a54150829b163a0cdc58640238196175429580cb034206740af803702421d141348023012e061c3a181a5135e10f40338069160e1d241428243137e09fc591402381961d14134819d024201a401181a5148629a421e874c804709a42ea81a1033a008c142843d0eb21e241c689ac850b01a40338b0715822bb40c0824106921d22134c1a100d2019c142826914d2295c21e874b134629623a5c06700d2295c2ea80cd017a0e343ac82d9048209fc5294745819606840ce815f00d22cd421e874484d306740c382850e8606840af803700d226bc21e8349068e0cc43a58269162526be0da80e3019a02f4667874d0ee2098c1a682d9137e1e223a1c19d00d201945578a3d087a1d0a142c0bd002e066c1424743830e0d243a6426984ce09a44d840cb80d201943a181b5036606dc54b8aab065e1d0c0da806500d206e455881a1033a057c0908df10a36032c4d781af0e751d0e06780bd0e8611124d8c5d500d226fc4d88ae8935b033405e8e188f131e240348e0f135709045744743834206744d589ad0e86057c39d84e3135d26b60d0819d02be04844d68d1901961cea4d6c1a1033a057c07180370caa182403986530c2601a42ea89ad1a3a098c67089b1137e1e247078c4d15d126fe00b8cb09363033405e838d05b126b6034806714ae304c2c58a589357143c0d0819d02be038c06680bd00d207940f4818706ee1d0c52180cb068e0cbc532837905b22962065c0cb02fe0084034819d0e86290c0be89a989b6175a3a1c17f1571196e2388742834306740d0865a933f022c0ff85f28e8f17641ba465b80c601a403289bf02ae1d0a0d0c19d00c601a403289bf0242009400b8e090e8e28540ab847b07ca283c4cf852b134a26a450581a11392196c4cdcd4f077d0686031806900ca26fc083806713d2342c3188bdd03422ff415080bd002e26ac4cd8c51013e09f44ef826313e207ec12649ab807a061409641a180c601a403289bf020e05fc0d0812d007a266a4d4c06300d20cbc4e4806300d201944df8107017a005c1a380a3133600f40c28169025a18ac31f49a58bae267e012801709c20efa142c347013d008e00b8023050a08923a3c19d00c601a403289bf1c12267c4ea81530e8d267e031806900ca26fc28f8471142d1e3e24084870f1d1e0e4e989d707b227523bfc2f50e011dc60ac8cc900e51d8606680bd071a341c16c46fd8326028232dc0cb004217e61a4817c843f1a44177419f833e28041f48b2c833f0f8c1ed89fe833b06740128017033e138c27083bf0042005c09b806900c6087c4d583e91519087e1f183db1351067e6f8819d043e1bf432d819f0ec217e403480650ee20fa41f58b49155e118c238877e8ec3196c031877107c60f7c23783db0efe118c508419f819602f40cf81f28cb7) (q (ReplayFast.packedGroup 6 0x2016016802f13651dd604c87250d76103a10ac9bd042a00c40d7c3b3074a06ba10ac3f9171e08543a6c2070b2f0efc2a042cd89aa1364268881c83172ac40c584d5059911e626c882085db136440242cd89b21344564881c83170b341a38ab105da11e44d28ac10d920d444d48a810b92165c41088e71282158c0c585d28b2f165c3a6881d0906206a3a6c5c9068e158c2e98b690d22062c15d88bd050e0b746a5468b83c22fda23cc2cd08f2252c2f9c901125d11e655882cd08f2208440d8487101511e62e48ab1059a0d1c176868b08f2239c2b185d303162b244a0447988f22b242cbc5f311b911e656485c908f2158c2e986e70e22062c5dd88bc83171a44351834703c2062c1c082db057620ac17444798b920b7c2b185d30dce062c3888c2512850b361a38ab105da11e44d286c913520b342cb812b155620ca2cbcaab0eea25b2166c34705da2ac41668479104a1b245608d3b04760c8c25b83410b4233ec1fc83a50e9a20c440087ef0b2e205a3a6c4950e992096176893c8b2f08a41dc8af688f311e42cb8ac9100f254c4b6459788f22ac42cb8ac9104a20b22cbcac90b2e11e41a38ab105da1a2c2f988e88b2f2b242e4847905da0fb4095880712de158c2e9870b0d221bd417585970a9e15ac4b548078256172423e88071186158c53248078b920d1c16f8b9b0676059c1a885631436292c5b445e188fa255a23cca53068e0bb4558868b08f217842478806859b030406a82cd07f20a2c00f80a08d170b4c54482870516013c05080c101ea160c69845e18b92123c41b87ef0ac6174c38f86a30d2218045ae85e1184620022f0c34705be0cec1a885e1104d11e617688ff091e11e4475437f86a61a2a0c5c64f0d4607841a38b9b0676059c1a8818b06fe292e04b82bb051524f62b185c9068e174c095869105de0bac10c82db051a2e6c04b8167143523fe2b185c9068e07842e9812b0d46193c525818f02ce025c19f828b06a20aec1bf482b84320a1a2cac5af0b890bb656482ed1502092c1f68595151a251a2cac3ed151a24f424b88fe85db2b24176859514ae25b22cac2ed15922aaa176cac915620fb4125856305da20ac12583ed0ac60bb42ca482b951a20c22caca8d0aa3123c41542ed825615442ca82ec9593136c69d4a89884e2a22364c3630bae17b425b85918b422712230c68f0d221b242e9859108c12b061b585c10bd92afe6a284609203121c4804a8d8ac62a3255cc5630dcd2ac626f8d3a955f05f466e49a5934a17b2412c47d10492a9616f8369067526865cd833b03a205f2456cc2505ba2682097c09508a2119423383a5025e00ca3bac83311ea078455246d5802e1dd2363c8ed11e623c447588ad08961b52176c5c90e1215445d986c70a5a0bb2067cb5912b1009601280ce94d316e41a985de819f033c1ff473394d21cca556c47d0922242a555c48f12a711f44a94aa9839e04540be46d596b20b7429786d485db165c176846104320ed42a04aa586a20dac468868b8d16367254dc5c714b12a5e0f0818e952735442304a8d8a5e1542477c12b11dd2a2e2b5869491df07846ce8d5f070123964778a5311c92a26219858c950b0f1c2a24a83840e1502540c93f1296120c4974a6d950a2a2c2ed8a8894d31c4c6124a67838e035a532c7091766367252cc6e71855051602e814494af11e44ae45518b921542529c48d091e2492525c1e1031128f6246848f08f224320fac1c703e9286e0958d52942f03746674a13837a34023a3c0e70e8d28060738dee81bf021c06f49fb81da0b224f8c0e3194527b60e18b9286b70a741ad4619852618622fdc0e70bf51d2604787488cb7071c32d499f80be267a4f1c1bf1ba127862118d8293b70aac6bd49d9807a34724ebc29d04991c9e07587268e4703a4391472188361c8238dc29f0e351c5603087148e1b00d43864789841e1e22284c1d30a1127560e9828093a704546f249c983b2313a4e3c0f51b1127161a28ba09387074c68749c18aaa2eb24dec01d003e26ce13080d507f126c62a185f0935f05dc26185a7068126b606080c304c200c41fc49ab88720acc06b49a58b420cea4d1c2050479263616f83168f370d946e9478f855208ea3c4c2ff04711dc610282388ec303d4052475984ca325a2f8cd210be11d5e0ff8dc68ea7014c09b474d8f361e64248879e8e970d0413a8ba28e93018c0778b868e8f0fac28b843e8e8b03bc62b4743808e2df239fc44f09851cee1ba834506811ce61068ba88e0f2b9412189aa8ccb03dc0414509886212f4284465b832a36640be462d81fa07c40fb82d90c2b138c5b345f38be6238423e88f08be711e424188e68ae3096c14343b78b3a168c5e18357855208da0cec47f090a122c4a040cd81f2020a011c5431bbd005e0ce8023019a0f8c032806300ce26dc1ef83db138226f400b858b131a26e47048357138611bc29f89b5047e1d5a1abc06500c6147c5b889b30a7e05840c389b50e7609ac1a7873e864307ec6f64281897a05f2134c1b501d22ffa0d7c2250a8106862b883870e8d055622c85a8819b067401181571c4d005e06780bd002e11146c489a480b3070c23a8142804706840ce806500d20164554815500461d6c6f8851f0cb62cda02cc059004603340d041a593362db2066cc390a7e1e243a940cb864208b202cc0230342) (ReplayFast.packedGroup 6 0x225a3d4c491093a1f1a3d3c7a710fa12743d447a7890e122c3d34a5994b2124423e887c94b3222c243887a8be72ab42f947e78fce124c4944a5792621f34244890294a71f0c23d87d69127224c44c847f0f55292e266870894370cac18a49c1818202fc1ba49bd86d6374a3c9c4f70f2522462db8bc48897112c448446789ca119a4d9c6c30cb126be076829917a11bde16e85bf0ded26465dc872492eb13ac27687d08c0716d4301496f8452151a4b6c4310a09259e6df854e875f0ebc1e8496581a611124b0c4311829256e5ee86a892af0c0419d49538b6a2422364c0310d911cc637387310bb924be1b1892e929b171c2e48974929310c41fc4945840e24d24a0c5a10bd506b62d98c28835306a461981ac91fb007401883be91c320bc0ce46bb8b921aea450c5630ace228246fc8e1092e234a45ec8bd092222d23a0c0170e811b26016845911bd06763648a3d126e1f340ce89308d9323f4364894491fb24b44a0848711f9251648e847b12a9233e2d685b30b5e233a4a1c14b062924fe19e833f01260b9249ec09101260cfa49bc49b0906125c3dd4907926e122c24e8906926f1efc24387d285cb0b941738032925f0cfc19e80930b4224ba2c8c591120124d61538260925f0d8c5da833f056617aa482c33b138216a2096c12d17be0792480c3630bd9238e1d283f891bf0b9429a85a8914f158c2b388a6917f017460448958ac6159c4524835843a0ba22efc2dd0bbe264439846bb8b8e172c4b3464f85be0dac19e43b3843a1c921bfc64b0c9e2ecc2e9859305d5062e2418497121504be09281dd06fd009635d8c15004a33ec2d0818b105e0ff460a83a5076600bc219842701a605f40d788951735009635d83fd003e00c4012818b106a139409748358d7630542198427106a34c406983fd005e03541a387f5074a0ecc44a48358d7620d2455c0f30b1922562a082750b1920b616f882d021e0d02417c4e51a6d16c62d785b112b5201e069817c8fef169419d46bb8d76062c382c4dd1b711aee0c586010d751b66440848711291b4e16f83670675180626e8d3a85f713643f6421589ba113c02b805308d5062e0c583fd035e062c10a82fb126e13341fe83a507663054219842707da34c42a0894b128a08642d785c50e221a24369872505d222fc2cc8d03095a25343fb84eb127d0bee0c584cb05f5166e4038260899730541fe8427086634c40d742fb842a132c41788e7042a2b0445582dd11c614bc2e4818b0b66237c1f68c15086613342f7835111ba1134382859b0db21804256847105f520be2658ac1042a062c60a83fd086633ec1d983a50bde16ac2a0835104322a2415d8cc111822a24363c2bb0bff17fc2e244cb831608541f683fd035e132c4178939129e25044a384eb0ac61b1a417c5c911fe3094388856317ae20ba47fc943092e2412474c2bb0b19239615d8a8891970b7c1a14891889a24c2417c9351276134454d47f789961fda363c80517b2230a10ac18b07da085441786c70fee34ec60a83fd01a610cc67d8a89005e0ecc1d285ef0b4216ac15d854106a209d444788e506f61a7c35086d30e2617144b6895d16b22592363c215105e062c36387f7068e34ec60a83fd09c6034c67d8a89005e0ecc1d285a102fa1d2c2a0488f8baa138c0be8340889311244a846c7842a20bc2e482151582062c1f68c1507fa10cc67d8a8907660e942f785ab057615041a88219111e2d5c363488f99822d5443ac8b9091a232a417c18b06c6314c2f74215831620bc10a48078a6a2a0a10ac21514a6201a10ac18b042a20be41a84cb87f60d1c69d84e3182a0ff406a80d3105d08562e4818b07da223c43a889112c2132c2b1871f042a25aa448c18b182a0ff42138433074a2d9444848c38ad616d42ee489192c6245c2b583b9087a2d3a447c5e1125221de246896e8bc3123c2f0487589aa230a41ac1af07f920be219802f07660e9469887f50a8209d4544482d85be0d04552817c8feb05f43fa47f7835e20b41ff47f5955e0cfa385c24b1ab91bd60bc836f0986167c2f646ef8a5e15ac54246c988fa1244483455181fa339c16c42158dde20120c5c18b042a154435dc1af11d115461a286c8842b062c10a84c7035e36e44744215842a062c2a88891129a159c54d894a8aa308540c583ed0b92154435d85650dce1c2c38886f5100a30944a346bb8b921fd444745518b92253c4a485630b5e30a44a7440f809e029a10ac2150d76062c2078551106a1fdc2b385c714b220ca2a8c18b042a1aec20783ed0b9206bc1fc8551106e20c43fac56310ed154641683451b72136c25b833f06a21fd44178bc70aa120be247882e8feb1fe454587f48e4b0b7417446bb89be0d244d7440f83160fb443a81af07f223fc45289750ace02642e387250d76103c1dc892491ff20b46dc84db155522ee1d88dca843f087c2e94875842a062c0d7887507f121de38586f5100921d609585c907da21d42b285d30e4a1c2c34886bb0dea367404c840f077220b46ae88bb100a22da43ac12b0b920fb443b85630ba61c2c34886f51b3a20144168d5d10e921de09585c90ac6174c3488d9d10ee357441648e9905a0fe2461c5c90ac629620d7c031003e06ba416c0d501862092402c52f0ad6153a10ac18b100a0852415c34505be0d7419e482585b22a2240ecb6104e1)))) (q (q (ReplayFast.packedGroup 6 0x2eb620d8415146a28dc04a8bac933f152c2b6472b994e28d238dcd93145101b6211854303fe022c151805f0e560f2c35486af18222f6c38d82f100da2a64355414998022882036c0e300da288c4cf810502912a660d8814e94df150c1cf8423079d0936132824c947f28fc53749d193a2057454c4b9b868e2e6a0b8c4df02e12a466b98a90952b355c54a8405146d355e203840114692abe14b861e842308445574d53886e320c01883d09aa3105428b83df087d352e212861a9a8b013409b4d3585e21c6a692c055026d33c60738cf09a43364c6c7828c9a3b0a7c6b64d1b97fe2ab468ac01107912e6e5cd81d10675124e2d285550e7511fe23f881b0926203223fc48908fe202a4a9c5b712a5259e2598c4c895b0fbc2b1896709592bce1a28af28d17134c3454a4785be2bca521ca43148d344e0478093068e0a2a687c50b09b61312685c09301220dac4654c718306079238ac09301220d1419f46f78e2a31c44f146f38ac6172422683ef0dee1bcc2a74d078b92158c26c86e69a0714c4017825b05ce34e46658b9b086605ec1fb4d01812602546654cfd84b60d1c2b88cfb851a03cc05043b79b260edc2ad4cf989a61b9a624cc4905912efe2d98bbf0e49338635386ca98e731cc5d34cdd84b6357266dc60500e5270e07388d092df081c5e04127824e20823f1c1510fa700b411e44e98fa613a43f145bd8b7a25ba482c339138624122a3c2dd0b7a08a441a85470dd21a1a667c10f13a912e61a78d0487630ec425c83fe91ff0c5c18d81d511fe052a660c36307292c8e21c8b2283cf14540f34cbf80b6039414980b8989730dc1228c4a996f13742eb412d820e06d40964cb189b6138c0be4b21808a2c8255ac44d1b2d28fe6588ab5147d32c60c38a3e9363108c4d84caf81b601da55bc42907ad292629180ff0a492906520818503022922520ca41030e2ada523ca47146529ce538818314f1291e53d818314e528fe5238181147d2ad60c28ab494ef29dc06b4c37807230da651c03900e9325e0b28e0498f705940ad89b898f305940ad89b498b308ec11b83091785315e01a809a98a7042c0a14c4f821605aa101c431040531362188dd4989731241614beb852e2faa61bc24500e530ce239849e985f13846dc4c2d806a01d2471c42711c530ae1f684c09847075c0a74c2182a628b25e9c08b052609945e94c1b81d632fa609c00d00261ca2606c3b71b1e1502604c3a512910be62128572802b0bf417c805d00292fee26d84f709852fe615b823a97ef0394705807697d316bc2b585dc85f30be417e81c10285296621883f6912729644494bdd951215dc2ac4bd98dda1cd25ebc4d915352f1e1a58c4a9783015c5694197832e05f230fc05b0c3d1e2601b81090302038c0b588af00e90ebe3c483d1075e00c41848238977710846f14bb9882a11cc6f14bad81f6018c0ec8c7a9753024c15780d6974f106c1d083c8974704240d9816a93e3144c0dc89f0974304544ea4629806e18a25c9c1c3196d2e3e07a84270142007c1fb4b878a62156a5bec5750ab51cfe26e873e96d308a42a44b6581ca01da5acc34906792d5e2ab83f896ab038c0f18c1900e92d3e1a38d348fef34e412d87f693f70a644fd435b837a0d6a500c15314011d260ec87488ae30d1c2b849d981ba27620bac4df02e92d2e26e8d568457017c11544a78b96129a5a3c05d17f52cde0db8d1a955b0174711472b8a861cac0114a01836a2ab2468c3e7007601d2381c15914020f845c887030022000c68a42d180922ef2165c2d10596035a099c055174a04ca462c0ff18411ec646888c509161ec23c3c57b0f0d2cb62bd80d696470ab46bc4305860a16a2590c0ef014522be31e860690eb22bc43a45358a6a2aba58ec03302e624fa589c57915d61632588c5af177d2c361e3895e8e13159c3844af38122024c1a04ad3812a2b4a529c0bb018e0b620bac17514a52bb60d783f895b7035456d4aeb854e0ab42ad4965817e2592573c0d117d12b962c38d4095b7030c16c44e589ca36e256cc02d1a492b564a883ef12b92b4e1d28032959f0e9454483f695630ff429983a50a812abe00e80310b2d2ab60838142955706bc1fb4aa585a60a3a540c33315012a364158326917b153412748af917a125c45741a3834634ea545c2b5046d27e615c858293e711d46c0493987ea350245ac9f916420f74591444b92921312224c44b089224e20b8c171098522be45788b5091e22e24eec349050a23824bac03700e924de2b382728f6b1ed44ee8ae715c5241e49b890691ff0c6c478c1190b51239e460858c91bf2204247887a90ef0b8443b48d980a2302a460c0c10186160a3dac7b513e521de17180328fb710ac222478580be1e123dac245047e27923d9c7b30f6917863ed85e111fd21d643a88c08fbf1f7c46d88e7091a23c23efc8df0922123c46c47db925221dc4a747d392ea1f6c27787d289d31f7c27487d893e72bc457389f2950b044408985a894d30b8c18b4991932229a2541c229174d2a062e185a894af07fc5094a5388ae130a495c32b1285237630a8d3b09ca0672399c7331c391ede336865086bf0d7c66d47b58f6e239a3d9c7b308fa1ecc24a87b48f931f2423e84950fa11ece46e848b0f651f263e4848b1255225e52b8a53092611fc48647b791d611fc3db47c7890e) (q (ReplayFast.packedGroup 6 0x354c51984150e37382438d4d5583a2234451883a700ea0f846a5c3d5146534d601c8d8f14492f8e20c82a50d552f4e5178b658382287c0de8dde965b00740a5462d84862d92132c1d100be19945118ddd146209941ec8a390eaa2dda2fbc2b900c6007407c83871c2a2cb41ba43cd81c6059403a429f853e07140dc8a2f144636fc155801d0c590a7e1f081d10846018414f808b0172186c3128b910c0a1ac41e68543144e363c3c78a2505e200e403b8e2d143e11d468a8b92879b022c14f842300c207443118bdb0c4a1ac41f0801d0bee0f3450f8e2d144e34d40a748bd853e22f2132cdd1146a10c404a801d04ca28ac07c8c650b0e289c2a18a3a84cb099460f8a25047e289c1d8c0830102030471442658cca288c6f28be31b220aec3328a231ba228d420a81d100c2018c10c826517a228a41d88a3b0a8626be6c98a2687630304218855711820ec42f18d8d04c20d1c14742658862025420a81d100c2007406b8265144e150c51d8cd5056628bc514837917a5099600e8ba9056e28a451d808b04ca26ba5e8c08b04ca2f42556caad07912f8e60f8a248e472f6c3ab471d9aaa28d20eacded1455074607380eb17c5007600e8a3303a228dc06983d1194e0e8c0d8cd73146900760e88a37003a289c02f81b10e3a287c0ea81cf03ae07245178a211472288c150808901d61c8c4c583e116ed1c760e88a37082a007451381b10e3a288c0758df508ea28e40ec81d3145e28846b482a105ea02245a381591a9537d60e88a370e3a288c20a80eb0e06352a38ec1d1146e105400e8a270cca071c0e681cb1316288451c8a2f01ce11d438e41d183a2352e4c58723817e020a0e8c01d144e017c0d88723145e072c0e881d91bea288c5108a3901c6022471a8a331a96162c2838a2b14620a54121803b17e9352e212841d1476352c51a4e358e4628bc0e88a210112076451c81d5143e37d400e8a270362108423a87851c551c8e3918e2a9a970eac6ec47239c6a287c0e48a2301c6073c510808903ae28e400e8a270486007451382a100be06c42c287231476352c33e4e359c9638d2720c585147538d600e8a271c6a090c7154e35803a289c0d88e211c4b03947154df5839607545118159143d30de1e98a3097cb03a40728be3944619944c5414d81ca30da00ec01d01a205345164759807205166c58a24803b389405f801d16f21d640a28a1e8eb3288c0e581c7041e08341a1414593160514071815917c628ec7128205041a2894514803900e61814306862f0d0a2f943ac8a2e97cb06c40e88e351ad2050a5f1c98b1bfe2f8c01c8e4114492f8e0ac81451c8a038c0d88be500e600245f14be59c96016c0a281b101c639145f28bf514420a940e88a2e828b37d44c58e4b028939360748e2b8b1628aa6fac0bf01a238aa0a2c1b101a2262c6c58d93047628947268a2905e209146fa8a3b01160a7c5158a1f145a0c042c58145146e288c70280e7038e35a45a34e2581a208da3acc7591c49393651282451c49392e6b881650392288a724c4e108d5391e1eb8a32829b0c1c0a64dff8846107c6ff43cd88ea0f32722c2f101a208ea0a2c0d1028a0bc411d43af8b1628da0a2c98b01c628bc0698e41144a09145158a2d0b0e28ec0a283af146505160d882a50846051423a8a3903a628846b48089168d05160a28e4381161c6a720c0d11b1538fe61b8a249c7b2d6c0458a289c7716245154e3981ce187a71bcb79131538d60188dd908e628ca719c297054a28ac51d8101085a31920a6c23d005a0532716c2a91b1e08ec6fa8a249c572de4714c01d046d389e2c28a369c4b161c515400f8382017417a8e030d56305c330800f0465380e004800b1c052e760768291056a0ac45138a291aca35b4512865d173a19d26e7c29105520aac5138a2f03fe0bd411986351b9d0a261448265048a20e2711ce1903d10c3e50f830f145d23c608b88f09c3f030c1e84e1d994e28ca70dc387139138660ac8d98849b0a4c1264e1788ea36625bbc41716ed343e0ec85e70aae343c2864e15803202ec5bc4e0f80c603e406b4e0d836e0a5c30d4e0981160a743554c6d852a0a6c5158c6d1451381e6b78e05882a104c6ffc72b146537f61d58b6a9beb09045168307144d358e1d38d629be307045168307143d37be08a814a9bdb161c51d4de5836a06cc6f1ca1f1bbf274c5104dd19bba35ca6c8c29105260a545148d91144d35fe1ec8ddd14612abe0618433146a02146b947e3992a018451580ed048a00e403b860517e21f8c513829503f6357c1168a3b05e210e42198a39146a35fc0a4c1c3037e052450f47e3992a28ac0768245007201dc30686850c0a1a9c2088dcb147610e42198a39146a02345d38475143e1f8c4e9830f144228bc0de8aae9b9728ac12280ed0532364c1628dc784ca28a26e2c0f71ade262c64a82450072360a6dfc387145936660a88a1e975b10845d68a389b2f0cdc5144d89839618b26c1c0e700ed3476076843e992b0f841ec898b16fe28c234ec2b30866155c1fc8c15006212dc69d82608ceb099464a4355860e28b2163c54d0526022c6b082650cea2ff434e867f0c3a34741aa82c69b030a7c6e24d7d860228b239ec08b0e7935ee5148337144135b611f8243144a262c6b3cd65194a28da6b2cd5f183e262a6afc0ed0546090c6abc3e11361) (ReplayFast.packedGroup 6 0xbc411c407f8c861a6c339863f0cc207fc17a89d7045a0b04654405f805e01fc51d80b1023201fc51d82b7144e017c1598a29003603041568a2b03be2f541788de283bf090c71b405f823201fc51d82b7144e017c08a8a21056628a40ff82ad14562f940ef80d5011202bc082802f0cbe19845fe863d0d56094c0b7841b0a960bca03fc11900fe28ac08a82ab054e045c1a142f3894a0ffc51a407f80fe289c51683071bc501fe08c80c100360bcc1218d6d131601fc519430397ca150c1908d6714490bce01782f30832108c51b8b6b14650bce5f281df022a288404480af02320354017801d07a228cc2a18cf30461077e08c80d50182045451080af005e008401380a9037e06cc0de8a39144628bc66a866513b60ad451d898b1456289c12183d114660f8c4d84119805e0bcc185811914760c0c0138021003a0bcc06b80d903be28bc1aa8a27022a2884057854308460d6c51181b3094d0d6e06c86651ade0b2664a89b113150466181801d03be28bc1aa8a27022a046408b80af06b614b42a582c90b5215542498a2905e207fc5ea865f17fa094a164c35b05e6007408a81170232077c517852d0ae628d418180270042035c06c8a21015e041418983f106ea0ddc5d78a2b059219fc31e89e31a1d15ce2a9855707e216a2296c35b05e6077c4fc8a2e894f022411882f1181d0d6e0138021003a0bcc06b80d903be28bc1aa8a2700be045451080890232045c0578105005e17942f385a9147206fc2968a35083a0d6a181c2f3005e0c0c185c3d114650c0e0138021003a0bcc06b80d903be28bc1aa8a2700be04545108089015e0414017830b1476150c6b684231456383c4ed81011316288c51b81b3145a02e431185fb06060e1c32086df146a27040b785d9094a15cc2a583fe8617009c1aa8a2705e6008400e80d703be28bc1858a29094e160c2c385850aae28ac51b8a35048637444c544a7822e046401685e51b7e16a4130832d05aa14f4147430b805e045408b811905e6009c010801d01ae0d54513830b01b2077c517805f14420224057810504960fc42d484a70bce28e40df80b90c82278c51a852d8aa60fe2253c01d0e760c0c51643f18bca0c4c39d435b817219044f142f7886228d2179c2f303a228dc17b8e2513150bde0e88a370cca393451142f383be28bc1798a2d06062a62179c41106aa289c02f81151442022405780b90c46190436f82f314760bdc21784311466150c4cf802485ef04545108089015e10441aa8a2700be02e432082f314761aac60880c3020a006c51a89e3147210d42158a33146e150c62a8e3685e7041417b41df822a288408281df0d06190417982f7887210cc6ef8a3885e7009c010801d01ae1a0c32081df05f2045451081bd06aa289c082802f06161bec1798a350dba2e2c252816e85e700bc0ef86fb1bb228cc17c81151442022405781bd06aa289c02f81170232009c010801d01ae0c2c31286b70c4619cc34186990c820d44082802d07420fc43e98583145217642f181ff06b6275c2d48a1302de0bdc179852d0aca129a1f8c05f003a152c1f884a514ae16a42aa86b494af178c28646fb83be0be408a8a2106aa289c01780270042007406b830b0d0619040828a391bbe28841fc86dd80be152c2ab86b594ae28a2185c6b5061628e235ac01d1bb228cc20a8a370d6a106c51a46b5888625242ba850a8d07077c17c8115144206f41aa8a2700be022405780b91c0a00bc0ef8115144206f404480af06aa289c02f82f90172009c010801d0822035c1858a390d0628dc6b78c7d01f6288c5158c9b13150c2e21080b085f30084013801d01b2074406b842d146d077e08a8a21037a0d441aa8a27022e02bc0828021004e00b400e8a3b061603640e880d7146e10a42158427146628e451a85430bb612a40ef86fb0d6a0be4390854b0fa628a20efc1d1146e10ac51c8427146a12a405686410dba05ac279817f0a1e077c5ca8a22861728ec08a8a21011202bc0de8355144e017c6ff86230dbe2f6c017830b1472308c2a18d4a9847176c1a88355144e045c08a80af005a007417c854b0fa628a46798756861737fc0178cc5146628b46118355144e150c02f81151442022405781bd0c462f6c1a88119022e00b4178830b0eae16a451485311bd51f4e6f3826086ab0d543e94de3803a053a6efc9e3146935fe1f08d7f131502be05782910e9700b411b47399bce1ce41a140af85220084013802d003a289c14a829b145628a4057874b18ce09823a5ca27053628a41508a2f066e02bc1518a3b003a1d2c687ca3918db179c68784570a191d2e513829b14520a8c51d8557146a152c1508a2f066e288405b8105005e12a44f186450d6e0fc41d080b19bb228ca057ca27054628ec2198a35086e28cc1d08439147200846368a37053628a414a8a2b054228bc05b80b1015e0414017801b004e0b9419b832d144212a44f1863f0c8a1adc1f884010a9628c43a58a2503f617d401c8d0d131531b61518a3b003a10b46364dbf8bca15542d44d8d838a2a641818a2e9ad3070c0df8de29aab052c50f403180620f526a9c1b916ed1a5e2a68a2886b3176451181b505e2036405d8a2b056e00740358159020628b41808a2f1c660de41ac86970c12362c71f4d35838201740e881591a6a355430286090c5e05040048be31476))) (q (q (ReplayFast.packedGroup 6 0x2bc01080271ada008c0da8a230cca347c4c58d5f146d051e1008119144e094c519805f143e02bc0ef8147046628ec2a1800f145e0aac1588a2b145235b45ce865d146e199c3588d8514de28d45b68a30828f03541008119144e01c451c82531466017c50f8105015207445f28a3714560c8415682a7028e28ec51486370a861c8a119c2010232289c02f8a1f015e041415c82b3145e28a40e082f518e9077e1008119144e01c451c80131442017c50f80af020a12f451a808d03be08cc51d82b9145e070462e423383be004c5108071147212f451a84a50402046451382531466017c50f80af0a86003c6358a2f0a9a0ac451441df81aa08040388a3900be287c08280a903a22f9451b8a2b06420ab41538147147628a431886b303bd08061298a3300be11cc50f41df802628841298a33094a12f43908a348233017c50f8253146611cc3a582a914562f9402f8a1f056a28bc0e082af1452022c0578105005a04620d0c43102e712f41fb411d8042009c00e80d903a2035c2158a3680e301c4513811d056a1d2a08ec071144e00b41ab8a2f023a094c519810500be287c0b98b930c6601c451381c308ea004c510811b00ba02bc0168c171c1228a4157807f047a28ec18c85c10bb61e3208ec2531466041402f8a1f02e62e4c3198071144e070c02e871b0026288408e8be514560aa462c417380e2289c178802d047101c602f8a1f00e20bd40ef8a2e80e301c45158253146605cc51d85430342017c50f81c308ea02bc08283f11c06305a0efc07114560bc45168387065106861298a3300be287c08282a7055628a451782f503be2e4a0b9c0711456017c50f81c304a628cc23a8013144202bc082801d055a0be403f8c1703420bd45118a2f071603f40b981f080ff004c510802f00fd06860388a2b055a0be402f8a1f0386094c5198475015e04145ff8c1702b2308417882f5131617dc5174071803601c408fc081131502c62a18d6d004501c65f2805f143e070c1298a3308ea004c51080af005e090c0118543147601c403fc08b011a28a451a84330aae05ec1ff407180be287c05781c3145a094c5198475020a2ffc60b815905e20bd45118c5f145d008e6948c13079d004e0118013147602c4513805f143e06ec0448253146602bc0828021004e007415682f900e2035c70780fd0202262c5118a3702b2105451689f3168e28e417882f51c3628ba038c0131476017c50f81bb0112094c519805d015e10442198439085a189451a8a39146e1ac40384023802628ec02f8a1f037602241298a3300ba02bc5158be5023e18943588023086610e42168a35147228dc038c3a108ea35fc1e4402394562f9402f8a1f037602bc044805d023e189437080b1144e01c451682f5145e0bc401180131476059c017801b0042009c00e81a11472080403f82531466017c50f8475037600bc2ec84f5094a12a41fb8a348403094c519805f143e00740b38013147628ac011807105e202c451382f5145e28b40d08a3908ea009c01080d717ca06ec057808900ba047c31286e10c3a18f4082802f0402176427a84a5095228d42ab83fe840323042ab8dde8343009c01080d7005e006c6eb89c907060b946368340823f017c50f80b1144e01c417a8a2f05e228ac01180131476059c1298a33005e006c0108027003a1044210841b01ae28e451a85e71bae155c03fc2e50e7501c651580230162289c1298a3300be287c0108027003a01c4517807f082210545d680d71ade262c3808a2280ff28ac5f2835a80e3008c5f280b1144e0d6c1298a3300be287c0108027003a104420a80d7146e03ec6b7898b0efe288a011cbe5002628ec0588a2700be287c0dd8253146602bc082802f003a035415c82b3145e28a417a807f06b605bc210841b094a28e451a83ff0b021432009c0b1144e017c50f81bb0112094c51980af0a86108c009802314562f94181807113160bd41aa8a2e8047004c1298a330162289c2a1805f143e0a9c51484731b9d004e1298a330162289c2a1805f143e04140108027003a004c06c81d101ae28dc215842714721bdc51a401384a628cc21180b1144e150c02f8a1f0376022402e80af0c4618945ed86b100e2047c5158d6d0606008c4c58013000a0f3c09f8bf4823f017c50f80b1144e01c451682f5145e094c5198423037602bc044805d0c461b7c08f8543003a0682038c2531466108c02f8a1f037602bc044805d0c4a1ac43118bdb0162289c2a18105168e08c41198d6d002607ec51583cb144a01c463f898a823f094c51984230162289c2a1805f02ce287c0dd808900ba02bc082897705e20b8c08f844707e2188c3128b47182e08c45ed86b108ee35b4119801303f608041e5866900e209221f8c2531466017c50f81050042009c00e80d903a2035c51b842b084e28e44f68a34816300b4058835797ca0d5c51540b182ce0fc401680b106b50fc61298a3300be287c0108027005a007420884230842105451d8a39146e0adc4628c7d047a035c17180fb023e262c22b835916c50dd62f38b6286b7094c519805f143e02240dd8105015e11cc60b435585560ac45158a2917ca090c39e432180be287c0108027003a33640808a2f18ca0bd4513430b8802372451a4253805e0f5203bc25300ed0bce121862d04a7001411641df8c6a1d5a08ccc170163) (ReplayFast.packedGroup 6 0x77e0388a29053601744c58a2d1c5628dc0e88a2b00da047c02d8411086a10bc21b8a39146a28ec0d88d8d0386287a0d8c54d0116366a038c05d131601c45168241144a38ac51b81d1145601b4034805b003a31a40ef853f086a10bc21b8393070e28c451c8a351476288c51783e7011a0a8c0db8b7680e338ac51b81d1145601b4034811f003a28b40d88c6900e2104421a842f086e289451c8a35147607ec0468de105462f6c1008728836328b47158a3703a228ac0368069023e01744c5805b003a28a4045829b0cba19845ed81b10eba035c20884350c4628e4100cd8d1b9a287a0d8ca290116074402e898b00b60ab41558a3b145e2f4c5f140719c5628dc515806d00d20074634853f085e06c2036c58b00e228cc02e898b003a28dc0368a35040228a40498c65144e161c51d8d730546083429f824114490806519811f00ba262c51b806d146a31543578bdb046a0924513829b0eae08042fd82f11532287a124c235049601c400e80670552357453b423580da28d45198a3700e2007411a8a27055236ea11ac11f00ba262c62a86a917fa07fc14d85fb0b0e28ec5e988bd0556311a119c2f51b31080620a805d1316074402d8a2d070e28bc5e982f51c1219843ab406d80e2007404a8c65144e28dc519805d1316161c51d82a3041a0904512806d05a626fc5d7406d80ba262c2c38a3b146e0a8c1068241144a077c514829f147201b42eb827f17922e1c4a4406d80ba262c151820d048228940ef8a29053e28e420a83e103a2047c4b38a31073e345c0368d7083bf0a9c6fd40719466047c0ef85d500e2161c2c58a3b146e08046908a268403098c208805d13160a8c1068241144a09d4514829f03fe0802106c05d131607446ab407f80fe288a038c11f0b0e28ec02e898b0b1628dc1f081d115b6104402d800f003a08345138d8f144a28b41c98387144628bc03881b716b638645148ca30c123822106c05d13160f8420882a3145a0e4c1c38a23145e06dc2fd8a35086228e439385db18b61b020efca33041a077c56d420d84c6047c208805d1316161c2c58a3b146e175c13b827f145228940fe829f0403360451c854d05ed077e1c68a2c82e70f846c1411f823e0eba0a3ce191445047e2c38a3b023e289c2a18a33194e28d42008bcb1461047e00e82a91b76047c56d83471a41047e3c78d931ab904765e18236819b0a64355405d823a28ec02e8a331bb2007c040405d819a28ac6c88c1d146e07443328a230042287c0da805d082a377460f8a31144a0f640a386ab18220ec408f8a27047e09920a3c08b0eaa28a411f89ae801b10540da815b07be11cc0a3800d1a3504760668a2b02e628cc60e8a370762289c6b6811c828f056c1ef814682e71cac60e8dd1146d05266208a38828f06d42398aac823f10541ec8c86823b28cc1d88a271aca150c5128de10cc21a044fd8377065628b203bca330186289c03b8a25023a28ec6af8083131501de14a806103a21044061800f003a359451d8433087228d451c808d074235fc6b486230c361aac5ed860518220f2470b82f100ee30144c5411d852a0aec2198a35087228e46bf808d03a2104406a801d155e262c01c87e30c3e06e45114119947610e451c806103a21044102820d144a28a41498bd1016f05240e181c5061d00c60188236815f1e3c07e8a23020228dc03fca2d00e30bc4183830106120bfc50f8d35145d008e211829917ca0f8c0118a29011601c45138d6d136101c61f182350ee228bc1838a1f1ae211cc0e08d1a80470a645f280231b2635b4513405f8a621502011c3e3136226ba010c00f1659004e511898b0026008471d40138046007400982ad18f9008e0078029003200ac04a8a350836376c519402182b202b405a800f003a019c51387010efe090c00b82f1145e01e44e4860b06ee195c711850f0041004e511898b1456004c208801d01ae008c513805f00e20d646958411003a142a038ca2f06f2262c0098159015a02dc4d18a2518962d6c6e3405f9446262c208801d0026179c285801d1a55008e009801d0efe28bc69580218bce10442854013856e0ae4513877f145d003e01782531466004c510800f0822108420d81731471003e0098a2100be287c05781050042009c00e8071147208040a3800f147601fc21c80d7004628dc6b78c8501f6288c515898b02b209a2011c1190046288a08cc11f028e003c51d807f00e228e408e82010232289c1298a3300be287c02e80af0042009c3328b23192a262c5158cbb03be1abc3588bdb0c1e0bcc09d807883bf094c5198c95001e28ec0388a39040210e40098a21005e2e9c0b9c1731469047e0078a3b0232289c0388a390042009c0118a230cca2c8c4c582431455008e0a380711472047410082531466017c50f801b0e06047a007c0711472051c08e8201002628841298a3300be287c00d802103be28ac6428a37001e288c3818b7b1315003e011814700e228e401080131442077c5158c85146e080402f8a1f0232289c08e80af04a628cc2a1800f145e009c3328d79071632544c5843115b627841208a350d5e289436f82750d2e15b2011c14700e228e401080131442077c5158c85146e094c5198119144e150c08e820100be287c0578023036a288c33282c883bf094c5198119144e150c0388a39028e0474100805f143e)) (q (ReplayFast.packedGroup 6 0x1744c5807300d20004005406d800e28ac00180090042287c011805d131600c400581bb038606d45108a39144635bc034860517e201b45198d5f147627241788bd51b2d01b60118021143e06d45118d6f038628e40dd8a2101860f4c1858a3080d3008c0108a1f036a288c6b781c31472036402e898b11a201e45188c95198e28ca005c0071456000c0108a1f00460364061805d1316016c30d86ab17ea1e143028661000a01e411783c71c8d001e00180090062008450f802301fa288c0da8101146e0364061805d1316016c30d8bf50c0a00ec0348078800700240108a1f00460364061805d1316016c1218a2b020203f451b8a2302b206d4018861b0d56181460888d1001628c40038003168e08a437f80648063022c0448d7a8017008c06c80c300ba01b44c540098042287c01180d9018601744c5805b145e07040058a2b020203f451b8a2302b200c451382f513320024512403180160076515805d131602bc011400b806201744c5800b048a090c08c8a25040a289a005c02301b201744c5805b0042287c51781c100161aac330861b0c0a00c406180711462007451382f51c420bcc08f806f02e6019200ec03100ba262c00e8039144a081401180c1047900760188021143e28bc0e0805d1316016c01180d90016186c302807114620304007801d17ea386451189a300fe2892038c05d131600ec058400b806228bc0108a1f0046030405e800f01160234000800b145228d40388a25040e2f045188119016218145f8813b1346289a09dc2f50459046601180c100ba262c121823d144d02c601180d900ba262c007801d016e01cc6b7814680e300c40108a1f145e01744c5824500e2289c17a875080e338f4018ca2f006201c4513407f8046030c05840719c860bc40108a1f0382008c06c80c100ba262c02d861b0c0a047c038807f145628c408c80b6823f008c06c805d1316016c51b8d6f0202288c59b8a2a80ff008450f81c100ba262c02d802301b2186c30280c3017a02ec007843b00e228ac0818a2d05fe0c2403f8a2501633714032407f840a358a038c02300ba262c07e807e80630bc40108a1f145e070401180d9018601744c5805b006238844cc8243144a28ac0808a370013002430d8b470c0a000c036c8d100ea01a651883e100cb0f4c51940098046040451b8021143e036402e898b0012050429f8b911462182c468403185e2008450f8a2f0382008c06c80c300ba262c0ac8a231ade03f45158243006228c41e98a3307c201c4000800b17c218b2018c03b016e0f9c30f860500162fc41164023806228cc0328023086a35a451c4023806228cc02e898b00da008c513824300ca008450f81c1145e00740348d6b14520a545f280b10c1a1a14162867504c628945e483d0816302c451b8031146601744c5806d0046289c12180b7186d01960588a3700ca00c4519806d0046289c14a805d1316090c5f2811f146200ec1f3861f011a1caa08fc03114660e8c0188d4a816f00ec1f38d82816300c455b8a3280cb37fc51d80311aea28ca018c00f003a00c405a806480ef0bc4007801d02763662033c00f003a04f46aa40318046289c0188a3700ce01744c5806d04860a545f283e30be101960a5806480cf150c7204065943e01b40118a27052a01744c5824317ca016c0328a3b0a86108c05887730e5208c430d8005027e336a032ce2700630f040368023144e0a5402e898b04862f9400e8d5f00ee0f8420a8a3b006228a404982b301ae019450f80670e6e01c602d861b0d56187c65d86050cc2001403c813f0459019e0e08071145d00c60118a2700ba262c03682431abe28ec1e08077001e00c451782b900ce01c450f8cf5012228840df814880e3003c00e81bb038606d45108a3914460cbc2eb8195096a05f2033c023144e07fc045841500ba262c1f0806d052a090c5f2805b001e007430d86ab197618143308079045a04fc6aa40318046289c0ff808b082a01744c5806d052a090c5f2805b001e00745b286ab0cc208b417a8d54804701b401882b711d2008c6378a32804700c415782b70046019c51a8b8711c5019e01882af14520adc51d802308460ad4517806d17ca01744c5805b0a7e0b1c512402380ba262c51883dd00620abc514806d0576008c3b882891449008e02e898b14620f7401d8031056e28ec21182af1452022c15a8a2f052201b40338245144a008c516406797ca01744c58df10c3d00c6033806d00ba262c00e8031146e300c51a80b7146601c408cc245028902de0188a3700ce007421480d700562daa038c031146e019c00e83ed00e228e42158ba901ae28a42c28a3b0a9a16142ae875e80e301744c583e3083602340188a3700da2f9402e898b0b0a28ec14c80b70eb2187a018c031146601b415d805d131600746c58a25007209140b9860d0d0a372c11b81191b7501b6515806d00e2289c154803080e338ac51b8a2b00da01a400e81df00e210642098a3b146a0ab404a80d680e328ac6f68a2b023e01c4514829b1c5628dc0e8805d1316016c100808b0d5619843ab82f103be01b4034800f003a06c451a809501ae0aac1198a2e836328ac08f807114520a6c7158a3703a201744c5805b036208060ef8071145207fc5168a2b00da01a408f801d016a2f4c155838701ae161c16c80951476098c51a854d1b01) (ReplayFast.packedGroup 6 0x245c3b7858f07410b662e585c9122a16442ce8d390316030c16c8bdc8bd702644bf45918b96172448a85eb0b2213ec67545eb86da16042f545918b96245c00b85cb0316235c2e489150ede163c2ba8d2f07430d441b780d70d8e10421acc53714b1062e2e485cb06c616440c584f7122a34bc00b8591031613dc2e585c9122a13ec27e83630e2a0d142d083a104ba035c0f78bb08317172c0c585c9122a16441ac85a10b3a178c4e284ff80f215621acc5cb031617246998914831716441b18715068a13fc280862103150d561ac83548c43005c5d7857507321cbc2c6418b8b92062a2c8c3630c4216441b185ef0b9215d40c5c91b03162492310c5c90b96323448a45919202167c1b185ef068a26942c884db0d3a130230fc4f70a4917ee1c58d888bf323c40a545f787ba2c122f8c3dd15bd176e30a80a28bb313746a64119823231ec0b2815b18f208fc4db424184822a822dfc4a507ed16c6252816a83f7172c52540178daa005c0fd87408b5b0d4c6ad4579954e11cc592457389c2148a2aec3390b5106c61a28363127a06c22aac5af0b66210a230c46105d6164c2cc8a928a730dac697452d8a5a06140c18a7c8a5b000c0c08a4c8a17153458c44f58122299a22cc4db09c2116225ac0990005129e1d18e1e8927022445f448f868e0cea22bc5a908ab115c22a803288f3105420c841316a111de20c843e88e314ac0e68522888f1d4c6928540886f00742198d3885f7134417d4411888616321ffc2f5115e01ca12cc53904b2156a1f8c34704b60a2a10fc4d70256087a058c0b106850f3e2198b568797024c4d543b181122fca1d7c47104ed0e861b1834506750e5e01282f28727124424788808713136426a880a870b147c2c6438389aa11e2182c877060901ce01b80e302be01ca1adc08b05261aaa1acc907123a12143e1435784b62e1a1aac9070fae243424c8954852b0a5407689c30486382a194c82309222062190c02f003e04da18bc6550c6609da187ca4903e21492119c4d702560dfc1194127861e0494093430f8f9a04ac3cf42a185420a74577430b822e30d2171c93d17690a260d98288846b137411a40cb85c6032a0e0c1b30381051e01d8146801b03ac006430981d63542183c4cd15690c0e0458cbe8603036c61642ff85a6326217cc035195d0bde2378bba85eb06045d142f389ba34f2168c0f51a45018e03182d085e30d2458e42c989b6223a163c5ad0b610ade1a58aa4856308ac44b42af868a24ba153c5010de90a8e1a2893e853f03c4691429b81e21bf203cc4bd00f10a360298bbc8513037463842778376314a132c26718ad094e1c285d6849b09341f183df07b62842126c24d07d20f9450a424d96920fac50742499c262cd211ec5bf078e2da211acb4b11c634f2036c34b00d908ce09584d7031108c604c84d916c209ca117c56719f108b649984950fb108ae11584870f5108ae115848b092a23e2115c7b908fa1eea10bc25f042d05665668aa302b227920d8c36303622402106c34519810806494891f0906243a0ffcc9f0abd07ee245876c83bf06d40f241d582c2306a0e8c161196907060af878883630e5c1ca8b230bd5065e0608ce6815b127c36586cd0d4e19541e480b5015a07920cac4210a2611bc1e48ce1093d052621383f6828f0fa44f88c19079905160b08c1b17be32d20a0c1090c5104fe1a3825b1a0623744d0413d8c4227e419d413b869632da08fc55f0866375208cc119023e273c1208aca823f091411f89cc82332b1c4e582431589033612d83470519032e4158d5d06ba04546c9831e817b15e466840b786d617aa058c5f9067502be017801f026101fe04a84311aed01e60e9896c80ef2e94658407180e229ac0b189ba80e305740ab89a680df320c2ad406d85a60e52034c9d30631019e64b89d080cb159c3ba405d8ace026426c881c806309bc64e82e88047042c622402183b2142a00ec25b0abd004e2d2859d062d003e20b81c50c35002e0878196801303a4066400781d633da002c05115a5000e0018005144e0a5415181d4800b000c0028a2f052e0072001c0230006381c001805d0016008c0818007146a002470e40078042287c02e841f083a001a005c003001228cc01180c3020228dc209871c8013008450f802300ba10542118421146e35bc003ca3b002628e2001c0090006289c002cd7d0046030411d400380ba262c0028a2503f6008c06c80090006002c3028bf1045a003c336800714560934514822f0042287c0188337045606ec510400f800a28940fd8003001618145f8822d0012008c06c805d1316016c03b80310c35002e0028a2500ba262c01c80030042287c01180d9018601cc0ac8a231ade02dc0b98065146100160018021143e008c05e805d1316003c0058159144635bc0348605016e28c400286670cc22f6c358806701160234514896f1469019e02e898b0046008450f8159144635bc05b8a3101b2016c3558dcd00ce28e46638a3307c232e40b940058006008c0108a1f00ba262c0058159144635bc0348605016e28c402b8005001228b41c480ca800b01744c580b71462008c05e80bb001e07e4002803302e60e8c5194069801201744c58021143e002c001802301b2016c5f880310c3601dc0dd8bd51af5002e001802301b2001c515806d06ee3124001802301b2))))) (q (q (q (ReplayFast.packedGroup 6 0x30406881f289a309d44a2449b93d6279c1ec89e8893312641f383e1160512662fb8b06891327d41ec89f683d3038c0f444778f4a122442e4249849211dc6f98a04892b125424c84810fad12563f0848912a90f163ad83c488ef38441ec89fe88bb136c30f444b97ce279217ec52f0ad616f2153ca03140e15344f74161889e112c39f415782ae058437b87c082c31274245890b02af055c0b087af090e1eb20b0c157093a122c45841578b661714388868902c2055c2e488930aca06b4153845d1b390a9e0b0815711260a9c2d985c50e221a241d987a0854f05840ab847705fa16cc2e287190d46125424d848b0b92222c496881b0aca07746148dab098e133c153447782c2238424a848b0b661714388868908ed0bf624a816102ae16cc43c85c50e221a2438a416182ae05842d985c50e221a243898b5f0aca36740908d4f05fa121c0fd87d085fb07ec3de41618916127448385b30b8a1c44344816109c234da153c7c9054e08b20abc15705fa16cc2e287111a0e0e063ce84870f310bf624e848b02ae16cc2e287110d1205866cf880c82af055c0b086150b66171438886890b9236742b181ad08ba13443e541618e02241a0abc71b0972125424585b30b8a1c64351870f0d261c4434482dd0e4a36740ab816105fa0e0411f88588e3712e43d9471587662122381c219177d1c061a78d5888ef367c6a3881a81db03b423b426581b60992108c2050421079e07581e686170c34185411f823e156a37fc0e119251bf602d8bf480cb1364032414182c6050237dc0e91c19001e0dc8006895b133425641e78372079a1c9c8df0726125c44646f7893a121c3ea44d589aa1bda32ec34b0cba0bfa379c52f0de51be627e85ee8def136440f46e589b21b9237ac4d909aa208a176c4d505d91b9626887fe8dbf135426c87fc8d6f135435b46dd8cba0a1a36cc5670ac6221236ac4d910311b365c38ccb0afe0fda35acd930d690b2e16581ef06960e621b8c3710afa374a363c4e317551b0640284e718551ade26c87ea8d6b08dc15482868d67159c41f452799fe149a357c12b0d5101be6c9806e8d53159c3f846a19292009232eccad05150dce2e083730cb91a6e22785a886d3075c50d436786ce0da406b406985be01a234cc487093a1e8a34bc2df131a01a603487388d072edc2954681893a243a116c22d08fa122c3e7467f83b2035a33acdb308721e6a118c567046119be16f836b15820c7c27e89d302960d0c0168dea8cd3274c18f400f852e003a18dc10d063513ae1a387f682a71364266880e825b054c09644c989d61322333caa9063d19961b183450b8236cc332879a89ff15d46978c8d0b42167427f833c8ccb24146ae42a7854e13dc187466189b21344408465f8cbe1984201840114b51986597840714bd197e5308b3b080a2cc232ec4fd0bd9190e17285a88c6f1b64241887c879703cc0524017802e0f2a27ac01709e9115e00b845688ab005c22a41b1802e06c2146c01705190a8e00b82a283ff005c0ff407f802e01fa05ec017017918d600b8c02800b005c002462d802e2f02314c0171a7d0b2e00b82ca8c4b005c4624621802e1e1a2f5c01715a50d7e00b835e8bd3005c43b42e5802e0b922e7c0171b61154e00b8c688a33005c6bc448f802e35aa235c01713b5114600b8c6687e7005c693437d802e34aa1acc01719a90d0600b8cd8860b005c5d740d7802e035a019c01700650bc600b845085b315d412d81770bd10a7627b8ac0840307741c0418b8ec222ac05241798aea13dc1be8553191a167c5be833717f505de674835916f905be00b85c70b9617240c587790efa1dec48c89270a62146422784dd05b205bc0bb817b02f2206417883f307ea12f4172803303f2097c1e88b87017a0364100848f1112029c04c898512fa26044c181c5053a108433742018b8e062c0b78519065e356410042f199960cc465b416f802e171c0c585c9124e172c48c877d0a3213746dc8531089e0b6439f84c51a760fd444482e502de0d0c5c3834113920d241828819014e17aa0b7c0170b8e172c0c589190b92249c3be851909ba113c26283f307ea14c416c83d11a76222412f855708d60bc40198819014e041404c8979130e26044c18423054a15bc0de86f90c7a05ba28cc18b0b8e172c48c851909b617822c8c12b088e000a28cc5c70316164c2c788571252171438886891a7620d4444446b89ba146216cc3bd1b8611aa053c0a71b52013c02f418b8316172416c85f312490b660c582d90ac314c42b0819c8aa7136c27b85a30b3a13042a9837c8ac3136c27b85750bde2df428cc32d0bad0e862988b7c83170b6426e844f03160d5427b8793054e0c3a1bec4f70bd10b662e585c9122a0e8416c89110316235c2e785910d421b942b082bb0b1a10ec1be835106f21464646437d8b221a842e582d91222062c46b837d03c2203c4178a3d11f516462e5858f0e26171448b45618b96172448a83a105b224440c588d706f60e041a881e11a5e323440785a10b3a13fc5ac43a18b9617242ba891485b3172c2e489150aea16442ce85a10b96172448a82d901a203541b6825d0ac200bc05842d9802e0b642e5876f074217bc27e80d70b22172448a859d1a7221fc48985c11166351c5be8411101e2d6c079884f045202644bd43a1802e0b642e5818b11ae) (q (ReplayFast.packedGroup 6 0xd346fb421b8b8214e2034c9dd00d1027616f8669067901a6483821b0456005404e83710b820dac337832b00d108ae00a821b0b820ac4680805f0a620ef41dd85e90b521a6c178825f0d99086e483822f04360ac412b822b1535095e27085670ac634ec3e386d8843705e410d422f845e122c24387c4845f1a043ec421b814e0274163822f0656086c3d3809909b225fc614422f8ace1e9a08fc531023d06b619689a882ab0f1c383877913bd02764838c2f013a0b4c04e81ad002a357429a8934813b05542728155035a0054117834b050e0a3c04e83650f3636cc33a8399056607341f9409d8e2a0d2c147809d0b3a150416888e71a4508be00a81ad045e0d141ae882b073219940e3850b0b7a2e543a5422f985e05560aa88e102aa0054117834b051e0d7404e859d0a820a7c5e3422f802a08bc12b426d94d2310418a4257868a0d741ca422f82aa06b400a82df068a0d746ae882b0f06274c18f859d0a8223f4391826081972dbc3bf409d9aba095c0658345148e0d7416f86b50cce0c7c22b809d17022f1a0aac22f002a15042ce80cb02a908be5d2801502ab0d141ae8db9073214840aa41ad835a241a115c4d904370e0424e848b101906b6617801500be0d145d285d713521b7c0aac82b1962074c0e385288253159c54d401593ba08ac00a815502520adc17f82d317ce2d6c19387b4825300540aa812905a615542e28711092e1fa4683857110a504a619487ed108216cc2e287111a0e05e4433401584360ca400a82bb0252125c24181ad0db21aa42c38b87049608bc10e887c845f1bdc2ca873a825300543c7815505ae086c19481290b8a1c4434481ad114214c402f8751010a162c117856710e508be1d988810bee227a10dc32902aa155417d85c50e22086c24b816f045d086e1c986e70b961c1442f40158652124400a81ad835a086c2c785af0b661b94136421b8b8a1c4434483b3106a1b942c98c28825316bc2d988c882470d141b184fe802b124419485670c6e0ca424b849d11421fcc4398765113e14c402f85b305ba38c42ca81210252048c3888d4f0d122b3c3928559043615a400a423d96220eca00ac2290e1e1a4c38b86ed0a9208f41e18014835b131424b816f0cc206b443844c58fe621cc26c85b31c6206b409085cb1a9e226a248c3290aaa0bec2488a9b1852172c2c985c9133a04842628d4f10c2219436f8d94898b017c2ec8860892315542e287110652173411784970727159c41e422f90a220e411787e8865330bc0aa42ed8b1a14ac23882cd83de02f2136c1ad1192125c45b4179819a017a0aac15700be0554066ccfd00a203320aac1570a62017c34c8323076a34040bc8535174a05542b088cf04da0b341c98875043a2efa166c9a909b6085c262804b0f6909b635b85c50e221a2436285ab15361c6c248885a842f162c575868282ab05e40ab805f042e233c0aa85e1059a0e4c3ef887515362efc1a9826c82ab05e40ab805f042e17fc39b8ba5026636a4298869906462b3c66585d10bba1ed404280f702aa0b6c19c82ed147e0ca22eec6b7153618a22e8c15700be1cdc5678ccb02f214c43bd8569042e233c36f8ba5026636a434c8323076a1714388870f0d121b145ae85ab0f6a021407b81550a520ce42738a3f0bba1aca2d5c5d10bd612443578abe82f305e448342178aea1dea0bcc15700be0ef41dd85310ea21a641918d0105ca085c17885a91bba16ac2e2870f16ba1e140bc86428f0b017c36f87370ef60f142b987b50ad215d46a488568bd7159c41d44c583fe17ac22a833109891cde2c3877a8c87113c2e186428bff1cdc248816e84db09b42ff46678cce379a10bc699042d05562e181548f07364c4ab477f9a1a239c042477d814a23040c5477b9a821b7c2c68adb1ba91b7e2c28b6d1a811ace2b387f88c53211c35981ac85db309454d870f09aa1adc36f82ed0d262a0a22bc62908ad1d662c387588bef08a42fb44858f4a217424288688ef31c1c4f4823f13ed1d662c281030c410b6612d875905b11dd65cd817c8b0323d41f788ec8aff16042bf80d68edf136426688288e4716f41cc4489916a1c8c244476d961a24a2360c6c111851d7e26c88308ebb24c44a383c712050c662e08319188217b2366c6cd074a332a3adca4114e6000a3acc59d16f91d5e67e804d019905ce01c817282ab0e9c0aa455b817a156a0ffc03307ea07fa374c6e90e3d0bce27382f28eab230420845f18b8e172c4b443e78f062b741f385f08ea3329c65585588e97160c2c647419296251c2b5894e8e7b1cf41ef83eb14311cf650e83e316a51cc62e387308e7705bc441805d10251cde2e385cb12751cae67d828689db25cc4b584ed12b10a9e1538da48def1c4438b86770cd6091c37b8729813224da37bc883045221c21eec7290dee0f741f38b448e532d0c50483e116811c76521898f07ba2904001871d030629c2391c3e707c22c7a390ca9515222a3a38eca7907ba29ea38dc8550fd22f5c42b46f794160f64506469996b62fe45c344958dee27921aac49506a911de34c8476892b241c24a471589c22e5a0aec15d15451c064e285c28def2be41f08afc8c3f14fc126450b96e6301a153c50b04860a9a285cb0b0a162c6a2fbc5f713d60f7c4f445f787c60fac583449b8be625744a5847b1249126624c849a8b7b) (ReplayFast.packedGroup 6 0x4a62df816a824310ac33f40cd8116339204ec2df15e60d741a28531013a15642c38399059a0d5204ec3450bae20ac25b8cdd1aba097c1ae82df092201b2037c8dd02f1019603788d500ca033445885c10362019403788d5019a22c41b285c1068a0272066c90d0e0601a2032c90d00de23546dc84c700ca21f4094890e80cb2774406806f11aa242448685950e22192403288b11a7620ac1ae84c70f76059c5e381251b410196487890d00de235442689090b2a1c5c37682d3177e0bf410c806480df0484066806f121e17041b5837706561a5a090c0cd06ee055c48640cd80de243c2ba806f121e2434484835710fa086c458823d109901be484806f0ad215ac4858b8706ae092c43e890d13ba2034426821d0b2a0b0438887190cee1a24351826f05de061c618406f80de264445882df019a0d4448689dd101a254c2e2871109b2341c54d890b0ace2d3c43e409d85be1e0c04e40cd8d2a2432037c21900d22432032c5711215017e2b188048063264c4cb823f13290096012806913ba205c0b783ed00be0ed40188065110d017e02f85410a661a82018c3a5019a1a82012c53d043205bc03389dd024221540188025041206bc350806f00da136c6dc805d893a236a012c2df102e05bc0128887093a017438588da80630484033892110aa24a410c88b90ee20b74114872500621a34343866b0d26091c54182bb11b636e425b8a8d1915048629e853f043205bc03389dd023e1c443448149041206bc35082ef00de048403685d907120a2c373812b02a1082629f89dd04420d1c24989a9051e37a4018414980ce047c38b86ed0e2214fc4ee80950cc2082440987e910320a2c1118221068e009424982df05ca05243fd83f505fa2052104c06713ba1984344853d0a7e08640b786e705d20bbc16d81210256009436c806f00da17640a8c56710f500966f38b4f0a1200920a4c03100da27741478de8823f171461285af1245034e195824880db00c44ee81af07ee034c104806c81a700c40d783fd07ee034c4ee805f08a601b40be8ba51ab20d52036c4531c5d00c603389dd194e025408f8151043214fc29e829500da2f240a483fd07ee030c0698c050ab6092c229833d05b60c9c018824910e222b44444031994e09240a9828b11ca00c2145c6a915362062036c327052a05444ee806d02ae0a8c656828a84eb161c13a8b8685470a54036815700ce277406080bf01860fdc017834704b61fd214ac1510a7e019c65382a301860fdc60a81af05aa0c9c14a858509d50a56036826313ba0a543a2828a852b092445c892911b6205c097835305290a8e0a8853d0a7e0864033811f13ba329c04a8c05195a0a8c5e4814907fa0fdc06a80d30866156c1258c3b00a6114c19e82db0902163415d8d87090a0f8424c8801106208a43f744818be21202242c887102e00c604c803089030924243888685470544602853f00ce329c15183230902092445c892910aa236c2d6892089032774656858b07e20fea151c9dd09960c7c169834b178e155c544858d16e61cba0a8c9dd1562017c0668ab100be019c4ee8dd50186021406983a500d2047c151801b00aa0ef40a8832700e21202229c0c301aa0d1441242a3818603541518824823f27741478ab10a62017c6ea811f01a6114c2e1855c851f14f4104828f005e05f405f8cad05162754012428b868e0d5c12d858705150a3e14783fc84132f2456c880707ed081e2d48209023618b2033c4b3074232342ba8067040e12142c682751792089452c821509ee0672242c4b300ce14fc6978c8d0862167c242851b08ca0ac2242c9650a0a2d2c0ce4067896614c42ba84e51a5e0e842e08c8d0862329c04a854100d237544b3850109ee121418285530b160c8c07e83c5029e019c3e144859a5e17045ad84851b720c8a242c7b509091396272854116de34342c644e5994a31fc2c644b3804a10c44b08aed096634ea14ac9fd164e2cac58a829515e90b0e49089290ad624920eec0e904d632240ee82c289bb258c463822910c5125e2e0850c884318bc35384750842345402c4245807601d44e180e315a109061208245092e08fc3bc8473136d125e4ef847313690916383824504862a72120c49708e62a7c12089b888ff077423f44c58182338a24bc77915d10f864c7849707c2290a18dc0af026217a418d44c18b820d941368db28787167c1e144b595f2108457f42a7812a024c3b182a70f2d0e16435886d0a5e0e1223bc47710a9127640b888704630b0411843d98eb6290c1ec84978a5a2aec2968a4514e9124e6c98237181a030436e44919b262a2c19d448b95ce2b6c286438590ba21bc431838510d908461088236890f017440b43d5999a329c1ea83ad0981120624087aa890724844ac847b128d120609a8127014a12d43cf44578a5e12b2102c5b711862f64377406f840a01ba21bc3470c9d0c664a3812b10610b8601682e106310f0e2d185a711fd0eee2b58730873724844b5848112b10e5606880d30b050e4e193806c859b07ac166438589de0bc21c0c5ef070a0e6a0b0c4dd02c10b2e05d82ca869b136c295432981d6354a18fc2d30cb90aae15585fa85ff06ec24942fb8a5e0bc622684ac8567096c67e80cd0eae006c00f85d9051e16943ba8d42851f007421b83f684af26cc393422f868a0c141af83948457))) (q (q (ReplayFast.packedGroup 6 0x2240d986fb00120d6c57a8b0103f62bba080cacd03ba2792059cccd000f030c00380b307ae2be2059c0bf0182030c06f8afd15fe145456683f314aa03dc4f2803501fa2bc412f80b315f6101c0c78af716020a640808bf7027b14fc3da410195fa101c57b8af104d60402059c0df15fa145456680bf0182030c1f98294800f037c57e8aff01662be40038a5503c22b34139813d031f03f4578808700c2037c57e841701b2030c05f840704e22bdc57783a505260fe42a5818f17fa19cc30e8dcd037e2a8c6f78abc84fb30f455141e1810e018406f8afd04be0ca409e80df15fa07844f280f915e20a4c577827301be2bf4138c407079e0e9457b41e1837204f42b480df15fa105c0618989031a1b6c20184090816101c57d8af7074a37541e784a5054213cc44884f0831b01ac0ed825f017e063209ecb01027a2bc407c89e501fa2b3412f80df15fa02fc39386bf031b18240f0413d810e018406f8afd082e097c06c829901da1af430d83b103860632003c0b315f22bfc0038afb01be2bf457f840115ee03cc07780df15fa04f40b9c53f13ca1ed40b98ae2827b183c361813c800f037c57e841704be0364003843e827b097c06f8afd082e036421f400781e22b3407789e500c2037c57e841704be036435e800701e62bc4061829705320a4c57a8b0115de155c1fc89ad117609f42f2813c816709c41408afb075602cc52a80f3051d02ce57f827105022bec1d580b313ca03e4147c2a315e102ce1408afb0166097c06c82b315e203f4566828f14fe057c0c38cc906010ace1d582a385320a4c58083cf15dd0a3e06f8afd082e097c06c8cef00d6097c05f828f06010a0606f8afd05022bc4079829588062952147c31d02b10a0606f8afd05322c046558da284e3037c57e8aff082e09c452a80ef01e603c4578828f13ca016c56680df15fa105c12f80d90d7a001e00383b105020562003c05b0d7e1af43048007000201d2147c25f01be347457e428787620a064e98abc84e7100c57d427181be2bf4137c403194e2bea12fc0df15fa030c1f283df04b72bdc125c3d315f1091e077840714a908ce2008afa83f7155c6eb418f8a7e358457141018a7e2b8a07fc3e907c62bdc6558af881f705fc0c18abd021e0a0206fc0df0b0a2c0207ac9d51579037e07d89e501ea295401a80ff159a03640c780df15fe07ec6d3810100ea07760ac815f188629fa080c1fb15f2108c06f8aff02022bc414c80fb13ca016c07a8a55010e03fc56680d90c0a077430d81b3157907ee0c78af701ea080452a40df81fe2b340dc80f514aa03ec4f2842502022bc40c78af700b6037c30480bf03f6369c100cca703ff101457d41fb93ca2b340f0c30102b2057c0f041dd8c0e184c302818f15ee0404578829901f6279402d80f514aa021c07f8acd01b2077437d861b15ea06d4551840515f62e840bf8265066e2bba0eec423083e2be46e48afa831f141c57c842302022bc414c80fb01ea295407f8acd01b2063c29f81dc83c30c7453f41dd810e279402d861b0cfa1874309803515e21ed457181dd0df9063e07f8acd036606d40c6cabd13a62a8a0c4cacd13ca05640af866314fd033e35e87468007000c479818f10620804067894709ae082c4b581e1063206241bf8233152e059c04b818d119a23bc53282bb0b920fc44b8418d85be37a421b8d4306a2253434541898402063412d806f07420864110822303f625ca067c18f0ebe033c4b985c7040220c412382190442088c0fd85d30d22062417741fb8402000c47987950ac607ec4b8856904b6340c4c881ff119a0b7c09f4247800623cc0c78831041625ac0f0875f019e25cc2e38201056625c44908563087a13b4371420b82460802067c201068e35644b5818f1062082c4b184cf0b96080416c89710ac60fbc38f86d1019d082e300820190d6228c0c78831000623cc160820b04021f92105c8a3043a000c47982c1031e20c434f86770e51063e6a3839a831304943f2413b86de1be2091c3471ab2120a001c79500060b4c09d818f1a62048c4b5841108820d7a091c20b0276000c4908189119a0d8c4b985b906a21324246812312c5082e001818f03f7158c1ab8970831f04ec4ee8831031223341b189730b72171c1a88569031e15dc4b881fb12d6134c2b18bc483f7063c21c85850479063e001813b0ad20624466836312e616e41a882d3069627e412d82870432177a09dc00303120e4a091c13b128d000e0c780030b8e17244b9812312e1063e45181fb1062159c001896b09a6082c4518189048e2332001c1fb1062228c0c4818f12e214c46dc84e1014e0c6404c8003088e0b9c08787011509063e451856512b207ec418822b12c6133c0c488cd0f221dcc6dc84e1128e0c6404c83ef08f621ac1d9821d0d1a1a1c347867b0d721b44326827304e21034183818f04930a4c194422b89b636e20fdc8a30ace06244668247176607ec1158962848f0ecc435418d8ac625c20c4c09d06ba20ac1cd886b12e21b1c3f28167068a20c43af81250312192c3238bb30da20bac1778599048e12c40bd8962831306240c681db01322f1c4514247843208744518bc7056e175c078865a82f3234c0bc8802847f047c36c8c26847b15cc158421b8a7e01a20d8c019004e1d3c3c0813702f304ac3904151824e1c820a4c03719e1) (ReplayFast.packedGroup 6 0x2bdc00380df15fa030c201800a801b02fc06080c307e6295400380df15fa101c2018af70017375457d400781be2bf4252800700162af40068a55030a29fc00780550305003e00084a5000e002c55e800d14aa061453f8111000a1cfc659400d800a0004252800b0e7e2af4003817f01e22b340c08a7f02223512005c0df15fa001457f8417000202fc19a8af506720b7c0e28aef0016295407780f301e227945788acd060614541bc8657031207a2005c001066a2bd419c8aef000a2bfc0e280df15fa105c06c800b15e203f407c8acd13ca016c0c68e0880170004003817f06722bbc045833515ea0a840028aff038a0aec00589e501ee2b340c3804714fd002e06f8afd000a2bfc20b80010b4a16842d3825f00d600d471c84030f6a2bec203820715ed001e06f8afd000a2bfc20b800104be03640048a55010e002c56680f701fa2794578805b006a00340108aa3007e313c55e80070072026c57a800f0c2100fe01a805b010e18fc32086090c2e02e417c82bd013500e619a80008043045c61f400d800a2bfc00081bf0386071455e8aa315ea0c34600400b8012295406f8afd000a2bfc20b800101b2076c28a81b900162bd41858aa3080e2bdc00684f10db61b8431986591402079453f8db702b100360028aff018611d4125400b800a2bfc0dc80df15fa14540ed800101b202fc00581e503ce0de457880f902b2045c0a5400b800a2bfc06f8afd04be095a004c0df15fa001457f84170002036407780f301e227945788acd00b600241858af506f20a5c0f382870ca1002606f8afd000a2bfc0788acd0a2a03bc4f2825f01b2030c551815903be195432886090842091412d40058002097c06f8afd01b2002c56680ed000a2bdc00689e50042091401d86050c1618ec32b8009157a00e42038b5503ca295428780f317322bc4252837902d62bd408580ce807300e452a800b159a002455e818114fe01340008111007e04c201cc00515ee037c0058acd15fa02fc01c8232808f011c5cf403f800a2bdc06f8afd048e002455e817f000a2bdc000800b159a03b412f80df15fa03644f28021048a00ec20386050c162d5452a863b0cae03cc0f28af10a1e0de45cc8af5094a0c2c0b5810b154500260028af70002002c56680ed0b4a16842d3825f01be2bf406c800d13ca008402d8245080e182452a80f300122bc42ae8dc915de2bec209835a801b00140f08af6800b00144f280ef14aa002c56680df15fa02fc006803904e5003600289e501de295406f8afd001a03ec01f400d81be2bf4059800b159a00040768517000a27940778a5501f22bc450b800d01f7100c1d28afa81db06dc0da8af5019f0c2c551403f81de295400085a10b4e02ec01f803d15c629fc08880628167002c56680010b4a168405f815b0bf22a8a01cc18701f500160058acd00722a8c0da806b00b6000406f8afd01b2331c57c8415020203cc57880cf0c120d6c5778213016602340448afb157a046c00240b3800201ac0058acd198e2be408080f315e2016c01c8aa3036a037c57e841501b2033c304835b15de02cc1998af4819f01ac06f817315f902ce035800b159a331c57c810101e62bc406f8afd082a016c37d860502e500e600081171881008600580010b4a168405f85f902b1002e00085a50b4202fc07b89e5001617e40ae400b80162bdc05d80c30182146457880bf07e6295407b89e5000216842d3825f01be2bf418086050cda100c57d83a50342252455e854b001a1c340c28a7f02220154019828d04262b8c6b08aee801b000405d826b15c6015c172400b8186030405f83f303b9001e00085a50b42169c133855d15dd00060c78af7020a27940b68a5501e22b340b280df15fa145c0798af100b6001c12f80d9017e02ec0598af9082a0084580829901da003467886bd1546000401b80390df6186c0a78a7f15c62bd40d9810d06262af41d3828d0976002a010c0df15fa02cc57c841502da295408289e501e22b340798af1000e097c06181fb079a00040678af50bce0dd41a68020819f016c37d80ce83f7037c57e80b315f210540b68a55020a27940788acd0c1e1b0c3a3418f820a27940b68a5501e22b340b280df15fa001c004840115f60eac662416d8176030c00380c102da2b3428c8af1020a2794043805b09ce097c06f8afd01b2100c204840b080e2bec57b83a5181206842a58abd03f62c0420c8299031e0c0430286a50c3615bc2b681bd0c05063e08289e502ba058c0c78a7e83f7001c06f8afd08062bec2038af71812152c05d80c3018205b4566851915e204141388aef0526099c128866d027a1bfa0c7c0bf063905b608289e5006a001c12f80df15fa145c1e681650c16195c1448abd02da2bdc201818e81f703ec53f410581be2bf40778a55020a060e2038af6820b04142538af8820b03bc52a80f7159a001c06f8afd03c22bdc2018afb074a31340d084a5157a060c0d981fb02d604140858c41154507ee32286c30611078607781dd94aa05b606f840715f9040652a89e501be2bf40ed818d020218fc32a840715ee05b41448403157a063e1018afa82db037c57e850f173212942018afb097a2af40c181b302d9002607789e515f2097c06c803b00ea181430786090d86037c57e80f1159a03cc578841500c2097c06c8401087e2bec2878079157a)) (q (ReplayFast.packedGroup 6 0x15fc5f7406b801e29fc0008097007a021c56680dd030e01ac0108aff01662af425e81d316da18d457b845f01b62a8c096850f00f1036e25e8427174230541a4825d1a3205dc28440b3810e2b340078a7f030e008408481b301b218ac0e880b315ee194c5b6863d0b61021e04a800f14fe003400489e501b6329c57c83e30602040455e8185028203b4010808715ed040600483ed02022bfc25e8b85004101ae1f68101001e29fc00680dd0372061c289802103ca012c32a8af718220bdc035410193ca036c061cafb001e29fc4f28037001a04040618afc82032794080800f14fe00dc0068af707d201d430286a705ee022a080c9e50a7e2b8c00680010b16161457887b51602039414c814d0c1a1a142fe82c514aa098c68440f995c609ac578858b004103d61d2899b16e903861ef808b994e2be2010cafd0306008457e80e1001e29fc00689e5080e2bdc07a83010c0a183c201863b0d862bec04a8ca715f2105421f850f01162bfc03c8c4d157a129417a80ed1599022e0708415087e00343938421159a2a8c61f8115011503d657e826f092903b60078a7f030a042430286070c76184c0b5800f14fe061400081bf037a2bfc57a84310b9e11ac076408b880e2bdc0078a7f157a061400680010a1e10f404289e50e1a098c0e4800f0002069c0a58e0103e607dc00d81a90982137c04540b3801e29fc0c08109001a02cc65a89e500962bda06cc00f14fe18fc65040cf96ea2be205ac00d055a0ae4578805515e9012e1d2804b034902ce0078a7f0366075457e80e313e2050457f8af7198e2db457c84a507c60702043c4a516d901ae6fe8af880ab03a463b404d85ee256c65a403588060efc0288a548047003c53f800d03ae07340e98aa3159a2af40c081de801f008c0078af7009a00d457c842907a200d457c800f004601ac1d681390641013606c8afc807700ec1e64035801e2bdc011806b0a1e00341ed803508b613842328113009a2a8c2398c330d961a9c3178421174e09dc57f80f515f50136035803509c2003c232811308b62bdc1cf83db001a30f45668195010d00d60078af70046000466f8a5503fe00040118cdf14aa00d457e83c100d6143c0068055154611cc02684b50a3e2b340598ccf157902ce18b828880ab003c57b83db004600343a189e50602181435382f715fe2e8405a404d8046003c57b83db00d6143c006847319a61ab45c886cf04ee128c55e8069021e1d4a01ac00f009a2bda007c023001a03e457c80cf15fa0b4452a805515f600d44f280b3001d00d6067803480ab033c57e80f915f22dbc4f283e3019e2bf45b789e500460b4452a80f915f2015400683010c0a182c31786570d9e040422d8137021a043c5518abd08e609da080c02300d6143c0068c33093e2a8c237810d187a2bfc4ea8100819f03e40674101957a0a2456640cf819e2be207cc0f90a0e2bf207cc0f914aa0e8c2018b8d15f503ee2c58af081f300040118cde809b0364011c06b00462954000804d0bb503be5b789e48047008c55e8199050a01aa076caef04ca2bc2011c0ed159a36dc4f2802315ee01ac287800d05121954304830101de03ce1f1803881df36d4663849481db36dc0118af702fe01ac0c88abd04fa00340dd80ed0a3e2bfc1d786310c7a313c25284a916da2bea076c0df15fa2794006860508060c0457d8ca70929037e31d8168802306d40ef84730022194203dcb6f15ed0106580829915e100d65b78afc8047008c06d80dd006a2792011c00100462a8c03d8041016b2af4035850f001a0fa4180860b0cae0a2461e8acc80f7008c551817f0002073c0c88199159a101c2028afd15f618d403d89e5028e2bfc25e83fb04ba1b4c331404180f62792011c02308e6080457c402380d605fc00680b50d5a010457c840515f62dd425280df157a06ec01140df96ea01ac0cc89a8816b05fc035850f001a2e4432b827703be2af40c88acc80830e7c1ed80410a1e00345dc82f707922e9c57e8aff016a108c57d851f16022b340ef8a170caa18cc2c4827715e22af4133869d15dd0046353862f079200440a140d98002101c66f8a5480d701ac0ce409b8b1604f2035c00d00d62bf406f87bf01b22be404d83a300d62bf42888cc515fd037e00083e507d62bdc4f2805516f103660358afd019f0f7c05980648187105c2888cf0816711bc2398aff18862a8a04dcaf700d62bf4000840714aa013466f84b9014501ae035809b15f62bdc05980c1880a2952059c001009a337c25c8c0a8137000421384448117003428184e915fd021e6208afe80fb3384250406b800232f457c846300aa00344b284c50fb618d457f8afb08de175c4e38a55001e2de44f2400f87c6003a023c3e308e6003e6398300801b00345668009001e279201fc58915e100e62838af8806b01f4566402180020212007c15d02c630f453f400d82ca00244f2400b97ce2952004c0010105001e2008afc800302ec05f80010b420034566800714aa03bc4f2800902fe002c0af818914fe013418d400b800e295407789e501e62bc40028aff001a2b3406f8afd04be003c0058aee801f016c04582488017001c52a80ef13ca016c0798af1000a2bfc0068acd0372037c57e8515082e00042d285a10b4e03642ae8333157a2bd4044837917d50026003800914a9001e06f8afd080e) (ReplayFast.packedGroup 6 0x28c1a7804b15f60e8c68280348013002c0108a5500122f9c24a40098c12002c57e80eb001e29fc006800912ea2792011c04b15f6002c0034017997a02844e382848017008c0078a7f002e2bdc021804b15f6004420e81b9011a003401c8a550076002c4f2805b0d56182403a8ab71b4d00ee071844a8073005c57b804b03fd002e00b800b15ed008e2c585850081005e00881b9001e29fc006801700762a8c01c8a010c662e4432a860b007a02ac0f18b6f13ca008c039403d802200ec5518039001e29fc083804b15f610740dc808d001a2ffc13480e315e234344f2403988ea00e201dc04b15f6004420e81b9011a003c53f800d16de279401b80e300762af40e7803d01361bf201ec09100020a4406b842d16020a6407d403b93ca038c0078a7f00b6005c0258afb002210740dc808d001a12a41ff82f50c8218ec05c865103c6008e15f80fa802f003c53f817f030e0b4452a401180962bec008841b15f2107c6ba8b008017012c0058afa80232bfc008801700fa2bf200bc03b1602004407f89e500f600ec580801107b635d457c401180762c0402c8af5036e2bfc0258afb011a003c53f80010022279401b80e3079a021c30582970542195c5788017007a008c0e98a550a2e2af413c8afd0302050446c8af6802300ec580805915ea00fc0308055052e2bc42c5800f14fe2bfc01d8b010002016457a803f00c20154150801703a62af40c0810903ae2a8c0db800d15fa145c0a2801100f1018657f804b15f6018457c806b15fa331c6d1406b80c22be40078a7f198e2dac57b846908be1da201fc0eb01d200fa02acaff00762c0421c805915ea06dc0258afb011a003c53f80010c46186c3428651007a2954047804500aa05fc0c0809f157a098c0e980d7055a32445784055836e012c57d808d0c3619440068055183600fe578858915f900f60db800f14fe00340c3802100aa00fa01dc05915ea06dc0258afb011a003c53f82a500762bdc03f8a55007a0374010806b01de021e02d808680d700ec57b8aff011227941f1806a811301fc52a8021001e29fc06e803b15ee016457a82a5036e2bfc0258afb011a331c57c80610c3a184c65280f913b1021e5e783cc80ff00ec57b805915ea0a9457f8001198e2be4030807f15fa10ac46c82d1069e2dc4222407f836e012c57d808d001a0004075851717da05fc691403b80b22bd415281b700962bec046803b13ca002e202800a8077016c1f480e3179e00ea02ccaff00962bec00081d900fe10ac2478aef010e2bdc02c89e500b60fa4071803b0c12101452a808f06b22c0406681b3036a2af4551811506ce33b202cc08715ee2bfc0258afb00b22c043a480c080b3021c57b8aff03b2000403f842b091e012c57d80590682023c060405980962bec577854d001e29fc0008af1194a2b8c0fe861914aa0164222408780fe03bc03f80f3001e29fc01b8aff03b2000403f842b091e2bbc1e686070c26021c52a818704ca03ea043c6050cda0764000842b091e2bbc025808f11b20d6409082631b4a0a44128407f801e29fc0068afd0a2e01fc0a489e480ff0084005407d87ca0f7c03ccaf700d7331c57c40598e8a1854590404d80b211d431c86b119a5012e007806b14aa01f4022804b009a03d457b404d809a05fc02583ab085e01e455e807f15fe06fc0078a7f0212003465a86270c7604a2026c06b14aa01f402280010141012e0358a5500fa011400080a100fe2bfc57c846f00fa003c53f8079157a0424006817f009a2bdc0258afd01c2019203ec07f15fe01ac52a83ed13ca030c04380e501c62bf45788acd194e335c57c83e3075211bc0078a7f001a0b440348af708be01f417b407f8862003c53f8079157a04240358a55001a000404a8af700fe02940518b2102fe007c4f28cb502820fdc31380a9094a330a03fc00f14fe025457b8043086201e455e8109011201ac52a800104c6025c00f8045009e0fdc4a489e515c612942a5805b07d20704566807f0522095457781fd049e19c42fa839f0115025e04a8af700d6295400080a102fe025c0d18acc812f003c53f8079157a04240068cb50c56036204ac06b14aa0004684896716ce348a03cc06b14aa000404b8aff00f205fc68889d480f301e457e809715fe10c425e8dd515ee003c53f800d012a2a8c0838cb50c4e1a9c5dc80ce812b025c57f81d308620254000811519da0d9c4a1409780f22bf40358a55001a144404b80ad03262b340dc80eb03ca196436180e10e4d02b60358a5507da01e457e8745010d025e0358a5507da01e457e808702fe1d12043c9e501ce030a03cc06b14aa0fb4000807915fe021c25b809702fe1d143b089e5018603940718af1159a33fc1418b7303e9025e04384bf000201ac52a807915fe025c0b881c70e8a0b4456689e5028e2bda04bc087001e353c000806b14aa29fc31a809705a232b457b806908be208204bc087000201ac52a807915fe109c04a83ed032605d456681b9012e0fe405689e501c6030a056c54b05220114590803304c609540fc825915de093c3db80b4812f144c0078a7f001a0e741d283ab15ee2be422f83db08de02b2043c00100d6295403c8aff084e003c53f800d171e37545ba83f703262bdc57c839d159a117c1ed819480f3025425e81d303420fec5c7801f0a6e066c0518d3916e2)))) (q (q (ReplayFast.packedGroup 6 0x15a4208858d002e1104273800701ae04840e981d7156e232c00f859b1a5a032c034820b058600dc12080218042257201bc86d10de081442e401789fa0dc41be40138baa0cec19f82e7196100460228db9002216142c5851f088611040098c810a7e08640038d3b1a8e2f245b58039008205bc00b8037047e08d40a94039827617bc1b58bcd06da0c8c0ab82a701ad004669d80130072163429f8007002215ec2eb8aed18a200ea008c0390022163201bc9dd006e005a01cc039002614fc66b803b8656197a01cc013000e175c13f8adb15d900de1c4823e80630b0c398402f803a0eec4ae40258a1a34ec56d40218a5e00744af8ad50ac615ac6d7401d8b6a16ec4af401591ea23b447b852f0ad612b2009c01d1872004c00e89dd0aa20d1c00e8015055603f400989dd03e207342f781c9010635640348135024e01c453687e70f9900562c3801c8027004c29d801d01fa02141c88b7305a607b46ac80691a4604cc0938021150e0fac4d34013803a0e2c1c88b7313520b4c0f680070a8230342998587002635641fe818b002a04d40a8401d803a00941c78b73006e175a012c01d004a16342908db8804b007410681ef03d6001c012802f01aa08ba017c01d03d6001c10680250c4a00dc6dc4025818e03242c1401d9a8e00742c68069183a147c2208411032e07c427a81cb039217bc0cb832b003e1ed418a886f0fde212c3d2812f1089007e11d8d93119500760348d47003a110c078832b003e15046e0865e803f32ac00e8443065603dc003801f078a249200fc01119560074221832b006e03dc05f820b0ad214bc18784e709ee0f1403282f1122d007610580110af615f42b4800709ea07c427e837303960c942f6859f0b3a2fec2a0808517f200043da84dd10da217437988448023001c4ee8755072a07c2003c02f0022001c10a82b0800f14c4008803d0076007c5ee83f71a8216140038c8f006e148a003c531002200bc02b801f00762f741fb8d410b0a0094018803d0092014c02783d71a02040c05e80390a521614081856913ba3404273800706b21ccc01f88890daa007201fc48907ce0f641ee8379101100c62988011005e015c4ee803b0092013c10c802517ba0f5c6808031007e161408180bd0072034c00b403f8062004401d8531005e015c4ee804900a6013c012801f17ba0f5c5c38d4107ee26a410a8021007e0cc438e403f904211ec413403d8022007c298803b17ba0e842ba8d4107ee06b40334031802200bc02b80530062148423682b0806314c4008802f13ba012410c802500762f741eb8d010b1a0b340218017802e2152017c5310a8200441de82b0804b0044111806e802302040084021910e205c04c8903005e164200ec28b023e1c4c0b784d90e11005e0b7805c8023004401f803b0a6227740538017004a157c6c98c3b00d221544438817013208740188a4f0486294200bc011003a00fc1588351007636544ee80a70b1a14c45898bdd1a0200f427381d906b21434081844f059a2d2c4e0832b002e14fc01087b4807b356401d853117ba0cb41978ccb0e7e2aaa00ec011007e14c42c28b871a8230ec01281af0b2e0cb46ac4011802216141ab40118022007401d858d1a020b346ca853117ba00e401e401d802201bc01d8d950c2a14c400e83f1027e082405082df138100460378d010021010e29f80d2807f00fc02180458a4200da021c03f007614c45ee8d010bae011452485230b0a2e1c02384f5008624e4261873f0e9a1152021c5851a82010c5c34047808a148c2c2825d170d011601f803b0a622f741eb8d010a3e0bb419583c4807f00ec01f852b0b0a2e1c6c98d41088614942988bdd07ae340402283f509f2035c6d680470a7e0efc0348d4f08ee0c7408c82410fad011e2988c3b0a8101162c28d41170e175c021c5310dbe0fdc2a0827b035d0106195819e807f1384158403d8a1a08f201dcae50a6200ec16981af0b0e0edc01e8b87003602741a28db9135211640368363150100f657282d3035e14c4680858b0b0e0edc01e859709c2094c293806d086213e4182403d8b0e2e1c13a8c3a80772b9429885871a722b6c01d84db042d00ee29883f71baa06bc13a854080730d846fc402f803600bc56c8596806f147411e403583b20b8a001c00310ba0f1c42a403386ce232a011c94106850086188811c802f21543968856802314c400e82210446340c1fa8032801f1ba4377400783a6068405e8d408003004457e8009000e0f4400f800f15ee012c57d8001080a005c52a401180962bec0078da2800f003c57b800900962bec2148006801f2f2c004c00f0016002456681c9000207c40a789d31055003e0048acd00160724007814f0786119c158400d8872179c4fc400b801e29fc551810700962bec57c841b00122b34006800100162bf40088af7080a29540108da7009a008c57f402180122b340228b8880232a8c57c802100222952011c51f0fb500460048acd0022012c57d800d008d0086551800b15fa002456683a905a1002e0258afb00122b34201840114aa2bdc028829f053605fc55e800b01ce00465bf89e4801710ec0078a7f00122b340068b7f13ca125401b807501be1812004c00d000200440dc800b15fa0084075851514aa008c57b8d2302fe079432a800900162bf40108a5500462bdc0008d2300a2) (q (ReplayFast.packedGroup 5 0x3334105801d004200340eb83950af2004c00a844d11d9004e1608731115100366308c630b19002e000800712c2002c00689dd0efa004c0ec8c630b1a0e1c59e8a6308062cfa009c00713ba00446fc8db9068a0b3c17181d302fa004c0168934801b002c003800c8017002400b803700160d8c1938380801700dc00580110b0a14aa00bc0370016004400b852a8033002400d801f003200dc005401f8036131c003800109ce055c399801f0d760b1c4538c28803f01a400d84e3081e146c004801109f613f41b885c101ae2b645e4845900c6040c3ac803a8037001c6dc801b0916007c006858c803f001c00d8b6300d236e40ab80090882318c06881d31a5a00ca00dc0071b72055c034800909f613f400b837101ae362c00d8dd70076163200dcad91255006600480070072007c006c39518c1002e00880070baa146c1cc800d0b19002606480c50176024c04880070a1a00240d5831f055d002600c80290016294c11280088017344c1a380c90c2a00ac1e8808f0032024c00389611ab22dc439583bf007a06c4032847d0ed5000600080c700520324062850d046e00ac2b483d1004e024c04880070046342c61a83630646055c3b3800b0f2a08a43b14009818e00a411b802b01920f4405d801916f201a43ca878b0ec605543bb4001808215a4000803b006a001c4b08011003613ec27e84510a56333410584e309c20f2c01f80090a862cd4599840314b9006e2b480010076006c105800709ce0b0c010848b1a76138423d87408083006c195403f8552084201ac58b0001006e000858b199a001c2b48001007600dc16182d3059e0d1400d81d30069006e6dc84e1068a0b4c16780070036004c17180770b35006e16b82d3059e001c129838709c20d742e186c904c20f145bc84e500361694164403d98fe187a01dc00700d200ec13f82d30c2a08842eb8d5916e2055c29f8493007a07641b4403d85a601a413f8c7f19ae001c26882bb12c2114427d8435049a0b1c2e287190d4600f40bc837b06a2004a01ec82d02ad00ee003803915b6055c5738497016e143201cc069006e31fc00389610b1614fc01c80691792331412686d909c2131c54d822c807301a429f858b19ae0e3432f403789f613f418240018ad2163428d8db90001007e2c6851b1b7100062b4858d0882104400389610022007c1918157041600dc27e8ab706fa00e40008543162e2b5c599858106f22ca42478b0f0a9a21b411487b080730ad45ad8239005a083c05840378ad2001c00f81570646163422082c30a1a055c10584e701a208ec55b8037183a026c0cf401f8ad2163428d8d3b0ad2163400b84410956) (ReplayFast.packedGroup 4 0x1182000c2b10002004427085248003001427e800700160e5400080130b19000600284fd13ba004400581d9178e001c1ca81d703a60344666800900022584273858b0076048c2388385002a00842708211089200641e38ae116a62c245618ab308fe11e4075822704520bfa002cccd0016002400084e7000e00145b18c6118c6003401d81230042005c270844900320f1c5a9873d07ca02145a64017800a31840058c631a620094006400580160024000800709f6114400b858d0c42178c2f382cb000a0cac1708c8304d90066105892508ae245a002c4e702ae0c8c5fc820b000a13741a38d590892115c24d40178016004e1a38b708017002c00c800109ce001c009820b002a005c2be85e30bce006c431889d043a0b046a388290e5219e45d982ef024a1f7200dc0070416006c22684cd08ae21b4452821d0582008c2578167004e007c3464027800e087439282e90f620b6c39c866e8047087400386d7003f19ec3948d471065006e44a8ad512a221744ae889908ae14bc2cc854f1b7a20d200bc019001600040038961002e2b541958b3c802f139c00080190026082c00b852f05e2218c44e8547137a231a00bcccd000e000400c800b041624941e3832b1671005647a88ed05f623aa009c00700322254005800109ce122c4ee876f070a))) (q (q (ReplayFast.packedGroup 3 0x5c26d83d50efa22a404c8a5d000226a41a2832a8027001c00089a90016351c1058017129a004c4368015114a0d1447a821d0461004e00084db1a76002c105801d0a5e15ac2a286ed0e6a1bac378800109b6004c00388950d81005e00e8833102e20dc41386ef0dd61bc423d805f10420fb41798204802b2b2400040138002113c158400d806224a2005c9dd0002136c0088525000e00040098157053a003400585c909ce0b1c2e287110e1e2d7455c86f517d21352009c22b000100360348001042a113c003821b1c9202bc098817b02c1002e000800b089e01a429f81388017001c2f94009924a0f1c4ae40058256) (ReplayFast.packedGroup 2 0x252a002c3b90009004e6a3800b0706001c4a6820b124a0b0c29785630dd21512006c0070002002c6a3820b002e007400984d9000e002c492856300020e5c273800c8027001c000800b1a8e082c00b8013078e1db44ae84d90ac60e5c273802e802b098c5c140138002136c69d80070016004c0008d470416)) (q (ReplayFast.packedGroup 1 0x2400983c7002a0012009c94d0ac634ec443821d043d003e005820b003a004c6a380070002005c26d8d3b000b0e0c44a8005003a25344a78931001e) (ReplayFast.packedGroup 0 0xd54008800108ba001c005820b1a8e00044d484db002e0034007875d0006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23927 : (runProg 6 (evenMask 217) (s23927,get4 s23927 0) p23927).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H4_R1.H4 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 12] [60] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [60] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 20] [60] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 46] [60] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 54] [60] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  intro h26 h28 h30 h38 h44 h64 h76 h84 h90 h93 h102 h107 h114 h116 h120 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u108 := (R u44 Z2242 44)
  have u50 := (R u114 Z2560 114)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u120 (R u116 (R u114 Z2693 114) 116) 120)
  have u124 := (R u120 (R u116 (R u114 Z2703 114) 116) 120)
  have u100 := (R u120 (R u116 (R u114 Z2704 114) 116) 120)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u118 := (R u126 (R u120 (R u114 Z2809 114) 120) 126)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s23927 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4964 u124 124),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u1 Z825 1),(R Z6841 u28 28),(R u1 Z825 1),(R u1 Z825 1)⟩,(R u38 Z1925 38),Z3339⟩,⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),(R Z5251 u100 100),(R (R (R Z191 u76 76) u84 84) u100 100),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨Z1114,Z7100,Z1114,Z1114⟩,(R u44 Z2247 44),Z3547⟩,⟨⟨(R u71 Z370 71),(R Z5668 u100 100),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1372,(R Z7596 u28 28),Z1372,Z1372⟩,Z2443,Z3825⟩,⟨⟨Z653,Z6067,Z653,Z653⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),Z2866,(R Z4584 u124 124)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z5019 u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u114 Z897 114),Z6885,(R u114 Z897 114),(R u114 Z897 114)⟩,(R u7 Z1995 7),Z3386⟩,⟨⟨(R Z295 u102 102),Z5294,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u7 Z1146 7),Z7216,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u44 Z2266 44),Z3616⟩,⟨⟨Z440,(R (R (R Z5700 u100 100) u115 115) u124 124),Z440,Z440⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z7707,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,Z2495,Z3874⟩,⟨⟨Z692,Z6732,Z692,Z692⟩,(R u1 Z1672 1),(R u121 Z2957 121),(R (R Z4758 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5095 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z973,Z6924,Z973,Z973⟩,(R u120 Z2064 120),Z3446⟩,⟨⟨(R u71 Z321 71),(R Z5471 u124 124),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1193,Z7378,Z1193,Z1193⟩,(R Z2342 u125 125),Z3694⟩,⟨⟨Z514,(R Z5772 u124 124),Z514,Z514⟩,⟨(R (R u93 Z1498 93) u125 125),Z7769,(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,(R (R (R u114 Z2611 114) u118 118) u122 122),(R (R Z4002 u76 76) u100 100)⟩,⟨⟨(R u7 Z722 7),Z6759,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1765,(R u121 Z3057 121),(R (R Z4845 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5168 u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1072,(R Z6996 u28 28),Z1072,Z1072⟩,(R Z2161 u58 58),Z3501⟩,⟨⟨(R u7 Z338 7),Z5610,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 Z1276 121),Z7473,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u126 Z2386 126),Z3757⟩,⟨⟨(R u44 Z559 44),(R Z5821 u124 124),(R u44 Z559 44),(R u44 Z559 44)⟩,(R u93 Z1582 93),(R Z2771 u125 125),(R (R Z4182 u84 84) u124 124)⟩,⟨⟨Z774,Z6805,Z774,Z774⟩,Z1825,(R Z3234 u64 64),(R (R Z4887 u76 76) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4990,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z845 65),Z6848,(R u65 Z845 65),(R u65 Z845 65)⟩,(R u38 Z1939 38),Z3353⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5257 u100 100),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1125 u118 118),(R Z7134 u28 28),(R Z1125 u118 118),(R Z1125 u118 118)⟩,(R u44 Z2251 44),Z3564⟩,⟨⟨(R u1 Z392 1),(R (R (R Z5675 u100 100) u107 107) u115 115),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1376,Z7617,Z1376,Z1376⟩,Z2451,Z3840⟩,⟨⟨(R Z675 u30 30),(R Z6411 u28 28),(R Z675 u30 30),(R Z675 u30 30)⟩,Z1638,(R u120 Z2914 120),(R (R Z4614 u107 107) u124 124)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z5034 u124 124),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z926,Z6889,Z926,Z926⟩,(R u71 Z2010 71),Z3413⟩,⟨⟨(R u7 Z304 7),(R Z5312 u124 124),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1161 71),(R Z7250 u28 28),(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2310,Z3644⟩,⟨⟨(R u26 Z457 26),(R (R Z5707 u100 100) u124 124),(R u26 Z457 26),(R u26 Z457 26)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u124 124),(R Z7734 u28 28),(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R (R Z1445 u76 76) u84 84) u124 124)⟩,(R (R Z2505 u108 108) u128 128),Z3878⟩,⟨⟨Z701,Z6740,Z701,Z701⟩,(R u65 Z1695 65),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z4775 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5117 u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z996 u28 28) u52 52),Z6938,(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,(R u57 Z2086 57),Z3452⟩,⟨⟨(R u71 Z326 71),(R Z5489 u115 115),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1207 u56 56),Z7404,(R Z1207 u56 56),(R Z1207 u56 56)⟩,(R u62 Z2351 62),Z3713⟩,⟨⟨(R Z540 u76 76),(R Z5782 u115 115),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u126 (R u93 Z1536 93) 126),Z7798,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,(R Z2638 u52 52),(R Z4050 u84 84)⟩,⟨⟨(R u71 Z736 71),Z6772,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1787,(R u62 (R u57 Z3129 57) 62),(R Z4860 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5176 u84 84) u124 124),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1082,Z7017,Z1082,Z1082⟩,(R (R Z2186 u108 108) u122 122),Z3508⟩,⟨⟨(R u7 Z342 7),(R Z5618 u107 107),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),Z7515,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,Z2402,Z3784⟩,⟨⟨(R Z620 u29 29),(R Z5837 u124 124),(R Z620 u29 29),(R Z620 u29 29)⟩,(R u93 Z1591 93),Z2825,(R Z4473 u100 100)⟩,⟨⟨Z783,Z6811,Z783,Z783⟩,(R u44 Z1833 44),(R (R Z3258 u125 125) u128 128),(R (R Z4909 u84 84) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4995 u100 100),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z853 65),Z6858,(R u65 Z853 65),(R u65 Z853 65)⟩,Z1977,Z3372⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z5273,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1129,Z7147,Z1129,Z1129⟩,(R u44 Z2256 44),Z3570⟩,⟨⟨(R u65 Z421 65),(R Z5680 u100 100),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1385,Z7660,Z1385,Z1385⟩,(R u44 Z2459 44),Z3859⟩,⟨⟨Z679,Z6716,Z679,Z679⟩,Z1646,(R u57 Z2943 57),(R (R Z4701 u115 115) u124 124)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5049 u115 115) u124 124),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z942,Z6893,Z942,Z942⟩,(R u71 Z2018 71),Z3424⟩,⟨⟨(R u7 Z312 7),(R (R Z5445 u100 100) u107 107),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u71 Z1169 71),Z7275,(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2320,Z3651⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z5759 u107 107) u124 124),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u93 Z1481 93),(R Z7743 u28 28),(R u93 Z1481 93),(R u93 Z1481 93)⟩,(R u121 (R u114 Z2538 114) 121),Z3882⟩,⟨⟨Z705,Z6747,Z705,Z705⟩,(R u65 Z1703 65),(R u57 Z3021 57),(R Z4809 u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5131 u84 84) u100 100),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1047 u29 29),Z6948,(R Z1047 u29 29),(R Z1047 u29 29)⟩,(R u121 Z2117 121),Z3469⟩,⟨⟨(R u71 Z330 71),(R Z5504 u124 124),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1222,Z7418,Z1222,Z1222⟩,(R u62 (R u38 Z2362 38) 62),Z3733⟩,⟨⟨(R Z545 u107 107),(R (R Z5794 u107 107) u124 124),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1553,Z7822,Z1553,Z1553⟩,Z2744,(R Z4131 u84 84)⟩,⟨⟨(R u71 Z745 71),(R Z6783 u28 28),(R u71 Z745 71),(R u71 Z745 71)⟩,(R (R Z1813 u100 100) u107 107),(R u62 Z3191 62),(R (R Z4868 u76 76) u107 107)⟩⟩,⟨⟨⟨Z161,(R Z5210 u100 100),Z161,Z161⟩,⟨(R Z1101 u30 30),Z7060,(R Z1101 u30 30),(R Z1101 u30 30)⟩,(R u44 Z2196 44),Z3521⟩,⟨⟨(R u71 Z362 71),(R Z5636 u124 124),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1341,(R Z7578 u28 28),Z1341,Z1341⟩,Z2423,Z3803⟩,⟨⟨Z629,(R (R Z5864 u115 115) u124 124),Z629,Z629⟩,Z1597,(R Z2850 u56 56),(R Z4486 u100 100)⟩,⟨⟨(R Z805 u76 76),Z6822,(R Z805 u76 76),(R Z805 u76 76)⟩,Z1897,Z3318,(R Z4925 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5001 u100 100),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z864,Z6868,Z864,Z864⟩,(R u7 Z1987 7),Z3378⟩,⟨⟨(R u38 Z267 38),(R (R Z5283 u107 107) u124 124),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R u7 Z1139 7),(R Z7192 u28 28),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u44 Z2260 44),Z3610⟩,⟨⟨(R u65 Z428 65),(R Z5686 u100 100),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1390,(R Z7691 u28 28),Z1390,Z1390⟩,(R Z2478 u64 64),Z3864⟩,⟨⟨Z684,Z6723,Z684,Z684⟩,(R Z1656 u128 128),(R u57 Z2947 57),(R (R Z4739 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5061 u84 84) u100 100),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z967 u84 84) u115 115),Z6898,(R (R Z967 u84 84) u115 115),(R (R Z967 u84 84) u115 115)⟩,(R u71 Z2023 71),Z3430⟩,⟨⟨(R u7 Z317 7),(R (R Z5452 u100 100) u124 124),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1175 71),Z7300,(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2332,Z3675⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z5766 u124 124),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R u93 Z1490 93),(R Z7753 u28 28),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u121 Z2551 121),Z3947⟩,⟨⟨(R u7 Z714 7),Z6753,(R u7 Z714 7),(R u7 Z714 7)⟩,(R u38 Z1723 38),(R u57 Z3031 57),(R (R Z4839 u76 76) u100 100)⟩⟩,⟨⟨⟨Z88,(R (R Z5148 u84 84) u107 107),Z88,Z88⟩,⟨Z1056,Z6985,Z1056,Z1056⟩,(R Z2131 u107 107),Z3475⟩,⟨⟨Z334,(R Z5591 u100 100),Z334,Z334⟩,⟨(R Z1229 u84 84),Z7454,(R Z1229 u84 84),(R Z1229 u84 84)⟩,(R u62 (R u38 Z2368 38) 62),Z3739⟩,⟨⟨Z551,(R (R (R Z5809 u107 107) u115 115) u124 124),Z551,Z551⟩,Z1578,(R (R Z2766 u118 118) u125 125),(R Z4162 u84 84)⟩,⟨⟨(R u71 Z751 71),Z6792,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1819,Z3211,(R (R Z4875 u76 76) u107 107)⟩⟩,⟨⟨⟨Z166,Z5237,Z166,Z166⟩,⟨Z1105,Z7074,Z1105,Z1105⟩,(R u44 Z2243 44),Z3530⟩,⟨⟨(R u71 Z366 71),(R (R Z5663 u100 100) u107 107),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1363 u28 28),(R Z7590 u28 28),(R Z1363 u28 28),(R Z1363 u28 28)⟩,Z2431,Z3820⟩,⟨⟨(R u93 Z641 93),Z6039,(R u93 Z641 93),(R u93 Z641 93)⟩,Z1614,(R u120 Z2855 120),(R Z4509 u100 100)⟩,⟨⟨Z811,Z6834,Z811,Z811⟩,(R Z1920 u102 102),Z3323,Z4936⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4979 u100 100),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z827 1),(R Z6842 u28 28),(R u1 Z827 1),(R u1 Z827 1)⟩,(R u38 Z1928 38),Z3341⟩,⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),(R (R Z5253 u100 100) u115 115),(R (R (R Z192 u76 76) u84 84) u100 100),(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨Z1116,Z7121,Z1116,Z1116⟩,(R u44 Z2248 44),Z3548⟩,⟨⟨Z386,(R (R Z5670 u100 100) u124 124),Z386,Z386⟩,⟨Z1373,Z7605,Z1373,Z1373⟩,(R Z2448 u107 107),Z3830⟩,⟨⟨Z654,Z6075,Z654,Z654⟩,Z1633,(R Z2877 u115 115),(R Z4594 u107 107)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z5020,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u114 Z909 114),Z6886,(R u114 Z909 114),(R u114 Z909 114)⟩,(R u7 Z1996 7),Z3388⟩,⟨⟨(R Z296 u102 102),(R (R Z5305 u115 115) u124 124),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u7 Z1148 7),(R Z7217 u28 28),(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u44 Z2267 44),Z3619⟩,⟨⟨(R u26 Z446 26),(R (R Z5701 u100 100) u115 115),(R u26 Z446 26),(R u26 Z446 26)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u124 124),Z7713,(R (R (R Z1442 u84 84) u90 90) u124 124),(R (R (R Z1442 u84 84) u90 90) u124 124)⟩,(R (R Z2501 u108 108) u128 128),Z3875⟩,⟨⟨Z693,Z6733,Z693,Z693⟩,(R u65 Z1689 65),(R u121 Z2961 121),(R (R (R Z4759 u76 76) u84 84) u107 107)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5097 u84 84) u115 115),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z976,Z6925,Z976,Z976⟩,(R u120 Z2076 120),Z3447⟩,⟨⟨(R u71 Z322 71),(R Z5474 u107 107),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1203,Z7382,Z1203,Z1203⟩,(R Z2344 u125 125),Z3696⟩,⟨⟨Z515,Z5773,Z515,Z515⟩,⟨(R (R u93 Z1499 93) u125 125),Z7771,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,Z2632,(R (R Z4014 u76 76) u107 107)⟩,⟨⟨(R u7 Z723 7),Z6761,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1768,(R (R (R Z3069 u107 107) u115 115) u124 124),(R (R (R Z4847 u76 76) u100 100) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5170 u84 84) u124 124),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1076,(R Z7000 u28 28),Z1076,Z1076⟩,Z2180,Z3503⟩,⟨⟨(R u7 Z339 7),(R Z5612 u115 115),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1277 121),(R Z7491 u28 28),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u126 Z2390 126),Z3759⟩,⟨⟨(R u44 Z561 44),(R (R Z5830 u115 115) u124 124),(R u44 Z561 44),(R u44 Z561 44)⟩,(R u93 Z1583 93),(R u62 (R u38 Z2780 38) 62),(R (R Z4184 u84 84) u124 124)⟩,⟨⟨Z779,Z6807,Z779,Z779⟩,(R u44 Z1827 44),Z3254,(R Z4888 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4992 u100 100),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z847 65),Z6849,(R u65 Z847 65),(R u65 Z847 65)⟩,(R u38 Z1940 38),Z3355⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5268 u107 107),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1126 u118 118),(R Z7136 u28 28),(R Z1126 u118 118),(R Z1126 u118 118)⟩,(R u44 Z2252 44),Z3566⟩,⟨⟨(R u1 Z398 1),(R (R Z5676 u100 100) u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1377,(R Z7633 u28 28),Z1377,Z1377⟩,(R Z2452 u107 107),Z3841⟩,⟨⟨(R Z676 u30 30),Z6713,(R Z676 u30 30),(R Z676 u30 30)⟩,Z1640,(R u120 (R u116 Z2923 116) 120),(R (R Z4616 u107 107) u124 124)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5037 u115 115),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z935,Z6890,Z935,Z935⟩,(R u71 Z2012 71),Z3415⟩,⟨⟨(R u7 Z305 7),Z5433,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1163 71),Z7258,(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2313,Z3645⟩,⟨⟨(R u26 Z459 26),(R Z5753 u107 107),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124),(R Z7736 u28 28),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124)⟩,(R (R Z2506 u108 108) u128 128),Z3879⟩,⟨⟨Z702,Z6741,Z702,Z702⟩,(R u65 Z1698 65),Z3018,(R (R Z4782 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5125 u84 84) u124 124),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1023,Z6939,Z1023,Z1023⟩,(R u57 Z2089 57),Z3454⟩,⟨⟨(R u71 Z327 71),(R Z5492 u124 124),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1210,Z7412,Z1210,Z1210⟩,(R u62 Z2354 62),Z3725⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z5784 u124 124),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u126 Z1541 126),Z7800,(R u126 Z1541 126),(R u126 Z1541 126)⟩,Z2719,Z4054⟩,⟨⟨(R u71 Z739 71),Z6779,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1788,(R u62 (R u57 Z3130 57) 62),(R Z4861 u76 76)⟩⟩,⟨⟨⟨Z141,(R (R (R Z5185 u84 84) u115 115) u124 124),Z141,Z141⟩,⟨Z1088,(R Z7043 u28 28),Z1088,Z1088⟩,(R Z2187 u122 122),Z3512⟩,⟨⟨(R u7 Z343 7),(R (R Z5623 u107 107) u124 124),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),Z7532,(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,Z2404,Z3786⟩,⟨⟨Z621,(R (R Z5845 u115 115) u124 124),Z621,Z621⟩,(R u93 Z1592 93),Z2836,(R Z4476 u100 100)⟩,⟨⟨Z794,Z6813,Z794,Z794⟩,(R u44 Z1836 44),(R (R Z3259 u125 125) u128 128),(R Z4911 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4997 u100 100) u115 115),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z854 65),Z6862,(R u65 Z854 65),(R u65 Z854 65)⟩,(R u7 Z1981 7),Z3373⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5275 u124 124),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1132 7),Z7153,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u44 Z2257 44),Z3572⟩,⟨⟨(R u65 Z422 65),(R (R Z5682 u100 100) u115 115),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1386,Z7668,Z1386,Z1386⟩,(R u44 Z2461 44),Z3860⟩,⟨⟨Z680,Z6717,Z680,Z680⟩,Z1649,(R u57 Z2944 57),(R (R Z4703 u115 115) u124 124)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5052 u124 124),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z943,Z6894,Z943,Z943⟩,(R u71 Z2019 71),Z3425⟩,⟨⟨(R u7 Z314 7),(R Z5446 u100 100),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1171 71),Z7277,(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2323,Z3663⟩,⟨⟨(R Z488 u76 76),(R Z5760 u107 107),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u93 Z1484 93),(R Z7748 u28 28),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u121 (R u114 Z2541 114) 121),Z3883⟩,⟨⟨(R u7 Z707 7),Z6749,(R u7 Z707 7),(R u7 Z707 7)⟩,(R u65 Z1704 65),(R u57 Z3022 57),(R Z4828 u76 76)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5134 u84 84) u100 100),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1049 u29 29),Z6952,(R Z1049 u29 29),(R Z1049 u29 29)⟩,(R u121 Z2119 121),Z3470⟩,⟨⟨(R u71 Z331 71),(R Z5588 u100 100),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u120 Z1223 120),Z7427,(R u120 Z1223 120),(R u120 Z1223 120)⟩,(R u62 Z2364 62),Z3735⟩,⟨⟨Z547,(R Z5798 u107 107),Z547,Z547⟩,⟨Z1560,Z7826,Z1560,Z1560⟩,Z2757,(R (R Z4142 u84 84) u100 100)⟩,⟨⟨(R u71 Z746 71),Z6785,(R u71 Z746 71),(R u71 Z746 71)⟩,(R (R Z1814 u100 100) u115 115),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R Z4869 u76 76) u107 107)⟩⟩,⟨⟨⟨Z162,Z5215,Z162,Z162⟩,⟨(R Z1102 u30 30),Z7061,(R Z1102 u30 30),(R Z1102 u30 30)⟩,(R u44 Z2198 44),Z3524⟩,⟨⟨(R u71 Z363 71),(R (R Z5645 u115 115) u124 124),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1352,Z7581,Z1352,Z1352⟩,Z2425,Z3805⟩,⟨⟨(R u93 Z631 93),(R (R Z5868 u115 115) u124 124),(R u93 Z631 93),(R u93 Z631 93)⟩,Z1598,Z2851,(R (R Z4495 u100 100) u115 115)⟩,⟨⟨(R Z806 u76 76),(R Z6829 u28 28),(R Z806 u76 76),(R Z806 u76 76)⟩,Z1911,Z3319,Z4930⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5012 u107 107),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u26 Z866 26),Z6875,(R u26 Z866 26),(R u26 Z866 26)⟩,(R u7 Z1990 7),Z3382⟩,⟨⟨Z268,Z5285,Z268,Z268⟩,⟨(R u7 Z1141 7),Z7195,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u44 Z2261 44),Z3611⟩,⟨⟨(R u65 Z430 65),(R Z5689 u100 100),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1391,(R Z7696 u28 28),Z1391,Z1391⟩,Z2482,Z3866⟩,⟨⟨Z686,Z6724,Z686,Z686⟩,(R Z1657 u128 128),(R (R u57 Z2948 57) u58 58),(R Z4741 u76 76)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5063 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z968 u84 84) u115 115),Z6900,(R (R Z968 u84 84) u115 115),(R (R Z968 u84 84) u115 115)⟩,Z2030,Z3441⟩,⟨⟨(R u71 Z318 71),(R Z5453 u100 100),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1182,Z7302,Z1182,Z1182⟩,Z2334,Z3677⟩,⟨⟨Z499,Z5767,Z499,Z499⟩,⟨(R (R u93 Z1495 93) u125 125),(R Z7754 u28 28),(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,(R u116 (R u114 Z2589 114) 116),(R Z3974 u76 76)⟩,⟨⟨(R u7 Z716 7),(R Z6754 u28 28),(R u7 Z716 7),(R u7 Z716 7)⟩,(R u114 Z1746 114),(R u57 Z3032 57),(R (R (R Z4840 u76 76) u100 100) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5156 u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u93 Z1058 93),(R Z6993 u28 28),(R u93 Z1058 93),(R u93 Z1058 93)⟩,Z2136,Z3489⟩,⟨⟨(R u7 Z335 7),(R (R Z5596 u100 100) u124 124),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1235,Z7461,Z1235,Z1235⟩,(R u126 Z2377 126),Z3753⟩,⟨⟨(R u44 Z553 44),(R (R Z5810 u107 107) u115 115),(R u44 Z553 44),(R u44 Z553 44)⟩,(R Z1579 u29 29),(R (R Z2767 u118 118) u125 125),(R (R Z4170 u84 84) u115 115)⟩,⟨⟨Z758,Z6793,Z758,Z758⟩,(R u44 Z1820 44),Z3231,(R Z4876 u76 76)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z5248 u100 100),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1107,Z7075,Z1107,Z1107⟩,(R u44 Z2244 44),Z3531⟩,⟨⟨(R u71 Z367 71),(R Z5664 u100 100),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1364 u28 28),(R Z7591 u28 28),(R Z1364 u28 28),(R Z1364 u28 28)⟩,Z2435,Z3822⟩,⟨⟨(R u93 Z644 93),Z6051,(R u93 Z644 93),(R u93 Z644 93)⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),(R u120 Z2859 120),(R Z4511 u100 100)⟩,⟨⟨(R u1 Z814 1),Z6838,(R u1 Z814 1),(R u1 Z814 1)⟩,(R Z1921 u102 102),Z3326,(R Z4954 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4981,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z840 65),(R Z6843 u28 28),(R u65 Z840 65),(R u65 Z840 65)⟩,(R u38 Z1931 38),Z3351⟩,⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),(R Z5254 u100 100),(R (R (R Z193 u76 76) u84 84) u100 100),(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨Z1119,(R Z7128 u28 28),Z1119,Z1119⟩,(R u44 Z2249 44),Z3550⟩,⟨⟨Z387,(R Z5671 u100 100),Z387,Z387⟩,⟨Z1374,Z7607,Z1374,Z1374⟩,(R Z2449 u107 107),Z3833⟩,⟨⟨Z657,Z6091,Z657,Z657⟩,Z1634,(R u120 (R u116 Z2910 116) 120),(R (R Z4602 u107 107) u115 115)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z5022 u107 107),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z911 u84 84) u90 90),Z6887,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,(R u7 Z1997 7),Z3390⟩,⟨⟨(R Z297 u102 102),(R Z5308 u124 124),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u7 Z1149 7),Z7241,(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2295,Z3620⟩,⟨⟨(R u26 Z452 26),(R (R Z5703 u100 100) u124 124),(R u26 Z452 26),(R u26 Z452 26)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u124 124),Z7717,(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R (R Z1443 u76 76) u90 90) u124 124)⟩,(R (R Z2503 u108 108) u128 128),Z3876⟩,⟨⟨Z699,Z6735,Z699,Z699⟩,(R u65 Z1692 65),(R u121 Z2962 121),(R (R (R Z4766 u76 76) u84 84) u124 124)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5100 u84 84) u124 124),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z982,Z6927,Z982,Z982⟩,(R (R Z2078 u100 100) u102 102),Z3449⟩,⟨⟨(R u71 Z324 71),(R Z5477 u107 107),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1205 u56 56),Z7398,(R Z1205 u56 56),(R Z1205 u56 56)⟩,(R Z2346 u125 125),Z3708⟩,⟨⟨Z518,(R Z5779 u115 115),Z518,Z518⟩,⟨(R u126 (R u93 Z1530 93) 126),Z7777,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,(R Z2634 u52 52),(R Z4022 u76 76)⟩,⟨⟨(R u7 Z725 7),Z6763,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1771,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R Z4848 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5171 u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1077,Z7002,Z1077,Z1077⟩,(R (R Z2183 u108 108) u122 122),Z3505⟩,⟨⟨(R u7 Z340 7),Z5613,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 (R u93 Z1279 93) 121),Z7494,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,(R u126 Z2393 126),Z3760⟩,⟨⟨(R u44 Z564 44),(R Z5833 u124 124),(R u44 Z564 44),(R u44 Z564 44)⟩,Z1586,(R u62 Z2781 62),Z4227⟩,⟨⟨Z780,(R Z6808 u28 28),Z780,Z780⟩,(R u44 Z1829 44),Z3255,(R (R (R Z4896 u76 76) u115 115) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4993 u100 100) u107 107),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z849 65),Z6851,(R u65 Z849 65),(R u65 Z849 65)⟩,(R u38 Z1948 38),Z3357⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z5270,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1127 u118 118),Z7145,(R Z1127 u118 118),(R Z1127 u118 118)⟩,(R u44 Z2253 44),Z3568⟩,⟨⟨(R u65 Z415 65),(R (R (R Z5678 u100 100) u107 107) u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1379,Z7636,Z1379,Z1379⟩,(R Z2453 u107 107),Z3854⟩,⟨⟨(R Z677 u30 30),Z6714,(R Z677 u30 30),(R Z677 u30 30)⟩,Z1643,(R (R u120 (R Z2928 u118 118) 120) u128 128),(R Z4619 u107 107)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5040 u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z938,(R Z6891 u28 28),Z938,Z938⟩,(R u71 Z2013 71),Z3417⟩,⟨⟨(R u7 Z306 7),(R Z5441 u124 124),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1165 71),Z7265,(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2316,Z3647⟩,⟨⟨Z462,(R Z5754 u107 107),Z462,Z462⟩,⟨(R u93 Z1475 93),(R Z7741 u28 28),(R u93 Z1475 93),(R u93 Z1475 93)⟩,Z2507,Z3880⟩,⟨⟨Z703,Z6743,Z703,Z703⟩,(R u65 Z1700 65),(R u57 Z3019 57),(R (R Z4801 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z5129 u84 84) u100 100) u107 107),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1044 u29 29),Z6941,(R Z1044 u29 29),(R Z1044 u29 29)⟩,(R u57 Z2095 57),Z3456⟩,⟨⟨(R u71 Z328 71),(R (R Z5501 u115 115) u124 124),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u120 Z1212 120),(R Z7413 u28 28),(R u120 Z1212 120),(R u120 Z1212 120)⟩,(R u62 (R u38 Z2356 38) 62),Z3727⟩,⟨⟨(R (R Z543 u76 76) u107 107),Z5785,(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R u126 Z1542 126),Z7802,(R u126 Z1542 126),(R u126 Z1542 126)⟩,Z2735,Z4094⟩,⟨⟨(R u71 Z740 71),Z6780,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1790,(R u62 Z3181 62),(R (R Z4866 u76 76) u124 124)⟩⟩,⟨⟨⟨Z153,(R (R Z5188 u84 84) u124 124),Z153,Z153⟩,⟨Z1089,Z7046,Z1089,Z1089⟩,(R (R Z2188 u108 108) u122 122),Z3517⟩,⟨⟨(R u7 Z344 7),(R Z5630 u124 124),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),Z7547,(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,Z2407,Z3789⟩,⟨⟨(R Z623 u29 29),(R Z5848 u124 124),(R Z623 u29 29),(R Z623 u29 29)⟩,(R u93 Z1594 93),(R Z2848 u56 56),(R (R Z4478 u100 100) u107 107)⟩,⟨⟨Z800,Z6817,Z800,Z800⟩,Z1871,(R (R Z3260 u125 125) u128 128),(R Z4914 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4998 u100 100),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z856 65),Z6864,(R u65 Z856 65),(R u65 Z856 65)⟩,(R u7 Z1984 7),Z3375⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5278 u107 107),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1135 7),Z7158,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u44 Z2258 44),Z3579⟩,⟨⟨(R u65 Z424 65),(R Z5683 u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1388,(R Z7688 u28 28),Z1388,Z1388⟩,Z2463,Z3861⟩,⟨⟨Z682,Z6718,Z682,Z682⟩,(R Z1654 u128 128),(R u57 Z2945 57),(R (R Z4704 u115 115) u124 124)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5053,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z964 u84 84),Z6895,(R Z964 u84 84),(R Z964 u84 84)⟩,(R u71 Z2021 71),Z3427⟩,⟨⟨(R u7 Z315 7),(R Z5447 u100 100),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1172 71),(R Z7297 u28 28),(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2325,Z3666⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z5761,(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R u93 Z1485 93),(R Z7749 u28 28),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u121 (R u114 Z2542 114) 121),Z3884⟩,⟨⟨(R u7 Z710 7),Z6750,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1712,(R u57 Z3029 57),(R (R Z4829 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z5136 u84 84) u100 100) u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1053,(R Z6961 u28 28),Z1053,Z1053⟩,(R u121 Z2126 121),Z3471⟩,⟨⟨(R u71 Z332 71),(R (R Z5589 u100 100) u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u120 Z1224 120),Z7437,(R u120 Z1224 120),(R u120 Z1224 120)⟩,(R u62 (R u38 Z2365 38) 62),Z3737⟩,⟨⟨Z548,(R (R Z5800 u107 107) u124 124),Z548,Z548⟩,Z1563,Z2758,(R (R Z4143 u84 84) u100 100)⟩,⟨⟨(R u71 Z748 71),Z6786,(R u71 Z748 71),(R u71 Z748 71)⟩,(R (R (R Z1815 u100 100) u107 107) u115 115),(R u126 Z3209 126),(R (R Z4872 u76 76) u107 107)⟩⟩,⟨⟨⟨Z163,(R Z5217 u115 115),Z163,Z163⟩,⟨Z1103,Z7063,Z1103,Z1103⟩,Z2207,Z3525⟩,⟨⟨(R u71 Z364 71),(R Z5648 u124 124),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1358,(R Z7588 u28 28),Z1358,Z1358⟩,Z2427,Z3806⟩,⟨⟨Z632,(R Z5871 u124 124),Z632,Z632⟩,Z1604,(R u120 Z2853 120),(R (R Z4506 u100 100) u124 124)⟩,⟨⟨Z808,Z6831,Z808,Z808⟩,Z1914,Z3321,(R Z4932 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5014,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u26 Z875 26),Z6877,(R u26 Z875 26),(R u26 Z875 26)⟩,(R u7 Z1992 7),Z3384⟩,⟨⟨Z285,(R Z5290 u124 124),Z285,Z285⟩,⟨(R u7 Z1143 7),Z7202,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u44 Z2262 44),Z3613⟩,⟨⟨(R u65 Z431 65),(R (R Z5691 u100 100) u124 124),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1392,Z7698,Z1392,Z1392⟩,Z2484,Z3868⟩,⟨⟨Z690,Z6730,Z690,Z690⟩,Z1659,(R u121 Z2955 121),(R (R Z4742 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5066 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z969 u115 115),Z6910,(R Z969 u115 115),(R Z969 u115 115)⟩,(R u38 Z2041 38),Z3443⟩,⟨⟨(R u71 Z319 71),Z5466,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1183,(R Z7322 u28 28),Z1183,Z1183⟩,Z2336,Z3689⟩,⟨⟨Z500,(R Z5769 u115 115),Z500,Z500⟩,⟨(R (R u93 Z1496 93) u125 125),(R Z7758 u28 28),(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,(R u116 (R u114 Z2590 114) 116),(R (R Z3978 u76 76) u84 84)⟩,⟨⟨(R u7 Z719 7),Z6756,(R u7 Z719 7),(R u7 Z719 7)⟩,(R u114 Z1758 114),(R u57 Z3033 57),(R (R Z4841 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z5163 u84 84) u107 107) u124 124),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u93 Z1064 93),(R Z6994 u28 28),(R u93 Z1064 93),(R u93 Z1064 93)⟩,(R u44 Z2149 44),Z3498⟩,⟨⟨(R u7 Z336 7),(R Z5608 u107 107),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u57 (R u26 Z1239 26) 57),Z7463,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,(R u126 Z2380 126),Z3754⟩,⟨⟨(R u44 Z555 44),(R (R Z5812 u107 107) u124 124),(R u44 Z555 44),(R u44 Z555 44)⟩,(R u93 Z1580 93),(R (R Z2769 u118 118) u125 125),(R (R Z4172 u84 84) u115 115)⟩,⟨⟨Z770,(R Z6796 u28 28),Z770,Z770⟩,Z1822,(R Z3232 u64 64),(R (R Z4881 u76 76) u124 124)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z5249 u100 100) u107 107),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1110,Z7077,Z1110,Z1110⟩,(R u44 Z2245 44),Z3545⟩,⟨⟨(R u71 Z368 71),(R Z5665 u100 100),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1365 u28 28),(R Z7592 u28 28),(R Z1365 u28 28),(R Z1365 u28 28)⟩,Z2437,Z3823⟩,⟨⟨Z647,Z6055,Z647,Z647⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),(R u120 Z2860 120),(R Z4512 u100 100)⟩,⟨⟨(R u1 Z817 1),(R Z6839 u28 28),(R u1 Z817 1),(R u1 Z817 1)⟩,(R Z1922 u102 102),Z3328,Z4956⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4989 u124 124),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z843 65),(R Z6847 u28 28),(R u65 Z843 65),(R u65 Z843 65)⟩,(R u38 Z1937 38),Z3352⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5256 u100 100) u124 124),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1124 u118 118),(R Z7132 u28 28),(R Z1124 u118 118),(R Z1124 u118 118)⟩,(R u44 Z2250 44),Z3563⟩,⟨⟨(R u1 Z389 1),(R (R Z5673 u100 100) u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1375,Z7613,Z1375,Z1375⟩,(R Z2450 u107 107),Z3837⟩,⟨⟨Z663,Z6099,Z663,Z663⟩,Z1637,(R u120 (R u116 Z2911 116) 120),(R (R Z4603 u107 107) u115 115)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z5027 u107 107) u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z924,Z6888,Z924,Z924⟩,(R u71 Z2007 71),Z3412⟩,⟨⟨(R Z298 u102 102),Z5309,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u71 Z1158 71),Z7247,(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2304,Z3642⟩,⟨⟨(R u26 Z456 26),(R Z5704 u100 100),(R u26 Z456 26),(R u26 Z456 26)⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124),(R Z7733 u28 28),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124)⟩,(R Z2504 u128 128),Z3877⟩,⟨⟨Z700,(R Z6738 u28 28),Z700,Z700⟩,(R u65 Z1694 65),(R u121 Z2963 121),(R (R Z4772 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5101 u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z6936 u28 28),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,Z2083,Z3451⟩,⟨⟨(R u71 Z325 71),(R Z5486 u124 124),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1206 u56 56),Z7400,(R Z1206 u56 56),(R Z1206 u56 56)⟩,Z2348,Z3710⟩,⟨⟨Z519,(R (R Z5781 u115 115) u124 124),Z519,Z519⟩,⟨(R u126 (R u93 Z1535 93) 126),Z7797,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,(R Z2635 u52 52),(R (R Z4042 u76 76) u124 124)⟩,⟨⟨(R u71 Z733 71),Z6764,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1773,(R u62 (R u57 Z3125 57) 62),(R (R Z4859 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5174 u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1079,Z7009,Z1079,Z1079⟩,(R (R Z2185 u108 108) u122 122),Z3506⟩,⟨⟨(R u7 Z341 7),(R Z5615 u124 124),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z7512 u28 28),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,Z2401,Z3763⟩,⟨⟨Z599,Z5834,Z599,Z599⟩,(R u93 Z1590 93),(R u62 (R u38 Z2792 38) 62),(R Z4364 u124 124)⟩,⟨⟨Z782,Z6810,Z782,Z782⟩,Z1831,Z3257,(R (R Z4903 u76 76) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4994 u100 100),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z851 65),Z6856,(R u65 Z851 65),(R u65 Z851 65)⟩,(R u38 Z1949 38),Z3359⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5272 u115 115),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1128 u118 118),Z7146,(R Z1128 u118 118),(R Z1128 u118 118)⟩,(R u44 Z2254 44),Z3569⟩,⟨⟨(R u65 Z418 65),(R (R Z5679 u100 100) u107 107),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1384,(R Z7645 u28 28),Z1384,Z1384⟩,Z2454,Z3858⟩,⟨⟨(R Z678 u30 30),Z6715,(R Z678 u30 30),(R Z678 u30 30)⟩,Z1644,(R u57 Z2938 57),(R Z4666 u124 124)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5041,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z940,Z6892,Z940,Z940⟩,(R u71 Z2016 71),Z3422⟩,⟨⟨(R u7 Z309 7),(R Z5444 u100 100),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1167 71),Z7273,(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2318,Z3649⟩,⟨⟨Z473,(R Z5757 u107 107),Z473,Z473⟩,⟨(R u93 Z1476 93),(R Z7742 u28 28),(R u93 Z1476 93),(R u93 Z1476 93)⟩,(R u57 Z2518 57),Z3881⟩,⟨⟨Z704,Z6745,Z704,Z704⟩,(R u65 Z1701 65),(R u57 Z3020 57),(R (R Z4804 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5130 u84 84) u100 100),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1046,Z6946,Z1046,Z1046⟩,(R u121 Z2115 121),Z3458⟩,⟨⟨(R u71 Z329 71),(R Z5502 u115 115),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u120 Z1217 120),Z7416,(R u120 Z1217 120),(R u120 Z1217 120)⟩,(R u62 Z2358 62),Z3729⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R Z5788 u124 124),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R u126 Z1546 126),Z7811,(R u126 Z1546 126),(R u126 Z1546 126)⟩,Z2740,(R Z4116 u124 124)⟩,⟨⟨(R u71 Z742 71),Z6782,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1791,(R u62 Z3182 62),(R Z4867 u76 76)⟩⟩,⟨⟨⟨Z156,(R (R Z5192 u84 84) u124 124),Z156,Z156⟩,⟨(R Z1097 u30 30),(R Z7058 u28 28),(R Z1097 u30 30),(R Z1097 u30 30)⟩,(R u44 Z2194 44),Z3519⟩,⟨⟨(R u71 Z361 71),Z5634,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R Z7568 u28 28),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,Z2413,Z3801⟩,⟨⟨(R Z625 u29 29),(R Z5852 u124 124),(R Z625 u29 29),(R Z625 u29 29)⟩,(R u93 Z1595 93),(R Z2849 u56 56),(R Z4484 u100 100)⟩,⟨⟨Z804,(R Z6819 u28 28),Z804,Z804⟩,(R u38 Z1879 38),(R (R Z3261 u125 125) u128 128),(R (R Z4919 u84 84) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5000 u100 100) u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z859,Z6866,Z859,Z859⟩,(R u7 Z1986 7),Z3376⟩,⟨⟨Z247,(R Z5281 u107 107),Z247,Z247⟩,⟨(R u7 Z1137 7),Z7181,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u44 Z2259 44),Z3609⟩,⟨⟨(R u65 Z427 65),(R (R Z5685 u100 100) u124 124),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1389,(R Z7690 u28 28),Z1389,Z1389⟩,(R u44 Z2472 44),Z3862⟩,⟨⟨Z683,Z6720,Z683,Z683⟩,(R Z1655 u128 128),(R u57 Z2946 57),(R Z4716 u124 124)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5056 u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z966 u84 84) u115 115),Z6896,(R (R Z966 u84 84) u115 115),(R (R Z966 u84 84) u115 115)⟩,(R u71 Z2022 71),Z3428⟩,⟨⟨(R u7 Z316 7),(R (R Z5449 u100 100) u115 115),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1174 71),Z7299,(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2330,Z3670⟩,⟨⟨(R Z491 u90 90),Z5764,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u93 Z1487 93),(R Z7751 u28 28),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u121 Z2550 121),(R Z3903 u84 84)⟩,⟨⟨(R u7 Z713 7),Z6751,(R u7 Z713 7),(R u7 Z713 7)⟩,(R u38 Z1713 38),(R u57 Z3030 57),(R (R Z4836 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5137 u84 84) u100 100),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1054 93),Z6964,(R u93 Z1054 93),(R u93 Z1054 93)⟩,(R u121 Z2128 121),Z3472⟩,⟨⟨(R u71 Z333 71),(R Z5590 u100 100),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u120 Z1228 120),(R Z7446 u28 28),(R u120 Z1228 120),(R u120 Z1228 120)⟩,(R u62 Z2367 62),Z3738⟩,⟨⟨(R u44 Z550 44),(R Z5801 u107 107),(R u44 Z550 44),(R u44 Z550 44)⟩,(R Z1574 u29 29),Z2761,(R (R Z4154 u84 84) u107 107)⟩,⟨⟨(R u71 Z749 71),Z6788,(R u71 Z749 71),(R u71 Z749 71)⟩,(R (R (R Z1816 u100 100) u107 107) u115 115),(R (R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126) u128 128),(R (R (R Z4874 u76 76) u107 107) u124 124)⟩⟩,⟨⟨⟨Z164,Z5221,Z164,Z164⟩,⟨Z1104,(R Z7072 u28 28),Z1104,Z1104⟩,Z2209,Z3528⟩,⟨⟨(R u71 Z365 71),(R Z5652 u124 124),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1359,(R Z7589 u28 28),Z1359,Z1359⟩,Z2430,Z3818⟩,⟨⟨(R u93 Z635 93),Z6031,(R u93 Z635 93),(R u93 Z635 93)⟩,Z1606,(R u120 Z2854 120),(R (R Z4508 u100 100) u124 124)⟩,⟨⟨(R Z809 u76 76),Z6832,(R Z809 u76 76),(R Z809 u76 76)⟩,(R Z1919 u102 102),Z3322,Z4933⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5016 u115 115),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z887 u50 50),Z6884,(R Z887 u50 50),(R Z887 u50 50)⟩,(R u7 Z1993 7),Z3385⟩,⟨⟨Z294,(R Z5293 u115 115),Z294,Z294⟩,⟨(R u7 Z1145 7),Z7204,(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u44 Z2264 44),Z3615⟩,⟨⟨Z436,(R Z5692 u100 100),Z436,Z436⟩,⟨Z1393,Z7705,Z1393,Z1393⟩,Z2489,Z3873⟩,⟨⟨Z691,Z6731,Z691,Z691⟩,(R u1 Z1663 1),(R u121 Z2956 121),(R (R Z4749 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5072 u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z971,(R Z6922 u28 28),Z971,Z971⟩,(R Z2055 u56 56),Z3445⟩,⟨⟨(R u71 Z320 71),Z5469,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1187,Z7370,Z1187,Z1187⟩,Z2339,Z3691⟩,⟨⟨Z503,Z5770,Z503,Z503⟩,⟨(R (R u93 Z1497 93) u125 125),(R Z7762 u28 28),(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,(R u116 (R u114 Z2602 114) 116),(R Z3982 u76 76)⟩,⟨⟨(R u7 Z720 7),Z6757,(R u7 Z720 7),(R u7 Z720 7)⟩,(R (R Z1760 u100 100) u102 102),(R u57 Z3034 57),(R (R Z4842 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5165 u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u93 Z1067 93),(R Z6995 u28 28),(R u93 Z1067 93),(R u93 Z1067 93)⟩,(R u44 Z2151 44),Z3500⟩,⟨⟨(R u7 Z337 7),Z5609,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 (R u93 Z1274 93) 121),Z7469,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,(R u126 Z2384 126),Z3756⟩,⟨⟨Z557,(R (R Z5816 u107 107) u124 124),Z557,Z557⟩,(R u93 Z1581 93),(R (R Z2770 u118 118) u125 125),(R Z4176 u84 84)⟩,⟨⟨Z773,Z6799,Z773,Z773⟩,(R u44 Z1823 44),(R Z3233 u64 64),(R Z4882 u76 76)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R Z5250 u100 100),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1113,(R Z7097 u28 28),Z1113,Z1113⟩,(R u44 Z2246 44),Z3546⟩,⟨⟨(R u71 Z369 71),(R (R Z5667 u100 100) u115 115),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1369,(R Z7594 u28 28),Z1369,Z1369⟩,Z2441,Z3824⟩,⟨⟨Z652,(R Z6063 u28 28),Z652,Z652⟩,(R (R Z1630 u30 30) u64 64),Z2865,(R Z4554 u107 107)⟩,⟨⟨(R u1 Z823 1),(R Z6840 u28 28),(R u1 Z823 1),(R u1 Z823 1)⟩,Z1923,Z3333,Z4959⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23927 ok23927)
