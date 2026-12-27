import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
private def s27283 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1026904284635496472) (lf 57349) (lf 57349)) (node (lf 15235113123) (lf 954865383100809274) (lf 15235113123) (lf 15235113123)) (node (lf 5436465223) (lf 7674566193072293806102) (lf 5436465223) (lf 5436465223)) (lf 1720444884563640414)) (node (node (lf 647185) (lf 981870486713958428) (lf 647185) (lf 647185)) (node (lf 3288702989) (lf 1026930674257133640) (lf 3288702989) (lf 3288702989)) (node (lf 135254360342678) (lf 828753601907441700) (lf 135254360342678) (lf 135254360342678)) (lf 3211569)) (node (node (lf 85772108734610) (lf 981901273039798312) (lf 85772108734610) (lf 85772108734610)) (node (lf 12819308711) (lf 6124994647185017716744) (lf 12819308711) (lf 12819308711)) (node (lf 15772442787) (lf 1044949469739221062) (lf 15772442787) (lf 15772442787)) (lf 3309935)) (node (node (lf 1946378253) (lf 116553870213172) (lf 1946378253) (lf 1946378253)) (node (lf 14161633475) (lf 8781325796003048243212) (lf 14161633475) (lf 14161633475)) (lf 1630363545428901930) (lf 109960223064116))) (node (node (node (lf 1335443) (lf 83571339952152) (lf 1335443) (lf 1335443)) (node (lf 88859811084653856798556166) (lf 1035940071326974016) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1712209) (lf 1044936278686892054) (lf 1712209) (lf 1712209)) (lf 3195149)) (node (node (lf 1695903) (lf 1035913683047809052) (lf 1695903) (lf 1695903)) (node (lf 4228243499) (lf 8486466160781729382484) (lf 4228243499) (lf 4228243499)) (node (lf 52232909840411) (lf 999900283486847014) (lf 52232909840411) (lf 52232909840411)) (lf 3342663)) (node (node (lf 14429642899) (lf 963864884029063212) (lf 14429642899) (lf 14429642899)) (node (lf 1107989974287171734) (lf 738665110377365512) (lf 1107989974287171734) (lf 1107989974287171734)) (lf 65428391780423) (lf 3539321)) (node (node (lf 2214846487) (lf 963882476215304244) (lf 2214846487) (lf 2214846487)) (node (lf 56630687899719) (lf 7453277316283856453644) (lf 56630687899719) (lf 56630687899719)) (lf 62129856897071) (lf 102258876825611))) (node (node (node (lf 1368199) (lf 8486466127796380549144) (lf 1368199) (lf 1368199)) (node (lf 57727112224777) (lf 117655797940288) (lf 57727112224777) (lf 57727112224777)) (node (lf 941365585509941392) (lf 8560009910810986151962) (lf 941365585509941392) (lf 941365585509941392)) (lf 3211543)) (node (node (lf 11879456909) (lf 94566456066088) (lf 11879456909) (lf 11879456909)) (node (lf 26941189365801) (lf 981902374564741206) (lf 26941189365801) (lf 26941189365801)) (node (lf 69825364451359) (lf 909828291610361904) (lf 69825364451359) (lf 69825364451359)) (lf 3227993)) (node (node (lf 88520954929289) (lf 1035922479140831276) (lf 88520954929289) (lf 88520954929289)) (node (lf 532539) (lf 1044936277747367944) (lf 532539) (lf 532539)) (lf 1108016365720846502) (lf 963853892201398296)) (node (node (lf 12819095703) (lf 1035947767908483124) (lf 12819095703) (lf 12819095703)) (node (lf 7047028745) (lf 828744804740546580) (lf 7047028745) (lf 7047028745)) (lf 62129856913457) (lf 8456241163))) (node (node (node (lf 221195) (lf 837755296490520604) (lf 221195) (lf 221195)) (node (lf 129205167038635) (lf 128650914381888) (lf 129205167038635) (lf 129205167038635)) (node (lf 186922681647124) (lf 792721500045443104) (lf 186922681647124) (lf 186922681647124)) (lf 3195173)) (node (node (lf 14161191059) (lf 1053944574500093992) (lf 14161191059) (lf 14161191059)) (node (lf 11879694508) (lf 125352379547748) (lf 11879694508) (lf 11879694508)) (node (lf 1826977) (lf 104465953243198) (lf 1826977) (lf 1826977)) (lf 3391845)) (node (node (lf 87421711769747) (lf 1053936878321745964) (lf 87421711769747) (lf 87421711769747)) (node (lf 11732696719620923834398) (lf 6493920523659648335884) (lf 11732696719620923834398) (lf 11732696719620923834398)) (lf 57731139051561) (lf 9060728872)) (node (node (lf 10805780625) (lf 8456634420) (lf 10805780625) (lf 10805780625)) (node (lf 129207314768067) (lf 7674701299961603538964) (lf 129207314768067) (lf 129207314768067)) (lf 2023603) (lf 837753097467265048)))) (node (node (node (node (lf 548869) (lf 83570937200664) (lf 548869) (lf 548869)) (node (lf 55528357437477) (lf 963872582355566650) (lf 55528357437477) (lf 55528357437477)) (node (lf 6375989323) (lf 747680006213517334) (lf 6375989323) (lf 6375989323)) (lf 3227907)) (node (node (lf 385055) (lf 85769423585308) (lf 385055) (lf 385055)) (node (lf 97318390243469) (lf 1035937873914544200) (lf 97318390243469) (lf 97318390243469)) (node (lf 8120885333) (lf 792723699068698660) (lf 8120885333) (lf 8120885333)) (lf 3473717)) (node (node (lf 1237015) (lf 1035947767908483112) (lf 1237015) (lf 1237015)) (node (lf 16577405079) (lf 675614715594063880) (lf 16577405079) (lf 16577405079)) (lf 1603338648727339044) (lf 3457393)) (node (node (lf 1946329101) (lf 126450682822708) (lf 1946329101) (lf 1946329101)) (node (lf 15369576643) (lf 6125039685380314759180) (lf 15369576643) (lf 15369576643)) (lf 131407411765419) (lf 117653515960331))) (node (node (node (lf 872488965) (lf 900803495874592792) (lf 872488965) (lf 872488965)) (node (lf 11745419427) (lf 112158642372672) (lf 11745419427) (lf 11745419427)) (node (lf 62127843418129) (lf 936831191234428950) (lf 62127843418129) (lf 62127843418129)) (lf 3326221)) (node (node (lf 1140957193) (lf 85770363207708) (lf 1140957193) (lf 1140957193)) (node (lf 7449600047) (lf 963886876946251860) (lf 7449600047) (lf 7449600047)) (node (lf 1558295504352788506) (lf 999890383050162214) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3391821)) (node (node (lf 18143619768341) (lf 1053936877918650412) (lf 18143619768341) (lf 18143619768341)) (node (lf 4228341803) (lf 828753600028393480) (lf 4228341803) (lf 4228341803)) (lf 131407277777123) (lf 3359103)) (node (node (lf 4228112411) (lf 981901273039798324) (lf 4228112411) (lf 4228112411)) (node (lf 98531217821735768226848774) (lf 1044936278015803404) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 69826438291503) (lf 116557292929088))) (node (node (node (lf 79790579942186610048679940) (lf 963853891597418520) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 10920940892388331913224) (lf 119854284357696) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 6107619411) (lf 792718201510559770) (lf 6107619411) (lf 6107619411)) (lf 3326231)) (node (node (lf 14026940553) (lf 116553870114856) (lf 14026940553) (lf 14026940553)) (node (lf 62126769446959) (lf 1035945570093285462) (lf 62126769446959) (lf 62126769446959)) (node (lf 12913288357382309134366) (lf 855780690921766960) (lf 12913288357382309134366) (lf 12913288357382309134366)) (lf 3391835)) (node (node (lf 101715631349909) (lf 94566456229932) (lf 101715631349909) (lf 101715631349909)) (node (lf 532533) (lf 999873890375745544) (lf 532533) (lf 532533)) (lf 57731273498697) (lf 85770967187484)) (node (node (lf 1318945) (lf 119855223881780) (lf 1318945) (lf 1318945)) (node (lf 128107132035209) (lf 693635711173345300) (lf 128107132035209) (lf 128107132035209)) (lf 1657386792662138928) (lf 116555749425163))) (node (node (node (lf 80999653353768227677749252) (lf 774704901304713244) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 837765199746654370) (lf 8456699968) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 6376054855) (lf 8560081971703559094304) (lf 6376054855) (lf 6376054855)) (lf 3260711)) (node (node (lf 12013756563) (lf 125351036977192) (lf 12013756563) (lf 12013756563)) (node (lf 11879678096) (lf 126452293894246) (lf 11879678096) (lf 11879678096)) (node (lf 6913040483) (lf 936859785516154954) (lf 6913040483) (lf 6913040483)) (lf 3359079)) (node (node (lf 120407060603027) (lf 918836583665713204) (lf 120407060603027) (lf 120407060603027)) (node (lf 4362592305) (lf 7453151215494289850380) (lf 4362592305) (lf 4362592305)) (lf 66527500509225) (lf 837764092583575563)) (node (node (lf 2885984291) (lf 954865381221597242) (lf 2885984291) (lf 2885984291)) (node (lf 1053962173398212802) (lf 7674755343157132083220) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 135255098540210) (lf 774702703086764056)))) (node (node (node (node (lf 548875) (lf 7896044216647034552344) (lf 548875) (lf 548875)) (node (lf 125905692565667) (lf 963880277192015936) (lf 125905692565667) (lf 125905692565667)) (node (lf 7449862223) (lf 792716002487304214) (lf 7449862223) (lf 7449862223)) (lf 3482023)) (node (node (lf 1187975) (lf 7896044218846057807900) (lf 1187975) (lf 1187975)) (node (lf 95119165653132) (lf 109959619412040) (lf 95119165653132) (lf 95119165653132)) (node (lf 8120885273) (lf 828755801064947750) (lf 8120885273) (lf 8120885273)) (lf 3440961)) (node (node (lf 10256777031044749778950) (lf 126451354222632) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 12819161239) (lf 693629114103578632) (lf 12819161239) (lf 12819161239)) (lf 15638241507) (lf 3391859)) (node (node (lf 88521223348365) (lf 8456241204) (lf 88521223348365) (lf 88521223348365)) (node (lf 14295867593) (lf 720652910891106316) (lf 14295867593) (lf 14295867593)) (lf 130857655943338) (lf 128651921014836))) (node (node (node (lf 2483134469) (lf 7896161310237346398232) (lf 2483134469) (lf 2483134469)) (node (lf 26940786663461) (lf 1053958868151468096) (lf 26940786663461) (lf 26940786663461)) (node (lf 12396716465226540187664) (lf 8560199059796312801302) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 3260687)) (node (node (lf 2214731785) (lf 94561490010152) (lf 2214731785) (lf 2214731785)) (node (lf 16040468655) (lf 1035944470581657684) (lf 16040468655) (lf 16040468655)) (node (lf 120410684874907) (lf 101166478835754) (lf 120410684874907) (lf 120410684874907)) (lf 3211601)) (node (node (lf 2214797335) (lf 837764092986343468) (lf 2214797335) (lf 2214797335)) (node (lf 105015911276699) (lf 765686708141637640) (lf 105015911276699) (lf 105015911276699)) (lf 135805324288167) (lf 3473791)) (node (node (lf 6375858207) (lf 116556688949300) (lf 6375858207) (lf 6375858207)) (node (lf 57729796874311) (lf 1044912086343794700) (lf 57729796874311) (lf 57729796874311)) (lf 131407411994799) (lf 126452897726528))) (node (node (node (lf 79791760605869320014209030) (lf 1026904286380720152) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 90068884532267570048622602) (lf 125351842578496) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14295916691) (lf 936833390257684506) (lf 14295916691) (lf 14295916691)) (lf 3277083)) (node (node (lf 7674638256168252833928) (lf 126450682724392) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 62125695672337) (lf 1053959969005453398) (lf 62125695672337) (lf 62125695672337)) (node (lf 14967070879) (lf 999895880608301104) (lf 14967070879) (lf 14967070879)) (lf 3162463)) (node (node (lf 828750302635278484) (lf 7896161321232462676012) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 434205) (lf 8560226073697495678984) (lf 434205) (lf 434205)) (lf 62129454243881) (lf 85770967646236)) (node (node (lf 10625612834976808796176) (lf 1053968763756265524) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 99739700883462732043010058) (lf 7010483405318030360596) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 974947) (lf 117656804851798))) (node (node (node (lf 95118293082253) (lf 774704905868115996) (lf 95118293082253) (lf 95118293082253)) (node (lf 26941055131685) (lf 954873079682203720) (lf 26941055131685) (lf 26941055131685)) (node (lf 65427317907527) (lf 7674701306558673305632) (lf 65427317907527) (lf 65427317907527)) (lf 3457321)) (node (node (lf 46732801155093) (lf 8053588008) (lf 46732801155093) (lf 46732801155093)) (node (lf 1466515) (lf 5460866824533992112136) (lf 1466515) (lf 1466515)) (node (lf 15504023779) (lf 1071971072872398928) (lf 15504023779) (lf 15504023779)) (lf 3228009)) (node (node (lf 837756402579759250) (lf 1026922976333217844) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1441187619047604256) (lf 8781316788803793485836) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 15638249700) (lf 954857684640038923)) (node (node (lf 11208532131) (lf 1035930175722225722) (lf 11208532131) (lf 11208532131)) (node (lf 182524098199564) (lf 6493947550754970746902) (lf 182524098199564) (lf 182524098199564)) (lf 8121147479) (lf 774702706307989528)))) (node (node (node (node (lf 77978150488493595035746308) (lf 963853888912883736) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125355869642914) (lf 109958679560256) (lf 125355869642914) (lf 125355869642914)) (node (lf 14966972619) (lf 8781442895090918227990) (lf 14966972619) (lf 14966972619)) (lf 3260681)) (node (node (lf 1302663) (lf 954848888547180572) (lf 1302663) (lf 1302663)) (node (lf 3288719399) (lf 1053954471447314508) (lf 3288719399) (lf 3288719399)) (node (lf 8120770585) (lf 855785095410728998) (lf 8120770585) (lf 8120770585)) (lf 3211591)) (node (node (lf 10671562903) (lf 94562295382060) (lf 10671562903) (lf 10671562903)) (node (lf 855785096216887446) (lf 7674566185375712411656) (lf 855785096216887446) (lf 855785096216887446)) (lf 1892455) (lf 3408249)) (node (node (lf 86321998758028) (lf 1053952271081603124) (lf 86321998758028) (lf 86321998758028)) (node (lf 116561924391106) (lf 6494019602851450667020) (lf 116561924391106) (lf 116561924391106)) (lf 62129856929895) (lf 9060679732))) (node (node (node (lf 319495) (lf 954846691403137048) (lf 319495) (lf 319495)) (node (lf 57727649128487) (lf 1026938369496236096) (lf 57727649128487) (lf 57727649128487)) (node (lf 14027432137) (lf 6493974574551758274586) (lf 14027432137) (lf 14027432137)) (lf 3195157)) (node (node (lf 5436088337) (lf 963864884028997672) (lf 5436088337) (lf 5436088337)) (node (lf 12819226791) (lf 1053958869493825620) (lf 12819226791) (lf 12819226791)) (node (lf 120410617757850) (lf 7674755355251759988778) (lf 120410617757850) (lf 120410617757850)) (lf 3342673)) (node (node (lf 1677893641) (lf 954857684640202796) (lf 1677893641) (lf 1677893641)) (node (lf 104466155454618) (lf 8191147077034557440008) (lf 104466155454618) (lf 104466155454618)) (lf 9076870068535266394278) (lf 702645113813434392)) (node (node (lf 14966595743) (lf 117655261069364) (lf 14966595743) (lf 14966595743)) (node (lf 57729259986953) (lf 8781695091172493295628) (lf 57729259986953) (lf 57729259986953)) (lf 131407344681134) (lf 7516717067))) (node (node (node (lf 109960827576454) (lf 83570937692184) (lf 109960827576454) (lf 109960827576454)) (node (lf 102816082665643) (lf 126451354222656) (lf 102816082665643) (lf 102816082665643)) (node (lf 14698569923) (lf 828753601639006240) (lf 14698569923) (lf 14698569923)) (lf 3211553)) (node (node (lf 1812127763) (lf 8456142888) (lf 1812127763) (lf 1812127763)) (node (lf 91882494582086001678942224) (lf 1026940570264436826) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 122610245099679) (lf 8560199074089963962416) (lf 122610245099679) (lf 122610245099679)) (lf 3318163)) (node (node (lf 50031738724379) (lf 963864886311043116) (lf 50031738724379) (lf 50031738724379)) (node (lf 35738356244511) (lf 5903624713299868942348) (lf 35738356244511) (lf 35738356244511)) (lf 62129454227529) (lf 109960223064104)) (node (node (lf 10805829785) (lf 128650377510964) (lf 10805829785) (lf 10805829785)) (node (lf 129206509478091) (lf 828753600833699860) (lf 129206509478091) (lf 129206509478091)) (lf 811059) (lf 702645109048705048))) (node (node (node (lf 112160656195725) (lf 900805692213329948) (lf 112160656195725) (lf 112160656195725)) (node (lf 24741897609229) (lf 963880279473832008) (lf 24741897609229) (lf 24741897609229)) (node (lf 135804653068439) (lf 8560226086891635212320) (lf 135804653068439) (lf 135804653068439)) (lf 3244331)) (node (node (lf 86321931657363) (lf 1053952271081603112) (lf 86321931657363) (lf 86321931657363)) (node (lf 3557072917) (lf 828743704423596040) (lf 3557072917) (lf 3557072917)) (node (lf 15772475619) (lf 7674755366246876266558) (lf 15772475619) (lf 15772475619)) (lf 3506539)) (node (node (lf 1286173) (lf 102262634922036) (lf 1286173) (lf 1286173)) (node (lf 6644359235) (lf 828744804203675660) (lf 6644359235) (lf 6644359235)) (lf 61030076604459) (lf 102263641554996)) (node (node (lf 11476983971) (lf 102263037624378) (lf 11476983971) (lf 11476983971)) (node (lf 14027432077) (lf 8559982887014198624278) (lf 14027432077) (lf 14027432077)) (lf 2023655) (lf 900803493190074392))))) (node (node (node (node (node (lf 90117) (lf 1035911484024455192) (lf 90117) (lf 90117)) (node (lf 8338730055520019054755) (lf 954865383637680186) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 6376005711) (lf 8560009908611962896406) (lf 6376005711) (lf 6376005711)) (lf 1720444884563640382)) (node (node (lf 253963) (lf 1026906483658752028) (lf 253963) (lf 253963)) (node (lf 97318390292645) (lf 8634112164368642523208) (lf 97318390292645) (lf 97318390292645)) (node (lf 135254830145686) (lf 747687702794911780) (lf 135254830145686) (lf 135254830145686)) (lf 3309873)) (node (node (lf 954848893111279762) (lf 1053958868151468072) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 12819308695) (lf 6272568599774962565128) (lf 12819308695) (lf 12819308695)) (node (lf 8634112179769926238370) (lf 1044957166320730182) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3375473)) (node (node (lf 18143888187405) (lf 117653516058676) (lf 18143888187405) (lf 18143888187405)) (node (lf 15235375299) (lf 7010456379322219577356) (lf 15235375299) (lf 15235375299)) (lf 1630361895557480490) (lf 112155286732811))) (node (node (node (lf 1597587) (lf 7527172385566955733016) (lf 1597587) (lf 1597587)) (node (lf 10847144904496058220550) (lf 1053954470104891456) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 62127843434573) (lf 7674701301061115166742) (lf 62127843434573) (lf 62127843434573)) (lf 3244301)) (node (node (lf 1695919) (lf 1053928081825726492) (lf 1695919) (lf 1695919)) (node (lf 7449468971) (lf 8634040113371674230868) (lf 7449468971) (lf 7449468971)) (node (lf 1558297154224275530) (lf 1044936279760633894) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3195211)) (node (node (lf 14429708439) (lf 981879282806980652) (lf 14429708439) (lf 14429708439)) (node (lf 1107989973884518550) (lf 7674584199774221926408) (lf 1107989973884518550) (lf 1107989973884518550)) (lf 61029808136231) (lf 3187075)) (node (node (lf 4228128799) (lf 112158239719476) (lf 4228128799) (lf 4228128799)) (node (lf 98530627489893313900199942) (lf 8781442889593360089100) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 69826572574767) (lf 918836583665713163))) (node (node (node (lf 1122313) (lf 8634040080386325397528) (lf 1122313) (lf 1122313)) (node (lf 57727649128457) (lf 117656200593472) (lf 57727649128457) (lf 57727649128457)) (node (lf 1728595) (lf 828753601236353050) (lf 1728595) (lf 1728595)) (lf 3227927)) (node (node (lf 14026940557) (lf 102258474123304) (lf 14026940557) (lf 14026940557)) (node (lf 35737416622125) (lf 8634103164865969160278) (lf 35737416622125) (lf 35737416622125)) (node (lf 12913288357382577635406) (lf 999900284157935664) (lf 12913288357382577635406) (lf 12913288357382577635406)) (lf 3277145)) (node (node (lf 101715631349911) (lf 1053936877918748716) (lf 101715631349911) (lf 101715631349911)) (node (lf 483381) (lf 855758700689211400) (lf 483381) (lf 483381)) (lf 1908841) (lf 83571944390680)) (node (node (lf 14966579351) (lf 1053962166686400564) (lf 14966579351) (lf 14966579351)) (node (lf 15638077641) (lf 7674521155976508391444) (lf 15638077641) (lf 15638077641)) (lf 62129856716849) (lf 981896874993221643))) (node (node (node (lf 352267) (lf 85766202261532) (lf 352267) (lf 352267)) (node (lf 102816082649251) (lf 128651317035072) (lf 102816082649251) (lf 102816082649251)) (node (lf 14295916693) (lf 7453277327278972731424) (lf 14295916693) (lf 14295916693)) (lf 3162407)) (node (node (lf 10403111059) (lf 109955995140136) (lf 10403111059) (lf 10403111059)) (node (lf 97318457409680) (lf 1053968764695822438) (lf 97318457409680) (lf 97318457409680)) (node (lf 1712289) (lf 114361557975110) (lf 1712289) (lf 1712289)) (lf 3424613)) (node (node (lf 102815008792731) (lf 94566456623148) (lf 102815008792731) (lf 102815008792731)) (node (lf 12819325103) (lf 828743704692031500) (lf 12819325103) (lf 12819325103)) (lf 66528037642313) (lf 94561490010119)) (node (node (lf 725166411895472272) (lf 8456699956) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 981897982156300482) (lf 8560145015501272629268) (lf 981897982156300482) (lf 981897982156300482)) (lf 1859795) (lf 954846689523728408)))) (node (node (node (node (lf 155655) (lf 83571339853848) (lf 155655) (lf 155655)) (node (lf 55528894308389) (lf 963872582892437562) (lf 55528894308389) (lf 55528894308389)) (node (lf 7449731147) (lf 7674611229068567592982) (lf 7449731147) (lf 7449731147)) (lf 3252619)) (node (node (lf 647199) (lf 85769960456220) (lf 647199) (lf 647199)) (node (lf 792728653582860428) (lf 1053952271484534856) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5839167513) (lf 8560081973902582349860) (lf 5839167513) (lf 5839167513)) (lf 3244351)) (node (node (lf 10256524826167014998022) (lf 1035953265466703912) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12819259559) (lf 7674521149379438624776) (lf 12819259559) (lf 12819259559)) (lf 1603338648727339044) (lf 3482023)) (node (node (lf 88521223397525) (lf 128649974513716) (lf 88521223397525) (lf 88521223397525)) (node (lf 14295867587) (lf 6272613637970259607564) (lf 14295867587) (lf 14295867587)) (lf 129207851638955) (lf 119852807651339))) (node (node (node (lf 1409359877) (lf 900803496411463704) (lf 1409359877) (lf 1409359877)) (node (lf 15503515811) (lf 963886874261880896) (lf 15503515811) (lf 15503515811)) (node (lf 12396576851988690042896) (lf 999881586957139990) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3162383)) (node (node (lf 2214731789) (lf 954848890426392604) (lf 2214731789) (lf 2214731789)) (node (lf 11879702699) (lf 1026937271326900308) (lf 11879702699) (lf 11879702699)) (node (lf 122610245066955) (lf 1044926379994955814) (lf 122610245066955) (lf 122610245066955)) (lf 3457357)) (node (node (lf 13745439023113) (lf 94565516607532) (lf 13745439023113) (lf 13745439023113)) (node (lf 34638576115755) (lf 747672309632122888) (lf 34638576115755) (lf 34638576115755)) (lf 128108608643239) (lf 3383707)) (node (node (lf 6375596059) (lf 1053958868151468084) (lf 6375596059) (lf 6375596059)) (node (lf 98531217821735768159698950) (lf 7674701295563557027852) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 110620845065368920025317422) (lf 117656804573248))) (node (node (node (lf 79791760533807327459983364) (lf 8412697165899917639704) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1400875) (lf 119854821228608) (lf 1400875) (lf 1400875)) (node (lf 14430150867) (lf 936849887898239002) (lf 14430150867) (lf 14430150867)) (lf 3162395)) (node (node (lf 11879587985) (lf 117653515960360) (lf 11879587985) (lf 11879587985)) (node (lf 35737416605737) (lf 1035945570495938646) (lf 35737416605737) (lf 35737416605737)) (node (lf 105785658223678075989245982) (lf 7674701315354766327856) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3440987)) (node (node (lf 101715094446217) (lf 7822320301741961707564) (lf 101715094446217) (lf 101715094446217)) (node (lf 532525) (lf 1044909887320539144) (lf 532525) (lf 532525)) (lf 57731273498665) (lf 918820090991050763)) (node (node (lf 35736342749213) (lf 125351842578484) (lf 35736342749213) (lf 35736342749213)) (node (lf 127557309112456) (lf 7674539170375017906196) (lf 127557309112456) (lf 127557309112456)) (lf 1657386792661942320) (lf 116557293224020))) (node (node (node (lf 81000833945388945089052676) (lf 774704902110019612) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1053937981860438178) (lf 7896125307828606435400) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 6376054807) (lf 8781442900588476366880) (lf 6376054807) (lf 6376054807)) (lf 3309863)) (node (node (lf 14161240211) (lf 126450682822696) (lf 14161240211) (lf 14161240211)) (node (lf 1466419) (lf 128650914431082) (lf 1466419) (lf 1466419)) (node (lf 7181475939) (lf 1044946176573243466) (lf 7181475939) (lf 7181475939)) (lf 3408231)) (node (node (lf 120409073885339) (lf 954865381221548084) (lf 120409073885339) (lf 120409073885339)) (node (lf 4362592289) (lf 7674512144379207122956) (lf 4362592289) (lf 4362592289)) (lf 108807751488355205487820872) (lf 94562295316487)) (node (node (lf 2886000675) (lf 963872580610555962) (lf 2886000675) (lf 2886000675)) (node (lf 1679437) (lf 8560226080294565445652) (lf 1679437) (lf 1679437)) (lf 2023543) (lf 7379472332187444281368)))) (node (node (node (node (lf 286739) (lf 8412553050711841521688) (lf 286739) (lf 286739)) (node (lf 11544076450) (lf 1026930672914726976) (lf 11544076450) (lf 11544076450)) (node (lf 14027448523) (lf 7453277321781414592534) (lf 14027448523) (lf 14027448523)) (lf 3178761)) (node (node (lf 1302673) (lf 837755300114546716) (lf 1302673) (lf 1302673)) (node (lf 96768634421388) (lf 954875279242330188) (lf 96768634421388) (lf 96768634421388)) (node (lf 8120868937) (lf 828759099599880230) (lf 8120868937) (lf 8120868937)) (lf 3522881)) (node (node (lf 10256777031044682629126) (lf 126451891093544) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 16577454247) (lf 7674539163777948139528) (lf 16577454247) (lf 16577454247)) (lf 15369789605) (lf 3424627)) (node (node (lf 720662262378037388) (lf 954873077803057204) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 15369609417) (lf 7674566187574735667212) (lf 15369609417) (lf 15369609417)) (lf 129207784521898) (lf 9060614196))) (node (node (node (lf 1105927) (lf 8412670144302153367576) (lf 1105927) (lf 1105927)) (node (lf 22542605918217) (lf 116555749425216) (lf 22542605918217) (lf 22542605918217)) (node (lf 114912858317001) (lf 8560226081394077073430) (lf 114912858317001) (lf 114912858317001)) (lf 3293455)) (node (node (lf 3288473609) (lf 837764092583575592) (lf 3288473609) (lf 3288473609)) (node (lf 11745452199) (lf 1035944470984310868) (lf 11745452199) (lf 11745452199)) (node (lf 122060489244874) (lf 1044936280029069354) (lf 122060489244874) (lf 122060489244874)) (lf 3244369)) (node (node (lf 1677910025) (lf 837764097147093036) (lf 1677910025) (lf 1677910025)) (node (lf 105015911211163) (lf 828759097586614280) (lf 105015911211163) (lf 105015911211163)) (lf 131407143526567) (lf 3506559)) (node (node (lf 10805829787) (lf 1026938369496236084) (lf 10805829787) (lf 10805829787)) (node (lf 44535120453641) (lf 7674755338759085572108) (lf 44535120453641) (lf 44535120453641)) (lf 131407344877774) (lf 126450682822667))) (node (node (node (lf 110511187435657) (lf 1035911485232824344) (lf 110511187435657) (lf 110511187435657)) (node (lf 90068884532266470469812234) (lf 125352379449408) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 14698602707) (lf 1044919782925189146) (lf 14698602707) (lf 14698602707)) (lf 3293467)) (node (node (lf 1204243) (lf 128649974415400) (lf 1204243) (lf 1204243)) (node (lf 62126769446953) (lf 117655798153302) (lf 62126769446953) (lf 62126769446953)) (node (lf 14967038159) (lf 1044931877553094704) (lf 14967038159) (lf 14967038159)) (lf 3211615)) (node (node (lf 828746454143238280) (lf 954857686519414828) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 368669) (lf 8560289124092278980616) (lf 368669) (lf 368669)) (lf 66527500755017) (lf 9060122664)) (node (node (lf 10625612834976808763408) (lf 126451354222644) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 99740291179273090748661770) (lf 720657308937617428) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 974931) (lf 117656804900950))) (node (node (node (lf 112710479126669) (lf 774704906270769180) (lf 112710479126669) (lf 112710479126669)) (node (lf 3288703019) (lf 954873080219074632) (lf 3288703019) (lf 3288703019)) (node (lf 52232641372183) (lf 936836688792567840) (lf 52232641372183) (lf 52232641372183)) (lf 3522857)) (node (node (lf 46732801187861) (lf 8456241192) (lf 46732801187861) (lf 46732801187861)) (node (lf 12550824099) (lf 6272523563778688778248) (lf 12550824099) (lf 12550824099)) (node (lf 15772459235) (lf 1071984267011932264) (lf 15772459235) (lf 15772459235)) (lf 3391851)) (node (node (lf 981871590655615122) (lf 1035930175722176564) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1597507) (lf 6124994649384040972300) (lf 1597507) (lf 1597507)) (lf 15638249672) (lf 963864887317676076)) (node (node (lf 11476967587) (lf 1053944574500143162) (lf 11476967587) (lf 11476967587)) (node (lf 14027432139) (lf 828747003898052630) (lf 14027432139) (lf 14027432139)) (lf 8523800679) (lf 774702706844860440)))) (node (node (node (node (lf 1204359) (lf 1053925882802470936) (lf 1204359) (lf 1204359)) (node (lf 15302230181) (lf 109959216431168) (lf 15302230181) (lf 15302230181)) (node (lf 16040714443) (lf 101165136658454) (lf 16040714443) (lf 16040714443)) (lf 3293449)) (node (node (lf 1433735) (lf 963856087936139292) (lf 1433735) (lf 1433735)) (node (lf 4228259887) (lf 112158240014412) (lf 4228259887) (lf 4228259887)) (node (lf 1549285556453179416) (lf 101166210400294) (lf 1549285556453179416) (lf 1549285556453179416)) (lf 3227975)) (node (node (lf 118208171548823) (lf 900814488306352172) (lf 118208171548823) (lf 118208171548823)) (node (lf 1107989974287270054) (lf 6125057697579801018376) (lf 1107989974287270054) (lf 1107989974287270054)) (lf 61029942616135) (lf 3424633)) (node (node (lf 87971467526284) (lf 109958679560244) (lf 87971467526284) (lf 87971467526284)) (node (lf 125358017413314) (lf 765688907164893196) (lf 125358017413314) (lf 125358017413314)) (lf 69826572574827) (lf 8053489675))) (node (node (node (lf 581639) (lf 954846691940007960) (lf 581639) (lf 581639)) (node (lf 57727112241161) (lf 1035945568885194816) (lf 57727112241161) (lf 57727112241161)) (node (lf 114912724066449) (lf 7010483408616565243930) (lf 114912724066449) (lf 114912724066449)) (lf 3227925)) (node (node (lf 5436219409) (lf 1026915279751708712) (lf 5436219409) (lf 5436219409)) (node (lf 16040452263) (lf 116556286525524) (lf 16040452263) (lf 16040452263)) (node (lf 1826911) (lf 8560199070791429079082) (lf 1826911) (lf 1826911)) (lf 3391829)) (node (node (lf 2214797321) (lf 963864884029161516) (lf 2214797321) (lf 2214797321)) (node (lf 104466155389082) (lf 8560081958509419560968) (lf 104466155389082) (lf 104466155389082)) (lf 1071984270166999206) (lf 83565568262155)) (node (node (lf 10671579287) (lf 117655797940276) (lf 10671579287) (lf 10671579287)) (node (lf 7047094345) (lf 5682272796012252938260) (lf 7047094345) (lf 7047094345)) (lf 131407076245678) (lf 9060679744))) (node (node (node (lf 109961364447366) (lf 83571340345368) (lf 109961364447366) (lf 109961364447366)) (node (lf 129204361732267) (lf 126451891093568) (lf 129204361732267) (lf 129204361732267)) (node (lf 14698569875) (lf 747685503771656224) (lf 14698569875) (lf 14698569875)) (lf 3244321)) (node (node (lf 10134659219) (lf 102258876825640) (lf 10134659219) (lf 10134659219)) (node (lf 91882494649641645491191824) (lf 119855224062042) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1004422578034032798) (lf 8191291214212866113584) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3342687)) (node (node (lf 85231410240267290920763402) (lf 1026915280557473836) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 69823350956091) (lf 6051198665889813790732) (lf 69823350956091) (lf 69823350956091)) (lf 62129454227497) (lf 117656804573224)) (node (node (lf 88521223381137) (lf 128650914381876) (lf 88521223381137) (lf 88521223381137)) (node (lf 129206375243971) (lf 8560081965106489327636) (lf 129206375243971) (lf 129206375243971)) (lf 1666396739890462770) (lf 7895909108658213191704))) (node (node (node (lf 112161729937549) (lf 918820090991247388) (lf 112161729937549) (lf 112161729937549)) (node (lf 3020251149) (lf 963880279876485192) (lf 3020251149) (lf 3020251149)) (node (lf 135254830145746) (lf 8781587015776552484896) (lf 135254830145746) (lf 135254830145746)) (lf 3260715)) (node (node (lf 117108257235091) (lf 109958679560232) (lf 117108257235091) (lf 117108257235091)) (node (lf 1387137825643986964) (lf 666607516339306504) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 15504007363) (lf 8560199081786545356862) (lf 15504007363) (lf 15504007363)) (lf 3539307)) (node (node (lf 18143888236565) (lf 102263037575220) (lf 18143888236565) (lf 18143888236565)) (node (lf 1663171) (lf 675616914617319436) (lf 1663171) (lf 1663171)) (lf 58830516477995) (lf 102258474123275)) (node (node (lf 12013854883) (lf 7822320309438543102010) (lf 12013854883) (lf 12013854883)) (node (lf 114362968260748) (lf 6493974572352735019030) (lf 114362968260748) (lf 114362968260748)) (lf 2023639) (lf 918817891967991832))))) (node (node (node (node (node (lf 155653) (lf 1053925882802372632) (lf 155653) (lf 155653)) (node (lf 1351717) (lf 954865384040333370) (lf 1351717) (lf 1351717)) (node (lf 7449747535) (lf 738672806958759958) (lf 7449747535) (lf 7449747535)) (lf 1720444884563509310)) (node (node (lf 385035) (lf 1035913683047710748) (lf 385035) (lf 385035)) (node (lf 97318390292621) (lf 1035937872975020104) (lf 97318390292621) (lf 97318390292621)) (node (lf 1108007568553951382) (lf 8560036937906308562980) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3326257)) (node (node (lf 116558434312338) (lf 116556286296104) (lf 116558434312338) (lf 116558434312338)) (node (lf 12416508055) (lf 6493929528659879837704) (lf 12416508055) (lf 12416508055)) (node (lf 1876069) (lf 1071984262045827142) (lf 1876069) (lf 1876069)) (lf 3408241)) (node (node (lf 2214830101) (lf 119852807749684) (lf 2214830101) (lf 2214830101)) (node (lf 13758963907) (lf 693631313126834188) (lf 13758963907) (lf 13758963907)) (lf 131407411962059) (lf 116553870114827))) (node (node (node (lf 1597603) (lf 7822320290746845429784) (lf 1597603) (lf 1597603)) (node (lf 10847144907794660253702) (lf 112157702848576) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 62127843434569) (lf 8560145016600784257046) (lf 62127843434569) (lf 62127843434569)) (lf 3260685)) (node (node (lf 927837191354318982) (lf 85769423683612) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 4228243495) (lf 963886876006727764) (lf 4228243495) (lf 4228243495)) (node (lf 1558297154224275482) (lf 1071957877524906022) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3244363)) (node (node (lf 7895918115861830975622) (lf 1026915279751774252) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1515672) (lf 8560027915313891016712) (lf 1515672) (lf 1515672)) (lf 108203214782563847118798918) (lf 3219847)) (node (node (lf 6375612447) (lf 112158642372660) (lf 6375612447) (lf 6375612447)) (node (lf 98531217785703672605851654) (lf 101164465569804) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 69826438324327) (lf 109960223064128))) (node (node (node (lf 40134926016521) (lf 963853890657894424) (lf 40134926016521) (lf 40134926016521)) (node (lf 10920940892388331929636) (lf 1026940568519524416) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 5839167571) (lf 8560054946807259938842) (lf 5839167571) (lf 5839167571)) (lf 3277079)) (node (node (lf 10805715081) (lf 4295393320) (lf 10805715081) (lf 10805715081)) (node (lf 35737416622121) (lf 1026938371241181270) (lf 35737416622121) (lf 35737416622121)) (node (lf 12913148743045081579550) (lf 1044936280431722544) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3342681)) (node (node (lf 101715094462601) (lf 94565516705836) (lf 101715094462601) (lf 101715094462601)) (node (lf 483373) (lf 909801896486158344) (lf 483373) (lf 483373)) (lf 62129454243941) (lf 774704900767711243)) (node (node (lf 14966841503) (lf 119854284357684) (lf 14966841503) (lf 14966841503)) (node (lf 14027399305) (lf 8559964871516177481748) (lf 14027399305) (lf 14027399305)) (lf 62129454063665) (lf 963886877550231636))) (node (node (node (lf 614411) (lf 963856087935942684) (lf 614411) (lf 614411)) (node (lf 129204361715875) (lf 8053981248) (lf 129204361715875) (lf 129204361715875)) (node (lf 14295908500) (lf 7674638256163890004000) (lf 14295908500) (lf 14295908500)) (lf 3211559)) (node (node (lf 12013723795) (lf 116553870213160) (lf 12013723795) (lf 12013723795)) (node (lf 97318457409680) (lf 1053968765098475622) (lf 97318457409680) (lf 97318457409680)) (node (lf 14899871904) (lf 127555697705030) (lf 14899871904) (lf 14899871904)) (lf 3457381)) (node (node (lf 120407194837147) (lf 102258876825652) (lf 120407194837147) (lf 120407194837147)) (node (lf 12819325087) (lf 7010429357724455305228) (lf 12819325087) (lf 12819325087)) (lf 66528037642281) (lf 94567060111404)) (node (node (lf 1335331) (lf 900822184887844922) (lf 1335331) (lf 1335331)) (node (lf 1053955576194228418) (lf 936830091722801172) (lf 1053955576194228418) (lf 1053955576194228418)) (lf 1859763) (lf 963853888912687128)))) (node (node (node (node (lf 155659) (lf 837753097870065688) (lf 155659) (lf 155659)) (node (lf 55528894341157) (lf 8634112156672061128762) (lf 55528894341157) (lf 55528894341157)) (node (lf 6375989319) (lf 8560054944608236683286) (lf 6375989319) (lf 6375989319)) (lf 3318163)) (node (node (lf 647215) (lf 85770363109404) (lf 647215) (lf 647215)) (node (lf 96768634470564) (lf 1053952272424058952) (lf 96768634470564) (lf 96768634470564)) (node (lf 8120885321) (lf 1044936279626416164) (lf 8120885321) (lf 8120885321)) (lf 3309887)) (node (node (lf 84023517438318590189256710) (lf 125351842578472) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12819259543) (lf 8191029983444245594120) (lf 12819259543) (lf 12819259543)) (lf 195719848542244) (lf 3506545)) (node (node (lf 88521223397517) (lf 7516717108) (lf 88521223397517) (lf 88521223397517)) (node (lf 15369609411) (lf 6493974566855176880140) (lf 15369609411) (lf 15369609411)) (lf 130857656139978) (lf 126452897726516))) (node (node (node (lf 2483101701) (lf 900803496814116888) (lf 2483101701) (lf 2483101701)) (node (lf 15503581351) (lf 1026937269984591936) (lf 15503581351) (lf 15503581351)) (node (lf 101553901283135817486237712) (lf 1044917583901933590) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 3211535)) (node (node (lf 3288473613) (lf 963856089681149980) (lf 3288473613) (lf 3288473613)) (node (lf 11879702695) (lf 8634112170965712289876) (lf 11879702695) (lf 11879702695)) (node (lf 122610245066907) (lf 792726997603581994) (lf 122610245066907) (lf 122610245066907)) (lf 3490125)) (node (node (lf 1677910037) (lf 94566053478444) (lf 1677910037) (lf 1677910037)) (node (lf 34638576050203) (lf 7674593206973476683784) (lf 34638576050203) (lf 34638576050203)) (lf 135805726957799) (lf 3408255)) (node (node (lf 4228112407) (lf 116555749425204) (lf 4228112407) (lf 4228112407)) (node (lf 1646665) (lf 936825693676290060) (lf 1646665) (lf 1646665)) (lf 110621361578709332299202606) (lf 119852807749639))) (node (node (node (lf 79791760605864921497911300) (lf 981868290106933272) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 90067113590792198824411146) (lf 119855223881792) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14698586323) (lf 1044936278955327514) (lf 14698586323) (lf 14698586323)) (lf 3195163)) (node (node (lf 14027071633) (lf 119852807651368) (lf 14027071633) (lf 14027071633)) (node (lf 62125695672361) (lf 1053959968065929302) (lf 62125695672361) (lf 62125695672361)) (node (lf 14967070935) (lf 8781505959779352690736) (lf 14967070935) (lf 14967070935)) (lf 3473755)) (node (node (lf 101715631349897) (lf 7896107278036934131756) (lf 101715631349897) (lf 101715631349897)) (node (lf 532509) (lf 7674755336560062316552) (lf 532509) (lf 532509)) (lf 66528037642343) (lf 954848891969896476)) (node (node (lf 87045020344130017658339344) (lf 125352379449396) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1663051) (lf 8559982885914686996500) (lf 1663051) (lf 1663051)) (lf 13577312605488242360368) (lf 981902375571374166))) (node (node (node (lf 81000834017446539126980612) (lf 7822194192156302082076) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1053944579064422562) (lf 918844283200045128) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 5839052823) (lf 1044936279357980704) (lf 5839052823) (lf 5839052823)) (lf 3326247)) (node (node (lf 7748434236364146507923) (lf 128649974513704) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1532083) (lf 128651317149802) (lf 1532083) (lf 1532083)) (node (lf 6778806339) (lf 999913478834339920) (lf 6778806339) (lf 6778806339)) (lf 3424615)) (node (node (lf 120409073901723) (lf 963872580610506804) (lf 120409073901723) (lf 120409073901723)) (node (lf 35738356162593) (lf 8191020978444014092300) (lf 35738356162593) (lf 35738356162593)) (lf 128108608659657) (lf 94562295316491)) (node (node (lf 3422871587) (lf 981886979388473402) (lf 3422871587) (lf 3422871587)) (node (lf 44535388921869) (lf 8781587009179482718228) (lf 44535388921869) (lf 44535388921869)) (lf 8523817079) (lf 7822194189957278826520)))) (node (node (node (node (lf 548883) (lf 900803493190172696) (lf 548883) (lf 548883)) (node (lf 125355869642914) (lf 1035937872303685696) (lf 125355869642914) (lf 125355869642914)) (node (lf 14966989007) (lf 7674638250666331865110) (lf 14966989007) (lf 14966989007)) (lf 3211529)) (node (node (lf 1433745) (lf 900805692213428252) (lf 1433745) (lf 1433745)) (node (lf 1433647) (lf 963882478497087564) (lf 1433647) (lf 1433647)) (node (lf 5704851481) (lf 792724798580326438) (lf 5704851481) (lf 5704851481)) (lf 3547567)) (node (node (lf 10268893331) (lf 8053981224) (lf 10268893331) (lf 10268893331)) (node (lf 16577454231) (lf 6272613635771236352008) (lf 16577454231) (lf 16577454231)) (lf 15638241445) (lf 3252619)) (node (node (lf 87971467575444) (lf 963880277192015924) (lf 87971467575444) (lf 87971467575444)) (node (lf 15369674953) (lf 8560009903114404757516) (lf 15369674953) (lf 15369674953)) (lf 1071985919098699946) (lf 7516618763))) (node (node (node (lf 73735) (lf 8486457120597125791768) (lf 73735) (lf 73735)) (node (lf 57727112241189) (lf 116556286296128) (lf 57727112241189) (lf 57727112241189)) (node (lf 14027448525) (lf 8560289131788860375062) (lf 14027448525) (lf 14027448525)) (lf 3326223)) (node (node (lf 5435957257) (lf 94562295316520) (lf 5435957257) (lf 5435957257)) (node (lf 12819226795) (lf 1053958868554301524) (lf 12819226795) (lf 12819226795)) (node (lf 122060489244826) (lf 936842186350706730) (lf 122060489244826) (lf 122060489244826)) (lf 3260753)) (node (node (lf 18143619751945) (lf 900814488306450476) (lf 18143619751945) (lf 18143619751945)) (node (lf 102816351084699) (lf 792708305905909768) (lf 102816351084699) (lf 102816351084699)) (lf 135805726941351) (lf 9060024331)) (node (node (lf 10805829783) (lf 1035945568885194804) (lf 10805829783) (lf 10805829783)) (node (lf 7047028807) (lf 8560226075896518934540) (lf 7047028807) (lf 7047028807)) (lf 131407344877742) (lf 128649974513675))) (node (node (node (lf 83572548509830) (lf 1035911485635477528) (lf 83572548509830) (lf 83572548509830)) (node (lf 90068884532267569981440010) (lf 125352782102592) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14430134467) (lf 7674755346455666966554) (lf 14430134467) (lf 14430134467)) (lf 3326235)) (node (node (lf 1543675923) (lf 7516618792) (lf 1543675923) (lf 1543675923)) (node (lf 62125695639569) (lf 117656200806486) (lf 62125695639569) (lf 62125695639569)) (node (lf 14967038111) (lf 1071953475719970864) (lf 14967038111) (lf 14967038111)) (lf 3244383)) (node (node (lf 828750302635262088) (lf 954857687056285740) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 1564735) (lf 5534689831825006821388) (lf 1564735) (lf 1564735)) (lf 66527500754985) (lf 4295294983)) (node (node (lf 88521357631641) (lf 126451891093556) (lf 88521357631641) (lf 88521357631641)) (node (lf 99740291233317385788735498) (lf 7674566191972782178324) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 974899) (lf 117656200593419))) (node (node (node (lf 112711552966797) (lf 837755296490618908) (lf 112711552966797) (lf 112711552966797)) (node (lf 26941055131661) (lf 954873080621727816) (lf 26941055131661) (lf 26941055131661)) (node (lf 65426780905495) (lf 1044923081460072480) (lf 65426780905495) (lf 65426780905495)) (lf 3162411)) (node (node (lf 83417800140907063963435012) (lf 1026930672914726952) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12550824083) (lf 630578719320277000) (lf 12550824083) (lf 12550824083)) (node (lf 15369789635) (lf 936853181466984510) (lf 15369789635) (lf 15369789635)) (lf 3441003)) (node (node (lf 981886983952629915) (lf 1053944574500094004) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 5033746499) (lf 6272568601973985820684) (lf 5033746499) (lf 5033746499)) (lf 15638233288) (lf 981879282806915083)) (node (node (lf 12013838499) (lf 102262098100282) (lf 12013838499) (lf 12013838499)) (node (lf 114912724082829) (lf 7010456384819777716246) (lf 114912724082829) (lf 114912724082829)) (lf 8523800663) (lf 837753097467363352)))) (node (node (node (node (lf 1335431) (lf 83570400428056) (lf 1335431) (lf 1335431)) (node (lf 1368103) (lf 109959619084352) (lf 1368103) (lf 1368103)) (node (lf 16040845519) (lf 909828289865531414) (lf 16040845519) (lf 16040845519)) (lf 3326217)) (node (node (lf 1695879) (lf 981870486714056732) (lf 1695879) (lf 1695879)) (node (lf 7449485359) (lf 112158642667596) (lf 7449485359) (lf 7449485359)) (node (lf 1549304248285069336) (lf 909828290939273254) (lf 1549304248285069336) (lf 1549304248285069336)) (lf 3260743)) (node (node (lf 14429659287) (lf 918828887084269612) (lf 14429659287) (lf 14429659287)) (node (lf 1107989974287270038) (lf 6493992579054663139336) (lf 1107989974287270038) (lf 1107989974287270038)) (lf 61029942616103) (lf 3449251)) (node (node (lf 1302559) (lf 109959216431156) (lf 1302559) (lf 1302559)) (node (lf 125358554284226) (lf 7674611223571009454092) (lf 125358554284226) (lf 125358554284226)) (lf 62129856929871) (lf 9060728884))) (node (node (node (lf 1122439) (lf 954846692342661144) (lf 1122439) (lf 1122439)) (node (lf 26940786647049) (lf 1053959967663112256) (lf 26940786647049) (lf 26940786647049)) (node (lf 14027432081) (lf 720660607472500762) (lf 14027432081) (lf 14027432081)) (lf 3326229)) (node (node (lf 9731940489) (lf 1053936877918584872) (lf 9731940489) (lf 9731940489)) (node (lf 16040583343) (lf 116556689178708) (lf 16040583343) (lf 16040583343)) (node (lf 69825364451415) (lf 8560226092389193351210) (lf 69825364451415) (lf 69825364451415)) (lf 3424597)) (node (node (lf 88520954929301) (lf 981879282807078956) (lf 88520954929301) (lf 88520954929301)) (node (lf 102816283967642) (lf 101164197134344) (lf 102816283967642) (lf 102816283967642)) (lf 1108013067185963174) (lf 83571943931928)) (node (node (lf 12819095707) (lf 117656200593460) (lf 12819095707) (lf 12819095707)) (node (lf 5436416009) (lf 5903633724897170210836) (lf 5436416009) (lf 5436416009)) (lf 1076488969238724782) (lf 8053587979))) (node (node (node (lf 900803498022609030) (lf 83571340410904) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 102815948431523) (lf 126452293746752) (lf 102815948431523) (lf 102815948431523)) (node (lf 8043744303020015894674) (lf 765699902281170976) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3277089)) (node (node (lf 10403094675) (lf 954865381221548072) (lf 10403094675) (lf 10403094675)) (node (lf 91882494649641645491159056) (lf 1035953266137808996) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 1827025) (lf 8560226095687728234544) (lf 1827025) (lf 1827025)) (lf 3514795)) (node (node (lf 85232590831888008332066826) (lf 8634112148975479734316) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 69823350956063) (lf 6124985642184786214924) (lf 69823350956063) (lf 69823350956063)) (lf 66527500738633) (lf 9060614184)) (node (node (lf 10805813401) (lf 128651317035060) (lf 10805813401) (lf 10805813401)) (node (lf 129207314784459) (lf 936849887495585812) (lf 129207314784459) (lf 129207314784459)) (lf 2023651) (lf 774702701744554008))) (node (node (node (lf 253969) (lf 954848888547082268) (lf 253969) (lf 253969)) (node (lf 3288703013) (lf 8486529204579442917448) (lf 3288703013) (lf 3288703013)) (node (lf 122060220809366) (lf 8781695102167609573408) (lf 122060220809366) (lf 122060220809366)) (lf 3309867)) (node (node (lf 117108525670547) (lf 109959216431144) (lf 117108525670547) (lf 117108525670547)) (node (lf 12416606375) (lf 7674512142180183867400) (lf 12416606375) (lf 12416606375)) (node (lf 15504007331) (lf 1044946171204288582) (lf 15504007331) (lf 15504007331)) (lf 3162479)) (node (node (lf 18143888236557) (lf 109955995140148) (lf 18143888236557) (lf 18143888236557)) (node (lf 1728707) (lf 7674521151578461880332) (lf 1728707) (lf 1728707)) (lf 1630363545429098570) (lf 9060220980)) (node (node (lf 15235080355) (lf 7896107285733515526202) (lf 15235080355) (lf 15235080355)) (node (lf 1695823) (lf 7010483406417541988374) (lf 1695823) (lf 1695823)) (lf 206716307161192) (lf 954846689523826712))))) (node (node (node (node (node (lf 286725) (lf 83570400329752) (lf 286725) (lf 286725)) (node (lf 29140078370853) (lf 8412679170193105797178) (lf 29140078370853) (lf 29140078370853)) (node (lf 5302214727) (lf 828753600967917590) (lf 5302214727) (lf 5302214727)) (lf 3187075)) (node (node (lf 385031) (lf 1053928081825628188) (lf 385031) (lf 385031)) (node (lf 95119232770189) (lf 1035937873511891016) (lf 95119232770189) (lf 95119232770189)) (node (lf 5839167561) (lf 828759099465662500) (lf 5839167561) (lf 5839167561)) (lf 3391797)) (node (node (lf 116558702747794) (lf 117655261069352) (lf 116558702747794) (lf 116558702747794)) (node (lf 16577405095) (lf 828744803935240200) (lf 16577405095) (lf 16577405095)) (node (lf 195720049893474) (lf 8560226109981379395658) (lf 195720049893474) (lf 195720049893474)) (lf 3441009)) (node (node (lf 2214830093) (lf 125351036977204) (lf 2214830093) (lf 2214830093)) (node (lf 14295834819) (lf 7674539165976971395084) (lf 14295834819) (lf 14295834819)) (lf 131407411962027) (lf 117656804573236))) (node (node (node (lf 106663500726406) (lf 7896107267041817853976) (lf 106663500726406) (lf 106663500726406)) (node (lf 10847144907794593103878) (lf 112158239719488) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 62127843418185) (lf 909809593067552790) (lf 62127843418185) (lf 62127843418185)) (lf 3293453)) (node (node (lf 1187857) (lf 85769960554524) (lf 1187857) (lf 1187857)) (node (lf 7449468967) (lf 963886876543598676) (lf 7449468967) (lf 7449468967)) (node (lf 1558297154224209946) (lf 936839987327451174) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3342667)) (node (node (lf 1253401) (lf 1035922479140732972) (lf 1253401) (lf 1253401)) (node (lf 1531963) (lf 6494001586253917896712) (lf 1531963) (lf 1531963)) (lf 108203214782563847118798886) (lf 3416479)) (node (node (lf 2080595991) (lf 963886874261880884) (lf 2080595991) (lf 2080595991)) (node (lf 98531217821732469624815622) (lf 936849886958714892) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 61030076833839) (lf 116553870213127))) (node (node (node (lf 40134926082057) (lf 963853891194765336) (lf 40134926082057) (lf 40134926082057)) (node (lf 10920940892388331929608) (lf 1053962166686400576) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 6107603027) (lf 828759098794573850) (lf 6107603027) (lf 6107603027)) (lf 3293463)) (node (node (lf 11879456905) (lf 109955995041832) (lf 11879456905) (lf 11879456905)) (node (lf 62125695688745) (lf 8634112172065223917654) (lf 62125695688745) (lf 62125695688745)) (node (lf 12913288357382577569822) (lf 1071957878195994672) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3359067)) (node (node (lf 88520954912905) (lf 94566053576748) (lf 88520954912905) (lf 88520954912905)) (node (lf 483357) (lf 936823494653034504) (lf 483357) (lf 483357)) (lf 66527500755045) (lf 85770967089180)) (node (node (lf 8191210140627843104918) (lf 119854821228596) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 15638012041) (lf 7010456383720266088468) (lf 15638012041) (lf 15638012041)) (lf 1657386792662138960) (lf 116555749425159))) (node (node (node (lf 1155085) (lf 1053928081825529884) (lf 1155085) (lf 1155085)) (node (lf 129205167022243) (lf 8456634432) (lf 129205167022243) (lf 129205167022243)) (node (lf 1761367) (lf 8191147090228696973344) (lf 1761367) (lf 1761367)) (lf 3227943)) (node (node (lf 14161207443) (lf 117653516058664) (lf 14161207443) (lf 14161207443)) (node (lf 11879694480) (lf 126451891175526) (lf 11879694480) (lf 11879694480)) (node (lf 1859683) (lf 130854232637510) (lf 1859683) (lf 1859683)) (lf 3539301)) (node (node (lf 102814874558611) (lf 900822184887795764) (lf 102814874558611) (lf 102814874558611)) (node (lf 105015844126878) (lf 666609715362562060) (lf 105015844126878) (lf 105015844126878)) (lf 62129453998121) (lf 94561490010123)) (node (node (lf 2617548835) (lf 918836583665762362) (lf 2617548835) (lf 2617548835)) (node (lf 1053962173263995074) (lf 1044916484390305812) (lf 1053962173263995074) (lf 1053962173263995074)) (lf 1728691) (lf 774702702281457688)))) (node (node (node (node (lf 286731) (lf 7822257240352062128152) (lf 286731) (lf 286731)) (node (lf 88255274378863047984037892) (lf 954873077803057216) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 7449731143) (lf 828759098526138390) (lf 7449731143) (lf 7449731143)) (lf 3350935)) (node (node (lf 81605370723245044590002182) (lf 837755296893321244) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 96768634470540) (lf 109959216758856) (lf 96768634470540) (lf 96768634470540)) (node (lf 5839069209) (lf 936838887815823396) (lf 5839069209) (lf 5839069209)) (lf 3350935)) (node (node (lf 10256777027746147745798) (lf 125352379449384) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 12013854871) (lf 8559964864919107715080) (lf 12013854871) (lf 12013854871)) (lf 195720049893412) (lf 3359091)) (node (node (lf 86322065875085) (lf 8053588020) (lf 86322065875085) (lf 86322065875085)) (node (lf 15369674947) (lf 7010483400919983849484) (lf 15369674947) (lf 15369674947)) (lf 130857656139946) (lf 126450682724363))) (node (node (node (lf 1409392645) (lf 7896125281440327368728) (lf 1409392645) (lf 1409392645)) (node (lf 1035923583015338118) (lf 1035944469373550656) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12396716465226540220432) (lf 7674755344256643710998) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 3244303)) (node (node (lf 5435957261) (lf 85770363600924) (lf 5435957261) (lf 5435957261)) (node (lf 12819243183) (lf 1035944470044786772) (lf 12819243183) (lf 12819243183)) (node (lf 122610245001371) (lf 8781442906086034505770) (lf 122610245001371) (lf 122610245001371)) (lf 3178833)) (node (node (lf 18143619768329) (lf 94566456131628) (lf 18143619768329) (lf 18143619768329)) (node (lf 105015911276715) (lf 8560036922513145774088) (lf 105015911276715) (lf 105015911276715)) (lf 131407277777063) (lf 3441023)) (node (node (lf 6375596055) (lf 116556286296116) (lf 6375596055) (lf 6375596055)) (node (lf 5436416071) (lf 999876089399001100) (lf 5436416071) (lf 5436416071)) (lf 131407411994831) (lf 125351036977159))) (node (node (node (lf 79791760605869319544422404) (lf 8634103130781108699160) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 90068884478223274941366282) (lf 1053967664244621376) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14295916739) (lf 7674701303260138422298) (lf 14295916739) (lf 14295916739)) (lf 3244315)) (node (node (lf 14027202705) (lf 125351036878888) (lf 14027202705) (lf 14027202705)) (node (lf 62126769446957) (lf 1053959968602800214) (lf 62126769446957) (lf 62126769446957)) (node (lf 14967070927) (lf 936845484885590064) (lf 14967070927) (lf 14967070927)) (lf 3490139)) (node (node (lf 720660063086346376) (lf 8633995055385167888428) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 434221) (lf 8191291192222633558024) (lf 434221) (lf 434221)) (lf 62129454243913) (lf 963856091224653852)) (node (node (lf 10625473221738958618640) (lf 125352782102580) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 58829979623499) (lf 6493974571253223391252) (lf 58829979623499) (lf 58829979623499)) (lf 1657386792259289136) (lf 117656804786262))) (node (node (node (lf 81000834017453136398098442) (lf 7895981168451274506268) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1417261) (lf 7896161336625625464904) (lf 1417261) (lf 1417261)) (node (lf 52232641470535) (lf 855771894828744736) (lf 52232641470535) (lf 52232641470535)) (lf 3375401)) (node (node (lf 1220629) (lf 7516717096) (lf 1220629) (lf 1220629)) (node (lf 1466531) (lf 8456700016) (lf 1466531) (lf 1466531)) (node (lf 7181492323) (lf 1044949475108126800) (lf 7181492323) (lf 7181492323)) (lf 3457383)) (node (node (lf 120409073868947) (lf 981886979388424244) (lf 120409073868947) (lf 120409073868947)) (node (lf 4362477601) (lf 8559955859918876213260) (lf 4362477601) (lf 4362477601)) (lf 128108541542600) (lf 918828887084204043)) (node (node (lf 6644097059) (lf 1026922976333267002) (lf 6644097059) (lf 6644097059)) (node (lf 182524299550794) (lf 5903651740395191353366) (lf 182524299550794) (lf 182524299550794)) (lf 8121147495) (lf 7895981166252251250712)))) (node (node (node (node (lf 548899) (lf 954846689523925016) (lf 548899) (lf 548899)) (node (lf 15302172834) (lf 1053952271081603136) (lf 15302172834) (lf 15302172834)) (node (lf 16040730831) (lf 8560081966206000955414) (lf 16040730831) (lf 16040730831)) (lf 3227913)) (node (node (lf 1695889) (lf 918820090991345692) (lf 1695889) (lf 1695889)) (node (lf 3288719403) (lf 1035940072937799756) (lf 3288719403) (lf 3288719403)) (node (lf 8120868889) (lf 8560081975002093977638) (lf 8120868889) (lf 8120868889)) (lf 3162439)) (node (node (lf 118207768879251) (lf 837764092583641132) (lf 118207768879251) (lf 118207768879251)) (node (lf 16577257623) (lf 720650711867850760) (lf 16577257623) (lf 16577257623)) (lf 127558718603428) (lf 3375481)) (node (node (lf 87971467575436) (lf 1026930672914726964) (lf 87971467575436) (lf 87971467575436)) (node (lf 15369674957) (lf 828753600296828940) (lf 15369674957) (lf 15369674957)) (lf 1957999) (lf 8053489671))) (node (node (node (lf 188423) (lf 8634031073187070640152) (lf 188423) (lf 188423)) (node (lf 26940786663433) (lf 116556688949312) (lf 26940786663433) (lf 26940786663433)) (node (lf 14027448521) (lf 8781695096670051434518) (lf 14027448521) (lf 14027448521)) (lf 3178773)) (node (node (lf 3288604689) (lf 900814488306286632) (lf 3288604689) (lf 3288604689)) (node (lf 16040452267) (lf 1053958869091172436) (lf 16040452267) (lf 16040452267)) (node (lf 122060489179290) (lf 1044928579018211370) (lf 122060489179290) (lf 122060489179290)) (lf 3293521)) (node (node (lf 2214797333) (lf 918828887084367916) (lf 2214797333) (lf 2214797333)) (node (lf 104466155454634) (lf 7674638242969750470664) (lf 104466155454634) (lf 104466155454634)) (lf 1108016365787996386) (lf 9060220939)) (node (node (lf 12819112095) (lf 1053959967663112244) (lf 12819112095) (lf 12819112095)) (node (lf 4899528713) (lf 8781587004781436207116) (lf 4899528713) (lf 4899528713)) (lf 1076488969238724782) (lf 9060614208))) (node (node (node (lf 900803498022609030) (lf 1053925884144992280) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 96218878664867) (lf 1053968763756265536) (lf 96218878664867) (lf 96218878664867)) (node (lf 14430134419) (lf 738678304516898848) (lf 14430134419) (lf 14430134419)) (lf 3178785)) (node (node (lf 1812111379) (lf 8053489704) (lf 1812111379) (lf 1812111379)) (node (lf 91880723694654925561987088) (lf 1026940569324912730) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 122610245099727) (lf 7674755358550294872112) (lf 122610245099727) (lf 122610245099727)) (lf 3277151)) (node (node (lf 1269787) (lf 963864885774172204) (lf 1269787) (lf 1269787)) (node (lf 35738356244527) (lf 5682263784414951669772) (lf 35738356244527) (lf 35738356244527)) (lf 66528037642341) (lf 9060220968)) (node (node (lf 10805829789) (lf 126452293746740) (lf 10805829789) (lf 10805829789)) (node (lf 120410416455883) (lf 8560009907512451268628) (lf 120410416455883) (lf 120410416455883)) (lf 811091) (lf 6346382606463792283672))) (node (node (node (lf 94568470151309) (lf 85766202359836) (lf 94568470151309) (lf 94568470151309)) (node (lf 3020251173) (lf 963880278936961096) (lf 3020251173) (lf 3020251173)) (node (lf 122609976631447) (lf 7674755349754201849888) (lf 122609976631447) (lf 122609976631447)) (lf 3195179)) (node (node (lf 83418980732527781374738436) (lf 1035937872303685672) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3557187621) (lf 7674476113383164837896) (lf 3557187621) (lf 3557187621)) (node (lf 15369789603) (lf 1044939574134489150) (lf 15369789603) (lf 15369789603)) (lf 3457387)) (node (node (lf 981886983952621714) (lf 102262098051124) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 5570617411) (lf 6493929530858903093260) (lf 5570617411) (lf 5570617411)) (lf 1925227) (lf 94567060717612)) (node (node (lf 15235063971) (lf 102262634971194) (lf 15235063971) (lf 15235063971)) (node (lf 13758980237) (lf 7674539171474529533974) (lf 13758980237) (lf 13758980237)) (lf 16577781975) (lf 83567179104280)))) (node (node (node (node (lf 1597575) (lf 83570937298968) (lf 1597575) (lf 1597575)) (node (lf 10846892702916925472774) (lf 963882476215304256) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 1071978771065200842) (lf 936849887629803542) (lf 1071978771065200842) (lf 1071978771065200842)) (lf 3178765)) (node (node (lf 1433759) (lf 1026906483658850332) (lf 1433759) (lf 1433759)) (node (lf 3154468903) (lf 8412679184486756958292) (lf 3154468903) (lf 3154468903)) (node (lf 1794139) (lf 936849888703545382) (lf 1794139) (lf 1794139)) (lf 3293511)) (node (node (lf 10671546515) (lf 954857684640104492) (lf 10671546515) (lf 10671546515)) (node (lf 1107986675349635222) (lf 828752500516749320) (lf 1107986675349635222) (lf 1107986675349635222)) (lf 57731273252903) (lf 3473785)) (node (node (lf 2214846491) (lf 109959619084340) (lf 2214846491) (lf 2214846491)) (node (lf 125358554316994) (lf 792710504929165324) (lf 125358554316994) (lf 125358554316994)) (lf 69826572574823) (lf 8456142859))) (node (node (node (lf 1237127) (lf 8412679151501408124952) (lf 1237127) (lf 1237127)) (node (lf 57727649128485) (lf 117655261069376) (lf 57727649128485) (lf 57727649128485)) (node (lf 14027399313) (lf 7674566195271317061658) (lf 14027399313) (lf 14027399313)) (lf 3162391)) (node (node (lf 10805715085) (lf 94565516541992) (lf 10805715085) (lf 10805715085)) (node (lf 1450033) (lf 116556689244244) (lf 1450033) (lf 1450033)) (node (lf 69825364451407) (lf 101166881488944) (lf 69825364451407) (lf 69825364451407)) (lf 3178841)) (node (node (lf 84122774184073) (lf 1026915279751872556) (lf 84122774184073) (lf 84122774184073)) (node (lf 855786745484361882) (lf 936849886690279432) (lf 855786745484361882) (lf 855786745484361882)) (lf 1108016365787996326) (lf 954846692946640920)) (node (node (lf 14966579355) (lf 1026940568519524404) (lf 14966579355) (lf 14966579355)) (node (lf 57729796874249) (lf 6493929535256949604372) (lf 57729796874249) (lf 57729796874249)) (lf 62129856913489) (lf 9060728896))) (node (node (node (lf 106507) (lf 85765396955164) (lf 106507) (lf 106507)) (node (lf 129204227498147) (lf 128650377510976) (lf 129204227498147) (lf 129204227498147)) (node (lf 1744981) (lf 7674611234566125731872) (lf 1744981) (lf 1744981)) (lf 3326241)) (node (node (lf 12013707411) (lf 963872580610506792) (lf 12013707411) (lf 12013707411)) (node (lf 97318457409680) (lf 1035953266674679908) (lf 97318457409680) (lf 97318457409680)) (node (lf 14966988961) (lf 8781587024572645507120) (lf 14966988961) (lf 14966988961)) (lf 3375461)) (node (node (lf 85232590957989897410068490) (lf 1035922480751755308) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 11732417495893935505438) (lf 6272559594774731063308) (lf 11732417495893935505438) (lf 11732417495893935505438)) (lf 66527500738601) (lf 9060679720)) (node (node (lf 10805813393) (lf 8053981236) (lf 10805813393) (lf 10805813393)) (node (lf 129207314800843) (lf 1044936278552674324) (lf 129207314800843) (lf 129207314800843)) (lf 2023635) (lf 83566373699608))) (node (node (node (lf 385041) (lf 963856087936040988) (lf 385041) (lf 385041)) (node (lf 26941055082509) (lf 1026930673720262728) (lf 26941055082509) (lf 26941055082509)) (node (lf 1108007568553951382) (lf 6494001601647080685604) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3178801)) (node (node (lf 117108525703317) (lf 963886874261880872) (lf 117108525703317) (lf 117108525703317)) (node (lf 12416606359) (lf 6051207670890045292552) (lf 12416606359) (lf 12416606359)) (node (lf 15772442819) (lf 1071967769371164742) (lf 15772442819) (lf 15772442819)) (lf 3285391)) (node (node (lf 15944730714125) (lf 112155286831156) (lf 15944730714125) (lf 15944730714125)) (node (lf 1859779) (lf 8559964867118130970636) (lf 1859779) (lf 1859779)) (lf 1630363545429098538) (lf 4295393291)) (node (node (lf 12013887651) (lf 7896161328929044070458) (lf 12013887651) (lf 12013887651)) (node (lf 5436465227) (lf 720658408449245206) (lf 5436465227) (lf 5436465227)) (lf 69826438225983) (lf 963853888912785432))))))
set_option maxRecDepth 524288 in
private def p27283 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf42035c05f00d501be02f806e84ab018c12a43d580ca0f52128c06304a1015601f80548de31c7438946ed8e3a1bb2371c71d0dc51aa639386a880331c5400c46ef8e2a1bc2360c7150d8118ee38a863a8dbb1c8c70046958e461bf2349c6950d2519ce34a86728d9f1b7436746ad8dba1ab2374c70b0ded1b9638586ee8d571c2c35546db8e161b922edc72b0bb51b6639586e88d1f1a3c36d46c58d1e1b1235cc68f0d711b5e36c87008d871bfc36b46618dfe1b0a32ec6ff0cb9182639286608bb71c3c2ed40198c120062728c32d03520a841af4d81807236026cfc0d9006e367a727c0bd1b3108be020822e80bb00f402e4125807e04921e4c0c90791393615e8dcc8ceb19d41274e4b84de084a724c13b039d38761de8e1c9c8f13fc0134da9816636a2722c29b016e0db416b4de9835200e46f4468b8c861a2a721cdb30d1b1b6434646a78d1e1a9a325c7230c95390602f80ad04fe00c40344e3f81aa04a40854e3d80460e7a71dc1bf1c5d38e61058d1e9c6f06d40524e35804a0e7a719c1f1042d38c608d84809b7b0ec46de4631856e16f202cc03d00b1023e318808e9c5f033c716c4150149373e01f8dce80ab04fc02a4da7806a023c01a8da69c570db40e64e2980c61a02713c6970c25183601a80650c1a383a712c64d0d31388e38886ea9bbb37740e94e0786ea381a331c663011d360614f8d809c43033c34d4dab8d321a8e39286a28d370aac05244cb8bfe132a317c08f1b560432315c08f0c5618bc39187150c261a6c02580090745387e02082ad014938760288e1b9b82074a70cc1a900c203643404e17812e0b9a706ce0d07d13856014806c9c27185c33c4e038166101c7014e0f87fe00d41ba8e0e9c2300d4707c3b30749382e705808e9c1b007c0524d899b12023a705c62f0c2e013231ac635011d382601a812f0219381e2bc83d49c0b185c3594e0384860ee4305c0350c153806315808e9bff360c11047118e4e1c442ed4dfd806a08cc01680489bf70fe403c4df9825e02c411b82990cd537de1b682dc9b1f024c04f82e68cd700d46d986d90cd6087c00980071b1d36ce01a861b0c8e36ca331c663044936460478d9103a537d6321864e8cfb1b6433e4df383e60a3a350c68f0d4137c61438def83e6084a316c62d011d365e196808f1b2e056a241c08f0862120c3154ded806a02a4034804b1bd7185c3114de981b2042a126c32d0499379e15783669bcb018c1264de39ba6378612286710e3d377e1a1834913e53776321865a9bb71ae434786288c4f19f436c86269bb3030414482de9baf030414480768ce31c2c3384dd58126026402a4dd38bda17f26a4c72d0d931c9c364471b8e3a1c6a319c633011d1aee39386ba8ceb19d46a482d69ba3151c68f47298e561ca46bb4dcf818a050402a4dcd882e02926e5c0bd00ed37260f882129b8f1c8c33a4dc5868624ba6e1c1eb0a46089a333c7150ccd370632d86178e2a185a6d4c039046e36a26dbc12f03991a0601b808f1b56044a33bc6770d020b626d4c02b0091188639286208cff19fc16c4da58e4a19da331cda90ccd183e01c8db68c1b1a84047860f0c69181e331866b0c0e1834309869f1b4936fe317808e8c17023c315862f0c0e182c309869b1b4b36940264dbd811e0e943178dbb8e2a1a6a6dcc66b0db21a7a6dbc1eb044136d61ba8473075536ce024800502151a0639286809b63104c0524daf9b56023a6d6cda7011d190e38a86429b57190c6d4c7150c5d369e3188d4302151a0e30686829b4b00241d2463f8e4618fa6d1c037005a02c40978da180921c2604787090c25194637f86509b17362c3314d9f834e042a6cec2b9063d366e39186629b3300f402a464d8e4a193234bc7230d2d365e32687250c59365632b81ce9b1336243194d93811e364638486568c8b191437f86689b1f042c0248d8d8c7e362e39186128c731c9431c4d89843e361e306866a9b0b1cb4379c7270de5360e335808f0c1a18ca6c0c1eb043d35fe07181769afb0b5c33fc08f0cfe1c26391862a80b700f402d46118c221c226bdc0250425344e2f68d1283fb07ec0fe85e89af3047418f4d778bda18126bac7190d0f1c9c3434d739a7e009a6b8c1f3042935be07f81949adb112c6b5c0ff08c924961a489248e271c4c2ed46bd8e3a1af2363c72b0d8d35a6363872b0e2d359e03981df032d359615a82689ac70acc1354d618e521cac3814d5f80460e626aec1f503e60cf26adc339067a07cc6acc2b504d5355e01e8d55818e01526a9c13d1aa3036c0804d4f9a8e2d441da8b469a9b008410b4d4b8cc63526391867e9a8f0eec1d78b4a80af00f4062814700ad351634e8d438dfe19126a0c09d004d34fe0fa81f70bd134f620c83e89a7710740524d398bba178c23f4d3787fe10ba69ac023020d34ce062803d029a0152368c7230da10f2601e83c900b134c601e80c700b134be01e83c700b134b606582e49a57032c1734d298d2e120e39186ae88fb120c2ef847c9a470dec6914d27807a03241e280589a4b00f406483c500ad348e1f9841307c534860fc82689a3f17f42848d1d8e321b8639386e09a370f3c2544d1981c203ac0ca4d17886e10fc0524d158bda14f42a085430b2e344e2fe86030e2e344639587289a1f03ac0b94d0d889e11440134d0b859e173a684c4490945) (q (ReplayFast.packedGroup 6 0x65c0cd80dd02ed161620d858507060f927c7c6e90d993e3602080a49f171c647c4c6e10a0d3e1e2258f858bf617a26bac44f073517662ec82fa8d1313ac28345d58aae175436d85090ba217642fe8d7505f51756344871f05f617542fe4f83836e3c9a7c0c5fb08f53dfe1ec83fa9efb166c77fc4eb1dfe15f27bdc59909de15f27bcc075051d3dde1c480269eeb0afc2e44f73992232742bc8ca48e0f1b8c3834e9d9d3a01327b8c4270b8d3dbe2cb86029edb17dc2404ec589d614225e8c5650bf92ef61e7857c97772eec5aa817d1779160e1e785828a5314a42f44b8f880e3b125c1cb831eda2f440bf8b8e97072e0c61d4bc78052012c6f586fc970f060c0bd8b8697072f1c0c18b829edb05ec0be8b649ed70acc0fc822e9ed30ab47b1420183fe08042f44f678bd2080419e4f6580c60a5c3194f6383e208ba6d5c40706ea0eac6d583d49ec30df4225839f0ada0e62205c40b06ea148c1d54f5f8a460ea27aec0d90c5d3d6e03284090db93d661218ca29eaf0a940d88dbe9eab04cc0884f5381820a1403d4f51837a0ccc0b84f4f8be6180a7a6c0cb1d1d3d2e06581b901493d2615582831e8f07cc1344f458aba155c5424f438a9a154c2a38a7e8e531ca438b4f418aae143c68ecd1d0bf93cfe01f847c9e7b114c772450d89d6143279dced50afd3ce62e48f378c221c7a759ceb307453cd60998b549a9335242524f33819a02fc5b54f3180523cbe1f6806a9e5b12841e8462784ea01a43138de49e5738142164f299bd601a2793c2b501493c966918b689e47035406c8b568c5f00dc3174df581aa05fc0d3815b1bea0432709ce131bc93c8613a81eb1bc93c7e0f482791bc93c7627d8f1b8bf217a278cc097012a16e278bc29703d209c41274f15881e146c1d242dd8b860b726d7c1a11b5e04426b2c3331ac93c4e2bf8f1186aa092c19b47338d9e1ccc36686e90b3615f42e8860085d3030403d42e185d202541704f0f85da0cda786c07503353c2e7858f0d11ae156c4e64f0d8aca155c4674f0b93be23542af89ca9e1301e4147493392f60d3c4994f0789d214224f8c34913e13c1622984b49e0703740b84f018b36180a77fc5071dfb1b8c37a4efb818601ea77cc3f71def0dec1cc4ef5889a1192779c07502d60662778c5fb09093bbe2fd831c9ddb12ec3004eeb88961192774c261067916062cd85809dcf13cc2c64ee582d612d2771c4f7004d3b8615a83669dbf13dc27a80269dbb11342594edb83be075c05247b384c2163a3c7c7b306921e3a76cc4f30a2d3b5e130833684d707cc1354ed58e361bd2769c4eb0b053b4622384a89d9f00e434f8dbb1b0e36fc00782209d9b02fc0524e239c46149a740c1cd1d0201a2765c37b07d13b261de804a9d8f188434c4ec586ea0ee4761c3a51c4e0132760c1b9019a38b275fc03708e61c746a281129d7b00bc01b80ab1d761c3c31f861e9d77060c0344eb985360db41af4eb789f2163275ac29b06da18cc346835e9d67389c02544d789ae114c2594eb18376038c0b84eaf8b7e146c2d54ead80d23a040e74eab818e34ba754c1ad02153a9e28a8465073d3a9622984cd09653a8e06e81b3031605c233bc27103d219da723c5011c8d3a8615882e69d3f1a841d14d9780c60a846cb4e9d9b16088274dce09073137661588dd89d33079c6fe8d8b043d3a5e06782e69d2b100c36e4e93807e07040524e919bd601aa747c1b701493a3615882e29aab00f40a28d549cc704f47314e37807e38da745c2a31b7d3a2619681a902b53a1e1b382ed06793a160a58d569d070abc0e28e2e9a77071469d4e4d838200fc7264e818c42196273fce09073939f61108017074939ee20e8e669a770af469d4e7989e6164a73bc3bd00a239d66e081ce9c2b02dc0c1802f1c2903d631d862101e9385613a8e1481eb03d41a780689ce7009410b4e718972136a736c6dd0c6a184c3508e6c9cdf0ef40284e6d809a00241d14e6b821a18fc31b4e6988e6044a6cac6dd1b29399e15e85ba9ccb0c9c0ad4e638322078a730cd3f0431397e6c58d809cbb185c0264e0181660ef47004e5b818a366233bc2970cee093a72cc2bd06cd395e357842a9cab14541ce4e538a2a085a71fc0c31bf5387631f8d9e9c33030c1fc807a9c2b01a4313824e8ceb018c13881e90ce938461bf80269c130dfc1be85e89c0f06ac36e4e03809236346cf4e018b8610142164dff818a051c6cc4df9864204926fbc12f1b3d37b61a180f4864317ec18d4319863217841904dc3806a387233ac2970ce936d601c8dfe8cc700e43314da380ca380a306c4070c19181e01d86069a9f06846d1424d80c609326a3c40308611cae14d8df68e4f019470344cb8822132a392c2a51c311c8e01d8dc28e3b10246da471580be37b2389c5431a9d1c3e0d08e3e8e1706847044701834237e237fc4011c211bf602f8e148def0ef46a3404d806a0132024c0350091013e01a804e809700d40254051806a01420adc06102b5087e01c821e80db017c036425380c6094a127c063049d0576030815c82bf01840af43a780760e9a1d2c03b074901a602f806887a701941e943a380760e8a1d5c03b07550ea601d83a8844700e411142278072089a110c0390441089601c8224822700dc089410d806e0432087c037021d044601b8110821700dc08543d180ca) (ReplayFast.packedGroup 6 0x196c30b863b00921d7459c8da918122cc46554b39807e334c6088b319caa035422f80f6962f1ce457a8033026a02c404c8091008200fc00d8179030605ec5988ca718522eb462881a100ee05c41378327162e375c1428c8f196a37f40f3829f1c252c5e01f8c290082329c6678b17046e19aa598c3bd15e92c5e00d8299054a0a7c6648f5119591d763ae8c9515f708cc64447398e720eb404e809107f2110239ccaf5006604d4077803f007a066c57d814f0e712bee0198af515f6060c09a80ef007e2dec01e84dd175e053c79f8b1695f705e457d4b1788d61d0257dc0911bf52bd60198afb15e92c460c180ab00d52c262fd832295eb2bd42498b17166200f401f8b09025a03bc04c801b029e2d0c3a08b1108fa13340b94b3189c23cfc3e84b1795ea117c01e803f161204b406a8b17166203bc0cd4b31966212ec79f81dd0e812cc601e8b48962f0eb400f8399008200f4595803f16123be41fc8075168a2d1c03283ff1f8e2cd414c80bb0c5e06840d38b171f422c4257ac03d007e2c2409680ef0132006c3e28b3115ea2cec5888173031a2ce259dc03d007e2c2409680ef0f8a2cc457a80d5013a069c08686410c9a2cec5a18b4b180a1f340ac8fad168a3e9c5a4c4e11691301601f84e108f92d2e3a78eeb0e992d0e01e803f161204b40778b17029e05ec39c4b3b807a00fc584812d01aa069c08686410c9a2cc457a80ef013a05e40ae8fad168a12845a484e11673053c39f8eeb0e812cc601e803f161203545988b11034e39ac59c4b31805e00f401f8b0901aa026c04c801b02e605dc0bc80f70c6e18ec31f86231d5204345a1807d03420ccc0348b17166209bc13a8d2d16691f1601f8ef50f8a133423e4afb806600f401f8b0901de04b4235848d15f62d2259cc02f02fe03da57dc03f007a13840a787428fa701042fb853c8f9f04bc73a80488ee709fc0364737898a1a3c324442583ce087a0a4c59f0a4900ce2128fc700662ce457d87370ee612ec79f846902911dce01e84bb1e7e00fc584846b029313940a487d109321d0239bc4bb1e7e00fc1db8fd3077a30a4667846b0fa500ce39b83b7084a3f1c39b84bb1e7e0eb404e8091008200fc0198c09078211ac3b98caa806710947e38737075a0274048803f006600743e78c11078202cc11b8299185a394c2718441180a2ffc1f9802d0276069461380491eb6184a3e7c4251f8e1cdc25d8f3f075a027404887cf078211ac66987738ee611023e7c737046e109425d8f3f0f9d2bf6059823705321b743178613000a01223e9c2370eb51f3e235875a8e6f109425d8fc71e7e1f3c59d873708d22bf239bc03f007a2c245a5846b0e6d1f3e25d8f3f007e00f43e78b35161211ac57e47cf81220eb404e844109763cfc23487738f9e108400e8e5307f20a4c3b985430fa21eac3e98d0b1e6e374a57ecfd50eb52bee57d83b71fcd2bee01e8afd15f52ce67f78b19876e0ef467147378f9e158c3e844258e6e10923b0c1eb1b69183e14f860e8ebf08cc74c475d857e08dc64a473781361cdc1db875d09ba3a5c668475d9f8e0ef46674737876e010439b8ca909ba3f4a39bc299046e1cdc05983c102661d740d6866a8ebb1d84394875e8e6f00fc61583bd09ba30a2212c03f007a007459c8fcf0e262c647e98b4716122d2c7298b2103ce13847e38b17166a02e4118875d06da1cdc21287b68ebb00f47e38b350eba1d843af85c31a251cde14c81a100660db410f87371b052c6601e87131672010401f801d075e2cb45858b5108da394c59184e11f8e2c6459b813104621d843af80b7006617b46e987171a221804302840f06da1cdc7ed47298e52374a7f7c03d167f2cf41d78b3e9f9f137459c4b3b807a2cec1da8b3496a704c40d081d296730eb404e809b012200f400e8b491e7e3f3c1d783b5169e2d4c7298e970f5611043e78b3907f20b3c14987729fdb05ac7da4fd380823f4c6534feb877a323a7f4c3bd078234027f3c3bd17c907be2fb85410bc612020f6c1ef03da176a57ec3af15f93f9634e8dbb1a8636fc006810c9fc713c428b4fc98bc617742404b2f9f922cba29fc2a50cd514ee29f85dd0a753efe1db8ce49cab007c72a4c3d8a2a3efa5c2cb85187a05fc5c84b85830605ec5c24fe18c7e042a7efc03f17fe04ac5e94fdd8bda18027edc2a51b5d3f661ba83d09ebb069c7ae4ec3802e001c7614fd789d2141a763cec700d53f563d582d30f9d3256020803d1656320e641823d19293f4e020803d075e0ef45954fd186921e4a7e7c03f007a2c342368b489f9b089c32281129f971efc1a4879c9f9308c459d47578eae1d4e1a487529f8f026c04882e69f8b08dc1198c869f8701047e0c4f10a793efe00e82169f7b186434e83b3074600240254fbb8b12162c29b4eb983463ae2303c60704413ee62f185e704053ede1368fb585da0ce27d9c2a7044139762158e5d0d653ec605e805c9f5f16bc27c85369f5b0fdc7d5c37b07c53ea606b817f02b9189e256817682b70cb413a8fa902b6001400986269f53194c328867d0c4a093400380689f4f12840af4627852e189a7d2c1a701b2044a7d1c037035e18ca7d0c0bf031a01da1c1c3830bd13e7e0488f9d86f6009a09ec13d02493e6e14f82269f33127c0bc832702b205d45894f97835a044a7cac0bd00b13e4e1a489769f23))) (q (q (ReplayFast.packedGroup 6 0x3f40134d69897a128a254cd6909513fce23280dd1f391df67f9877c9feb1bd437186889fe70d241a189e48f4b007c3d249f5868627d27f8c2ab04d93fbe010802304da028c1f44feb856a06f41b34fe9804604124b9c34112e527de1a189f693f30d0c4fc4fe7868627b27efc34914653f6e1a488209fab0d245224a49869229227e9c157032d3f3e1a48a6694a70d245294fbd8692299221dc43b01493ece1a48a629f4f0d2451b4a4b8692292a7d0c349148d3e6e0ea80a49f33124c4cc4f658842171a7afc5f708f53d0e136802507d12216442834d131139ae7a18e6a9eaf153476a8e5d9cba1cba7a6c11d08f93d160dd80e302e53d0e1a88349114d3afe2ab85c89cd7222c1a6898e9cc73afc73548a99152398a794c35502ae0ce2790c15706aa1bc417583389dfb1c142e34ed58be6167c3004c2b9856172411885269d773aec55a4ec3840a143a52fc34d1309228e52f859f14ad1d264518748913b0d4444e4ebf86a20d244524ebb8b3e2ab244ec349113922a61a8834911513abe2cd85a515092abe2cd85a5155d3ab601382f50e27115c2f446f78e261bda754c45702423bc274cc351113d38e62af8e389d03007404d826c9cef39dc1a1834913d139de4b58341130125ee1a0897a951716645594a0986b62822541ca83151539d66888e549cd722241a6898c9cc722341a689909cbb1c6c6e94e558b3e3d3a724c1b3014936be01b8dae8f03007c3c04e159dfa1422709c5ed1e81223e15582e690eb223c43a4dfb9daa16026e1c987069a220a43ec87d06a20d2444c487d90fa0d344c04749910e0d344c547478e921d1a6d4c1f9056609b26cbc977068e22223a4c35106921d22447c34906a20d0c44748a386920d4445148759b2e0d341a088749b2f21dc1a389648efb25f41a089668e8f1d1c1a6877c9b0702d472e415b8536056a6b2c0ab1d59358e0d48d969a8f02d473b4d21816a370a585c0b5161518262a38608829317cc0a44d0b816a3ef216ec0bb05b9334601c8f56996b02c47244cad835e3afa655c40f1d5d32a614b8e148c1b02d4306477380621dca64ac1ab1f4d320e2078f5e98df151c7a24c5d855e3d3262dc0cf05c5315e0178eba849b0a841264c518172351a395c0b70e551c9e2038726899706c4265472385461c8a38ec03b0e391c560148714987b06fc3a04b11805e2c4209ec1b5027930ae2a28f068e1f00dc38746fd81521bf2313c1bf0c4d309e1598d2098230dec1f24c0981460f92602c5230c0d2ffe2eb84a8975f05ac25b4b9182d62dee25a85e706792d4620e82b701492d3e1a483430f411db61a4834f0ed92d36176831a8e1b1ab4386462b8c56000c0088eb284473b0c1114b4b8bca14f25a4c0b30c0d2d1e1388e44968b106c15b85890b6d181e7618606968707ac7cd4b3b86860d043fb4b3999d633cc2bc8cb29627033c06584e48ab315645894a898ab2153c2b18ade950f2a0c544859915192a0e2cf859b15052a062fc84f10a6d23de540854d0aca23da540c8fd0aa22a1a389ca810e252cc606382e6962f0cf41418d5a8def2a0437b8b5095030edc7f448f596262a042b288f49627159c2b1890e961f15142ac8557150d29f65408f4314f91f3601487cc961b143c38385c88c4f03ac3134b0b877a10c2582c1e7054a087a580c0bd00f12bfe14185151ae12bee22684b495ef06fc7814af58bd238243e8c4fd004d1f3e0fc8d628f9b02a479480488f97320c11b8afa8f8b06d405f8e628b6b13fc1ed858c8b6716cc05185b48ebb0984146475b855a08ba3a8c29b0e9f02ec2e284828e9b0f1c02e46098bde13a47c585fc8067148c7d9401f803e00cc1db803f007a010458083af076a2c2c5878609160a137479f8b0d08d230f457f82310eb51d0e0c680788e8312bc0b9473f834202dc31747399bca19f47b2409d81563a02019c01f076e007c019812d08da027401e80ef007e1d0c3e8814f03ba3bac3a887cb01e61e6204ec01f075e00f439c8033025a11b4077803f09261f1404e8eeb0e7e053c0ee87a9069a1d3204ec0ef013a026401f803d00361d043e6814f03ba1d3c0b98f99162637d457b8fad169a12842708b4e8e7300cc096801f08da1ce43ae84df03ba3cfc3d5834d0e9d1d7601f874109be11f239cc12d08da03bc01f803d029e1d0426e847c8c13026c74b420f835e11cc086401f803e2bd47e3820f077a138c667420f803e00cc57a80b30c1204ac10784e31fa608dc14c8c3d1d323faa31dc3f31a463bd41cc4609807e0ef42718c2887f30d2c16c420f89c63fa200fc63b003e3f1c630401f806600fc31d8bff01aa010462d80ef15ea3f7c04c801b1b520a643098dc70c7e3aa4637801f02f2083c5c88b851ea205c462e83271e41083e0198af50c76007c0bc80ef1fbe010462d8da90c361a0c14c82370166024403b826f069a0b5a00fc03f17fe03540778fdf0082316c6d486130c7e3aa463786150c1218e431080b300560eb407b845f041e31cc00f839907d60fe40358b90841f010462d823701660eb4048801f003a0efc63a8e5507320e7462b83eb0a0a079c035820f172209bc138807718ba35940ca463b95ea00fc39c8b171f8e18ec0d083bd185118ee57a8033016200ac020803f0c76329c6148ccf046e1f3a31dcaf5006604d4058802b075a010401f83bf039e) (ReplayFast.packedGroup 6 0xd241a0897893ef27dc4c7499193f2264284cc0df01c217a27fbc0eb0bd13e6e070819883b7076c7cd4fdb836e0d9a553caa7192608ec5994ef785e217a272ec35b1ca938e6279859308360cec72e82111fb6428c1bd83e31c7217e42d88fc3214138e61bd841b07c638e42dd809b012a009c0b484b509c213747fb81951dee03e484c50a38a2a3972850cedb004e42840b48071032d3e4676d80a500e23e42850c0a502ca1344013909f88b612d284ec4931361426e26a8123090942364c284bd1305416e2fe8dd3159717c42f78acaa09f17f46e9905a9ecb07747b284e49fbb0d6c6894fdb80ea3de41ee82b105ce024c0ef8f909cbb0a4414680711d4138e620d85df08b6009c04d8fc30b752dee1a188da95a70d244774aa78472090c5944a5589a2139219dc4f304c2163c52a816b16f60cec15e81c51d0d295652a84f304c2163c2c98a7988363eaa539c98f13be0b4c46b4a5589e609842c9858f00ea3de41ed82910562084417380910196009c0b38196949b39747ee4a2b9b8e195a507d08d14cd272652683491391258e7ed880a92a3254451a4817902e122440b8497103125667728baf08b20f9245fc2ab05c522d64dc848d133520e652a8f0084e74064275892d04e620e449589630bda38e445f483989d622d441c9022916b252448c85ed1c7222d241cc59b0aae40fc1b48d12906f20dc2448497108520ae2488838902f28ac2488816892b0f341fd448f891e20ac24a848b14f1255655d885909162b4a4a8ca410916207a139d02304e60d3c827494d8ffa12644c948318abe22fa3f7c493093220c23f5c7eb129a12643f747eb891a12443f547ed8fda122424b87ee8fdb254424887ec906f2a8c24888369297252c24984891299252e4a8848d129520ee507848d1455123e553883b091e29ca415c82b090e211a3f9c95512b2122c3f950999b320f2a49ac3491269425e2f685f115a942560b584b8a12709fc3e65091864a0c7a847c4eb0af915262a48ae69e2315742af855711f52a561e78a9494ab3c4483f494594aa2512846c34913c1422e2af88eea11328dc843c34913613cf62668f3c9dfb1b8477e4d5986c60d946ac5085869629726b3c09709b535660b58d591ace007405283d7099e2eba21ec43d086a02927c7cf8f1a351f462e2867e89f713ec3e8508382d60ce2840c4bd14952bd62fb8af4a06f0d241a788b484e7166c1394d77888e292e38c87170d9234446bb84a4938f292c4e35017843a1502808c4551e3909de6ed842a84e7155c13987050dc21bcc762827720fd3fd67fa907e8e730a5c39c4d49811e1b0c2624b4d85da40dc5a646058bea112425e8d490c092306460834f202d2306460892e9c2b4044494427d85a64202139c4eb0b9209cc13e8e1520fd42062ad85c894ab0d248274945928a26324e7ca550692273a83fc4eb0afd29661a48a589ecf3d9c6ac507d84121f7a83dc34914a125161a7894488771c1c2e74433886610ea83cced120ef3e3c2be4a13804a11724cbc9970692284a836d06d20ed406e1e783ee924b249480d8986a0ef24d44be506d869241b249ec93d124540668089018a027404c4c0492586962492837c42707dd1c0e2e4870520de1c0a83ac4550bd141ce2cd903ea0e3159481f506f8de63444789506d8696246a835c0ab0c42315a834c4191821419e1e78f7aa0cb0b3c2e4506388320f92830c59b059e40fa801c4f12005417e0ca8199017e01ea584c11d161141662cd85c6a04b00941cc4f1b89e23c6a79dcf3b0bf924b6812892ca02b405482c505d859a40fa82dc5ef13ad416648f834b13011e961a48a5c8f031e943c0505785e60cda3d2c3490f49415627785990afd414e490834b13051cce1e78732a0a323141a588b0a09f24ac1a5898ca09b0304171504ba096158c2b288c6a09723542b4899aa09327642b18998a08f0ce4179c2f305ea009a822c4f70405410e2cd8fdc9e2713bc2d28f131e9d410625e8fdca07f3ce46e9503d8b3e15342e34733889212f439984a28c0312f43004d69889235a281dc349142d24b6496898ea07317e427e85e8911b24bc1a9888ca06f1f3c19b50318bc640c26acc33d1ab20ce249ac34f126940d61a78940a0670bb47c350318bbe08ac2a0502f8bca0cda80bc20911b13ca62fb85e897730bb45dc4d779e5235da6c2c5a5202e36147a7502d85da0cfa68ecd1d0d1121a64358868a01f083410588b490d3403c434486b86920d44435502b93120d2c4934fb39f662772812c349204940a61a588a6a04f0d245145025869e251a49ec349069e24f2496c34b1259248e4c2834b1245408e8118349069e2522811c92f06962642810c37b07cd230610588c08db31b6438b4dd189d217bc6e84ee39dc6145a80fc4531f01407625885e891070d2444150118692404280dc34f127d4066494834b131540262ae868890d70d3c43548778bde4022434c869069621da1c1c3810705405e27785a50af9403e1a6900ea02b0d24809c34f127140461a78942a01f0d4c48c500d8be2290a450c349114121ee43d834d12fd402e22d816f096940262a385fca00f082c48150058416218a801c5f70a6d40061768f1c9fff0bb47fec365066d3fee19e8337037a05ca5dcc363066d2ede5db8ba30b8a2ee27a1c095012e3d0a7fcc5f70a813fde686846506f6)) (q (ReplayFast.packedGroup 6 0xebc2184c3980c630e2467c8e90692233a5e3c0a9178d381605a83bd08623814025442d9bb610b2646cf6b1ed20a425c2c3251ddd2c7e3178eb3002a0e8a11ac235191a328c1198b40846b2e1411d8235163d2e16640824116512c9e0ec84e4954f2a9c77b4b2581d205c258dcb25164e2e1458d8b25164e2e1458e4f29918a403c4744b27964a08fc1208235164d2c6e11c8b1a98ff112c79444a3879e41dc2514c39854236b25e7c5e10bca14da5c6cbcf171a05fc61c4b858476090c1208c7e921f2e144874b4b8bc22d2a8c0c17d039d36f601d80af1b7945fe6dd83a49c4b1a8456a471d8e3a389464a517d8b364172740c29105263a0434d517b87f60f347be5047a08e097482b5047804e05bc823517989e6008c13082f50f6639e419e841b02de0f8a8bbc2610eba45d614880c100f145ce20d8e66a2e305e4763516f81aa043a8b6c3f700f145ae713911a903f0d2440f51699c4e013a763c0af22360fb47635167835a409a8b2c497107d458e2fc8322a2c313e42c7421584c2099c10a4f3b89de16642a68f3aa2070afc881515fa132009a85ec31b063e070485e8f8702492bde25c8af70965323e12e833c96472c8c1db8c8ea1f7109c2e750f5a1ea009a84fc41d21f510ee21d850e992f0f745d74c85837e427a597c45313212c966428b2f1649321664282370466322a642cc85047a325a61ac1a7035630d28acc03501660a5c04751098896437280ec5ed1a39311680e833c959310748ac4ab1856e43f2245cac910a6122c5584225854a0892602c06300c231125e9c40f18092f262368d0a95bf02a40264ad5834602e431a4a09856e09b2489ca3f14122b52487cb6717a605f45e4455f8abe2b7c48789150a8a244a485d1090b9d157e2af915f121a1534485515f8a8e155c488455f8aaa157c2b28adc95bf457c570855115bd457e2a5855b15cd15862b08ae0a2bb090c028515b805a012a8acc2bd0b71455e117830703f945560148068a2a70364086515181b205728a7c20104d1453620c84af1f55452e20c8faaa29307e4297822e97eb068c5fa51478cba074a8a2c46d0935450e1ba840707494506014804aa27f104c608467596c22d6c33a8b5ea27b008c1cd4ddd83423774085513b8172073a89cc0c7226f0ab41734acf81c62b3a89ac011002e36d2899c3af085544c61ee84b89c6b345c27242199c6a0862897c41907c51fce3f687f2a25b13140ae864d0da51c1e2e387070a0d44ae3728730a2030f84259452588ae1202194c59b0bda13bc6e98d13149a417438c871f03621bcc37286110afe149401d8329220135f605d84031af9440e27586db0dd2440c28451298a4614746724b4985322d22893c6e10d76143c17c8460a24b063c0b94e0b806a382a891c02b01ae05ec058815d21da012a890c1af08d6409a88fc0c9007a0714716511d8566029288dc40706ea0e8a88cc0d7033e057288bc1a5196944560718c3c9cd306bc734511389e6163a888c0b30099443e27c87b2a21b0d243cc510b8b120f92884cf370bf9441e2f285dd063d44161768ed6a20741fc102824b051930ae020803f0bf243942f283228ddb13a4396872f0e621b843768611185544062cf85ef1ef613bc2bf903d207e102429381eb220141762b2905ca20302ec39c4fe5856e08047db42dd853a0b72685c1291a151dce056877298af02ac62b413d81b604f26d6c0371b593ad60d18eb49d6700dc7f24db99b720892685c1a1204d1c2e0978d0b0766350c3858015000a3aca7aec0611eb943fe370850ea1fb03346e650fb85623d2a87cc121090143de090831ea1eb42c485c50f38bbe178407650f1817a01ea0adc0ad02b513d628b84f5073143be2fd8480a1db193430a50eb8a6a17a2874c44708c1439e0e2836689af12cc25c84d7037e0292872c5f90a79438e27b82110a2d43860d98176a1bf0d244d750dd8bf6436e08e8480a1b3009c0b390469af30bb46bc50758bf641d286bc21303e235e248bc341122d20ee41d84890926284286ac4cd1e09434e07f8ef48e2717dc389509f838a0ce27c2d0b11f0905a60b4909e9f0b114c7c242df81460b7a868c2ab0562163a567c1bb02490b7e04b82de958300841094a9595822a545674dc5868a3712813c0d5021938e62bc824e93230e041f1497b93220d244bd4a1b89e638e24ceca1b069226724d2d0271349205640a83490ff1359e0498d66a19f0ae411750cd857a16f2865c4731eb937e619687e0863337e418c50c788b605a486390c9a0c612e2863c4b3096a0f940b48d4089b302940eac4d902cb059425a41c782c60d940ea8119038d43162fc90b10bd1430e4718349118d4306015804aa17f267c7e2c349143925464a88b1f1f8a320285ec31f2177039c2f450b98bf61c4a85bc4f30b2637bc28b50b185de42c285ac4b302ed42ce08a814ea143025404b85bc92a325448504e399c72163a858c2f1004d42be1a489bc8eb3007c3ac50ad857608ba57ec03915f9351e09d8d4692a308f41188b28902f205c4a84ef79682331411b8ca282c3058407c81d503252dee2fd84571ded27e668689f9004d230e5bd83410692230a5bdcb7b118935e62fd8d78a1570d244d250a980ea0fea853cf810bf6179c18d50a583ba1392851c49313f942866498fc5166518ae01d862a93f303f423249f793ee) (ReplayFast.packedGroup 6 0x2d5c19f8df8968f07e45af82a106aa2bc40f891f700c62d6c0168035033a02c40248da10c361a0c5a38b6123f2390c5b68b6f03860d845aa51f9881a2d9a8fbcb5b048208f45b78e4316c147d6235819d013e08bc28c852f16ce2dbc08883b50c921a847224dd5a3062bc40938dd4a3e71b0c34e51839e6a04ec0da8b589d1b363c5b04e4588e60ea2613c36116de2bc40588b65184e2d6c11e8b611c862dc46d78b669c87024c2978e8d1ed60a426d7c19d0552103c6d7847316da06fc5ab8f2300c236b26d7ceb31b5e018c6d9c01116be0eac28c8f6a984f0d845b7867583e2394a1b0caf101622d9404c836116e219d4613824116b62d8c0f88f69060e0bf428c853316ce17a41dc91f716da06fc5ab8df70c92350c35086192316012c22d80090dfe0e945b584071e49309e57880b1033a309c5ad802d1c0601245ab8613037e18fc5b6846b2305309e57880b116ca2d9c1dc91f700a22db430981bf0c7e37dc5ab467586c22dc457880b116ca0674050809f16c20db41218db30d1a1a0c75c8e45064e09bc61385b916be15dc1968b670cea2d5c8fb81bf16d90d8657880b116ca06748f991f516ae06fc5b685ff1b1e2d84058836d0486390c1b051f781620674049809f077211cc206862b05360a845b08b5f05060b8a8fad1f315e22d9c2078da781b201840ce8da6a3e70284049809915e201fc15182a9053a2d7c5b28b611f0607040de8b5916aa2d5c09791f316b600b41208e02a3e70d947a451698a360ee48b483a8a3e302d4705468583f22d7c0f88b5b003a0a8c5b886851a7647465b6847316cd1a161518b71052e2d8434291d0a3df47a48f6d1a716c947a614d82a923d147ae14b82a323d32d845b880cf082e387a111c3b90476147c11151e788da2d528f2c41916d9478e0d68e20a3c302e483b8ef70d7219228efc041061e17a470480e71a1a11728eec3750749476e6938b6aa3b30fcc2204fcd835a00dc0078dbf0d02199c0098226801f00340078fcca3af0ae436b8b5ca3ab0a541568b5d03d6089c3228fa49a9f06848ea468596ce14bc5b780a7012e024c04a8d4f15e203248e48b6b16c2171414b8271047e0b6434286b91ded353e5b3852f16de14640538097005a0ee4120804d171e184c30d8b691b8e353c3418b61052e09c478b82d90aee17141bd8b6b07e60f926a7c0cf16d6461c0658b59019e2dac053863f0d2e14640318b670dfe00546a7808905422d941888b55025e042a85dc0e52175353e01a8d4f0dba47565aa81a323a70c445b251c5819e47128e8c0cf16d6461c5b380cb16b2031c578812f0342018c01a80cf16d6029c1d9870b08e6456c5b686130c2e1b7471082a316ca39ec5b844838806120a738c1c50b1239c28e7d1a716b9473600a8017021a191411051cb8d3a1a7c6a18d87021a004c11051c9807a031c05251c7864e05e40b8511f83460a6c36e4e2180c60a846df41418282471c0a18b629b170a6414f8b611c422d7a0a0c141230e2dac6c58b6516ce103c88f82bd16e1471e0aa830316ca362c8e2cb6b230f10045b34d8b96b2047408c803f1b16025406780c916c22bc40aa836d060a2d7411b88f111ce123468b88e29b17046401f8127230e2bc40aa830516ba2d9c040808d07fa0edc2078b71014a0adc1588b5f16c207ac11b821f1b1601428e1c23323832d8c1828b5ca37f07c48c551bb860a2d52352c3af017207241ba803b07fe019401e8eab16c245248dd86a50d6636fc0d181a50342067c5b28b6d16aa2d5c77b83ff0b862dc469d8f190aee0f5424f819b1e8946f60e18124a3770ffc1ba8dbb074a14641e38572a2930a5414b8299053a2d7c5ae914916e146e61d2851f16dd46de5b0823d01760a742e18f6b05b209c45af51b5818a3ccc57883af047a00b48d751b383f207c4148511f881a447c5b651b1855e34aa8d7c0b5009946b605d85c508611a5605d86950d5e103c1d98430a3572d548d4c30516c5469e1808b629b6b00e431a8db50d4e005c1ea476180c61d828d2c0e31ea1468e1d68058a34334cc5b1519fa27e2da28cec239046e2dbc57886d723270f245b546d78a46103c05d85c323322bc45b18d3316b23bdc1d786b31b760e941d483750dae11a45b4919316d9466e291840f1b76199c1d280170065466605d82a7046e0ecc5e9513f87e644fa88fc401223e2daa8cbc30316c53a76001800f1d39465607390c4a32707240d0819f16aa44565ab819b2229464673d8b65035206b45ab8b5503be4452655cb6506222d5236bc011053a02ec200803b0c6a1ae436b47519ed62d7a36bc0bb07f3170c21842dd880200ec1d8919107f20b74121823915e22d8c5ae8d3306022d645b281a30dae3c5400887508daf46441fc82dd04862bc45b18d3316b208e45ae830116ca068c2e180bb053a0b6c137840100761a7c6dd86d71b7e32ac03185770f9e2d7a1fcc3f9048608e45788b6316ba34cc1808b5906da2d921fcd191053a170c05d83f8a3230ec42e180bb08021a1435c8430a31f2d8c0a2918d876e2bc28c5ce09004d35566aa8b62a31336648c3c14516c525961448e188a5314b4294434592620d141a589649b6f02c46db48a7946a229c079898ea30b42c477744a38892128a498c349069e0d0c498480d967620341a487f4a30704bc0885077834211b40884ef78802)))) (q (q (ReplayFast.packedGroup 6 0x132e20591f30995085610a8b709bf3148c5b342159baa2d9c5b191a916ba148c01c80e316ae018400c81a90c66361c1aa80e701ca00841848b43044e198c2f48b5f03ce46747db8b5b16c213cc10a8f489bab103c5b34d45867209b2042cb6b1e66033c0648b5916c22bc409783b922b900666a28b7116ce021400c808d01a601141788df90a3214bc29985af010e2dbc85c80e708b62d5426d8b6d1cd232b43248b690d4216247228b5f076237545b54df980320a546f4c021045d35161548b65234e0062042c019010a37e45b84c279a8a044a042c0d3010a105c20e841b16d62d9c5b68b69075e309c5aa84731cd235166a2911a984f006407180e7062e0c445b28fe5184d362e17880e306220ce22deccad16a9021600c8295004202141368b5f054247b2042c29500360064011802105e6021411780878a6643aa042c023064e0a54069804501ce116c075845716aa0fa45ab8b690b7a14645b3871d09b62db200cc29516ba0a9c5b880190b722d7414f8b5f054a2d9404283330046006c1798019054e2dc401080450b0e021c5b68d8b08ae3ab423c80ec9b1739c422d84da810f2d7414f8b5f054e2dc42c48b690aee0a945b2808506662d5c193808d01a6128464a86550d4e0f541ba8b66810b2d7402282a516ca0a7c7708b5e80332d741528b65052a01141b382a716e2106c5b48b6706ea10745b6801b1b162dac14f8b5f05322d841528b65011a021c04280d300460c9c179833316ae128464a864f0caa36ec35383d50aee2c5c5ad81e7003200b45788eab075e46e26c5c2a716e2011420b8d8a9bab47ac14f8b5c9b9b06c41818b64995706bc0d88caa9b5f06942414da785de40c481c4c2785422d7a006c1ad0c2e00dc04c8e2116be184c34b800d002a1b74152829b16ba2d8489c8af1184e3daa3a8c1ad006e02640978d8d1b4e184c30b86970c7e042c00a8b6708021bfc71085190ea1369e04c8ec89b1b06b40048005005a042c5ad86491ed21a84613c5190dfe2d9a5a3c405055236fa0a1cb6503622db45b281ad16aa06a45ab80e303462d64022814305fe049419b84cd02ed2c9e11b9110960b0ac48e448db85623732459c23907922dba430c0b10276012a3f0c579233d013e3368d9b0d42184c1d28009009d0a8e1518e388cff018c138867e8e4b3acc1d14411808a0a5414e91c916c10a2e6c38b42813302d405c8098808b2d9c145804516aa06d40e184e486c314642dd8b70808b0a2c5b58401008a2d74236836116b246840d981b715e22d5c5b280b50e490d861458b6b033a02e4098833f0c86196c89d834d03a50cfe0989076851736345b3836116ca06f45ab8061036e2d6405881c516da07045aa8f23051601145ae819d013e1034239820f15fa432c6a18b61053e18645af8dfd067e2d6a1b0c09f06c2460c2088b55036a2d64058819d06da074c2088b55036a2d6405881bb16ae01840e18b6d008a2d741528039033a195c8fc86dc8823460c0228b5d033a10446f4811116ae06fc8e84411808a2d7404f86471b0e104411b8360882301145ae819d013e14fc5828d8101662d6c5af8b61067f0a0c62d428b836e07045ac812f16a9076e100826c823302dc059809996b246845784045a35201145b3828b23422d6408c8b7116aa44e45b080b71b5e47b2022cb55008a06745789183013202c45938f551a861864028811f876e2d9a08ccb55008a027c08f811916ce0a2c578812f16b206cc0dc81b716ae3c8c5b68b6503b639a2145cb5503f746840988b58823f024c0fd811f1b3107ee0fd8af116aa0724097814f168d07ee0f881f916be07ec022809316b206cc0db8b57067e2d941968ea116be2d6c5b0828b04e222ca0edc6410c92369435081db03ca07c40fc8b5b16be093413782711a5a2d820edc22f0a3214bc5b38b6f081a0ee4722409996b206dc5b281b916da06cc5ab8045013204645b884110552369c0598e8c81332d640db8b6503662d5c02280a1013e02640fd81f916be0cfc19687e103b621841a688da964f11b45b3411fa34205440938b5516ce11b408f8d27164d047e18382fd0602011404f81bf023e07e47b58fb7023213e46138536823f06fc5ab8b6516be0cfc19684d511bd0116049811f16aa37548c48044823f047c57891830089470e32486a10751047e049811f184f024c69743619d2e2d8208fd1a116b22dbc89c8b611b32049c6938b6716d617148f04045833a027c57880451ec63dac5ad91f716be08f48e18b7100c60a8c5b08b5516c60c0474b8c2716d62d648c380b503663c8c6d6404586c22dbc2988045023e2d52721c2e316c1047e04c822b061e047c8c5404586c22dbc2978b7116ce103c578804516da07140dc8c2716b101165b3847316e214640ce81110c921a8472283ab008a004400a8dad1bf30aa48f6436195e2024c04f824305ce2d8208cc09f045e14bc5b78b670a3206741da836102322d5423681110c92350c3508619074e0ea40048401009e2dac6c6cd2715e10d8604f822f0a5e2dbc0498d8d1bf22db40e181b916aa2d646cc83609bf32d9c206846923ea1f940918b549b1b07040e28b5508fa2db423587e4968f2bc40ce81f116b600b48fb8b4716ca06dc0e081bd038a2d645aa8f2316da02c423580491b1a04325a3caf103e247dc0fc8b5f03f60d545a38b590366) (q (ReplayFast.packedGroup 6 0x6b48f64215862608545b3803316aa034c1138af1076637a428c83a90d3a350c7cb91ec86272d9c01991e6844f00e45ab80eb16ce008c00d8021045e43142958b6f22720b745b04215801e2db40428b6700662d5400d804516d63b0420a8b59014a06840648af1025e11b40078b6d00722d5c0198b550032034c317806516d2079e2578d22810b006c02280a70132029420a8b6a801f003c5ae8085057200cc5aa81af16ce11cc01c8b5701d603a400c80d303ce1a04031806516be2da41998da90b160c4c2f441e78042079a042c00f16ba0084042811916c20ab40f3cdb50a3208ba042cb65010a2d9c069803316aa39a4321800f16ba06bc239803916ae03a401b80190d0238845af82b302be2dc477785ff0fa902165b380d300662d5473486490d42190c0078b5d035e11cc01b8019010a1a047108db2810b00e45ab80eb02322d8415691570a3236d2007c08516c22d9c0f38b710a4608540198b55035e11cc00c80d31b6a003c340421596ce00cc5aa80d305562d7c10a8e6883cf02145b0803316aa06bc5b384730032034c15884cb0d02057e01c8b5700460084031806516be057c5b4408580662d540d78b6708e600640698119010a2bc48d08b59044e2dc40f3832d826218ba0f3c02100c601945af8b6903ce09b62c48a08844f04640198b55035e2d9c239801903db148c8ce804683cf00e45ab8b6700662d54069832706662d94734868b1d71021608c803316aa06bc5b3847300722d5c00c8023004208dc023852316e20214031806516be2da415b815f88361624136816f07d102160198b55003206bc5b3847301a63cd431740479d9e44d41d540398072011c5b8803316aa069c0308b670032034c00d80450562132c04280a52392032c0678af116b22dac09784011b5902160238b7100662d540d3806116ce00dc00c83fd0836107420b863516d22db45b586a106ea11cc1d783a280732d8401c8119010a2d746aa8b6700662d5400d804507fa10040528b6b01923ccc578870116b100e608c804716e202145ae803302ae43cc5aa81a716ce0064069804501460af415b8b6516be0cb401c8d5502be103424f8b6d0a4a136a023c04716c204640f34047808e2d9c0428b5d0a4600cc5aa82ab16be11b48ea41e7992a2d9a023cb67081e02145ae85230066055c5aa81a700c200dc00c80d30036011417880ed088636d431986351b5a1a043318d870d4211cc23a919d044e2db45b0801703ce07b471783a50cde2dac02383b1049136d65b3803316aa034c00d8045014e02640528b6b082a104c5b68cad16d1021601080851b6a04643ad8b609b6b055c6aa8b670066006c02283fd081e10345b88b6d0576029417880ed08b6115c6b34085810a026408c8b6b16c20ab474b4085810a2dbc2978b6716e232562078c949aab2d9c64ac03316aa01840d380d3003211b4340408582ae2d9c0198b55003601142a18c950576132c6aa83fd080202945b58f33010a03245ac861315e218fc6fb4d558066055c2a18c950576132c2998b55034e01845b380370032034c011801b008a023c6a18e691f4a2db4233841d09b6116c8624c95a1e62f3c29b85e301d91d861998b5e8cd304bc5ac41fb83f62d52332c04b000e089a329c2550099191611b8b2704ab001c10f41fb83f63cd4578424d84763a7433142158c8a2d0a01cc6530d1a19f4327866703d6093410f82cb1ca100ce5b3821500662dc415d8b5d00720adc5af809505622d846c082370cd100e610a803316e20aec5ae803901c62d5c15e8b65056e2d7c19681eb05622d8408c87610146018400c80d3004619943338da50c9a36fc12a815f080e15dc64a40338ec208540718b5700c200640198b61055a36d46aa8af116ce2d7401c840f0c5a02640588b6b09c62d626dac0e316ae08540198b61055e2d941558b5f065a0ab45ae81eb0ec2028c00c80d300463694326825502be15dc2bc8c95893e0fa45b44033a38200cc8ce8b668067375401c81190ec208540718b5700c2006431986831b0e00cc5b28c9515e246845ac872b0b82170c8c98b6e992b1d8401c80e316ae018400c8dbf16ce0edc8cd4033856a2d7c0f5803316cd1d8610a80a3012a038c5ab8019003601f40d5819f03522db45ac8b651a76468462e82b916e22bc45b08b5d046e2d9c353c3b717a519a68c48af0842b08542c3d19716c908568d48b5d0072038c5ab806101ca0064069802106aa06a410a84cb0cd219442c383fd083a106c31a8b6716da2da435384a1192a0dd41968dfd07a9161e3348651042a132c0718b5703520d548d48b5d00c2039c07280190042011471c85190a522d9c5b78e710ec22d7c6a285870aee16245b68b69081a12846da476183520064069802303d60cb43b0860f02be101c332849f16d236941f4857704a939c6022823904762d848e48af08b0f35142c385890bd212e423c84da9c7316ec10a4669842a132c0718b57035246a45ae803900c20064047918701ca08540718b570352018400c91a916ba00e4265808f003601141fe80a523f22db4334835500422dac71780c916c22bc411b8b67080e2da42dd85190c1e2d7c2c48d448997006c02280a70132029420b8b6a842b038c5ab91a916ba006c0228b71042a029c04c80a516d610542098b6716da2da42508469099537f62bb8d4516bd) (ReplayFast.packedGroup 6 0x147c2088b7123422d6401e8045099615ec5b0801b056211c45b580a516d210041d8841d06ea2db41d28d2918a115ee5ae841116e205145b7803d008a08e42bd80a5082e0cb45b5457b828a2dbc11c8b670a3e10445b891a116b20adc15e8b5f16ca183c6a5872a89972d9c0a28b6f08de2d7428f841116e246845ac803d008a120c5b085c504722dac20b80a5057a2d941b688ea890710447508b7088df10445b8814516de46845ac803d008a0aec7b590ad1ec6353c5af8b5b08de029402c8417075a2dac8d984830b8a390a241c41116e2105c5b5841d16da02640318b670076120c14b82df16c111be0318b67007605145b780a7018e03245b08b6b052e09c411f84010fa110460a28b6f0822146c5b342d984e20b62208d1db09961e3c5b3814516de0ec42df8099081e00ec8d08ef70d661ae46dd83a507520dd4234846d16d22db45aa846f0832104431a44cb96ce05145b782dd16c2031c1d885bf0132103c2cb80450a76387c77b86b31b760e941d4837508d247945b44475853210041d8851f235a1acc6dd86671cf905165b38eab16c245241e48b6b013246845ac814516aa102e20081a102620ebc236840b00222c7a205c131075e102a238c41b160911be5ac81a5033e44545b64145878e2d8c0a2805a881706842368724875746845ac840108362da435283af235a2dba196cb6716ba0a6401d809907fa1b5c5b8841b083a2da45b6806506ea0ebc1968dbf06df36ec23483a2865b06945ac91a108d22bc488d869f0d42361c30e865286572dc420d8b69083a2db41d7837500ca079401d809907fa08740f881f916b62d7c14b8271195619fc3198dbf0e72171433e8dbb1e2e0e8c1d2857b08e211bc2398e2316aa0cac8e94313808a387c184c0cb16b2033c145cb6b042b2d8c182830116aa1d445b2415f805a029c430804d16b208f40658b60823f00b414e811917a601345ae86130082371c022829d1e2e2f4c5af911d16b9007e10a80c915e2057c5b08b6f082e2d8c00f828b16ba08dc5ac811f07860dbc471428b812a14bc2dd421596de2d8c0af8b61042a34bc578801f16b2046409d811f00a2186432e83c30232105c0228759014a0af45b28227834600ca10ac417008a08545ae823711662bc200fc417008a46840668af1003e08dc5ae821585763e3200fc0cd0232105c00f828b16be184c6e3822716ba0aec10a428ba3422bc40078045023e014402681271e6a00b40928b5b06120bfc1e185151dd639fa113cd9b1b01007e8d08af1019a105c02282b7156238dc00f8b5516ce3cd423680511c4e446c5b48589227d085602280410a5e44747b185b716be2d6c2bb8f1682bf0ac474b411396ce2d542368f3516aa04645b0809916d60114021804f16ce0ee4040807d00fe044c5b68e2f082a01045ae8e710a3e47348e583a482273cd45aa8043009e2d9c1dc808100fa044c0428e450082147c5ae41138d3a350c088404f95e204645b08081001e011415882ad05562dc45ae8b5f0a3a08ec307866d0d422d9c1dc8c83009e119c09381251e69021602280a701322dac08c8b6111b62dc40528b67082602141ba8b68810b0ee478a4039834a3d6a019c36d03a5006e06788da80332d64578801b00323f1c5b0401b808a006c1588e2e8033010400c401b96b22bc45b0812f0102022c00d8b6506da37740e980050cb6185c5b383b710c1006e5ac8af10e02473a00cc70116b9003e022801b004600cc5aa8b6700722d5c00783fd081e1034203840116e22db45b48b6b095e0f8c26f8b59087a0aec1588b5d16c2349c3808af0801f00e45ab803316aa0064069801b008a003c5b683130226089c5b8815f083a02940428b6b1e6638ec0648b5916c22bc4097873e810b02141458b58810b089c5b8800f16da08545ae8b670032006c8d0909f075e2bc45b080850d3e1a846c3861d0c8902165b3821516ba0ebc00d822716e2003c5b6909f16c20cb48d08af1169214640198b55003200dc1898113010a057c7368045083a029488d919116d10cb61138b71042a2d740078b6d00360a2c5ac91a1213e2bc411b8b608517044c1138b7102be003c5b68085062600cc5aa801901a606841964227801e2db40898085062600e45ab8b6700662d5400c80d3003601141138b611c762dac1458b5903421c2c57891c9018e10646cc8b69024e0194317428b8226089c6958b60844f2d9c10a8b5d0a46003c5b68113010a0c4c0198b550032006c8ce804703422d648d08ec115e246645b54113862608545ae8b6700662d5400c822702260eac5b885231f9a2d9415782b516c22d7c8ce91d70c1e2dac33686a108163c92089c313042a2d745b3803316aa034c03e811916c20ac4155811316e22d7c323852305150eae189803316aa006406982bd056e2d945af81ad1c51089e189800f16da00e45ab803316aa006406984af16d2019411383ab16e20af45b281ad0d010eae113803916ae003c5b684af16d2127c189821516ba2d9c0198b550032148c7e68dab16ca15e415a8b5e844f0c4c0078b6d00662d54069807d02322d8415882ab02262dc45af86410d4600e45ab8b67093e12bc3938b68842b00cc5aa8b6708da08541568b61023200cc5aa82b916ca06b41598b5f00c600640698680842b003c5b6803316aa00640698085062608545b8815f0d02))) (q (q (ReplayFast.packedGroup 6 0x7ac5b441ed810a2dac027804d16ba0a640a28af1046e046402381ed003f147c00f8b7083d702145b5814515e201146d883b7010a2dac027804d16ba0a640a28af1046e04645e98b71003e0adc28f8b5f0c1e19b46cd86a10c260e9c0048b26813302145b5804f009a2d7414c814515e208dc08c8b55013214640f58b71003e08fc2068b6d09be00620f5c14515e2013c0268b5d053208dc08c86a68133013c0268b5d053205145788237023202645b88523081e1e3c3314099810a2dac027804d16ba0a640a28af1046e046400f851f0772368c5b48b4516be183c6cd86131e6a0142042c04f009a2d7414c814515e208dc08c804523320cb41d9840116e2181c28c808516be0adc052803f16aa026439a80351b7e382c3338254813306b40f58b64810b01345ae814515e2013c11b8299080204641d986070a3246645b8832d010a2d9415e809903d63a4c5aa41eb835e39ec5b64099809a2d740f5806308020514578804f053208dc08c80351b1102160268b5d03d6018c200814515e2013c14c8237023200d46c48401028a2bc41d9804f009a2d7414c82370232003c02281ad16aa087c3368d9b0c262c9c0288009024e04942338e9e809b013c08c814515e2021414a82bb05660ae45b88b5f16ca02645b58b6707660b74026822316dd047e0138389042d0266042804f028a2bc408f809904860f0c5b74099852a0acc5af82b916ca0eb408c814515e2026411e861300a22d8c1828f34847b018c08c814515e200d436e911f03622d6426f8b6c81330aec6ea8b70809b018c01a802d047a09c40f4804d0c26186c6e386831e2e379404c82d706b2167436e411f810a0acc5af82bb16e2013c08c814515e2047c5b782430b820b645ad86770aee1f8216cc11f16de010400781f11f3a07c4027814515e2090c04282b316be0aec5b88041001e2da42bc802706fe2d9c2ca83b911f1047e5b3808505660aec08f8b69227e0dec1f991130735047e04282b316be0aec5b885790146013c0a28af105b219d45ad83ab023d0b660a28af1047a088e33a8b5a810b01040278119028a2bc401a804504462dac6d88b6900ca2d9c042840706ea090c11e801f16b62d8c5b88f6306020c1414e851916ca2d540d68dbf1b760edc1d2408584462dac0208045010a38b45b64085828a2bc41db840700ca088c5b58041009e04640a28af1010a007c5b8829d1956182c7058519005a3d8c5ad4085809e05145788045014a105c5b8851b053a368c0428b6284470104027814515e201141118b6f04860efc0528b6705ba2dc420e841b16da2da465591ab08e6309c88d80050d4218740894223809e0514578804516ce100411185190a5e14c42958b71053a170c5b1869506020c142d685ab16ca0bf45aa85770bfe17a40d68b6d0c1a2da420c84ab1c19088e5b3804f057e051457880451ec62d6c016823d0226186c34191b7045e0cac7c64099852e0b62027c04f16c102166e681af16a9013e027913716b9013e0278b6f0132088c0428b6908230f0c8ec408596ce013c04c801f16e2103c042837507560e9434c8da505ce0b84155826f16be07ac15143ab828a4632189c3b70c0d02665b38b6b080205145788099044600d40228e1f16ba0c4c5af82e71d422d8c1578b7116ca050c71086670e450c4e02282df9f8e1a6a120ce210cce2d0a10ac21516b1088e05182e682270ecc8d74085810a2d747508df916e1021628c8045055a3e3464682de809f0514578804f0a320eac0428b5d06263da40898b5b005a2d9c28d83b916e2013420d841d0c262da45b6869722362d8c23991ba810b013c28f8b66809f3f1c0a28af1001e013c11d824116ba2d6c5b181f1060e16da027c2230a86013c29d804f0446150c0228e1f07fa2d9c5e7808516d6104c20a91ef16d22db40a28af100ca0ee41568cab0c1602c46958b58810b003c04c808516b607c42fc918a809f0514578804f16ba0c4c7b48b5b022602145b34113828a2bc48d48112810b051457883b9005a0ff45c7804d16d2184c20c869716da39148d5404f84462dc40a28af1008a0a9c04280a5009e2d9c207823e810b0a9c0a28af101460ff40428b67047f0ee43034085828a2bc46dc808484470514578804500360ac45b580a501320ff420d8b6716d2383c34f8d87047e0eac5c7802d16b63da41118b5c87570514578823b04822d747b48b5a847f011400d8b6b028a2bc420d8b6916ce383c350861d0d3e361c20e8b6d07fa0efc04c82b104462d7429a823f2352012c5aa8d2b0cd108fe0a28af1001e00140168b5b03e2462c18785bc844705141118af0828b08fc0a2848316c105168ed823f08de14645b3841116e205145b7803d008a10041d885c50af60aec052841b07562da4359837522fd08fe237841116e205145b7803d001e031c5b084cb16ba14d42c5823f16b62d8c0f885b785fa462a2c5c4cb16ba05145b780c716c203245b585c516ce0ec420091a116b2162c5aa91ad0d6e1a0c39591d28b17132c5ae814516de031c5b080c916d617145b383b10802029c2378519007646845ac803d001e06848d686b30d6e1abc6dd8683074a0ea4395801106ea2d9436e8b690d0a3e72265cb67028a162c5b7446f96ce05145b7846f16ba132c2c5c095012e031c0648e7116c211d45b544cb96ce05145b7846f16ba) (ReplayFast.packedGroup 6 0xf661a68886877f0d844d5415995b6056445743b987722b9c2d28aea8773166c2cf8ae287572ba4577859915d90e9e26b83df09b10e86554849710910e762cd8efd0d110dfe2c9858d056e16ea0a2c59f02890d9e1b3848d0fdd0d9e1b38491092e29ba1b3c8250912209a1b0c5fb089640cc1008e1086b3167c72a912b0a4d0cb61338202825f3164603812f16510cae73a86de86130b4c6624303879e3e3c2be42ff88960e6c1bf848105fe3e1a16ccd7b2162435a14fc4e70ba23dbc2c742539c8e164a068c2bd038a0d9c0cb816b083a136c0688e7b007e024419983550b2e3f243e985431d420a3c4968d130eee0d3c3ce40d19cf6146469d80a7057a07140cb836702d6107426d846703360ccc0b3832705da05e4564857709f23e1c2c9829f07d60f6c21e8f9d03ca08ac16c81050606049c0a580d105c209bc19d839d075a0c2419582530cf219ec333865d16862e2416e8b7286572e2c5cd8b9d15e62dd4189c4010e150c2638a806f0c3e18946e3865d04a62c5458182dd8342073a16ccd7902090a7e2fd899107c6436c7f4428b826e44ea141c135224509c617882ef1eed095606581e2849b166c83f4243818a3e0a120c4091e5908fe269847c847b09848bc833b1ff508ee31890cd066d05ce06e8172844b31dc62a817d1765088e06e81b302e508862c9829108363eb200fc01f151208842ae855315b908865448ae10a0a2a242a4421f84c20a4210ac6e10d0e176428441fb8aca2f441698de083db0bf411590b9231507860f084e483d707ac5e08139160d07ae099812d15f1057e2ef85e7063905162a284e90e0d050e224908082830f842c6411984ce3dda04cd161051a165c7ba408d84c2164a042c40303621b72027c2bd1d1d01361fb9020808f0374892404581723a5200fca7d18de2c3c54740198b6616ec20d8592801f0f6475b400d808e003c5ae91ed009a033c5b5800f16ba011400f8b55028a2bc40278b59025e00640468089014e36340248613001a3f82007c01f16aa0514578804f16b204bc02680a7010a2d6c0168019054a2d9414f8b5f008a003c7018b5703363d42042c01905322d8414f808316bd011600c814515e201145ae8299053e08cc5b08b5f16b6020e14182e0808b013c5ac8019028a2bc402291a716ca0a6c8f4828b16c1013e02680cb008f2d8400c829b16ca0a648e74019808e2d9c00f8b55009a0514200840f081a2dac7998b7100322db2023c04f16ba469c023404f803e05145788f35009e011c00f8b55009a02540228083010a069c5ab80990c26366c1b38d810ec10266026801f16aa06845ac8f33014e05147378af0810b02145b0804f003e2d5402680a7028a2bc401a86dd1b7e368457e86130cce001c028822107422d9a041c01f16aa0134053814515e2020c3354085809e007c5aa804d014e051457880cb16b20684335404f803e2d5402680a7012e02540a28af1006a08dc738823316c22dbc5ad80cf01962dac5ac812f0342013c36e8613010a00146d64085809a029c0a28ec915e1011e5b2804716ba0214007806316be07e40328b691f3e0132042c01f16aa06b402680a7028a2bc401a86dd1b7e195c3218085003e2d540d6804d014e05145788035001e01145b58f33019e2d645b08df706da3ad45ab91c71b6d021600f8b55035a05145788035009a029c36e86130122003c210808516c203445b182fd060e46fc5ad91b516cd0216026814515e2032c10a4047803e2d545b281ad009a029c0a28af1006a011c29f875f047608dc5ad8b6f16c2033c5b5804f0dba36b4309800500960ecc5b3404f80c62bfc5af404783f6007e026814515e2007c0658b59027646a45ae8085009e013400f80cb16b2029c0a28af1006a2d8c1818b6503460a9436e8063008e2d7a042c04d238a007a023d1a916ba0514578804704662d6c11d8b6f15fe007a023d1a916ba021408e804f1b36013400f80cb16b2033c5b580a7028a2bc401a80470e76360430b8b5f232e2d940d18225054a2d1c28c86dd16e242841ff858916d1013e026814515e2007c027830916b9013e309804d003e032c5ac80cf16d6021423380a7028a2bc4023823b04662dbc5ad8b63077a04ec57f8b5f053e2d9c200862b0606050a023c04d003e032c5ac80cf16d6029c0a28af1077a04ec028401f96ce2d848d48b5d053205145788237010a119c02386130d2e366c1d5804f003e088400b83a6809f021423380470c261a5c1d58b6123522d7414c814515e208dc6cd8b6b08020e8c00b821e808f05145788b6123522d740428467009a024400785fb008e2db423b83b702be2d6c0278d3f2315011e14c814515e208dc026840d008e06945ac8f33075e044c32280091d3e19b2023c04d014e05145788035008e007c5b583b31cda000c0894085a38202145b3800f008a049402681450132007c0f080d0813302145b08299028a2bc411b8b67001e01140928141009a029c8c78606810b161c0268b67001e01140928141024e025c04a91a916ba02142918360810b0134053814515e20a943af8b5b01962d640d180cf16d60ecc01a824d16de2bfc1208b5e809b01345b3404f85fe2d8a026c00f008a0134045809903d6119c0a08124809b01345ae808516d6007c0278299028a2bc411b81190625007e291801e83d7026401f81ed080e)) (q (ReplayFast.packedGroup 6 0x2ec219fc12d067d1f461c48f7701d64312298c393071204b42fc81090e56198c7bb90c519fa0c7407583ff1a76314c61a8d0308d60cfe250857a8573021c1d681a10a620ae47b58519067e1c3c32486430d42196c3e8828b02f2060c5d882871b951f4628c86a4867f2f9c200833e8d0311b48e142b985722cc46e483ad1a4e14c415c8f630a3202e40d081c90212021c01e86811b32049c0a883010fa2035438786490d420acc3e7c6a5196e33dc67e83ff18711a9620088248d0302f414742b99a4e14c414a82bb05720ab434080b9034200dc2058cb719ee3414031836d080a364c5a945319a4e0eb4680846d010e2fac5e486490d42446c68381c9021200f41598d571b32393c04a8bb51ec63af42fc826f0d4a3eec3e742b383e23e74178837b042e05442898393060e1c9439a85e92226116c81040879a4e021c1598805026214c4415814b19dd20ae07082f103e2366404a83171ec514c640280dd01a6021c15981a103e2042c321865b0a62314c89d847502f22ec405e8079104f0e4c10b453181a6068405c80dd05e207c420087ef1ed63014298433f904a1a746a1833e904b11b41d446818d02334a402c1f1007a047a159c1f1007a0acc40280db023d201660b8e8518411fbe07083179e36085a159c2b3062e30941808c20862f00f418b42b3807a0acc18bc0db061e0c5c8df42b3810e0db414d81a3016e349c0f8803d186630b4200803b18420acc10b8f63060e0bf42789099237d0ace04a82b31b320154606812700c63642340c40b19b9021e6ff8087029631b2043cdff18ea349c63c840103e200f46ab8d991c9e31a404a80a7172a3d8c02f811f01a60bc406d80dd01c2300c620808708da069c63e829d0d011f865408e328fab11b461347d197c62fac5f38bdb0536102a3c8c5ef1e751dde046841b0f65194e43d83490ca51d8624c848d10891d7e2d590ed0a951d66280825f0b1d1d463a881a7034206b461d47518ea2067c0d48bfc8ea32fd45f7474384c20a3a39dc48910551cde0208027045e116c78d4735883642b47d5845b010d1cae20d910a8e4b3dac2fc90b11f7636a41f38d8b02de1c8e22d80ec8e430184703470b88d614fa01cc3ff017200e472b450b89d2082c2854707807a457a380c0f903251b5e229847e8d4f26f424489b087bf0d444374243818a00f40ab824307be013c27084b50bc6163a352ccbd176a09d466e459588da326a1efc3df096e12e469d85e30b29090e062803d04860f7c25b84b91a76178c2c6454b805602c409a80488773018c14b8dbe87570ee41d5450b8a96142a34dc25f0a02080a34aced9072615ca348c0c500b11a2e85880270a023e1a342c5ef0aaa17f233fc56d1fc519ee691858c8cef106c1f1466f81de3baa336c12101d919ae8718f768cd342c42fd8d9d230917063348c650b8231ea334c5c50b7e31aa331c2f11eed194e1a8889681e7280444980f312ed0a9615282a11921191e2f084808c8b29441a489ca8c6b3ac478246318bc2179c0ed462b9b2e0d0c1a888928c4b26cc1a18a068c3f187c4b6834710fd187e1a883431121183e1a481c68a9328441a4899481f703ec0134475833e1522141c19f050508e611c84748c1b1034722440b8172102a208c4130821182e05c8ef68c0f018c8ac45d98042431a0adc1a902b508de11b8f58887f101c7ec41e1887e0782121c03d04850d1613783448b9702a48a045bd80522b7a2dbc2af1fb516b609691208b5705ec88c42238316088a2d2c1bb1afd167601e8d728b1704ec69045878bda2b2a247c5fb21350d9e1b3848e8afb0bbc81c457b8e6e409a2aec0bf0e85152605591808a7f069c8a94531845e0a546d6452b84ea4552291c37b07ee0e6a0dec1bd1e4d13662578d3c856f0adc2c4826a89af03f427d44cb8b2e2932253cf6b066d0d862788fc106c214da241c2ed0bd10d8615d836088df08b41b044378456080a1ecc5451daa13a47c4872c877f167c3768ed4838f276c0e389dc86d73ce42fe41c793b2120c0e34361883a16e20e3c1c709761ca41b0897506b6262a1b0c1c709761ca41aa8dd313160f6417681c709761e4419c833702d6059c4e18143149626dc22383be838f27644c5846f0e920d844ee89db0bda262c0e383710d221c6c26585fc838f07244c5834112ea0bb44ec89dd13b617b41b0898b068225d4272842109ae167c4e881c7100a17e424b8491135626dc225847a838f129c4ed898b069624a426c89c30f22071c1b58363086e26dc6b689ab09ca345c7cc44d9a0162ebc5c88ee512b209741c08d40886f27744ed8791097a1ca471a904886d727743c88339066e055c0b5825d138618144db85fb023a11fc69c84551d590d864c5836b0e92262c4ee835b12ea0d54176833902d6270c0b18167066e276c3c88361100a42940ee84d91356124c2448999136e10fc21b911d161113666b680ff136e066c25e8e19050a319a1b0c98b13ba0d6c4ba835505da0cdc4ed8791092e12444d58361136d129e4c589d911a60b4c4ee89db0bda2f441a0897505da159438f86110b9e108438c86c9207e13641aa85ff0672055c1a589290e9242a40b583cd094e270a26cc98b13b2234c16989db0aca27742f68bd10e3e18442e784210e421a4c1b881c909c9135e3018d610b95132e4ec84838aca234a237c2d311a5) (ReplayFast.packedGroup 6 0x1adc341834d05b504b609691ad0d66190c0858bf3178205fc5bc4159962e16da096cc0f01e632fa04ec1f1007a0f1c04380830bf21f8471983891eee084c13780d3045a0e4c40285330a32049c1d687d10e0202742e2870702a244e418087510ca610a4211812d02b6042c0ac8bbe82b7192432186a10cb6056c0e791dd18c505665fd8b77005e3592096c90f171a03cc5dd817b17e1027601e81f11c660e248588f77010602743f78150813b07c401e83c7010e38cc7bb8701072a020c1c490b10a0a0eb40a5830101da1c8c19c8457013903ce340810a813b14640af890f17061004489846d177603cc04e835706b604b40ac8bee813b0274453415f914a0d24444415b98c2312423a8b9e8103020c6938081178504de2ec84db214904a62008128825b02e421886b30d5e1bbc2b584890f9222ac3e381cb0db904a620283ff19fd042608485c082230f1c08890f2821317142df8c1908163352041c1f1007a020a04ec4891465020e10b81151eed02060f883c701de044404080830212049c693882717ee305461187511802027406b817b06da02dc8788287039a302c32c864d1d1104266938dcf1a66307a041cd2706220ae2040c3c701de044469383ad03e200f46ab8f69055a020c6e4819d0a32085c540826f0cc60e241c98f77100a0cf40698115185e2fdc6148c0b16fa101c0bf91dd0d3219343108e8918ae308c2db8c00801b042401e81f10222209c69383ad01aa003415682171502198c1c48805063a34cc3a88c730faa31da006c00d0a32044469383ad007a04a46998ba703e2049c040846d19c50206096808102fe312a096c53f22ce313a040c02f0c82192431086a1042609bc0348081015a0ea46674129824e30fc6398c711726319423680ad05363d7420382b318ed042601e81f10222003441381270a32349c1d681c90ea204dc0c98b8702b604240f6812d039a057c0948d0b10ca2eac6658641059641aa0f6c0d5075a07c41568dc9042e09bc1c48a811d7a20145d687d51765056e6938111170e072401e809d17ee30a45be8c230106035c01d80ab0566302c6b18407185d04de08881c903e2209c0ca8b00825b020405b8ccf08da470c5e4412981aa349c08881c90ea214641d6836d02be333c19f8725184e335a084c65b0c861c3a006c1111a4e0eb401e8e5b1aae366472785f9014e064c0068109013a04dc3a8812d0e1e04a45c386430cb607340ad87db02bf1a94236836d199d056e2fc8f6d1f9207b40af412d8ea2035461f8c7318ca2e4c638817f025a11b40ad8df50fb6309c62f83271eda114c63b8fbb1e8504de1d68111001a349c72d8d571c9e042404e80d51b32029c2fc803d061646fc07685e30a6e1c9409b8c3f18e631dc0d387d4826f068438781290c86196c5c381ce813b07c45fb8c1516fa30040cf8137013a0db461182b98602307a084c5f903e200f418791bf01ce0c5a006ce5b1c9e064c69381f1007a2f2c5ea800d02fa04245e1830517b904260cf8be5021203642368131184e1f6c5f48f6d08ae3e72088c3ad1a4e021c18382b917862f94236811103e200f410b85130fa104460f8822f219e42b404a8be117da36640d6851b081e049c8e18110860f07c401e82170a260e247bb80eb060e366404a90c51ec50c1e0f8803d042e3ddc07480eb0a260ae469383ad024e0c1c69987d11ed608bc85680a30e6a307c671846d22de1924350911b19d11a96611846d19e90c1e0a883070bd115e60f8821702a2144c3318f77060e3fda19fcc15199e337c5e4846d067d14d6528908b14c90ae60f8803d0af1021e69382b9010e14d4619457981c6047a29acd27060a33ba0cec2891b9102760bd802f1c960272043c1f1042e15e415d81f1215a14cc28c853522721f3c1d6808705721a94200803d07120e4c0ce86631eee2dec39b87d123be2f146188c1717f2477405d86990c4220945bf828721e12096017817f1e5d06761c4857903e242b429991390f9e0ae4352803d0cc63ddc8ca8f77071242b429985190576100401d83ad1862305c6068b7b0e6e1f4403291dd01760a5c5fc8dbb1b7e067461a841d09b515e689c87cf057207c401e87e11ed608bc04a8d99042e144c1ca91131eee2dec08a8c31182e30dc60685790b862bac566848915691f3e39287ce8e6b0dec39a47cf86f607c43f08f6b045e028c10b87358726444c1f2472586f600f40f88f9d21621cd41c98e328d4b30b41828ce487f310141fc433f881e470a15cc0871a4e0eb40f8803d05722fac680812d08da45bc10b864907120e4c350911b1a0e3e7433187250e6a2a048898c09045d0ae61d681f1007a0ae43ad8f6b045e433c856809501463664093821707120e4c8898f7707ca034c19f8d0519a632dc67b8405017614c60d68c38867f1f3c20080370c92190c350846d223632ec66c8cfb0176478a15cc3ad0a320cfc15c86490d421a9215cc7e10a660ae404381f1007a14c44128e5b024e085c415846d22dd20ae3e88bcc904b2f5c06a812d0f9f11b4087453188da3e9219fc7e10a6608b428c82b9010e0eb40f8803d18ea2f9c0628d33025a085c1c483930a621f446298805034e367c32486a119fa0ffc2c980d5025a00f419f846b0f9d201620d83e30cc61cda19fc0d5025a00f42c98cfd067e1f3e681841d159206e476687cf015e))))) (q (q (q (ReplayFast.packedGroup 6 0x27e221ec01d08791a0600e90b08ceb00747c84433803a10ca179c01d05e5198e00e8ee28c9300747f94647803a3e72318c01d1eed18ae00e8f828bb300747a545c1803a3c9a2dbc01d18b915e600e8ecc8ae3007476d456b803a34ea2b0c01d1d05029600e80a48abf007468b4027803a009a2aec01d1a1914de18e87b28a6714cc44a835112f914ce1a4834d10f114c62eb850689b71c6417b8710899701d414844ab8c22440c2e44459879e3bfa1fec0211425094e00e913102de0f74199825287ab0984817808c8777179c84a4357a1a2413219fc01d0102440401343398bd20c7600e8e46862f097403a837d003a436401383331f350c2e00e8b911dca09740404309a1c2066a183c02104ba438216dc0cb111d0ace06d8124844b42ec09241ed8bce191a04dc2d31d7d02461aa9082808310041d1403f8a9a089201ec49f02b900763ab801d03da085c01f809b0122010401e82e70ae22c6a112c5ef060d07b60f68753056607b401f82250f1a1a1438c87170de634441a5876506821d1c3bc833b05da071c7898fca807f1e042fc803f0ada3f0a01fc1ed0eae0c240f6910d008200f404d809105ce007410b87571636150c0f68fd103da0b6c2fc8041069200fc3c385f10bfa0dac38b85971a22150427c81c71e021e7201fc5f9008200fc7e48d150f390b6e0f6875303da0b6c184c2d31fa10b6e02085f9007e0d548b185e50a82165c2f382db1856150c11287990f261e1c2f8836a860f16641b543058842051217ec075052501f603e804a85b700fc87742b9834a073a159d10d03d908961a481ed8f7e1edc11287ab03da1d1a112c03f1e7e3f2425d87bb044a3d5c3d8422580821f4c7fc8543099507b601f803d0f76122424887a90e7a077407f814e836f13a42a28506835b179c0408267067905d61768ee882c317a419a914e82bf0ad4318415ba132118c6b9415989ee07c428b413787da1bf208fc8b9091a22da088c1111e2223d453f8569121904460888a8f0ac22452088c55911ea156c47e400d801a34c402c80c9026e02547b185330a5e07c42fc80a70d22016c01e821702b204240af8081010e431480082fd06160e3c3be815b02c204442468493154a047c47f41118222121c3528a0306b62afa0b0c83b1482121c51a415b8bf2021c17e815b077633920adc081218a17e40ac810920020ebc0ad846d13fa0d0c4ca415f807a07c4006805900b602547b185f9026e14cc064869102b20424041415b88020ebc2fc81590a32127c04090c506e60dec1d286991b76139435186b306c210c42bb83d5186217146094159861e047404391de82a328641a4899a826f003402c80951ec619d43f0412d895610644c84129866e05da08fc565061104461a08a0a821f103c1d441098bf612047e485e7013903ce1ff83ed0856376c036409da0ea43d2043c5e90103116c22c8026801b00346cc80951ec607c4043800d1b32025401e81f101023d8c2fc91bf16f617a422d8d271b32396c041408789e2085a041cd6709c90206178811e801b0f1c0438d27075a07c401e8127010600343ad8f6b045e433c856809f01460a542af87350a260e241c98f7716f642c406980811a6637fc18e811121e604a42ae8109013a16fc2e28bb7195e306466680af0a61027609480d30abe444c093813702ea127c04e80f300fa10c435986b11b761a8c0878c1d18360dd421f8f1507da2e02087c10f035a11b467040f3821603ca084c1f1219e3dac78740f38252307460d803b00ca1d3c1ba806518322ddc28d8dbc813b04a432086490d461ae48d68431015e2e845cc8ba30e4e2e7a040c1f1007a0f1c043800d1a4e42b43ad855f1eee0e248588513219e08bc0518b7b1ed60e4c39a8295013e020c04e80f301021c8c26d84e481031d440698127075a052c07c8c1f1602042c320864d19c611b46138225010103ce8168d27021203cc07c862a81e7349c084902d032a18aa04ec0dd0af1003604181f1007a38cc1c483931eee42c4109800d050e2c0407c809d0aba15e204ec0f9045a17e404e831d1a66065204ec30102a206dc743408198aa33e47448cb8801b07c401e83c71c663ddc06987e1045a0e241c98805216214cc2fc85190106049c69383ad013a04b4699814b06021f4407680810ea2115c00680f2825b04b404e81f1007a0f1c7198f7701a61f8411683890726201485885330bf2146404180531a4e0c7469d87d10e0e02040a8804f0b5e056466b8ccf195a336a096c09d03e200f469383c7010e014c2fc87e11c660e247bb90b1042608b41c98805072a14cc15f828f0fa22dec38387370102034c116851903e204b40ad8d4514120c0469d832719c633a4676871d1895056e2fc8faf047a02940b0815b02be064c1a8819d891226e2079cbe517d2101c079419394660d244d6415b8aca056c1a188c90912232a0adc8df09122372096c22d0bf204b47d780a502c239aa096c1f11a8a0c046718ce908da2a5204ec3c71c660e5401e81f1010e014c04185f90fc20e247bb90b10426034c1168393100a14cc28c8127075a02746998dff0fa20c740768d3b009e115c1fe85af02b20a3c5048327025a064c2e2815b1f7a29ca0adc15b03ba22b20adc48903ba22aa096c28f14120c9c137812d011201f40ad8193981e32fc6238cc10e3a330a0adc5c5235a) (q (ReplayFast.packedGroup 6 0x264e3238e788767326c1d98c9e803300642c7427999022e5c13c8c909317262c59683af1655262e1db83bd194d040e011810292e72a1c4b949899f7e2d024bacb19167d25ce7578a908b732b242dc84e492e3339c652851f19e50c7e867831e92bf2a0c54648fb8e0e1a047c346d98db217f2041c07b1df6020a428cac50922214241fc499091a20fa47cc0ff11f512e622688f906f612e24accf1d09f61c3a26bc4d72065175e17e8f79215207cc1bd86470d3205a47f744618a0e175c23049338e3214c63708531224d24c67ca8b2892531b8434449178b361c7c526861109763d9248ac34313cd244e7f3898492232444249848d134d24464ca84891325243e4fd848d13fd2436342857321c523fe2cd8f7091fb0f3c1f848fb83ba3c346ba8d6a91f311348648afa91ef183c51e48f586921e723ebc34d06961f5a417c34f1305208e417848d104523be0ac8d1c91d70d3c0e3485f8692217a474c34b06921f9a471c2cb12ad237e166893a85b70bf416d84ca91b70a447f8829291ab191c85448d38692370a468c351200923268078f2904122462463ce99130d21b61a6834b10d922de4c188b386a2226a187c5e1061d0fe605d83f8877f17cc1df452b815214aa264c4030991229605c88a48aab02e42aa431381620c4a457c56d20051f8e2b687e281c3118c07048ad855e34b20afc32f02bd0886110858e9157103c8b446ed8ab61bb2453c1ab22590e9e22983a6877f156c1df47d3816e447a022c1a5008913260d284c889171f4c24548a5880244ca2aac1a503a10ca62aa832891331f641a987e8902324e41a98898901f203c24484971021203e407849113fd210e24c848d10851f1e0a18a468f7f1efc1f280a11e061f1a450cdd309561c7a44fc5e91c12118c1cc483d8926126441e48978b36419244aca3d091228c2449d03720a11f3e3e790352055224616f8336911f26cc1a48a38911322244fa898c91130d047c947d18fa227bc442c343130d0ba614482e891070974101484588a613347af473b8e762a9424b884490f71224563486f93721244403485590aa28fa432c88506a222823bcc7791106227a42ac349137116e620b85b88f1b1e34232483592e626223f2c34313e105b60b687e5096e179c64247e582da12e208dc7e50bce046c642847c8a8f151c41f48339566125c42a47ef9b8a24ca0e0c1c5038211f21a2c931068a245c48c47e58bee38c23f1c5f71f811ec63df8ef481f703ec775456981b646f2156cf6b0559154e013870720e914f622b87d48a6b0e3c4194361810212ca15dc2ed1e25056629a815905760e542a942bb82b214d427885f90a8614f20ecc55d0f6105660ec886f03b214d42b4856502b2266c4d683610339056629a81d902b215a42b287e306c20aec7ef47e394e2125c414415982b207642b287e3033a26b23f1c1d90aca0564109cfdf09120d2451f41598a6a04742a18fe302b2438c08441d990f6076419282128d6f115c87c42bb8912125c3f2421383b220d429a838910ca1a042a185f90fb613c410986310e1e222484c80e703d61f8c24487e4842713c42a1878083b320d429a838910ca1a042a185f90fb6084c871866b0fde07645408fc107960aec35b47ef8bf21f6c3f790b28427219429a81598a8617e40ac8212906b20d4825488989e217e42a18159013903860708104910f2b4c46a4835869220d42b188ee90f7221c1a4887a910f23442a688d490f723bc2a688ea90f3379c770828c855b0ab4117486f8aca155452c89d28aa7154c47b88fb0aaa2a122a9c5690ac6154c48847e5908a15943f243618bf2150c7e0822b0c62209c1b08ea890cb14d427885430a2d20d64718565143120ce27887b690571f54080482789e62dea412d08512bd0ab6156828c900b3f2428b415982b23f023f0c0f921651f6e0068fc08fab17ec87c4663871a198a29ec38f0a7a08ac3db47938f26459454f47d38fa62a8424888348fa7125c24488408fa30d041a489708f9f0d2481547c9870e1a12253c2ed094e2c223e3cafb08321efa0eac45303a91efe2268af68f7711342f447b78aba1c3a242c36306ca0292187c5e7061e121226bc5e309ae11923d8c0fb08c91eae24b84930ff11ea624c8a7a8f3b1e743fe8491134d1e7624484970ffd0e861d08489092220f23c3c1c5014919161c380268a6b19142ab87870a691e66266901e8f27124424488328f1b0e1c07d478786923c2a3c0c22b21c9191632285651e160d244744779869a0d444c3472588aa1c9236bc4cd0dad1d9603a81968eb7165c7fc44ab8b3612aa2d8c5af0b6202920a7c1dd033606547ca85a5029d1d5e2ae846483c7025c05081e28ea705fc38a4309861206623a7c74f118d1d462488a6a8e9f083445b4747851a0a440d6c0c105cd007600e81ac82b700740ad473d803a2d4239bc01d1c91042600e8108810f00740434081803a020204ec01d01391a2e00e868a8e4f00746b940fb803a03ea334c01d0cd119ae00e866a85b3007416c44d7803a135a1d3c01d074d06f600e81bc8233007408c4271803a09c227dc01d09f51c9600e8af48e4700746d8471d803a462a00dc01d0035013e00e804e8e230074823470f803a4312383c01d1dbd1c0600e8eac8ddf007482b46b7803a43f2352c01d213d1a6600e90d88d2300747c24685803a) (ReplayFast.packedGroup 6 0x13d446344ff9eda140a251c4bd094513d643a886902b245dc3a4901d1151129e27c870e845308a4446448f8b2e279a245ced508d2052223fc7ab12990d4e490835310fd10de232913d0201107e27e843687b713fc1ed4361817236ba196c3c70fb50c463448fd715c90ab6046877707c508fe10590fe84530d3c1a8887283c7167c7b841e183c2155c41841e1917615944ad414f9c4a0e8a084c0a103c213c433f8109071e1a0411f81e304520ab407f814e855b02840f0810903c621d211fc5f909e20c9411f422185ce359c58941e389e20e3c3db8866838313c41c7822913fa14d2084c1c1014213c40f0867f021240942fc88db105621b4146807105ce3a8411685408213070405081e10cfe13c46af851702b20c44196822104b604241928105107a0ab40f18fab1dce165c2978a4d1a2612ec1aa90a68213047486e847d0bce04b44118108865b19fc3cc831192220d0c487848921450ab66af83091df201c47b08ee7091e16c20fcc4bb0b2e29344bd41c1814219fc0e041e1814207840fc8345064a17e427882ed047f42f4115853483f307e41a24229889a1c3a0fcc0a109e207840fc85f905da1eec43480ff0107077404141f99ada21a20f0c0a10cfe02841a281c18bf208a208ac64706c1042608e847d21ce2c22050c109072a0424050847f071e2432050c345022a056405081f8822b11fc0848eeb01fa0e3c2fd889e821302840ac84f503c2042408a81c1106e203c39d88170742166c7ee41c187121a042fd8203064a0c6c0e08878822b078408484f506d614f408a4109814211fc27a81e102120cb40ee8159047e1c1c3f083c5055a429211fc47f03c213d4050810902b20cb411f82ad8976161c2fe87171a222224156897a82130cb408441e183c20d12156ca4d1daa410c43d89d083c302840ac81e1055a20dc39d88170fe641841d042ad88fe0bb405085fb055a178c38381671ecd0ab623f81e116f6041482f84f5071217ec38080a105da0c945a68355066641141888159055a11f20f0c4f5014205640f081f8847f42941e1851683f3161c2fe82ed03f2408a0f0c11d047e129c1aa848503c20ab625d87292045080e20f82ac821316cc3cc811d2042201408e85fb07121a0428883c30902042420f8202865b0774076811585da18c4383841f110503b6176816701f2045468c80ec81e702bc079422985da3a6a0fcc7171a221c6437990191e261f3a050ced9136e11fc1148ed902b207e41968833014218c4413836b91ea205a050c3670142138433d432d89e62264413832d020a077c03d836b07121a44184436ba04a1e644aa41f988fe08a40ac833b03f2161c39d88170742122c3f682cf0b3e0daa0fcc2ed09e6209c0fc809c8cf713cc7c0837f8bce0272050cd5f020a0282196c4f3104e0414196837f07861e644ed84e486ff40944aa8ea51df2066a196c8330c620282114c47f09e6077433d86d71db208a41e383890fc2009c0fc8833068907e627982ed03f108a64888349107502866af84f30336065477c83991dce0dfc1be80a1083a42d20fcc32d03f208a23a3c34112fd1b5e0ee838f21a603fc0ec88330107020c0cd467b8bf6047436b874682df3bd43df816f020111fe454847f02b227ba0b7c16f097111fe23f89b71db118d631a8491091a20b231ac7a9109111fe23f858702b227ec4ee447f90d2056423f867b10da092c31a89ef93de374a33dc87510d20474436825d021111fe76c84f322ee209c23f41e383c6134c27284170cf527764f785fc88ff27742fd84cd08a611fa503cde7051927be38c87170de634443a488a910ea0aec43249dd93ea27723e5c7cb13de2c82191c22b0645280e1e38516913f1a04383889e8fab112c3ea88fb871e23ea3dfc7b11dea0dec3df4867886e14d2415c5f9204a0e641be90011b5228242a047b784ba1eda21bc2ef086d20a6225882b1dd513d62b984f4845308a400c48238a5e3b9a3a8c82309321d423c8c24b0f210cfe0b4833e90230d4443347d78fae125c40847618ec229dc24888289403134c05249ff84c208824fec25f0eb239e42d783e293f721a48bb8874934f17dc3804747847e269a20fcf6b04af08a43a342038bf6080c12b841f08ee439c191441f89ca107c2b8483384be286a31ac833092e18d242dc1dd033520ce41988570f22216a31ac83315721e4455e432d9db20cb44ee447f8c6a11fa41ec83d14ea125c416457b835e15ea4fcce97096242a24fac25f044127c62f482030ab927be3e58b2b04622cd24f3c4f90a81156e4828aab0ab62aea4eec6310ae526de1ca857290b310f41fd485390a621624aac9b70146269a089c02d0225050618e8141004d251e5218489146d22661d0880f102e1fcc39d848b1cba167c4aa48719132251c44c8870932713cc101899293b7134c4d349559ac2419242ec73b12a9214e429859f10b92766266847a93a327445578eba8b77025404b85ba93a32af45458ab890e30d3443849c39576166c55f486da2ea0a32408c86d102122661a990288faf1f5c44c49b784d200621edc3db0b2526ce1ed8e78935716cc4af8cf289f717dc27d85408e4b1c4c3928026934f3eac1bf499989f231fa4b9c2030e7a15021d9c3b31651257e4b9895e932b04cc603451da3e2382c0548ba68a37146c28e851f19cd146e64d851b1949))) (q (q (ReplayFast.packedGroup 6 0x329414e85c306c108ee6508c9d06ea02fc62c81a50182324c01d808b193e100c16d80a7047632441b783b88477327406080bd1652022c64f80950476044c143826b1ae2145485b4113965225440898c808477022c64f86130d2e08ec7074011817e31640d280c1192600ec0458c9f08060b6c05380110c26187430b86970d720ee41c6842b07f232441b983eb0e563292008c0bf18b206940608c930076022c64f840305b6029c008842b235a0fe41f58ca3194a0e0c64883b9081e36ec1c643838e562d142968382881f02fc62c80bd16520b6c0048860871b0b6c0458c9f0182324c1fc8ca5017a2ca437f823b8a3216ea008c0bf18b202f4594803b0116327c20182db014e1acc3578dbb047601141c687210022049c0978c430746119c567423b8182324c05e8b290116327c04b829d052e3294648858907ee0f94012837304da1bfc28c823a87fb05f4621439d846e16f21c6c0350d661abc30b80450006012a185cb29005200d4649805f0116327c20182db014e02541f680f30856360c13782750d5e25446488721010a3d1c621833319310b6e04582d7993e07de1d78c9a83972f64064c3211939030e1bd872b07ca0e6c64885770a2a3c5c640408b814e030c0648b97165200a416b808b019a012a045c0c91652033404540cf9ae23242066c3b71935022e30986971b8e072c65280c3172e033462c80cf0112022c0d281a3033e06846508c991886301c0688eb1234a0c9c6488f1f190207dc64d40cf8396329406480c3172e033462c80cf1926029c18582da864305e40be8c4301ba1d02185c6150c42185c5948035227e348c2c48c91077214ac402817d095e310a183cbc70ee609bc13a8c81056f0adc64842db993a326c3098697039632940648b29006a030c5cb805f019a31640678c93080e446c8a187d308d2146464c8e7b19410b5e0648b29019a04ec62c42ab80da01ac13a81791ea232420e5c0cf19260a740648b29006a030c5cb802900be033462c80a71936103c1db88610c26185430d86970fa61b743108683193206940cf81a11942310c60381f71902390413f81cb12a20b5a0fbc0e3019203340fb8155159e17ec18687f10e3907de07181f708ce11e423b83a306e61c9a0fbc0e3061a0c5438e8e0903ee34fc0ad84ad07f908e61598bd881671abc32b80b303a60b4c58541df80ea45ec210839c83b705ac0ba41d782b21ca20bbc6810641017602e8f0d0eca037411c805d1e1a1d9406e81df00ba3c343b280dd05fa075c1c6802704ba05da0ebc2fd055601743b28f0d01ba0b6c0eb816b13f2076a16dc05d1e1a1d9406e85df0bba0b6c3318393071a1c3c2b941779b1e05da16dc05d1e1a1d9406e81de8473132c0efc38d0d21075e1c686910b66009a02ec05d00ea138c50d8f7f04b615c202ec1dd00ba009401184e311a90176271807507f6075c20c841b07ae0e4c0ef805d060e008416d85150a2620b47bc85d71fde0cbc18b83250e1e19a437b895f04710c1e03a83fb03ae0f5c1cb86911a82041426583070331075e0ef81d71d9613840b4830b0d223a02441c1a30db9212619d884890f7434478444338866235243cc43321511c063808eea8d17112c3458ef08c0317d42cd860090e702c46ca486d895e44ba3c3c4150f0d219e0318e8a8b4f169c1e94863871a042242fc3cd0b2e3b9c0e3484989e6094c13087b3011a26cc37782f322e63ba47fe8d0f094d20f60ac907290772c8c1de83af16410c8e2f385df06451a461088026824b1a44092483580f601e4108833e8f7f217c431474f8bd234fc0748646884b02c40284299853208c4212466d81b6382439342078cda3ca44c38207127d1b3634486cb838e0d2410588ec86131efc3a7416d9dd21794046407387ba0c2464b816d0bc6137403946ab89d6346c18186cb0d9a1b8c35585070b7e406a2b3c56721f5207607f885a8fe311dc23c8d3e8fd302b41dc42cb903a1fa416982cb0fe120ce41982d3059a24e2419c953059628ca40ec2cd05962072418c80f1172239c1678906901f203c46f8a3e905b028c70b482b87060f8a411c3af166d203e16988e28473331c6528cf319ce08e467848059936103465047ed82b2344a3f3c5f90ada19fc19687e10cd51f9612e841e845f0e2411786308cd33dac8678336845f04843d58669045d1eae2fd87aa86b317cc1ac454f871e076222bc2f108ad078e2a781e28fbb13cc00c47db871a1a02088c2e10221020e1c890d301050446088857519151efe105820912351eee16982cb125508360e3820b04191ede2f382ef05e211943e48100841b071c10688bc8e5b1cb43ee820b0fcd1eae17890f686570cac0db468b82421a2a342c38b0d091ea652d834913a91e6686f8a348f1b29941a489de8e5b083483e470181fa1a2a375c5ed20191b5e17689588cdb141446445b18b62163a22bc4570cd90ab607f90d31ad60e1c2f184510aba0ab44fa45b58b6a009a245c6eb0e5a122a33dc55d0f19020e07f8d6d01050786785834f03c116ce12f84ca80e70fec2c6859300e61cf22c3c1670679159603a82db09960bf4786819704b6097c74b80dd05ce3e7c1fd45118fca20d2184c3dd21290ab61568309050e164c2c7841b1321140e43485970b3e443c43243d58b2e443a129c3dd011a0f542f1825289eb13d408488d30212) (ReplayFast.packedGroup 6 0xbcc13440c985b6172c30a8621005200442f085e7014e02545e3877300d609bc13a801d190205e46488c4303ea3984134817f05e60e3c69a8bd8805b049c1128994803b00442f285e10bce025413782750059000e0458c9f003a000a016c1611921000e00180110bc2179c0168480808f0c34603402d861a0042001c467002217942f085e705b6022c64f8097012a32640018b97005a316406285d91652324c14d80390352310c64d80470b96184c34b804122360dcc64e886d0e9e0fac089404782722f641768ea280732ca40148c9300be004416d80a71c1608dc4a881f51ca500b664c802d1652031c649829b00062e5c02f846700220b6c0458c9f19361a0401d8373029d00b60d18003172e017c233801105b6029c01a80290276218430986190c7e1b7432e82a508ea32d47aa8c4302f2301c19a8eb080070b6c0458c9f014e02f406080bf1652324c62c836d0346162c0168003016500b609d8e1b10c1004616d808b193e029c06c8b2900722e5c06080bf1926316409d801d005a00444308c990c320db40d19146803b100464d4011803a00e45cb80d9165202fc62c813b0116327c0608c9300220b6c053802d10c2381430e85c30b8a1ae46528ca3085639ec1f58f610a5100b600e846700722e5c05f8c5901b22ca4008808b193e00ac0168bd91902326c1898c0708f211dc336401d81b22ca401c8b97017e316409d808b193e0304649803500220b6c05380931936100400e8ca5053a170c1fc840b1c0a1abc6038003005600b43e986dd17b2320464c819f01b60c546218e090e4e12b4023401d8116327c64d840100722e5c06c8b29017e316409d80c11926004416d80c910c2109400182370166007464c40b3827600d40d187d3016503260458c9f1936100401c8b9701b22ca405f8c5902760304649801105b6029c30c861d0cba1ae48d68ca3003a089c64c401d812e024c6b38e67159214a472c84ad003900e609a8097002202540648c590bb2324c06c8b2905b6022c64f81810b962f1c30e826f04fe09d435c8c81192238046b8826b194a14542c48039030f0ffc64e4181826a025c0088095019231642ec80d91652022c64f8093024e265409c8bd90566036c23c84771c121c9c0898c9a826b025c0088095019231642ec8c9301b22ca416d808b193e0fac1f68c9d06f641a48a5886d188604d414081810e2904d606c8b29024e265409c8bd9026a036c18e41358126036c09240c981b22ca4014801105b6022c64f88610276185430c861d0c42197435c8475188603241f583ed030d032616d808b193e029c0498b1100d610ac5ec83ff019104b61908bd881b3326c05e8b9700be031462c80c7192600440458c9f014e04d41f583ed193a0dec0969069229621b424f8c4302fa067c0e585ab02ba2f6406980d90672301c23c813f2379072e200803b0caa194432586b9011e195c30582c903a104d60458c9f0802031462c80bd172e004416d8093114a1acc3588dbb0d4618845888bd9026a00241d1846708da301c09f82b2826b02f45cb80c518b22c445ec80a7012601ac09a817902fa127c0b9c1731885044e6498c81022637ac3b941af9886061e8a68c9c826b029c0498b1100d610fc0e540c388ce446a01cc2db0116327c0538ca3073a171479540118116327c650840305b6326c0088b970186316406280cb1652324c0148017193a0fb418580f30582360a00bc0c5165200a40658c930072022c64f840305b6029c00b842b1b061ac44a886210dfa09bc13a82b6802f032c64980c51652017c01d808b193e100c16d80a7012e024c1f582390b0a32441bd8fab052e0f942bb80170cf2369433e86170c5a3e8c2e581ab180e049c62180e30249005e13a829706f600ec1278f1703ca005c640864708b604d43f481ab035e310c0718c06826b36ec30b83a3073a119c2398ea7027a301a061c03900be00ec0458c9f08060b6c0538097034a04d41b080451b7e18b435780851b4a10ac59483eb07da031c64e8c930b8a328c1e380c2826b00e40458c9f08060b6c09a8b29018e324c14d8297193232440c386b30d6236ec3518621047632741ba83ed223609041e884731886127c60383330b4908ee05380950b1208e43b98c8103e609ac136826f06660ff4037423987d60dec395418785b6022c64f80a7085646b41f583ed19460e0c64e41358072022c64f840305b6029c01480850c461acc21583eb07da32741bd872b192209ec0c38068810b00a416d861710c100e601d808b193e100c16d80a7194a021464980cb018e31645948135193a0dd41f6842b00721acc35882ab0d46169a09acca5010a324c0638b290196316401d82db0116327c049823b06de314435986af0c2e0aac36885cb0b521324093812f026a119c11c436f810a324c0658c59034a031c594808b193e100c16d80a7012e16842d182ab0d661b5421584c707d6127c7d542ab85b6024c6dd8617021e18342e58467180e049c09a823884772ca40148c5900be022c64f82db008a184c430408580be00ec0458c9f08060b6c0538097057e0a742e183f906c21acc35886af18b2185c31086dd010a1c840628113035e32646218b290616301c01485cb193a038c155812707d62b3c18a8b2f1a7e191a008cc9b0076328416d808b193e030405f8c9318b2004464e80650476)) (q (ReplayFast.packedGroup 6 0x326a00ec003034e007426f8ca10e1619043269151093e12846918c9c803b007464f8b290006184c1de85ca803b000c70e4005803a001464f80d9000205e40018c9b075e1004051c03700aa301a01bc1a105ba11b40288656800b326c0238c0702f2000c06c83c500ae316416e86590c42196c3218657034200dc69280ff0002017c236810d000a3594035826f07d60e641bd8c9d0882101c05184170dba0b94652829d1925036605780ab193e31640ee8d24818f172c0548e90818b0a5405240bf87da2e5a059cb311925014634b863f0746005408640098172000c000807700f20fac1fb8c9d00ca0ffc21586b30d62185c351886100a2456c0048c8107a6375c1438f73192615ac0598c98817b02e400180290b96185430c86210cba01ac798847507d606ba053cca31652000c6dd86170b96012c0288b9700122a9c11a86ff1bb2146a049c00100b102162368085027e301a045c0030b96186430e865d0d72022c234846d1942301c09e8c5908ea229462183ed10da3272045c0030b961864330849a810b11a42368ca10ad2301a037c595180d011e09f8d24808b0edc8b585ca800f21042a388468007001c62c800309c6327a00ecdff18b1000e00181271c9e000c0038c5900de2f643e28044800700740018045932a2ca200ec00718b2007409e8bd900de000e0938002803b00740038c59236202145cb801d008a011c0bc8bd9005e1eac233800718b206d4093831905de328c64d83b11d8e191c64e40898562106c71b4085808a2f6409380010e9a01be09c8b28808f001c62c81b5024e0952022c00718b200745cb81270002011c3a6804500db2ca4014846708420dec64e8c9b076645c46a940478f5600745cb800718b2049c6518159008a00941bd8c9d1936354c08283ed07621f241c58a6c808b46c40bb401d972e001c62c8127000236645948029003a05e44ca83bd02722f6409e804508ce0dec64e8ec7193501160038c59003a00040938d99165204e45ec8995027a17ec23380db077a05e45cb802919363b1c64e868101c2326c23d87270672044c1f59068807309bc079401d8002049c6cc8b29132a04e46a88bd8802f02bc216806a802310142018ca50d4a3282003c127000204ec6cc8b2880073664000c001000e2e5a000c0031942004462c81a50116327c20182db014e017c00e842b0d621abc35a86210cba005c2aa81cf00d6049c0008029008a2ca46ab8c93058601ba00bc03917b2004462c8017012605e40be81728073022c64f80031942004462c840305b6029c0178183003a00c613b806a803b005c0458c9f012e0fac1f68fab193900460018ca10022025c04980950af2032c5cb8c9300622f6401c864f008e09bc13a801d1922310c0d581ff04d205fc06b8e64808f00e43118093012a025c2bc8b97018a2ca401480170116327c053813700da32741f58faa807300c45ec8093012a025c2bc8b97018a2ca416d86170272172a018c0c50196005c0018ca10022088c62181ab006207d401c8e53154d00e6008803103ea024c04a80970af22e5c02f80c5165200a40658c930116327c0018ca108060b6c2de851d0c2a0a6c14e82970c4232646528c9102be0cbc134858904de04dc64e40318126025404b8579172e017c0628b290052032c649808b193e000c650840305b6029c4a88c810b7a147413f8615053a0a5c3108ca5192204dc03682391939005e00180110bce127c25a801702f2004404980e905da05c200bc03118b2032c0628007172e000c650803901120c2c64d8017193900e6053808b193e0b6c0018ca10806001c5cb803118b2031459480cb1926021400884c5008e301c1868c99053600e2042c0290daa1b4c36186170c421ad42de8069059a10c2018c08b193e000c65084030022029c0d2803119320c346038047098a1a3c32f8131039d011e001846b194100c60018ca10116327c0038b97006215541b68c93018e445c5944031800632840d2808b193e017c20182db014e195c32f86d10d72131c21585ff07da329478c8c9d0b120a9436e802d8076326a003c08b000602fc2724003810a2ca405e8b97018e324c008802d18b2011c16d808b193e029c049800302f205f40728c43193a007459283ff01e60c9c19a8001000e1ce464840038006021459480bd172e00440168c59008e022c64f913b0cbe1ae406c803106f6326c64e83ed114903660458c9f000600b462c8011008e44ec32c8621010a2ca405e8b97018e324c0538d6500d60364064c3ed06f63272023c1a30342011c64c4031817a2e5c00885e10bce00c40178c8117b2037c2ce4003805a316400180110bca17840498127026208946034085805a31640458c9f010a301c0648c9a81cb060c09640c988da0c4a060c28318850216021802d0006004407291bd02aa004400180e505de0bb41868c99008603240168c590116327c7cf8c9d00ca0ffc0428179020e1ec46b340858346022c64f8d47227602cc32d8c93010a03045cb40c9805a000c00885e50bc2024c0938225025d00b600180110bca178404980c5165200b404b80950bb2324c0498579172e031459480110bc2179c16d808b193e172c3098dc701920fac1f68c9d06f621b48318c430aee036438a817f17b2037c013872703fe320478b8c9081b3004404a826f04fe09d46408c9103ea) (ReplayFast.packedGroup 6 0x324c23882b1193a00e41714017993e0004018800517b203546038059193610046e78c59075a00bc02b80c9002d0056033800119020054137827904fe22fc6494015993e02bc0028bd9005e01a43118dbb010a328c028803101aa301c00a8003000201646e783ad18b2326c6b28401074a068c0d2851b193215ac650408580a20004697405180a201ae594800307661c52018cc9f000a2f64017800300d60dec0fb80311652031c2e5871507d61854137863901ee117c0288219073214541e5406d84ea37bc648405184de019c0008051117e09e2018cc9f00d607dc0028bd9005e000c64d803107d601b407b86370c7a192c3628085194211a424d408586f600145ec886d2296418c621849f0b563ea462c81a904863262036cc9f00d60dec01883eb08be0e641e38ca300da16fc2e28ca519260ac4598406d993e326c20081f7015e00145ec802f000610c435980f50d6100c664f8c9b080207dc057800517b200bc018406b993e00145ec802f0006000464e83ed00da2ca48d1800517b200bc64f8c9d07da02bc03586290d720ffc215406d877a031a02bc401000a2f6401783af002e0fb464e83eb015e000c30586b50cba073c23a81a5188621b46504051965232040018c9312a2424a026c0051dd60004002805107ee0dec1cf87e300ae327c03c807b000601b46508403010a013453c847d194a444c3ac8df10c8e028408b8852810b3284233800517b2000c24f845303aa05a425a857b0d221c1c0c68c0714060554092406d80020fdc03d837b073e01e48a59063074e096c50d405780a20fdc1bd8d23227e0f0c77a839f1db2137441a4055800a2f640c180bc80a33bac77c404f800a2f640bf80d70c261854325862102ba00145ec817f000206ac0d48ca11932106431585b700d901160028bd902f601140238b288053000c15882bd192600a464c404786f60f1431d4045800a2f640cf828b193e348c64d849f076e0a0a014c0b71c55006e2098001005231640d98737052a006c0d88c99056a013c00280468037017c2098005000201140568c9300360b7c023c37b1a4644fc1f98ef522260e7a022c469081a00ec0048d488053017c206803b000a2f640018001034a02ac0c18d95039e0a5432d87230c8606ec6038473204d008e0028bd902fe00460028bd901ae103423488a70013127c6914007800a2f6400181c3037206fc6038c59188605ec16e4005800a000c0008c9b0076001c64f8e3f172e017c0048c9d080e00440118b290b9602a402286130c3211a4236865d1942301c20a84df0386316423a8c431e060294242829511063262011c0111936002464e8407000a001c64f8e3f172e000c1e2804700ae301c62c846d015600dc2a4817d1d4a11f426a81728023326c0038c9f076e0362004c007193e326c6938b29076e001c64f8d271652001471f8b971936000c2e586130c3218fc32e86610012117c08380db01ba301c621846d0a7d00260028003228a126c603846708d2036c09e8ca1187a022a003cc9b000a000c0008401075e001c35986af0c2e002464e916d172e172c59480551b32051c6038c5908da068402840079936001c01183af080210840028003010a2ca405a8029002210ac5cb8c9d07d6172c1cc839f0c320f2c32e86610a2a13d424e846708d211b46508c0710da04f4045cc4308ea3162042cc9b075e1004001800100aa36640a38c0718b211b420581a10172182c14a80510cae2d4c16480b280470ebc200800500020dec0818c9d00121acc0088b2900b2051c1c28c5900f202fc4524011816a00a405f842a80130ebc00280031b76185c88d846708d211b40428ca1180e2ca409e85cb18b200245cb400799360ebc20080050002022c011837b0716327403c8b97015e0fb4008842b16521acc0038dbb0185022e22f8c9b075e001400180010146001c59480b501161acc30b80a70b96456c5cb8c8100f214541c88574811702d41d78401005210ac5cb83eb0115001e22f8c9b075e10042108003010a152424d83c707220e5435f86c119461a5c35991ad22360ea46498c9d0a32146c003847114f2051c52a40a388c6117c64d83af0802000c233849b0d7e1b0434b86b3223632747c084cd083244bc7d683eb172e02bc215401180060ef42e5861d0d72186432e86150c4202a4002842b080610141ff8ca1194a327461e83071886324c23a801118b100a60028e3f193e000403c80b5077a0072002c005172e064462c818f1886067c0bc8029014603666938b288147326c00180b1039e196c32e8617014632041db915a814738644b2828709ba324c64888050c0d00a60028b97032231640c78c43033e01840bc8003193e02e40e7865b0cbe185c35c8c9b007610046ca802916520ecc212915b003a10c41638c8105d2324a014cc9f193610040028b97032231640018179017200041d780a2803b0fac1fb8187085500160bc80051652007462c8029193e0ef405ec0a90006172c05e86191942197415c40298052310c00e8c59000a2ca405481790006000464d83b70b96185430c86210cba073c88b81a31942326420a81bd0ac201b6648852b192500a600e80671fa500760028b29005205e400181dd0316310c00e8c0701b604f423390d501b2327c03683b3018e0fac1f68c9d07ce452c345810481b3000c6918c9d008a)))) (q (q (q (ReplayFast.packedGroup 6 0xebc0048c9d06ea36ec0098c9f002a010200ec01300162e5c0038c9f0172069425d8009193a00145ec80030002196c35981cf03a634dc0bc817b059201dc6218c93050a0a240718f45022a3ee4259401b852a000400d82e71925006e0028bd901aa001c0098c9f0172002464e840900060074217801b0d6500760028bd901aa001c0098c9f0172069400182c903a6196c00dcc9b0c86083a00bcc9b075a004c0058b97000e327c05c81a500123274001800106ea11a4020869d1b76197435980172275005623480068027001c0d2800517b2000c0098015180e008c68586431a86196c30c801b052a01fc0e68d27165200742a5401b800e00546038023000a2f6406a801b075a002464e8409034a0194001862f0e7e02c46498d311651008e2398c9a802b004c6938b290046310c0dd80b1006a002464e800708120694032800300020054062887280472ca4058800517b200d40098009193a001c20481a500ca000c250875f0b561944325808f0cae0a540e6801d858a3a5c649401b8026001c0d2800517b2036401588611b8232d2009c00517b205e40c18e3f172d001e0048c9d000e101c64d4007800e0b5c00380cd01b1001e00d8ca5002632640d18ca100123274032800517b2000400e8b29005602c443080230c320a9432e80070e7900760028bd91942006c652800100263264017802d003a0a9439e81bf188605ec0e18c07000600dc64d402f8172349c64f401d9942006c652841d002632640d18009193a01940028bd90006000436e8657003a05ec62181bf014a0ac40198c92803b068c0048c9d00ca000c6ca401b802632640d18009193a01940028bd90552006c5cb802f0156002c00e80d9004700d4011401d803a00a60668b28803b006c5cb800b19360ed41e48ca28037328400d81f70039008e38488608037004c64c82a91942326c01d801b003b137464f401b8346002464e80650006000405c8ad51b2a1ae400bc179003a01e2009c01701b20334058800517b200ac65081c50002005c20a85c11922218430a862100262e5c0c180690a5609bc64982af18b5004e30a86390c26371c0028bd90056071400084150b8232440048c9d0006386471f856b0f0e09bc0bc8ca51ee60a541518251002637b200bcca1001232740028bd90006000464f800b01722e5c2b58ca5002e2ca401583bd10c23814309861d0b86371c35c8c93003a01ec7a982e904de324464081e90545005e64f8001194215ac65281f71936002464e83750036328c1e38016803716fc00d8f14802f002c00b401b9b761acc30540179f2a2e5a005c00517b2060c0054011893e0fa2004c009172e00048b680231942326c2348805002200145ec801b1886035c0048b97000605e402683f7008e327c0fb8549114e0f1c24f8ca314f2146c29d90a5108100460118ca10036310c0048b97079a005c64f8c9b1c7e05e4008402380122e5c1fb801b00122e5c002800100f213840ca401b80122e5c00d8ca1083212bc7d6401b8036327c0048b97079a00145ec8003002e00f401c818d18b206941bd80b9039e196c32b865f0c861b0435c85ad180e06ec07183f703ee3144014802d004500a600080a500520f9201cc009172e0f3400d8039193d00f600d8c9f00122e5c0bc83cd0073005c1fb8b00802f2ca405a8016803700245cb83cd07ea1374650801b02f22c045948017016200c62718c588037006c2588009172e137401881651c7d00c60008009172e1c8c71f801b00122e5c26e8ca107ea104c1e6818d02d231640d2837b07ca00a459480b1002d00a62bb829521e2009c137825b03ca1d64648824f145600a200dc009172e104c7d64009800a2f640048c59030600c40058ca10036079c621401b801231640028bd90306002c06b819f008a1964691864d007900260028bd9000601245948c9b076e172c00d8c4302fe013c004800a803701241e6801b194212bc6918038809300140238039800a2f640c4800a80630f3400d800517b2060c023800a80372ca40548017993a00145ec8b29005600d40018017193e0ef4201804b1c0a184c30c86610036008e368869708063274001841b1936329423485bf021e14842cf8041093a16842fe84c306ee1c84254401b802e327c59483bd0806000c0028bd90056012c30e86b908560fac309863f0b5a301c01a80011f56127c77a801b014a0a543908c4301c6008c812864680472ca464f83bd000a2f64001802b0096184c36886970806381464d83cb08d2150c02083a9098a130c1bc81b106b1006e0028bd9036a06ec0608c58802f0fcc0028bd9165200ac00180170092184c31f86d10b5a301c5948d23093e12ec0028bd90056000c00084111946326c40284691156131465281b11c9a326200bc00108222a9c11a82e919362e5c00d8023188500560028bd90056000c2098c9d19360edc234916b0095002e0018015002e2ca40058c9300622a9c3e6826f00d900c60058c93002e2ca400a80030a2a0ecc38a826f04ea033a005c0170766005c035826f165200540028bd90062035c62180d5180e002c0698c9f015e00bc0018001018e172c1f583ed0c2e32741bd864710da07cc6508c910806015462c8089115a329464c81b110cd005e0028bd90062035460380d7188606ec64f802f000234bc6518059075a005c2df85c5194a) (ReplayFast.packedGroup 6 0x374c38f87d70956217204bc5ed02b2374c38f8611012e34743c94097902e017439d88970fe5024e1c88397011218d480e883e811f20dc42183910111022e48b8dd2811320542488548810b155c3d4407f859a0b4c4a1407d89e6163c3ee85bb10f500be0b5802e80f7294c4e6407982b217f203bc2d3107901be1a888c4803b01cc00e406d89fa1e02035c01713bd003e2d7800e80d313f44b94059872e070202bc4550901015615e85b880a70d24468405189e2438c176872480530bb4014823c809f05646e9404d89de2ef2025c267083d01262428890808f0b4c2b340458b3e153481f4043864a0c7a004c81f001101061cb8108807300e4004403d85da050c425403b869e002201cc3431025002640480390016200401d8009100d00ee01d800b100100ee01d847f101100ee3ef88070fee0b4c4058809007a41c201cc3eb1012002c40080390075004e2748545036e1b84245400b80160104405400b9016002c009880c808320242f68022802720243fb80130c12200a009c2611012458440385970aae004a004c009072a1fe201ec5970b3e200c45783950ffe12243fe4009807a1c7c3088008807b158c6e9880a80131fec21385630b9e00243fb403b872e11fa01cc3930ff500de4b3896b090e25b201ac263177100ce18d8b09064900c60b5859b049a423c12583cd005f0eec19e402b84b210ca00dc6950211005e4448017003600ac0e384f3128a02343bb88491f5500b61c981088057005c4e2801b128a278417681591ba6050c4dc87171a221c643798f131cc6274c02e84f10e2640443488108802f398c4448017135a3cf40ce402989e60234108917907c2009a00ec05d05da35647f6401b802e26b40ce89cb0036274c43b89cb1e16006c4e984e91f15006e00b89ad0036125c403401b8bee006c4e2845313b1006e785898d002e26b47a690dd0976179c4f08dd30e5235dc1ad8976802f005c00e89cb0036425c43788b51cc6020c15680228037442400d801d139627842f680231332201c24c87b702a1008e47781c6803b006c00b810909e2007477585f7071e056a00dc0170036042400e8395071e266c24c880701f608444a2401d872a22d200dc9d30c12272a00bc0171cc60e2c38083911169005e4f081590bda071c1cb8d1d1395005602e894480272024689835506b644143fa400b91d21fda004c2d30fbd001e2f786d90a4d000e170821b128a001c004834f0016321c19282e10436001c4a28009125a000c492834f001604441d68c8b1ba2049c2878f41161a10ec37383c70be210143398c89163a224c1d480b5048a1a7c35082a71b0e1874332400b859e0b344624009925a001c449821b05c200240058325190e20cc24b82ca8017001c4a28925125a002c1a48e131291002e004892d0006251449280071126374448c8927123e1eec244892f1242378c81f811d043a165c0f74009843624b44a28925000e224c004800b12321eec00b811080170d244358d6d0dd63d02004c2e1064a321c16982cb123212442ea866f101d001e4a28207000e0b4c4494007928a24944968003001610844968003128a249400980151126082400388c11ba640fc839859f0e3e165c10687cf0ce213e47fc821d048e010c00483cb077a0c22004c207124a2514001892d04360b840048574802b0d241034013840e0d244498015125a24940098925041224b4244891f002f020c4344015925a2494246830880271244396400991620b4c004800b921617b4460400991620b4c2fc80091182010c6e9903f20e61c7c2cb820d0ce213e480b8246801322c416987630ece0024192872d12a22ccc2488497045604cc003891f181e048432240098bf20b4c28c83ad024e23046e9903f20e61c6438f8597080a168c10686e10ce213e4283854109da087412380b522b6184c34b86dd074a0d7465f83011991001e46582091241000e0f0892c8003001c3f18001002600540ac87a90a3e000c0058ba5000e00143f1801502b200043d4851f167a005400380010fc605643d4851f075a002465840158026001c0008005075a2d040058003175200246594013800a001c3d5866b1c320f2a001c0070fc6000c0f9822e8017001c3d5866b000e00141708aa68013397c2de4007800e13c400181f116f618c2003c00303e208ba002c005000714f4001400587120e4c002853d0c621a4402981f5000e00345848f4d06aa12ec0eb9022800f01ec0048007033621c2004c14d05b1001e0a582d8800b366429e8325072a041431881f303ca025c72d8d571c9e00343f185bb0e6a00143d4815918da2f7c5d48b39196632a46624005800244a44b840038a2e13dc318400180060004018400385ae000462c8c9f000e000c05a80128007002464e800b1936446c350861d00023164003800517b2000c86080139b9e2ca2005cc9b08d2328400084e118b1001e64d8c0708da002464e8c9b180e002c88d83ad0126001a005c00517b2000c34e8d4322dd001e6038c9b001232740028bd900062ca4015806f0052446c34e86a11a86187403e90268003000c0008007034a004c64f800b01722e5c00b83eb00f205e40e780150cb5005e009800b172e005c00d80351261006e0038013193e02e40048c9d08120694032800517b2000c00d81851b29006e00d8c07003a00560098c9f1936)) (q (ReplayFast.packedGroup 6 0x21a400e834480bf233403b81c7068244144b7403987262442005c00b02b2374c03c85f1137a0d24375400b82b201e42f78dd3001600cc412800b02b2374c01987ef09ae08a2005c0790bde05646e9800b14ba0d2405c400b82b2374c005805f2112124c7e2400b82b2374c05f84970016115486e8962801705646e980bf092e02f40058039104201e42f586b7004e107c12e8341016500e603c85eb023a3d340f6852509aa009c115869b0071002e10281591ba621144e480bf092e02f403c85d30ba2030405a85090dbe1b1c005853d1e9a12ec4bd84a502ae01a205ac0c1040a05646e98fcf02b202fc24b80bd1ba617544bd88a9069203bc410885b1e9a02d408d80711401030606081591ba6273a060c0bd005a14f41c48690817f05646e989b102b2374c7d340bd82b2374c81140b982b2413a05bc68d001902d61768363045a2c22059ca050163125c406404f809e3522057c04f1af9020e0278cd0801b013c3194009801a17e427881590cfe0cb41c486811e360024348892c801b19fc2b68ce5075a146405880b3082e020c1c98c1119d6450c34e8d43071213c4872800d168201b42fc8631015e1c3a059c4f10ada439400683ca810715b40418ed8816315b4540400981ce42640f58153001102be06980e701d642646108c4d17be069c095810a810715b427890e5001a2d040368393075a17e47d7838904e21c3c318808701ce03ac84c83e3010630846268bdf216e37c4095826f0ea62ea2056d1610f5102a67ea89be814f3e840e3407394922712032ca2d146e0efc517406382ce115a030c5510e05017e84e899e809f02cc02f8719009d017e02f80b3009f02b402780a680bf02c405780b900be1c5c688806304c202cc019878900d61e7c2f880b706aa441202fc0a900be01cc36480ad00c202d40318253015d018603280610d923b4403187c30f060d0c1a887a303b61d2a039c0ad017a02b41a5876f0ece019403086c91da21dd4031834306a21da40398744817b0d2c3b8405f8d52017a054c0ad06921e12031c0630c1e02b2031c0ad0152018c05340b9869202b2058c0b1015902d61a480b480bf019402f83f0816b018403280b4816f180c72a859722c21e3a03ec261109201f205ac7851da21e2a056c77f015a1db2031c0b300ca018c6fd804e815b1ee4059806500c602dc38c87170de634443e085810f6a02b488283550fda395405a40b78166013c3e040b587aa1e3a059c79b06921ef2058c34b0eda1d9a057cb4f0efe0d043bd40ad8f420d0c3bf40ab863a0232054c7b906921e52053c3490f3d028e228844d089e022401340a18686260204bc3491341024e0448216811f20ec4c582310466208c3e5408b9be60a4a044c0250a02097c0414069804e0bcc64740338bf600cc2258d3f0faa085a019d10900d220a41c3844b1dd603f42fd802703fa02242fd909100d220a422583871dd603f401380890bf6048c10085fb0066281c19e818f052101a6775808b011e024c2fd844b01123e1c03487d503fa13fa049c0891f0e022c1929106811f022c2fd805681171f5404485fb08960484704839b004e0804265853d0201022617782f1011e009c1c391091f620e2c47d80690bf6112c23d843705fe134c038844112ea02242ba808a811f0bbc178802700d20bb40478e7311b5023e17888fa81172d2c5e7846f061d022600f856f135501a603482f105de191c03485e505e23bac17685fb089616342c9825b21ba3e042408101083a048c26686748107163c33b859280d314f42fd844b0671010e09082f1004217ec0218b8480ab1f6c289809c807b15b429e806d0c6100e62fb80691e3213ea01ac0390112056401e85f1091a17f438c86e10d92020c04588a912f607746b580ff21a635bc176816301da110c227803b1e1a0e6c0ab81d904ba00d4094855f00aa429425d84a51b4e0c4456c408390d2020c836408b811200e404580410422153a045c0390112023c6b590d30bce05642f885fd0116071c1a487c71bbd022e0ac85f10bfa23bc04587d102862b5a047c08f0ef100f604985ed11ee00f4477888e807b00e404488f7009e1c7c308815900820e5c42a808b0b3600f43298f71042219ec2a44093a15e290a047c74902b222a44508e6281130224047809306a20d2444d40938112023c43f834d1305023e244887d011300e40ac8089038e1a9c0458016811300e40ac808f0112084a047c349112902260458349128d00f61a9834f07bd00ee228844f0d22010201cc08f06d6056401c8397072a022431a87610ea2374c79b88fe807300ec4288039009e223c3e88491007900ee01d808f838e0d2440d8491147900ee275803902b2407404789bd069200ea047c4910be2002c42685fd1a3e112426d403b90421244521403980720e84049815910ba374c38b8d110bda41cc7808369102d00e6049808f1dea12e406e80390112126431a85ed11de20fc020838f0d2200ec3f540399dea023c25c80dd02020e5404b808f097205ac31284910071025e1c38ef5011e12e406e844d01260564344868112b21b6c38f905a8127023c41b884301120e5404b809310ae124456840979586124442740939dea12e406e8387089a05646e9868112b21c64370816f02d6071c1a18fd71419023e047815901260d9c1d0809707261e4a04bc09702b2) (ReplayFast.packedGroup 6 0x31c761856480bf002c38c86e100be071a00bc01700161c7c30887190dc20564063826105da2ee47ff833d04a60f6c68784a70032139c2848205051a0afc75f85031151031e2828002815708147a04057800600cc08e85fb00ae0e7a053c167015500e60c983950072031c2a7832500b615cc05380ba818f0bb4108825d0406411201cc2ed00723c6a05cc349015101fe03f8960805f092c01740a9930622cc52080a9018e02ec4c180b910320d3c49d80750926216c07f803a8153287c5218a41018e035405c881901fe035c38c86e10176036451c9009015228f206cca41018e035c38f86110176002451f81e300f1035e0058a40818f290406387190015031e52080b9103222dc06a8391018e28e40ac89830dc20d3c344893b055a28f206aca41018e28e40ac89830076290c4998dd2818f290c473882f127603064c18a4106860d444f5889b067628fc51e8329001201e205cc127102e030405c8a388183260c45b834313d6002403c898300161c5c68887190de60d3c49d833b018228f205cc0b91305030615d8a42817329040608159147a002c38c86e101723b12060ca3f148222dc1a7893b018e178c051844d00ea1a1404580c10441031e45b834f1276119407780fd0baa0d0c18e820513d6076c4ff40b98416239a05ac5e306fd02a66b5881d03ba23e42f185231c3206542c9875709ca099c31340a793120ed41e08b3c8133166c0e34089817a087a039c00b0e321b8402fc1590d11001e00380a7139201cc49e8099138e031c02e81090422002c38b8d110e3e184438c86f302b217b483990431e0241641aa805f068602a4044807705da3c4c34c80b9121102a614d81b10f5a0d7c346800c80bf271c49e805f1309026604c89c7000e002c38c86e102b2071c34489be813329244e389c90bda001c005871b06920d0c5228a4713da166c17680b4800f001c05480c7127a0cec489808986820d244b740078a0a000c06a80d70112001c4e440898a0a02242ba80c70a0a271c0ac88f9064a016c5a08fbf0175022606a80c7040a159406b808913921f24003c9c7000e0814005871f0c221c640ac80d9041626144e08099068209844b740d9919a14c448040d7910e082c4e240d5938e034e00587190dc205642874093817a024c10f40cf843a1d6a056c5970b3e02b2066c427017503263ae8261043e2ee40d640c7818e0d4452f40c7913a2202062c1df04e502162a280848187270c55b40c184b6434414740bf867601f205dc99d00161c5c68887190dc241b485f8533017626743be82610676265c88280bd06aa087c14f820502b2142205ec071220a0bb42428ee90eee059c18e40bb933a02ec00587190dc20564344903b038d02ee05d899d038e0544861899f00ee25f205dc997126a14cc4ce800b0e2e34441a48a1702a201748618109042228743be85ed1e020ca41768355142a1a6405cd011001102de2cd80b58dea1cbc41c40b3a00e071a037c34d00dd02866f7801a813b41ec00b4037806e0d2448a4087800a0f2a041c7171a221c64379886511523c4c3a4407994760d244da4059869200ea020c02d09e20bb404e8008807726045198a3500161c7c30881590f4e0d0c73b8a37007640fc2e387ed149a0a6c05d84030362019201dd013007628bc51985970b36010201dd015146601e42cc8a3100b200ec516407980f228d2006c0bb0806003203cca3714661e9c00587ed0e3e0d543088e77064e0bb403c89391dae0cdc3c88a3080f33d5c0d88045207a0a6c168840300cb02dc1af4059946e28cc282851900f2016403288e480f328cc2f9859f1e9e1bb447240599466167c2a2805900f2171a02cca330b3e151402c85c900f31c1437089810a16239202cc40303621e9c14d80bb001a1a34050835e800f167c2a284e90016001c7ab80451ba21fb438f82990dca18443338149207a100405d80828083443c518403b9cee0cec43e40398aba00b610887e480530b4c5144009805a0bb401484f10bf200d401c8009129609843bb808d109231144154009807200b427885f905da17a4014803b023e00a401c802d09e217e417685e90076002402c8041040a002c38f86110ce2056449a8035091a20c41248245077a087424785cc80b30544246895680730d3c004402d801200b40148349068639dc4f5848713c900b61a28079008100a61ca802909e200b42b680090bf20d141768f1b1af62b0422e80391ab605ac4354039a16e04646224029806a00b41ca803900120d0c1c9802913d212244f5403986920026004839500120e5c01c834b130612344be4039807226f4246899e8073021c01c8059038d021e490848d1235016602c80088073002400b804100161c7c3088159007201e610885348073247447f891a806f1d1c4b44009801215b44884009922200dc1aa84f10bf2056400483010a72165c68986a6806f00dc8118037007221a47f683448073005c00587171a221c6436489230072414a01bc00b0e3200dc35380170e2e34443648079122213c42b683890cd61c3c0758fb50f3a187c0ee87e680f300e424489a8807312f4820860110be342201bc4f1007217e403c8109042213c42fc800b0e3e18440ac808705e21a041c480370212084400b8875016605040fc833e8167071c4bd877d068223fc4bf407985da1c440128086803b))) (q (q (ReplayFast.packedGroup 6 0x6400587171a22005c002800d00ba0424108800100060024011801b0a2225ec7ab804509760b4c19f908d016a003a00dc0030162000c00587190d0e003400b800500ba0424102800114360a1c108802310b603bc07c82fb091225ec1a482eb0aa6030200cc0031111005e00b80030fa100161a28003801a00240008005000609840448bb91a9a0c7400c400380060016006800900020cec00280a10fba444c15e86ee801b0004006802a801f3b5425d8f80801b21a4004807d10e9002600482ed0039002600480030012000400d800f0019006e00084f90bf200742f48777011a006c4c8401d802e00243e8401b811a0984622400f89f2025404f825b0b61003600780170fa21de4887910504c202f42b880d100be1392004c00109f2002401e800d003631fc83a83988037002401e85e705da437400ac0bb09322032006c001001200544138023001a007400d88630fb6129c01389930fb61a6c132803d017613e46d3858900520474091805b087a21641ab808e80530c8c873847c803b145400aced900da0152006c52f045616d2002cd7b10c5000600280150002003402e88a8802b00040068005002a01044bd4015802a000400587190de63ecc507801d0f4a275a00ecf7b20aa22a44bd83cd005d005600680070002008c00587190de60054004801d005201ac0e3906713ad00a6003800b0e321bcc1a48a6714ba419c531401d95322a7454b8029007d00560068109000a084400088a9000200344bd82ed0082154c02180f900c500168118001800a00044344005800221d4006800102b2374c1768041010500060068023002a007400080bb000a22242498038800b05640028dd30e3e184403b832911fe28844bf8041122900160ac8dd30e3e18440e383430692288c0f18a57008227ca000c01d001a00540848035042214540008271000a0c940ee87e10aa500760068023128a007401b905d0b2e011c4578008808f45f482e834b114500de00e8015128a00340848205004600dc2f6894300fe07ec022821d12ba1f8c0044037803a251400681591ba61c7c308802300ee0ca482c8421128200242b68086803b00544a281591ba61c7c3088023017600dc00e807711fe24da00ec0bb02b2374c38f86110046253c0238942802b008c00a801d006f45f4475401d802a003402e801d004605646e987171a2200dc8219018806f00dc00384c1097e385403b883d0ed6246416a82c70686019201bc1591ba61c5c68885ed1e02385200ac0150019007600e800d802e273c011800d002e027403b860e801b17b400587171a221c7c308801702b2008c52787af14a220f482c8f0120860b1c0d8800d0d1a0d7c1a08017110900ae00b8778804701bc01187be803713cc00d88630012012c4d34023802e233c443889304de230c19d802300161c5c688834911b2071c2f68f0106d220f2011c00b0e2e344438f861102b21d5447988ed0bda410c780883d20b206c414d80ae802f034c1028037018e008c00b85df0bce178c2ae825713e1005e12580d30056002c0118037089a001c063801701461c6437987170896110c02484eb0d9501262c181c706920bdc05485f10bb500de01b80d300161c6437081590d9900de0118465018e00dc00b84f50112008c01980ff101a1824248849900f202ec2be87c8806f002c38c86e102b23b0a015c037002e00ac00582ed0e36012402c89a48093005c02980170046031c019802b0092015e04b8a1e809317c406380170a0a01240ed80928093005c05584f4805700ac00b8a24805700ac00b90aa805700dc01180c7006600d40ac8023018e098417691051dd20d5468985970eb21ecc2c885e30c91008e00b80c70a0a056400587190dc21aec015804900461184244850f092e0be410284f50112203402b896c806f005c01b4023804600aa02cc5ed016d014e3078a228047002c38c86e102b2141c2e88022809300ac00b85050912125c1a080a900ae2cea011c00b0e32056429880228057064c43e8e7700560124003803b0c1e00ec00587190de600c4843404990fa39dc015804900161c640ac89290165012643e8e7700560bb4005871f0c221c6437081591d8a14247838aad1572139c2e881431546240c01d809b019e07ea015c2ed018e002c38c86c90dc20564774808903b6055c0538205000e0f345ff8508802f012401580bb002e124c02c4049818e014c024801700161c6437081590d1208fc87f82051022022e265807384ba1a1202fc2ed17723ff421e40538092005c005871902b201cc1a1805f21fd0126005871902b2032c0638565018e032443a402b82b2002c38c801721fe014c01580c70092022a065c20521fd022e03a885a8093031c00b800b0e3200ac0ac80ef01f2085410284cb03ba01d40cb843909ca0e141fd88d509b216243ac402b8722005c00587190d76056406380d501ae00ac0778215040a132c17e825900923ed43b283650b6e016443c83d721d2001a024c167020900ae176839100ea002c38c86c91e1a0664779815702c6001c01580cb00b201247688435092900ae0b1816700ea3de4045802a81af0e4400b800b0e32056440680d7042a03c402c40d78722005c1a1880d0416125c46e40d5802e0e441a483510076125c3ec405f8416238200bc0d500be005c43a40d580be002c38c86e102b2) (ReplayFast.packedGroup 5 0x92c27580230dea1be435e86ad21d223f401a40238afe160c011401d86fa179c00e8007067a0974034855d1c7900762f383170679005e17c8008802b269400e908880270d24004400780260cec00d805d000e0052006c04b0692166c00c40078012001c02583490032003439980a9007a01440668026802b004c004833b0036017402a8045000e13bc1a480190946013405480330075004e00780038006004c00a84e1032e01c405282591771001e1a4802a8007003c00b8003000e0e040344017801e005a013d01b0e1a4162011c0290b36269200ec4470d55001e25a8006802f12dc0034015899e001a009c4d1000d003e0b58006801301ac0298015005e004c003800f00b6009c00d80091e16116200ac017001e016c029802700b2006a009c013005e00541298052802b004c0178017001e016c00d80150036008c009802f002e003c02d803f018a01bc00e8845006e17d4222802c8047004c0178017001e016c02a80850046006c0ef803e80470f741298875060a42a2009c49f07d6004c01180528027014c00b80550b3e003c02d8085005e00e4013801b002605141ec832b1fea108c21481b10542013a011c031002e003c02d8023006600dc2fa802700363c2c0364031802e003c02d80270036211400e80370bea111401f802d89d600c437a86e90de21cc417580911e01008e2cb910f0011003e00b8023005e014c0358043004e006c0048065005a003c0408006801f003c1e78733006e00f402880bb1ee21c34837404380aa014c00b80bf0036003c2cf804305da0182026c4ef0be601341e784470dea41e47908d8480cb13c42fc848280a3150c2a8805100a9008e02e8064802b008c1a380151e16077a02cc03f1e160312013c06b007e009c03b83cd014e05b2013c027002e1c1419d805b04c2016413e800e80ef01dc00386c9002e35a401b8033003a3b440ab817480ef076c01f406f872202ec1cb855880db13ac2838f7d0dbe0f346888eed1db9019600a834d004d018e17a858680bf00ac1a4802e8037183c00d40018002030a02dc00100f5016600080ac80ab00043d44053800227da025c0010f1901260008798808f00042ad404580020eaa021c00114e50106000892c807f0004735403980021e5a01bc001137500d60008a92805f00044d1402b8002289a014c0011535009e000898e804700044bc401d800226ba00dc00114c100660008a68802f00044f140158002222a007c00111ad003600088f08017000448240098002278c04c806a800b0ccc7f5400382d2001a000c001000a003400b805d021208440018008800300040018e7680130e542a780148003)) (q (ReplayFast.packedGroup 4 0x10400181670002001400d8363017a1d0c69582e70a6e034458940058aee000c0008331000a003c0b18363001200cc2fd800d000e064c223800a801b01d47bc8e0910b220b40084007801200cc003805b09d6000c0078157002a166c02f83cf20f20122004c009017200041aa8003001e055c1a486050031000600080330006003c0068449002602a2006c0011e1e00cc001800f02ae001c02d824b04c2006c275807300461be437486cf0e62346c02b89a50c0200a2000c003001e001c02d82ed1dae0cdc00d824b04b20004005c00700b613ac001800f02c6055c004804906920034181907900560f3421e90a88003006c22390890076064c000824d0de61c1413e800a80073ed400383650006005c010801f003a006a00fc2610a6e0af4743401d803a000c0038017004201a401287c905da15dc02d833d04961b5c022801f1fe9008601087c92279005e03a87650116138c0cc8d5d01fa2352001c003000e016c00b80750eca138c0cc81dd1fd20fec0778105079a0bcc0318ee90496006c76986f50dc61af434490e9008d005e01381c9000e0d54001805b05da0cf4774824b003613ac01186f50df61be437186bd0d261ab4344850d002e43a401a803b03260f3c1f785c506e1009e0cb819501de019c003800300b60bb405e833d0036) (ReplayFast.packedGroup 0 0x3f00a6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27283 : (runProg 6 (evenMask 217) (s27283,get4 s27283 0) p27283).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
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
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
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
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  intro h28 h30 h44 h48 h64 h66 h69 h84 h90 h91 h96 h98 h99 h108 h112 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u94 := (R u30 Z1500 30)
  have u34 := (R u98 Z1712 98)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u127 := (R u128 (R u126 (R u112 Z3293 112) 126) 128)
  have u124 := (R u128 (R u126 (R u112 Z3302 112) 126) 128)
  have u120 := (R u128 (R u126 (R u112 Z3304 112) 126) 128)
  have good : Claims4 f s27283 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4793 u90 90),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u65 Z856 65),(R Z5548 u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1984 7),Z7197,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R u7 Z306 7),(R Z4944 u90 90),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u30 Z1090 30),(R Z5696 u124 124),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R (R Z2239 u99 99) u108 108),(R Z7491 u28 28),(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,Z3546⟩,⟨⟨(R (R Z487 u66 66) u90 90),(R Z5149 u84 84),(R (R Z487 u66 66) u90 90),(R (R Z487 u66 66) u90 90)⟩,⟨(R u91 Z1372 91),Z6751,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u121 Z2551 121),(R Z7825 u99 99),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3824⟩,⟨⟨(R u30 Z660 30),(R (R Z5342 u90 90) u96 96),(R u30 Z660 30),(R u30 Z660 30)⟩,⟨(R u65 Z1703 65),Z6916,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R (R Z2743 u54 54) u61 61),(R Z4266 u90 90)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4837 u96 96) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z940,(R Z5603 u96 96),Z940,Z940⟩,⟨Z2030,(R Z7255 u28 28),Z2030,Z2030⟩,Z3373⟩,⟨⟨(R u71 Z331 71),(R Z4986 u96 96),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1143 7),Z5756,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2310,(R Z7594 u28 28),Z2310,Z2310⟩,Z3651⟩,⟨⟨(R u91 Z535 91),(R Z5199 u90 90),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u91 Z1392 91),(R Z6799 u99 99),(R u91 Z1392 91),(R u91 Z1392 91)⟩,Z2630,Z3864⟩,⟨⟨(R u7 Z710 7),(R Z5364 u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1773,Z6986,Z1773,Z1773⟩,Z2832,(R Z4371 u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4871,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z986,(R (R Z5623 u96 96) u124 124),Z986,Z986⟩,⟨(R Z2079 u120 120),Z7305,(R Z2079 u120 120),(R Z2079 u120 120)⟩,Z3424⟩,⟨⟨(R u71 Z363 71),(R (R Z5072 u84 84) u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1183,(R Z5794 u124 124),Z1183,Z1183⟩,⟨Z2417,(R Z7691 u28 28),Z2417,Z2417⟩,Z3727⟩,⟨⟨Z577,(R Z5242 u96 96),Z577,Z577⟩,⟨(R u62 (R u30 Z1504 30) 62),(R Z6846 u28 28),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,(R Z2665 u99 99),Z4014⟩,⟨⟨(R u71 Z748 71),(R Z5392 u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u44 Z1838 44),(R Z7043 u28 28),(R u44 Z1838 44),(R u44 Z1838 44)⟩,Z2885,(R (R Z4467 u96 96) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4907 u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1058,(R (R Z5648 u96 96) u124 124),Z1058,Z1058⟩,⟨(R (R (R Z2161 u34 34) u46 46) u58 58),(R Z7437 u99 99),(R (R (R Z2161 u34 34) u46 46) u58 58),(R (R (R Z2161 u34 34) u46 46) u58 58)⟩,Z3489⟩,⟨⟨(R u65 Z422 65),(R Z5111 u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R Z1230 u84 84) u96 96) u120 120),(R (R Z5860 u120 120) u124 124),(R (R (R Z1230 u84 84) u96 96) u120 120),(R (R (R Z1230 u84 84) u96 96) u120 120)⟩,⟨(R u128 (R u112 Z2490 112) 128),(R (R Z7734 u28 28) u99 99),(R u128 (R u112 Z2490 112) 128),(R u128 (R u112 Z2490 112) 128)⟩,Z3776⟩,⟨⟨Z626,(R Z5307 u120 120),Z626,Z626⟩,⟨(R Z1578 u27 27),Z6890,(R Z1578 u27 27),(R Z1578 u27 27)⟩,Z2682,(R (R Z4186 u84 84) u127 127)⟩,⟨⟨(R u112 Z802 112),(R (R (R Z5416 u90 90) u120 120) u127 127),(R u112 Z802 112),(R u112 Z802 112)⟩,⟨Z1914,Z7140,Z1914,Z1914⟩,(R u121 Z2957 121),(R Z4754 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4797 u90 90) u124 124),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z877,(R Z5556 u120 120),Z877,Z877⟩,⟨(R u7 Z1992 7),(R Z7220 u99 99),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3321⟩,⟨⟨(R u7 Z314 7),(R (R Z4949 u90 90) u120 120),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1114,(R Z5701 u127 127),Z1114,Z1114⟩,⟨(R u44 Z2245 44),(R Z7515 u99 99),(R u44 Z2245 44),(R u44 Z2245 44)⟩,Z3568⟩,⟨⟨Z493,(R Z5167 u84 84),Z493,Z493⟩,⟨(R u91 Z1377 91),(R Z6757 u99 99),(R u91 Z1377 91),(R u91 Z1377 91)⟩,(R (R Z2582 u54 54) u58 58),Z3829⟩,⟨⟨(R u30 Z669 30),(R (R Z5347 u90 90) u96 96),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R u98 Z1741 98),Z6933,(R u98 Z1741 98),(R u98 Z1741 98)⟩,Z2761,(R Z4279 u90 90)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4846 u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u91 Z954 91),(R (R Z5607 u96 96) u127 127),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z2046,(R Z7273 u99 99),Z2046,Z2046⟩,Z3380⟩,⟨⟨(R u7 Z335 7),(R (R Z4990 u96 96) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1149 7),(R Z5760 u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z7615 u99 99),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3672⟩,⟨⟨Z547,(R Z5204 u90 90),Z547,Z547⟩,⟨(R u30 Z1449 30),(R Z6808 u28 28),(R u30 Z1449 30),(R u30 Z1449 30)⟩,Z2640,Z3880⟩,⟨⟨(R u7 Z719 7),(R Z5374 u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1790,(R Z6999 u28 28),Z1790,Z1790⟩,Z2843,(R Z4430 u96 96)⟩⟩,⟨⟨⟨Z162,(R Z4875 u127 127),Z162,Z162⟩,⟨(R Z996 u28 28),(R (R Z5629 u96 96) u120 120),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R u57 Z2095 57),(R Z7346 u99 99),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3430⟩,⟨⟨(R u71 Z367 71),(R (R Z5078 u84 84) u90 90),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1191,(R Z5809 u124 124),Z1191,Z1191⟩,⟨(R Z2426 u48 48),(R Z7698 u99 99),(R Z2426 u48 48),(R Z2426 u48 48)⟩,Z3735⟩,⟨⟨Z584,(R (R Z5246 u96 96) u127 127),Z584,Z584⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z6866 u99 99),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,Z2669,(R Z4070 u96 96)⟩,⟨⟨Z758,(R (R Z5396 u90 90) u127 127),Z758,Z758⟩,⟨Z1863,(R Z7061 u99 99),Z1863,Z1863⟩,(R (R Z2900 u54 54) u64 64),(R Z4579 u120 120)⟩⟩,⟨⟨⟨Z268,(R Z4921 u90 90),Z268,Z268⟩,⟨(R Z1070 u69 69),(R (R (R Z5652 u96 96) u124 124) u127 127),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u44 Z2194 44),Z7442,(R u44 Z2194 44),(R u44 Z2194 44)⟩,Z3503⟩,⟨⟨(R u65 Z430 65),(R (R Z5121 u84 84) u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R Z1234 u84 84) u96 96) u120 120),(R (R Z5868 u124 124) u127 127),(R (R (R Z1234 u84 84) u96 96) u120 120),(R (R (R Z1234 u84 84) u96 96) u120 120)⟩,⟨(R u57 Z2509 57),(R Z7754 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3784⟩,⟨⟨Z632,(R Z5329 u90 90),Z632,Z632⟩,⟨(R u30 Z1608 30),Z6895,(R u30 Z1608 30),(R u30 Z1608 30)⟩,Z2686,Z4199⟩,⟨⟨(R u1 Z817 1),(R Z5511 u96 96),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1923 u69 69),Z7158,(R Z1923 u69 69),(R Z1923 u69 69)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z4771 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4817,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z897,(R Z5589 u96 96),Z897,Z897⟩,⟨(R u7 Z1997 7),(R Z7241 u99 99),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3335⟩,⟨⟨(R u71 Z319 71),Z4970,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1127 u94 94) u118 118),(R (R Z5706 u120 120) u127 127),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u44 Z2252 44),(R Z7568 u28 28),(R u44 Z2252 44),(R u44 Z2252 44)⟩,Z3616⟩,⟨⟨(R Z518 u27 27),(R (R Z5184 u84 84) u120 120),(R Z518 u27 27),(R Z518 u27 27)⟩,⟨(R u91 Z1384 91),(R Z6772 u99 99),(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R u98 Z2589 98),Z3835⟩,⟨⟨Z689,(R (R (R Z5351 u90 90) u96 96) u127 127),Z689,Z689⟩,⟨(R u98 Z1749 98),(R Z6939 u99 99),(R u98 Z1749 98),(R u98 Z1749 98)⟩,(R (R Z2769 u118 118) u125 125),(R Z4298 u90 90)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4859,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z971,(R Z5613 u96 96),Z971,Z971⟩,⟨(R Z2055 u48 48),Z7281,(R Z2055 u48 48),(R Z2055 u48 48)⟩,Z3386⟩,⟨⟨(R u7 Z339 7),(R (R Z5057 u84 84) u90 90),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1165 71),(R Z5781 u124 124),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2339,(R (R Z7645 u28 28) u99 99),Z2339,Z2339⟩,Z3690⟩,⟨⟨(R u44 Z553 44),(R Z5222 u96 96),(R u44 Z553 44),(R u44 Z553 44)⟩,⟨Z1485,(R Z6822 u99 99),Z1485,Z1485⟩,Z2648,Z3884⟩,⟨⟨(R u7 Z725 7),(R (R Z5381 u90 90) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1824,(R Z7020 u99 99),Z1824,Z1824⟩,Z2864,(R Z4450 u96 96)⟩⟩,⟨⟨⟨Z166,(R Z4893 u127 127),Z166,Z166⟩,⟨Z1047,(R (R Z5640 u96 96) u120 120),Z1047,Z1047⟩,⟨(R u121 Z2119 121),(R Z7378 u99 99),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3446⟩,⟨⟨Z386,(R (R Z5083 u84 84) u90 90),Z386,Z386⟩,⟨Z1198,(R Z5813 u127 127),Z1198,Z1198⟩,⟨(R u112 Z2431 112),(R Z7715 u99 99),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3750⟩,⟨⟨(R Z595 u108 108),Z5268,(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R u62 (R u30 Z1519 30) 62),Z6876,(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,Z2673,(R Z4114 u124 124)⟩,⟨⟨(R Z782 u48 48),(R Z5408 u90 90),(R Z782 u48 48),(R Z782 u48 48)⟩,⟨Z1893,Z7073,Z1893,Z1893⟩,(R u57 Z2939 57),(R Z4614 u124 124)⟩⟩,⟨⟨⟨Z287,(R Z4935 u124 124),Z287,Z287⟩,⟨Z1077,(R Z5669 u120 120),Z1077,Z1077⟩,⟨Z2206,Z7456,Z2206,Z2206⟩,Z3512⟩,⟨⟨Z456,(R (R (R Z5125 u84 84) u96 96) u124 124),Z456,Z456⟩,⟨(R u121 (R u91 Z1277 91) 121),Z6713,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u121 Z2535 121),(R Z7762 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3795⟩,⟨⟨(R Z646 u69 69),(R Z5334 u90 90),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R (R Z1631 u28 28) u64 64),Z6900,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,(R (R (R Z2714 u84 84) u120 120) u124 124),Z4215⟩,⟨⟨(R u65 Z840 65),(R Z5516 u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R (R Z1949 u34 34) u46 46) u54 54),Z7177,(R (R (R Z1949 u34 34) u46 46) u54 54),(R (R (R Z1949 u34 34) u46 46) u54 54)⟩,(R u57 Z3021 57),(R Z4781 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4829 u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z915 u66 66) u90 90),(R (R Z5595 u96 96) u120 120),(R (R Z915 u66 66) u90 90),(R (R Z915 u66 66) u90 90)⟩,⟨(R u71 Z2018 71),Z7247,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3355⟩,⟨⟨(R u71 Z327 71),(R Z4981 u96 96),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1135 7),(R Z5749 u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u44 Z2262 44),(R Z7588 u28 28),(R u44 Z2262 44),(R u44 Z2262 44)⟩,Z3644⟩,⟨⟨(R u91 Z525 91),(R (R Z5195 u90 90) u96 96),(R u91 Z525 91),(R u91 Z525 91)⟩,⟨(R u91 Z1388 91),Z6788,(R u91 Z1388 91),(R u91 Z1388 91)⟩,Z2613,Z3859⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z5359 u90 90),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u98 (R Z1760 u66 66) 98),Z6971,(R u98 (R Z1760 u66 66) 98),(R u98 (R Z1760 u66 66) 98)⟩,Z2826,(R (R Z4306 u90 90) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4865 u120 120),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z977,(R Z5619 u96 96),Z977,Z977⟩,⟨(R u112 Z2067 112),Z7296,(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3413⟩,⟨⟨(R u7 Z343 7),(R Z5064 u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1172 71),(R Z5785 u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2346 u110 110) u125 125),Z7673,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3696⟩,⟨⟨(R u44 Z561 44),(R Z5237 u96 96),(R u44 Z561 44),(R u44 Z561 44)⟩,⟨(R (R Z1496 u94 94) u125 125),Z6836,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,Z2661,Z3974⟩,⟨⟨(R u71 Z740 71),(R (R Z5387 u90 90) u120 120),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1828,Z7036,Z1828,Z1828⟩,(R (R Z2875 u120 120) u127 127),(R (R Z4459 u96 96) u120 120)⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u84 84),(R (R Z4901 u120 120) u124 124),(R (R Z190 u66 66) u84 84),(R (R Z190 u66 66) u84 84)⟩,⟨Z1051,(R (R Z5644 u96 96) u120 120),Z1051,Z1051⟩,⟨(R u121 Z2126 121),(R Z7413 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3470⟩,⟨⟨(R u1 Z398 1),(R (R (R Z5087 u84 84) u90 90) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1205,(R Z5827 u127 127),Z1205,Z1205⟩,⟨Z2440,Z7721,Z2440,Z2440⟩,Z3756⟩,⟨⟨Z609,(R Z5283 u124 124),Z609,Z609⟩,⟨Z1556,Z6886,Z1556,Z1556⟩,Z2678,(R Z4142 u84 84)⟩,⟨⟨(R u112 Z791 112),(R (R Z5412 u90 90) u120 120),(R u112 Z791 112),(R u112 Z791 112)⟩,⟨Z1900,(R Z7097 u28 28),Z1900,Z1900⟩,(R u57 Z2946 57),(R Z4738 u96 96)⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),(R Z4940 u90 90),(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨Z1082,(R Z5678 u124 124),Z1082,Z1082⟩,⟨Z2234,Z7481,Z2234,Z2234⟩,Z3521⟩,⟨⟨Z467,(R Z5134 u84 84),Z467,Z467⟩,⟨(R u30 Z1305 30),(R Z6738 u28 28),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R u121 Z2544 121),Z7782,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3808⟩,⟨⟨Z652,(R (R Z5338 u90 90) u124 124),Z652,Z652⟩,⟨(R u1 Z1675 1),(R Z6907 u28 28),(R u1 Z1675 1),(R u1 Z1675 1)⟩,Z2735,(R Z4258 u90 90)⟩,⟨⟨(R u65 Z849 65),(R (R Z5520 u96 96) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u98 Z1963 98),Z7186,(R u98 Z1963 98),(R u98 Z1963 98)⟩,(R u121 (R u91 Z3059 91) 121),(R Z4787 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4794 u90 90),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z859,(R Z5549 u124 124),Z859,Z859⟩,⟨(R u7 Z1986 7),Z7200,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R u7 Z308 7),(R Z4946 u90 90),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1103,Z5698,Z1103,Z1103⟩,⟨(R (R Z2240 u99 99) u108 108),(R Z7494 u99 99),(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,Z3550⟩,⟨⟨(R Z488 u66 66),(R Z5153 u84 84),(R Z488 u66 66),(R Z488 u66 66)⟩,⟨(R u91 Z1373 91),Z6752,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2556,(R Z7830 u99 99),Z2556,Z2556⟩,Z3826⟩,⟨⟨Z663,(R (R Z5343 u90 90) u96 96),Z663,Z663⟩,⟨(R u65 Z1704 65),Z6923,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R (R Z2744 u54 54) u61 61),(R Z4271 u90 90)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4838,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z941 u27 27),(R Z5604 u96 96),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z2033,Z7260,Z2033,Z2033⟩,Z3375⟩,⟨⟨(R u71 Z332 71),(R Z4987 u96 96),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1145 7),Z5757,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z7595 u28 28),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3663⟩,⟨⟨(R u91 Z538 91),(R Z5200 u90 90),(R u91 Z538 91),(R u91 Z538 91)⟩,⟨(R u91 Z1393 91),Z6801,(R u91 Z1393 91),(R u91 Z1393 91)⟩,Z2632,Z3866⟩,⟨⟨(R u7 Z713 7),(R (R Z5371 u90 90) u124 124),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1787,Z6991,Z1787,Z1787⟩,Z2834,Z4379⟩⟩,⟨⟨⟨Z141,Z4872,Z141,Z141⟩,⟨Z989,(R (R Z5624 u96 96) u127 127),Z989,Z989⟩,⟨Z2083,(R Z7322 u28 28),Z2083,Z2083⟩,Z3425⟩,⟨⟨(R u71 Z364 71),(R (R Z5074 u84 84) u90 90),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1184,Z5803,Z1184,Z1184⟩,⟨(R Z2422 u48 48),(R Z7694 u28 28),(R Z2422 u48 48),(R Z2422 u48 48)⟩,Z3729⟩,⟨⟨Z578,(R Z5243 u96 96),Z578,Z578⟩,⟨(R u62 (R u30 Z1507 30) 62),(R Z6849 u99 99),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,Z2666,(R Z4042 u124 124)⟩,⟨⟨(R u71 Z749 71),(R Z5393 u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u98 Z1856 98),Z7048,(R u98 Z1856 98),(R u98 Z1856 98)⟩,Z2888,Z4523⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4908 u84 84) u96 96),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1060,(R (R Z5649 u96 96) u127 127),Z1060,Z1060⟩,⟨(R u98 Z2171 98),Z7438,(R u98 Z2171 98),(R u98 Z2171 98)⟩,Z3498⟩,⟨⟨(R u65 Z424 65),(R (R Z5115 u84 84) u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5864 u124 124),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u128 (R u112 Z2500 112) 128),(R (R Z7749 u28 28) u99 99),(R u128 (R u112 Z2500 112) 128),(R u128 (R u112 Z2500 112) 128)⟩,Z3778⟩,⟨⟨Z628,(R (R Z5311 u120 120) u127 127),Z628,Z628⟩,⟨(R u91 Z1590 91),(R Z6891 u28 28),(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2683,(R Z4189 u90 90)⟩,⟨⟨(R Z805 u96 96),(R (R (R Z5417 u90 90) u124 124) u127 127),(R Z805 u96 96),(R Z805 u96 96)⟩,⟨(R Z1919 u69 69),Z7143,(R Z1919 u69 69),(R Z1919 u69 69)⟩,(R u121 Z2961 121),(R Z4758 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4798 u90 90) u127 127),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z879,(R Z5557 u124 124),Z879,Z879⟩,⟨(R u7 Z1993 7),Z7233,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3322⟩,⟨⟨(R u7 Z315 7),(R (R Z4950 u90 90) u124 124),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1123 u94 94),(R Z5702 u120 120),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u44 Z2246 44),Z7520,(R u44 Z2246 44),(R u44 Z2246 44)⟩,Z3609⟩,⟨⟨(R Z514 u27 27),(R Z5178 u84 84),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u91 Z1378 91),Z6759,(R u91 Z1378 91),(R u91 Z1378 91)⟩,(R (R Z2584 u34 34) u58 58),Z3830⟩,⟨⟨Z679,(R (R Z5348 u90 90) u96 96),Z679,Z679⟩,⟨(R u98 Z1743 98),Z6934,(R u98 Z1743 98),(R u98 Z1743 98)⟩,Z2764,(R Z4283 u90 90)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4847 u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u91 Z958 91),(R Z5608 u96 96),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R Z2052 u48 48),(R Z7275 u99 99),(R Z2052 u48 48),(R Z2052 u48 48)⟩,Z3382⟩,⟨⟨(R u7 Z336 7),(R Z5018 u120 120),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1158 71),(R Z5777 u124 124),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2332,(R Z7616 u99 99),Z2332,Z2332⟩,Z3675⟩,⟨⟨Z548,(R (R Z5205 u90 90) u120 120),Z548,Z548⟩,⟨Z1458,(R Z6811 u99 99),Z1458,Z1458⟩,Z2643,Z3881⟩,⟨⟨(R u7 Z720 7),(R Z5378 u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1791,Z7004,Z1791,Z1791⟩,Z2848,(R Z4434 u96 96)⟩⟩,⟨⟨⟨Z163,Z4877,Z163,Z163⟩,⟨Z1023,(R (R Z5630 u96 96) u124 124),Z1023,Z1023⟩,⟨(R u121 Z2112 121),(R Z7357 u28 28),(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3441⟩,⟨⟨(R u71 Z368 71),(R (R Z5079 u84 84) u90 90),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1193,(R Z5810 u127 127),Z1193,Z1193⟩,⟨Z2427,Z7700,Z2427,Z2427⟩,Z3737⟩,⟨⟨Z586,Z5248,Z586,Z586⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z6867 u99 99),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,Z2670,Z4079⟩,⟨⟨Z761,(R (R Z5405 u90 90) u120 120),Z761,Z761⟩,⟨(R (R Z1869 u99 99) u108 108),Z7063,(R (R Z1869 u99 99) u108 108),(R (R Z1869 u99 99) u108 108)⟩,(R (R Z2902 u54 54) u64 64),(R Z4582 u124 124)⟩⟩,⟨⟨⟨Z269,(R Z4924 u96 96),Z269,Z269⟩,⟨(R Z1072 u69 69),Z5654,(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R u44 Z2196 44),Z7443,(R u44 Z2196 44),(R u44 Z2196 44)⟩,Z3505⟩,⟨⟨(R u65 Z431 65),(R (R Z5122 u84 84) u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1235,(R (R Z5869 u120 120) u124 124),Z1235,Z1235⟩,⟨(R u57 Z2512 57),(R Z7757 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3786⟩,⟨⟨Z635,(R Z5330 u90 90),Z635,Z635⟩,⟨(R u30 Z1609 30),Z6896,(R u30 Z1609 30),(R u30 Z1609 30)⟩,Z2687,(R Z4201 u96 96)⟩,⟨⟨(R u1 Z823 1),(R Z5512 u96 96),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1924,Z7165,Z1924,Z1924⟩,Z3018,Z4772⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4820,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R (R Z911 u66 66) u84 84) u90 90),(R Z5592 u96 96),(R (R (R Z911 u66 66) u84 84) u90 90),(R (R (R Z911 u66 66) u84 84) u90 90)⟩,⟨(R u71 Z2007 71),Z7242,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3351⟩,⟨⟨(R u71 Z320 71),(R Z4976 u120 120),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5715 u124 124),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u44 Z2256 44),(R Z7578 u28 28),(R u44 Z2256 44),(R u44 Z2256 44)⟩,Z3619⟩,⟨⟨(R Z519 u27 27),(R (R Z5185 u84 84) u124 124),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R u91 Z1385 91),Z6774,(R u91 Z1385 91),(R u91 Z1385 91)⟩,(R u98 Z2596 98),Z3837⟩,⟨⟨(R Z699 u94 94),(R Z5353 u90 90),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u98 Z1750 98),Z6941,(R u98 Z1750 98),(R u98 Z1750 98)⟩,(R (R Z2770 u118 118) u125 125),(R (R Z4302 u90 90) u120 120)⟩⟩,⟨⟨⟨Z88,Z4862,Z88,Z88⟩,⟨Z973,(R (R Z5614 u96 96) u120 120),Z973,Z973⟩,⟨Z2057,Z7285,Z2057,Z2057⟩,Z3388⟩,⟨⟨(R u7 Z340 7),(R Z5059 u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1167 71),(R Z5782 u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z7650 u28 28),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3691⟩,⟨⟨(R u44 Z555 44),(R Z5234 u127 127),(R u44 Z555 44),(R u44 Z555 44)⟩,⟨Z1487,(R Z6829 u28 28),Z1487,Z1487⟩,Z2652,Z3885⟩,⟨⟨(R u71 Z733 71),(R Z5384 u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1825,Z7022,Z1825,Z1825⟩,(R (R Z2872 u120 120) u127 127),(R Z4451 u96 96)⟩⟩,⟨⟨⟨Z185,(R Z4896 u124 124),Z185,Z185⟩,⟨Z1048,(R (R Z5641 u96 96) u124 124),Z1048,Z1048⟩,⟨(R u121 Z2121 121),(R Z7381 u99 99),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3447⟩,⟨⟨Z387,(R (R Z5084 u84 84) u90 90),Z387,Z387⟩,⟨Z1200,(R (R Z5814 u120 120) u124 124),Z1200,Z1200⟩,⟨(R u112 Z2432 112),(R Z7716 u99 99),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3752⟩,⟨⟨(R Z596 u108 108),(R Z5274 u120 120),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R u62 (R u30 Z1520 30) 62),Z6881,(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,Z2674,(R (R Z4126 u84 84) u90 90)⟩,⟨⟨(R Z783 u48 48),(R (R Z5409 u90 90) u120 120),(R Z783 u48 48),(R Z783 u48 48)⟩,⟨Z1894,(R Z7075 u99 99),Z1894,Z1894⟩,(R u57 Z2940 57),(R Z4618 u127 127)⟩⟩,⟨⟨⟨Z288,(R Z4936 u127 127),Z288,Z288⟩,⟨(R u30 Z1078 30),(R Z5670 u124 124),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨Z2207,(R Z7469 u99 99),Z2207,Z2207⟩,Z3515⟩,⟨⟨Z459,(R (R (R Z5126 u84 84) u96 96) u127 127),Z459,Z459⟩,⟨(R u121 Z1279 121),Z6719,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2538 121),(R Z7768 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3803⟩,⟨⟨(R Z647 u69 69),(R Z5335 u90 90),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z1659,Z6904,Z1659,Z1659⟩,(R (R (R Z2717 u84 84) u120 120) u124 124),Z4218⟩,⟨⟨(R u65 Z843 65),(R Z5517 u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u98 Z1951 98),(R Z7178 u28 28),(R u98 Z1951 98),(R u98 Z1951 98)⟩,(R u57 Z3029 57),(R Z4782 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4834 u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R (R Z916 u66 66) u84 84) u90 90),(R (R Z5596 u96 96) u124 124),(R (R (R Z916 u66 66) u84 84) u90 90),(R (R (R Z916 u66 66) u84 84) u90 90)⟩,⟨(R u71 Z2019 71),(R (R Z7250 u28 28) u99 99),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3357⟩,⟨⟨(R u71 Z328 71),(R Z4982 u96 96),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1137 7),(R (R Z5750 u120 120) u124 124),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R u44 Z2264 44) u48 48),(R (R Z7590 u28 28) u99 99),(R (R u44 Z2264 44) u48 48),(R (R u44 Z2264 44) u48 48)⟩,Z3645⟩,⟨⟨Z526,(R Z5196 u90 90),Z526,Z526⟩,⟨(R u91 Z1389 91),Z6793,(R u91 Z1389 91),(R u91 Z1389 91)⟩,Z2619,Z3860⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R (R Z5360 u90 90) u120 120),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u98 (R Z1761 u66 66) 98),(R Z6975 u99 99),(R u98 (R Z1761 u66 66) 98),(R u98 (R Z1761 u66 66) 98)⟩,Z2827,(R (R Z4307 u90 90) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4866 u124 124),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z980,(R Z5620 u96 96),Z980,Z980⟩,⟨Z2069,Z7298,Z2069,Z2069⟩,Z3415⟩,⟨⟨(R u7 Z344 7),(R Z5067 u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1174 71),(R (R Z5786 u120 120) u124 124),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2401,Z7676,Z2401,Z2401⟩,Z3708⟩,⟨⟨(R u44 Z564 44),(R Z5238 u96 96),(R u44 Z564 44),(R u44 Z564 44)⟩,⟨(R (R Z1497 u94 94) u125 125),Z6837,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,(R Z2662 u99 99),(R Z3979 u84 84)⟩,⟨⟨(R u71 Z742 71),(R (R Z5388 u90 90) u124 124),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u44 Z1835 44),Z7037,(R u44 Z1835 44),(R u44 Z1835 44)⟩,(R (R Z2876 u120 120) u127 127),(R (R Z4462 u96 96) u124 124)⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u84 84),(R (R Z4902 u120 120) u127 127),(R (R Z191 u66 66) u84 84),(R (R Z191 u66 66) u84 84)⟩,⟨Z1053,(R (R Z5645 u96 96) u124 124),Z1053,Z1053⟩,⟨(R u121 Z2128 121),(R Z7416 u99 99),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3471⟩,⟨⟨(R u65 Z415 65),(R (R Z5102 u84 84) u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1206,(R (R Z5836 u120 120) u127 127),Z1206,Z1206⟩,⟨(R Z2453 u127 127),Z7724,(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3757⟩,⟨⟨Z620,(R Z5300 u120 120),Z620,Z620⟩,⟨Z1557,Z6887,Z1557,Z1557⟩,Z2679,(R Z4154 u84 84)⟩,⟨⟨Z795,(R (R Z5413 u90 90) u124 124),Z795,Z795⟩,⟨Z1903,Z7126,Z1903,Z1903⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),Z4742⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R Z4941 u90 90),(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R u30 Z1084 30),(R Z5679 u127 127),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨(R (R Z2236 u99 99) u108 108),Z7482,(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,Z3522⟩,⟨⟨Z470,(R (R Z5135 u84 84) u120 120),Z470,Z470⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z6741 u99 99),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u121 Z2547 121),Z7785,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3809⟩,⟨⟨Z653,(R (R Z5339 u90 90) u127 127),Z653,Z653⟩,⟨(R u98 (R u65 Z1692 65) 98),(R Z6910 u99 99),(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,Z2738,(R Z4259 u90 90)⟩,⟨⟨(R u65 Z851 65),Z5522,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1974 u110 110) u118 118),Z7191,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,(R u121 (R u91 Z3060 91) 121),(R Z4788 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4795 u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z864,(R Z5550 u127 127),Z864,Z864⟩,⟨(R u7 Z1987 7),(R Z7208 u99 99),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R u7 Z309 7),(R Z4947 u90 90),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1105,(R Z5699 u120 120),Z1105,Z1105⟩,⟨(R Z2241 u99 99),Z7499,(R Z2241 u99 99),(R Z2241 u99 99)⟩,Z3551⟩,⟨⟨(R (R Z490 u66 66) u90 90),(R (R Z5155 u84 84) u124 124),(R (R Z490 u66 66) u90 90),(R (R Z490 u66 66) u90 90)⟩,⟨(R u91 Z1375 91),Z6753,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2560,(R Z7832 u99 99),Z2560,Z2560⟩,Z3827⟩,⟨⟨(R u30 Z664 30),(R (R Z5344 u90 90) u96 96),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R u98 Z1739 98),(R Z6925 u99 99),(R u98 Z1739 98),(R u98 Z1739 98)⟩,Z2757,(R Z4275 u90 90)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4839,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z942 u27 27),(R (R Z5605 u96 96) u120 120),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z2036,Z7263,Z2036,Z2036⟩,Z3376⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R (R Z4988 u96 96) u120 120),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u7 Z1146 7),(R Z5758 u120 120),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z7596 u28 28),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3665⟩,⟨⟨Z541,(R Z5202 u90 90),Z541,Z541⟩,⟨(R (R (R (R Z1446 u84 84) u90 90) u96 96) u124 124),Z6804,(R (R (R (R Z1446 u84 84) u90 90) u96 96) u124 124),(R (R (R (R Z1446 u84 84) u90 90) u96 96) u124 124)⟩,Z2634,Z3868⟩,⟨⟨(R u7 Z714 7),(R (R Z5372 u90 90) u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1788,(R (R Z6994 u28 28) u99 99),Z1788,Z1788⟩,Z2836,(R Z4422 u96 96)⟩⟩,⟨⟨⟨Z160,(R Z4873 u120 120),Z160,Z160⟩,⟨(R Z992 u28 28),(R Z5626 u96 96),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u57 Z2086 57),Z7341,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3427⟩,⟨⟨(R u71 Z365 71),(R (R (R Z5075 u84 84) u90 90) u96 96),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1187,(R Z5806 u127 127),Z1187,Z1187⟩,⟨(R Z2423 u48 48),(R Z7695 u28 28),(R Z2423 u48 48),(R Z2423 u48 48)⟩,Z3732⟩,⟨⟨Z580,(R (R Z5244 u96 96) u120 120),Z580,Z580⟩,⟨(R u62 (R u30 Z1509 30) 62),(R Z6863 u99 99),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,Z2667,Z4055⟩,⟨⟨(R u71 Z751 71),(R (R Z5394 u90 90) u120 120),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u98 Z1857 98),Z7051,(R u98 Z1857 98),(R u98 Z1857 98)⟩,Z2897,Z4554⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4912 u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1062,(R (R (R Z5650 u96 96) u120 120) u124 124),Z1062,Z1062⟩,⟨(R (R (R Z2185 u108 108) u110 110) u122 122),Z7439,(R (R (R Z2185 u108 108) u110 110) u122 122),(R (R (R Z2185 u108 108) u110 110) u122 122)⟩,Z3500⟩,⟨⟨(R u65 Z427 65),(R (R Z5117 u84 84) u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1232 u96 96) u120 120),(R Z5865 u127 127),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨(R u112 (R (R Z2502 u108 108) u110 110) 112),(R (R Z7752 u28 28) u99 99),(R u112 (R (R Z2502 u108 108) u110 110) 112),(R u112 (R (R Z2502 u108 108) u110 110) 112)⟩,Z3780⟩,⟨⟨Z629,(R (R Z5327 u90 90) u96 96),Z629,Z629⟩,⟨(R u91 Z1591 91),Z6892,(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z2684,(R Z4190 u90 90)⟩,⟨⟨Z811,(R Z5509 u96 96),Z811,Z811⟩,⟨(R Z1920 u69 69),(R Z7153 u99 99),(R Z1920 u69 69),(R Z1920 u69 69)⟩,(R u121 Z2962 121),(R Z4759 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4813 u96 96),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z882,Z5577,Z882,Z882⟩,⟨(R u7 Z1995 7),Z7236,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3326⟩,⟨⟨(R u7 Z316 7),(R (R Z4951 u90 90) u127 127),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z5704 u127 127),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u44 Z2250 44),(R Z7529 u28 28),(R u44 Z2250 44),(R u44 Z2250 44)⟩,Z3611⟩,⟨⟨Z515,(R (R Z5180 u84 84) u120 120),Z515,Z515⟩,⟨(R u91 Z1379 91),Z6761,(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R (R (R Z2585 u34 34) u54 54) u58 58),Z3831⟩,⟨⟨Z680,(R (R (R Z5349 u90 90) u96 96) u120 120),Z680,Z680⟩,⟨(R u98 Z1744 98),Z6935,(R u98 Z1744 98),(R u98 Z1744 98)⟩,(R (R Z2766 u118 118) u125 125),(R Z4294 u90 90)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4848 u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u91 Z961 91),(R Z5611 u96 96),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z2053,(R Z7276 u99 99),Z2053,Z2053⟩,Z3384⟩,⟨⟨(R u7 Z337 7),(R Z5026 u120 120),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1161 71),Z5779,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2334,(R Z7636 u99 99),Z2334,Z2334⟩,Z3677⟩,⟨⟨(R u44 Z550 44),(R (R Z5206 u90 90) u124 124),(R u44 Z550 44),(R u44 Z550 44)⟩,⟨Z1461,Z6813,Z1461,Z1461⟩,Z2644,Z3882⟩,⟨⟨(R u7 Z722 7),(R (R Z5379 u90 90) u120 120),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1818,(R Z7017 u99 99),Z1818,Z1818⟩,Z2850,(R Z4437 u96 96)⟩⟩,⟨⟨⟨Z164,(R Z4882 u127 127),Z164,Z164⟩,⟨Z1044,(R (R Z5631 u96 96) u127 127),Z1044,Z1044⟩,⟨(R u121 Z2115 121),(R Z7360 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3443⟩,⟨⟨(R u71 Z369 71),(R (R Z5080 u84 84) u90 90),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1195,(R Z5811 u120 120),Z1195,Z1195⟩,⟨(R u112 Z2428 112),Z7704,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3738⟩,⟨⟨Z589,Z5249,Z589,Z589⟩,⟨(R u62 (R u30 Z1516 30) 62),Z6869,(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,Z2671,Z4082⟩,⟨⟨Z779,(R (R Z5406 u90 90) u124 124),Z779,Z779⟩,⟨Z1871,Z7066,Z1871,Z1871⟩,(R Z2903 u64 64),Z4590⟩⟩,⟨⟨⟨Z270,Z4927,Z270,Z270⟩,⟨(R Z1075 u69 69),(R Z5661 u124 124),(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨(R u44 Z2198 44),(R Z7451 u28 28),(R u44 Z2198 44),(R u44 Z2198 44)⟩,Z3506⟩,⟨⟨Z436,(R (R Z5123 u84 84) u96 96),Z436,Z436⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z5871 u124 124) u127 127),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u57 Z2515 57),(R Z7760 u28 28),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3787⟩,⟨⟨Z641,(R Z5331 u90 90),Z641,Z641⟩,⟨Z1614,Z6898,Z1614,Z1614⟩,Z2695,(R Z4203 u96 96)⟩,⟨⟨(R u1 Z825 1),(R Z5513 u96 96),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1928,Z7166,Z1928,Z1928⟩,(R u57 Z3019 57),Z4774⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4826 u96 96),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z913 u66 66) u84 84),(R Z5593 u96 96),(R (R Z913 u66 66) u84 84),(R (R Z913 u66 66) u84 84)⟩,⟨(R u71 Z2012 71),Z7243,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3352⟩,⟨⟨(R u71 Z321 71),(R Z4979 u96 96),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1129,(R Z5723 u124 124),Z1129,Z1129⟩,⟨(R u44 Z2257 44),(R Z7581 u99 99),(R u44 Z2257 44),(R u44 Z2257 44)⟩,Z3620⟩,⟨⟨(R u91 Z522 91),(R (R (R Z5190 u84 84) u120 120) u124 124),(R u91 Z522 91),(R u91 Z522 91)⟩,⟨(R u91 Z1386 91),Z6781,(R u91 Z1386 91),(R u91 Z1386 91)⟩,(R u98 Z2602 98),Z3854⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R Z5354 u90 90),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R u98 Z1752 98),Z6944,(R u98 Z1752 98),(R u98 Z1752 98)⟩,(R Z2771 u125 125),(R (R Z4303 u90 90) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4863,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z974,(R (R Z5615 u96 96) u124 124),Z974,Z974⟩,⟨(R u112 Z2058 112),Z7290,(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3390⟩,⟨⟨(R u7 Z341 7),(R (R Z5060 u84 84) u96 96),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1169 71),(R Z5783 u120 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z7668 u99 99),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3692⟩,⟨⟨Z557,(R Z5235 u96 96),Z557,Z557⟩,⟨Z1490,(R Z6832 u99 99),Z1490,Z1490⟩,Z2657,(R Z3903 u84 84)⟩,⟨⟨(R u71 Z736 71),(R Z5385 u90 90),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u44 Z1826 44),Z7029,(R u44 Z1826 44),(R u44 Z1826 44)⟩,(R (R Z2873 u120 120) u127 127),(R Z4455 u96 96)⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u84 84),(R Z4897 u127 127),(R (R Z188 u66 66) u84 84),(R (R Z188 u66 66) u84 84)⟩,⟨Z1049,(R (R Z5642 u96 96) u127 127),Z1049,Z1049⟩,⟨(R u121 Z2123 121),Z7383,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3449⟩,⟨⟨(R u1 Z389 1),(R (R (R Z5085 u84 84) u90 90) u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1201,(R (R Z5815 u120 120) u127 127),Z1201,Z1201⟩,⟨(R u112 Z2434 112),(R Z7717 u99 99),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3753⟩,⟨⟨(R Z598 u108 108),(R Z5275 u124 124),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1553,Z6884,Z1553,Z1553⟩,Z2675,(R (R Z4137 u84 84) u96 96)⟩,⟨⟨Z785,(R (R Z5410 u90 90) u124 124),Z785,Z785⟩,⟨Z1897,Z7077,Z1897,Z1897⟩,(R u57 Z2941 57),(R Z4619 u127 127)⟩⟩,⟨⟨⟨Z293,(R Z4938 u90 90),Z293,Z293⟩,⟨Z1079,(R Z5671 u127 127),Z1079,Z1079⟩,⟨Z2209,(R Z7472 u99 99),Z2209,Z2209⟩,Z3517⟩,⟨⟨Z461,(R Z5132 u84 84),Z461,Z461⟩,⟨(R u121 Z1280 121),(R Z6724 u99 99),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2541 121),(R Z7777 u99 99),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3805⟩,⟨⟨(R Z649 u69 69),(R Z5336 u90 90),(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R u1 Z1672 1),Z6905,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R (R (R Z2718 u84 84) u120 120) u124 124),Z4223⟩,⟨⟨(R u65 Z845 65),(R (R Z5518 u96 96) u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1954,Z7179,Z1954,Z1954⟩,(R u57 Z3030 57),(R Z4785 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4835 u96 96) u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z917,(R (R Z5597 u96 96) u127 127),Z917,Z917⟩,⟨(R u71 Z2023 71),(R Z7251 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3359⟩,⟨⟨(R u71 Z329 71),(R Z4983 u96 96),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1139 7),(R (R Z5751 u120 120) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R u44 Z2267 44) u48 48),(R Z7591 u28 28),(R (R u44 Z2267 44) u48 48),(R (R u44 Z2267 44) u48 48)⟩,Z3647⟩,⟨⟨(R u91 Z529 91),(R Z5197 u90 90),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R u91 Z1390 91),Z6795,(R u91 Z1390 91),(R u91 Z1390 91)⟩,Z2620,Z3861⟩,⟨⟨Z705,(R (R Z5361 u90 90) u124 124),Z705,Z705⟩,⟨(R u98 (R Z1762 u66 66) 98),Z6977,(R u98 (R Z1762 u66 66) 98),(R u98 (R Z1762 u66 66) 98)⟩,Z2828,(R (R Z4310 u90 90) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4867 u127 127),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z982,(R Z5621 u96 96),Z982,Z982⟩,⟨(R u112 Z2071 112),(R Z7300 u99 99),(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3420⟩,⟨⟨(R u71 Z361 71),(R Z5069 u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1175 71),(R (R Z5787 u120 120) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2413,Z7680,Z2413,Z2413⟩,Z3710⟩,⟨⟨Z573,(R Z5239 u96 96),Z573,Z573⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z6841 u28 28) u99 99),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,(R Z2663 u99 99),(R Z3998 u96 96)⟩,⟨⟨(R u71 Z745 71),(R (R Z5389 u90 90) u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u44 Z1836 44),Z7038,(R u44 Z1836 44),(R u44 Z1836 44)⟩,(R Z2877 u127 127),(R (R Z4463 u96 96) u124 124)⟩⟩,⟨⟨⟨(R Z192 u84 84),(R (R Z4903 u124 124) u127 127),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1054,(R (R Z5646 u96 96) u127 127),Z1054,Z1054⟩,⟨Z2131,(R Z7427 u99 99),Z2131,Z2131⟩,Z3472⟩,⟨⟨(R u65 Z418 65),(R Z5105 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1207,(R Z5854 u120 120),Z1207,Z1207⟩,⟨(R u128 (R u112 Z2488 112) 128),Z7725,(R u128 (R u112 Z2488 112) 128),(R u128 (R u112 Z2488 112) 128)⟩,Z3763⟩,⟨⟨Z621,Z5303,Z621,Z621⟩,⟨Z1563,Z6888,Z1563,Z1563⟩,Z2680,(R (R Z4178 u84 84) u120 120)⟩,⟨⟨(R u112 Z797 112),(R (R Z5414 u90 90) u127 127),(R u112 Z797 112),(R u112 Z797 112)⟩,⟨Z1905,(R Z7132 u28 28),Z1905,Z1905⟩,(R u121 Z2955 121),(R Z4751 u84 84)⟩⟩,⟨⟨⟨(R u7 Z304 7),(R Z4942 u90 90),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u30 Z1087 30),Z5693,(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R (R Z2237 u99 99) u108 108),Z7488,(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,Z3524⟩,⟨⟨Z473,(R (R Z5136 u84 84) u124 124),Z473,Z473⟩,⟨(R u91 Z1369 91),Z6743,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R u121 Z2548 121),(R Z7821 u99 99),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3818⟩,⟨⟨Z654,(R (R Z5340 u90 90) u96 96),Z654,Z654⟩,⟨(R u98 (R u65 Z1694 65) 98),Z6912,(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,(R (R Z2740 u54 54) u61 61),(R (R Z4262 u90 90) u96 96)⟩,⟨⟨(R u65 Z853 65),Z5523,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1977,Z7193,Z1977,Z1977⟩,(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z4789 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4796 u90 90) u120 120),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z875,Z5553,Z875,Z875⟩,⟨(R u7 Z1990 7),(R Z7217 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3318⟩,⟨⟨(R u7 Z312 7),(R Z4948 u90 90),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1108,(R Z5700 u124 124),Z1108,Z1108⟩,⟨(R u44 Z2244 44),(R Z7512 u28 28),(R u44 Z2244 44),(R u44 Z2244 44)⟩,Z3564⟩,⟨⟨(R (R Z491 u66 66) u90 90),(R (R Z5162 u84 84) u120 120),(R (R Z491 u66 66) u90 90),(R (R Z491 u66 66) u90 90)⟩,⟨(R u91 Z1376 91),(R Z6754 u28 28),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R (R (R Z2581 u34 34) u54 54) u58 58),Z7835,(R (R (R Z2581 u34 34) u54 54) u58 58),(R (R (R Z2581 u34 34) u54 54) u58 58)⟩,Z3828⟩,⟨⟨(R u30 Z666 30),(R (R Z5346 u90 90) u96 96),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨(R u98 Z1740 98),Z6927,(R u98 Z1740 98),(R u98 Z1740 98)⟩,Z2758,(R Z4278 u90 90)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z4840,(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨(R Z943 u27 27),(R (R Z5606 u96 96) u124 124),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z2042,(R Z7272 u99 99),Z2042,Z2042⟩,Z3378⟩,⟨⟨Z334,(R (R Z4989 u96 96) u124 124),Z334,Z334⟩,⟨(R u7 Z1148 7),(R Z5759 u124 124),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z7613 u99 99),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3670⟩,⟨⟨Z546,(R Z5203 u90 90),Z546,Z546⟩,⟨Z1447,Z6807,Z1447,Z1447⟩,Z2635,Z3875⟩,⟨⟨(R u7 Z716 7),(R Z5373 u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1789,(R Z6996 u28 28),Z1789,Z1789⟩,Z2838,(R Z4429 u96 96)⟩⟩,⟨⟨⟨Z161,(R Z4874 u124 124),Z161,Z161⟩,⟨(R Z995 u28 28),(R Z5628 u96 96),(R Z995 u28 28),(R Z995 u28 28)⟩,⟨(R u57 Z2089 57),(R Z7343 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3428⟩,⟨⟨(R u71 Z366 71),(R (R Z5076 u84 84) u90 90),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1189,Z5807,Z1189,Z1189⟩,⟨(R Z2425 u48 48),(R Z7696 u28 28),(R Z2425 u48 48),(R Z2425 u48 48)⟩,Z3733⟩,⟨⟨Z583,(R (R Z5245 u96 96) u124 124),Z583,Z583⟩,⟨(R u62 (R u30 Z1510 30) 62),(R Z6864 u99 99),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,Z2668,(R Z4058 u90 90)⟩,⟨⟨Z754,(R (R Z5395 u90 90) u124 124),Z754,Z754⟩,⟨(R u98 Z1860 98),Z7059,(R u98 Z1860 98),(R u98 Z1860 98)⟩,(R (R Z2899 u54 54) u64 64),(R Z4577 u120 120)⟩⟩,⟨⟨⟨Z247,(R Z4917 u84 84),Z247,Z247⟩,⟨Z1067,(R (R (R Z5651 u96 96) u120 120) u127 127),Z1067,Z1067⟩,⟨Z2189,Z7441,Z2189,Z2189⟩,Z3501⟩,⟨⟨(R u65 Z428 65),(R (R Z5118 u84 84) u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R Z1233 u84 84) u96 96) u120 120),(R (R Z5866 u120 120) u124 124),(R (R (R Z1233 u84 84) u96 96) u120 120),(R (R (R Z1233 u84 84) u96 96) u120 120)⟩,⟨Z2507,(R (R Z7753 u28 28) u99 99),Z2507,Z2507⟩,Z3783⟩,⟨⟨Z631,(R Z5328 u90 90),Z631,Z631⟩,⟨(R (R Z1603 u96 96) u127 127),(R Z6894 u99 99),(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,Z2685,(R Z4191 u90 90)⟩,⟨⟨(R u1 Z814 1),(R Z5510 u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1922 u69 69),(R Z7156 u99 99),(R Z1922 u69 69),(R Z1922 u69 69)⟩,(R u121 Z2963 121),(R Z4768 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4816,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z887,(R Z5588 u96 96),Z887,Z887⟩,⟨(R u7 Z1996 7),(R Z7238 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3328⟩,⟨⟨(R u7 Z317 7),(R Z4966 u96 96),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1126 u94 94) u118 118),(R (R Z5705 u120 120) u124 124),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u44 Z2251 44),(R Z7547 u99 99),(R u44 Z2251 44),(R u44 Z2251 44)⟩,Z3613⟩,⟨⟨(R Z517 u27 27),(R (R Z5181 u84 84) u124 124),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u91 Z1381 91),Z6762,(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R (R (R Z2586 u34 34) u54 54) u58 58),Z3833⟩,⟨⟨Z683,(R (R (R Z5350 u90 90) u96 96) u124 124),Z683,Z683⟩,⟨(R u98 Z1746 98),Z6937,(R u98 Z1746 98),(R u98 Z1746 98)⟩,(R (R Z2767 u118 118) u125 125),(R Z4295 u90 90)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4850,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z966 u84 84),(R Z5612 u96 96),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z2054 u48 48),Z7278,(R Z2054 u48 48),(R Z2054 u48 48)⟩,Z3385⟩,⟨⟨(R u7 Z338 7),(R (R Z5055 u120 120) u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1163 71),(R Z5780 u120 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2336,Z7642,Z2336,Z2336⟩,Z3689⟩,⟨⟨Z551,(R (R Z5207 u90 90) u127 127),Z551,Z551⟩,⟨Z1484,Z6816,Z1484,Z1484⟩,Z2646,Z3883⟩,⟨⟨(R u7 Z723 7),(R (R Z5380 u90 90) u124 124),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u44 Z1823 44),(R Z7019 u99 99),(R u44 Z1823 44),(R u44 Z1823 44)⟩,Z2863,(R Z4445 u96 96)⟩⟩,⟨⟨⟨Z165,Z4890,Z165,Z165⟩,⟨Z1046,(R Z5639 u96 96),Z1046,Z1046⟩,⟨(R u121 Z2117 121),Z7365,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3445⟩,⟨⟨(R u71 Z370 71),(R (R Z5082 u84 84) u90 90),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1197,(R Z5812 u124 124),Z1197,Z1197⟩,⟨(R u112 Z2429 112),(R Z7713 u99 99),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3739⟩,⟨⟨(R Z594 u108 108),Z5264,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R u62 (R u30 Z1518 30) 62),Z6875,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,Z2672,Z4086⟩,⟨⟨(R Z780 u48 48),(R (R Z5407 u90 90) u127 127),(R Z780 u48 48),(R Z780 u48 48)⟩,⟨Z1879,Z7071,Z1879,Z1879⟩,(R (R Z2904 u54 54) u64 64),(R Z4610 u120 120)⟩⟩,⟨⟨⟨Z271,Z4928,Z271,Z271⟩,⟨Z1076,Z5663,Z1076,Z1076⟩,⟨Z2200,(R Z7454 u99 99),Z2200,Z2200⟩,Z3508⟩,⟨⟨Z440,(R (R (R Z5124 u84 84) u96 96) u120 120),Z440,Z440⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R (R Z5872 u120 120) u124 124) u127 127),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u57 Z2518 57),(R Z7761 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3789⟩,⟨⟨Z644,(R Z5332 u90 90),Z644,Z644⟩,⟨(R u30 Z1620 30),Z6899,(R u30 Z1620 30),(R u30 Z1620 30)⟩,(R (R Z2713 u120 120) u124 124),Z4211⟩,⟨⟨(R u1 Z827 1),(R Z5515 u96 96),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R (R (R Z1945 u34 34) u46 46) u54 54),Z7173,(R (R (R Z1945 u34 34) u46 46) u54 54),(R (R (R Z1945 u34 34) u46 46) u54 54)⟩,(R u57 Z3020 57),Z4775⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4828 u96 96),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R (R Z914 u66 66) u84 84) u90 90),(R Z5594 u96 96),(R (R (R Z914 u66 66) u84 84) u90 90),(R (R (R Z914 u66 66) u84 84) u90 90)⟩,⟨(R u71 Z2013 71),Z7246,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3353⟩,⟨⟨(R u71 Z322 71),(R Z4980 u96 96),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1132 7),(R Z5746 u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u44 Z2258 44),Z7586,(R u44 Z2258 44),(R u44 Z2258 44)⟩,Z3642⟩,⟨⟨Z523,(R Z5194 u90 90),Z523,Z523⟩,⟨(R u91 Z1387 91),(R Z6786 u99 99),(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R (R Z2608 u118 118) u122 122),Z3858⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z5357 u90 90),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u98 Z1755 98),(R Z6961 u28 28),(R u98 Z1755 98),(R u98 Z1755 98)⟩,Z2825,(R (R Z4305 u90 90) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4864,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z976,(R (R Z5616 u96 96) u127 127),Z976,Z976⟩,⟨(R u112 Z2061 112),Z7292,(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3412⟩,⟨⟨(R u7 Z342 7),(R Z5061 u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1171 71),(R Z5784 u124 124),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z7671 u99 99),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3694⟩,⟨⟨(R u44 Z559 44),(R Z5236 u96 96),(R u44 Z559 44),(R u44 Z559 44)⟩,⟨(R (R Z1495 u94 94) u125 125),Z6834,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,(R Z2660 u99 99),(R Z3923 u96 96)⟩,⟨⟨(R u71 Z739 71),(R Z5386 u90 90),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u44 Z1827 44),Z7030,(R u44 Z1827 44),(R u44 Z1827 44)⟩,(R Z2874 u120 120),(R (R Z4458 u96 96) u120 120)⟩⟩,⟨⟨⟨(R Z189 u66 66),(R Z4900 u127 127),(R Z189 u66 66),(R Z189 u66 66)⟩,⟨Z1050,(R Z5643 u96 96),Z1050,Z1050⟩,⟨(R u121 Z2125 121),(R Z7404 u99 99),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3469⟩,⟨⟨(R u1 Z392 1),(R (R (R Z5086 u84 84) u90 90) u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1203,(R Z5825 u120 120),Z1203,Z1203⟩,⟨Z2438,Z7718,Z2438,Z2438⟩,Z3754⟩,⟨⟨Z599,(R Z5282 u120 120),Z599,Z599⟩,⟨Z1555,Z6885,Z1555,Z1555⟩,Z2677,(R (R Z4138 u84 84) u96 96)⟩,⟨⟨(R u112 Z788 112),(R (R Z5411 u90 90) u127 127),(R u112 Z788 112),(R u112 Z788 112)⟩,⟨Z1899,Z7080,Z1899,Z1899⟩,(R u57 Z2945 57),Z4734⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),(R (R Z4939 u90 90) u96 96),(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R u30 Z1081 30),(R Z5677 u120 120),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨Z2228,Z7474,Z2228,Z2228⟩,Z3519⟩,⟨⟨Z462,(R Z5133 u84 84),Z462,Z462⟩,⟨(R u30 Z1293 30),Z6726,(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨(R u121 Z2542 121),(R Z7780 u99 99),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3806⟩,⟨⟨(R Z651 u69 69),(R (R Z5337 u90 90) u120 120),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R u1 Z1674 1),Z6906,(R u1 Z1674 1),(R u1 Z1674 1)⟩,Z2719,(R Z4250 u127 127)⟩,⟨⟨(R u65 Z847 65),(R (R Z5519 u96 96) u124 124),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u98 Z1957 98),Z7183,(R u98 Z1957 98),(R u98 Z1957 98)⟩,(R u121 Z3058 121),(R (R Z4786 u90 90) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4836 u96 96) u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z938 u27 27),(R Z5599 u96 96),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R Z2024 u99 99),(R Z7252 u28 28),(R Z2024 u99 99),(R Z2024 u99 99)⟩,Z3372⟩,⟨⟨(R u71 Z330 71),(R Z4985 u96 96),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1141 7),Z5755,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2295,(R Z7592 u28 28),Z2295,Z2295⟩,Z3649⟩,⟨⟨(R u91 Z531 91),(R Z5198 u90 90),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R u91 Z1391 91),(R Z6796 u28 28),(R u91 Z1391 91),(R u91 Z1391 91)⟩,Z2623,Z3862⟩,⟨⟨(R u7 Z707 7),(R (R Z5362 u90 90) u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u98 (R Z1763 u66 66) 98),(R Z6985 u99 99),(R u98 (R Z1763 u66 66) 98),(R u98 (R Z1763 u66 66) 98)⟩,Z2830,(R (R Z4311 u90 90) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4870,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z983,(R (R Z5622 u96 96) u120 120),Z983,Z983⟩,⟨(R u112 Z2074 112),Z7302,(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3422⟩,⟨⟨(R u71 Z362 71),(R (R Z5070 u84 84) u120 120),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1182,(R (R Z5788 u124 124) u127 127),Z1182,Z1182⟩,⟨Z2415,(R (R Z7690 u28 28) u99 99),Z2415,Z2415⟩,Z3725⟩,⟨⟨Z574,(R Z5241 u96 96),Z574,Z574⟩,⟨(R Z1499 u125 125),(R Z6843 u28 28),(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R Z2664 u99 99),Z4010⟩,⟨⟨(R u71 Z746 71),(R Z5391 u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1837,Z7042,Z1837,Z1837⟩,Z2884,(R (R Z4466 u96 96) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4905 u84 84) u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1056,(R (R Z5647 u96 96) u120 120),Z1056,Z1056⟩,⟨Z2136,Z7429,Z2136,Z2136⟩,Z3475⟩,⟨⟨(R u65 Z421 65),(R Z5106 u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1229 u84 84) u96 96),(R Z5855 u124 124),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R u112 Z2489 112),Z7726,(R u112 Z2489 112),(R u112 Z2489 112)⟩,Z3775⟩,⟨⟨Z625,(R Z5306 u127 127),Z625,Z625⟩,⟨(R Z1574 u27 27),Z6889,(R Z1574 u27 27),(R Z1574 u27 27)⟩,Z2681,(R (R Z4182 u84 84) u124 124)⟩,⟨⟨(R u112 Z799 112),(R (R (R Z5415 u90 90) u120 120) u124 124),(R u112 Z799 112),(R u112 Z799 112)⟩,⟨Z1911,(R Z7135 u28 28),Z1911,Z1911⟩,(R u121 Z2956 121),(R (R Z4752 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u7 Z305 7),(R Z4943 u90 90),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1088,(R Z5695 u120 120),Z1088,Z1088⟩,⟨(R Z2238 u108 108),Z7490,(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3545⟩,⟨⟨Z479,(R Z5148 u84 84),Z479,Z479⟩,⟨(R u91 Z1370 91),Z6750,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u121 Z2550 121),(R Z7822 u99 99),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3823⟩,⟨⟨Z657,(R (R Z5341 u90 90) u96 96),Z657,Z657⟩,⟨(R u98 (R u65 Z1695 65) 98),Z6915,(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,(R (R Z2741 u54 54) u61 61),(R (R Z4263 u90 90) u96 96)⟩,⟨⟨(R u65 Z854 65),Z5542,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u7 Z1981 7),(R Z7195 u99 99),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3231,(R Z4790 u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27283 ok27283)
