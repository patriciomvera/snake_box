import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1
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
private def s34895 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 125353654517832) (lf 90117) (lf 90117)) (node (lf 12013887651) (lf 981879282807144492) (lf 12013887651) (lf 12013887651)) (node (lf 7449862223) (lf 981890280339488832) (lf 7449862223) (lf 7449862223)) (node (lf 2056429) (lf 1130507971080994852) (lf 2056429) (lf 2056429))) (node (node (lf 1155085) (lf 83567716024344) (lf 1155085) (lf 1155085)) (node (lf 95119232770189) (lf 864790092957876276) (lf 95119232770189) (lf 95119232770189)) (node (lf 123709622493337) (lf 1035940072937799756) (lf 123709622493337) (lf 123709622493337)) (node (lf 3244331) (lf 1130525565414785092) (lf 3244331) (lf 3244331))) (node (node (lf 83418980732527781374738436) (lf 810733699665920028) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1499317) (lf 864791188845625398) (lf 1499317) (lf 1499317)) (node (lf 9003074085041039229092) (lf 134699301601288) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3375473) (lf 8560054939110678544396) (lf 3375473) (lf 3375473))) (node (node (lf 711654513434574986) (lf 8486484144393913319452) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 1613893) (lf 954875276826345530) (lf 1613893) (lf 1613893)) (node (lf 69826572574767) (lf 1103512760522489876) (lf 69826572574767) (lf 69826572574767)) (node (lf 819754091852234763) (lf 7453367404769078444074) (lf 819754091852234763) (lf 819754091852234763)))) (node (node (node (lf 1335435) (lf 1080990361923141643) (lf 1335435) (lf 1335435)) (node (lf 15369347237) (lf 981879283881033772) (lf 15369347237) (lf 15369347237)) (node (lf 1728707) (lf 105561572851776) (lf 1728707) (lf 1728707)) (node (lf 3293443) (lf 1130511269750145062) (lf 3293443) (lf 3293443))) (node (node (lf 7527046286980775231620) (lf 864774699795087384) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 4228243495) (lf 918833287144243252) (lf 4228243495) (lf 4228243495)) (node (lf 15101305045) (lf 1080980467258097748) (lf 15101305045) (lf 15101305045)) (node (lf 3506497) (lf 1103512765085892696) (lf 3506497) (lf 3506497))) (node (node (lf 6641530511650192507012) (lf 8486322014807327686684) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 4228341787) (lf 1035927976699035702) (lf 4228341787) (lf 4228341787)) (node (lf 15638257831) (lf 1103463281961631756) (lf 15638257831) (lf 15638257831)) (node (lf 3539321) (lf 882786895388737556) (lf 3539321) (lf 3539321))) (node (node (lf 121506572230797) (lf 1035913684658733084) (lf 121506572230797) (lf 121506572230797)) (node (lf 1026932878448541828) (lf 1117012562409111610) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 202317723664432) (lf 1130522263792844822) (lf 202317723664432) (lf 202317723664432)) (node (lf 1080962874132037643) (lf 8781695118660283990078) (lf 1080962874132037643) (lf 1080962874132037643)))) (node (node (node (lf 9463472261) (lf 8486204919017992585240) (lf 9463472261) (lf 9463472261)) (node (lf 15503646887) (lf 7527091336166825705524) (lf 15503646887) (lf 15503646887)) (node (lf 9003002018649834406036) (lf 116556688949320) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3244301) (lf 1103503965905731626) (lf 3244301) (lf 3244301))) (node (node (lf 1433759) (lf 8486457120597125791768) (lf 1433759) (lf 1433759)) (node (lf 11216124826914795126800) (lf 981883683269722164) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 15101321375) (lf 8855473108646722584676) (lf 15101321375) (lf 15101321375)) (node (lf 3424597) (lf 972852292208558088) (lf 3424597) (lf 3424597))) (node (node (lf 12282224791) (lf 864776895194464284) (lf 12282224791) (lf 12282224791)) (node (lf 35738356244535) (lf 8486529194683838267446) (lf 35738356244535) (lf 35738356244535)) (node (lf 66527500738633) (lf 1130507969470382092) (lf 66527500738633) (lf 66527500738633)) (node (lf 810733704162213916) (lf 7969849206241004863510) (lf 810733704162213916) (lf 810733704162213916))) (node (node (lf 6375596055) (lf 810742498040643628) (lf 6375596055) (lf 6375596055)) (node (lf 58829174300739) (lf 136347495776314) (lf 58829174300739) (lf 58829174300739)) (node (lf 2023651) (lf 1130514567479771162) (lf 2023651) (lf 2023651)) (lf 116557561364538))) (node (node (node (lf 9739988966106397196292) (lf 810731500642664472) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 90068884532267570048622602) (lf 1026919677798334516) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 66526963769429) (lf 125352782102600) (lf 66526963769429) (lf 66526963769429)) (node (lf 3277083) (lf 134706147213360) (lf 3277083) (lf 3277083))) (node (node (lf 10134659219) (lf 1116976278525526040) (lf 10134659219) (lf 10134659219)) (node (lf 12148170901) (lf 98964503085108) (lf 12148170901) (lf 12148170901)) (node (lf 15369789635) (lf 1103458883646619656) (lf 15369789635) (lf 15369789635)) (node (lf 3539297) (lf 7010429357724455305228) (lf 3539297) (lf 3539297))) (node (node (lf 14563877015) (lf 1080949679992668188) (lf 14563877015) (lf 14563877015)) (node (lf 4362592305) (lf 1026926274868150330) (lf 4362592305) (lf 4362592305)) (node (lf 1630361895557480490) (lf 1103473178103300116) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 94567328596012) (lf 1044946171204288544) (lf 94567328596012) (lf 94567328596012))) (node (node (lf 87045020344130017658339344) (lf 1035922479140782124) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1495237412451287052) (lf 8043699256020504772672) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 8523800679) (lf 138002265882656) (lf 8523800679) (lf 8523800679)) (lf 105562444988480)))) (node (node (node (node (lf 286727) (lf 1035944469373550603) (lf 286727) (lf 286727)) (node (lf 55528894341157) (lf 94565114118188) (lf 55528894341157) (lf 55528894341157)) (node (lf 16175079569) (lf 9150593972437638709312) (lf 16175079569) (lf 16175079569)) (node (lf 1941725) (lf 1103503965503078436) (lf 1941725) (lf 1941725))) (node (node (lf 81000834017446539126980612) (lf 83569997725720) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 129753983303844) (lf 1008905279020531764) (lf 129753983303844) (lf 129753983303844)) (node (lf 1558297154224275530) (lf 9150593983432754987092) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3211569) (lf 1103500669518282826) (lf 3211569) (lf 3211569))) (node (node (lf 99516339626131) (lf 8264952078723155656732) (lf 99516339626131) (lf 99516339626131)) (node (lf 2039991) (lf 8265006136212335362102) (lf 2039991) (lf 2039991)) (node (lf 1892455) (lf 1103489669972656136) (lf 1892455) (lf 1892455)) (node (lf 3482023) (lf 7969876222341210996748) (lf 3482023) (lf 3482023))) (node (node (lf 981871590588432522) (lf 8412724189696705167388) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 55530236715013) (lf 1117004865827602490) (lf 55530236715013) (lf 55530236715013)) (node (lf 110620845065368920025317422) (lf 137998775877654) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 864790088797028363) (lf 882809985133166640) (lf 864790088797028363) (lf 864790088797028363)))) (node (node (node (lf 1597603) (lf 136348770959466) (lf 1597603) (lf 1597603)) (node (lf 125906229502117) (lf 9150611975841031946284) (lf 125906229502117) (lf 125906229502117)) (node (lf 48933972369429) (lf 981896874993221704) (lf 48933972369429) (lf 48933972369429)) (node (lf 3482023) (lf 1103503965637296166) (lf 3482023) (lf 3482023))) (node (node (lf 647185) (lf 1008889885857742872) (lf 647185) (lf 647185)) (node (lf 12819226795) (lf 8265096207105371308084) (lf 12819226795) (lf 12819226795)) (node (lf 14832803997) (lf 1035947768177016922) (lf 14832803997) (lf 14832803997)) (node (lf 3457353) (lf 1103512765488545886) (lf 3457353) (lf 3457353))) (node (node (lf 7822230220957683957892) (lf 864776894657544220) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11584834533905444192282) (lf 918834386655871030) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 16040911015) (lf 1103466580496564236) (lf 16040911015) (lf 16040911015)) (node (lf 3359103) (lf 7231979442191768993812) (lf 3359103) (lf 3359103))) (node (node (lf 120956816408716) (lf 9150666010240467468316) (lf 120956816408716) (lf 120956816408716)) (node (lf 1892547) (lf 1080987063388209210) (lf 1892547) (lf 1892547)) (node (lf 974947) (lf 1130531059885998102) (lf 974947) (lf 974947)) (node (lf 98964502642699) (lf 8191327257303536304202) (lf 98964502642699) (lf 98964502642699)))) (node (node (node (lf 10000375941) (lf 702645113209454616) (lf 10000375941) (lf 10000375941)) (node (lf 1368201) (lf 8412535051706494795828) (lf 1368201) (lf 1368201)) (node (lf 1777875) (lf 119853881704520) (lf 1777875) (lf 1777875)) (node (lf 3244303) (lf 1130534359763107882) (lf 3244303) (lf 3244303))) (node (node (lf 2214731789) (lf 954846692342661144) (lf 2214731789) (lf 2214731789)) (node (lf 3691421747) (lf 9150593965840568942644) (lf 3691421747) (lf 3691421747)) (node (lf 193520556818520) (lf 1117018059967381604) (lf 193520556818520) (lf 193520556818520)) (node (lf 3359067) (lf 7231979435594699227144) (lf 3359067) (lf 3359067))) (node (node (lf 13745439023113) (lf 8265006121918684200988) (lf 13745439023113) (lf 13745439023113)) (node (lf 34638576148527) (lf 1035927976967716918) (lf 34638576148527) (lf 34638576148527)) (node (lf 136905372803303) (lf 1130522263121756172) (lf 136905372803303) (lf 136905372803303)) (node (lf 864776894657298439) (lf 765696601867157530) (lf 864776894657298439) (lf 864776894657298439))) (node (node (lf 14966579355) (lf 819749694074175532) (lf 14966579355) (lf 14966579355)) (node (lf 99740291179273090748661770) (lf 136347898544186) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2056371) (lf 1130531060154433562) (lf 2056371) (lf 2056371)) (lf 125353654517818))) (node (node (node (lf 9740205143287027277830) (lf 8486313005409049673752) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 95669055742090) (lf 1116991671687921716) (lf 95669055742090) (lf 95669055742090)) (node (lf 66526426865689) (lf 136347495776328) (lf 66526426865689) (lf 66526426865689)) (node (lf 3244321) (lf 1130514569895690302) (lf 3244321) (lf 3244321))) (node (node (lf 10403111059) (lf 6715389547731715719196) (lf 10403111059) (lf 10403111059)) (node (lf 1499191) (lf 864791188308705334) (lf 1499191) (lf 1499191)) (node (lf 1035953273856082082) (lf 1103464381204840456) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3457381) (lf 8191020978444014092300) (lf 3457381) (lf 3457381))) (node (node (lf 14563877001) (lf 8043699236229295472668) (lf 14563877001) (lf 14563877001)) (node (lf 1441187619047604256) (lf 1116998268757737530) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15906676941) (lf 134700106907668) (lf 15906676941) (lf 15906676941)) (node (lf 954857688331354156) (lf 7969849213937586257956) (lf 954857688331354156) (lf 954857688331354156))) (node (node (lf 1335331) (lf 94566456180780) (lf 1335331) (lf 1335331)) (node (lf 130305886871749) (lf 8855355995265201438784) (lf 130305886871749) (lf 130305886871749)) (node (lf 2040055) (lf 138003608223776) (lf 2040055) (lf 2040055)) (lf 1026926274868150283)))) (node (node (node (node (lf 548883) (lf 119856096428122) (lf 548883) (lf 548883)) (node (lf 10773348927599370608644) (lf 8412634126500250615852) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 16107962512) (lf 9150611986836148224064) (lf 16107962512) (lf 16107962512)) (node (lf 1720444884563640382) (lf 1103512761596231716) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 95118293049477) (lf 864774696171208728) (lf 95118293049477) (lf 95118293049477)) (node (lf 1433647) (lf 1080962874132201524) (lf 1433647) (lf 1433647)) (node (lf 122610245066907) (lf 1026937271729553492) (lf 122610245066907) (lf 122610245066907)) (node (lf 3375413) (lf 1103509465611436106) (lf 3375413) (lf 3375413))) (node (node (lf 117108525703317) (lf 8855247889082935050268) (lf 117108525703317) (lf 117108525703317)) (node (lf 1482905) (lf 8855301946572114755638) (lf 1482905) (lf 1482905)) (node (lf 13208400242012188368994) (lf 1103500665089097736) (lf 13208400242012188368994) (lf 13208400242012188368994)) (node (lf 3506547) (lf 7969669061156398088212) (lf 3506547) (lf 3506547))) (node (node (lf 2214830107) (lf 8486529180390187106332) (lf 2214830107) (lf 2214830107)) (node (lf 125907840311491) (lf 116555346772026) (lf 125907840311491) (lf 125907840311491)) (node (lf 131957436235950) (lf 1130494776001740822) (lf 131957436235950) (lf 131957436235950)) (node (lf 918833289358835764) (lf 1071975465952673840) (lf 918833289358835764) (lf 918833289358835764)))) (node (node (node (lf 1409359877) (lf 6641530511643681980440) (lf 1409359877) (lf 1409359877)) (node (lf 1368103) (lf 1080958476085968940) (lf 1368103) (lf 1368103)) (node (lf 1531272257522515988) (lf 112158642372680) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3178761) (lf 1130534359494672422) (lf 3178761) (lf 3178761))) (node (node (lf 647199) (lf 1080947480969412632) (lf 647199) (lf 647199)) (node (lf 16040583343) (lf 8855392017465150701620) (lf 16040583343) (lf 16040583343)) (node (lf 69825498701903) (lf 119855224012890) (lf 69825498701903) (lf 69825498701903)) (node (lf 3342667) (lf 7010429355525432049672) (lf 3342667) (lf 3342667))) (node (node (lf 10256524826167014998022) (lf 981870486714007580) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 483357) (lf 9150539923744552026166) (lf 483357) (lf 483357)) (node (lf 62129454243941) (lf 1103472078054785036) (lf 62129454243941) (lf 62129454243941)) (node (lf 3473791) (lf 8560172037099036901396) (lf 3473791) (lf 3473791))) (node (node (lf 2214846491) (lf 7084360466799689891884) (lf 2214846491) (lf 2214846491)) (node (lf 57729259970569) (lf 1080989262411497530) (lf 57729259970569) (lf 57729259970569)) (node (lf 679987) (lf 137999044313114) (lf 679987) (lf 679987)) (lf 1026920777309929483))) (node (node (node (lf 13221666949) (lf 774702703623634968) (lf 13221666949) (lf 13221666949)) (node (lf 15637717129) (lf 9150404814656219037748) (lf 15637717129) (lf 15637717129)) (node (lf 2023641) (lf 123152416637000) (lf 2023641) (lf 2023641)) (node (lf 3162391) (lf 138001863180336) (lf 3162391) (lf 3162391))) (node (node (lf 3288604689) (lf 9150593950447406153752) (lf 3288604689) (lf 3288604689)) (node (lf 12148170899) (lf 9150611980239078457396) (lf 12148170899) (lf 12148170899)) (node (lf 15101321433) (lf 1080990361923174502) (lf 15101321433) (lf 15101321433)) (node (lf 3490139) (lf 8560262102494514708488) (lf 3490139) (lf 3490139))) (node (node (lf 18143619751945) (lf 9150449837458353291292) (lf 18143619751945) (lf 18143619751945)) (node (lf 106115691372719) (lf 100064014712886) (lf 106115691372719) (lf 106115691372719)) (node (lf 16175145189) (lf 1103512759985618956) (lf 16175145189) (lf 16175145189)) (node (lf 1035913683047514123) (lf 1044919782924877850) (lf 1035913683047514123) (lf 1035913683047514123))) (node (node (lf 999903581552459926) (lf 819749698637578284) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 981896882577490058) (lf 1008911876090298432) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 9224480056518695862450) (lf 134701314785312) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 9329000506))) (node (node (node (lf 106507) (lf 810731504266543128) (lf 106507) (lf 106507)) (node (lf 26941055131685) (lf 7822284277342989189172) (lf 26941055131685) (lf 26941055131685)) (node (lf 66526426767385) (lf 954875278302806092) (lf 66526426767385) (lf 66526426767385)) (node (lf 3227941) (lf 1103509464806129726) (lf 3227941) (lf 3227941))) (node (node (lf 14161240211) (lf 7527046286976412385308) (lf 14161240211) (lf 14161240211)) (node (lf 11437512780695877238806) (lf 981884780365168694) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1603338648727339076) (lf 134699301470216) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3391851) (lf 7010456379322219577356) (lf 3391851) (lf 3391851))) (node (node (lf 50031738724379) (lf 9150503880653881835548) (lf 50031738724379) (lf 50031738724379)) (node (lf 1614019) (lf 119852807815226) (lf 1614019) (lf 1614019)) (node (lf 1957999) (lf 1103489670777962516) (lf 1957999) (lf 1957999)) (node (lf 1026915282369413164) (lf 7969903257133114802212) (lf 1026915282369413164) (lf 1026915282369413164))) (node (node (lf 6644097059) (lf 8412580083304722071596) (lf 6644097059) (lf 6644097059)) (node (lf 15906480325) (lf 954868681233039424) (lf 15906480325) (lf 15906480325)) (node (lf 2039929) (lf 138004682096672) (lf 2039929) (lf 2039929)) (lf 105562445267008)))) (node (node (node (node (lf 1204357) (lf 1080989264223535204) (lf 1204357) (lf 1204357)) (node (lf 125905692565667) (lf 8265096202707324796972) (lf 125905692565667) (lf 125905692565667)) (node (lf 14698586323) (lf 9150620994035402981440) (lf 14698586323) (lf 14698586323)) (node (lf 3195139) (lf 137999849750566) (lf 3195139) (lf 3195139))) (node (node (lf 6346382602072256233604) (lf 8265006119719660945432) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 7449485359) (lf 8043699249423435006004) (lf 7449485359) (lf 7449485359)) (node (lf 15101305051) (lf 1080980466318524500) (lf 15101305051) (lf 15101305051)) (node (lf 3522871) (lf 1103503968992739416) (lf 3522871) (lf 3522871))) (node (node (lf 99516339626117) (lf 7084369465202851627036) (lf 99516339626117) (lf 99516339626117)) (node (lf 16711688345) (lf 954863182198407222) (lf 16711688345) (lf 16711688345)) (node (lf 135805726957799) (lf 1103509461182251016) (lf 135805726957799) (lf 135805726957799)) (node (lf 3424633) (lf 7453178241490100633620) (lf 3424633) (lf 3424633))) (node (node (lf 2214830101) (lf 1026906485403975708) (lf 2214830101) (lf 2214830101)) (node (lf 125907840311429) (lf 1008926169741606970) (lf 125907840311429) (lf 125907840311429)) (node (lf 1974385) (lf 1130507970141470742) (lf 1974385) (lf 1974385)) (node (lf 1026919680415924276) (lf 7969903271426765963326) (lf 1026919680415924276) (lf 1026919680415924276)))) (node (node (node (lf 2483134469) (lf 702645109585575960) (lf 2483134469) (lf 2483134469)) (node (lf 88859811120685952352403462) (lf 1080958477025542188) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 121510599237829) (lf 1035944469373550664) (lf 121510599237829) (lf 121510599237829)) (node (lf 3293449) (lf 1130507971483648042) (lf 3293449) (lf 3293449))) (node (node (lf 1302673) (lf 8412634115505134338072) (lf 1302673) (lf 1302673)) (node (lf 62126769446957) (lf 8486484157588052852788) (lf 62126769446957) (lf 62126769446957)) (node (lf 105785658228184424664121374) (lf 1117015860944126048) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3457357) (lf 7969669054559328321544) (lf 3457357) (lf 3457357))) (node (node (lf 10256632915856606773254) (lf 85769020981276) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 434221) (lf 8412724203990356328502) (lf 434221) (lf 434221)) (node (lf 62129454243913) (lf 1103475376589717516) (lf 62129454243913) (lf 62129454243913)) (node (lf 83572212432920) (lf 882787994900365334) (lf 83572212432920) (lf 83572212432920))) (node (node (lf 2080595991) (lf 8043591158634331406380) (lf 2080595991) (lf 2080595991)) (node (lf 12101532535098123517960) (lf 1080990361923141690) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 2007267) (lf 137999044444186) (lf 2007267) (lf 2007267)) (lf 105562444922938))) (node (node (node (lf 188423) (lf 9150359763266782461976) (lf 188423) (lf 188423)) (node (lf 58827831877675) (lf 918833285130829876) (lf 58827831877675) (lf 58827831877675)) (node (lf 2023575) (lf 1035953265466703944) (lf 2023575) (lf 2023575)) (node (lf 3293463) (lf 134705073340464) (lf 3293463) (lf 3293463))) (node (node (lf 1204243) (lf 1026904286380720152) (lf 1204243) (lf 1204243)) (node (lf 1482805) (lf 9150620987438333214772) (lf 1482805) (lf 1482805)) (node (lf 6913040483) (lf 1117019159881777254) (lf 6913040483) (lf 6913040483)) (node (lf 3408225) (lf 6051198665889813790732) (lf 3408225) (lf 3408225))) (node (node (lf 10330573015638421438472) (lf 1008892084880998428) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 105565935485086) (lf 918839882200645690) (lf 105565935485086) (lf 105565935485086)) (node (lf 61030076604459) (lf 134700106776596) (lf 61030076604459) (lf 61030076604459)) (node (lf 1116978478823964700) (lf 882809985133166624) (lf 1116978478823964700) (lf 1116978478823964700))) (node (node (lf 53330676293661) (lf 954857684640153644) (lf 53330676293661) (lf 53330676293661)) (node (lf 1679437) (lf 1080969471201968192) (lf 1679437) (lf 1679437)) (node (lf 2007221) (lf 16844718112) (lf 2007221) (lf 2007221)) (lf 8456192011))) (node (node (node (lf 1155211) (lf 7822239225953552613400) (lf 1155211) (lf 1155211)) (node (lf 24741897609229) (lf 8486367063997741006900) (lf 24741897609229) (lf 24741897609229)) (node (lf 14564368537) (lf 8855464088253328293964) (lf 14564368537) (lf 14564368537)) (node (lf 3260711) (lf 1130514570298343492) (lf 3260711) (lf 3260711))) (node (node (lf 46731190542357) (lf 9150359765465805717532) (lf 46731190542357) (lf 46731190542357)) (node (lf 12282290327) (lf 100062672142390) (lf 12282290327) (lf 12282290327)) (node (lf 128108474425541) (lf 1103473177297993736) (lf 128108474425541) (lf 128108474425541)) (node (lf 3162479) (lf 855760899175350284) (lf 3162479) (lf 3162479))) (node (node (lf 85232590831888008332066826) (lf 8855392004271011168284) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1663171) (lf 7114129466) (lf 1663171) (lf 1663171)) (node (lf 62129856929839) (lf 1103503964429336596) (lf 62129856929839) (lf 62129856929839)) (node (lf 1080958476085461003) (lf 7969876236634862157862) (lf 1080958476085461003) (lf 1080958476085461003))) (node (node (lf 15235063971) (lf 9150449846254446313516) (lf 15235063971) (lf 15235063971)) (node (lf 130305886822541) (lf 8265123235300205346880) (lf 130305886822541) (lf 130305886822541)) (node (lf 206716307046488) (lf 1130496975964553252) (lf 206716307046488) (lf 206716307046488)) (lf 105562445430848))))) (node (node (node (node (node (lf 155653) (lf 126450682888203) (lf 155653) (lf 155653)) (node (lf 15235113123) (lf 1008900880974020652) (lf 15235113123) (lf 15235113123)) (node (lf 16175079629) (lf 8412724209487914467392) (lf 16175079629) (lf 16175079629)) (node (lf 2056413) (lf 1103489671851704356) (lf 2056413) (lf 2056413))) (node (node (lf 42334217805837) (lf 954846689523875864) (lf 42334217805837) (lf 42334217805837)) (node (lf 130303739125901) (lf 918833285130944564) (lf 130303739125901) (lf 130303739125901)) (node (lf 1117015867454554264) (lf 981901274113589332) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3260715) (lf 1103509465208782916) (lf 3260715) (lf 3260715))) (node (node (lf 86321931657363) (lf 7527082315773431414812) (lf 86321931657363) (lf 86321931657363)) (node (lf 1581239) (lf 7527136373262611120182) (lf 1581239) (lf 1581239)) (node (lf 9003056068993060733092) (lf 137997836484616) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3408241) (lf 1044912086343614476) (lf 3408241) (lf 3408241))) (node (node (lf 8043492070650799079562) (lf 8855419025868775440412) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 46734412161093) (lf 1035940071326974010) (lf 46734412161093) (lf 46734412161093)) (node (lf 69826438324327) (lf 1130534358286712852) (lf 69826438324327) (lf 69826438324327)) (node (lf 819754097556504628) (lf 7969876238833885413418) (lf 819754097556504628) (lf 819754097556504628)))) (node (node (node (lf 1597579) (lf 1117019159478976523) (lf 1597579) (lf 1597579)) (node (lf 12148056197) (lf 9150566939844758159404) (lf 12148056197) (lf 12148056197)) (node (lf 1728659) (lf 9150666030031676768320) (lf 1728659) (lf 1728659)) (node (lf 3318163) (lf 1130514568285077542) (lf 3318163) (lf 3318163))) (node (node (lf 139275) (lf 918817891968155672) (lf 139275) (lf 139275)) (node (lf 7449468967) (lf 8855355988668131672116) (lf 7449468967) (lf 7449468967)) (node (lf 15101305037) (lf 1117009264277127252) (lf 15101305037) (lf 15101305037)) (node (lf 3547567) (lf 1130534362850115672) (lf 3547567) (lf 3547567))) (node (node (lf 7822122132367603810436) (lf 819740901202378780) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 3959775259) (lf 1080963973643829302) (lf 3959775259) (lf 3959775259)) (node (lf 16040911075) (lf 1130484879725854732) (lf 16040911075) (lf 16040911075)) (node (lf 3187075) (lf 909808493555613716) (lf 3187075) (lf 3187075))) (node (node (lf 121506572181645) (lf 1080949679992946716) (lf 121506572181645) (lf 121506572181645)) (node (lf 1026937276495052932) (lf 119855223881786) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16175194345) (lf 1103503964563554326) (lf 16175194345) (lf 16175194345)) (node (lf 1080962875944468532) (lf 7969903274725300846660) (lf 1080962875944468532) (lf 1080962875944468532)))) (node (node (node (lf 10000343173) (lf 702645111867277336) (lf 10000343173) (lf 10000343173)) (node (lf 1035927981531652258) (lf 7822239241346715402292) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 9002984002601856041108) (lf 1008926169741606984) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3260685) (lf 1130525563669954602) (lf 3260685) (lf 3260685))) (node (node (lf 95668115996810) (lf 954846691000483864) (lf 95668115996810) (lf 95668115996810)) (node (lf 91882494649641645491191824) (lf 8412724202890844700724) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 123160269373598) (lf 9150621013826612281444) (lf 123160269373598) (lf 123160269373598)) (node (lf 3473749) (lf 1044909887320227848) (lf 3473749) (lf 3473749))) (node (node (lf 819742003801809042) (lf 7527136358968959959068) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 35738356244527) (lf 1026920777712959542) (lf 35738356244527) (lf 35738356244527)) (node (lf 66528037642313) (lf 1103489670241091596) (lf 66528037642313) (lf 66528037642313)) (node (lf 85765799510023) (lf 8560145016600784257046) (lf 85765799510023) (lf 85765799510023))) (node (node (lf 6375858207) (lf 8855247897879028072492) (lf 6375858207) (lf 6375858207)) (node (lf 58829979639883) (lf 8456585274) (lf 58829979639883) (lf 58829979639883)) (node (lf 2023603) (lf 1130522264061280282) (lf 2023603) (lf 2023603)) (lf 119856096297018))) (node (node (node (lf 79791760533807327459983364) (lf 7822230218754297856024) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 90068884532267569981440010) (lf 1035926877187293236) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 53332287332377) (lf 1080990361923141704) (lf 53332287332377) (lf 53332287332377)) (node (lf 3522845) (lf 138004682096688) (lf 3522845) (lf 3522845))) (node (node (lf 10403094675) (lf 9150666008041444212760) (lf 10403094675) (lf 10403094675)) (node (lf 99517816152213) (lf 9150666023434607001652) (lf 99517816152213) (lf 99517816152213)) (node (lf 15369789603) (lf 1130480481410842632) (lf 15369789603) (lf 15369789603)) (node (lf 3375461) (lf 7231790286609372577804) (lf 3375461) (lf 3375461))) (node (node (lf 10268876937) (lf 1116978477548503068) (lf 10268876937) (lf 10268876937)) (node (lf 4362592289) (lf 1035933474257109050) (lf 4362592289) (lf 4362592289)) (node (lf 16175177957) (lf 1130494775867523092) (lf 16175177957) (lf 16175177957)) (node (lf 864785695783780396) (lf 1044953867785797664) (lf 864785695783780396) (lf 864785695783780396))) (node (node (lf 87046200935750735069642768) (lf 94565114003500) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 182524098150412) (lf 8265060184905422045248) (lf 182524098150412) (lf 182524098150412)) (node (lf 8523800631) (lf 134704670638112) (lf 8523800631) (lf 8523800631)) (lf 954868683447631936)))) (node (node (node (node (lf 155659) (lf 1117009265149542484) (lf 155659) (lf 155659)) (node (lf 10773132750418740527108) (lf 1080958476085690412) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 16107962572) (lf 8486529200181396406336) (lf 16107962572) (lf 16107962572)) (node (lf 137455329968348) (lf 1130525563267301412) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 95118293082253) (lf 1080947480969297944) (lf 95118293082253) (lf 95118293082253)) (node (lf 129753983303820) (lf 1026919677798449204) (lf 129753983303820) (lf 129753983303820)) (node (lf 1558297154224275482) (lf 1008922873220038740) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3244337) (lf 1130522267282505802) (lf 3244337) (lf 3244337))) (node (node (lf 117108525670547) (lf 8412526031313100505116) (lf 117108525670547) (lf 117108525670547)) (node (lf 1581237) (lf 8412580088802280210486) (lf 1581237) (lf 1581237)) (node (lf 61029942616103) (lf 1130511267736879112) (lf 61029942616103) (lf 61029942616103)) (node (lf 3506545) (lf 7969903243938975268876) (lf 3506545) (lf 3506545))) (node (node (lf 1286173) (lf 8486511165991677591580) (lf 1286173) (lf 1286173)) (node (lf 55531042086981) (lf 112158642372666) (lf 55531042086981) (lf 55531042086981)) (node (lf 110621361578709332299202606) (lf 1103472078725873686) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (node (lf 98960878764043) (lf 972881979022753840) (lf 98960878764043) (lf 98960878764043)))) (node (node (node (lf 873787397950750852) (lf 1117024658312331376) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 125905692565637) (lf 1035922479409578028) (lf 125905692565637) (lf 125905692565637)) (node (lf 46734814781461) (lf 112157300195400) (lf 46734814781461) (lf 46734814781461)) (node (lf 3514795) (lf 1130525563401519142) (lf 3514795) (lf 3514795))) (node (node (lf 253963) (lf 1026904284635660312) (lf 253963) (lf 253963)) (node (lf 16040452267) (lf 8412670159695316156468) (lf 16040452267) (lf 16040452267)) (node (lf 14832738461) (lf 8855473103149164445786) (lf 14832738461) (lf 14832738461)) (node (lf 3490121) (lf 1130534363252768862) (lf 3490121) (lf 3490121))) (node (node (lf 7822230220957885309060) (lf 85766739279900) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 532539) (lf 918834387998048310) (lf 532539) (lf 532539)) (node (lf 16577781927) (lf 1130488178260787212) (lf 16577781927) (lf 16577781927)) (node (lf 3383707) (lf 7969849205141493235732) (lf 3383707) (lf 3383707))) (node (node (lf 990878240020267148) (lf 1080949680932519964) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1884354) (lf 1117015860944044090) (lf 1884354) (lf 1884354)) (node (lf 974931) (lf 1103512760656707606) (lf 974931) (lf 974931)) (node (lf 100064886734902) (lf 8560262138778398425162) (lf 100064886734902) (lf 100064886734902)))) (node (node (node (lf 11074117765) (lf 6641602569237720039448) (lf 11074117765) (lf 11074117765)) (node (lf 1908903) (lf 8486322028001467220020) (lf 1908903) (lf 1908903)) (node (lf 14564352151) (lf 1080983764853276744) (lf 14564352151) (lf 14564352151)) (node (lf 3260687) (lf 134702925594672) (lf 3260687) (lf 3260687))) (node (node (lf 3288473613) (lf 9150566928849641881624) (lf 3288473613) (lf 3288473613)) (node (lf 3959873587) (lf 8486529193584326639668) (lf 3959873587) (lf 3959873587)) (node (lf 1585320401457315872) (lf 125352782151780) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3391835) (lf 7969849198544423469064) (lf 3391835) (lf 3391835))) (node (node (lf 18143619768329) (lf 8412580074508629049372) (lf 18143619768329) (lf 18143619768329)) (node (lf 69823216705591) (lf 8855473083357955145782) (lf 69823216705591) (lf 69823216705591)) (node (lf 16175145191) (lf 1103503963892465676) (lf 16175145191) (lf 16175145191)) (node (lf 864776899690758172) (lf 855768595756744730) (lf 864776899690758172) (lf 864776899690758172))) (node (node (lf 12819095703) (lf 7084369473998944649260) (lf 12819095703) (lf 12819095703)) (node (lf 99740291233317385855918090) (lf 918839882200711232) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1859795) (lf 1130534358689366042) (lf 1859795) (lf 1859795)) (lf 126450682773515))) (node (node (node (lf 10268778629) (lf 810731502924365848) (lf 10268778629) (lf 10268778629)) (node (lf 94569476931722) (lf 98964502691892) (lf 94569476931722) (lf 94569476931722)) (node (lf 66526963769417) (lf 1117024657037197384) (lf 66526963769417) (lf 66526963769417)) (node (lf 3277089) (lf 1103500668712976446) (lf 3277089) (lf 3277089))) (node (node (lf 12013723795) (lf 774704901707366428) (lf 12013723795) (lf 12013723795)) (node (lf 34638307581975) (lf 100060390441014) (lf 34638307581975) (lf 34638307581975)) (node (lf 1876069) (lf 1130485978969063432) (lf 1876069) (lf 1876069)) (node (lf 3506533) (lf 8559955859918876213260) (lf 3506533) (lf 3506533))) (node (node (lf 972861642219094152) (lf 8412634117704157593628) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1581246) (lf 105561572507706) (lf 1581246) (lf 1581246)) (node (lf 15906676909) (lf 137998641790996) (lf 15906676909) (lf 15906676909)) (node (lf 981879282806915079) (lf 8560145024297365651492) (lf 981879282806915079) (lf 981879282806915079))) (node (node (lf 2617548835) (lf 864785691287486508) (lf 2617548835) (lf 2617548835)) (node (lf 112713566560397) (lf 918839885556187200) (lf 112713566560397) (lf 112713566560397)) (node (lf 2023655) (lf 134705744511008) (lf 2023655) (lf 2023655)) (lf 1026926277485690944)))) (node (node (node (node (lf 548899) (lf 119856096591962) (lf 548899) (lf 548899)) (node (lf 11611185315) (lf 8486421102795223040044) (lf 11611185315) (lf 11611185315)) (node (lf 1728595) (lf 1026926276613275712) (lf 1728595) (lf 1728595)) (node (lf 1720444884563509310) (lf 1130534359360454692) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 112710479093893) (lf 7527136356769936703512) (lf 112710479093893) (lf 112710479093893)) (node (lf 3288719403) (lf 1116991671688036404) (lf 3288719403) (lf 3288719403)) (node (lf 9224371956933029675210) (lf 1035944469642133588) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3391797) (lf 1130531063375659082) (lf 3391797) (lf 3391797))) (node (node (lf 99516071190661) (lf 9150395794262824747036) (lf 99516071190661) (lf 99516071190661)) (node (lf 2039989) (lf 9150449851752004452406) (lf 2039989) (lf 2039989)) (node (lf 131407277777123) (lf 1130522262853320712) (lf 131407277777123) (lf 131407277777123)) (node (lf 3252619) (lf 8559964871516177481748) (lf 3252619) (lf 3252619))) (node (node (lf 15944730714125) (lf 1026906484061798428) (lf 15944730714125) (lf 15944730714125)) (node (lf 125908377182403) (lf 1080980466318344250) (lf 125908377182403) (lf 125908377182403)) (node (lf 131957436235950) (lf 1130496975025029142) (lf 131957436235950) (lf 131957436235950)) (node (lf 981883684142137396) (lf 7969876249829001691198) (lf 981883684142137396) (lf 981883684142137396)))) (node (node (node (lf 2483101701) (lf 6715317487938654404632) (lf 2483101701) (lf 2483101701)) (node (lf 10846928735012479320070) (lf 1116987273641803820) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1531270608053633044) (lf 981901273039798344) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3211529) (lf 134701583302698) (lf 3211529) (lf 3211529))) (node (node (lf 647215) (lf 1116976278525247512) (lf 647215) (lf 647215)) (node (lf 1071961176664260774) (lf 9150539922645040398388) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 69825498701855) (lf 1080983765792981082) (lf 69825498701855) (lf 69825498701855)) (node (lf 3375437) (lf 7453151213295266594824) (lf 3375437) (lf 3375437))) (node (node (lf 10256632915856673923090) (lf 1008892084880883740) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 532533) (lf 954863185017077814) (lf 532533) (lf 532533)) (node (lf 66527500755045) (lf 1130493675819008012) (lf 66527500755045) (lf 66527500755045)) (node (lf 3506559) (lf 7969903248337021779988) (lf 3506559) (lf 3506559))) (node (node (lf 2214846487) (lf 810742495758942252) (lf 2214846487) (lf 2214846487)) (node (lf 57730333745161) (lf 1117018059967332410) (lf 57730333745161) (lf 57730333745161)) (node (lf 1666396739890462770) (lf 1130493676758532122) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 100064887291958))) (node (node (node (lf 13221798021) (lf 7822194189957278826520) (lf 13221798021) (lf 13221798021)) (node (lf 1908873) (lf 819754096684089396) (lf 1908873) (lf 1908873)) (node (lf 1777815) (lf 1080987063388209224) (lf 1777815) (lf 1777815)) (node (lf 3211543) (lf 138002265882672) (lf 3211543) (lf 3211543))) (node (node (lf 9731940489) (lf 1026904285038542872) (lf 9731940489) (lf 9731940489)) (node (lf 12282388643) (lf 1026919679543509044) (lf 12282388643) (lf 12282388643)) (node (lf 15101305049) (lf 1117019159479009382) (lf 15101305049) (lf 15101305049)) (node (lf 3277151) (lf 5534689831825006821388) (lf 3277151) (lf 3277151))) (node (node (lf 48930482233365) (lf 864776898818342940) (lf 48930482233365) (lf 48930482233365)) (node (lf 864796144030826654) (lf 1080963974583681078) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 16712016101) (lf 1130534357749841932) (lf 16712016101) (lf 16712016101)) (node (lf 1035913685531148316) (lf 1044919782925008922) (lf 1035913685531148316) (lf 1035913685531148316))) (node (node (lf 35736342732825) (lf 864785690750566444) (lf 35736342732825) (lf 35736342732825)) (node (lf 112163810721930) (lf 1026926274868215872) (lf 112163810721930) (lf 112163810721930)) (node (lf 2040053) (lf 137999849668640) (lf 2040053) (lf 2040053)) (lf 131950724382778))) (node (node (node (lf 221195) (lf 819738698957897752) (lf 221195) (lf 221195)) (node (lf 3288703019) (lf 8043645206227906461748) (lf 3288703019) (lf 3288703019)) (node (lf 12691792317210304249880) (lf 9150539935839179931724) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3162407) (lf 1130531062570352702) (lf 3162407) (lf 3162407))) (node (node (lf 7748434236364146507923) (lf 7822194192156302082076) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12282388631) (lf 1008906378532044854) (lf 12282388631) (lf 12282388631)) (node (lf 1603338648727339044) (lf 137997836353544) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3441003) (lf 7453178237092054122508) (lf 3441003) (lf 3441003))) (node (node (lf 50031738740763) (lf 8265096193911231774748) (lf 50031738740763) (lf 50031738740763)) (node (lf 13624713411) (lf 123151745351738) (lf 13624713411) (lf 13624713411)) (node (lf 62129856929895) (lf 1130514567077117972) (lf 62129856929895) (lf 62129856929895)) (node (lf 1035922479140667403) (lf 7231979452087373643814) (lf 1035922479140667403) (lf 1035922479140667403))) (node (node (lf 11208532131) (lf 8486367059599694495788) (lf 11208532131) (lf 11208532131)) (node (lf 13758931085) (lf 8855392024062220468288) (lf 13758931085) (lf 13758931085)) (node (lf 1693419988264484952) (lf 1103473179177041956) (lf 1693419988264484952) (lf 1693419988264484952)) (lf 1116998270033264704)))) (node (node (node (node (lf 1335429) (lf 125352782102539) (lf 1335429) (lf 1335429)) (node (lf 125906229436579) (lf 8412670155297269645356) (lf 125906229436579) (lf 125906229436579)) (node (lf 14295916739) (lf 1035933475868033088) (lf 14295916739) (lf 14295916739)) (node (lf 3219847) (lf 1103486373450989606) (lf 3219847) (lf 3219847))) (node (node (lf 7526974222789667537028) (lf 8412580072309605793816) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 3154468903) (lf 8265060178308352278580) (lf 3154468903) (lf 3154468903)) (node (lf 14832853205) (lf 1117009263874359380) (lf 14832853205) (lf 14832853205)) (node (lf 3391803) (lf 1130525566756962392) (lf 3391803) (lf 3391803))) (node (node (lf 117108525670533) (lf 819740898920677404) (lf 117108525670533) (lf 117108525670533)) (node (lf 2039961) (lf 981884780365283382) (lf 2039961) (lf 2039961)) (node (lf 16040927463) (lf 1130531058946473992) (lf 16040927463) (lf 16040927463)) (node (lf 3449251) (lf 7969687075554907602964) (lf 3449251) (lf 3449251))) (node (node (lf 1946329101) (lf 1035913683316555804) (lf 1946329101) (lf 1946329101)) (node (lf 125908377182341) (lf 1026940568519524410) (lf 125908377182341) (lf 125908377182341)) (node (lf 62129856913457) (lf 1103489670912180246) (lf 62129856913457) (lf 62129856913457)) (node (lf 1035926877187244043) (lf 8560199081786545356862) (lf 1035926877187244043) (lf 1035926877187244043)))) (node (node (node (lf 2483200005) (lf 7822122132363240767512) (lf 2483200005) (lf 2483200005)) (node (lf 15503515811) (lf 819754092120686644) (lf 15503515811) (lf 15503515811)) (node (lf 119311307415701) (lf 116555346772040) (lf 119311307415701) (lf 119311307415701)) (node (lf 3326217) (lf 1130514568553513002) (lf 3326217) (lf 3326217))) (node (node (lf 1433745) (lf 9150503878454858579992) (lf 1433745) (lf 1433745)) (node (lf 62125695672337) (lf 981883681927544884) (lf 62125695672337) (lf 62125695672337)) (node (lf 12913288357932668928030) (lf 9150666047623862812768) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3490125) (lf 8559964864919107715080) (lf 3490125) (lf 3490125))) (node (node (lf 10671562903) (lf 1080949679992553500) (lf 10671562903) (lf 10671562903)) (node (lf 434205) (lf 1008906379203444790) (lf 434205) (lf 434205)) (node (lf 66527500755017) (lf 1130496974353940492) (lf 66527500755017) (lf 66527500755017)) (node (lf 1008889888743620632) (lf 972859988789952534) (lf 1008889888743620632) (lf 1008889888743620632))) (node (node (lf 4228112411) (lf 8264952087519248678956) (lf 4228112411) (lf 4228112411)) (node (lf 1663051) (lf 1117019159478976570) (lf 1663051) (lf 1663051)) (node (lf 2007251) (lf 1130507970409906202) (lf 2007251) (lf 2007251)) (lf 9328721978))) (node (node (node (lf 319495) (lf 6715425574329711493144) (lf 319495) (lf 319495)) (node (lf 58827831894059) (lf 954862082686664756) (lf 58827831894059) (lf 58827831894059)) (node (lf 1108007568621060246) (lf 125351439925320) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 3522841) (lf 138003608223792) (lf 3522841) (lf 3522841))) (node (node (lf 1543675923) (lf 8855473066865280729112) (lf 1543675923) (lf 1543675923)) (node (lf 3557187621) (lf 1035926878798266420) (lf 3557187621) (lf 3557187621)) (node (lf 7181475939) (lf 1117024657037197418) (lf 7181475939) (lf 7181475939)) (node (lf 3440993) (lf 6124985642184786214924) (lf 3440993) (lf 3440993))) (node (node (lf 84122774184073) (lf 1026906483658915868) (lf 84122774184073) (lf 84122774184073)) (node (lf 864796144030826654) (lf 954868679756480570) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1630363545429098570) (lf 137998641659924) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 810742494416699403) (lf 972881979022753824) (lf 810742494416699403) (lf 810742494416699403))) (node (node (lf 35736342700049) (lf 981879282807029804) (lf 35736342700049) (lf 35736342700049)) (node (lf 182524098199620) (lf 1116998268757803072) (lf 182524098199620) (lf 182524098199620)) (node (lf 8523817079) (lf 138001460477984) (lf 8523817079) (lf 8523817079)) (lf 9329164346))) (node (node (node (lf 1269899) (lf 8412535036313332006936) (lf 1269899) (lf 1269899)) (node (lf 3288703013) (lf 864790091615698996) (lf 3288703013) (lf 3288703013)) (node (lf 16711950553) (lf 9150611993433217990732) (lf 16711950553) (lf 16711950553)) (node (lf 3309863) (lf 1103500669115629636) (lf 3309863) (lf 3309863))) (node (node (lf 46732801155093) (lf 6715425576528734748700) (lf 46732801155093) (lf 46732801155093)) (node (lf 105015642742935) (lf 1080963973643714614) (lf 105015642742935) (lf 105015642742935)) (node (lf 128108474425509) (lf 1130494775062216712) (lf 128108474425509) (lf 128108474425509)) (node (lf 3244399) (lf 909804095509102604) (lf 3244399) (lf 3244399))) (node (node (lf 85232590957989897477251082) (lf 9150539909450900865052) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1728707) (lf 131948912115770) (lf 1728707) (lf 1728707)) (node (lf 69826572574823) (lf 1130525562193559572) (lf 69826572574823) (lf 69826572574823)) (node (lf 1080958477897957420) (lf 7969849217236121141290) (lf 1080958477897957420) (lf 1080958477897957420))) (node (node (lf 11476983971) (lf 864785694911365164) (lf 11476983971) (lf 11476983971)) (node (lf 8707854107422429315212) (lf 8412697187890150195264) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16712016089) (lf 134701180649508) (lf 16712016089) (lf 16712016089)) (lf 116557561364552))))) (node (node (node (node (node (lf 286725) (lf 131950724382792) (lf 286725) (lf 286725)) (node (lf 8338730055520019054755) (lf 1026915279751938092) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15101173905) (lf 8486511185782886891584) (lf 15101173905) (lf 15101173905)) (node (lf 2007277) (lf 1130514568150859812) (lf 2007277) (lf 2007277))) (node (node (lf 80999653353768227677749252) (lf 981868287690752024) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 130303739076749) (lf 954862082686779444) (lf 130303739076749) (lf 130303739076749)) (node (lf 52232909840411) (lf 1008922871877861460) (lf 52232909840411) (lf 52232909840411)) (node (lf 3309867) (lf 1103512763743715396) (lf 3309867) (lf 3309867))) (node (node (lf 99516071190675) (lf 7822230220953321111580) (lf 99516071190675) (lf 99516071190675)) (node (lf 12953510041) (lf 7822284278442500816950) (lf 12953510041) (lf 12953510041)) (node (lf 9003074083391570215076) (lf 1103486371437723656) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3441009) (lf 7231979437793722482700) (lf 3441009) (lf 3441009))) (node (node (lf 981871590655615114) (lf 9150566931048665137180) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 55530505183301) (lf 112157300195386) (lf 55530505183301) (lf 55530505183301)) (node (lf 61030076833871) (lf 1130488178931875862) (lf 61030076833871) (lf 61030076833871)) (node (lf 98959939239947) (lf 7969903260431649685546) (lf 98959939239947) (lf 98959939239947)))) (node (node (node (lf 1335443) (lf 126452293746699) (lf 1335443) (lf 1335443)) (node (lf 15369412773) (lf 9150593961442522431532) (lf 15369412773) (lf 15369412773)) (node (lf 14698569875) (lf 1080969472141819968) (lf 14698569875) (lf 14698569875)) (node (lf 3350935) (lf 1103500667102363686) (lf 3350935) (lf 3350935))) (node (node (lf 139271) (lf 954846689523990552) (lf 139271) (lf 139271)) (node (lf 7449600047) (lf 9150503893848021368884) (lf 7449600047) (lf 7449600047)) (node (lf 15101304989) (lf 1026940568922259546) (lf 15101304989) (lf 15101304989)) (node (lf 3195205) (lf 1103509466953613406) (lf 3195205) (lf 3195205))) (node (node (lf 7822230220957885309074) (lf 8855256896282189807644) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 34638576050203) (lf 1116992771199664182) (lf 34638576050203) (lf 34638576050203)) (node (lf 15504007335) (lf 1103464381473275916) (lf 15504007335) (lf 15504007335)) (node (lf 3219847) (lf 972858889278324756) (lf 3219847) (lf 3219847))) (node (node (lf 86321998758028) (lf 1116978477548781596) (lf 86321998758028) (lf 86321998758028)) (node (lf 8412670172895966150788) (lf 1026943867054456890) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16175177961) (lf 1130525562327777302) (lf 16175177961) (lf 16175177961)) (node (lf 1116991671687872523) (lf 8560262135479863541828) (lf 1116991671687872523) (lf 1116991671687872523)))) (node (node (node (lf 11074084997) (lf 8855139800492854706200) (lf 11074084997) (lf 11074084997)) (node (lf 1368229) (lf 8043600170231632674868) (lf 1368229) (lf 1368229)) (node (lf 9003002017000365523092) (lf 1026940568519524424) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3162383) (lf 1103509463463952426) (lf 3162383) (lf 3162383))) (node (node (lf 1187857) (lf 8855392002071987912728) (lf 1187857) (lf 1187857)) (node (lf 11216124835161333678096) (lf 8486511179185817124916) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1843297) (lf 1035953267077333092) (lf 1843297) (lf 1843297)) (node (lf 3490133) (lf 765686706665242632) (lf 3490133) (lf 3490133))) (node (node (lf 1253401) (lf 7822284264148849655836) (lf 1253401) (lf 1253401)) (node (lf 69823350956091) (lf 8855464076158700388406) (lf 69823350956091) (lf 69823350956091)) (node (lf 132506789404901) (lf 1130514566540247052) (lf 132506789404901) (lf 132506789404901)) (node (lf 85765799510027) (lf 8560199059796312801302) (lf 85765799510027) (lf 85765799510027))) (node (node (lf 10671579287) (lf 9150395803058917769260) (lf 10671579287) (lf 10671579287)) (node (lf 58829979607107) (lf 1117024657037197370) (lf 58829979607107) (lf 58829979607107)) (node (lf 2056419) (lf 1130525562596212762) (lf 2056419) (lf 2056419)) (lf 123154631229498))) (node (node (node (lf 9740205138888510980100) (lf 8264952076524132401176) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 783720904639398026) (lf 98963160514612) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 66526426865737) (lf 1117019159478976584) (lf 66526426865737) (lf 66526426865737)) (node (lf 3178785) (lf 1103489673596534846) (lf 3178785) (lf 3178785))) (node (node (lf 12013707411) (lf 1116976278928293912) (lf 12013707411) (lf 12013707411)) (node (lf 12148056213) (lf 1080962875072053300) (lf 12148056213) (lf 12148056213)) (node (lf 15504007363) (lf 1103463281693196296) (lf 15504007363) (lf 15504007363)) (node (lf 3391845) (lf 7453151215494289850380) (lf 3391845) (lf 3391845))) (node (node (lf 119307280490633) (lf 85770363273244) (lf 119307280490633) (lf 119307280490633)) (node (lf 35738356162593) (lf 105560230330426) (lf 35738356162593) (lf 35738356162593)) (node (lf 16175177933) (lf 1103475377126588436) (lf 16175177933) (lf 16175177933)) (node (lf 94562832187403) (lf 1044957166320730144) (lf 94562832187403) (lf 94562832187403))) (node (node (lf 87046201075363972919820304) (lf 1080958476085575724) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 13758980293) (lf 8412634137495366893632) (lf 13758980293) (lf 13758980293)) (node (lf 7986798647) (lf 138003205521440) (lf 7986798647) (lf 7986798647)) (lf 981890277923356679)))) (node (node (node (node (lf 286731) (lf 1035947767908483083) (lf 286731) (lf 286731)) (node (lf 10773348927599370608674) (lf 1116987273641525292) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 15034056848) (lf 1026926275271098432) (lf 15034056848) (lf 15034056848)) (node (lf 69826438225983) (lf 1103509463061299236) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 112710479126669) (lf 1116976278525132824) (lf 112710479126669) (lf 112710479126669)) (node (lf 1062944631225090188) (lf 1035926877187407924) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1558297154224209946) (lf 8855464092651374805076) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3260721) (lf 1103503968053215306) (lf 3260721) (lf 3260721))) (node (node (lf 117110136283283) (lf 8486313007608072929308) (lf 117110136283283) (lf 117110136283283)) (node (lf 12953493657) (lf 8486367065097252634678) (lf 12953493657) (lf 12953493657)) (node (lf 61029808365607) (lf 1103492968507588616) (lf 61029808365607) (lf 61029808365607)) (node (lf 3359091) (lf 8560199054298754662412) (lf 3359091) (lf 3359091))) (node (node (lf 18143888236565) (lf 1008892085552283676) (lf 18143888236565) (lf 18143888236565)) (node (lf 97926681115943859833552900) (lf 1008922871206674490) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 132507192058031) (lf 1130493676490096662) (lf 132507192058031) (lf 132507192058031)) (node (lf 98965375221812) (lf 1071961172301299760) (lf 98965375221812) (lf 98965375221812)))) (node (node (node (lf 1089541) (lf 136348771008632) (lf 1089541) (lf 1089541)) (node (lf 125906229436549) (lf 8855473077860397006892) (lf 125906229436549) (lf 125906229436549)) (node (lf 48933972254741) (lf 1080976068271767624) (lf 48933972254741) (lf 48933972254741)) (node (lf 3547567) (lf 1130531060959739942) (lf 3547567) (lf 3547567))) (node (node (lf 647175) (lf 1035911484024619032) (lf 647175) (lf 647175)) (node (lf 12819226791) (lf 8486457135990288580660) (lf 12819226791) (lf 12819226791)) (node (lf 1826911) (lf 1035947769519194202) (lf 1826911) (lf 1826911)) (node (lf 3195211) (lf 1103512766159634536) (lf 3195211) (lf 3195211))) (node (node (lf 1237015) (lf 918820090991296540) (lf 1237015) (lf 1237015)) (node (lf 483381) (lf 8486457137089800208438) (lf 483381) (lf 483381)) (node (lf 9076870068535266394278) (lf 134699569905676) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3408255) (lf 8560145015501272629268) (lf 3408255) (lf 3408255))) (node (node (lf 120956816359564) (lf 6715425585324827770924) (lf 120956816359564) (lf 120956816359564)) (node (lf 57730333745221) (lf 1035953265466703930) (lf 57730333745221) (lf 57730333745221)) (node (lf 811091) (lf 1130534358420930582) (lf 811091) (lf 811091)) (node (lf 864791188308672523) (lf 8781623067663315697738) (lf 864791188308672523) (lf 864791188308672523)))) (node (node (node (lf 13221601413) (lf 774702702684110872) (lf 13221601413) (lf 13221601413)) (node (lf 1351817) (lf 819754095341912116) (lf 1351817) (lf 1351817)) (node (lf 1827033) (lf 1026943867054456904) (lf 1827033) (lf 1827033)) (node (lf 3293455) (lf 138001460478000) (lf 3293455) (lf 3293455))) (node (node (lf 2214731785) (lf 981868290106933272) (lf 2214731785) (lf 2214731785)) (node (lf 12282405043) (lf 1026919678201331764) (lf 12282405043) (lf 12282405043)) (node (lf 193520556769312) (lf 9150666049822886068324) (lf 193520556769312) (lf 193520556769312)) (node (lf 3440987) (lf 7969876220142187741192) (lf 3440987) (lf 3440987))) (node (node (lf 48930482233367) (lf 864776897476165660) (lf 48930482233367) (lf 48930482233367)) (node (lf 96111964126363120197550110) (lf 1035927978309894198) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 16712016103) (lf 1130525561656688652) (lf 16712016103) (lf 16712016103)) (node (lf 85771235688476) (lf 909811792090497050) (lf 85771235688476) (lf 85771235688476))) (node (node (lf 14966579351) (lf 819749695013699628) (lf 14966579351) (lf 14966579351)) (node (lf 99740291233317385788735498) (lf 954868679756546112) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1859763) (lf 134701180551200) (lf 1859763) (lf 1859763)) (lf 7114014727))) (node (node (node (lf 10268844169) (lf 8855247886883911794712) (lf 10268844169) (lf 10268844169)) (node (lf 95668988559498) (lf 864790089333997620) (lf 95668988559498) (lf 95668988559498)) (node (lf 53332287234073) (lf 131949851967560) (lf 53332287234073) (lf 53332287234073)) (node (lf 3178789) (lf 1130522266477199422) (lf 3178789) (lf 3178789))) (node (node (lf 14161207443) (lf 7084324429206577840156) (lf 14161207443) (lf 14161207443)) (node (lf 11437512784544503578662) (lf 918834384642457654) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 55531981545509) (lf 1103466580228128776) (lf 55531981545509) (lf 55531981545509)) (node (lf 3457383) (lf 8781316788803793485836) (lf 3457383) (lf 3457383))) (node (node (lf 1269787) (lf 8486421093999130017820) (lf 1269787) (lf 1269787)) (node (lf 1597507) (lf 112155286896698) (lf 1597507) (lf 1597507)) (node (lf 15906480301) (lf 1103486372243030036) (lf 15906480301) (lf 15906480301)) (node (lf 981879286095626284) (lf 8781505953182282924068) (lf 981879286095626284) (lf 981879286095626284))) (node (node (lf 2885984291) (lf 7527136367765052981292) (lf 2885984291) (lf 2885984291)) (node (lf 130305886871693) (lf 8265096213702441074752) (lf 130305886871693) (lf 130305886871693)) (node (lf 16577781943) (lf 138004279394336) (lf 16577781943) (lf 16577781943)) (lf 1035933474257109003)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1035951066443415563) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12148056227) (lf 8855355984270085161004) (lf 12148056227) (lf 12148056227)) (node (lf 6107603027) (lf 1035933474525855808) (lf 6107603027) (lf 6107603027)) (node (lf 3162371) (lf 1130496976098770982) (lf 3162371) (lf 3162371))) (node (node (lf 112711552835717) (lf 7822284261949826400280) (lf 112711552835717) (lf 112711552835717)) (node (lf 3288719399) (lf 98964502806580) (lf 3288719399) (lf 3288719399)) (node (lf 9224371956933029675162) (lf 8855473099850629562452) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3522869) (lf 1103512764146368586) (lf 3522869) (lf 3522869))) (node (node (lf 117108257235077) (lf 810733703289798684) (lf 117108257235077) (lf 117108257235077)) (node (lf 1581209) (lf 864791192469504054) (lf 1581209) (lf 1581209)) (node (lf 15638257891) (lf 1103503963624030216) (lf 15638257891) (lf 15638257891)) (node (lf 3375481) (lf 6272586620770541846548) (lf 3375481) (lf 3375481))) (node (node (lf 1946378261) (lf 8855464061865049227292) (lf 1946378261) (lf 1946378261)) (node (lf 125908377247941) (lf 1117009263874179130) (lf 125908377247941) (lf 125908377247941)) (node (lf 16108085422) (lf 134700241125398) (lf 16108085422) (lf 16108085422)) (node (lf 1008905281906409524) (lf 8560172060188781084734) (lf 1008905281906409524) (lf 1008905281906409524)))) (node (node (node (lf 4630585349) (lf 702645108646051864) (lf 4630585349) (lf 4630585349)) (node (lf 10847144907794593103878) (lf 94566456573996) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1531272257522401300) (lf 1008922871206674504) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3227913) (lf 138000118186026) (lf 3227913) (lf 3227913))) (node (node (lf 81605370723245044590002182) (lf 83571340017688) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 35737416622125) (lf 954862085505450036) (lf 35737416622125) (lf 35737416622125)) (node (lf 69825364451407) (lf 9150612004428334268512) (lf 69825364451407) (lf 69825364451407)) (node (lf 3391821) (lf 7969660047360073564168) (lf 3391821) (lf 3391821))) (node (node (lf 10256632912558071889926) (lf 1026906483658801180) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 532525) (lf 8486484158687564480566) (lf 532525) (lf 532525)) (node (lf 57731273498697) (lf 1103473177566429196) (lf 57731273498697) (lf 57731273498697)) (node (lf 810731505138958360) (lf 8560199058696801173524) (lf 810731505138958360) (lf 810731505138958360))) (node (node (lf 4228128799) (lf 7527082324569524437036) (lf 4228128799) (lf 4228128799)) (node (lf 1477237858288345156) (lf 125352782102586) (lf 1477237858288345156) (lf 1477237858288345156)) (node (lf 2023669) (lf 1130494776270176282) (lf 2023669) (lf 2023669)) (lf 105557411708935))) (node (node (node (lf 7231862348606289805445) (lf 8264916047727113371672) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 127554490237064) (lf 864790088797077556) (lf 127554490237064) (lf 127554490237064)) (node (lf 1728663) (lf 1117015860944044104) (lf 1728663) (lf 1728663)) (node (lf 3227927) (lf 134704670638128) (lf 3227927) (lf 3227927))) (node (node (lf 1187981) (lf 8855464059666025971736) (lf 1187981) (lf 1187981)) (node (lf 12282388627) (lf 1035926877456089140) (lf 12282388627) (lf 12282388627)) (node (lf 123709958095064) (lf 126452293779558) (lf 123709958095064) (lf 123709958095064)) (node (lf 3318163) (lf 5682263784414951669772) (lf 3318163) (lf 3318163))) (node (node (lf 48929945329673) (lf 918820090991411228) (lf 48929945329673) (lf 48929945329673)) (node (lf 105565935550638) (lf 1116992771602710582) (lf 105565935550638) (lf 105565935550638)) (node (lf 16712081641) (lf 1103464382010146836) (lf 16712081641) (lf 16712081641)) (node (lf 85769020735495) (lf 7969876230037792391194) (lf 85769020735495) (lf 85769020735495))) (node (node (lf 53328528777241) (lf 94562832302124) (lf 53328528777241) (lf 53328528777241)) (node (lf 119860459298954) (lf 1035933474257174592) (lf 119860459298954) (lf 119860459298954)) (node (lf 2007269) (lf 138000118136864) (lf 2007269) (lf 2007269)) (lf 136347495383051))) (node (node (node (lf 352267) (lf 7084369463003828371480) (lf 352267) (lf 352267)) (node (lf 26941055131661) (lf 8265006135112823734324) (lf 26941055131661) (lf 26941055131661)) (node (lf 15101272277) (lf 981896876067078220) (lf 15101272277) (lf 15101272277)) (node (lf 3211559) (lf 1130534361105285182) (lf 3211559) (lf 3211559))) (node (node (lf 1220629) (lf 8043555121041219354652) (lf 1220629) (lf 1220629)) (node (lf 12819292327) (lf 1026920777309962294) (lf 12819292327) (lf 12819292327)) (node (lf 1603336999258325028) (lf 1103472077786349576) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3457387) (lf 7969687071156861091852) (lf 3457387) (lf 3457387))) (node (node (lf 50031738707987) (lf 8412670146501176623132) (lf 50031738707987) (lf 50031738707987)) (node (lf 14161584323) (lf 125351037042746) (lf 14161584323) (lf 14161584323)) (node (lf 69826572574827) (lf 1103500665894404116) (lf 69826572574827) (lf 69826572574827)) (node (lf 1035922481624170540) (lf 7969849215037097885734) (lf 1035922481624170540) (lf 1035922481624170540))) (node (node (lf 11476967587) (lf 864785693569187884) (lf 11476967587) (lf 11476967587)) (node (lf 15906480269) (lf 9150539929242110165056) (lf 15906480269) (lf 15906480269)) (node (lf 206716307161192) (lf 1130494776941264932) (lf 206716307161192) (lf 206716307161192)) (lf 105561572507655)))) (node (node (node (node (lf 1597573) (lf 126450951569415) (lf 1597573) (lf 1597573)) (node (lf 12148121765) (lf 8855392013067104190508) (lf 12148121765) (lf 12148121765)) (node (lf 14295916691) (lf 1080969471202246720) (lf 14295916691) (lf 14295916691)) (node (lf 3252619) (lf 1130507971215212582) (lf 3252619) (lf 3252619))) (node (node (lf 7527046280383705464964) (lf 864774698452910104) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 4228243499) (lf 8412634130898297126964) (lf 4228243499) (lf 4228243499)) (node (lf 14832853197) (lf 116556689129556) (lf 14832853197) (lf 14832853197)) (node (lf 3244351) (lf 1103509466550960216) (lf 3244351) (lf 3244351))) (node (node (lf 117110136348821) (lf 7822239228152575868956) (lf 117110136348821) (lf 117110136348821)) (node (lf 1116998272919437464) (lf 1008906378532159542) (lf 1116998272919437464) (lf 1116998272919437464)) (node (lf 131407277777063) (lf 1103512759717183496) (lf 131407277777063) (lf 131407277777063)) (node (lf 3473785) (lf 765693303332274196) (lf 3473785) (lf 3473785))) (node (node (lf 10477894764999764770828) (lf 8855473069064303984668) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1026937276964839618) (lf 119853881704506) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 202317723713640) (lf 1130514567211335702) (lf 202317723713640) (lf 202317723713640)) (node (lf 98963160465419) (lf 8560262132181328658494) (lf 98963160465419) (lf 98963160465419)))) (node (node (node (lf 4630683653) (lf 8264843990133075312664) (lf 4630683653) (lf 4630683653)) (node (lf 12282355879) (lf 7084369478396991160372) (lf 12282355879) (lf 12282355879)) (node (lf 121510330671253) (lf 1080980466318344264) (lf 121510330671253) (lf 121510330671253)) (node (lf 3178765) (lf 1103500667370799146) (lf 3178765) (lf 3178765))) (node (node (lf 1302667) (lf 8265096191712208519192) (lf 1302667) (lf 1302667)) (node (lf 11215908654132681342992) (lf 8855419039062914973748) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 12913288357382577569822) (lf 1117015861346893920) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3375445) (lf 8559982879317617229832) (lf 3375445) (lf 3375445))) (node (node (lf 12282175639) (lf 1116978477548388380) (lf 12282175639) (lf 12282175639)) (node (lf 368669) (lf 9150593966940080570422) (lf 368669) (lf 368669)) (node (lf 66528037642341) (lf 134699570036748) (lf 66528037642341) (lf 66528037642341)) (node (lf 1035911484024225803) (lf 1044917583901622294) (lf 1035911484024225803) (lf 1035911484024225803))) (node (node (lf 6375596059) (lf 8412526040109193527340) (lf 6375596059) (lf 6375596059)) (node (lf 50033081294923) (lf 126452293746746) (lf 50033081294923) (lf 50033081294923)) (node (lf 2007219) (lf 1103489671180615706) (lf 2007219) (lf 2007219)) (lf 112155286781963))) (node (node (node (lf 1122313) (lf 810731499703140376) (lf 1122313) (lf 1122313)) (node (lf 90067113590792198824411146) (lf 981883680853540916) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1777753) (lf 1080989262411497544) (lf 1777753) (lf 1777753)) (node (lf 3195163) (lf 134705744511024) (lf 3195163) (lf 3195163))) (node (node (lf 1812111379) (lf 9150620972045170425880) (lf 1812111379) (lf 1812111379)) (node (lf 3557072917) (lf 1080962874132480052) (lf 3557072917) (lf 3557072917)) (node (lf 7181492323) (lf 136347898544234) (lf 7181492323) (lf 7181492323)) (node (lf 3490145) (lf 6272559594774731063308) (lf 3490145) (lf 3490145))) (node (node (lf 10268893333) (lf 1035913683047874588) (lf 10268893333) (lf 10268893333)) (node (lf 105015575691422) (lf 981890277923356730) (lf 105015575691422) (lf 105015575691422)) (node (lf 1630363545429098538) (lf 1103472078591655956) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 810742500255236140) (lf 1044939574134423584) (lf 810742500255236140) (lf 810742500255236140))) (node (node (lf 53328528744465) (lf 1008900880973905964) (lf 53328528744465) (lf 53328528744465)) (node (lf 1495237412451287052) (lf 105561572573248) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 8121147495) (lf 134703328296992) (lf 8121147495) (lf 8121147495)) (lf 105557948628999))) (node (node (node (lf 1400971) (lf 819738703521300504) (lf 1400971) (lf 1400971)) (node (lf 26941055082509) (lf 8855301945472603127860) (lf 26941055082509) (lf 26941055082509)) (node (lf 15101272217) (lf 1026932873683042380) (lf 15101272217) (lf 15101272217)) (node (lf 3162411) (lf 1130522266879852612) (lf 3162411) (lf 3162411))) (node (node (lf 46732801187861) (lf 810733698726395932) (lf 46732801187861) (lf 46732801187861)) (node (lf 9076653868811560468630) (lf 1116992771199549494) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 128108474179749) (lf 1103475376321282056) (lf 128108474179749) (lf 128108474179749)) (node (lf 3285391) (lf 972854491231813644) (lf 3285391) (lf 3285391))) (node (node (lf 85232590957989897410068490) (lf 954848891365916700) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1859779) (lf 136347495497786) (lf 1859779) (lf 1859779)) (node (lf 62129856897103) (lf 1103509461987557396) (lf 62129856897103) (lf 62129856897103)) (node (lf 1116987274916986924) (lf 8560145027595900534826) (lf 1116987274916986924) (lf 1116987274916986924))) (node (node (lf 12013854883) (lf 918828887084433452) (lf 12013854883) (lf 12013854883)) (node (lf 6375989323) (lf 981890278997311552) (lf 6375989323) (lf 6375989323)) (node (lf 1121531563521933528) (lf 137999715532836) (lf 1121531563521933528) (lf 1121531563521933528)) (lf 119852807815179))))) (node (node (node (node (node (lf 548869) (lf 1035940071326973963) (lf 548869) (lf 548869)) (node (lf 1351717) (lf 1035922479140896812) (lf 1351717) (lf 1351717)) (node (lf 16174915729) (lf 1008911876761583680) (lf 16174915729) (lf 16174915729)) (node (lf 2007261) (lf 1103500666968145956) (lf 2007261) (lf 2007261))) (node (node (lf 81000833945388945089052676) (lf 1026904284635545624) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 95119165653132) (lf 981883680853655604) (lf 95119165653132) (lf 95119165653132)) (node (lf 50033349713947) (lf 8855446078252865290324) (lf 50033349713947) (lf 50033349713947)) (node (lf 3178801) (lf 1130534361507938372) (lf 3178801) (lf 3178801))) (node (node (lf 117108257235091) (lf 8043591149838238384156) (lf 117108257235091) (lf 117108257235091)) (node (lf 1499289) (lf 8043645207327418089526) (lf 1499289) (lf 1499289)) (node (lf 9003074085041038983332) (lf 1130507969201946632) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3457393) (lf 7969849200743446724620) (lf 3457393) (lf 3457393))) (node (node (lf 981870491076804746) (lf 981870489130188828) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 55531042054213) (lf 1080976068271767610) (lf 55531042054213) (lf 55531042054213)) (node (lf 69826438324303) (lf 134700240994326) (lf 69826438324303) (lf 69826438324303)) (node (lf 98965375107124) (lf 8560199070791429079082) (lf 98965375107124) (lf 98965375107124)))) (node (node (node (lf 1597587) (lf 131948912394247) (lf 1597587) (lf 1597587)) (node (lf 15369281669) (lf 8486529189186280128556) (lf 15369281669) (lf 15369281669)) (node (lf 1744981) (lf 1116998269160849472) (lf 1744981) (lf 1744981)) (node (lf 3449251) (lf 1130522264866586662) (lf 3449251) (lf 3449251))) (node (node (lf 253969) (lf 981868287690866712) (lf 253969) (lf 253969)) (node (lf 11745452199) (lf 918833288486420532) (lf 11745452199) (lf 11745452199)) (node (lf 14832804045) (lf 1026940570264436826) (lf 14832804045) (lf 14832804045)) (node (lf 3408201) (lf 1130531064717836382) (lf 3408201) (lf 3408201))) (node (node (lf 7822230218758660702340) (lf 819740902544556060) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 32439015923739) (lf 100064014434358) (lf 32439015923739) (lf 32439015923739)) (node (lf 16577847527) (lf 1130485979237498892) (lf 16577847527) (lf 16577847527)) (node (lf 3416479) (lf 1044916484389994516) (lf 3416479) (lf 3416479))) (node (node (lf 120956816408724) (lf 85770363551772) (lf 120956816408724) (lf 120956816408724)) (node (lf 1026937276964839556) (lf 123152416636986) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 132507124990184) (lf 1103509462121775126) (lf 132507124990184) (lf 132507124990184)) (node (lf 1116991672963498036) (lf 8781623064364780814404) (lf 1116991672963498036) (lf 1116991672963498036)))) (node (node (node (lf 13221568645) (lf 9150287705672744402968) (lf 13221568645) (lf 13221568645)) (node (lf 15637733541) (lf 8264961099116549947444) (lf 15637733541) (lf 15637733541)) (node (lf 9003002018649834291348) (lf 1035947767908483144) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3211535) (lf 1130531061228175402) (lf 3211535) (lf 3211535))) (node (node (lf 1140957193) (lf 9150539907251877609496) (lf 1140957193) (lf 1140957193)) (node (lf 1466419) (lf 1008905279691817012) (lf 1466419) (lf 1466419)) (node (lf 53332690018337) (lf 1080989262411546724) (lf 53332690018337) (lf 53332690018337)) (node (lf 3277145) (lf 7010528434717234380808) (lf 3277145) (lf 3277145))) (node (node (lf 18143619768341) (lf 8043645193033766928412) (lf 18143619768341) (lf 18143619768341)) (node (lf 69823350956087) (lf 1026920779055136822) (lf 69823350956087) (lf 69823350956087)) (node (lf 15638257893) (lf 1103500665357533196) (lf 15638257893) (lf 15638257893)) (node (lf 85771235573788) (lf 8560262110191096102934) (lf 85771235573788) (lf 85771235573788))) (node (node (lf 12819095707) (lf 810742499382820908) (lf 12819095707) (lf 12819095707)) (node (lf 99739700883462732043010058) (lf 131949851967546) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2056403) (lf 1103509462390210586) (lf 2056403) (lf 2056403)) (lf 125351036928011))) (node (node (node (lf 9740205143286557491204) (lf 8412526029114077249560) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 783720904639398026) (lf 1080962874132086836) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 48933972287513) (lf 131948912394312) (lf 48933972287513) (lf 48933972287513)) (node (lf 3211553) (lf 1130511271360757822) (lf 3211553) (lf 3211553))) (node (node (lf 14161191059) (lf 6641602571436743295004) (lf 14161191059) (lf 14161191059)) (node (lf 1098977826827436180) (lf 1116991672091082804) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 15504007331) (lf 1130484879457419272) (lf 15504007331) (lf 15504007331)) (node (lf 3424613) (lf 7969660049559096819724) (lf 3424613) (lf 3424613))) (node (node (lf 14563877013) (lf 7822338307344378200092) (lf 14563877013) (lf 14563877013)) (node (lf 4362477601) (lf 1080969471201902650) (lf 4362477601) (lf 4362477601)) (node (lf 16175177901) (lf 1130496974890811412) (lf 16175177901) (lf 16175177901)) (node (lf 94567328710700) (lf 7231979450987862016036) (lf 94567328710700) (lf 94567328710700))) (node (node (lf 87046201075363972919787536) (lf 1116987273641410604) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 13758980237) (lf 918839884214009920) (lf 13758980237) (lf 13758980237)) (node (lf 16712130791) (lf 134705073340448) (lf 16712130791) (lf 16712130791)) (lf 1026926274868150279)))) (node (node (node (node (lf 286739) (lf 119853881704455) (lf 286739) (lf 286739)) (node (lf 10773348923200854310916) (lf 94566456295468) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 16107798672) (lf 8855464081656258527296) (lf 16107798672) (lf 16107798672)) (node (lf 1720444884563640414) (lf 1130531060825522212) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 112711552868493) (lf 83571339903000) (lf 112711552868493) (lf 112711552868493)) (node (lf 129753983254668) (lf 98963160629300) (lf 129753983254668) (lf 129753983254668)) (node (lf 1558295504352788506) (lf 9150611997831264501844) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3309873) (lf 1130525565817438282) (lf 3309873) (lf 3309873))) (node (node (lf 99516339658901) (lf 810733701947621404) (lf 99516339658901) (lf 99516339658901)) (node (lf 16711688373) (lf 864791191127326774) (lf 16711688373) (lf 16711688373)) (node (lf 65428391780391) (lf 1130514566271811592) (lf 65428391780391) (lf 65428391780391)) (node (lf 3391859) (lf 7453160227091591118868) (lf 3391859) (lf 3391859))) (node (node (lf 18143888236557) (lf 9150593952646429409308) (lf 18143888236557) (lf 18143888236557)) (node (lf 117111747289283) (lf 1026937269984591930) (lf 117111747289283) (lf 117111747289283)) (node (lf 16108085478) (lf 1103473178237517846) (lf 16108085478) (lf 16108085478)) (node (lf 918833285130780683) (lf 972885277557686320) (lf 918833285130780683) (lf 918833285130780683)))) (node (node (node (lf 872488965) (lf 6346382606463792283672) (lf 872488965) (lf 872488965)) (node (lf 8412526040113556504708) (lf 1035922480751755308) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1531272257522516036) (lf 1117004865827602504) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3383707) (lf 1103512761730449446) (lf 3383707) (lf 3383707))) (node (node (lf 385055) (lf 83569997840408) (lf 385055) (lf 385055)) (node (lf 16040452263) (lf 954862084163272756) (lf 16040452263) (lf 16040452263)) (node (lf 69825498701915) (lf 1080983764853407834) (lf 69825498701915) (lf 69825498701915)) (node (lf 3260747) (lf 5460866824533992112136) (lf 3260747) (lf 3260747))) (node (node (lf 84022336846697872777953286) (lf 954848888547131420) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 483373) (lf 954863183674900534) (lf 483373) (lf 483373)) (node (lf 1908841) (lf 137998104789004) (lf 1908841) (lf 1908841)) (node (lf 3441023) (lf 7969876226739257507860) (lf 3441023) (lf 3441023))) (node (node (lf 1302559) (lf 810742494819418156) (lf 1302559) (lf 1302559)) (node (lf 48933166948361) (lf 125351439925306) (lf 48933166948361) (lf 48933166948361)) (node (lf 811059) (lf 134700509429786) (lf 811059) (lf 811059)) (lf 864791193341919286))) (node (node (node (lf 11074183301) (lf 7084324427007554584600) (lf 11074183301) (lf 11074183301)) (node (lf 1908901) (lf 8855256909476329340980) (lf 1908901) (lf 1908901)) (node (lf 14967054487) (lf 1035951066443415624) (lf 14967054487) (lf 14967054487)) (node (lf 3195157) (lf 134703328297008) (lf 3195157) (lf 3195157))) (node (node (lf 3288473609) (lf 8412724187497681911832) (lf 3288473609) (lf 3288473609)) (node (lf 12148170915) (lf 8855464075059188760628) (lf 12148170915) (lf 12148170915)) (node (lf 15101321437) (lf 1080989263351119972) (lf 15101321437) (lf 15101321437)) (node (lf 3473755) (lf 8560199052099731406856) (lf 3473755) (lf 3473755))) (node (node (lf 48929945346057) (lf 8855301932278463594524) (lf 48929945346057) (lf 48929945346057)) (node (lf 96114251527134608856825886) (lf 1080963973644107830) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 136905372803301) (lf 1103509461450686476) (lf 136905372803301) (lf 136905372803301)) (node (lf 1026906486276390940) (lf 972862187813208090) (lf 1026906486276390940) (lf 1026906486276390940))) (node (node (lf 14966841503) (lf 819749697295401004) (lf 14966841503) (lf 14966841503)) (node (lf 120410282221763) (lf 981890277923422272) (lf 120410282221763) (lf 120410282221763)) (node (lf 1728691) (lf 137999715434528) (lf 1728691) (lf 1728691)) (lf 7114014731))) (node (node (node (lf 83572548509828) (lf 9150395792063801491480) (lf 83572548509828) (lf 83572548509828)) (node (lf 1417261) (lf 7527136372163099492404) (lf 1417261) (lf 1417261)) (node (lf 66526963769369) (lf 136347898544200) (lf 66526963769369) (lf 66526963769369)) (node (lf 3195173) (lf 1130525565012131902) (lf 3195173) (lf 3195173))) (node (node (lf 12013756563) (lf 774704902646890524) (lf 12013756563) (lf 12013756563)) (node (lf 11437512784544503578646) (lf 954863182198292534) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 57731139018789) (lf 1130488177992351752) (lf 57731139018789) (lf 57731139018789)) (node (lf 3359083) (lf 6272586616372495335436) (lf 3359083) (lf 3359083))) (node (node (lf 32437539397651) (lf 8855355975473992138780) (lf 32437539397651) (lf 32437539397651)) (node (lf 5033730115) (lf 116553870278714) (lf 5033730115) (lf 5033730115)) (node (lf 1080994217999302828) (lf 1130507970007253012) (lf 1080994217999302828) (lf 1080994217999302828)) (node (lf 1008900883859898412) (lf 7969876235535350530084) (lf 1008900883859898412) (lf 1008900883859898412))) (node (node (lf 2886000675) (lf 7822284272944942678060) (lf 2886000675) (lf 2886000675)) (node (lf 14832738501) (lf 8412670166292385923136) (lf 14832738501) (lf 14832738501)) (node (lf 2023607) (lf 134706147213344) (lf 2023607) (lf 2023607)) (lf 105560230330379)))) (node (node (node (node (lf 1138821) (lf 1035953265466703883) (lf 1138821) (lf 1138821)) (node (lf 15369281699) (lf 9150503889449974857772) (lf 15369281699) (lf 15369281699)) (node (lf 1745107) (lf 8855473088855513284672) (lf 1745107) (lf 1745107)) (node (lf 3187075) (lf 134701314867238) (lf 3187075) (lf 3187075))) (node (node (lf 112711552966797) (lf 8043645190834743672856) (lf 112711552966797) (lf 112711552966797)) (node (lf 4228259887) (lf 7822338320538517733428) (lf 4228259887) (lf 4228259887)) (node (lf 9224362949183415074970) (lf 1035944470984310868) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3359031) (lf 1130534361910591562) (lf 3359031) (lf 3359031))) (node (node (lf 117110136316053) (lf 819740897981153308) (lf 117110136316053) (lf 117110136316053)) (node (lf 2040001) (lf 918834384642572342) (lf 2040001) (lf 2040001)) (node (lf 128108608643239) (lf 1130525561388253192) (lf 128108608643239) (lf 128108608643239)) (node (lf 3408249) (lf 7010456383720266088468) (lf 3408249) (lf 3408249))) (node (node (lf 18143888187405) (lf 9150611967044938924060) (lf 18143888187405) (lf 18143888187405)) (node (lf 117111747289221) (lf 116556688949306) (lf 117111747289221) (lf 117111747289221)) (node (lf 16040902830) (lf 137998776008726) (lf 16040902830) (lf 16040902830)) (node (lf 1026919677798285323) (lf 8781532989073698357310) (lf 1026919677798285323) (lf 1026919677798285323)))) (node (node (node (lf 1409392645) (lf 7084252369413516525592) (lf 1409392645) (lf 1409392645)) (node (lf 10847144912193109417990) (lf 9150666019036560490540) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 117112149942421) (lf 1026937269984591944) (lf 117112149942421) (lf 117112149942421)) (node (lf 3260681) (lf 1103486373719425066) (lf 3260681) (lf 3260681))) (node (node (lf 1187979) (lf 7822338305145354944536) (lf 1187979) (lf 1187979)) (node (lf 35737416605713) (lf 8412697181293080428596) (lf 35737416605713) (lf 35737416605713)) (node (lf 12913153249393756454942) (lf 1026943868799320160) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3440973) (lf 8559955857719852957704) (lf 3440973) (lf 3440973))) (node (node (lf 10256632915856673923078) (lf 1035913683047759900) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 532509) (lf 981884782781349942) (lf 532509) (lf 532509)) (node (lf 66528037642343) (lf 1130494775330652172) (lf 66528037642343) (lf 66528037642343)) (node (lf 83572212318232) (lf 8560262109091584475156) (lf 83572212318232) (lf 83572212318232))) (node (node (lf 6375612447) (lf 7822230229749414133804) (lf 6375612447) (lf 6375612447)) (node (lf 1477237858288345096) (lf 126450951569466) (lf 1477237858288345096) (lf 1477237858288345096)) (node (lf 2056437) (lf 1130496975293464602) (lf 2056437) (lf 2056437)) (lf 105557411708939))) (node (node (node (lf 73735) (lf 8855211858086892765208) (lf 73735) (lf 73735)) (node (lf 1400875) (lf 98960878813236) (lf 1400875) (lf 1400875)) (node (lf 1826967) (lf 123153758814280) (lf 1826967) (lf 1826967)) (node (lf 3277079) (lf 138003205521456) (lf 3277079) (lf 3277079))) (node (node (lf 1187977) (lf 9150611964845915668504) (lf 1187977) (lf 1187977)) (node (lf 819754100241744018) (lf 8855473082258443518004) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 1859683) (lf 9150666050922397696102) (lf 1859683) (lf 1859683)) (node (lf 3375457) (lf 666609712812425228) (lf 3375457) (lf 3375457))) (node (node (lf 48930482233353) (lf 954848888547246108) (lf 48930482233353) (lf 48930482233353)) (node (lf 105565935550622) (lf 105557948629050) (lf 105565935550622) (lf 105565935550622)) (node (lf 1117024664621465828) (lf 1130488178797658132) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 1080949681804935196) (lf 127550328537120) (lf 1080949681804935196) (lf 1080949681804935196))) (node (node (lf 35736342732817) (lf 918828887084318764) (lf 35736342732817) (lf 35736342732817)) (node (lf 119860392116362) (lf 105560230395968) (lf 119860392116362) (lf 119860392116362)) (node (lf 2007253) (lf 16442064928) (lf 2007253) (lf 2007253)) (lf 136348770959418))) (node (node (node (lf 614411) (lf 819738699897421848) (lf 614411) (lf 614411)) (node (lf 3020251173) (lf 8412580087702768582708) (lf 3020251173) (lf 3020251173)) (node (lf 16711885013) (lf 8486529206778466173004) (lf 16711885013) (lf 16711885013)) (node (lf 3227943) (lf 1103492972534120516) (lf 3227943) (lf 3227943))) (node (node (lf 29139004497941) (lf 8855211860285916020764) (lf 29139004497941) (lf 29139004497941)) (node (lf 12819292311) (lf 1035927976698921014) (lf 12819292311) (lf 12819292311)) (node (lf 1603338648727093284) (lf 1130493675550572552) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3506539) (lf 765688905285763084) (lf 3506539) (lf 3506539))) (node (node (lf 85231410240267290920763402) (lf 8486457122796149047324) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 15235326147) (lf 126450682888250) (lf 15235326147) (lf 15235326147)) (node (lf 62129856929871) (lf 1130522263658627092) (lf 62129856929871) (lf 62129856929871)) (node (lf 94567328989228) (lf 8781505954281794551846) (lf 94567328989228) (lf 94567328989228))) (node (node (lf 12013838499) (lf 8855301941074556616748) (lf 12013838499) (lf 12013838499)) (node (lf 121509793800333) (lf 954868682575216704) (lf 121509793800333) (lf 121509793800333)) (node (lf 206716307161176) (lf 1103475378200330276) (lf 206716307161176) (lf 206716307161176)) (lf 105561572507659)))) (node (node (node (node (lf 1204363) (lf 126450951569419) (lf 1204363) (lf 1204363)) (node (lf 11611185285) (lf 9150539918246993887276) (lf 11611185285) (lf 11611185285)) (node (lf 1794259) (lf 1116998268758081600) (lf 1794259) (lf 1794259)) (node (lf 3285391) (lf 1103489671985922086) (lf 3285391) (lf 3285391))) (node (node (lf 7527046286980976582794) (lf 9150449835259330035736) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 7449468971) (lf 8486421107193269551156) (lf 7449468971) (lf 7449468971)) (node (lf 14832853149) (lf 9150666041026793046100) (lf 14832853149) (lf 14832853149)) (node (lf 3277119) (lf 1130531064315183192) (lf 3277119) (lf 3277119))) (node (node (lf 117110136283269) (lf 8412535038512355262492) (lf 117110136283269) (lf 117110136283269)) (node (lf 4228341803) (lf 1026920777310076982) (lf 4228341803) (lf 4228341803)) (node (lf 16577798375) (lf 1130534357481406472) (lf 16577798375) (lf 16577798375)) (node (lf 3506553) (lf 855765297221861396) (lf 3506553) (lf 3506553))) (node (node (lf 86322065875085) (lf 9150620974244193681436) (lf 86322065875085) (lf 86322065875085)) (node (lf 954875284410613892) (lf 1080983764853276730) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1657386792662138928) (lf 1103500666028621846) (lf 1657386792662138928) (lf 1657386792662138928)) (node (lf 98965375500340) (lf 8781623061066245931070) (lf 98965375500340) (lf 98965375500340)))) (node (node (node (lf 4630814725) (lf 8412417942723020161048) (lf 4630814725) (lf 4630814725)) (node (lf 15503581351) (lf 819754093060210740) (lf 15503581351) (lf 15503581351)) (node (lf 9003002018649834406084) (lf 1117009263874179144) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3195149) (lf 1130522265135022122) (lf 3195149) (lf 3195149))) (node (node (lf 1433739) (lf 8412670144302153367576) (lf 1433739) (lf 1433739)) (node (lf 11216124835161333678124) (lf 9150566944242804670516) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 15101321435) (lf 1035953265735155812) (lf 15101321435) (lf 15101321435)) (node (lf 3391829) (lf 882780298318970888) (lf 3391829) (lf 3391829))) (node (node (lf 12282159251) (lf 85770363158556) (lf 12282159251) (lf 12282159251)) (node (lf 1564735) (lf 1008906380545622070) (lf 1564735) (lf 1564735)) (node (lf 62129454227529) (lf 137998104920076) (lf 62129454227529) (lf 62129454227529)) (node (lf 774704907143184412) (lf 7010528442413815775254) (lf 774704907143184412) (lf 774704907143184412))) (node (node (lf 4228112407) (lf 8486313016404165951532) (lf 4228112407) (lf 4228112407)) (node (lf 58829979623499) (lf 131948912394298) (lf 58829979623499) (lf 58829979623499)) (node (lf 2056439) (lf 1130511268944838682) (lf 2056439) (lf 2056439)) (lf 112159514787898))) (node (node (node (lf 40133852209157) (lf 7084360455804573614104) (lf 40133852209157) (lf 40133852209157)) (node (lf 90068884478223274941366282) (lf 1008905279020417076) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 53332287332425) (lf 1117018059967332424) (lf 53332287332425) (lf 53332287332425)) (node (lf 3244315) (lf 138004279394352) (lf 3244315) (lf 3244315))) (node (node (lf 1812127763) (lf 1080947480969691160) (lf 1812127763) (lf 1812127763)) (node (lf 1387137825643986964) (lf 1116991671688314932) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 15504023779) (lf 1117024657439916144) (lf 15504023779) (lf 15504023779)) (node (lf 3514795) (lf 666609713886167052) (lf 3514795) (lf 3514795))) (node (node (lf 10268893321) (lf 85769021095964) (lf 10268893321) (lf 10268893321)) (node (lf 1581121) (lf 1008911876090232890) (lf 1581121) (lf 1581121)) (node (lf 1630363545428901930) (lf 1130493676355878932) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 94561892663307) (lf 972885277557686304) (lf 94561892663307) (lf 94561892663307))) (node (node (lf 53330676293657) (lf 1026915279751823404) (lf 53330676293657) (lf 53330676293657)) (node (lf 182524098199564) (lf 7822338327135587500096) (lf 182524098199564) (lf 182524098199564)) (node (lf 8121147447) (lf 138001863180320) (lf 8121147447) (lf 8121147447)) (lf 105557948629003))) (node (node (node (lf 1663115) (lf 864774695634288664) (lf 1663115) (lf 1663115)) (node (lf 3288702989) (lf 9150449850652492824628) (lf 3288702989) (lf 3288702989)) (node (lf 16711884953) (lf 8855473095452583051340) (lf 16711884953) (lf 16711884953)) (node (lf 3195179) (lf 1103503967650562116) (lf 3195179) (lf 3195179))) (node (node (lf 46732801122309) (lf 7084360458003596869660) (lf 46732801122309) (lf 46732801122309)) (node (lf 12953510069) (lf 100064014319670) (lf 12953510069) (lf 12953510069)) (node (lf 9003074085041039229124) (lf 1130496974085505032) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3309935) (lf 7969732107153134878732) (lf 3309935) (lf 3309935))) (node (node (lf 120407060603027) (lf 8412697168098940895260) (lf 120407060603027) (lf 120407060603027)) (node (lf 15235375299) (lf 8456306746) (lf 15235375299) (lf 15235375299)) (node (lf 69826572574799) (lf 1130531059751780372) (lf 69826572574799) (lf 69826572574799)) (node (lf 94567329153068) (lf 8781505956480817807402) (lf 94567329153068) (lf 94567329153068))) (node (node (lf 15235080355) (lf 954857684640268332) (lf 15235080355) (lf 15235080355)) (node (lf 7449731147) (lf 8855419045659984740416) (lf 7449731147) (lf 7449731147)) (node (lf 2056411) (lf 1103486373316771876) (lf 2056411) (lf 2056411)) (lf 123154631229512))))))
set_option maxRecDepth 524288 in
private def p34895 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x100481840af8c02187c843807902de02bc156828920ff07ec13640af82de384c71881eb00b6187c137860120fe029c05781af1cc60a24154835d06b20ba41af908ca11f3f9c15e507f9cc605bc7098e3103d6421c03c861f04de180414482a904da00948348dcb00e641fc82e80d11be141fe154908700f241fc81480c3039e3aaa82ec29500b602d4818864906be18741aa867705d208ca0b7d0870c3e09bc1408e491cc601d4149816f035e073c0e58eab1b5a37c4814805901a202d4324861d0cee4174718903120cf40dc1af82e906a941760b781af210e187c1408e4900ea398c14981cf1d5640a40e58dad00b237c406880b50c8a185c343826f057a0d7c17a835482df05bc81ac2ad0c2b0bd41ae416f9be2421c30f8e63049a347c06782811c9238c40f7805b20ba062c82f8dcb009641fc03c809b052601d4137903506aa0d7c15e86870c2e0fcc1f386150cfa3a1c74b825d006a0dbc0b780148cc319843395065837204ba82ecdf120ce421c30f82811c9242241568e3103de398c149903506aa0d7c8325035a10e187c73182811c9207bc14982e920ba40d2846c2bd1fce08ca845c7230ce542261ae830306b1421e841861ea10b1c9432e50838c020a2c147908180fa0aa483d507f8c3e180405b80bb01aa0a2c83ec28f20f707d41365079816a41de32e90758e4a191a839c66503c541c606881e120c302d43578664a0bf17fc82dc07b030940b6816818f00f2354a30fc61f1cc540ee30b863100c1187e81f8e490c3e09c470982751aa6012c03c829320be17fc6f8903b049a347c830818b013202e4812818505d20bdc17a8dcb1b5a38c406f81ef20b5418602b80d120760a4c03a9061039e072c0e38eab1b5a372c814814b20df037c836c0b50c9241ae30e865502614186149835d06b20bdc17a835f1b5a38c40a581ef20c141a60e39018a0bf187c81f8e49017602fc0608291055a38c473181ef04e209d47098d53009602640c5905f06aa0d7c6f8906520cf093468f5065a0c205140a8814b1b0636b4831c0e102854186068903b00b6078433286690c2e18743398635046a018428480351fa63a1a82fd03f1c92187c73182711c260ab471881ef05220ba417b8dad049a347c6f8905d80b608cc33986170c62033c81d905b0296000c030505b80b6052c0979051846640f632b86fd0cf1406e09780610ed71944330c7230c61193e392864e8c3f187c330876b06aa0bdc30f86610ed640f481f901b1c9119862ff876d207a02e40e781cb038e3aac6d68dcb01be1984813504f87b20f1a3b5d05306be40fc72485ff0c3e276c510825b0eda1dac81e80750176414280dd01b1b594126395870c8c3f40fc30f8e48a0830344818503f80fa40fa30fd04106be413c824903d00ea416405d80bf05220ab47188e6300b6187a82cc2f706b9415e1f383d4a0834104827d049207a36b482b83590552392480dd04f01b2037c80d50579b5a0164824903d06be415c05d80bf05220aa47318e4900ea187a82bd04920a5415603f83d6a0a70c0c1ae50519cc6187e30f8df0a09f01641aa835905d20a4415681391c62413632c81ef0466412e311867aa09317fc0e781c71d56372c2429026a08f1cb4378c7270de1411633d9043816a188c326504185ee0d52819c5ff206540fe1548268a07b37c481dc1af0bfe06c40d98dcb1b5a40e603d9032a06f07bc119503585ee36b2819c0e9031140c615e902f816a23d634386af8e46191230fc5ff01a20af4343868d0c2e187c322866b016a40a475584c3098a07940c5902d030a372a330cdcb1be240b481480730c0617fc24288f502f206a40d386610092027430f83d90d5e0f1c1b783f31d0d40b60c5818d031e360c6a9902b80920262814c5ff07fa409e7f68e96a04b02e4383c0bb06b918a63148706a0471784380c7010c21189e38c86270e0a1672810c5db0c223eec2f9501f895e132280ec5c50b7e0904296501b9b9640662ff8fbf80f606221abc5db1f7d0d561ab80c106a93fd615885968d33165c2d3462d88d6150c7fa41ff8c5a1a620fec1fd03fe174280bc4310c571b142fb862b0e3d4056801862f8c5e1ca2809cff30bed40462ee853b0be5403e2ed86128d271c9c349462f8c5e1c542fb500d93e20cac4ef500b8e5218bc36b84c88a93174c2a450098bb617da803c1f7005540163608430a007178c30946978e561a5a800c4c91fff1afc39386d89ffb175c20b84790952044422046c18e361b02364c72b0d9115262a485fc9ff717142dc8fca84cb0aa41324ff9854e099a7fbc60f0e031674394872b0e013fd62f98ff389921b6e38c871b0db53fc600c8027073d0b8e17180e502413fbe1bc83d09fdb01fc1bc83d69fd703840904fe985823f9e3398fe58e461a1a7f1c6fd0cad3f861d581f98a2a147c2e841f783ee07e42e84fdf8bd60eaa7eec5e90bf93f6e2b6860a87a301fc1e84fd9882202e42614fd79a1e121468b4fd58bb208942834fcf80fe0dcc7e74fd386e20eaa7e8c0d700dd3f3e1f283d09f9b177c23785f69f9712ac3054fc983f609927e3c5f509e63f1638b86e58e4e1b927e1c4a30c153f062948fae9f7f17d47dec6111f771c547dcc72b0e513ede2ef85f69f6b3ed4195833712753ed64a7833116cd3ece20d841d00553ec62bb857901693ebe0fd82a70485) (ReplayFast.packedGroup 6 0xd7c162857b0ae632c2409c26f0bfe3fb471d83ff001e004c0f58179079a0f1c6fc818b0b06020c4098d3b218703540258098903b016c1ff8299016a191c30d86ad0c8a185c343905d0582004c2b983cc8577072c51c80af01460a6400485ff1fda115c15d8cbf1c2a390c6db8e3b080201dc860805b08ae390c0de881d016a40c4324835f0c3a0d5433b82e9046d43060688dd4903b072c22b8e43090a06f403b805b147209bc40e80b5018a033c0658cff1a7642d685a90b8903b09bc03b805b0c8e192430d861d0cba1ab433b8237046a0ba40078013204a0d740bc83c7017e062c1ec8083013e34ea15dc1cb08ae28e405780a30532002415d86fb0ab2426c6da881d1c55426e03a805b03de029c849c25f0cea2886392867e903b02bc00480a303960aec37d855904ae18042ff85c50b7e12146548a210a5a093c14446fb80ea072c22b85ff1fda28e46e08e231d1e06f40f7840121851626020806e857701d422b85ff1fda28e414c826f04e209d42c4859b05761bec6e08e231d1e06f402d80a708024112407d09b0ced1bee2ff83ff0ab21bec40e805b218a203a40ec3ff0ab21bec03a881d0c3a19dc0538df5049e38b240ec649016a06f40db8db08df701d46a68e0b1c5601e4025805b01aa027405383d907e619d4740861b06de424a2c4c45714720a6486083ff0ab2162437d861d0cee2074715882780b6029a40ec6010bfe209c2d3854b103a431c65448278bfe209c65790c7814e43162428db4a18301d42ff8fed0532388c02d80a70cee187432485ff1fda28e46e0829908ae3a3c20081bd218202d20b7c16f19a1430e82e90c181a23782517ca2f145542fe0d8818f016a021c85ec6450e4618f285dc0cb04fa0b0285cc079008202624d0c575134142de2ff8cab177205c44ce50b58c06421c037815b034d421e3018041008606aa517ca2f0aea28b2819c649016932fe0e582a920b128c60f4826c814f07bc11a40a3801202bc5189033018a028c0e590bb014e32fa82bc0790bfe415a051d033014632fe68180cd1bb1028e00480af1462028c85d9033018a029e0208e191c6a01e430085c50b7e16dc129824d0a5a397c6fe85010512142c053809c82df09645dc40a787e60f9c7288e5309de156465f40a39b2e40cc06280a7014628c405790b30012386415185c50b7e03040e38db91bb2037c0668d0302de09342968e5f0a16010403c805b0c0237f40f582350cea186c30c83ab00520db41368015051200fc04e83f31ca140ce5188079015e42cc0048e190546016c81980c1035e072c0e38db900e602d4324861d0cee05bc72f850b046a07a40f7826d1c6940ce51880790012386405790b9217638d481990b5216d40ce0f790b30546016c2ff8a391b7240cc11a85091fda421c72980b50ab2191c30d86ad08ae396c24283cd06da0eaa819d0b30546016c33b861d0c9240cc05a50bb8552422285cc07300ea36e471a90190552009413650b7a1660a8c02d80b50c92187433b90b705d20d741548e3503de08d42858e5f02df093c129816ea16f016c119903703d238d4154826ca16b01e48194a31815e42cc0048e190546016c8418d3f207e01c471a8a31216a42e485b80b506ba02fc819cdd9036206cc6dc90331b2d42e60f780710546016c2ff86470c92186c30e867f0cee08d42858e5f1fda394c2ac825f04f2093c6fe50b5a16a34fa518c0091c32420c81f8e3503de34fc05790b30546016c17482330cee18743248a31216f01c40d790b694633864841903f1c6a07bc151805b05d208cc33b861d0c9234fc03890b3146242de05a90b581923762859c5ff07fe42c67f68e52946328c4843ca391b7206c46ec4a3980f640ca518cd9703663762004c2ad001202b60d79088814b28b40568a30801302bc84380a5001102b62c18a3880130a7c03a9083207e0ab412282f504920d541ae835f039e072c056816f001234bc6938d330d5e338a0b7cdd91bfa340c3578d96801301d413a80cb001102b62ff80ad07fe3fb40b75087814a420c81f82ad015e0bd4843835ca15f195409750ad9fda3702855c061000604ba161c2c3016942a604282bd214f18fc852c7250d11428e03f80c2814b0914052509da13a02d2850c7130ca9427e6128c1d0b06305a84ec65521371c4c32442c38c9a0b0c311c6230d1d426684b8dc50382361284bc1b9037a3692004c2990bfe0af481886870012016430b8d930cfa3fb412f85591b39425603980751b6d029615680a50c29424e35683c8a1231c8c32840a5855a01e483f80af035e073c0e581c7210e01d414f80a51bfa36346d98dcf1c160344200906f0296092467b508d80f2062c0c680990092357a052c0af055a01e483f9087053e01d40e581cf035e02946ec8d971cb6100435782491a0541be02c906e8d5f016401980cd0296187e03080b50d5e18c2052c0af055a01e483f908703da0a7c03a81c70396073c0d78601051217fc13880a505ea0d541af82bd0d0e3fb430b867d04be15646ce805902dd029603c85ff014a034430f90571bc1421e0e381cb039e06bc71a8db71b26390c6ea829900e6016420080d1016a191430b868705320bd41aa835f04960b142cd8e468c3f0a7c03a85ff07fe1564510825f0cfe186c32380b501a236c42428de882df0a7c03a8e531c0a3784747827101a2)) (q (ReplayFast.packedGroup 6 0x433e03d85ff219d434603d85ff005e00c46a08d6f219f038c0cf8186a01f0ac405147298e561ca480750cd9b6e15646e04fd79fae33ba865c0df02dd432614982951c2902b681f80ad01460ac482c9089035e071c0e785970b2a42542cc85290bfe364470a8dd31c56016414980d11fda143c1fe8e22995f0ff4657505983964162863c0d3217143160719068a05702e405e902aa18343048628d23031a34aa862c197031e355a860cd5b1b62064c69740ad999602b22c4c0d11a5d02b686280ad01460ac481f9089218202e406580d10b1234ba6afcd5f028e3632862c0ad014640fc37d90c185620a5402d9089039e16542cc81c7212a430428790b707fa390a83ac1cb20e94306158829500b6165c2ca85090b323fa405340ad81460ac4056507585ee050a641c0b520ea19fa358cc830d6234ea85bc5ff20cf3fb471d505d805e021a817c0b5101e40da707c7130ced32960a4812e990709f413a8df8945f19a4371c7130c6918fe2ff8fed1a1d187602d863e8c2f156471142bb82960782128c5ff07fe32ba0b7c0591949029606c80df0dc5028e00485ff057632bc15d8251015e028c00486010b8a16fc66580a5049e09342d3852d064e36746878e930b36142c64188da814b0aec0518009015e18042e285bf0c2e169c29680a51c0a383c30e859b0a160a246fc816f145d029612a8ccb0149187603f85ff205d02962ff8fed1d26419c2cd80a52106186e06985888c2f016c30d82bb04a202bc05182990bfe094c7f68d9d1c0a343c0f580cf0066419c30e82c10ae6185a30ec05b0d16187431a905ca0cf09bc138903f1c75185e11a86730c2e18c482ec0611907052c6f0461b857609442ff861b0c773fb46ce461b8012028c15d863b19060d5417480af0bfe01647f6861a8dc741a46da461b80ea0a6430085c50b7e388c0f790370cea186c33f825f04e2381412785a70a5a1b8c7494c83815e0c9c71d8e2300fa0aa4134826d06b209bc0f48de1035e073c0e380d11d1e3704200807320b918ee15d82510bfe18ec6418d9d1b2601fc8174c838c760aec0518009015e0c9c641502f855236a6136802907ad320e71d8e2300fa0aa4134826d04de00940f48de120d20c0c06881b31b820d7403981cf20ba1004747463b8576028c00480af0c0217fc2e285bf1906169c296863b0dc63fb47494c83857600242ff8c83195f3fb47114c838146094c37d824f00ea0aec05782990bfe36a413888df9fda381237dc0d1019e33ca15dc0a3001202bc15d88df0ab21bec06880cf195e094c67946fb815e237c2ac86fb05760ffc03b80a30532002464181b31b5209c48175049982a427c2bd8c20a05f32bc1278dce9b5307bc02d825f0cfa19fc30b861b0d0e19d483382bc99970c5465fc30706a932be30085c50b7e169c29686e31bd9320e0f7827320b9237e37d82bb00b602bc1ff807701460a6446f903f190637540d980b50c92187433b8caf19fe094c1268e471bf2142c0f58234995f016c0d980b50c92187433b86450c2e18c4357814b1bf2018412780051c8e142c11a4ca5816a192430e86550271320e81f90c091bf1bec15d805b015e0ffc03b80a30532180413788df0512093c1268e4719fe166c067850f0366375246fd08300f209bc37d82bb015e0ffc03b80a3001218042ff85c50b7e0aa4136802503d241a446f905d01a2033c6d88cf304a6169c2968ded0b36142c65590b719a20efc04b8c7e91bf06cc0dc8db08df70aec05783ff00ee094405180090df6364c03e82a904d209b4137802503d2362483480d11b0a06c482e46fb80ee0a6430082570ab207bc37d8253049e33ac6c68289019e09c484d825f146a15ec40ec67f1027429416046fb8c0217142df85a70a5a36a4371c59b0a163342358c2711a6518fe0188060857700246e980af0012028c12882bb1c2a15646c8805907fe01dc14c860101a206cc05a86450c2e1a1c31f85a71c5a166c28782c504e20d7c6fa8355049a0c1c67d814b11bd18fe0d98253049e33ec3578df48577364402c83ff00ee0a6403e82a904d209b41378025042641a46fa8db50372374c06886af19f6143c129859b1c59094665f800904a20aec31dc3271c451896392863e8a1f40bc16043278bfe3fb215dc0af00120aec1288813014617fc2858fed0df63a4c138824f1c09094640981cb1472425415d85090146002405783ff0ab20c9c6da805b0a163724287826f04e209d46d98d2b04a2012c67780cf00f203547e983ab013a36fc1b6845307b200d46e183c9075e1ac403286250c75143e0e58a390a1637240f7805b0532097c33e867f0c2e186c3438675206e0ba41aa835f057a033c1298cee864f02bc40982bb00120c9c2ac850f08ae38aa287c5090c0618042ff85c70b6e1214658857b195e169c2a88ca518923f4c7108453070e2072286c0d11ba50c9e0578813039628e484a82bb014609cc193448788ae3532193c50b0a1a143c0f7805b0ab20a6430085ff04be19f433f86170c361a1c33a903705d20d541af82bf0af628d46588bc3051208842438327040e332c27985b320921b8a191c3231739207621f8c829027072c51c9095057602bc0518299001217fc70a8db700b63fb422b90c11c76390c1ff81bd090a02d432286470c92185c30d861d0d0e19743568677103a204c11982e906aa) (ReplayFast.packedGroup 6 0x43c606090618a52165a518c0c1017a40dc1198a311b251eb651c81c721e236641508d89019a44842e485bf04620bf40b6818500ae0dac6cb83650f5a4182878c05d21e244a606686fb1bb143c689081c9147206bc02b91290542406c86f814b1ab637a48678d2f00e244b433d86d521e144b606080bd206e08cc855ca311ba9406e02b90ab0daa19ec119800f000a406a855c0570c721964855512b880240a2407c80f046d44a689081c7035e015c8688ddb019a052c03086310e46194409b4b378bfe2cdc1a28af0a24f3fb46f05123835e02f402b85ff029604bc0f080d922454486890816d030a071c51c80571b12366406682a106d644741b290610f6e0d2c3fb5061947236240e38d9906ca07246d2863b035e030405a90310c8a09bc39190d90d0e364c16282590b3241845b5503ba076191231dc5ff07fa18ea890c1c700ae0bac8688ddb019a052c03086310e4619143289121224b0a5472651238316061a890c1c71bb6052c0d78057224235bc06d8130a243071c6ed80cd039239bc0d78057219e350403880b5223f0ff4871511d9c9a0bac6cb511b81be06e403a832505d605dc88090a10cbd44662c88b648d0b1b54342507b9bfa38d403e907aa22f38fc2278e42a22b372c1928e48a22707d4145511181c241d285ed0bd016941de19280b520ee05da887c0cd1ba5443606e80db1b6a28e46c8510b9c6a0c94726510980fa424a86fc14921bd441e51781e09027332c409510580ae031c042806322071b8c320510181be04ba87fc32504b943f603a825ca1f70ccc87cc32b14c943de6d080b4a1eb406407181aca1e70cb41998b64a1e3193405a83fd21df0c9c6f0469b8e4e1a6a876c057019a06cc0f0812f214219a286fc1511b11424e0fd82a704d941fe36a8620a0c328e40e485951b4a18346d65017a0c207926d0c6fd0c95332e6658d8902ae33aa665c14f029a33ca409cda11bca052c68947d1882a11a480b47cd8db6132a3bbc5db0be91b2e39386ca8e331c6c38c46bf8c9a02d215acdbb1472366211ec7270d7d06162ff82b519961ddc3e68a39047a39346cc80591bb603440d981850182072473787d11c7209b483f802903ea38741eb8e01052a39a403b83fd0a1e1abc2cc8d070b2a094c73a859b1ce51f4614987d11cea165c284909b0a5238723e8c40121bd061651c823d1b32376c0d980591c9a1ddc30185ff03120614012802701c606b43e888132125439e1eb8e68a1bf0a4c03a80d1016a143c323859b0e4a39cc33f824b04be07bc70e509381aa030a409ce4d1c720a4c03a80d10eee17fc1eb8e6921260abc70e909b03de142412f858f0cfe166440950939c9a38e4149807501a239d415983ff0a1e28d62cd824b1ce51f4651c8d990366034402c85ff21b209b4140809705220aac70083d51cea39a403b83ff0a1e1abc2cd8d0704a639ca3e7c26d1c7108f651c87d10f9e1ddc2e485bf0c020bf411e907f048a0c0c14487ee8fa31ddc2e485bf0c020d7c3f7859105fa08f43e847cd999636ec3e68a350b230d7c34c859117853f9633e8fe5057928d66658dbb0f9a1f3e1b58d2a8f9b1f346dc8ccb1b760a5c15a85c90b7e0ba411e8db505fa0c0c3e782ab1b9636c41b28c210c1a437a3f7c9e3146a0d144fa47cf80b636dc84a81ef212640da3e6cccb056a1f341b587ee8f9b36ec3bb907f0f9a1f3c4f18a35068a0c0c4fa47cf8c021f3a3e6cdbb0c021f3c3e64d2b8d322d923e6c7cd13c51dde300807d00f20a2c3bb4bfd818a030a3f7cdb1199634ac6da805b1b7236ec14b82b50bfe06d41b280d10fde2ff46109031096a437e22b8dc49a5736d46dd85c90b7e361417e82eb0d322be2665c2b5201e028c8738db9199636d402d82951a560d547fa82e90a1216546d882370b3203447f44d2b856a439c6dc8ccb06be36d414a805b201e17fc84481af039e36c46e280d11fda370403b83fd2061332e056908300f2403c30087d1a0fe1f3e12282888f9b28d41a589ce8d331a641a0834b18411a665a88345161d16461a38af8856b0cbc5e185b70b9217142df86011996164451c82b51c9a0dac5b2834715f20bf41808245049629946fe850104122eba15ac2b516ca0c2c19c8a64856b28e45e185c90b7e180415c8bbf056a0d1c57c82fd0496090411e8698856b0adc15a826f21b228e43e787cd1b3238e4872827104ea38747008d4103de093486782631a0e35bc34090d102921c4c31a80608b2336e41978ccb1b761f445e1826f0bfe164405d80c121be36cc138827d1b6e34ac13582ab0036372c04e860d1b8a130c2018bbf057243ae1b58b64a1bf0cbc6658dbb1b7216443e8826f048a093467780cf21be36d46dd8db9052e1f3c3e68bc31b6e0acc0f790e984c61a0433f87130e4a19dc3449037014e0d1c28490d3858a16642c74591852e0cbc3e787d10f9a2f0c13782691b6e09c48698db319de091412780cf1b6a37240f782630d0219fc38987250cee1a2481b80a7068e142428582c51b9616642c84ccb84de40fc80790e71b6e332c82c90d3111236c46c2814b19dd439e80781c7211143961228e0104e23932871c3271cd1438673483ff1ce9436603d90d8a1bf07d413550dda01e436e0e3835ca1b309ac13480250182406286bc3b1006a019286ac5331f8d434e1268db904e236ca51cc1c51471))) (q (q (ReplayFast.packedGroup 6 0x16542848599046a3f9e7f382c48afb01a42be8343221a030405e80571bb2033c8688df10b2e16542848599058a1a2c3898677046a029c855510f84da3752868c571014515f603487ad1b6201a4868835f0afa376a387c7270e1e16ca86fd0df046515f61a1806906aa0ba42be910d852a376286fc67b0daa196409c50d1868601a4583c7ad160e36c259bc1f5051d2c1e17582a10afb037c0d780570272195c37e867922590d0e0348dd2832317fc59b8341068e2e8a052c5ff160e30041a58b5c80d306441a1857d014a052c06681af0182015c05185970a3638b4887806900c244ec1d9802d005e00c47108e271a6e358c1f9837108760e7a2bec14b019a015c2be86690e2618d432a8061029606bc02b8003026115f60a580cd035e015c0f0818b21a2194432b87230dfa18c4343864b0cf201840168001000a00bc01a90df035e02e406080bd052a0af416280b5046a09bc2cc857d013216546a950df817202f469f90df1ca143460d780cd029607840c581e7221a073c3d6805721a236cc6e284c71b8604c406c80db1aae013c1728167024144360a580cd0f5a030405e80570c8618c431a87230e26194434590d11b720a5415e826f04e209a46db50d1835e237e06f81308c87015c8684191835e064432190671c9a06bc0c8864302960334150901a8c8706443d68343029603340d780571b6a387406f91010c8643b432a8d37031606343898d630d3a40ac8868e15053a0d26192834c83231eb41a188df1b6a38740c88348a21b09bc02b82811c3237d414b8033057a0184857c6e30d150d263d68db50686052c06681af018202f402b81e10cbe19ac1a483250dfa3854346826904de0af470c46438f5a36d40398343029603340d780c1017a015c0c781e10cbe19ac19286fd1c2a190c134826f005e021232fc0df00e6197a46fc7ad029603340d7805705d636ec06f88df20d7062c83581e091bf0bac886434386be0d0c174835511be0bac857910da0ba1eb46dd80df029603340d78057221a018c887c6310e461944098510d817202f4016802f006a350486f8e668f9f030405e81e903de1f3a82ec12d0f5a074482e8e67075e443282ec7ad1b76037c039814b019a06bc05c805702621944391863d0cca443c0f184c5081a0f641f9905d1a81443e05c80bd031a063c6b78d410092437e1f9809aa15f1eb4174835505d636ec06f814b019a06bc02b818b215e078c835d06b0cd142be30187ad03520ba41aa82eb1b76037c09681d1029606bc02b81310ca21c8c31890af21be44362268e6ca1bf131405c83af081a0fcc73350af8296033484ec05700d1237e1af834305d20d540a587ad035e015c6da8e1d00e6037c1a08347111e237c0c5865f82ee41ac32f48df8f5a36d405c80bd127e06340c78d631a6e01240b3809b1c4e0fcc71083af16fd0d0e0a580cd0f5a06bc02b834311be36d403991010ca2195c39186fd0c62192c84e80b5215e37d4868c03300c142be06680b9017a015c030802d005e34dc04c8e190502432284eccaf1c56073c8578e1ca0cf052c066829520350d0e1a188df80ae052c0d788df220219443918631029603340d780c100ae406c0308295053600cc83d48df829603343d681af20360a546dc43438c061eb40d4818b0296033409681af00ae36d403980df2202195c32a86fd0e26192c32f817702f20d0c82b8e22868701cc0d785c90b7e121471581cf05fa38742c88343078602d23d6c1af018202f42ff81c703921eb489788df20ce38747158dd3227e385486c826d04de0094014818707ae062c7118077213a42be1b28e18a13b052c89e910f03c243b4335910d0dfa358c32190cf010a34da833c0c12212448c83391392139419e2ff807500ee419a84ed10911be44bc0e381af00ae427471c8dd5019a052c86f80b50c9243443898003215d437e88480c1054a418472450d1a25e44246ea814b019a40ea84ed12f038e28e40d780bd00ae17fc894909d21be052c6ed91411ab60a7401780e3016a061c322818b0e4618f404282751bb1427689488df225e071c0d780572292000c868812f053a4272894c05d2251452602e9129038e45140d7914780ae187a8a2c29d0526393281dc0572075450669790cf1ab5448e88488df225e07240e381af00ae39bc6f48e43019a01d414e9141016a191432487230e26199432a912306ca396a8a0c1c90bfe450246fd12f0f5a07240e381af0bfe237c7158e6f1bd244247218075053a091470586af228345048a1cfed1d1d450606083ff20c23aaa46fc7ad038e06bc06080bd00ae17fc46f910f1c3a374c657913f1c2a4364136826f00520f5c71180771c320d9414b9030a27f1eb489e8caf225e374c0a581c71c3a443c0d7805700ea0a7430f513d805e00c469b90cf1ac544ee02b80350762018a657c5ff195d237e06088df227310048309028a26f0a9472451338c0214a42d3513186ca0b1246fd131226609142ff88dea267071c89890e3221242dc03a9131225e06bc2ff829d0d5e449a898d109225e05b40c281c7035e01dc89885591c72375415282450d5e37e2898c2e9226244cc2949135848a384a899c0c10486165c0f98e12a26301dc884912f038e06bc06090611cea37c4724829d0d5d44be3d6816d030a28e46c891091b260c9c6ce855921e236b2890c3651b2d) (ReplayFast.packedGroup 6 0x9c473982471c01197e15c80c10b2a01a488487ad0cbe2d9469591150482412232fc2b90182165403491090cbe2dac2ba8e4904e244d232fc0c10b2a1eb40349109222a09642cd824b1c8d18d603480c10afa1654004836b22121eb42ff86350cbe30945ff8b67183a09647248db71c7218340ba81710696390c0e68d930fdf052c876465fa2120d948728e388c6b01a488480c10afa165400483d706d61eb40d780570c6a42541618c2516ce30742c391151ce918d61b28e750c6a0ffc87146358f5a01a48849095035e015c287457d80d24424300857d064600242d3836b07ae18d412382888c6b16643d68069221242540d780570c6a052c0ab865f1a661fbc1388cae9a67445c6c9465f9cde07346cc46358b321eb40349109212a06bc02b86030c6a443469981cd010200bc0d4865f04ea1fbc6dd8d9920ba063c88247ef86ca18ec3f782c313f6161c6e5465f8c061eb404081a9039a01a488481af00ae36dc71c8d93031e0d9406f865f21da0d2c4a9463580ae00cc03086350e261a2c160913104e238e2699c06922121eb40d780b900ae44340e6910f1b1a38046d98d33211a37e4192865ea21f091c034510d848e382a878c645016932be0348caf039a09147055029a0ae39a2657c14b048a363231dc365064a274a2bec069018244e42cc87ad00d2442484a81af00ae180419180090b4e0f5c884824706990f5e8a282971c710d3605a850f0c8a1c8c34391311c7209c47004323a1e201a63d681af0182015c1a6857d03960c8c2ca8599205201a46da8dd31c3a38ac6578073019a02d432287230d0e44c470c406981820c8c1a680bd00ae01a41eb8de9019a396c1b290ab03d207bc1368e4287af40a406083230b2e14243d681af017a015c2ff863b1b62033472f90bf04da00a40f483d71f6201dc6e050bfa12a36dc0f78fb09cbf17fc1fe90ac8c7740a406083230b2e14240d780570bfe01cc72f902d0c763ec41fe9126a05b030405e81e903de443a72fc07300d240a406083230b2e14242ca81af017a015c2ff80cd1fda397c0f4800f000a07bc13690b707fa121405a86450c8e192432587230e4a1c4c37e86310cba19dc369806102fa05e411b834b03aa12e272fc5991f6208d41fe86730e461a1c8988e5291eb02d41b288f505891f3e28d8e5e80d340a406083230b2e14242be81cb069a01a40d78057056a376c3e78e6f00e6033488f8fb0a05315f40e5902905424492814c57d0396387414b8e18864715f40e583230fef1fdc15182a51c391fde71882a11ce90c8e894857d03960d343d681af018202f402b85ff064638c46e58df11cea3aac8148073016a192438986770fee3924136802903d20f5c74b848504660ba4583c19106d602923fbc7ad1b9601cc0d78057205202d432387250cfe197405c80bd0bfe0c940f7825d04de40b40bb817b0006121474b83d507b242fc82b8d52864744a42be81cb069a1eb42ff83231c5639bc6e287f71c860c9458383ff22852c1e3fb8e4303de1eb46e28073035e015c2ff80b50c8e1c9433f82630ab2450a3fbc7ad1b8a01cc0d780c1017a015c2ff826d005207a41eb8e8f07fe16168228fb0864744a42be81cb0bfe0dac19187f70b0a2c1c6e98e1d1c463864306910ca0f70d946004b07960e072c1b580c1017a17fc0f481eb0f9e09b483d860d1baa38ec886c365090a3002583c401035e015c03980b50c961bf436986490e2619dc32287230d0e072c1b58fb104660ba4890860d160e44346f084850321448620081af018202f47348e391c9a1214134826f058215ec25e4b078c1a44341b28b070321443603984010bfe30048868b07890a394a3fbc57d03960dac20087ad035e030405e8db51b7636c46dc8db70c1a0d9413687f703d24432191c57d03960dac20087ad035e01d41918db51b7636c46dc81ef06ca44322c2c0c1017a17fc1dd83d7005209b485b4323880244a40d7805700e602d432586fd0d3e15f40e585ff1fda06bc2ff8585160e0c8c7344b078c1a0c941b1834e8b0b17fc2c28dda946315645ce463b819e37622c2cde1064a15642428b9c8afb0d3403487ad035e030405e80571b0a36446d280730afa18ec5838d9304da00a42c28dad054628c4822c5090755161603487ad1b0a0d346d280c11b2218ec2be8073035e015c2cb85090b0a3ec414a8d969f63411411a4b0780d20d346d2863b1b2215f43d68d8500e606bc060805705362c1c6d685970a1228c611a867b0daa19345184b0780d20d346d287ad1b0a17fc1938d9d064712142ac8322946302d42c2c0cd1b110d3603481cd039e36646c4912100d207346c8857d039e366415085c90b7e0bf402b834d046a365c2be87ad1b0a01cc6c480cd1b3206bc02b836b1a5642ac6d68585221915f606080bd03d207bc1368d92869b015c03481cd039e36643d68d851b223624066834d00e60a842e485bf05fa06bc060867b0ce61b54391864d0d0e44741b582c51a5616647d885951b590d3615081af018202f451886730cee1c8c38986870d3a0d341928d9304d209bc15e8d96868717fc1ff912680d301a41a18b070af944fe1378268a25f03042cb85950a1216647f3cfe7046d15f62be80691bb5448e2ac8e38a21b0a8c02b80cf016a191432487230e261a1c33b82c5046a16642b98509209142ae14a80c10b2e)) (q (ReplayFast.packedGroup 6 0x98c1df81731fce41242c7840306d62e2c5ac8347206d412602b90e49fcf115c6d64173837601cc0b94e79867a097231ac325053a06ec03986349c7f17fc7f681bb001237e473c8e3f07fe409c22b807d2126412412882eb1bc2419c7294e3f9cf20a940dd800900e6015c05a86490e2619547f3910908ae364c06f844d0262053c71f4fe79cf200241a7800903760a940398057016a192438986551fce40a602b84571b22037c2268131029e389a7f3c07d054a015c05a86490e26195432287230d0e0cfc22b844d1d4e3f9c135826f06c20af27f3c6490e2619dc02b802903d2411411a4ea780ae447472b8d97029e04da749c20b06660af2740c1e91f610d3e15280730376385422b834e9cf300246fc833f0b9216fc7248e9700fa424c7188e790786115c17e8dad0b22037c1758df115f205c43f74e799c9201f48498e31067e1fdc0dd807308ae05cc6d64df99bf239d615790609bf301a40dd869d08ae11340bb8e151c7e364c6d4c14f130f0bac80d469d852e0a8470c467d837601cc22b81771c2a0d3e0b98d9282ef0aac0ba417381be0bac0b740098bfe3fb400490e300123a3c0bb8e6f02e6028a0bbc17300123aac1ff807300ae06ec15280b50c8e1c9432e867f069e44247218559064a261c131800f02ed0d3e0b980091d560ffc03981bb00ae0a9405a86470e4a19fc715834f1c86156419281ef04c50d3e0048e2b02e63aac1ff80730376015c15280b50c961bf434f8e5b0cfa166434e80bb081e0f64190834f07fe02d432387250d5a15d42bd83c900263ec234ec06902e919f615280b50c8a1c8c3438361058900262ff8fed0011161603f8da8815f02bc73a429f805e0222004c485001219f4242829f1c76002414881731d2e44ac0de807300ae0c943068e53019e02d432586fd0d3e0d3e1b0834e85f7131425d429f80120a440b984851d2e44ac0de807300ae0aa47348e530c1a033c05a864b0dfa1a7c14f834f06ca378214fc009090a0aa41908e68801305cc2428e97225606f4039806900ae161471d829f1bf239a434e80b50c8e192432587250e261bf433f86770d3e002417d4df99c760c9430687db1fce030a2c2c173090a3a5c89581bd00e6161434ec0cf1ca519f68078e6885f70a7c0348e230cfa39a41ae82e905f519f671181ef053e06f403983250c1a097419a834e8b0b015c03e909304da388c01481e90546161217dc057206d05ce2ff8fed05f605cc03980571d1e19f414882af05620aac72d8e2b1cde390c06781ef03761a741e190e917851a7602b80b51f62191428487230b1e3f4c31885a31d02435c753467d85f63a3c0b9807300d2396c0ba8e430cfa06ec84b90591cdd19f614980cf0b2e142402b90611c5607bc0538fb10cee0f0c389868104c512d62c7859904e6143a17dc2fb056237e417d8485037a05cc03985ff1fda0aac157829100ae38ec7298e23019e07bc25a858d0b463a4c7e98e79006a0ec403286310e4619f4139825c896b07bc2c78509046a3ec433b84b50e262f1c340869d04ba0ae41a742fb890a01a402b90290b2a165c2cc850902ea0bec7348e3b1ca60d64067829306be0b1434587130cee029c8308e22a05312140b980690b2a05d482e82fb00d205d47f380c31ca61804814505d890a42da814c0791a8a0a2c13a87609fcf394c71d833f0c0203546f0836b1a67351414583d584ea18ea17dc5ff07a905d6300807d21dd05ce0b8817505f605cc69982b11fce39ba699cda500d23f9c737835d06b20ba41af87ef1bd105ce0b8817300e6015c699905d05220ac415590291c72447c72680c7005e09d485e8084a0bb01a42ff859520ba0f5603f910d07a94176699848505f605d40b8806920ba39a41ae835905d20d7c3f78de0a20b09c405642fb85f63f9c73782b120b13f9e0348601064a441472142fb80d2015c2ff84851a6637e4158835d06b20ba417d835f0b2a165c7f685990a12388c72980cf052a3f9a886c407018534ce0348601064a34cc882c07d055643be134826d03ea030c876c0d5051d43962848fb0a1c7033c72d50299cde35042429028a19b390c69d848520ae38ea034d12900d142566d68e7501be0c940be508d9b3236742bec57d0799261e1928559130d41766d284851b3941266d683ff1b39409e85b83ff1c91391e2ff90269bf317fc7378fed090a39a2699d0b7090a390a25ec60d097932be05a86450e4618c40324a3580ae052c0984987867a09823d6c185219a372a1e6c5590799197e2ff860d090a261a191c29d226d01a603480c10646197c72690610011197e03483230182197c85990611cc5197e0349109064638d414e87ad1b720c9484a81af0182015c2ff80b50c8e1c9432e867f1fda394c8308e630c6b15641318261001e0cf40bb457d853a0c94008801302fa0f141314323864615f403480091bb618d40349109001215f43d68df11b6237541b5832516ca1564877463580d215f400483611bb515f603480c10afa165400486350cbe0d9451a8e748cbf15f403480c10b2a00241b586350cbe44241eb87ad212a06bc02b85ff0c0234cc6578dcb1c92445431d8b5d16ca0a2c81883c320ae3a5a657c7ad00d2442484a81af00ae32ba699c7ad00d2442484a81af00ae39d4657d031184b15dc2bf8c208cbf03042ca80692212197c73a8e390b36) (q (ReplayFast.packedGroup 6 0xf2e2ac8d92864f0bac652417b806200460a48060801306fc0e18da514723712003d129000e028c3418007800e00242ff801102f6004c1938325173a2e8c2c3836b1be20d3e1b28b5c864f001c0bd85ff199505ee73a8011000e02c4059805700ba05ec88f8e1d1cde376c22b844d1b32204c06f8a350ca2195c39186fd0c6219e403080a7006a14241a7417b801217242df817b064d0f1e22b82fc864f0f1c2ff800900220c9419380691c560f2c57880a505d6369418a88850286114c0708e9b02aa35ea1e5c325001217fc1818b5d06ca37a21e3c011064a00242ff8ba3000e12c45cc84ad160e180c2e485bf05fa114c26a43279cea393400380090b9216fc85883fd1cb605ee22b836b05fa02960c880a48023001c00485ff0b9216fc008912b002602841ff902700fa424c0bd836b06863fb422b82fd1cd20a961b280a482f717fc8a140a180d217fc0578eab098613441b58df11d460d940ab80a5060e225a009d0b31cc50046003806902ee38e485b83fd1bf2390a003c00701461a0c003c2a5001201cc02b85ff1bea001c88483d7016a191c392865d0cfe1ab405083c702f602bc7f68e69102215641e683cb0022004c1ec817904be062c13782751a82035404f417b87ae37d403985ff064a1f0c0be817b001e037406f818b04ba09bc13a8271064e12f4846906108ae28c225ecd831aa6384c0278ea6896f166c65943c7800e442471c8df5054a0f5c0048b07221201cc17482f92196364a050ce75000f37d4152800900e6015c2ff857d0fee02d432286470c921c8c39287130c621a1c32e86ad0cee001c0508e1d015e3fb473480a7079a14241b7834f9fa6399a050c0090fee17fc1928b9d064e028430b8e30814337d40398009064a05f400180d90bfe2e8c0348057206e029c03082e9014205140a19094800f37d403980570afa1fdc05a864b0dfa1b4c32387250d5a19143918631054a002403485ff000e387471c8fed02ea39a405d834f1fa6399c01a836f00ca0f1c1d783d91cda103422684c5096e39ba1a7c07d016a191c39286ad0a123ec40f4801304d60f1c13783d90a1e166420740079bea01cc02b857d0fee02d432586fd0da6192438986550012001c71890290979001e6fa807300ae15f43fb80b50c8a1c8c34382a5001217fc1a7807d209e142400380a1196215cc287826f075600a413540a18bfe160c2bd90971739001e152807300ae02d432287230c62391c0038fd300ca3a1c1d780a0869f15f415280090bfe39241a78a310c1a0dac83d8dd4a09f01f405a86450e461a1c4078fb105d207a40c8826b04de0af2753c0d5013139e6135826f0a1d12f625e8e2a8afb37d403980571cf2451405a86450e4618c42be8e1d03de41242c78fd30b46399c86b8e728afb01cc02b80b50c8e1c9433f865d054a00242ff832517461f0c0be817b001e062c12e826f04ea09c42be8057016a192438986770c8a1c8c343903720920d1c8694e7980d239e40bb8e389cf337d4152807300ae0a5c05a86450e461a1c84490b71c2a39e42cc91311ba939e60398057016a191c39286ad001216542c780bb2092103c009904e9beb06ec0d88dda8afb34dc8618df4854b0a940518683054b002403980571c9a06ec73c8e63054a02d432386490c961c9438986fd0cba19fc35686550da642c475391090afa38d2753ce4d1cc606ec0048e191d4e12f472d4e799cea39340dd800900e601a402b869d1c3202d432387250cba19fc0bb8e35221639e2858c5ff2161425e1a282c481433a8c22981731b59001e0398057016a191c39286ad0cba002401680070006001401783c702f2425c6a983d9031609bc05050d184d238e284bc07300ae02d432487130cee0024818823305d20642753c457089a3a9a844c06902ed41862ff83250c1a2e8a518c5ff1c863aac7f6832514623a3a407c80f0169417614d9036902317fc03e9123102140d60c7865e9cf307bc73c817a9c7f1c94356426180ae02d432287230c6201940028fb0801344a40348009206a002488482610bfe39347f68e7507ae438471f400980124344004857104c217fc82e8ccb9fda4382004c261015e00240578683856201a48444009801209842ff806909861314039805d1c3a393431a8ddb1fda115c0bb90c9199606c47348d991c7238fc1e180df03de28d432886570e461bf4332868303c605c4131505d8fee38fe004826100e6015c22b844d1b3239b406f81b9029e41b231ac4d11cd914762ff905484c344a413043bd8ab22be2130c3270376002403480570bfe130c262826108ae11346ce8e8b01be053c09886510e4619946f081e706ca394a130c0091c7e14742ff806909861314192829d037601cc02e83ff077a0f0c5c290610c6a417422b844d0ca2195c20187230dfa37c44098bbf0cca1a0c0f382610572398a31ac2af0c69418619f85c90b7e115c17e859121d541661b28b648c6b100c2ca451d9c7e0a740dd800900e6015c05a86470c921c94389865d0cfe195428e863508ae367406f844d0262053c745451d9c7e0a7403981bb00ae02d432487130caa002482e851d205241640b984571b39147615785950b2e1474899505d80ae3f9c22680df0262053c75150598bfe002403484c31c7e0a7403981bb00ae02d432487130cee195432387250cfe0c9419f902903de) (ReplayFast.packedGroup 6 0xf340048e2b090a15f20ebc1d71c760c94711805b000e343c72985710d3a06ec2ff836b1bc20d940688b6b03ca034c02082b7095a130c2628b5700de05140f386690cd61c4c37e86770d1a029c89885e10a723fda15bc5ff16ba2dac0038d0f0c063a3c2578b5f077a13520f2ce3b1ca6180469941d78d3a06ec03980070bfe0dac0eb8cfb1c2a38646e980d7064a0d9406887b516ca2d741e18485016a38ac32284c30e46131433281e503ce06340c781451ac634dc024806e83af0dac34e81bb00e617fc300805b0012130c26284d1096a035430b832503de075c32e84bd0cfa379431e861d0c8e0adc12e86810e2619dc119834713d20934144464796ca0efc5ac83f30806377c2c78b57075a146c6f6461d83de0c9402d81bb00e602d40b986470c3a362233ec05b06ca03445b283bf07862d6420190e50b1d197600385ff19e61bec1b28b6516ba0f0c31dc17308ae33aa0ebc05b00121a741b585ff0986131425a8617064a035426880071a06376472b8041097a18f431d865d03b6075c88d83d71b2d19765b283bf16b20fcc2018e510b1e2d5c1d687ce8c7b17242df83c316ca115c17e85908c77001c68181ef064a016c0dd8073016a05cc3238d970c3b1c9433f825d04de42d230bc5ff098613141b5869d000e33fc71a8dd506ca034425e861716ca0f0c33e44bd808212f230bc1bb00e617242df817103ca19ac37e864b016a0f0c1e38698896b016c0dd80730c06180414581a90c2e0c940f7861d096a18ec69782750196278c12e83c3190518ee31e8325096a180c0d4836501a218ec5b2892904ea1ac41e190c1008a05cc693815b1fa118f60038cf307aa338a30ec325000e340c6ec8d3f031e23ac13c824d1bf9185e0dd80730bfe38d469d8dd5031e032c1b2850f83ca25344a3866b078643da25dc64b0169002602d836b0d3a06ec039834f079a12ec192850f0afa12146f4836501a22d941e180b50c8e1c9432e867f001209c41268e0a8afb01041b584bd8b9216fc25e450f808217242df8e5b090a12f605282fd02be3f4225dc0410102035c1b585c90b7e38d46ea90cd054a0bf41ebc15f00dd0f363018601051606a41e6832507ae12d42428de907aa353225ac5ff16ba276c1b282751a5d0f5e2ff8dd91a7e396c0c7848512610f362ff8e351a763754721818f06ca12144a3434f800e17fc67f8d0319e63f5c192834e877b11f40374327831e245a191c13b00dd064681a8ce282f717fc57b8b3502e22482050c325077901a64938917068a246202ed0bd0111004648b83471251002612e800f03de05f471184851c55001e00380a30d06001e00380690bfe00246dd807b0312009c8738007001206140088e1d221238e42ac8e75015d00460038009056a00440d98dda8023002400382b51b7617fc03d80690312038c6b781492252187431887230ca2036402b8130801317fc7f68007030a12d40049109097a28e41e684b50012442425e85ff00f601a40c480e3225228e400381850cae0c8c02b805d0022391c6ce8d731c7600c40a48075207602d489585871d1e0dac1a1844d06ca05ac4504011896a002488484bd0bfe01ec034818901c644a451c8007030a195c191805700ba01dc1e58011016a0ff41ff83c31b063aac0a4844d06d637c40b58365112d0046003818522120f2c02b86450e4618c4008855902f6359a008c6450e4618c402b817b1b05002625a87f7001228e430b84b50fee00242ff807b00d2062407191291472204425a87f7001228e42e485bf05fa001c0c284bb0022004c1fe83ff07860282008d0d900ee17fc03d80690312038c06c91291472015c05a86450c921c8c38986310caa0f5c1938191227a36440088d62832301dc02b80b50c921c4c33b86450e461a1c31e826f000e061416090310ae606447d88237077e00140f582eb011236341408d26864f015c6cb8d6b064e386225dc5ff00f601a40c480e301b228e4287857c8013001c6e584bd1b7237046da807707fe12ec0df800908ae361225dc0cf00fa001c0c28057016a1914324864b0e461c4c37e86310cee1b4c25d8d8505d6203c119857303d239e225dc0cf000e115c6e2860d097603846ab861d02a236c225dc07d000e015c25d864300c236cc016803503ea00ac1b88dbe8977001c03484571b8a015c0a2814305d2114c11984bb1b860014236806487970f2c6d646579ca638d42ac8e62896b39d425a8a390c2e12d403d8a3900d2417c89485ff0312038c40982ab01b21a7402b86ad1c2a36446b18e2300ea052409886570dfa192c44280b48d5b17fc03484b500f6062401383ab0bfe01a425a807b1472417c894818901c6204c15580d90d3a015c28486ad014e01d40f7867b20921b5432c88851b3a28c61758138910b17242df82fd000e06141e18b06902701a4061860310251ab66b386ad1b2512d634e80071b7237046da80cf096a115c2268d851b8606fc6d444b5800e01a40bb8db703de01dc6dc80cf00ae00246e28e5f209212d2409c0d5035920467118d9d1ae61ab617581492035185e0df81b51b1115f602b8dad1c9238c40df82eb209a0f5a287c5ff00f601a40c480e301b228e4003818500ae01dc1ff85591c2a359c6c9814905d604bc32b86fd0c9602d40668dd4897b001c3d643d780ae36b46c183271c610f360df8dad1b3a))))) (q (q (q (ReplayFast.packedGroup 6 0x34470e829500b6001c683801301ae093470081eb00d2166405080bd0182165c28482350ce61c8c34382c104de09c486840a181a206c40038d070bfe130c22b84c50c6a366406f814d0262194439186650d0e078c160818b031e09bc85c8d4080d306c402d85ff0b1e3f64284863508ae08d46cc867b01be053436a86590261004e6ed81b1000e341c0398e6f07fa035c009807d055609b40ba801b07ae0742009c0071a0e3934068805b052a02d432487130cee38e4009824d0699004e14a805b0b32163c28480a6801304cc34e81bb00e617242df836b001202f406080131c46394c74b8de100b60d9406881731d1e073417e8d9d1a560bac5748b15064a161c2ba8e3b227e0b0a009c009018202f41b58133000e17242df86010026073417e80a5014209a40ed817b1ba633cc6f88d8905d60d0c2c883bf00d2094c57f85a70aea2bea0bdc26f0b9216fc17e80a50d3a06ec039817b06ca034469583c303ae06446c88059058615d41908b6a83af38c40c8c05b206105ee2e485bf05fa386488e8363068501a60528171068a01a404b8b2a814317242df82fd06d61a740bd81911ba637546f88d8905d602820c8c0a5037601cc1b280d11a560f0c1e58059016a192c37e869f032215641a78e14832306ec7188e4905d60d220bdc65722164462009c36b0266001c0c88d031c3237640098e631cb6016c0eb400986d604cc34e81bb00e6001c2ff80091a1e388c7298e971bc2016c1b280d102e63a3c0bd84c3064619ac37e864b0d1a02d4612913082f7394c6f080d100e6180c2ff8d450352063c4a9894d0986161c262901682e7001c6878de11d2e06ec03986030bfe44ac30680b518022dac32281710e46254c33290870352078406982be80130dac09980070c0617242e285bf001207940c8817304a2374c6798df10082034c22b82fd1b1201bc175816304a6069c2968ded0a1605ea1a7c2eb06870c8457442518d3a06ec03980070bfe0d9406883431c6233ec12884c3064619ac37e864b016a016422b8d90868703441b281bb00e617fc02d834307fe02d432287230cca0d3c19184c2869f03441ff80070c750d0e02d80d106ca06ec00385ff1a3e130c19186690e2619547f380df14610c8e26280d30082079c15fc14500dd05ce256869d0c0617fc0d484c3098a0afc6e98df1068634bc065817308ae362215fc1bb00e60d9406883231a6e063c3a482be864706ec039805b057e063c6a983ff02e6121c69342bf8bfe143a0c8c36b026617fc0c882bf069e0d941918e3104a238ac24287e503ad0d3e2ff86011be237a4242860d04a6169c25b8dec8647034c020836b064606ec03980d100b61a741ff80b50c8a1c8c343866506ca01bc0a281e7226213142cc84108647034402d869d037601cc755912b090a02d4152864905d21c4c33b824d046607ac70942bf800e17fc68f8cf31fae345c1b2860d180106461b58603035206441a7836506460afc02d87f50c1a38aa1a7c603035206441b585c90b7e37c46f484850cbe029486082fd0086058c193c0e106020482191c365057e0ffc0eb8d4d031e0c8449442bf8bfe3aac6a98485031e251a0c8c0071a3e33cc0c88d1683cb0dac34e81bb000e340c70c8dd90026398c02d81d71cb6079415f84571b2e447406f90de857f01f40f481eb04d60a046fe42b780b608d20f2cd3f019205cc22b8d9683b701f4300907d04d1075e34e81bb00e617fc2e485bf090a18340528c0105fa057c46681df03b612e405a8da10da500261b581330566075c12e800900f20792004c13306d6075c3018601051606a415b834f00120dac34e85ff0986131425a42b78c020a2c6ea8d3b06ca063c4768263865e24a212ec0071a3e33fc6798559064a41620ebc5c90b7e195c8858e6317862d943068591078e396a099c1d7055601f413681e90266388c7298de100b60d9406890ab02ed04ce1b5860103ae01f4155826904da07d414781e9003609bc34e81770172165c2ca85090b3209740e6813304c6152c037844d09820514206816307e6025c15b8dd31c5a389c6b18e2106ca06341d68940856f06ec02d82350cf619cc36a87230cb21a1c15f836511be3622131c00719f633cc37d805b06ca42aa099c50903d2006c34e81bb000e340c70c8d97223a016c06f82390cf61b540378659028a04ca12ec0b906d6006c34e81bb00e607441318323000e345c1fe825c84c7396c2428141014909760038cfb19e61bec02d83652061079606980c283af075c0f28e231c7607bc02d8e531bc20d9406890aa83cb075c06085950b32165c28480b90d3a06ec03985c90b7e0dac00481cd05fa029415b81e5064a0c9c020806f028a0ef412e8dd30a1a36441b2913100b22d9434783c32085097619281bb00e6016c0f780a70cf619dc36a87130c9a1a04131825d078609bc05a90b901a2062c88d8d88877b1a740dd8e191b2e447402d80a7207a4402193c00719f6340c6798ceb06ca0bac57441e5839a079215bc36b0b9216fc0eb80c10b2e00240e682fd014a142434e81bb00e6180c300828b0352079419282b7064e0d3e6e983d51a6d0c9e02d80a703de016c33d86770daa1c4c326868104c609741e182750b1202d215bc5c90b7e0bf470c8dd9223a0c9c69f41e58d3a38d470a8dd51b26016c1b280d105d644ba004c36b069e) (ReplayFast.packedGroup 6 0x18237fc5650c151bf62b3828c82f7073c0bd46f9839605ea333c6250ccd1bd61bb83a28ddf40f411b41e3945e078a376cfad08023ea2374c4a708811b9e2d2860a8d3b1a7431846df80520e8236ec3b321391b562e9860a8da70a54285859b1fd20ada368c64520e51b1e012822e820310b408046c5862a0d6a142c2850c151aee253860a8d7307dc11746b58c62424409846b18bb2174c18e4045808a01ba357c1cb20c51ab6149881d04bd1aae7f181308d5306e409846a585620d6a351c35f06a51a7e00286e300c11a7684886568d3303541f9809c89fb13f434ac371074505d603a827103da05d2347c76b00c10dde1bb83750ba11a3609384a903511a0e065803904fa19ea33fc6791fc604e224ac14b092919f606f81388077016c01d4175852605d233dc071215119de02d8fb08ce7016c855467180b6203a337c04300dd19ae0d986ae8cc73f7c22d465f80ea43fa32ec2972261196e2e98fdc826706cc0994657836628d232ac1b320cd0a7e038829e8ca30a6c84d464d800e3f5a032c05700c9018602b806080cf015c033406380ae018a119c05b04650226038808884bf01d412f417980e605e20bec07302f902160388084879301dc1e4423980b608e211bc05b046d04e602c813882630164098413580b204d209bc059026d04be02c812e810f01c4043464b8e361b9a324c7270d69191e38986708c8b1c8c878463f8e461be231ec6a30d2918ee35186628c6b1a8c32d46218dbe1b7230ec6df0da1186636f86c48c2f1b7c35d45fd8dbe1aaa2d9c7090de9164638486ec8b131c2435c457d8e121aa22a4c7090dd112e639584b88a1f1cac377450d8daa1bfa283c6fd0da5141637e86c68a071bf433540158e4a0052280c7250d4913fe392866e897b1c442d944b98e1a16ca00ac619002902d60668057016912de02b81b1019e0544018818d016912d6154826c892f016c82e449581be0164832449380fa3fe2132c07d04c90b8e02782e2890f035c208409d80f20272223c5d50a010b9e2ec82e687a701fc1e9426d80fa09b2133c07d04cd111603e8fc884d701f413544438ba617f2220c5d7088110fe2ff849487af17fc24b43d58bfe124a04dc0790135026603c8098813f01e404f43cd8baa13fa1e5c5d50a0d0f1e2ea8502878b175428243c38bae111a1e0c5d708850ef62eb843e86c7175c222418380f6060a0c0c07b0301061e03d8186869f001c31f434d82ba44421a4c5e70a910d0e0038d1e8647001c68b4321800e344a15fc0071a1d0ad60038d0a854b001c6814269800e33fa12ec00719f509460038cf6846b001c67941e5800e33aa0ebc00719c507460038cee8323001c6834189800e346a0bdc2b1018505d67f2825e82e7055c0f140b5a20e0182057c56d0511029e053818f031a3b92053cefb03263c8a052c29701a20d9415e40a1a14a19fa02ec027075500ee81b8259211d0026004803b000e343c1248e23049a38140f58e690d3a28e46ce805905d608cc33987230d0e17242df82fd1ca605b40c2836b1bc203441b28ae9057a096413790d91c7500ee0b9824904a6093451c806900ee05b402e82b51c3a376c7268e731c0206cc14a80d103d600ec80c80c1039239bc88f8fb10a12142c2cb80ae807707ac14a807702da061401380d901c635bc01d90451f6208d41e081d680bb0dac51c80690b9216fc17e817300ee05b40c2869d014a0f0c1e283bf02ea06fc0c480c1017201746ec8dd31b9e0bac816912d0cf61b543268621016a032c8a080db014d01760df869d147201a402e90cf02f603441b280b520621914137872321b242e4332818b0321017605081db00ba0d94358903080bb34fc6fe8e3504f200e402e4189947201a434e817500f617fc0c480d901c607446e98dcf1ab60bac0f5803b0466075e00a907f0cf507462ff807b0312038c82f818b037e1a7451c806902f603441b280b520621914137872321b219940c8c1e1028e357c1388d6682f701a470c8d6b1bfa44740f59051026505d651c8d891b2e36340da80d106ca40c4137827121b2364a0b9c07702da061451c807b000e17242df8d071a0633ac14b8059037e0dac37d8cf302e60d9486c909304de0bf481883c3054905ce03b8a39000e340c37d8ceb19e601640df836502e6339c06d814702ea072468b83fd20d905d60038a3919d60164835905e82e7001c67f8d030c02433c671828b04ea0c7c4e9413381b6051c09740a780760052034c05900b63642004c007001201a41248cee80d301a400480070492341a034c36b0012442430080691ca6378471d8365064a2dac5b28e751d2e15d42c18b6716c6152c2d3406980120dac1248068814303440648d3e80d344240038d031cea0972004c0091b6a016c6e080771b761a746dc818506d636c40da836501a2028403487ad1b9601f41ff80b50c8a1c8c3439031226209bc2b98e8104d501a66dd8db5030a17242df806907860f1c152406981a206d403b80a70b3201a2053c0d1036a016c47a40a1801236ec6da869d1b7236c40688dc100ee06d402d8dc51cbe02d432287230d0e001c67791310b3201a46e582530b363722034c05b0b2a163c1558509217d004e0238fd080130024734836b1bb6004c034800704a6341a034c0af1c9a17142df86010b4e14b4739859b06ce427a009ce4d1bb6)) (q (ReplayFast.packedGroup 6 0x208c2e983e9101a17fc30543e980e601dc2a78884874f201c1f4838100ee01c41f086b30a1e0e9c1c98b35102d0e9e1c0807100ee201c14183e907c21acc287843d00a20e841d3819d1046174c412807700ea182c2df881f0886157c67f43ed866e0ccc3a8811d0f350fa6403828300a20e0407a880300ee01c4404839f06e60f8403980770d6e1acc36086c9086a221422f880d0f6a20521d3c07700e234fc67983e0850732cc1f4828307da2e642b6839d873a00741d343ed8506200c65988090d9a205422f8ceb033a208c2e9807107da34ec6a443ed900632cc40486cd102a117c6758d568507200c65988090d9a20541f4845f19d60674411807700ea0a0c1c38383102e201c5cc83ed1f0a1fd4140855307950fb64018cb3101233ac366881508be0a0c1c3881717320e0c403819d1046174c03883e71a910a0e4018cb310121b3440a83e908be33ac0ce88230ba601c403a8e7d1e123e0c141860a87d3200c65988090d9a205422f8ceb033a208c2e9807700e223d440b838707d239f47d18f090c1601dc03883ed100e207c1eec3dd19e62caa1f4c8f5100632cc40486cd102a117c03b807119de354c02983a707d20fe47854cef91ea205c4018cb310121b3440a877308be06744118cef04120c4c3cd4cef80ee01c477f8f71009a0fac1d348f5900632cc40486cd102a117c6758b9911ea356c6778d451aa60f326adc19d1046174c2e2860a9aa7200c65988090d9a205422f8ceb033a208c2e9807100a6354c6ab83eb1a9335243054d57833a208c2e980771d16182a6a9c80319662024366881508be01dc038839f06e63c2c6a6c0d50139351603b80711dfe3dc41e58d3b809a0fac1b9839e91eb0674411820711ea33be0ce8553104523d622185c1088d1b364018cb3101233ac03b80730d9a2214406873d897e1352366ccb3101233ac2a7880d0bfe1b3c2d986cd0e7a2082366c19d1046174c47a860a8a9f1b3c2d9819d10461b341c08387102e34fc2a7873d8d9e16cc412807700ea34ba366c4150d9a1b040ce8823085e119c18d873c99d733ac40a8cef0946126425286cd100e20343a886c1070610546a2843299d701cc03b807108be34ec4428ceb101a1d4424e880707060f7435b86c1086a351619b80fd01f21fb43cd830d0e7934ee03b80710d9e162469d880d093a201c1c183dc9a771b2c36c845f203e20922a7c8210a9e0f342e0844299672094039807700e232cc4068ba3094e12844038815196332c42464cff8a9e2082659c49b083211020cec19d0e2e32ca0cec19d102e1bc459a4ce3847a1b9427885ad085d06760ce8cb30e2e1b2c67f881519de34ec4038ce30de234fc673c5d50c15338e03980770bfe339c406839519c5350620c83629a7732cc38b86f11a7634fe412807700ea158c69788209a7732cc38b86cb19fe205467786490baa067403b807107c20e04673860a9a3708a41734ce780e601dc2e385ff06c6339a67fccb30e2e1b2c324819d19fe202468d8d3b100e0e0c4014d3b80ee32cc38b86cb00e606743248cff10122214406849d14621dcc6658d33812e06b268dc07719661c5c365819d0c9233fc40484610de208f403a8d1b085d33fe412807300ee01c467f848d101a126c1b18381072a0f744034cb3900620942ed8cb3102a11ac2fb4d27882e0f02659c8250bb6200c65985f686eb172c22383cd00a60dd41cf4cb3833a1174232880909422e8e20b84408f970e541e2419d999632cc0ce880d01ea047408788090e7a11a4693419d80ee01c40ce8ba31042158c47a85650ace205c37b88070ee6185c699419d833a20543e584990bfe0cb43cd8d378bb2182a5d1c82500ee01d440f85750abe1bc4381859d0a7a2e8a699c3e1067a0ce41c587510f3604744044d2f903e157e2ba855e833b03d40ce880908c201dc03a8d2f0e2e08f437884311a3716b468d4d2f904a06744048461201133ce28786b28c771b64264419d833a34bc3a881d519e5067607a88250bb601cc038863b033a1d44088873d08de133436d85f68c7718ec37084cd08d6200a697c11d196534ae271802a99e70cec679448d895e123267fc07300ee104c20c8cfe9a4f01cc03b8885082a347e80286cc9a37158440f4d178e2e17da689c1df0999343e08d83629a17138c270802a9a0f118421880f50359340e20c83d499ff123c4064a35946a182a67dc11d05cd33de088844099e71cf408b879a99df01cc03b84990942339a675c07300ee12a424f8ce7901a338e442880899971d4419887ca99671e6c19687ca99631b3c2c483de946b159c51a4ca58556320e0fa8266984b01dc03883de9747205c5ccc56b14692cd640f8b2b80ee01d446f4b078ada28d63b98a31865e1f2a517c7190de5251e20480c291eb01dc03a8563102e207c46fc4db0ac1233608e8440912f0b2c1a58328910b105424746678552436a0f0c1e10cce021240ec04d0135204e01a80cf07620192408c4a50359203e020809a8fef071407481808feb15b41fd47e581de06023e7c365036a02d2097c1bf05d604ba3dac41f093212fc1ea46ad84e207b435647ad89a6182a293c5230a4e1742395c4e90ba11c9e25385d70c151c96254860a86f70df41bd85d08e4701d414e90768e37198415b471386ee0e7a388c41707791c360f586430cc208ca384c0c7005e) (q (ReplayFast.packedGroup 6 0x37f62ee84d91bfa17d27a4c4ab03593c763208647041d3c5e25383629e2b1054217462f8c5e183a411c1b3104507861748816819303240f04ef5832e063477a482381a2208a350c6210d413c2e0d9869d81b604c2341c0db0d39021613e81eb052a1a0c042835f0c82191c7078d5f04660b64174831c810b09f40424e8b852a033c7454eff837e398a77ec1b301693bee0d981e3819a078a37fc4a30dfd3be61e68ef78b960d8a737ce6f09053b1614a829b1d893bc6175865483c7052c0f18060811309f40444eef8e3a17e2755c1eb04653a9e2bd83471aad3a8e2fe83b49d37033c14a8645104618c400180609d2f33bc3bb4e8f83de19da413c29b104d3a2e0df89869d0f1ca43bb468989fe1a22740c5670c1539f60a681b303cd39e688282689ceb129c3884e73847a10d2737c4a7082e0d8a736c69d0c8539a626f84469ccf17647e545fd8bfa1c7a731c2a1130d397e2538ba29cb73b5c0d98ed29ca700bc30f468f8062036c34786569ca3176c3074e4d83d638aa724c1670876120a723c1b920dd390e24d860a9c7713642784e39893a34da71ac0fb086919fe33f82389c63402c30946bb8aca1aea716c49f0c15376e6ed863a8ed71dac09b4e2b852a19da713c1eb05460ada711c4a9077912462488fbe82fb12140be467d837219f2710c42106fe174270ec1bf027138662ec8fda9c2b10140614e1383522044705c0e31f7d38167028e0b107e03ec4ba4e0b81ee03f445f4e0590ce242c07c8aaa9c03100c1d04dfd8e2e1b942784df98bba17ca6fac4170bde17426f8c41b074116be2d782de9bdb0e1c6f4c4db09e1379620f830f07a937861c2854109e11b3e25786cf0b5a16ac2ad90470c1d1b3e25786cf0911377e2ed85f29bb7117c29f8dd9870e338a6eac6091ba706a40d380490139373e168810d05cd122625784889b9715cc26e855a9b9315b404b828a8e0b192c3824dc580f201f42b582290519370e03c807d1b8308741434dbf8a861eea38dc71b00c936ee3d380fd0eb136de05b84109b3b168c2084783865e1e0a25ec4bd1b2f18642174d858ac6182a3c1c3310e7d18f618b8d851b6e18f43c1830b065a1d723c1c7f900f201f414582870ad61e0c185832d0f451e0e10387829b0714f42ef8fc68f070c2c3c18d830e2e1b94196879f1b2e1e623c1c5df0f05360e2fa853d0a862002390c221050d18f66db8761062e36143d5863d0e421d1a3fcc07900fa1fe2390c30b1b0518f66c48d9d0f8a081c6dd80f505ca1e1c16482df0c7a1c847e683150e6d36ee03c807d00f606ac6dcc609051536de197830b06721e1a6dac4a108ea2e8a6d9c34b06ad36c626d84f28f6701f43d98db1031e064c78e4db18f6601e403e8edd031a3bda6d6c0bf017a01fc1ae80089b5310542184da180fe01ec24d8da09b0b36143eb4da5865e1df2346c079003e005c03d868d034936161858d849b4310641eb4d9d80f201f41434d998c1206a2289c5130ba11fe62b3828a8f6701e403e807b1dde3d240cb8f148f5f1fe43d983450f5d1fe61a0834b0ff1365e26d853d09e535ee10e828c9ae701e403d82ef85de35cc78f81931df10bbe6bd8f4a83ff0bbc0ff87209b2712bc2454d9180fe01ec6c6c41f07ad1e0e19687829b1301e403d84a50351361619687a69b070cec3c34d7b9e2e065c7784d73831a063c7704d6f83263bf2101c4171fa60ef2100c201040617426b5c3d320aa12741f44d6780ee0ff43224d638542070c8194d5f83d6082a6adc1c70301355e2f0861098c7150429e8c629aa714dc29d853318b91ca639487149a9314f427b8d459f8a17d269fc33517e934ce2528475119b105c4664d2f89b613d267fca2f0ab933ce2cf8cef8c521c72675c717047a10c2665ca4d06662c3a659c33310b532c6773814f1da52e660278126966b14a41214b078ab20f2251ad1030109040601e8100946301f415480c291eb033c030488581b6037c76a482581de3efa411c05920d92086272881f8bda1742050c293057a028487e4817838e0aa41a946cf8c3a1ccc36785b30aea156c2d4860e902b11d41cf480d84b215d47bf480986964052403c4ab1a65200e1998a6a8fdb29ac19c89e88f3724bc19b8b5a8ee71364279475189961b2631087328a9f1284305448d89420ef21f4c41f087d04ae0718180824b04ac00c8124850715d4308419d99960a0c1f4880d033a205441284af08ba01dc039848d0d9618ea0cec19d08f6208a1f6c41907790fa624f85ff033a208c2e983e9146a20821f4c49f0bfe067441185d30c160fa46128b07100d0fa6412807700ea1acc2878d2e861f0de41d5428390062094039807700e20c3c40a828319d62024253849b100e32c440642838506067441183e910120fb418b87ec87d30c3c51887731006067441185d307d220342ff860b0ada0e9e2b3840a861f067441183a70ee60cd419c87ed061e1e6a1d3c8030ea20e9c0ce88230ba61b2440b856b0c16153c2e383bd10111b264018751033a208c2e9807700e21b24305856d100e207c1eec38507b91b261d388030b8e1b241de838710111d462508ceb10111b260ce875110450e9e1d386c910120e5440b8283087a28c43b9856d0702067441185d30c161d462df881f0886136c595852f09e21b3632586f28d930e9c51887730ada200c2a7cceb033a) (ReplayFast.packedGroup 6 0xce451b41bd877e06f2805d00b0c1d45ee3138ddea2f317b412084df0a8e14b28bbc4df075545d620983bca2e733cc3bb5171882e11dc1de50df89be437a8b7c57b0a6e16728b6c5430c4e1dda247c16d091d0dfe1bf83cca2d70dcc1e84c6798ce14f42a18c5a98cf331c2a08c668dab159436a51698ae2169a8b3c5ed09ce174286ad0d5137d1c4622e8710a2cb3f142f9516389c6085c22345458ac6137c2a283cca2c317ac2e8515f81a239328aec5ed1f59456e24d841922b3014c0278362a253158c894513d9fe6377a6a2cd451bd144e66f48d979b2e1baa89ad13506660cec89e5135a26a44e2615c38b070e30aa83fd07f07a1455e19c8a289a2f0b243878d16a2ab0e2c6715151a2a2454e199833913f545464e383351501453e2018feea29b03e4438514b81f644ae89586eaa2930cec47850d5867a2432695c4d90bba43521ccc3cb088e0e64695465b88fe196a8a2c333121527c619c89f0a2870cd44de51418a8237b289fc52f0b4d44f619c88eca273239c19a88fe8c8f191c1055135866e44d289bc33d138144d619e89b0a267012c04d51318666242253ac33b14e944be06a809aa25b1504536512b8c3210d283ecce320f944a61bf83730aa20f32893c4df0a8a111a892c903066e29ba870d0e115c1448e1bc83d2a0ff0dfc83f512184420a2283fc37320fd447e87990aca23b07640e988cea237095418a806ea2330cc448050db8a7a150454850d9a1b64362837d06f1295445e88b8c4d08e2233a88bc46b08de22aa88ac53d0a7e31a26fad1151be9343e25383971a1d4456199832d16ad44461968b78a21f009c82a4585818216121a1c323068618340c850b3865a42ca886c027003a049a885c32b14b9441e1958a62a153297c1958a74a14b429419690a8a20b0ccc5aec32d16b944061998c10a1ff0b2416f4421884200aa87bc33317dd43c607d87d0a02b178c1a386109a0f12ac38b823d1a0d241e19889068e5f177480a8dca8e331c6439750ef88c211946284df98a6e37e2875c46108ca314a874c5430be5439e2bd8537204143960e290e381d2060a870c347149916c656384af0c5a2a3a218c5b10861437e2a383cca1b70cec1998950a1b3244c19b8a7ea1af0cec4bc4d1f8e2e17d2244c489082a118468f50d38e2e17e2861ce2120a9424e8619092a1a31bc4866c7030b3932662f0857b0c1d324e6498c98a1970e1c5474c938af6324a861c33b0666254a860c5750b063252424c0fd01f6212285fc5750b062b5a244c415091142f66718716a17303f407d8836a16f014c1d150b586762462315c62b086942ce1998b68a163118421a50ada1f229ea855c04f051d42a61998b5aa14b296c1958a708db7133436d85f8992f15cc64b509f8e5217da709d0431c25426e2a38446a12f15d4810509592220cdc53e47318b661cc43085093922a0cdc540422b873208ac1e247198e321dda846c5db05ba3f1a844c57b1aad421e2a88446a0ff08841e2507d8e2e377a366c6cd09e541ee22f846118bd41de1998bdaa0e71c5c2f94dfd84420a3a494c9291bf941be0ea889aa0db29dc19b890aa0d741ac19d8333128941ae482833714e1419e2a883caa0cb0aac2d3506194ce0cc4488505f865a20d282ec21f051d413e827833b20b30cb449950518aea36ca827ca5f06622422826c32d067624ba824c9050662296a823cad70b062b92821c33b065a24e2494c33306760cb4494503b8556165281bc5db0bbe294a6fecdfd205b0cdc19588fca053117c2308a929c272994198890e9bfb23fc1988a549beb29b41958a569ac724041988a569abf129470948098bc62022391c1bb0e4519ee065867a98c714cc6fe4b3580b6358a0b9c0cd02e5080e23c82028d9f035c3374089807202220dec5750d9d05f60de817c8f3b175c6fa478f8066357a32fc53318c50a7614e865e8cbb034432e4779855e2cd23b2c34720051a960e786a482670164099429f818e0a7a385c0730bfe01dc85646f78bfe061c013905b20aa071c004449183921242379c54b07551ace7f783d308320dcc1b1464b86660cb43db4617865a0ce43af455f86721d921efc3390ef10f7637b86170f421e2c1ee875b07be1e3c2b487970f3a14fc32543df80ee01c41ef86b30a1e157c3ce43dd8f1601dc038856b0ada1e5c3ce83dd0f1d192e59584db0de609ec32584f28abf185c3d0807700ea157c3d4461780ee01c430b46f780ee01c438587a10c2f15942b1879d0f1e1e5c59586f70c2e40a41f0470ba05a1c2c3c7856d206d40b681687970ad640de3ad9035865e1e12816c53f0f1540a61c2878a8e17309430b870b0b41409e0708019004e407e1d190179cbe0e8280aca2f0bed40160a58e629ff309c40524fe98556164a7f3c1cf09853f96196832b10bd1e6e3cd832b06622512697c38b1a5d3d3e07e886108ca21ba77ac83b107211944234d6f9dea35bc7a74fdd89421102661c53f0a72150c66148ad916614dc4564fd9951630dc07e895a98cb14c429f853d18c9354e62f8d5318b128d60178a34892303c42484fd7a07a04da7e8c1eb054208ca407c0d3101d3f2620c843e9f6307240954fad8ba20ddc7d4c4e700553e8e28d83aa892707ec2494a35818e28d40304f8581d241d27c1c4a51d0123d601888f49eff07cc1214f7189fe19d27a5c04700dd)))) (q (q (ReplayFast.packedGroup 6 0x93c14750ef897e32168778c3b08d63212394c7291bbd400e2579002a253022c14751278176165287ac0c10b291cee2b185510e7608942238ffb89c245da7f8c07900fe0fea7d6c24505f91cee08184ab0aa2158c2ea8ffb0c160f341f98f3a8207158c2a885d5020608848938ff1088d034e069809c8a3b13841c983cc86eb0f2c22384e1073d040e2b185d5020612a439d851d0a8a0dd49138fac8fe70ccc3f94fad9e7647e21bac1030baa158c25483748fff158c2a885a68a3b15443ff85630baa484c8fc91290a391ffe2b18fac8e77158c1cd91a28e731cec235846f0e711cee39d84710ffd421608892068207158c08185450aa217541e68ff18b8a47e490f42d7a10a18ca081c2d70d323fc4081923f1021040e16b85630d3212942ea810290e70d144394fad8aa2487a40fc1cf06b10b5e2b182d70baa0dd620680b901aa43d216bc5630aa20dd430182d7081a487c05b9127103e089c1b8921485af158c2a886031fe20dd42ea840d243e02dc8938227042e0b5c7d652458666465a637c39b18dd490e254918102221a3210cc4e30432111a920c1ad0352038c5cc523f80a2049a5aacb55184d48f6136923b81761032081d1f9102206a42ff81031ebe48da91ac1ad0352042491a5239865626ba0ebc4bf07d102b615280ad03ad48de7f78008a46b01ec0155233854a002473c8250a4630d0452951fd82fe47f287ac60b21ea06a2917c0b90819487e20692170b4d44fe19f8356a07f014c1e640ada07e02b413a8268a0d3071407481429ebf071c7df4f558ae244fa79dc1a9035a01ec83480e3218a0144004837300553c467888b7308ca2e32788c461243d3b061e884e106e60f124eec339065a277275cc32f065a271a75aceb91e4a3ad40a58f109d733b0475c81511e753b060a381491d8112de7af8ecd1f1e3cbc25b8f54a45b0a24915c4b506d539e681f8e78a0d300a40129069245314740045227880635325aacbc906822d52912c49f084a05fc1e983d6964b2c6458e8461164907fe2ed81ff201146562f692150ba12bf657e9194a4470d14575522186e248625b5cb6b04b2308290fc46b16dd487622385cd09c2138c17381090055486e501846113fd486616782d1005531be1c98c6ea42b0b4c90a4699809a1a62506ca0d144a117c50f52178176165a901c41f2405485616a802aa42747e4908c5a7241f3fd400451c3a38622942378c34a38711a423088a89f7b176c7de462f8bb618ba74dc05b1d3531be08e8c6ea32b2da41a58b1298ab31548ca91c31911322e5b5832d150131be6e782e7059e00aa62bc5ef08460b542e84b3d98de315c6454b31967a2cc2906c46115dd465e65e8bdb17ea117c6044cbda32e11942308bd098df31bc651845f1979315e232846118ad223e1a0888ea4170b5c2e8520996b60d2c5824afd868e0d1457e40e581ca039c2e85207895206b2902c4ab0fe9480e24f83d4a4030d1484451b9895e46e28ffc08b035147f6212843ea3f728f41a58a548e331c6472851f9894a182a8fbc5751fed47d643188c388e22a12428c8c308ca11a442848c393fe11c442948af9186119423488ae918730ec23888c2a3e717ac2964de189b637825a9c5db0bbe2d4a8f8c257077615828f7c0bb01720d6a8eed1dd15c547b626d855aa3d714d466b51e9a32217ca8f3c3331369461e2ef8d448dc3461c3704c2f871630ba8f2c0f523c9433637290cc985f0e1c6174c2987160e1c61451e5810206b28f1c579208147862378860a3bf15d429f8ff6a3bb14fc5494fa98bd61744272c4e51f5145d61c09174a13f0e3c1b14fad8bd63eb213dc57504f53bbe2ed909e84473bbc2794215842a088c01543e181020f82697c38b225634ba8edc333149147662a08bd084f714f413d4eef8a923bba8ebc22305cd09ee13d87030dca1bc46d882772399474e8e985f89a2f177c68b51d58be6474e7e28db0939f0cd44e751d181263d226edc45f1bb51d4623b8ba28c271d4430946c7809e1b1a8e3c025238d1b5625586d48d9b0ce4516459f840e0b9a13dc4db0b3e09cc13d86cd2399461e199918689eb0e0427a46e18dc229f28e7c33315a51cc639891cd89b61572370c33913ed18d631a86e0a2730e1c29f84152271472e19c8a04a2870efc1ed49f193e20ccc8a149f193e229da8e4c0f5086929be4f6833914dd471e0d381a9238b01240934fbd9f7a17da8e1c46d187d47062338a88878f08941e351bf99de377a8b9c57522e546f619a8a02a377046411682e6a3730e0c22f91b7a0023c528dac5752029372e1df8dcaa36715d42f1860ea36345bc6778df8a35f137c1e351ad8ac6449a8d5c563079546a61c18f14a34f15d42ce51a5808e095240fc5d509be207a6c9c4151b25468e2a88227079546861c883c498ab31548ca519f88c2119423488a899ff33fc2fa519d8bc618428cdc3391419466626e85830ab93156231846718a9322e645846b18812cf659e845f1649465e8cb8beca05340a45498ac908be2aca814d199205211ac542519995121194554519788d62f328cac8d1232722cc22f88c6a323176c2ef85dd1699463e2358860a31b13742b9855ca317150c29c8ad8a31315d42f18ff6a2e312a48b8518793860cd453e51858a862a328c1cadd0a862a3a8c0c07b00f206aa6c2c5d51b0945fe1b983d2a2fb) (ReplayFast.packedGroup 6 0xe8c7418dc71c8a39c421683250f81187607f84ad011a1a9422e80f50ba6176405f8c4b0ae218747ec90d88c3b12fc26092692072100c2d1861d02d53f662eb85d920f641ac2ea85d70bb210b423280fd1fb22a5493b8a8ea0f7176483d84651be941ee2eb871912f9312e30280f508ba169c22b8c4a996b181c0e784d49897094c0b547fb80461bca352c40901fd122e2ec85d30bae40a42ea8a0d0412323c83d8cb481ff17642e985d720520c54922408d811a122c2ec85d30bae40a41968f10811b03fc046852f08ba1fec1d686a48ff703fc245808d08ba14bc30385d50bae1814625842d186e1fec2998c3909aa13049438946989714bc352c5d50bae100c1ce8307062a1664303860509aa377422b8d9b1e16169c72786590d4a188c32e8e6481ff122c2eb8c4b2386122c62580f50bae176407f842d114a2a140a9815501ee255c694c81118a7186c67840ff811a17542eb8403073a03fc0a98ddc81ff122c2eb85d5011a100c1ce8c4b08ba03d430385d30bb2218445280fd01fe3bd46298d0900ce18c484884d51bba115c7858d9a98a7181c30d81ac989717542eb880b88ca4a5a245c08d08ba14bc2ea85d30bae122c1d983ad10163154201839d1a12186c6a180f51022312a405c45d18a634a44054b31808e1a52405c80b08ba03d42da85d30bae18142dd917d00d6466c0af845b1b360c1c1248b311c3e169c175817b1cc9466e2ea85d70d2945f6302813b1a123f4c83bd287018534a62ea85d700da3424203839c98a7102440580f50baa175c201839d1a1218744078d431897100c30385d309aa377425f81971fde25c46948e768c3b181c30284d5102245f402085a7049a4a22245c5d30bae176461f8a9301f622cc18a9076811b03d42e985d92522122c30e842d189631ac54980fd12c6314c20886070baa174c2eb8315035a465c045808d141a0e7415c8e4ea2fb030c0e4926898a7174c2ec8a931022035420783e707e647f48cd4c4b8916187407a85d50ba6176422f8c4b15a232d407e89971022035420783e707e647f48ab4c4b8c3a03d42e985d90a7e2b8c65d80fd1352204406a840f07ce0fcc8fe917c8c3b17542e985d72529122e2ea85d709164a4c2a085431919122e22e80f50baa175c2ec842908ca11842458c4d1fb22a2c40880d5081e0f9c1f991fd2395122e29780f50c0e16e42ec90db0a7a197c07e896118a6201426a881124d231b425684c1097e03540b680c31896122c11f861d23e61ccc2b88e50a5231754948929908ca11a4458853d11554a662ea85d725264a5e2388541117d4a4e2ea85d7186e14f461e52918baa174c2eb929125264a566478c9f0a7e30fa949c0fb251d4a462ea85d311ae238c29f88b2a51f174c2ec886f08ce2a4a946c5d30bae176455988c701ee25ea945c97b01f6244a6ddc45709a904ee09d816a901703d430385d30bae17648c08dbb10154a261558288a50f16342d34cff89ba15cc29b8cfea50b15cc2ce47258bae1c92941c0e500553ec67d883d4a503338c83946df80361b7a93fc0cf0c8549f6110856b088d49ee2538395077941f61c1854120f942be85786429c87175c2ff8e42a27f12bc72840d3895244fa020c04101a5012e0258d4ca4f348a41b98008a4ef176c6a25275a28211948b252739b6a128423a927180a20ef2937c5750ab93a4e33a8e0f09fe1a2c749526d8ad20f2a935c4a906c53fde298857b0bc23fda934c607034d499e1508236a4cb306c5b1834b16193c96155826c9b5f0e142784d29934a0efc4c24193832636bc0cb8d288327064c0c68d2c9e373b9c78d818f1e4933be67785a09e3b00e413e8f1d0111498e1588594a4c3175c2a7525d80460e8292dc02f1df542be85782bca3cf02e42074083810621627f5c0191fd545264e1909b865a2792050c1ed04e202820bacedf1db205d476e4feb804e0e8250bc0431fd528560218126942710042644a1189be426a178c05900b60bc22bfc567051112c62bf84b10c1d27b64f68a17142228524dac33b136928464f68a17142626d44fe85411422040c8a449ed862e27b48f38a1394260c4c50b4a13a4b6284c29d89fca4b7497492d525f81f210d292ec225235a285650a854313f9496e508854113f949462ee85830c1d2156928885508c2214a512ca1f144a118c42c525188de11a450c52178af614dc6d947058b3a1c14278513f9f660ef282ccea30be524264a4830b20b224222cbd1ad0aa2169c1e58597242e0abc12a83151e9516ce26d85490b66494427950d18aea44fc1b54e398bfe38e22add0d10ab54966199902888671b9411e84f705ba10ca657c057195d05e62908fd281bb03740d8817882e7131c0db81729f93126c7e45257819e019292ad25505f933de2548cf6a4ab0cfc7774cef99de17d2929c149028e3b0a675cceb0be51dce37286f10ee649468e6820704ae0a22927c5670b4d493604d828ea49715ac77b83c4a47f08041364f0b828e3c2a902c5e9247d47f604b9204845715b411547cb8ad21f2a816c33320590226065808883af12640eb43ed893e47f210cc56b0431096e24d83ec810b031c042403b84b600ea7a7c0f91e9d492633c863700c2001415b4e4780e6391a923c40307a548fe23d8442a44f15342214a4d95f20cb4526521f80a20e7a491c3371245421e2b19086a347)) (q (ReplayFast.packedGroup 6 0x11a41c58d2f077e3e0410382770dfa1d82244c0a7002e01e4010802306a648d425584a500f6069408e87f301ea148c3a387c10f861f143df83bf09121f6a3a3c0a7002e01e4010802306a648d42558dc5094a01ec0d2811d0fe603d4291832f0eda27b43b78769077e12243bf43538d1a029e39f80a70e821fe405ec33d0eb9029e05387f3186e1d1c3a583010fe602fc05e83531ae61eac3ed87f3017e02f41a987af1ae51d2e05387f30f221d1e61b874b0f661ee439c876304b21fc2053c0a70f261ce43b18753065e1d1a3b1c30b0ec51e4e05387530f230cac3a3473980f201f42b38d7a8e6b01e403e8d7a814f1cd439f801f002e04843c987410f221e7c1df80a68e6b1cfc29185f100f2007c00b807b0806159439c87350e8204843ca846f1a3e35bc3cc8d4f090535be39f85230a821e323a9c33d0662370c3b047398e721d3419887ba8e73148c20187390be214ec2a087530e9e0cc43e447538aca100c03c801f002e01ec6a781230906347c67387529a3f35bc78d4ce7844a46b239fc33b0e7d029e03f807900f6029c6c18f4d032e3bca39fcce700f201ec68f81a50e7d347e16c801f002e347a39fc3390ff21cfa6c1c07f00f201ec0538f189a530ce439f4ce78a46339c2a18d2906761d326a7c4a7072a3fc2694c2d90d19347e346812099cf0b6419d868d0ead322629187a30a861e32629c56b1bf91e1e629875d065e1e1a629c32d06721d8237ec07900fa1bf261bc2ff0c792cde19787d293ff148c3bd853d0ee11fce6d080790046007c00b80210246049c24f92348a47148c4ff87f30a47008c29183aa8eb311dc22145238612007c05b85e70ba61d64010852f1b5a36dc1a48449062610342b285a70a46482a3acc52f240a1d6250dc56d1f951d666c4875906621f5a4ffcdc31b4a1f5a3f9c7f30f4d1eae1a283470f551c8603c807d0e4123d676c84ef1dc51fce3f988dd860618f2461c7c90fa614fc3dd485b8f321e8c29f878c873315a41cc44f5882616b427a926a8e0715a41e646618482159c2a58255060e193e30d828e8a0b129c1ca8ef70f95130e8b28de88687150493a41db812e15b46e48fcb03b6420c06082ab0986493c129834288e7025c2b6817f00562cdc6e444298ad6339a14fc21d051108de2ea85d70d2a393a0f8c38b1bd1054e881829e8277216c43c80fd106502362ea85d30482155a043c485157d019e37284f6807b02342ea803d00ce10b4214808701f604ec23288ab00ce023401e842d0852021c07d813b08ca22d4033808d007a10b4214808701f604ec2ed84331a3d04ee2e985d72326174c468813b02a617542eb8403073a3a0c2d18e8482a7174c47285710ba618142d3854b11ba160c470413b8ba623942ea88d7010e238c21987030b3a15d4470410187ce026606a840e810f4a3c2ec806d88ca11a44304067807a174c2eb85d900ce218c4618ab280cf019c01e85d30bae01b4463846b114901b62e980670bae11b42378c3e80cf019c2eb803d0ba6322445e84712385019e033803d011a03d42eb806d010e23042eb833910a6026440840ff8666225204cc5d7114a175445f808b012e22dc1ce83851d06152c207408780ce00f407a815302aa314c30381ac80db019c01e80f50ba6175c03688c702a60554694406d80ce00f404685d50bae021c2388c3700da3102043c5d70bba175430288bf114a232426c877706721c5c4298fc70dca081c6d7828f012e22da036c08d09b24232033c03d0bae174c033806d010e03f477a408780da17642e98f4f106101b62e985d908d203ec07c891280cf00f42eb85d9251a019c19d91f480cf4a342eb883b08e2255a01ec315007a01ac8cd803d00d601b407f8145011a1174129824d02be3a0c72e8deb1c1a369c06880db1e16194c8508487081e18943278669098a0f6404481011cfa353c0c5809900da16d430285bb04a6057c72e82891bd6116c1b28e71039e28c201eca1b010e03fc0a2808d0baa174c01e83af1d06155c290851b049e142470f8e851c06393c713866111e900f650d8087011a175c2ec813b028a286c07f803d00ce18dc28286312116021c2ea85d30bae18142ab85210a36093c28481f11c3e385c2168c3d179a11cc15c89fe83e317542e985d71b760adc11b81f103d6380c2168c3d187e360c61b4dbb85460a547304cbf83d605ce14a82b682773a0c2168cbe810f03fc01e85d70baa0e741f980f50c0e06b422e816b07ca0f640a285bb08ae04ec26a83d50822438c062819300c218cc31b86250a06021c69681731a9532fe54283331799286e6e38cbf1a1210b467a80ff0baa174c0468d190aae142401e814508ba175c302824b19f2340402d829503d60adc33a86790c4a14147ec8dbb19c20a3c13e8089070a286a6ddc60701aa104420783e71a1a01dc1b7801501b636ec6744fd98bae18142ec8a8508e60ce44ffc4c513fe1044205808f811e0a3a65fcdc719ea03fc2ea85d3011a34642ab85090bae0e741ec824b19f2340414a81eb056e19d43128089197d371e046824f1a3100f62ea85d7006200dc01e8d09197f33841f9839c903b0fcc40e47fb8baa174c2ec8ad101fa265a352c1bf0d3918761998bec81ff0c5407f808d0d4a11743038cbf0ff6312c061861d09a9312e30384c109a91fee2ea85d700f601f400b80230ff6) (q (ReplayFast.packedGroup 6 0xeac28482b70cea383c27f868b041e197413782651dc1072e05982531d5d02ce0e68ee10396071c76b8ed3110a02cc150cfe30cad02ce0598eeb039a3b840e78ee9038e3b5c06681e91daa01cc3448edb00b606bc15084ba83d310041fe8eed03d23b92150c6890f923b6a0e6c1cd1dbd07a61bc8fa2839b20040f48ed31dae03340e28ed500e6073477480b31dd606bc05c8365102a079c26284110d123b6c150805b035e16642d1865d1dda1d343434815900207a47698ed7019a071476a8073039a3ba43448edb0542016c0d786650a06191492485091185200642481e990aa1a2476d81af10a6398a059c8530d123b6c0f48ee9016606bc40a8ee500ee23bc40088f31dc22cd4707888f05420bac119800f02dd23ce0e5887c91df205477280770d123b6c0f48ee9016606bc477913b00c23b8c0028fd30a1238ac76f48ef8d123b6c02d81af0c621f246b346a99daa2214354481586f21a2476d80c11a4634841878fdf0a121eec771803507620194318908b104e3b747f6841f247d02ce05c80a903d23ba41fe8ee506f202cc1d88ee307ca48bc923840e816702a40f48ee9016618c41fe8ee506f242740328801005a00d477183e5102a48ba0f4c6891db606bc0e681cf1da623cc77040b3a11602cc3448edb11de142441382b71dba07a4060826c91df424405486891db606bc4778ee111863ba40e68ed311e7401476b48ef8396071c76b8ed3110a195a461c3fd10e70c3c77246899dae21cc344814b1093223c400484181a23b5a344c24910821a2484881af0396071c769888502611a26318868910e51bbe14c86ee8d131a2477582471dbe49fc76c46899dbe212406080cf213a190c1d98ed91dce3dfc2948eed08a61a247694849848a3b6476f82491d5e00cc17480cf00c218c484888410396071c76b88491da520064008ee6917b092c76d488f88a63b4a43ec8551da5216e200844d1dd11a2642d8ed70d12052c439c2491d5d216e1248eaf108221560a58ed69083210476b4853819e3b7a344c249039e3ba420081c71daa3abc06686891c8d212624a8ed49083030476f84459d5e3b841b28297019a091476c90af04de09c42228edc8ddf166c162468985323b7a14dc1ef05363b8c76c88f5007e09c43e18689041d04de37781368cff0eac1b88ee2847306fc02c82eb0cfe40cc0b78e0f001e08e233fc00b001a19fa41dc07503de38aa40cc239207a19f22c3ceed017610041ff8ee91dca1134773844d22463fb472f84bf08220d2459e858721de31a465c845f193520160a2814b02863b4a351c29304e21a8c85748038766033c318909d1003055c76b47f3848a3b6228cc6750cf2288427f8fe3026e04c41758003110a3b8412681c714623b6476e85191dbd1fc61268ed88fc3003c15b47db831606023e9c1b5052e19123e4c2951dbd1f1600782328f8709c416047c180ea3a3a3ddc3e522fd194613886508e97142c3dd874a8f7f3b4c22b8ee88f770004006871a8f733b4c658898685f7115c3798ee90822100430681c305f514660f6827104160cb487e45138a32144a3d9c08b03591ebe2b28dd48f5731543d1d1c3233e11c423588bc8f3320ec41e8461108d1e56645832b10051e4e1968b5a8f2327e419589e68f1b159c14f47878eb20cbc19a8a548f0749945de834116991dfe5a38c1306822ed23bdc77b16160d2c5b0477b868e0d1457a4775a4ca0d1c1a28af688a3114422485d08ee31cfc44788a08edf217c19d88368e7f1cfc43e476d95fa2d5215dc0cd05751da619589d88ecf215451247638e7223220a0c1410ec317bc22d475d8eba1d8447980fb11cd1d8607b80f9136d1d76429882f01fa212a3acc33306720cb44e947579fca21fc199885c8ea7381c3a7c03d1ab91d3620086448e970a8c1304747809a466a3a0c84112ee03ec486473f90e621d239cc849229a245239bc35d06d51c867f3836a8dfb0d1c911452396662e5c1a08bf6891317a43ac43a5866e0cac4954353866a0cdc47740a797aa0cac5bb402180420c441a980a70e760e943909134874b18f405387f905fe1e1a1a9c52306a615041d287670672122429183530a821f8461b878c89130e9419583350ec1049e08e8126874b1fe4053435386a61e6405387f906721dc21a9c7c9014e1ce41978770814f029c1a98721166e1dea1a9c7210a46150c1a9832f0f750d4e29185430ecd049e2549180817b02f419d8d28817b02f43a040a7814e148c2a085431031029e29188050a7a2002010c0a70042148c6df87d2814f029c010873f1911029e03c807b024e06940538dc50f05049e05380210e7e049c3d18dc5065e1dea093c331014e1cfc2918079003e005c03d852f0a8614dc1a98123024e36646e283a51cd20cbc3ba43a5844a029a1a9c78d023a1d3213bc5691a9d029e0108523118609dc29e80a706621d5a053c021014e230c03c807b06a509de01080a7118601e403d82770e9e0d4e6cc8735065e27fa13bc0210662230a053c0210e7e216a010c35300420e9439c832b0ec100861a9802106160cd43f84021814e005c03c802100460d4c91a84ab00f6069408e87f301ea148c2448277065e122405383530a460e9403c807b034a03d43f9811d002e0084011923509560cac13b43a58e721d8a13bc01700460e9403f807d0f821cdc3e187bf0f92) (ReplayFast.packedGroup 6 0x3abc76f823f1db621040598a311dba0c3c28487bb104e20ec771908b006a18c492b83af1dce114c2268ed303823ba2076c0ed02623bb41ff8872826302cc0768eed07fe3b942c390a281db0a447748edf047e3b6c14a884100763abc0dd80ed041e3b84098817a85233b7c11f8edb052a210401d8eaf037603b41078ee1016610041fe8eed1dca0ac485140ed83763b4c76f803b1d5e02cc42d8eed089a3ba41fe8ee5214603b476b41bb80763abc76f823f1db602a40598d231a4206ec0a182e908aa114c22b8ee71dd210041fe8eed1dca078c098837921460ecc1558edd092e422c3189257102600b4771921522ba3f4a0ddc0b100763abc76f823f1db621040a2845308ae3b9c77484011dda078c09883b30df204d4770866903763b5a119c2331dd103a60748eec847f0a441538edd055e3bb476f884100763abc1258eeb0b36091476c86ad047e15643458ee50dc61eec4098ee2852302cc061802300423bac29083aa847f0a4c3e141fb881e07ec7ed4175900a3b5a09cc1450285028614c903280773b7c12682531dd600ec776802101ae02cc0618ed90272094c775859b0522210476b850b03d60adc3698e0f04e21a2c76e865d05523b8201dc2531dd6008406b80b30186210476b80a9055e0aac1588edb1dba3b841b2824d1db205d4050803b05d20bac769815f028508ce0db8ed6826b0a5442080a901661b8c707909d026a051465882e90285083e76981bf0f7107a61d7867e83c73bac2d181e30176164c28d8eea83c73bac45e8eeb1dbe3b5c42085a301660a54129824f1d5e3b6401981eb03c63b9c0ab870d0c860ba431886392116188c15b8233047e142477086a31fd23b720f1c033052a3b5c42085a30152104426284d11dd207a40db820f1da63bc433581e31dc201cc0c58d5b1da9083e2d1805b015202cc6918d2102c2050c10782f308963b742898fe8847f055c052833d0f9d08ce15882ab1dc23b7413980a4841f01d405480b3089e050c77482e903d206dc81741fb881e128c20841cd83f60ab413641bb898e06e61b281e68263008c0108fa31dd503a676b8eaf1dbe04c476d81b91d5e03b407441b99dae3abc0988edb016603b430a413181da02cc32a8ef105d20d7477040f18a124922076c2af05623b6c7788ee081d3052c22240a981d23b4c02c81cd1a463484076805d0a1202a40988edb0a5214847768eeb01e23b5403981b903761afc311850d041e3b8476f859b0dde0d1c2c5420f80ba04c476d823f01da0ba4059835c837701740988edb047e12ea078c0ef01e20a6a098c0e91da604c40bec1b31dad04c676f80e91da604c4757805d0a12073406c88411dae052c3559248826303b40748ed302fa02cc02e80a901d23b4c76b81b3041e142411f82a91dbe3b6c76e8841107502a60548eaf01da03a4769813102fb3b84175813984923b6a098c0a91d5e017400f80b301ae030c1588586815303a47698855027202a4058805d0a1203a476981cd01b242740988fe324923b6c29485211dda3bac42d82c48273036405880e90d6a3b4a09bcee114623b72076c0e91da60734013801901660eac28480ed1d5e083c06b8ed700de06cc11f8145026e3b6a076cedf004e108c1d580e91da60364076844d1dd2070409c8fe310aa210428480e91da607346918d2124923b6c14d852901de3bb476a84011c8d03b676f8841004e0eac28484231fbe03a40e68ee708b632c40768fe30c6e492476d85210dba3baa09ad257000a08ca076c0e91da603642268cb1026903ae175823281d3073406c802701d23b5403981bb053a03ac77682b105560abc76f8ee11dba3b6c420832500b6115c7748d6b1dca05f41fe907881d73b7c0758edb0376009c11f83aa81d7210414e80e91daa01cc01384571dd210040758eaf208a210472687f081d70a740748ed500e6073407680eb004e348c69082611fc23bac22982c587663b9a130c261195e142401a867e853b03a476a81b11dad06ee05981bb1dc204fc1ae41bb804e12ec0748ed500e607340dd82c51db6016c28c86bf0d0a0364012826d1dba07bc391833d0539146622b8ee907fa35ac77244bb803e02cc5fe42c585f203b407580251a463484121829b8a4a14ac2e8420f803e035c06141cd852200941368edd05263b7a031c0cd02ae018a0e5c2eb1fae499a0d2c01d00dd02ce76f80b31d5e1a2476d80b9034a10448f384a3039607341078ee1049a057c76c8ed305d63f42107c1cf02d213520e6c1450d123b6c14a81af0172057c28c8ed2839702e43448edb052a072c77580b31d5e0304009806f008a23d400d801d005a3b640f59045056e19d427f820f04de09c41338edc834b02cc75786891db60a540e58eeb017216641268ed9039a07ac14d801300de23d48d5801d115606943458e0f208a0ada0d2ced701a21a2476d82950cba0b1477081d3038e06944ad429b8d123b6c0598eaf049a3b640f58ed701a20a5402d81af017205140af8ed305361a2c32e8ee1038e073c76a8ee900e640cc28c83fd056e3b94284830e85371a2476d82952142383c11982eb1dc2071c35441cd8b3202cc75781cd053646b47e941cd83963bac47a81cc8537004c023816906e2407a0e6c6891db63b640f581cb01663abc76b80d1052a3bac05c8ee3053600fc1d68edd1dce05a4037801b003a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2a3a0b8c90f0bfe06145328171157518fe23a84d48b4b169425f8aba8b4b100c5508a8f0c862abc1c1863f0c3e2b7c2d284ad1e2a1af430c8fb90e3e2b847288f551bbd190e2eb863f09a210242d2841724e6384c67b806f0642153a31fca8f0c3e2b7c238846510d62abc7fe8e128c3f1554902451189b214d428845a595c2158c5668567138215945508609097e130454785a515be187c204833d121e098431f8aaf08ca41f231fce0b1745187e22e847520fa2aba2d2c5a5240918564e0832f14c918362b591208b5f03f421a45938b26335c2c18cda8b2715d42bd8cd28b17336466f857319b90fee24e8569079e0e441fd40cb80e2015c0638e52807307ac13e80cb00723a4a2c3c1b7036a1ca2295c4e704d914662ba90cd1bd105f62bd817c8a27129c1de450d883211d425f81d70f6a0dcc3fb86628a17137c8b04507865a26ca263c563088d090e15682428977105c5d183bd092f01441b883a0892b0cb44f3445985961c3a225c2b1039e414c225444f95c60cb45e2444b8562207a222c14b1df9098e07b80fb128907260e488ed065623aa0e4c33504c5061e19e833113cd06060c0818703920f52005c3ff00151086545835995060e2c54243258232042427242fb80a21bd217cc2e517310b163a082c501f203f443442c5918203dc55642bd8aea473215dc34106962f72155c1a90092069a153c057052a187a073c0e708410a862b38e42853b3ec46c6429b9a1608a40754293809244ba148c0490135000e0018cc30522150429d8cc08523330c66684eb198647aa130c5670f5d08fe37286930b5e13ca11cc56720b908ce90c82e6841f0e2c27841f3872e3c5a0f4c56d051d079e5b8832b179d078e013801d024107860f080f901f624420f0c97901ee2ac20ddc5670ada103a0bec53109b21c1209ccad50a6e2b7209bc41724f504ce23c8ba282630b440848d1a81e315cc29c859c81db403c1ac40eb8ad60f12074c0330e3502ce1c083bb23f902c61978a5e815715ac1108a1081530fac8b540a181a2028201dc73f0ee20d1c1a5887e801f0bac099903d24cd00361f38d4d003a0f4a005c36f160d000e6a9865f18ca31aa000cedf00020a5c77082931dba0a6477682951db60bd47e04001800200ec0058ee51dae03c47698eaf001e3b6c00186312122422c18785090fc2195a005c0f11da600ec1ff80e880073b5c0078edb01e23b4c01d8eaf029603b400580c500c200340018ee31fa614241509248801f1fcc0788ed300763abc0a58edf001603b406280bb0166190c31c8623001e3b747fc86a31dc1003e31c86231dbe002c07680c51f5e3f042908eed1dd6166c09a82c080170004174800b1db603c4769803b1d5e3b5c32a8ede80170ba405880f11da603b4062803b1d5e091476c8ed702961dac321400181e23b4c01d8eaf10aa04dc0008edb001603b4062803b1d5e015c30f802d006a00cc0548ee2801701d48848edc800303c4769803b1d5e21540788ed301da031401d8eaf1dbe002c1af80010c6e18e428186231dae0af40d9833d0575000607680c500763abc0308137000202aa005c00b01e23b4c007817d01573b7c0788ed300763a6c757400f81e23b4c07680c500763abc03a807301563b7476a81e12035002e07680c500763abc02b80f11da63b840df800b2066383c85081311db60bac075800f1c3904c609880f11da63b840df803b1d5e015c07680c500161914318800d1dc604e4016803301533b640f980ed016e02a40bac371005504e609880f11da63b840df803b1d5e015c07680c5001602a405981750c3d003601d8eaf006a04e2005c1311dc203c47698001001a002c76c81390c62422c07582451db504e607680c500763abc05480b302ea0182005ced700763abc00580f11da603b4062814b1cd904c67708edf026201cc76a800b05d203c4769803b1d5e02a40598ed706ca1f6c3f7413584de124a098c2e901e23b4c0df80ed018a00ec75780570c8a40cc33290a101e23b4c0df803b1d5e02a40598ed71dbe12541b28ed50fb60aea078c4531dce3b7c0988edb052a00ec75780ed018a04d409c8ed703d2140c0ab80f0826b114c01d8eaf1dbe04c476d81350cd204e622b8ee908a63b9c76f803b1d5e03b40628ed702ae06dc26381e706be0d9477082f723dd04c605480b302620be40a141319dbe03b405d803b1d5e02cc6918d21027a114c22a845908ae3b9c0fe8ee904861de428485211dda3bac20082991006166c31f858b0c1a1b1477040ed81da3b7c11f8edb052a00ec757884100ae02cc09881e30042030c1558edd00ea04e481987c10dc61424409867e827304c405981e30042030c15881ba826304c409bc23308ae396a098c1311dca01dc0768edf047e3b6c14a88410166083c3e08139026d083e76f823f1db60a5442081311dca01dc01d8eaf00ae03b413085091fa607a47718ee7006a114c43e861e827303b476f823f1db60a5401d8eaf1082015c05480b30cee19c400282e905d6187c09c8ed283773b840df81c30f7d04c61878509047e3b7c77681311dc203b476d829500763abc42082391da6114c22b8ee71dd2070c0dd8eeb07661d2a0ddc1311dc203b476f8841047e3b6c14a82391da611541bc803b1d5e348c6908fe10376492428382fa837702a4059814505e6050a098c0ed0076) (ReplayFast.packedGroup 6 0x189a222c033088923de114828e91eb12b433448f3823a33ec2e7926a91df047467d85cf088123b601b80c89183230417348c38296051c67248c18b9e3f7245ec11d24d5223e24d8d408c8b14dc32248858ad61c9243ec21d19f519162ee85730c891a8604b81e886d31a841b448738ace34da298c4d90a6213c2435c8f70676270a42dc41d1f4121562b48395094e3be22bbc5770b39214e25483c290933e847cd85591ef910de2eb80e5086e013a422d109051121065e2853f16f920ee6338cc9222a336a40fc42115560e0c54e481d865a276240accbb21d6321a409c5691cd120161968bb8831f3d5c781818f1ea5200e7d983629003041c1e0455d8bea1c5c378864504e21572399c5dd19fd1a2e89283330e650bae198832d12250b5e19d8ace825f0bac0528297025e1a2a06ec0dd05ae162a3fbc5cb22460f523a6c0b908210046008874d127d1fce7db8fbb20291fc66fc8a2f23191fbe232846114051f8602192828b27078442280fd10d9061e0c3893d065e23e22c5c031019a0544030441d8b26162a10ac5cf0836107410a8cfa8fb70e2c895820e8f9f170c2e6852c8f9b088407547c98a6a13646d747c58f921f148e08aa88f932184432845f10c51f16236846315091f0e2a684888f83022485390ba8267105c0998479020e0dc41de47bf8dfa2dfa3dcc01724b91ebe11091ab0f3f19fc14747638982050239cc7390ec625f407b8ab481e704fc0794787979e15045fd44fd80a613f2008c74d00211dfe109821f00551d363a6895306962462246c41709191dee4cb853f13511dc63b8928b01f203dc5594771918e211c07e886e868b0d1c1a28a3a839748c453541bf837e072a3b5d0db23b91d361a28341124d1d2e79392531e791d060ef81d312651cfe607832b17611cce19d89428e4708848334721981e0ccc567471b8ef61dfa386cb61066e24d2382c5c30b7a17242e7923e8ddf4184196833b12751b7629e854316ea0cc44ad46d388d628fa362c5cd0b8617242e7820122123c94296418183020f5a35dc32d157d04562eb86ba820f041c08a802a8d7f15542d345978ac6165a35ac12724851ab62b68e3882cb059433746ab84de1e1a354c4a7213d02b684180ac82b7056c50b40dd831a0372351c49b1a051a2620b9272838b071481c46858bfe3fb493180088cff035440e46778ace48b20fac1f5247919c62b3828e8c870b4c8b3404f809e401a30ac1630d9d04be8508e0f0f8a04ba2d8c059037e1afa117c04f005604845cc822f0726034a1f5c04d06e60fac1d045a5838e28c22cfcfef03ae103223dc11b02161392239c59f09ed10fe1c5846125010d9e1b386da879f17fc7164319a17a17e2081c1032159066e23b84ba8273159c39241038c2a0c5c56f847b032a243c0818add03362b8409c8abb083e480c1e784ab087e1e7c2b6809720ba11ca09cc5db027216c20edc34b21cd066e09c8103081506560c58e12820704e430a8567151e040c55782a103b63fbc70987250012420c0c2c08b081905c62578e308207190c18c8103159a15046ec90d282070c6430a81030e2e40440c24103863208f4365810302e22a82081c23d0c920f641c183e3086a066c081890e82e32b842ea8139158e1cec4878171093a2aec6c981951b51076e09c86150bae129c150817103b62b8218cc139158e11ac236831915bd11ee2568ae10bb604e4563867108f621ac32d8adf0b4a04e45638ae11fe64022307d24f0ae2402a23dc67108f604e45638ae10cee18542b3924f0ae21c843078e430e662abc3108463099119de09c8ac714f619c4570867715be17a4184844321c21174718467783be11bc3e690088ce311ec338855515bd19c6547852f02722b1c570846b227916962358a8e86330c64435447b95ba04e45638a8f0c5a2b7c18b8a7b02722b1c570830906364384435846d1c6104e623d8adf027212b42d28add240a154c2a68ae1159a3fdc56a465f890233da23dc47b15c1191667985f488f716948c18139095a3a1c19f8a65068a0dac53d418581562b5209cc13908ea2abc3228acd15c2197c09c845d030a2b7c6ef847b0e2d19162d28add15c204e422e818515be46c456a80ab15c2169456e818515be04e422e91b115aa137c32f85db0a8e191455087030702416454746458272191423a8aae8c8b0f6457085a515ba061456f813908ba46c456a86451382151c32f8ddf0e3a18a42d087170c92109c19e827f121e0f8c25283810ce1197e2d281850cbd19c68d7804b248111ee8658ce2830b11ec09cd0f914f6190c322886b0b4a2b74570813915aa06148d841398c8a43e453d8669121e04e4570867110d6243c2ed8677159a19fc2eb8171082e0ef47ee805103c60e8233fc5db121e21ac557812508d203e46ef8d7519d605c438b85ad15421b941074677894212645578abb08d2105407c8cea8273169456e831702722b7a338c0ab226d19a625284d48ccb15ec81146458c8a11f426a465fa3062b7a322c645062a29ea32bc465235119162528337121d05c60b8890f067a182c2b689c0827314f409c833d138202ac56645a594ca0cac53d85a50c870c5c56f45a58b4a129470945a59c262b8454785a50e762b3426a854108ba377c38e857d0c862a3c39d8acd08062a841c2907d07722abc00392608c87159c30a418588e2)) (q (ReplayFast.packedGroup 6 0x124411786df0779108677784ad08ea19a20f3c23f005a18f40f3837308e60c541a5842108ba083c334852f08120dac0bd924f065e2142210c403061627048048717047a1924196842115063c5454383db07761ed2239cb7516de11cc2348a7a88e7129480487170c9208f42018b6d07160f8c8f2843486e72dfc185832d1529079e11f8aeb065a079a186c127042908fe016830d047d0ca608e8127042a3f72186c9771bea31542e4887c847f08fc186837306520cac6fa919717a2202425684af179e127c1f4841f24060c441a04329805a0d54194442ba29e00221b9c02d06aa0aec1868329151e2dcc77784ad095e2dc424f841f07d2480c1a083111be90d0624190690cc60ea418743299bea12944bb85671a6e17fc7f68008861b2dfc1958bdc84f7025c25581a8847f2c041958aea805b00b4074cb7d06560cb456a8bda805b00b40748a0282db075426640e9805a0c2c570402d847e03a4016850702da0cb454a8a8b15220d2c3b5827b08ba083c1868a890222478213dc34b04f505b60168df5047e2dec5bf89ff04be05b2186c3c3012e481a12fc33f06d505b63bb87151f72177c1418b78805b03a4254823f0bbe0474186834108560cac197802d08ba23bc42983c3240e081c1c080971a92282a016c02d06162f62016c34b0596049c08e82d90a7a377c8108729212e1c5c38a8581095a1b9434d8fb909da1ab420c8fc90d4649ac0b6837307020ca427b847303da097c90c8681005a191a356c30b179d13b68018d3306162f42215c0e9047e0c341a085df16f627fc215845d12ca0c2c15d442b823a12a44778853040e30da1a0c11d095231745ba834b174611747de857518b50c365bf832b06162f7211fcaeb06560cb458081e7861628fa074c0e9169a03a40f38a17065a2a545458a91147e1dac1a5823f04f7425c081423f88ba083c81441e781d2141c5ba8b6f16f62bac52b8b7f13fe178c19d82c90eee24ac38b871503ce2dc411f845d04f63c4211fc6f1155e338c5b6838123fa0eec5bc857523d9079e3658415097210cc2768381071608fc2158b6c81d3079c53281e70dba079c47a870f01d20c34198895712c20d0422e846112b2126439e43418696425c4af430d95c22dd45b78b7b1256254c4cb833d16da1ab44ea42c78aea16ca0f3c1e716fa0cac1858bda84f712fc33441e783ce0c2c1a041e781d209ec19588a308ba0c340f382c70696083c18887aa83cf465c4ec81e6861b31045ee8469061a22d2451c32f13da283c4518b19187a0d2c84b8c3a9147176c19785ff0bb22abc45189f91416286c61649f98696377c38b8ce3065e17fc2ec90971856286c50448a3831617fc4fc88a2941f317458f834b212e316a4f6cc6118da310450789970d5a30c213dcb7516de09ec2348f111102276608787b50202204213dcaeb0bbe2dfc5bd8ddf155e1c5c5b686e516f209ec59989d492cb425c5bc46dd93fe1b74512495396de11a44f649458946386247acb7f06622592387cc5f15d51bf658c846910ed10ae07a81aa858f2c64234830d10ed083e47a8e8681d30c2c07441ab895606aa074cae1068203a418881e792a6079c2348ade83cf30fc44840e992ee0aec1aa80e91f3a0c4424184a5043a3dac4a2895315be17e40f3871701ea1b9467182e709da10ac163870f035a025c10740e985760d5437e80e883cf17e438b823d1b52079a37ec5570622093c2418977128a1a8437e895315be17e438b88a30bbe276407a87d11852338a4ecc4a5230206b404883a90465228e58c8b23132e2c5a1a0c9ff13b2251215dc34105762c023dfc0331df503a62ab824b04a6093c2848f8b1eea3b2c7b4829503d6033c07442bb86820aec5ab46fd914a22c445188aa86831efc1a086fd164d228e459899711453196100826a94cb29945be4c5f8662246a283c507144131564bb813915c130fe19588809407285c5014c378702352215cc4171f51063e15c818e95c30e945708b56855f02ec1578c2f80de09525fec32d10c10f0e25484410786106c1d08bfb809a06b25eacf5f06d52ef6254811d11de214c7ee80531be1288651089d495bf2b7c5be4b55822212a41b18807210a01341d049ff93fe2df25a6c48f16f9197e254865f0222120426a8491034d2cf65458b378676256a599cdb1160f081c3504afd8716228a4a0c33712bd0d4e1a98941067a27aa536c90112820cec536490186660cdc480496397b60cdc4b14a9397b60ccc549495587162552439c873130d2b86195833112812b7e1958bda95bb095c6e4420f8b52177c1078b1695ab0c2c54949978a7a265a566c10f100d2b1e2d6820e95770e2c21f85a90b56365c2784aafa2aa41ca550c469132d280e501892a951f3c445be4a7b862a2202532c33112c5123e1968a928357025c8fe81ab0776123a517c3331515289619889608a0f0cbc2834a218672295a50bc32d2231280e19d8a5693ff2dd429e8b7a93f3273450d891a93db0c3444049e78ada025c14649d986562f6429e8bda8d7f159c35f49c1865a2a124d9c3150f5526a61df857309ba156a4cbd15521a5261e1968a8a92fb2dec1978a0a92ef25dc197832b13d525de4ea833516ad254e4a98b6e928b25145ba495386562f324a2c32b17a5249e1968a86921f30fc6178c5e8a270e2c5e6438f871e144a486d0e90a86) (q (ReplayFast.packedGroup 6 0xcb44f042af855e1a164e1832f14cd10c619e8910855f0ce484d42278baa008429784df048245e41d4868518ae0c1c10b82af0b29085e113821700550abe8d7891b055d0b7e2fb8717047a1a4c21882de91ef15ac47b44e389c2138c179481588d62052495c52f0a3a175401083cd0b9617142e0892a92cb029c39d85630a5e1ebc4b249878e7644d24b2c0a70e760c041819134815b02b4004495fa2660a2a4acc33f22d23ef24a3c0210a5e0f2c223839b1a1504de23c8136927713841d549359f06159c2ff914f2425249e1968b768923191c24848a994f20cb45b147f793e60cbc5b147e1866e20fa3c3c33112951ca619d89348d470cb45b0462f865e2d822f6c32b1769029e05385ed06660cac1808a608bdb0c0c5b0832d060229da095c32b066a2782053c12b0a8214cc18180a68a7b1264305409d8032027214ec41909360a7212fc57104be3ef2293c0210a5e41da220c1410055101e1ea86070ba10f061958a5a8393072419b833d0662274a179c11f0e510ace20b90170781056e3448946828349c4220412b86060c0409588f5065623ba095c53d060e0ea4095845d0666149c237846911520acc3448e01091904ae29e830705b214bc12083a90bda0ccc44085db0a4e04ac0a087cf1276491c3da878721e2056c1594141866604ac29e83070a4e220480487151f72176c1d485ed004215c4308862f067e12b491481410f0e43c415985d7082e1a2423a848d242a3ea4813845a85672f342a08bee8283491c3da412b91020c1c29785ed048217c401088a905e647cc3e7893b0282120c22982fd067e3bbc25787871f921a8c0e3912307ca39bc23d812a828317b4120853d0a5e0bcc3e7893b23e6139c2e588a90042116c0a0813f09ca07fc3c382f7056507fe2ed81fe85671f842e587f707aa0f9c20390a3056608e413547e18c12169a293c89b0a822242179c8a90a7a0c1c80487151f72176c1d485f10ae21844317913f067e12b43c3841f05e6120c3f0892685e7107c1d492290b1a17b4010845b0282030c179852682b711d40ad49538d1211d44a3c3a1091924ee256845724a9056e120852f23e616e42e5901d075217b4010845b027e139448d8d270236013c0ad82548a4f107c293860707aa101c1e9492b809e0d8a493c4170bae17fc293491b80a646923f0c021242a14bc12082d30b9a17242eb85ed0d46456c89181f30fc2095247ad12d14ed23be52b854114c1233654a854115a522a68ec8c02914f31042a08c90914723642a088b491032f742a08c1290e7073c061453d860614f232fc33b129d14f632f853d0a8217c45ec832b13fd214e196893a90130cec4ce480381da48a23b5c76b0ffb0ccc3e8c32b14cd1dae5b3832d14f91cf6545832d16e91ca6086802a891f123c485832d12691c3e56986dd865a2ed2356c4f512951a06199906c8cc743dc555465f8602197c2398ace8cbf0c042a185f1130e27fa323c3330656298231fc10b100518f6530832f137912462488b608c1f45144a544f5866e0cec53b44ed981a0a0c6094491865a29da247c33106762982239c32d1761108656584138676264216bc2d713290fa65808333147d0aae1558b008787039c8b0437392ba0cec5464341862a120a178c38b1a890aae19b891a8547159c39290dd204a028c84182ab00de05ec04b8fef0c9909860888b7d025a0c2c247412d95be04461308111066204b2130c02d022224ac1858a16847f0e040f3c47509190776250863e825b0cec1858a5682232b84016c23f005a079c09681dd08ba098423782a305e2044467b83c30b8e0452178c4a908de11745d1811d17f90a8e7fe888084c32dcc178822f895223320eec37320121c547dc822f04c20d2c0ee834120060a8c49382a10a0d0a8e1a590090e2a3ee480182cb0d2e176c176823110123ef425687170c9212a408e82a30bfe1064150832f0d4604541b189fd07760e041ed42a38ae21b942ed8c4909b6160c22c82a3188d0d0616590090e2a1a5c2ed834b05da08c47de85710e2e1b9462884db0b06116462782a305e30cb454442a3882612a408e84f506c6081c1c08cfb098614bc3e7426186e6402438a8fb916e62de418585db14420a845b884af24a2183c2a58b76845f2bac11782a1065e2732117cb1d0bb62c6c0ffc4af202504b60f3823f136600b411f81e7045e0dcc1f48315025907761a590090e2a3ee46269003188a17fc24f832f10e62812096c34b1f7a0b2c0ff812d101212b4804871f0c421c547dc8717047a120c1a081dd093e12ac2109003099a30cc4538c29028e10d20eec48310120d2c7de840120121c5434b85df05960bb415181ff038212b41788fb906be166423982610922400c45387fd065e0cb40ee8a01150e0b0c2b38e571a6d124661a88a91886051c3e8447389060d2c7de82cb03fe04b440484ad20121c7c3108717099a10862ef8c5109b6160c22c8c4f082617ac22d434186963134801834118890fa611f81e7045e0dcc1b5833f062a2dcc80487151f723bbc80184ad06822dc2117c1e7047e097c1174341893e09861f4841f0682480a117cb27164a2c7477784ad095e2c6c24f83e9083e480c18a834083cf08fc016863d094a079c32f837304be108422e820f0cd214bc2018409177a0f0c08586cf06d6073c0bd89470b4e493c156826104aa) (ReplayFast.packedGroup 6 0x13042b5821924fa3f5418885cd09c20e044568d1b01ea0bcc21084690c551306035835d098e130429b897c8983281c19784c0898f01ac1ae85f1000608c405380210a5e150c29d8b4b098e15ac10c927d1faa0c442e684e10702236c68d84711f6e03d417987171ce63252263c35d00d6150c29d8a2d065e27321aec4c706ba1e7a263c23106ba01ac28e830b06a50d7603582310a3a0084297835d0a4e158c112921d098e17348dd45278a8201ac29d82310a3a289c1978bac8a3b029c29783e18ace1e3410e8faf051e0954188861a86bb08c418581c88463029c2f8852f04620d74130854524fa171444283e0882712fc0ee43e186ba01ac1f085270676249a1f0c35d00d614bc1f08a8d0a662a2c2a288a70d450f861ae80a70be21ebc29785450d460d7403583730a662cda1aec06b0a8214ec1ae892715961cec2a0853b159614bc351853b21a90d7629d85430a8208c403580a70a5e0d746608b4b19a2177c209872118fe1c8c366856b044214741e589470702489465583bf0bee1c5c32483e118a51c8e2388ffd11b51b362a1853b00d61b32390c39510a9104e035853b0a8620241aec06b06ba14ec2a0873b0e410d761ae806b082508c603580a70be214bc2a282310e46098449382210676149c2b588048e4708c43cf8722914f2a34299873b15151ebe39d81108f3f1cec4fc473f92be0a22391c5450ace08c4035852f06e614cc3d78b3c846301ac2a1853b04622b5c19689cc8827159c209872304421e7a209c53b0a82104a118c5450ace14ec2a0806b0a5e08c439f8acb0442201635089c1051d1cfe39d853b0a8201ac390c32d175908c603582310a8a14bc351c5670f5d15161ae85068a4f257429b89608983273429b8b768933029c59085371645108661c853718790d76035853b0573265c4d942318a761504210406b80d602ac15c409b81361032035c06b0462029c2f8826106ba1264112852686bb13041ae421b84363eca293c0210a5e31bc8d744c186161266035850686bb01ac1a942b980d627e2159c56d0e4d097e26f880480d7097c05582b300d6229a159c30b0a8601ac15742a3949e0cb457d425f80d6150c2a0873f00d6150c2a08bb100d6150c2a0825e80d708c41ae806b0ace008429785a70b1a102406184c103b901ae1ae80ab00d5026e06a828a80d70d74035821d013507be2eb82b881370d7403585670a5e1e34188872080d70d7404d85670a5e17c4053823100d6087c109831d004211e41d48107056501ae14491090752095418e816900d6058c159409b814e0d7429782310a8a0a842b385410042105c1d49055013604e4254849916aa00244ac82a3194d026e1ae852f249e1634122823106be159c109824d043e09b414580d50136149c08a826904ba0a940f786fb0ce515162bf867101aa103404a910922350d7647586a30462029c1ae4437867227421aec5630a8a14bc28e91ad0042137c2f58db503ba1ffc21b84c10b1a0d7493c48eb8d4646b411286a3130e1a8c11880a70a5e137c402922f0ffe163439b415b8752056a351c6a314092336585832b15e91a8e18588ee893311ac23885411ffa233a118c23101561264351897689331a8c24c88a78a86228e451832b066a2792451c9f7065e2d9a351c30b0d4521ae87a835c90270894409480b868e0a0a351c5070932150c15742dd85ba18aa218c86b125610c224cc23101561a8a0c0c49903011a8e11891ad0e76089434bc697065e0cc419688e68d2f1a5c4d7833b11d51a5e19e833911f90bb651d83391391097e185832d159d08c612f8231014e17c45008261062226f2118c25f13fa14bc3518231043a28046308543199e159c4054231814e17c41308a0104be27f42f580a70a86228c5a2821d1f6e1c5434b80a7168a176c010852f17620b2c1a58fbd05da15c411887cf0a5a0b9c18583251f69228e351825f13fa14bc2b3821d10171e34390c28f0c361c3e88482548d470c4412fc72104be229c46688a30e1e029c2a08b270bbe03ec23485f705be1c5c277823d1c69097e390880b0bb61c844fe80a70be228048048717047a097c130854311aa2b3c64680fb06760b7c4ca82070d4238d41c18c7884bf282c2b3852f04be1a8c5048a768d470ccc3514a0b814e27b6524832d15e9097e297825f249d22064ac836a8e431c84466831506662202390c72114020c5447a8a2f08ca0ccc55548f597de11945e94721814e17c4500831511ea09842a1872091eb28044fe831513da14bc2b38a0914020c5435188f493db029c4f64a09a2d21fca405c80b13f118be317900c93fb27f418580a70be20444502c541201a029c2f881110a8218be19a862e9403029c4ffc5f10a8209824fec0a70be223bc13049f9814e27ce2f88110937b11c423288be91df15044ef89bd065e23ba4efc32d0672277a4f6d1db161527867f1869c93b30cac53b49d589ca14b24e6cbb90a762dea456c8ad11612706048837487230e4438140e581ca048a4b2c2f504a920161ca8702844f0c0c3ac40a7900a25940538301044e249e4e085372309201640285430a6e25940538227124d24ae16c833910d52156254852f0ad22154936810b12552016402853b12ca0cb45bd480592ca20144b28227014d270e19c8a1c93832b5c29d8a90937f448c3da49b3937e0cbc53149978672)))) (q (q (ReplayFast.packedGroup 6 0x1c7c31087170dca0c3469983810db50f8603582f30bbe17cc08fc7170dca37a41c081e7061a047c4f943c793561e0c4ce42f380d6177c2f9871d0c5200b41798c0b078e1d9c9428c0e878f177c2f983e10e3e188460183c709990f863f5821d0bb212a467d8bd30b920b3c5f288890dce0f82179c06b0be61c5c3728de90702079c18686f116561c7c310871d005a17644c38ae1091a378447e84a70ada0bcc7da878d07c216cc12b857111be0eec373895d8146002249cc57711d32f7c6f08bcc917b3784345415b88ea056a444c71d0c521c5c3728de1181e16742ba8c12910717c418e465f8cbe29f243fcb211646463442ac257053d20fe2a883e08ee72c8458f87730b062c9a409cdc50ad6111c35ac5cd1025198e33183330d6a2a1241ad1d509b6130c417c207070215da409d1bb243920262ec91f88fdf15448d547e9866e0cd447447e786660cdc47d47d387020c3618688bc8ed30cdc19a882e8437089410d450595ba1cca271c7cb04ee138c28247678ace0874147926106aa415c00443c7878e44748378c028d471544351474988c22aea362c5bd0d890e661c88398843725f4093821a89c3180c79d439189c20e42354c41b0d5100e614a8038810b00bc04242a7819e0a9a3a0c0d10fa5085610a8a0c8537371414d46b589b637a46d88de106860e041038a970aef279c8f891fc878f252c41f81df1311085690d87ef08d62862016c3110be200b41e3821508ba0724117876708420cd4197846116bd0856180802d0982177c01683c70aee01ac4b98215084225dc93a862f044a204c8d6840a842b0c0435a811d042a130493585df0702130c317822512f90f1e01683c70aee34cc39ac851066a17b62f6846908ca22422f6c89508e22f322bbc02d03910f1e016806b12e60f1c103822523a618ba1e3c02d039234cc210806b060213042ef85f30e2e15dc317854709be21541e34577860213ac4044421884213b619a87688223151c8d7402d8be200b439a87ab005a0c0410e80ab0bda13b460180ab1616226c7e6871f0c421c7431485df181a1f9c3f4826f00d617c40888939181e15dc316859d0b4213340db91e289db17b439a84ed060202ac03585f10222434c03586e51bb2257c6f08b3317bd17b601680ab00d60cac2fc871f0c4217b40358301065617e438f86210e2e1b9439a84ed005a22240358de9015617c40888b330de91cd6276802d043a1ad443e82cf1272102a36dc32b111237a42f6cba51a26221a276c48d125602ac386802d060208740358ae108e2047c4c389951f9a177c38b871d0e3e130c3788621070a2cac47e856d05e624e47da42f38c5211c413785770c5a16cc2d084cd036e15e406881d50e9240c208fc48d08e20cdc19587410db624ca016c301043a02ac2f88939023e0bcc27685ed005a0cac035895f12ba2c148288bf68bdb17c42f6802d88ca00b22f6c5f1110611c401644ed85e6047c10e8939060202ac2f687351616303c2ef8fb70e2a3ee4276473580d60c0441a80ab0e6920d638b85f31bbe177c58a45ed85e6047c10e8939060202ac035832b0bf21c5c38a8fb9106a2ebc57a8bb10bbe17b241ac301015601ac39ac735101317c44db473580d6257c404895c85e7047c3cd82f308d2123643f8337065620d2179c79b01561c34180806b0be217e44d78716823f0c0410e80ab1b6a105c6e7811f08ea0d5424683a9074249e42b6873505e520de41b833d109d246648c833d139526de6ec802c91130cac5d38d13111126be6ec8110932b2ba4198891890ff20dc198887e930f25241988b5e92fb049c637497392e627d41978b6492e70cd419589e29027151c40949618ad2111a4afcb9106562fc247ec8fd16b20cc44a1492b92562d94198894c924f249c4ae8aaf170e0cac5f4495d97260cac5f9492790122abc493832b15da1fb45c5480992ba2fdc4048b0492bb0cac5cb87ed15dd251e2f987170dca130c6ec8de10dea0cac5ef45ed8e3613b414185ec9273152c453492b866e0cac49c492797d6202458148fd866e0cac49648ef8ace4982047c56d011d23ae1d4921891b7025414742cf8b9e0b84167429d87a60a7245bcf71056d22b61c38385116d229e2b386cd8c9e1b3242ace690ad218241b8921f17f60e7a422c46508e2232237ac387070a2e02344c5d9082e36d4344810d1f51148e2919209068e0cac57742fb8bb20bec8eb86f4902b17c440a481d88ca11c446242f38bb248847d442cf8d520b3c17981f3243120262ef88058be61fde38e8629234d13b638d84ec8fe72ac41968b928f0f1e1c4db832f14b51e1e19c881c83570e040d5470d8e1a0cac3c347ed8aea1fca3d7c10314f246d456d422d81020f8a08bc1171b69086e08e88f324d608b410d479f998e330466787838b061fca0ebc17f03ad1dd682381028eb32b0c2308aaa8e6f441c53c472393b22982390c32d06662d8a307c5df0bba2d0211cc091047113d627a860e8d9b211412a46ab8036084c926462b8eea1e0a095c12b0fed151619d8ada8a772c3419b89208a673ae43f642ed85da0cbc19689ac8a4f2dac4fd451d93be18f2263c0bb01721cda260c4c1066a0cac4e444c195d20cbc4e544998eb21aac91c89b0884327bc1978b5a86bb11a44b9423187162faa035c5f1004214bc035823106ba000c26384990bbe) (ReplayFast.packedGroup 6 0x17cc38b86e514da22f427a432991d22fba155c5470e050a4e188802c84371f743ef8bd9099a167426485a1036e284c2bc9070805b086c01688af04360aac44e802d08ba0a4c19b884285570ca40168471043625041554329843600b4234832908e230ea194c02d08e2086c22e822f02060ccc155c21b17ad0a4e11790fa84370a4c10d802d055621e423288768557086c149887505560cdc41942ab8526086c016887508ba08bc6594293852600b4238821b05550a4e016847104361bf4016845d043611c411783e88437086c149873500590a4e149821b005a0ca43b4845d045e0d4e19a833310950ca610d8293109e00b422e833910be08bc41b4293843600b422e847108de0a4c19591bd06660d4c1948a56852700b4238821b13d60cbc5ab421b805a17c410d845905260f8419b8ef4884f207445843e1805a17b4149c43f043600b422e83e1084e08a427188c1052623da213c3e108b2086c2ef806b084e17d438b86e503ce0e046f487e0884f0f8422c85df00d6109a1f0c459043600b41f08337107a11ac41c4459805a11c410d8ae0887f10fc10d876f066e0ccc418443f805a11c410d8a6c85e7079c1c08de90d010aee19b913084c729d44a4421b8bbe00b422e806b04c608bc15d85f50e2a3ee4179821b0e76116423288b1101622d210dc43f05e60aec2ef806b0bea1c547dc802d08ba098c117821b13e6119422cc8c91016231221fc02d08ba10fc13142f38576177c03585f50e2a3ee4016845d04c608bc238846905e61cec61e880b188110fe11787a2857700b422e8263045e17b2131c02d057610fc131845900da218a22cc3330575098e2ef806b0bea1c547dc84590666098c433873b10da202c438426380d6098a22cc333231e219221fc02d08e237d215dc2bb0ead109e131889a87c322642358890878f1e4c53842bb805a11c42ef806b05e61cec2fa85df0e2a3ee45ec82bb05062f72179c02d08e227ca165c2c90595098e11f8d44826342e413188948257046c0858d0a823f137422c402d8256047c179806b0bf21c547dc8131005a2d245a78b0f16a2480457c42f38256047c58785f105e6273c055883f06390bce095811f161e2d0c4e7812b023e2c3c491812b023e01ac098802d043a086c5a486a116761774594843f18c61f4c59741318256332c08fc12b023e04c41f0411f8256047c179802d026201ac1e38b0d162237e438e862925090f863f48918878f17e438e8629066e14ec9428924823f0bcc016812b026201ac41f89950bf2047c38b86e5066e24741f0891e823f04ac09882f3132a00b441f806b066e047c48f42f3825604c43f390b5147904c609584c105e6220c098802d025601ac8c891e90e2e1c743788629078e109c2b5887f06562bdc57d85731219109e03591e90e3a18a41e387170de24644699832b15ea20d449343c79622469c58a42f38256220c09884c10437176410e8f830bfe1a841aa9236826304ac26083c7043604ac441802d00d6087409882f306562bd45778af315ee2bec3a4850515d90bce5888b0d0bba1fc4179825713cd0f1e09584c1043604ac441802d00d6087441f85670d4246448f48717119a251c3b942f396122c14585843f1605086e095888300d60c341c0821b0bf21c5c38f86e50c4237a4585887b1a262ce20edca3d065a2ba2095c1db02560bcc03585df0be61c547dc83c7005a0cac5e18bbf1d4e2eda0edc2f3025630741e3802d182a30840ed8b64878f04ac081812b21e50bce095897305e604ac49542f385e601ac2ef812b0be21b6c1e3802d043a1a84195842717222ebc5578b84884f0c341c08baf18c62eda1e3c2f3025643ea179c12b125604ac179802d223d0bce09585f10db6303403585df0be61c5c3728c1509b2220c10e86a117ce455427887d317e104ae179812b03910bce213888305e60cac0958337005a0f1c3f6893e85e70bcc441806b0bbe109c2f987170de204ac2b5802d00d63ed442a918d0c55109e095888305e600b441f81c883c3164c0f088c482570bcc0958883026200b421342738eea4054572412b89da0bcc441802d0262228c09587f10c8a149c139921713a504c6098821b044a23dc350809105360e7e1b8839e8c57306c315909689db0bcc2a8856309da3edc38b823d0dea08947ea9087070217348e482e689db0bcc2f886db0d6a1bd410d84ec8d6b0bcc2b185510dea089410d90870fc61ad237ac5f105e6126436dc5510442204c18e42f385e61bd431742cb85962952213c32b066a04ac3c189e885e701ac4af8fb70e3a18a437a8723005a0bcc3cf87ed250a3312179c723043a00b437a895f05e6109c19b89910f062662213c97d0ace0a3c30d85d91f6e1c7c31087170dca109c03586a1073a25dc1c182b523f21b6a4becc610f0631624bbcc7d0f0631da391c6f512be0ccc391495f8dea12440168c0b00d6177c2f987151f72304c2c1871b1aad24e62ef88fd868627ca444caaf0fd70d0c5e546f585e6177c03585f30e2e1b941f0d14113e50bce179842105e61e6c44182f3005a01ac1f087eb0dea0cac5c746f59f6e1c5c37885df098620d419586f48fd730e43c18c4087c308742ef8bef09b617cc38b86e50de237a41c0893885e7220c17981c900d6177c17985f30e2e1b9418683811bd218ba179c3e10e1a0bcc03585df0be6)) (q (ReplayFast.packedGroup 6 0x1db21fdc5ff0a790fbe2a1854111a90f866d4898283b7076c51b43d1a32217d21e3ca29065e2eca1e0ca290a7e28da1d2c84117650dd61b580318062028a0d8c1b10366074451c81e4859f392424182cf05cd0d9e28a845086871d2c0a8814b1e250ca677a846708e225ea116c5e304590bce42882f1943e119c42c42cba4a63aea15dce27056e0a547c8429b8072389a149c8e30a7e235a146cf631da2052c7a3427f80a20e8a139c3ef0739048e013801d0245098e383840e84671d34383841080630ac4435402f806200bc000422d8aea1c02114c1eb007205ca0f8c5690e4d076e1978bc483af15cc4d041598c6a05620b5d12b0a6104de87588151879044e68592150f39043e41084e523290326196810280830e2c520402d852600b40ed832b066628ea016c04112e60104495802d0622032402090fa8193010401680c9159a447a064c0411842032460e85df00d6043c2fa871d0c5202ac8b78c14821f01040168ffd17e22f9c6068311071601042ef806b020617d438b86e5020b2b1c21940c98082177c016806b1ffa2fc406484030e762f9c6068bd708ca2aba064c041005a3ff45f885df00d6301c23085f30e2e1b940648be7012e1cec6838c0d0b5a1a8410384f28193177c020806b005a3ff45f88c0708c22abc39d8c0c808300b41888499005a0c4402081050bbe032403585f50e2a3ee40f8404182d601040168137021e044a09bc0c9008201ac1998097095600b40b581370baa15b408282290bfe107c6c883fb045a075c40382730bd6013c147422d8bbe0ccc1958a5b14ce297c23083668453177c03585f50e2e0ccc38a8fb9047a201c07a8229156a46d45584229845246d454a822d158108a655e822d152106ae6d48f1501ea06aa082c10503921cec1144105805a010406485df00d617d438b823d045208cc39d902d02260e942328104846704dc39d879a845701f403c828c845305ac0e4816b045224e43174229805a3ff4210816b80820324035802d02d60c44816416b8bbe05ac1888490822708a42b682e7045617348d0410581ea044c082829b086908ae1148dc505ce08cc2e6822a819300b418880c882d717d438b86f10dca045a064c0c900d6177c0b585f4838b11e473a416b8ed61fdc3ca411789b635144178db08193126412d811700d6010406485df0d5a41ac1a18a6c822f01ac0168041019211e420b84a7077a0e0420185df04c61ab4536846b0985032635082070bbe17d438b86e51b621242020c02d0192045c13f81c908fa12940878811034e01040b581c5001a1ed213fc11704fe177c03591510dc21fdc2fa427f822e44d40648117005a11f42ef806b094a1354256827f0bea1c547dc876522a109fe39d8ffd0bbe29bc15d89f0822f00b4188811683e30ccc84a91b52125045e08b81f10bbe01ac2fa87151f721e548da876a83e307c412dc73b0d4507c6016831103e108b62328da883e301ac01680c9022e177c2fa8717059608b413f83330bbe17d438a8fb903e22a9c8da8aa283e3177c2fa87151f721c5c37281f104b646d456742cb8dca3ff4179422d822e01ac064802d045a0b2c835868b0bbe17d438b86e503e21a0216ec07d00f20a2a165c5df0bea1c547dc87170de21b9423e84a509aa12b43b2866304b631f48a08c3084b7177c2fa87170dca07c48e7422d8ace045c03580c9005a3ff40f3825b22d608b208bc2930596045c2ef806b20d61a2c16e86ad14da11942f9871d0c521a8c32f91a721250b7683585df00d60bc2165c02d0622032408b85df00d60b2c39d85f500d61c5c11e89bf05ba1fdc5f58bf71802195c5ee42dd97e62f645f4865717fd0b2e08b85df05962f943f58bde85970324016811708fa177c035839d05762fbc53b88f517a60e0c7d282dd049e3dba15dcd45070a144a08bc0c903ce0e040168ffd022e01ac8c386ad0ad60e4c28683d1045b49841aa800881930a4c11680c905960aec2358900859708b4064826308d629b2116c02d062203240168ffd045a17c492c427f86560ccc52d422d819200b47fe8cbc819300b41888499052608b406485df04fe01ac19982bb06ce1a8c84a427f845a0f8212dc4790bbe096c1c083331a8a41b2116c02d062208b406483330bbe01ac21f422d845a00b47fe8374845b0324199802d1ffa3edc38b86f10dca177c035822d04fe177c557864684ff0f0454e422d9ffa198a064c02d0622032210dc27f19dd032624c80c906521a8c20540c98652177c016814500d6062c7fe82cb0452043c17385cd0be603ac38b871d0e3e0e042be86290c420f1c11e864904de01ac0648f1517c22fe410d822d0ce10f1e114810f05ce17242b585d51c5903265f68bdf179a132426683b907c606dc01780c88597177c03585f30e2a0ca401683c70596130427184150972137405588a889c72d7453944c18ad617541e7421b8982086a22ccd0b0f990f1e7fe83c686530a4c24c85df005a01ac22c83290d5a41ac557868a865305142ef85f30e3e188438b823d0c921b940c5826f065222246018bd317ca130626684c907060f8c0db88ed216111660168ffd07c3177c03583e084e7177c03585f50e2a3ee413985050f5d0dd611085630aa208e41ba443f86561ff41b38a5e8783177c4f9834307810d9e1b38cee87d3136c278917509710a6e1c0829a87c3) (q (ReplayFast.packedGroup 6 0x483457940438f9227ca01dc5df155d00e62a189f2800b0c2c189802d09ba00e40028ce7107d00e6189830b0842001401c830b06aa0c4418985d9008608742b3828f0ece00ec30d879b025a1c342468191070e119c37f839d0f5a3e4a021c30b062601fa01dc5d910120f3c2154039800a0c4c185802d09ba08742b3828f00720cac19b893d012e061201cc00506160c4c01684dd0f1a442412b87f9043a01f43b68c111626309c5b485e306621cc44a885710b0608e460c88eb0a9617ac173810913a900460e9801103be263a008c89f03a62542002c313061600b4276830b0626010c185835500220894189802d0eda00ec20e858f1eda00e427582d900fe09bc40980050a5e092c3368f8d1eee422c14a8eab0bc61c0201dc01106160c4c01680ab09b900e61858313005a00ec008830b062600b43b6809900fe15ac01c809321121cb4378829f04ae463402a4039805a00e204cc01106260c2c0558186812700b419b899e80ff00b426e403980722da203ecc1f00ab0cac5e04043805a00ee5e4832b184d00e6198895080230c4c18580bf00720c4400882530c36092401d84a5035a010c03780b7224e0c948f9403b80220934188861b04a600ec02a807d1b810156185831306220044129824d049200b401d876d06aa258c30d82e705a21f3c87a87e502860bbc0c7877b1e5a3d0c0a38f5c80771854008c039002234cc01d8313061600b43b68355032201542f582fa80ab00e4008803b00aa12948c088eb094a2fea02ac03b002204741d4827e80770044188831306160c3401d821d00fe0d540968055005a1a843b683ef01ca049a03fc03b043a0044189830b0bb20b8408c802d00aa0d5403f876d03220c941e1823b040a40ec8f9405580220c2c01d802d043a09bc186850906260b6412586a106aa04b43b683ef1d923d9c7b98f890f1e07ac14a88b680770044186803906220c4c18585d9005a00ec02a8355025a1db40c881d9059602642194055802200e4252803b23020c2c016830d06220c4c2ec824f04960b9c1aa812d0eda173c2e485c318ca076416580552432024c04cc7ad10220fd42b740938a123da47c58f751ef6146c1bc843f0ca100ee008830b005a0c3418883130bb20b8408c810901260d54096803b0eda06440ec82cb086611247d4409380220b84185802d06260c3401c84c50622176413081d906aa1db40c882cb06ce064417082e5031617647b48ecb03f211547a087bf1eb5015602a8093013101f636282e6802301f4091867f0022370410e870e802300e400880af1b6a0c4c18582e106aa1db401d81910d11063e149818e824700e40f38011861600441ce867f07e2072410e828e8023048c185835506260c4405789630022064403e80390bb2049c1d48fdf053610cc224845301ca082c1f783b110760e944a28eb1032231941e08259045d0b2e17884671a7d049e14981271f29048e185835506260c4405789630022064403e85d905ca0b8409181d9053610cc228852504a90a6e2338bf506562e520ecc29303b1063e42388e3113e063c42c40af861600b203ec0af00fa36d401c40af86160c4c03e812d06aa14bc01c83110022064401681d9015e0fbc1ce80e59e523b240a88f58815f25140e4407d8496093c01c831106260c2c17080e502b60d54016876d03221a2403e80af0075076e47088e30aea2392072c2e10a1217640918355025a00440c885150a36147c0728049005a076c1f78f671f2e3dcc7c4829b1e09076e1aa812d0022064409185150a3e039402485d10946107c86187f50391076647088e311ae239428c812791ae0e1c4634039862600e418580be810b07644234039890e0c4c18585d9007202141aa81db061a049c254802d0eda064430582cb1fd61b7c2b7887d0d8a370404883a900550b2e25485d90322182c186811d07f23d22117cf3f02923b1a105c34305963ada0edc40b010a0c4c18584f2810b00e4189830b062217643d5848308160c841aa812d010a286c01683c70eda076c29f8504810b1eac241812d09e20d5400884331d963d6c09181511e5500e6284831306160c44127824b081608bc3d5848306420b641aa812d0072062c733802d0eda3dd47c58f691d9602141fa8f0680730d540088f751f163d6c7b48ecb052a07ac01982b70cea422c01c84ff0c623c1c105858b24fe09bc795814b2056418c7a0422f89e623cc11786a1059d13ce2538355039238642108190859f00ec16744dd89e61e42022c409008912e64ab895512b511864528afd1155048e091827e817f163c0168355097100ee01680bf09b90046008852300761182282c4830f563e7225cc76d097100ee07c803a89e70cbc19a8b6880ff02fc016859500fd13c61aa803b05263e7226ec59509b901fe010807f00fa0d54414876d1091137603e835510521df43eb882d10561db44064211816e1032106c4dd2182324a002c20d000a0842276cc2306562f12272c51b0aad13766508c971939130e64f857519450fde1fb828e8973155c001885a88c31c6c3b68523097215041c384350d8618642a4871f0be616a427843ef87de118464744b98eda1194291446187060e1c63d43ef870a0e1c63941d383aa074c60441d991a2076444f429387de0a4a0c3c02d030d10fe7cc8f7b0ab23e7a219cf931d960ec47ce4421805a) (ReplayFast.packedGroup 6 0xdcc089803b062200e456740438076044c4ff403b8076010c089815a80770c5401d40bf85ae412455782ca80770014089848f017e0cb419d820505b6413401d892c817f001416582ed15424122021c0f1062a0014089804305de02fc8c885f50e2e1bc4168833b047e264c4c8896b1b9625fa11fc33b232217d438b86e50e2a128422e823f053a36c211fc99b047e318a168c0050206010c1b991910bea1c7431482d085df03c418a800505ae0b6e826846906250b5e17684692091010e002837302262d4c2fa871700860b5a078c00506e6044c078860f0be61c7431482d705b60cec4c8928513250b6e2f9871d0c522b2c942810281e30dcc08980050bf21c5c02185f90e3a18a438b86e5000a0bbc19d80f113e50a7616d83e881e30a740788de112d90a764d3829d13350bbe2fc871d0c521c5c3728103234e0cf2168c2ef05a1010e372839306762674021896e87272b5c0218aa286e707241b9857e871f1aac79243738ace1024355922a81632774058436788360e3a1aec0050d710d0e2ff8406867b2a9c56d87c915290cde6f48e3b19a90ca60d481ad01c63d7a192cd2b1455089619d832d127d07661968b8c817f128420c81d9017e0892082c6e502090c4e19d905e86230cb4394430d8cce3662180c1ff15310bee37281031bc2469c54842efa34e1bba176c83106622172165c9030662296214ec57b0b39061e2358385076904161c58104823f17c481483390429027604e8258822700c405582ca816f137c2ea8a110a8e090408883070c020e6c62b8113016e30ba018c1870e7600c42c7811f0ad622142608ec112b9047e0c380310952047c14e8710823f061c39d811e806301542f882ed030e1cec002806b00621eac2fc87170e3a08f431484990ad613043b5879505de0e0449d83c485df1674106857b0aea3c546544031860e00c2176c187094a015400284991fa603ac2e2842885a34a1456d42cb80aa0b82101c41708f220020a3c4a10406051a151c33b1259061e02a81868257172c095926a853b0e4c1d5411387360e4c08942918952046c0d6409d9ebe02746af426d85a2040a08fc00500d6047a12cc4a51ba5047e29991bf023d091e1238102844b076444741e1826e2e8a0a3cdb5026f078c1d5411f85960aba040c5d507f501561818031828e0014035808100621cec08f8137149a0a8c02a832d15fe074e74b91a680ab015411241378e76074a02ac6d3148d00c60408147000a01ac0188291023e130415180ab03c20cb402a8af68063051c2ea84a5052204dc08f856b006104de0a38081000a1304176411f8102042600282ec8103051c002806b0bbe0a7412c856b005a0bbc084873b0bea1c5c32480ab0c1a0a3c46e8257010209b41c0811f026e1ccc1f18a9f065a2e0a09bc10307c60cb45c2411f8bbe17d438a8fb9023e04dc1968ae5217e36ca09bcbb9173e2ea45e38583227d047e081832d177d0426177802d04b215ac14e85df000a01ac055860d0b2e0a3c12b80810bea1c5c378811f021203ac26b81370e6649bc2b08301077e32b209bc103190a0cb468b8b91082a2e72084c0ab00d60e0438b823d0c920c34084411f80d6177c2fa87170156001409b82fb065a047c081430d8e660f8c180c71d0c52469c6404109990a0f8c0848c7085f72f1c5cf81ff17510bc639d840a84b30a74177802d0bbe001403585f50e3a18a42cb82f1055e0cb419c89dd04b2276c4eb81bd0a650bc60168597000a01ac34281910a650bbe14e81470bfe127c6c2840a85970b2c1968339132e4a144f142e1800a126214ec14705220a742b59129081d0a760a3829d000a01ac22e802d06d60cfc1078532853b0a440a384a50baa0a742b582e100633b04305803100110b8614e84c1028d0b4619c8258859f0cbc52e42cb82064a144d942c5800a0aba14ec02d00d6177c2f9871d0c520a4400282af053a0cb419c829f8a66469c4f1429d82060a6e868853285231cec0a3426d895203ac095924a84c30cb44ed4259865a278a08fcab1157a299c56b8415023d091e55890d1156908be1a59002816302c44dd4225a06e2014529420586760cb448b41e1949e29045258103135229120ecc1e30539051e0e4856b051e1834055880f1f5e09542a8840b03b2061c0e4856b051e203c055860d1f5e09542a88315000a01ac2ea83fb040a07840a38b530be61c5c11e822506760f844bc4225956236a455e4205800a061c0e4860d0156076418a82570be208144578733044a0cec1948372844b01b45564205800a072405581870c1a095c2b5831503b217541fd806b0bf21c5c11e820502061ccc1628aad1b522ae210ec0050ddd0816196833b20861ccc49b41d9839215ac055828f101e18347d782550aa2102c0e9c0ab0ad617542a783fb1d82163c4ae418f831e240a0e4c0050d2d06468d38102831f0cf44da415382a61c220c3c005125106160f58f1c83030a2414880bb04d9051e213881d08d230f20a1c845188211a445a412d88ca3c52093c3770231048e46583bf117504660fb872a80ab2bc4576805502322be208ec79908de0d7208cc3bf0e5d042678a8c74800b0c0400240e7809a0a3a072c01304a902fe3598feb030102be1f7890e81331b7c1bb84e88127120c3d58eb480ff00ac07380e108b501f612385a68047008c1d18ff080ab))))) (q (q (q (ReplayFast.packedGroup 6 0x40c0358d44801b2b3c00683030ed50036006876a87f715d48bd41ab882a06aa0ecc00503b22aa21fcc145000a1f143d5831708da119c30e43f586720bca0ddc3f5037635321fbc65d0e821a1a1f8c0050241018e01a806287d309f40a943e188ea04921e3c00502490e661ec8038859735fc6be860a8167136c05942178722085c1cc40eb8baa15ac054822101d60f1c93640eb81d60884055856b0456017416540eb844202a42b585d5078e03aa1e9c14902a50f1e1fb860a85af0b5c054c3c50ad6171c2df85c50b9217fc05586a30442163c1bf80a3001202a414741b1836208d21e2c2210d410f0e2c29018876b48dc30543a58bc612bc8fb439597760cb41ca439b9fea028a1cac00515b10e4e25683fd0dd90e2643d88d511a6462446c437f8baa0f1430085d086e71db408a871a86af29e443481df15890cf68ab8ad081fb03f44e2433780d60d5a132c26506d50a8e11082a2864b137c2a3896102250c66035917286232a541968b7e86030f4c3dd837e85f70a5475541a9835a06a40718a1485df014c07342eb829a053c76142d78baa0b5a16dc06b0be905560aa870885af15a47e1403180620b461ca926c859f00e411242cb8ad6342c27d88da858f12bc8008da885471a84089425984b242cc534429d8b1e028a079c2d501e50a6e2f08612852313243648c98825713e4095426d94ee077c43340fd943e03f447c40b38a3202cc2ad4263a29638ea12cc32b065a29fa123c2950cf5078e0f186a8847f0e1c54b422f88ce38d2112c2eb14d20cec49e421d843a27141978a68843b0ce424a40f3884603ca109c0910521008e00b8022831f1c8439b411f8426087c31f877e822b00b4037c005001b063c08e800d043a047c2eb811d001a01bc08a820587e20fcc27091f8822b047c0f3806f823e003408e8225040a3ff412384c7022a01bc11f420586d60cfc299820506ae09b42ba9148844b047408f800d1ffa091c12c8381044a159426381151c8601bc2708189049e02a49194225845e3f141124259a322047408f800d1ffa091c25587110be61c5c372825904c6131c08a806f06d639e4152426384660daa123c11b23a108be71d8de9066e081451542258eee17e42fa85df0449047e08e800d023e025c255822e843b025c25581a906d6199c6e4411f823e09b414d82ae823f0474006821d048e159425585f1062a152c08f84831d3e3a7430542599b62040c19c8324848f00342b2821d023a12ac1af818b0be20c5408f848306d602747fa85a70146093c12986e71b3e344470384451bc508e616789b8843b047400684ab043a025c117c56d062a4904147421d845e08e419c832d13c608744f4423989d608bc81b810311fa091a117c403001902761a68f85034d0036006836b23ce098a006c22f023a0c54006836b013a04e411c80a3204a01bc7fa823f8a96062204ec00d023a0dac2638259038e104c04e400d845e13ac006839d023a0dac2628239062a13ac3fc818b13e6131c037823f049e493c0c486f91f06369c6f58e831a320e2477d423f86d612942bf84b50b4a471a006c00d045f131c206400d823a0dac18a84c704b2071c04e87b507a600348868810844b2cfc2358b26823b04740c7c54109d627ca08ec005023903c611280f0823b063c08e8224831f03c408ec005045e07243bb871d023a15b416386ef031e1ddc38b86e5045e36c410381c9023a15b4378871d09d615fc2d982570ae2237c1dd89f31bda08fc4ae8114847f0cec824418f845e07243bb871d023a15b416387151f7208fc14e818f10a624420c7c56d054216cc2b88583249e152c0c7429d8eee08bc38b86e509d627cc6f6904d120908fe11781c90eee1c7408e856d058e100c377422f800a384a10ec7770e3a18a48d389e4840b1ddc38b86e50672040c26d8db10d0a176c2ba855c823b13ac08e418f931624844c0822f126d0476002811c825b0e1c096411d840a063c08e42058596063e035818f067608740c783310072081c10285f50e2e1b9427b8385152908162ef8a3a831f01ac01c8207047e08142ef818e847f01ac47d85df0072081c0c7c18f0be9087601c82070eee063e38b86e509ee0e144f9418183020a3a0adc24109d100e600280391251047619682a2817f0014247403980720014089848e807302fc01c846b0226047418289f2823b02fc01c846f0626047201cc11d00720d7c19d8908823b02fc002811d08d6358a08ec0050072413a05fc06b017e089405f800501e324541988a6a817f00e41af80f1065a0cec48480bf125a0cec19c832d1bbe1c7c31087151f721c7431487170c92176c1af821d184a12c426685a10b3a1d0c2c38299208102fe01c835f01e20cec4848339017e047447882a103fe25a2078c005059603c46ef871d0c521c5c00282fa81e302fc0028039023a063c0788a9a823b377c38e857d000a00e40898303209e061c4f940f185420c0205fc315060601ac05f803906be0cec48485f1023a001408985f90e2e08f40788e0512ea25ac8588383097103c62f88039067604741af890902260cec2fc871d0afa03c44b3818712ad03c62fc87170632376425c40bf80d6001481b80050072044c2fa871f0c4202fc561875910ce05b448540bf800a02fa036c06d23e9010e45c88bf070622aa01dc8ad08c100e618180050086) (ReplayFast.packedGroup 6 0x622012c085004a15b42b38609097611d420540258152021400b85ef082e175c012879d016e03040fe815a818302dc012864f0182005c3ce808509d2105c2eb81f88183005c012879d016e139c1d540b7802e00942f785d706f50096012864f00320ba412882b503ca00fc02c80b706da0a3c867870b03a219f406f8653002a07ac0f6825d221209a205bc3ab03ca17fc17485091fda002417a90c504ba07440f582a5052a206200cc22b010a005c20b843b0ec20dc41d583a1003217fc914828905523f9c0e78e148033105c2eb879d021e11ec00c40258456021400b85ef082e175c09f80b700a203041bb83a1005608044f38005004903062ff8fcf0181034e4538002818341d400440b7816e105c2298e22816f0c9c054c049051d022e01c90d8810b005c0428ffb0f39021605585c5010a002411090870539021605485ff0ad641fa012c0190241005e2e680170f9a0c2418380b7002e079c16a82d3059a009434684a90236034c0158427011603041d48303028202142268de4810b159c7df827b073e02120a0c08b0176005c0f384108117009400b81e70e0a37240a0808b074e0a2a0a0c025002e079c3828dc90819009605b82cd05aa04841718025059d02de00b82cd082e49ac00f408584b217e438e859109221e546fa85db010a1c8487985830a2102162be80550206061c2d98583153d01760428288802f005c16982d500ba01e40ba407f8116103a02ec01705aa0b3420b805d08ea1d8c6da84131abe0c1c090405d80ba0b4c16a80b700fe102a05bc2d30ce2159c16a805d00fe07d41454085a47648fa03fc417094e15b416e841c80bb10ec21c81ad08ba11dc166805d040e08841668225059a029c24791d31c250176147856d059d005e16982cd004a0144029804d05de005c3048477035a0b3a012c4170ada025485581f2802f007400b84170282182425482ef0406349c1718180803f0c0c49440118022021200cc307003210ec1e34019860602dc00c813f05aa17bc7d64019860e02dc2f7805d0032466c0028125003e009c211802500fe0b540e7880308420d741598fea816f0c1c0028125087610f40f08303016e3fac146861b03d244d2146c2d5000a04942eb81e1027e17bc21180270606007c00c802500fe090417e81cf100607e60fc825482af0a341758ebb02ae3cf2117c383045d0c361ce83a3009a07a209dc13b0832247407d88fa850f0a3c186828688ab1b6468944519e723afc0a48f208893040c0358db0863b44045684087800a021c05e4313800a0c7205ec88d000a0c4c05e8886888f029c2fa4313911a0014040833906260a8c4264445865a221a220c081065a222a1a5c34b23390f0e2ff83c280c70ebc031443f801a2b8a219c1c71049024e0a28092857707ac15d442b8066451a213c7110f5503ae11080eb02250f361e68bd306161cf21e6c005145d08662a882190d7e3c9430643bf8aa208642b580eb2456026a058c32d0769015685480b1079a2b24213806f15860efc1108054877f0f348548ac9084e01bc1df8ac2884f0c0c85443cd862e42a20d5c23d0d9606aa1dfc0eb01610ed61df8bab076a001452f833b12660a8c05843b5800a297c1da83bf175600145d2830307990f8607d87da879b297c03783b4877f0c5c5af80050666297a1dac33316bd0e7e053825886031dc408e8e0485db04c447f420b8f96044a0e9c32d03a5077619d808083a7001404041958aa6122204fc3fb02050206043886f10c2027c040886c813f027c176886f0e7602f4433418d895e46da07fc10300d6074a07bc30300dd02f605e806f0ead02f61818756813f2174195831710bd021e18b87568103021c38e86290101021e2a1877710e102062a18103234e21c2009c5630102154400940839ec23b3c786925b1e89011607f88628027481439d839f0026100c00283cd008a06541df833b1549011619d8abe8027158c2018301073e00140228013017a020c0ee81250ee23aca041c56308060c041cf8005008a02f404181dd024a1dc47914083880602f40228005073e020c2b18301010e05440a5815703ba049479984531e1d021e45988e11176232c423886f07620ecc8a186b70d8216bc0ee88c68107158c2018301010e3d840098ecf0e7610241cf8005008a1a8c04f8f0d010605440ab8f3507c23eaa043c73b0026021c2018045073e048c0c480050ac617541e680f71d6e153c09240f79d8603d40c6820b21ca3af2043c403008a0e7c0918005002602f41da80f502a2082c7b2873b21ca0f347a880f7010d0ed639d84271e4e001402280bd0769109e2018045073e048c0098189000a055c39d8d850942134c0928f36879b26944c283bf12e1048e09188e0876b0774092439f8806044c11080130baa158c035818923f20722023c0050e761a5a022c47d0ac60114023801d22ed011e81f8446808b158c7fd83cd080602f426a84a1073d004e05e84030ac617540098551049a111c8d585c50b9a170402387130942120426a40138aa2011400991aa817b158c2a884030baa169c20484cf017a05ec1da40bd8e761a8c00280bc810722ec041884688431754285441d86ce1102133d06504cd02ce2ba80b288371b24308441981f203dc52141bb81aa06ea0d4c61b0351003620c800d0226088434244198dde00341e28684880f)) (q (ReplayFast.packedGroup 6 0x3ce0028df481d3001407980e9140503ce002831081d303cc0ce80e9022a050c38b86e500d6067c6f485db0de200142838117004a039a079c19d01d204540a187170dca01ac0cf85db0de200141968507022e0094079419f800a4444081419d800a280c07480050a0e0a8c1e6419b8c3619bc4084197800a12420abc46502ad062685b830c817f01bc05f418783e2044a0c0c49f248105fe18b821905c105ee25783b482eb050c1e8416f871e1cfa0adc56721da10320a1c143014e1ddc00280170a65055e23581d88287029c2fc8777060e050a025c04b07ed051e025842a8283012c368413f8096457a09ec04b0b6104ce02582a68143012c05041278096451a091c04b1c9904860258822823f012c74d411b809638aa08cc04b166900560258014821f012c819410d80960b0a085c04b0cd5041e025903081e72db40828b6e81db304c1188bf681cf0d641c2823e81bf001488540d39742001435d40b1816208e2060cab7065a2e6a05cc00509c502de07d82de81630ce413040ad815a09e413e8e32815b37dc13a8dfa81530dac358409985f20b94363403782a2065c01b81b7146a0cd405a40958ee2029c18040858756035c0d240838616113a03dc097102101de0e980bc80eb074c0434073835618ea038c2210d2d013e1598125012e4902025c04f000a020c025404f8666012e025804f00f6025403787b10bbe01cc16d404b800a026402587a1009e03ac1ef404b809e01ac02780eb01521ffc2a8807100ea01dc0258ca51e0101de2b1855122c6013c075808500ee01d41c8905504ce3e1a054c551009e01dc038806b02261fbc1f286991e19026602780730132111c2fa854313e6013c03980990bea150c29b819d000a1e2c055855e8133013c2ed8099000a1ea204cc32d009e176c3ec4085809e01ec04a806f000a02143cb83dd0baa03ac1e78696810b013c03d809500de021402780eb0c2d022e00983be80e701ec04a8717009e01bc34d808b0f62206c3e3807300ea225a045c0990e2e1a6c045800500e601d43c087a9112e1e12045c7170c920cb4045833b0e89026604c80050eb60cb43af40998672001481a4095860601ea045c3c5184a1ef2042c32d0f8d013e02780050c961e24041c32b0f0901ee3db832d000a1e2202ec0f90101013e18b87d5062e0cb400287a4809b0014852402b81620152012c0250952069c02684a9004a00ac2eb91ff03f5013609c802b804a3ff42548017082e00ac23a843b23fe17fc7f691fd081900ae6d685ff0b7e3fb400490250d5e116c0bd80a2804b12a4012819f005645c4270804c805700ac012819f0216046c7fe801720d201ec0c585d70626314c02784c508ea079c209866906d613843dd843314361b3c256828703de093c001808302ae0e240378122809f00ac0278dc90815013e7fe80170626199c1b5402b804a042c02e8567033e005c14588170e4a0f0c0044025809e0094013802b00bb0a845ea402b804a1aa405b4025882e49ac6da802504260bc41d04025882e343c04b856d00f6005c6e480250cce00ac0bf82b3221e0022027c01709521d447fe8312809b0acc214819a804b444c147401da1b2047427a401980de123a00bc3030022007400c80850612005c2f784170bae093c01281270c02007c270800307d64842012c0190612021400e8005049e0134012801e809b00442eb84a90bde005c00c8307000a1a3408f8e2123fa079c09c840a804b029c1ca831d0a6a2a4a008c303060e175c20b85ef002e021400c801d061200443ce837d023100460028147049a093c11a801f014e004200fc24d0311007600c821f003a0acc20b80170bae007441085ef00320c1c042830912a60e8400f8363084e0094108804e804b021400b801d0f3a135c00c820706120434085830321b2029c11184f4803f0c1c254802507e2043400f4025882e005c2eb801d104217bc24d84a9003207dc0128079226600ac05c905b01e5009600c8609082e005c2eb801d104209042f781f705ba36e402e802a803b001c30185ff00320ba420b83a91fda48a400e81e706c60ef47f390c508a61c2c126909903ca0d3c19181d105ea0ff406f80ad04ba0a0476282a50df605ba00ec4170032180c8ac8085074217fc7f6824d07e602b200cc019003a11e400b85ef082e175c69383bd0c12180c115828906f6080408340198032007404286df1fd61ee41b88133005618240734019803a11e409e84170ada0714374839700310076026801d010a005c01284170bae022c30086090ada20841b183a10482246a045c6cd009b00740128085082e0134300860306c60a3c174808b07d6002407680a30cc243d2045c60104de0d7c144828f2212186c12e8251054a0bec14a86fb211d013604a86090ada0c0c012841706c6005c00e85d7104202141d0804d05ce0c240d6808a812b0a24115801d002e1e7428b84170bae190c02e81ef003a00946da828f012a48ec295405d8bde04fc25a82fc803b005c01280850612105c02e85570ace0a24147801d0c060d8c1f58009241e028a00ec5ef082e175c3ce820109d200741bb86a924d644ba02ec05d0566021418480a880bb00946da85ef082e175c060856701320d8c301805c813302141848017013202a606980a8813317bc2eb80990f39030601280b79b6a102a054c6010c9e) (q (ReplayFast.packedGroup 6 0x8a00ac00b0a5e013c2ea85d30bae1764074800304aa090411d8453002a007414986b101e60494019840f0d4201ac19e853f010500ce2ea85d30c0a03548948265001e01ac1e0401d82ce0c5400e847d0815008e00783c0803b17542e98003048203a42ec8023100e0072011c06b0baa174c24983c106e60d546ff8e4b04e238da00ac04f001614bc2ea825501d211742dc85b50b7a175c30285bb073a0f941f9828f089a0d0c0358493007e003e0568d3d1a6209c469c400b801e013c30385d50ba6005409a85570a1200cc6808cf50046342428d85211a3a33e465f808f045219d46708e3f00f20354080840f1a1a0f640058cfd055221cc26a402399ea344468086070baa175c302839d07e60f64011828f19c2067404484050c8232d470780c3197e0ab467c4033809e005407480331c0e0ebc701919b00a21d3a019c5d50ba6005409a85570a12148428d800f0066018c8cd874700a200f402d8d6880c703a400780150baa174c09a85570a12146c2908033075e055470f8cbf211618c409e403380ae39547508e25019e0a6415d82290cea383c6a38e3f01aa04043a3840f1d1239ec1ec800b07fe38f408781af14610056007804f0baa174c00a855712ca09541218029075500560318033002a013c284808d0496114c0498dfb1bae398470b8d95080236ec085409380ae033c0498dcd1c2237cc6c581b70802028408d814b0d3d024e049840107fa38bc74a822902023542049c0cf012637446c381c10245024e06781b7024638bc6c782990215023672e8e0d1bd63ab422982990802042c6d34063a4c6003a01fc5d50ba6175c5198a371446287c89c8a288067003c00a804f007e00cc007804f0baa174c05d82b105520ab4208825509a2155c7048e591c523aa47208509045219446a5855902023a3201fc04f0ba6175c1748965011a0c1c17b848309a239646f38e290caa368a019c5d50ba600cc7528e091cb2379c2ab824b0a1238a465f908b0c6249fc2c5814b1af20d346d140338ba6175c0e784d106820d6a00ac04f1a3233c400a84d11a2a092c0db85d50ba634642ab8509009e33d46808cf9045204fc67083fd0202343200accf10baa174c2ab850919ea34042eb8483028a058467481b3049633e40b38cbf19ca278433c400f802a003c0278cf51a0a3404031850919e206d40198cf9045204fc67080d50202104468684d107fa3452019c24b1a31003e007803f002a018c02782550482397473880330c0e18146f580a9036a0d940a28167016a0664165400f807e00540318509023205cc04984c509a20dac2da85bd04960bf4358814501c6003c067927f0c6218dc8458503197e38a46e88e1b038606e2007ce4b1bae385c0078d948127174c2eb840b0906024c1ec824b01c6104401980c501aa018431886332122422c31281ab1c961a946ca41ab997e022469a417381ea16d42de852105fa038c054411988a6005201fc01500c6013c7068dff1bf6033c2908df308a6362c77f814b1b99005602785d50bae03a400a8cf51c0e0ebc701837104fe1d3a00ac063026a175407485210a3614242eb8119002a103c1ce80d5007e055668083af1c9d005607480630a1217542eb80151a02398470b83af1c4e393c84583f306e209fc3188d3d02aa35a200ac3d900c603a428485d50bae00541d4803d00b609fc01fc03f075e33e41148ce080b735841148000807f387c1148d42802b013c07481010e8e00fc00a8e1f075e33e200ac5090bae176402d81eb02e619d48458e3f0a0218c409e8d091a0a3474686836f07fe00541e480d9035611941c6803d022a339418391c48357174c2eb84c3085a119c67281db037e0574674413d8ba6175c1d7927f1d0a11c423384c31935046603181350a3614842848d111caa39ac7508e25019e0a5c71382291c1e412c6a381011d120ffc08c813d1d32115c6cf408f8822102c04780d5033a395471282291a8d067607485d702ae122a09acd191d3a031e303860501d206948cd8051014b00f4165406380c6067468c8e711d4a03a40528e9d1fa60692052ce5d1a32013c70682971bd60c3c2298e911b4e0ff40854065819e031c69e4063833a397468c804f1c1a033c7e98e83007e37ac03186390c46029412a406380ca018c226819e814b39747388ff9014a04d4722419d8baa174c2ab4053841229fa01fc19d1a1200fc67a404f809e014c8cd40e3828a059c0b08ce51ad235846b68e8b1aa9013e12780e90356013c68c81a5033e093c01a85d30bae17642298da70132120c2628deb0296077477d40999cba033c3038605028a059c03082cb0d0637aa027c1ab01d217542e983b100060eb40e882450a12344467c845319d2013c1838167062a3394678800f1a0a0ac423e874d06b5013e07486070baa16dc2e985d70bb20a4c07982f90132049402780e323fe103a0d5c24f1a123a0c0d581d18baa16e42da85d30a5e000c122852c835703a42ea85d303563a0c0d280031cf6091428484531b360744149814b1bb907467278e1f052a03a40d28e7b019e05140b392491ae237747f18f0a838b0ec407441ab8baa174c27241a587660ebc741419f9cf60ec474e419d806a00cc70140f3833a0ec4079419d88a234240a88d7081970ffc065411780a21a52079cce9118633c2039c4af00e503a6079831701d1) (ReplayFast.packedGroup 6 0x3a400586070bae18142ec861b049a06a41cc80351ad200046ae825304920b2c6b08543052a1f02014c1631ae9009e01380290bae002c30385b50bb216ec0178033035100d600585d70bb2058c09240278052009a017c00b0ba6175c0b48482804f175c0748157001616d42dd80270c2a00bc0b4803382be116a017c5d50ba6175c2ec84831d3a02546ba40298bae002c30386050bb2135406b816902ca093412982490c36066c7a5828f00720e64201903b001e1d746b48d71059635746b0800109de0612013c0d71b39008e00585d50bae2cc2005c02308ae00a40748027075e17542eb802f0016100c1ce8d9b004637740d981550766031c2d18e850532053c0678605097e3fbc73b83ff023e051c70f807d1c0500be01485d70ba603a401385d920520ecc063802f081a035419c8037042900be01480e9004e0ecc22e85d7018e00f41d7802f1ae235a41f98fd309fa05e4284805b0ea500be01480e9004e0ecc0118457018e0ebc00585a30bae174c2ec902901d20fe419c8215006a08dc8cd8d9b1d0a0a6401b8ddd07ce025c0248e76804f00a40138ce9006600f40ae8ce4804f340400580e9005211740178d09007e34642d18d1d05320164011804b098a312c25f840319e23fbc068814d036634341ff81211c8e050406c802719d9012e014803d19ca340400580e908ba00bc684803f1a32168c68e82990baa174c2eb85d907f240a40ab83ef19e20ce410a8035006e0f9c04b8d0d009304a41ff80d9024100de30291a2806b181402490aa805f00a42ea85d7007a045c6724029805200bc6884029804617542eb8029005e395473d839d0e8e0dc422b83d91a8e09fc85b8d9f1aea0144703402f889a008a014c0230052113472a402981d20ec4011800b089a3a7403c802301d2002c22683b11d3a168c7508e8907fe115c6cf8299049e381c0858de2804f062c0c14023805e181c26a804f0016008c074802f006e014c2d180611cf600d4014806306f20e4c01385b500ae16642dd845b0496389403290751cd6012c6f14065828a04cc0db8de280c303a42da85d30bae16ec1d787ab007a018422d406381d21bcc029406182ba35c2029c1a5033d00de0178029004617542eb839d07e60dc413f90b703121d4c0ce8d471aea00dc6f1404f805e03a4011800b0baa175c72a83b302aa39741ce837109fa37ec2018189033900be2eb85d5009e174c005839d08060dc485b83f30d2a006c0c48e4904d6003c011802f09060514229806507b200a402981b700c2054c3188d250002424434e405382a634b2027c02901d2008c00585d70bb2014c1d8804f00c6375c6f58453019e168c6c38def03820a6420080831b9a051c0a281490de644346ac408381d20ec41278dea80c7175c2ea85d301d2100c1f783b1006a11742cc8605019a018c04185a70ae2114c6d3814b00c218e4311865d1f7a026401d88d8810700d407483b10bae018c2ec85a30112020c0a2815108a61bcc8868d548113168c01a80e90762018c0a58083806a020c20083fd00f23a52041c1b70266020c14c824b1c5d020e0db80cd024d018e0db80cd1cba168c2298e611b2a10040a581271b76092c70b404f81d2008c005802900a60ec42e985d70906114c0a28167009e015c6eb8deb1b0e356406785a303821a746f790a105321004087404f8ba6175c2418167028a03a4011800b0052014c1d880350c0e181406681b7009e35a416585a31b020a642008126809f00a40db85d30bae120c0a2845301d2008c00580530762015c2c586310dc6424434e8d951b4e168c0278daa80a7174c2eb8e4f1bba033c02984030906114c0a281671b361a3c6b840539bba174c2eb8053090610340b380d51ae200dc6a1405380a60ff48918e7680a737742298d9b0296102472780570b32174c0298e850b463a0c010804b1cca0ac406181c71b7a167c73b848501ba35c40b3807680a7114c6cd814b036e393c06786050ae20a642d38147049e380a014c023001600a46d1805308a63a62029ce5901d2008c00585d50bae0ebc1d98e7f1d4a0e741f984fd07b2100c6a580531c1100a66f3814b036639640148ea50b463aa414c80cf00c639fc01a812707fe3a3403cc54b061d018e72c82990baa175c1ce83e507e63a340658d4a8053396407485d50bae0ec473f874706e20e746f38d4b216e0f640a5802880a70fe41f4405184fa0f4a014c3e91c11008e2da85bb0046116c22e80231a2a002c2ea85d30bae03a4014840308fa0e7468480af00a21ac4029806b1a31014e30385d70bb2093c2a586f300723794013910d17aa49a2028c0a7028617f41db402999d2174c2eb8483028a070402c8d010016059c6788ce501a21a7432c90a10c46412c01485a31a3a013e20080a08053340400585990c0a169c01485090b1a14a467c8295197e209c1608cf519fa09bc6414029801618142d38d0107560c3c0148d0d060e1de41fe8cf9052a043a011c0230066114c68840339a02174c2eb86050bb200f467280e1238a2e64670828f19ea09f417980e8804705840ae8d11007a339200ec5d50ba6175c3fd8c8e802b17542e985d900a63042005c015001614bc02780e904aa008c01f803307e6007201fc3ad07623442019cd09076639ea011c00b0a5e013c12a80e9081e035400ec605051e17542e9806b0926)))) (q (q (ReplayFast.packedGroup 6 0x147201bc38301d1007e00c86010bfe180c005801f0d420a2401b830506d6199c7f38fef034e058c3264037803e1804327801f0c020a24884835f054a094412e81eb06d61bec051867302ed007e18a824d06d6180c2ff826f06be0ca4122809d0362025c14082a500d2432405186fb08960c8c93185991fde04341fe82be8033129400c808b08520dac1ba80a306a2165200cc025062a12941b583170606001401b8019073a06a405782b50002007c03f828680972ecc196804a806b159c01a404b800a2b4200fc01f248101268dc80e8808f376c074403f802a02ca01ec46301f60b1a000c0011d0100d600083ce8067000449a40318002286a014c00123f1007e0008284803b000430540138052007400280190be203a4009806d04420fd2009c029003a081c0098005003217c4074801f0a8600c421f401f8052007410380050032007c11087870066176c2ef843680670cb42f880b7017900c65a98221138602dc19c8856803f00740098005003217c4074843f0bf21c5c3248221003e00c401989c7154e294c1c183e30bbe086a019c005002617c404f843e806317c40098005087e17e438e8629005200b60c88ab4803f0064002801d005208843c38001003215a42f88013000a10fc2fc8717047a00a4040801d01d2040c01885750ae62b6c26f85470556007c1c0925f122a47e401640318be210fc31385f880530064014801d000a01c2014c01905463ff4074800500d600a40178103010211c41fd8532805f00a4002806b0212177c19685f506721c74314829e8053004c162401d8032044c00e802904160b4413b812a80530064089801d078a01ac009800501d200a40ab85f90e3a18a40168381022214cc157916f057100b60ab8ea30bf100a600081130ad247e42e385bf0b8a1724102837e803b006400e820b0b8a061a00ec01900d60c94009801d02ea1c74314820d000a16742f890d7087d007600c80e900260014192919100d611942f987170de217c400e843f08620cec30689a3133a26ac12b9198803b0c948c8806b08ca17cc38e8629005a0d7c089869704de0b5c30682570052040c19d89a70eaa00744c6402988ca1fc42ce85750a8a075a00dc49d0015004e00c8013003603a40ab802d000a096c2b18551110214ca00dc0190aa2006c05582210061006e0238019822a065c185806f0a3a0c2c00c802f003601bc01483150d42445c019832d076a025c18581ff001600940c0402981d200bc00d806f00522d1c65b85df08d617dc38b823d062a31f407488d9045e00946484029800200bc00d806f0bb600d42b38315079e445c0058029119e43c401281d8806b102c00dc0bf00d600d401b84a5005e01bc00d80f510221ecc048836b067e083c19b832d08ba2ebc2c181bb081e2eb42a589588037000405f806b006a1ddc38b8693005e01bc1968af5175e43fc8688207176215fc33b8f8306d6131c884801b2236152c1cd4037800201ec50d827b218a0daa01ac02f006701bc36e402f80de0c2c0748a4915a6177c0178acf0a8600cc874871d0c520642017c30b00de18f4074830b00de00bc02a803315a600a4247402f81d20c2c0378a49003200bc2018a9c806711c418a8080805f00042b38315079e020400584711f6e1c5c11e80250cae2aaa014c0010ace07fc1e7800b801600a405c400b862e002a014c33301bd009e29c80e8804711b4074400b8046002c002910b14e5008e882800b800a002c06080f701a500762ed87770e2a3ee4258871f0c4211ac8b6862d19de13342c084b301a2041a005c0d300160a8c00280b0802b14fc074400f870e03a2005c00500160cb4483400b92620cec52e4003800a2b4a000c0230002002c2ea85b90b6a174c00780030016185400a86070c0a029200ac0010016181400e800b04a600542298001001617542dc85b50ba6009a00ac001001617542dc85b50ba60054011800f004f3a74001c003049214b2011c0010016181400ec2530b4d005600a84d1005d0056000800b0b72003c00a824923e6021200ac001001605140b480151d4239546cf8e991bc6036c14c84010241005600581690051003e129800a8003002c303860501d200d40b4816304a600046ba82cb075a008c6b84001806a002c007860500020c541838249051209bc0b1815f02d2051401385d30bb200f46f18e551b3e38940978e6b102e49a486c400f849a002a000c00b006a058c0b480e9004e17542e985d70002003c5148a1f070e005401e87471cf500563a38d70801f002c01a81630c0e000486381a7062a0c1c013800f1aba35a46ac801504e20d946b288171ad9003e005803502c6181c00090c7034e0c541838169004e1d4c00a803d1caa00cc13888171c790006005803502c605a40138607035a00dc0078001003a00f4703401d801600d40b18607035a009c00e8169006e174c2ec8209060e0c544898a7f0326205c01e8032800335746b4827d000100de074800b0baa174c2eb85d91452287c07e8387166235c201ac0270016181c2e985d70bb2093430d81a90ee200d4129824901ca181414786070baa174c1658d5d1ad235c400084ef04fa28a2019ce6b1caa0d946f1402780d600cc01e8027095a15c40058719006e05a41298e9c806f002c30385d70bb206a439c40338016181c302803302c601ac12982ca8067) (ReplayFast.packedGroup 6 0x1e2009c00f00250386007803e81bf03ec01f40dd815614ca000c0490001036e59680fb149501fe199807e816b02d404040cf811a0cb403140938666024a04bc09724821a8202ec73902760d1c067802d00ba00fa02fc05f0396022a050c005018d00de01f800f006e0282016c02d05d90196016806481b300b488f400982fe002206bc02d031d035630f8008808b00b402240d3805a0d5a068c02d04d9033e0168130819b00b449440cb805a1242064c02d0ed5031e0168498818b196c00440c38d7e0022060c02d0e3502fe0168794817b481400440bb8daa002205cc02d22a502de1a48008816b11fc00440b388860022058c5e9001102be2f38008815b00b45f540a9805a3012053c02d17c502960168942814700b45f440a1805a2f9204fc02d11fd0276016894a813700b44a74099805a0d5204ac02d1125024e01688a0812300b453c408f805a29f2046c02d14ed022e0168a80811300b46034087805a3072042c02d1299020e0168c1680ff00b443a407d805a28f203dc5fb001101e6016884e80ef00b44fb4071805a3082037c02d15d1018e0168b6080c30564266405f805a0d148fd405b801e05f202cc31b0011013602b802303b1010e1848008807f0134016c317001100a6007816a8033154c004401781ce207a009c05f19c61a9a008c54d00130094002807b0012005a006c575069605ec8d9400985b201e4004801100de006419683b500b2018c02d800d078a02ac629806100fe024402880430522012401d84ad00a6004c014400d8022003418a8076801b0034037832d00b600b4030838b0022006403183b5007a118c71a80490d8608f42c486d907b613241dd84ad00d100b6006806f065a018c004803f005901be16c807a80cf019c361406d806e014478a406b8076108200bc005002d0096002806b00f6009403c806b80da12242a6806a80db0654037806d092d01be18d800522e21f0c09b406d88ee0d9c2f49227075501ae23b8fd31a4d010e2578037236d007e00f804280d300ec02940678b12450a032c00514f10026002800880bf0ee4074405788ce03a2028c45f01d1002e1eb800a809710940054049893e002a01dc41f001500e62ff800a80130024041401f89d600ea00bc017001210fa00bc057003e002c03c807d0032015400b802c803f007c03585ff093a15b400e401f803e003401c80e8808f05b47ff925e803f015c00f800900f201f421f8019015601fc012902900320154012806d052212b490183ed18a60244014cd3b08b1007e005856b00ae011c02a807900fa007c0144047808e0f140358049004a019200bc1bd00d6005c1e2804780a20cc40344017802e019425780470019005e0de806b095e03a400b80670bc60e948ef852f2316097c00640398a7e015c1c28519005900d62aa8005001301f4004807a8023001403e40098012100c1b580090032159c204873f0d5612d2004c00901160d7c2b3831500ee120c3d580110316007c018801d00e20e7401a81a30342186c25b40359f1e03a41af826f0ce23c2412682451d9a3de402f824680230c2c18a80090f56120c045856700de04946bb801d002209cc7974011861603a4006838700ca0cec01a40098072004401c82a10616159c02588ef062a002481280a3080605ba004c0091fde078c914404b862a0dac02580850ce2186c04385a301aa028c159840c810f073412a408586d64204025c36b0542002c01c85670afe0a2c126809b07ce3f9c15986f70c990036006804a81070034227407f801a0e5203ec00d04b101ee006821c80f300341124071801a02ba037c00d0ee101b600687a680d700345524069801a29a2033c00d14a101960068ab280c700345e44061801a2e2202dc00d1729016600687d680af00345734051801a244a01ac00d12f500b6006802c805f14d4074402d97820014064401387da002a006c00d01d6004c02b400d805a0ba4017800c805b00341138108801b003401a8005005a123a01ac0eb03920036002800d00a20a8c299400d806a001407f800c80af00b40cb4051806a00b40018005001a00b4081857506320cdc19f836b06c229da01ac03500270c541818012806b001401680350e76298201ac005005a0cac53b82a3065e26c2016c02d00a2009401a4039803e04e201ac11d005a005c028402d822a029c0168039006a2a841838086806b00e401a805702861c7431480a7170a2e1c8d38b8a807300b401a81430e2a3ee438b86f100ae00e402c85db00b601841958be905060c7c15e406186562f9a02dc1430e2e029c1c58105000a101a02cc03900b20cac61040598072015c05381430e2e1b942758de9065603b201cc03905fe032201cc02d02861c5c372914101d100b6002803502861c7431480a70fe600b40a1871d0c52029c01a80050fe60cb45cb91a7172100d600280a702861c5c3728035040e36c4181911e806b0c0c0a18717047a03a401a800b025a013201ac05100ae00d401c405781d2015c08a81430e2e029c028805900b60cb40128b0717220e1c033405b80b2410c02b405980ae0cec08a81430e2e1bc426d8051014e1b946d882071bd20e042bb80e92282016400b892e80b30cb402bc0f7000a04540a187170dca112410386f10206014426d80a71bd20e042bb892880a70f54005405181ee0b82027c5690ada)) (q (ReplayFast.packedGroup 5 0x2c06540158666001a009c025007e003c29886eb0c3238d402c8092801b00d402c80070046015c00480930046015c005805900b61112004c0590881001e00380110036009400480bf000e14bc02c8043006a020402f80570cca2ac2004c0c7017e010c02f8007049601ec04c8f75049e3da40f58f8b052a094c7658011006a09bc3c7866d21160adc043858f1f3d001e05f80c7004a008c0038059017a1f1400180550012000403984af002e46da003c025000e016404080bd00aa077c3e2803f024a00347938013038a0182009c435047a1152006c025007e001c02c8081017a01543e2800300861ce409d80f900ba0cd42f188e7018615c420d8d12800f031c012803f00b20204005808d000e0154231800d0006023c2978011001e02440098ce300521b640a884cc801b009401f80590102001c02a84630016023404580e1008e027c0c68000800f002c04680e1000e14bc05e400b8012006400140078016019405780110166000c00386c3020615246f4400b804a13ac0458059010200fc284817d011e00d40198403013e04941ce80f91e61001e012803f08ba3c54000809f24be02d2000c0390001000e02c8075000a009400180df000d000e01580bd00aa003417480030016077c04c8f5c8017023c045822d0205000e012804d00aa051400680210006077c047808b004e00542f180d301a205c4205800b042d000e00187d1011d000e012800d009a015400a84cd0dae3ee4001802700ca2b6c02590148007015426686d71f72007406e8002803b178c1418102801b001c05e8043004a015407a814514a601f409d8a4303be118c19a89ad001a184c265829b0b561b6406d823d015610bc40380411491003602a84af0039001e05e800d000e0014015c04300bd008e012803e800f010c119800d000a02840158007004a001402a8023028a01840ef803f01160b1c00ec0490039001e003803a8097166c071403b8062102a015c02500aa05140928f1f03be075404f401ba20e024200bc025002d002e0258569003600e403590df01de0f94005400d86660034021832d00dd00360068145017a0b6405c80f1081612ac00ec025012e102a006c025007e003434886bd0dae015c0128333007e02f487f820706760b646d48e350702003c01d801d095a1324015403b8c1201241e5809c803b009401f800f007201a400e804f2245003605e82d9018e0ccc19682d9019a032406c850f1f7200342ba91b3007200ec02484ad00a60eec21491ed00c5039682f808081c7077c1b48d12810f001404385830205038601280e0810f0ccc2c1857b0ae2021c16c80c3018d01e604083530672) (q (ReplayFast.packedGroup 4 0x31c01280590956025a000c0010b32000c008800901ad0006004800101aa000c00880828003102c01280cf007e003c0048007001a02a405380b708ba0224063833b121200040338f14801b00d40068025007e001c056833b018a029404a803d0002031a006c0cf006a031c003833b004a00fc007800d0002014404280c5005a34bc103815a801b009401f805100da1b0c2c49143031a01c2004c025007e00540178007001e002402b826280130054006800f09b21794004800300b2004c03c800705920cec25e84150002039200ac0250012005c00a80bd0099005e003800b00b2111200ac025007e001c00586dd004a001c07d80090006002c1998015047a38d46d4848f006e00e405d40158016021c021872d0182355a006c043001627b4012803f001a0024009c45d016202ca006c007001a010c02c807e801b003c01782628013004c03d8253001a0c8401a800700120ccc19c833b00ee00c404d4009800e004c01a800b08e600940048013001a00d4297800709b2005401f83e10145002600980350011004e006803500f6142400980870032005c012800b00b20e7400f858f1f4d005e00d801300f6094c00683210016016c00b401b804a006402c80448033008c005800d000e03ec01480ca802f001c4ef8031091d004e00680070026) (ReplayFast.packedGroup 0 0x50016001c19980cd0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34895 : (runProg 6 (evenMask 217) (s34895,get4 s34895 0) p34895).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z516 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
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
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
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
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4693 := (m.poolC true [50, 52] [2] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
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
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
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
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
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
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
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
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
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
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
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
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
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
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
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
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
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
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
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
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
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
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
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
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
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
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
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
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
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
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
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
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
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
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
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
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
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
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 30] [57] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h64 h80 h84 h88 h92 h93 h99 h100 h103 h104 h107 h117 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u35 := (R u99 Z1765 99)
  have u40 := (R u104 Z2030 104)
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
  have good : Claims4 f s34895 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4492 u100 100),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z854 65),(R Z5250 u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u7 Z1997 7),(R Z5631 u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z3197 126),Z6368,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z247,(R (R Z4814 u93 93) u100 100),Z247,Z247⟩,⟨Z1108,(R Z5351 u127 127),Z1108,Z1108⟩,⟨Z2281,(R Z5746 u127 127),Z2281,Z2281⟩,⟨Z3521,Z6620,Z3521,Z3521⟩⟩,⟨⟨Z462,(R Z4940 u100 100),Z462,Z462⟩,⟨(R u92 (R u84 Z1422 84) 92),(R Z5431 u100 100),(R u92 (R u84 Z1422 84) 92),(R u92 (R u84 Z1422 84) 92)⟩,⟨Z2608,(R Z5986 u88 88),Z2608,Z2608⟩,⟨Z3826,Z6980,Z3826,Z3826⟩⟩,⟨⟨(R Z646 u93 93),Z5031,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1712,(R Z5532 u93 93),Z1712,Z1712⟩,⟨Z2834,Z6166,Z2834,Z2834⟩,⟨Z4255,Z7661,Z4255,Z4255⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4699,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z903 84),(R Z5288 u117 117),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R (R Z5649 u117 117) u127 127),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3325,Z6420,Z3325,Z3325⟩⟩,⟨⟨Z298,(R Z4837 u127 127),Z298,Z298⟩,⟨(R u7 Z1146 7),(R Z5369 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u126 Z2386 126),(R Z5787 u127 127),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3618,Z6698,Z3618,Z3618⟩⟩,⟨⟨Z487,Z4961,Z487,Z487⟩,⟨(R u30 Z1450 30),(R Z5449 u100 100),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R u99 Z2649 99),Z6030,(R u99 Z2649 99),(R u99 Z2649 99)⟩,⟨Z3864,(R Z7074 u80 80),Z3864,Z3864⟩⟩,⟨⟨Z687,(R Z5050 u127 127),Z687,Z687⟩,⟨(R Z1761 u100 100),(R Z5564 u93 93),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R (R (R Z2904 u40 40) u54 54) u64 64),Z6220,(R (R (R Z2904 u40 40) u54 54) u64 64),(R (R (R Z2904 u40 40) u54 54) u64 64)⟩,⟨Z4303,Z7796,Z4303,Z4303⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4746,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z952 84),Z5316,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2185,(R (R Z5671 u100 100) u127 127),Z2185,Z2185⟩,⟨Z3375,Z6482,Z3375,Z3375⟩⟩,⟨⟨(R u71 Z330 71),Z4863,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1205 u20 20),(R Z5396 u127 127),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u107 Z2434 107),Z5854,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3710,(R Z6789 u80 80),Z3710,Z3710⟩⟩,⟨⟨(R u107 Z538 107),(R Z4979 u100 100),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1554,Z5494,Z1554,Z1554⟩,⟨Z2680,Z6068,Z2680,Z2680⟩,⟨Z4060,Z7261,Z4060,Z4060⟩⟩,⟨⟨(R u7 Z723 7),(R Z5204 u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1883,(R (R Z5582 u93 93) u117 117),Z1883,Z1883⟩,⟨(R u121 Z2955 121),Z6272,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4384 u93 93)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4787 u100 100),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1047,(R Z5334 u93 93),Z1047,Z1047⟩,⟨Z2254,(R (R Z5697 u100 100) u127 127),Z2254,Z2254⟩,⟨Z3446,(R Z6530 u88 88),Z3446,Z3446⟩⟩,⟨⟨(R u65 Z415 65),(R Z4899 u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u92 Z1317 92),(R (R Z5414 u117 117) u127 127),(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨(R u121 Z2541 121),Z5954,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3764,Z6892,Z3764,Z3764⟩⟩,⟨⟨(R u92 Z582 92),(R Z4999 u100 100),(R u92 Z582 92),(R u92 Z582 92)⟩,⟨(R u30 Z1608 30),(R Z5515 u93 93),(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6118,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨(R Z4200 u93 93),(R Z7477 u80 80),(R Z4200 u93 93),(R Z4200 u93 93)⟩⟩,⟨⟨Z779,(R Z5230 u93 93),Z779,Z779⟩,⟨(R (R Z1949 u46 46) u54 54),Z5600,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u57 Z3029 57),(R Z6328 u80 80),(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R Z4424 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4571,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z882,(R (R Z5254 u100 100) u117 117),Z882,Z882⟩,⟨(R u104 Z2076 104),Z5636,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u126 Z3207 126),Z6390,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z270,(R (R Z4822 u93 93) u117 117),Z270,Z270⟩,⟨(R (R Z1124 u88 88) u94 94),(R Z5356 u100 100),(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,⟨(R (R Z2316 u46 46) u61 61),Z5772,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3546,Z6658,Z3546,Z3546⟩⟩,⟨⟨Z472,Z4945,Z472,Z472⟩,⟨(R u92 (R u84 Z1429 84) 92),Z5436,(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,⟨Z2613,Z5998,Z2613,Z2613⟩,⟨Z3830,Z7012,Z3830,Z3830⟩⟩,⟨⟨(R Z651 u93 93),Z5036,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1728,(R Z5540 u93 93),Z1728,Z1728⟩,⟨Z2848,(R Z6176 u80 80),Z2848,Z2848⟩,⟨Z4263,(R Z7697 u88 88),Z4263,Z4263⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4716 u117 117),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z908,Z5301,Z908,Z908⟩,⟨Z2140,(R Z5655 u100 100),Z2140,Z2140⟩,⟨Z3335,Z6438,Z3335,Z3335⟩⟩,⟨⟨(R u7 Z306 7),(R Z4842 u100 100),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1169 71),Z5375,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u126 Z2393 126),(R Z5828 u117 117),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3656,Z6706,Z3656,Z3656⟩⟩,⟨⟨Z491,(R Z4966 u93 93),Z491,Z491⟩,⟨(R Z1473 u61 61),(R Z5460 u117 117),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u99 Z2658 99),Z6038,(R u99 Z2658 99),(R u99 Z2658 99)⟩,⟨Z3880,Z7137,Z3880,Z3880⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),Z5054,(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R u107 (R u99 Z1805 99) 107),(R Z5569 u93 93),(R u107 (R u99 Z1805 99) 107),(R u107 (R u99 Z1805 99) 107)⟩,⟨(R u57 Z2939 57),Z6228,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R Z4311 u127 127),Z7837,(R Z4311 u127 127),(R Z4311 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4750 u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u92 (R u84 Z1004 84) 92),Z5321,(R u92 (R u84 Z1004 84) 92),(R u92 (R u84 Z1004 84) 92)⟩,⟨(R u107 (R u99 Z2217 99) 107),(R (R Z5683 u100 100) u117 117),(R u107 (R u99 Z2217 99) 107),(R u107 (R u99 Z2217 99) 107)⟩,⟨Z3385,Z6492,Z3385,Z3385⟩⟩,⟨⟨(R u7 Z336 7),(R Z4867 u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u57 Z1239 57),Z5401,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),(R Z5858 u117 117),(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,⟨Z3733,Z6848,Z3733,Z3733⟩⟩,⟨⟨Z548,Z4984,Z548,Z548⟩,⟨Z1564,(R Z5499 u117 117),Z1564,Z1564⟩,⟨Z2697,Z6088,Z2697,Z2697⟩,⟨Z4069,(R Z7295 u80 80),Z4069,Z4069⟩⟩,⟨⟨(R u71 Z746 71),(R Z5208 u93 93),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1894,(R (R Z5586 u93 93) u127 127),Z1894,Z1894⟩,⟨(R u121 Z2960 121),Z6288,(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4400 u93 93)⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4794,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5338 u93 93),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z2258,(R (R Z5703 u100 100) u117 117),Z2258,Z2258⟩,⟨Z3471,Z6580,Z3471,Z3471⟩⟩,⟨⟨(R u65 Z424 65),Z4922,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1341,(R Z5418 u93 93),Z1341,Z1341⟩,⟨(R Z2556 u117 117),Z5962,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3780,Z6898,Z3780,Z3780⟩⟩,⟨⟨(R u92 Z592 92),Z5004,(R u92 Z592 92),(R u92 Z592 92)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5519 u93 93),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u126 Z2815 126),(R Z6126 u88 88),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z4216,Z7535,Z4216,Z4216⟩⟩,⟨⟨Z811,(R (R Z5234 u93 93) u127 127),Z811,Z811⟩,⟨Z1956,Z5605,Z1956,Z1956⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z6340 u80 80),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩,Z4447⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4636 u117 117),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z890 u20 20),Z5262,(R Z890 u20 20),(R Z890 u20 20)⟩,⟨(R u104 (R (R Z2081 u100 100) u103 103) 104),Z5641,(R u104 (R (R Z2081 u100 100) u103 103) 104),(R u104 (R (R Z2081 u100 100) u103 103) 104)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6398,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z290,(R Z4826 u100 100),Z290,Z290⟩,⟨Z1129,(R Z5360 u100 100),Z1129,Z1129⟩,⟨Z2334,(R Z5778 u127 127),Z2334,Z2334⟩,⟨Z3563,Z6666,Z3563,Z3563⟩⟩,⟨⟨Z479,Z4949,Z479,Z479⟩,⟨(R u92 (R u84 Z1434 84) 92),Z5440,(R u92 (R u84 Z1434 84) 92),(R u92 (R u84 Z1434 84) 92)⟩,⟨(R Z2634 u35 35),Z6014,(R Z2634 u35 35),(R Z2634 u35 35)⟩,⟨Z3840,Z7049,Z3840,Z3840⟩⟩,⟨⟨(R u30 Z655 30),Z5042,(R u30 Z655 30),(R u30 Z655 30)⟩,⟨Z1744,(R (R Z5547 u93 93) u117 117),Z1744,Z1744⟩,⟨(R (R Z2873 u117 117) u127 127),Z6184,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩,⟨Z4272,(R Z7729 u88 88),Z4272,Z4272⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4735,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z917,(R Z5307 u117 117),Z917,Z917⟩,⟨(R (R Z2159 u46 46) u58 58),(R (R Z5662 u100 100) u127 127),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3351,Z6448,Z3351,Z3351⟩⟩,⟨⟨(R u7 Z315 7),(R Z4846 u100 100),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1175 71),Z5379,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2409,(R (R Z5834 u117 117) u127 127),Z2409,Z2409⟩,⟨Z3670,Z6739,Z3670,Z3670⟩⟩,⟨⟨(R Z515 u43 43),(R Z4971 u93 93),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u62 (R u30 Z1510 30) 62),Z5471,(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨Z2667,Z6046,Z2667,Z2667⟩,⟨Z3884,Z7150,Z3884,Z3884⟩⟩,⟨⟨(R u7 Z707 7),Z5195,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1834,(R Z5574 u93 93),Z1834,Z1834⟩,⟨(R u57 Z2947 57),(R Z6236 u80 80),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4347⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4772 u100 100),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1012 84),Z5325,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u107 (R u99 Z2223 99) 107),(R (R Z5689 u100 100) u117 117),(R u107 (R u99 Z2223 99) 107),(R u107 (R u99 Z2223 99) 107)⟩,⟨Z3422,(R Z6504 u88 88),Z3422,Z3422⟩⟩,⟨⟨(R u7 Z342 7),Z4887,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 Z1271 121),Z5406,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u104 Z2485 104),(R Z5863 u117 117),(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3739,Z6879,Z3739,Z3739⟩⟩,⟨⟨Z557,Z4989,Z557,Z557⟩,⟨Z1584,(R (R Z5505 u117 117) u127 127),Z1584,Z1584⟩,⟨(R u84 Z2705 84),Z6098,(R u84 Z2705 84),(R u84 Z2705 84)⟩,⟨Z4103,(R Z7305 u80 80),Z4103,Z4103⟩⟩,⟨⟨(R Z754 u80 80),(R Z5221 u127 127),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R Z1919 u103 103),(R Z5591 u100 100),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u121 Z2964 121),(R Z6298 u80 80),(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R (R Z4408 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4798 u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1077,Z5342,Z1077,Z1077⟩,⟨Z2262,(R Z5713 u117 117),Z2262,Z2262⟩,⟨Z3491,Z6594,Z3491,Z3491⟩⟩,⟨⟨(R u65 Z431 65),Z4926,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1365 u28 28),(R Z5423 u93 93),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z5970 u80 80),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3803,Z6923,Z3803,Z3803⟩⟩,⟨⟨Z609,Z5010,Z609,Z609⟩,⟨(R u99 (R u65 Z1689 65) 99),(R (R Z5524 u93 93) u100 100),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨Z2825,Z6138,Z2825,Z2825⟩,⟨Z4232,Z7553,Z4232,Z4232⟩⟩,⟨⟨(R u1 Z827 1),Z5241,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u104 Z1962 104),(R Z5613 u117 117),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨Z3071,(R Z6348 u80 80),Z3071,Z3071⟩,(R Z4456 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4684,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z897,Z5270,Z897,Z897⟩,⟨(R u121 Z2115 121),Z5645,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3319,(R Z6408 u88 88),Z3319,Z3319⟩⟩,⟨⟨Z294,Z4831,Z294,Z294⟩,⟨(R u7 Z1139 7),Z5365,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u126 Z2377 126),(R Z5783 u117 117),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3579,Z6690,Z3579,Z3579⟩⟩,⟨⟨Z483,Z4953,Z483,Z483⟩,⟨(R u92 Z1439 92),(R Z5444 u100 100),(R u92 Z1439 92),(R u92 Z1439 92)⟩,⟨Z2644,Z6022,Z2644,Z2644⟩,⟨Z3860,Z7062,Z3860,Z3860⟩⟩,⟨⟨(R u30 Z664 30),(R Z5046 u127 127),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨Z1757,(R Z5559 u93 93),Z1757,Z1757⟩,⟨Z2878,Z6200,Z2878,Z2878⟩,⟨Z4292,Z7783,Z4292,Z4292⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4739 u100 100),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z943,(R Z5311 u127 127),Z943,Z943⟩,⟨Z2173,(R Z5667 u100 100),Z2173,Z2173⟩,⟨Z3357,Z6460,Z3357,Z3357⟩⟩,⟨⟨(R u71 Z320 71),Z4853,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1197,Z5392,Z1197,Z1197⟩,⟨Z2425,(R Z5848 u117 117),Z2425,Z2425⟩,⟨Z3675,Z6760,Z3675,Z3675⟩⟩,⟨⟨(R Z519 u43 43),(R (R Z4975 u93 93) u117 117),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u62 (R u30 Z1518 30) 62),Z5488,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2672,Z6054,Z2672,Z2672⟩,⟨(R Z4004 u100 100),(R Z7194 u80 80),(R Z4004 u100 100),(R Z4004 u100 100)⟩⟩,⟨⟨(R u7 Z716 7),Z5200,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1844 u40 40),(R Z5578 u93 93),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u121 Z2951 121),(R Z6252 u88 88),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4372 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4782,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1032,(R Z5329 u93 93),Z1032,Z1032⟩,⟨(R u107 (R u99 Z2235 99) 107),(R Z5693 u100 100),(R u107 (R u99 Z2235 99) 107),(R u107 (R u99 Z2235 99) 107)⟩,⟨Z3428,(R Z6522 u88 88),Z3428,Z3428⟩⟩,⟨⟨Z387,(R Z4893 u127 127),Z387,Z387⟩,⟨Z1288,Z5410,Z1288,Z1288⟩,⟨(R u57 Z2509 57),(R Z5868 u127 127),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3759,Z6887,Z3759,Z3759⟩⟩,⟨⟨(R Z572 u28 28),(R Z4995 u100 100),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z5510 u93 93),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2735,(R Z6110 u80 80),Z2735,Z2735⟩,⟨Z4116,(R Z7453 u80 80),Z4116,Z4116⟩⟩,⟨⟨Z774,(R Z5225 u93 93),Z774,Z774⟩,⟨Z1924,(R Z5595 u100 100),Z1924,Z1924⟩,⟨(R u126 (R u121 Z2998 121) 126),(R (R Z6308 u80 80) u88 88),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,(R (R Z4419 u93 93) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4803,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1082,Z5347,Z1082,Z1082⟩,⟨(R u107 Z2272 107),Z5740,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3503,Z6608,Z3503,Z3503⟩⟩,⟨⟨Z453,Z4935,Z453,Z453⟩,⟨(R u92 Z1375 92),(R (R Z5427 u93 93) u117 117),(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨Z2589,Z5978,Z2589,Z2589⟩,⟨Z3818,(R Z6937 u80 80),Z3818,Z3818⟩⟩,⟨⟨Z621,Z5018,Z621,Z621⟩,⟨(R u99 (R u65 Z1698 65) 99),(R (R (R Z5528 u93 93) u100 100) u117 117),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨Z2829,Z6158,Z2829,Z2829⟩,⟨Z4243,Z7608,Z4243,Z4243⟩⟩,⟨⟨(R u65 Z847 65),Z5245,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1969,Z5625,Z1969,Z1969⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z6356,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩,(R Z4468 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4495 u100 100),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z856 65),(R Z5251 u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u104 Z2070 104),Z5632,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R u126 Z3198 126),Z6370,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z267,(R Z4816 u93 93),Z267,Z267⟩,⟨Z1112,(R Z5352 u100 100),Z1112,Z1112⟩,⟨(R Z2294 u100 100),(R Z5764 u117 117),(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨Z3522,Z6622,Z3522,Z3522⟩⟩,⟨⟨Z467,Z4941,Z467,Z467⟩,⟨(R u92 (R u84 Z1425 84) 92),Z5432,(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,⟨Z2610,(R Z5988 u88 88),Z2610,Z2610⟩,⟨Z3827,(R Z6990 u88 88),Z3827,Z3827⟩⟩,⟨⟨Z647,Z5033,Z647,Z647⟩,⟨Z1723,(R Z5537 u93 93),Z1723,Z1723⟩,⟨Z2836,Z6168,Z2836,Z2836⟩,⟨Z4256,Z7663,Z4256,Z4256⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4703,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z904 84),Z5290,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5650,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3326,Z6428,Z3326,Z3326⟩⟩,⟨⟨(R u7 Z302 7),(R Z4838 u100 100),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u7 Z1148 7),Z5370,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u126 Z2388 126),(R Z5788 u127 127),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3620,Z6700,Z3620,Z3620⟩⟩,⟨⟨Z488,(R Z4962 u117 117),Z488,Z488⟩,⟨(R u30 Z1455 30),(R Z5451 u100 100),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R u99 Z2651 99),Z6032,(R u99 Z2651 99),(R u99 Z2651 99)⟩,⟨Z3866,(R Z7076 u80 80),Z3866,Z3866⟩⟩,⟨⟨Z696,(R Z5051 u117 117),Z696,Z696⟩,⟨(R Z1762 u100 100),(R (R Z5565 u93 93) u127 127),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u104 Z2910 104),Z6222,(R u104 Z2910 104),(R u104 Z2910 104)⟩,⟨Z4304,Z7804,Z4304,Z4304⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4747 u117 117),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z969 u67 67),Z5317,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z2186,(R Z5680 u100 100),Z2186,Z2186⟩,⟨Z3376,Z6484,Z3376,Z3376⟩⟩,⟨⟨(R (R u71 (R Z333 u67 67) 71) u103 103),(R Z4864 u117 117),(R (R u71 (R Z333 u67 67) 71) u103 103),(R (R u71 (R Z333 u67 67) 71) u103 103)⟩,⟨Z1206,Z5397,Z1206,Z1206⟩,⟨(R (R Z2451 u103 103) u127 127),Z5855,(R (R Z2451 u103 103) u127 127),(R (R Z2451 u103 103) u127 127)⟩,⟨Z3712,(R Z6791 u80 80),Z3712,Z3712⟩⟩,⟨⟨(R Z540 u67 67),Z4980,(R Z540 u67 67),(R Z540 u67 67)⟩,⟨Z1555,(R Z5495 u117 117),Z1555,Z1555⟩,⟨Z2683,Z6070,Z2683,Z2683⟩,⟨(R Z4065 u93 93),Z7263,(R Z4065 u93 93),(R Z4065 u93 93)⟩⟩,⟨⟨(R u7 Z725 7),Z5205,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1885,(R (R (R Z5583 u93 93) u117 117) u127 127),Z1885,Z1885⟩,⟨(R u121 Z2957 121),Z6280,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4392 u93 93)⟩⟩,⟨⟨⟨Z163,Z4789,Z163,Z163⟩,⟨Z1049,(R Z5335 u93 93),Z1049,Z1049⟩,⟨Z2255,(R Z5699 u100 100),Z2255,Z2255⟩,⟨Z3458,(R Z6532 u88 88),Z3458,Z3458⟩⟩,⟨⟨(R u65 Z418 65),Z4901,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1322,Z5415,Z1322,Z1322⟩,⟨(R u121 Z2542 121),Z5956,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3775,Z6893,Z3775,Z3775⟩⟩,⟨⟨(R u92 Z586 92),(R Z5000 u100 100),(R u92 Z586 92),(R u92 Z586 92)⟩,⟨(R u30 Z1609 30),(R Z5516 u93 93),(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨(R u126 Z2809 126),Z6120,(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z4204,(R Z7484 u80 80),Z4204,Z4204⟩⟩,⟨⟨Z780,(R (R Z5231 u93 93) u117 117),Z780,Z780⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),Z5601,(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨(R u57 Z3031 57),(R Z6334 u80 80),(R u57 Z3031 57),(R u57 Z3031 57)⟩,Z4432⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4584,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z885 u20 20),(R Z5255 u100 100),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u104 (R (R Z2077 u100 100) u103 103) 104),Z5638,(R u104 (R (R Z2077 u100 100) u103 103) 104),(R u104 (R (R Z2077 u100 100) u103 103) 104)⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),Z6392,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨Z287,(R Z4823 u93 93),Z287,Z287⟩,⟨(R (R Z1126 u88 88) u94 94),(R Z5357 u100 100),(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5773 u127 127),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3547,Z6660,Z3547,Z3547⟩⟩,⟨⟨Z473,Z4946,Z473,Z473⟩,⟨(R u92 (R u84 Z1431 84) 92),Z5437,(R u92 (R u84 Z1431 84) 92),(R u92 (R u84 Z1431 84) 92)⟩,⟨Z2620,Z6000,Z2620,Z2620⟩,⟨Z3831,Z7023,Z3831,Z3831⟩⟩,⟨⟨Z652,Z5037,Z652,Z652⟩,⟨Z1729,(R (R Z5541 u93 93) u127 127),Z1729,Z1729⟩,⟨Z2850,Z6178,Z2850,Z2850⟩,⟨(R Z4267 u100 100),(R Z7701 u88 88),(R Z4267 u100 100),(R Z4267 u100 100)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z4724,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z909,(R Z5303 u117 117),Z909,Z909⟩,⟨Z2145,(R (R Z5659 u100 100) u117 117),Z2145,Z2145⟩,⟨Z3337,Z6440,Z3337,Z3337⟩⟩,⟨⟨(R u7 Z308 7),(R Z4843 u100 100),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u71 Z1171 71),Z5376,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u126 Z2394 126),Z5829,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3658,Z6708,Z3658,Z3658⟩⟩,⟨⟨Z492,(R (R Z4967 u93 93) u100 100),Z492,Z492⟩,⟨(R u62 (R u30 Z1504 30) 62),(R Z5463 u127 127),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨(R u99 Z2659 99),Z6040,(R u99 Z2659 99),(R u99 Z2659 99)⟩,⟨Z3881,Z7141,Z3881,Z3881⟩⟩,⟨⟨(R Z703 u94 94),(R Z5055 u127 127),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R (R (R u99 (R Z1814 u67 67) 99) u100 100) u103 103),(R Z5570 u93 93),(R (R (R u99 (R Z1814 u67 67) 99) u100 100) u103 103),(R (R (R u99 (R Z1814 u67 67) 99) u100 100) u103 103)⟩,⟨(R u57 Z2940 57),Z6230,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R Z4316 u93 93),Z7838,(R Z4316 u93 93),(R Z4316 u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4768,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u92 (R u84 Z1005 84) 92),Z5322,(R u92 (R u84 Z1005 84) 92),(R u92 (R u84 Z1005 84) 92)⟩,⟨(R u107 Z2219 107),(R Z5684 u100 100),(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨Z3386,(R Z6498 u88 88),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z337 7),Z4881,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u57 Z1248 57),Z5403,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2477 u46 46) u64 64),(R (R Z5859 u117 117) u127 127),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3735,Z6852,Z3735,Z3735⟩⟩,⟨⟨Z551,Z4985,Z551,Z551⟩,⟨Z1566,Z5500,Z1566,Z1566⟩,⟨(R u84 Z2699 84),Z6090,(R u84 Z2699 84),(R u84 Z2699 84)⟩,⟨Z4072,(R Z7298 u80 80),Z4072,Z4072⟩⟩,⟨⟨(R u71 Z748 71),Z5209,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1895,(R Z5587 u100 100),Z1895,Z1895⟩,⟨(R u121 Z2961 121),Z6292,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4403 u93 93)⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z4795 u117 117),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R Z5339 u93 93) u127 127),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z2259,(R Z5705 u100 100),Z2259,Z2259⟩,⟨Z3472,Z6586,Z3472,Z3472⟩⟩,⟨⟨(R u65 Z427 65),(R Z4923 u93 93),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1358,(R (R Z5419 u93 93) u100 100),Z1358,Z1358⟩,⟨Z2560,Z5964,Z2560,Z2560⟩,⟨Z3782,Z6899,Z3782,Z3782⟩⟩,⟨⟨(R Z594 u80 80),Z5006,(R Z594 u80 80),(R Z594 u80 80)⟩,⟨(R (R (R (R Z1656 u80 80) u88 88) u94 94) u128 128),(R (R Z5520 u93 93) u127 127),(R (R (R (R Z1656 u80 80) u88 88) u94 94) u128 128),(R (R (R (R Z1656 u80 80) u88 88) u94 94) u128 128)⟩,⟨(R u126 Z2816 126),(R Z6128 u88 88),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z4221,Z7537,Z4221,Z4221⟩⟩,⟨⟨(R u1 Z814 1),(R Z5235 u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1957,(R Z5607 u127 127),Z1957,Z1957⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z6342 u80 80),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩,Z4448⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4648 u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z891 84),Z5263,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z2083,(R Z5642 u127 127),Z2083,Z2083⟩,⟨(R (R Z3234 u61 61) u64 64),Z6400,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z291,Z4827,Z291,Z291⟩,⟨(R u7 Z1132 7),(R Z5361 u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2342,(R Z5779 u117 117),Z2342,Z2342⟩,⟨Z3564,Z6668,Z3564,Z3564⟩⟩,⟨⟨Z480,Z4950,Z480,Z480⟩,⟨(R u92 (R u84 Z1435 84) 92),Z5441,(R u92 (R u84 Z1435 84) 92),(R u92 (R u84 Z1435 84) 92)⟩,⟨Z2640,Z6016,Z2640,Z2640⟩,⟨Z3854,Z7051,Z3854,Z3854⟩⟩,⟨⟨Z657,(R Z5043 u117 117),Z657,Z657⟩,⟨Z1746,(R Z5548 u93 93),Z1746,Z1746⟩,⟨(R (R Z2874 u103 103) u117 117),Z6188,(R (R Z2874 u103 103) u117 117),(R (R Z2874 u103 103) u117 117)⟩,⟨Z4284,Z7772,Z4284,Z4284⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4736,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z938 u20 20),(R Z5308 u117 117),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5664 u100 100),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3352,(R Z6450 u88 88),Z3352,Z3352⟩⟩,⟨⟨(R u7 Z316 7),(R Z4847 u100 100),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1177 u88 88),Z5380,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2411,(R Z5836 u127 127),Z2411,Z2411⟩,⟨Z3671,Z6742,Z3671,Z3671⟩⟩,⟨⟨(R Z516 u43 43),(R Z4972 u93 93),(R Z516 u43 43),(R Z516 u43 43)⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z5472 u127 127),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨Z2668,Z6048,Z2668,Z2668⟩,⟨Z3885,Z7159,Z3885,Z3885⟩⟩,⟨⟨(R u7 Z710 7),(R Z5196 u100 100),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1838,(R Z5575 u93 93),Z1838,Z1838⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6240,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R Z4368 u127 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4774,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u92 (R u84 Z1016 84) 92),(R Z5326 u127 127),(R u92 (R u84 Z1016 84) 92),(R u92 (R u84 Z1016 84) 92)⟩,⟨(R u107 (R u99 Z2224 99) 107),(R Z5690 u100 100),(R u107 (R u99 Z2224 99) 107),(R u107 (R u99 Z2224 99) 107)⟩,⟨Z3424,(R Z6512 u88 88),Z3424,Z3424⟩⟩,⟨⟨(R u71 Z361 71),(R Z4890 u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 Z1276 121),(R Z5407 u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u104 Z2491 104),(R Z5864 u117 117),(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3754,Z6884,Z3754,Z3754⟩⟩,⟨⟨Z559,(R Z4990 u127 127),Z559,Z559⟩,⟨(R Z1600 u93 93),(R Z5507 u127 127),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u84 Z2707 84),Z6100,(R u84 Z2707 84),(R u84 Z2707 84)⟩,⟨Z4104,(R Z7351 u88 88),Z4104,Z4104⟩⟩,⟨⟨Z770,(R Z5222 u93 93),Z770,Z770⟩,⟨(R (R Z1920 u103 103) u117 117),(R Z5592 u100 100),(R (R Z1920 u103 103) u117 117),(R (R Z1920 u103 103) u117 117)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6300 u80 80),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4412 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4799 u93 93),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u30 Z1078 30),Z5344,(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R Z2264 u43 43),Z5715,(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3498,Z6596,Z3498,Z3498⟩⟩,⟨⟨Z436,Z4927,Z436,Z436⟩,⟨(R u92 Z1370 92),(R Z5424 u93 93),(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z5972 u80 80),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3805,Z6926,Z3805,Z3805⟩⟩,⟨⟨Z615,Z5014,Z615,Z615⟩,⟨(R u65 Z1692 65),(R (R Z5525 u93 93) u100 100),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2826,Z6148,Z2826,Z2826⟩,⟨Z4235,Z7597,Z4235,Z4235⟩⟩,⟨⟨(R u65 Z840 65),Z5242,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u104 Z1963 104),Z5614,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R (R Z3092 u58 58) u64 64),Z6350,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩,Z4464⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4691 u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z899,Z5271,Z899,Z899⟩,⟨(R u121 Z2117 121),(R Z5646 u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3320,Z6414,Z3320,Z3320⟩⟩,⟨⟨Z295,Z4832,Z295,Z295⟩,⟨(R u7 Z1141 7),Z5366,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u126 Z2380 126),(R Z5784 u117 117),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3591,Z6692,Z3591,Z3591⟩⟩,⟨⟨Z484,(R Z4954 u100 100),Z484,Z484⟩,⟨(R u92 (R u84 Z1440 84) 92),(R Z5446 u100 100),(R u92 (R u84 Z1440 84) 92),(R u92 (R u84 Z1440 84) 92)⟩,⟨(R u99 Z2645 99),Z6024,(R u99 Z2645 99),(R u99 Z2645 99)⟩,⟨Z3861,Z7064,Z3861,Z3861⟩⟩,⟨⟨(R u30 Z669 30),(R Z5047 u117 117),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨Z1758,(R Z5560 u93 93),Z1758,Z1758⟩,⟨Z2885,Z6202,Z2885,Z2885⟩,⟨Z4295,Z7785,Z4295,Z4295⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4741,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z947 84),(R Z5313 u93 93),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z2177,(R (R Z5668 u100 100) u117 117),Z2177,Z2177⟩,⟨Z3359,Z6472,Z3359,Z3359⟩⟩,⟨⟨(R u71 Z321 71),Z4857,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1198,(R Z5393 u117 117),Z1198,Z1198⟩,⟨(R Z2426 u43 43),Z5850,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3677,Z6762,Z3677,Z3677⟩⟩,⟨⟨(R u107 Z526 107),(R Z4976 u93 93),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z5490 u117 117),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨Z2674,Z6056,Z2674,Z2674⟩,⟨Z4024,(R Z7198 u80 80),Z4024,Z4024⟩⟩,⟨⟨(R u7 Z719 7),Z5201,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1871,(R Z5579 u93 93),Z1871,Z1871⟩,⟨(R u121 Z2952 121),Z6260,(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R (R Z4376 u93 93) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4784,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1038,(R Z5330 u93 93),Z1038,Z1038⟩,⟨(R u107 Z2238 107),(R (R Z5694 u100 100) u117 117),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3439,(R Z6524 u88 88),Z3439,Z3439⟩⟩,⟨⟨(R u1 Z389 1),Z4895,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u30 Z1293 30),(R Z5411 u127 127),(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨(R u57 Z2512 57),(R Z5869 u117 117),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3760,Z6888,Z3760,Z3760⟩⟩,⟨⟨Z574,(R Z4996 u100 100),Z574,Z574⟩,⟨(R Z1604 u127 127),(R Z5511 u93 93),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6112 u80 80),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z4191,(R Z7457 u80 80),Z4191,Z4191⟩⟩,⟨⟨Z775,(R Z5227 u93 93),Z775,Z775⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),(R Z5596 u100 100),(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨(R u57 Z3019 57),(R Z6316 u80 80),(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R (R Z4420 u93 93) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4807,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u30 Z1087 30),(R Z5348 u117 117),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R u107 Z2274 107),Z5741,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3505,Z6614,Z3505,Z3505⟩⟩,⟨⟨Z456,Z4937,Z456,Z456⟩,⟨Z1384,(R Z5428 u93 93),Z1384,Z1384⟩,⟨Z2590,Z5980,Z2590,Z2590⟩,⟨Z3821,(R Z6940 u80 80),Z3821,Z3821⟩⟩,⟨⟨Z623,Z5019,Z623,Z623⟩,⟨(R u99 (R u65 Z1700 65) 99),(R (R Z5529 u93 93) u100 100),(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨Z2830,Z6160,Z2830,Z2830⟩,⟨Z4244,Z7656,Z4244,Z4244⟩⟩,⟨⟨(R u65 Z849 65),(R Z5246 u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1975,Z5626,Z1975,Z1975⟩,⟨(R u92 Z3117 92),(R Z6358 u88 88),(R u92 Z3117 92),(R u92 Z3117 92)⟩,(R Z4476 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4504 u100 100),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z859,(R Z5252 u100 100),Z859,Z859⟩,⟨(R u104 Z2071 104),Z5633,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u126 Z3204 126),Z6380,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z268,(R Z4818 u93 93),Z268,Z268⟩,⟨Z1121,(R Z5353 u100 100),Z1121,Z1121⟩,⟨Z2310,(R Z5770 u117 117),Z2310,Z2310⟩,⟨Z3524,Z6626,Z3524,Z3524⟩⟩,⟨⟨Z469,Z4942,Z469,Z469⟩,⟨(R u92 Z1426 92),Z5433,(R u92 Z1426 92),(R u92 Z1426 92)⟩,⟨Z2611,Z5994,Z2611,Z2611⟩,⟨Z3828,Z7001,Z3828,Z3828⟩⟩,⟨⟨(R Z649 u93 93),Z5034,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1724,(R (R Z5538 u93 93) u117 117),Z1724,Z1724⟩,⟨Z2837,Z6172,Z2837,Z2837⟩,⟨(R Z4259 u93 93),Z7674,(R Z4259 u93 93),(R Z4259 u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4707 u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z905 84),Z5296,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u121 Z2128 121),(R Z5651 u127 127),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3328,Z6434,Z3328,Z3328⟩⟩,⟨⟨(R u7 Z303 7),(R Z4839 u100 100),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u7 Z1149 7),Z5371,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u126 Z2390 126),(R Z5824 u117 117),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3633,Z6702,Z3633,Z3633⟩⟩,⟨⟨Z489,Z4963,Z489,Z489⟩,⟨Z1461,(R Z5452 u100 100),Z1461,Z1461⟩,⟨(R u99 Z2655 99),Z6034,(R u99 Z2655 99),(R u99 Z2655 99)⟩,⟨Z3868,(R Z7078 u80 80),Z3868,Z3868⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R Z5052 u117 117),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨Z1763,(R Z5566 u93 93),Z1763,Z1763⟩,⟨(R u104 Z2916 104),Z6224,(R u104 Z2916 104),(R u104 Z2916 104)⟩,⟨Z4307,Z7813,Z4307,Z4307⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4748,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u92 (R u84 Z998 84) 92),Z5319,(R u92 (R u84 Z998 84) 92),(R u92 (R u84 Z998 84) 92)⟩,⟨Z2187,(R Z5681 u100 100),Z2187,Z2187⟩,⟨Z3382,Z6486,Z3382,Z3382⟩⟩,⟨⟨Z334,Z4865,Z334,Z334⟩,⟨(R Z1207 u20 20),Z5398,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2454,(R Z5856 u127 127),Z2454,Z2454⟩,⟨Z3713,(R Z6818 u88 88),Z3713,Z3713⟩⟩,⟨⟨Z546,Z4981,Z546,Z546⟩,⟨Z1557,Z5496,Z1557,Z1557⟩,⟨Z2693,Z6080,Z2693,Z2693⟩,⟨(R Z4067 u93 93),Z7281,(R Z4067 u93 93),(R Z4067 u93 93)⟩⟩,⟨⟨(R u71 Z742 71),Z5206,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1888,(R Z5584 u93 93),Z1888,Z1888⟩,⟨(R u121 Z2958 121),Z6284,(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4396 u93 93)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4792,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z1070 u93 93),(R (R Z5336 u93 93) u117 117),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z2256,(R Z5700 u100 100),Z2256,Z2256⟩,⟨Z3469,Z6570,Z3469,Z3469⟩⟩,⟨⟨(R u65 Z421 65),(R Z4903 u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u92 Z1328 92),(R Z5416 u127 127),(R u92 Z1328 92),(R u92 Z1328 92)⟩,⟨(R u121 Z2547 121),Z5958,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3776,Z6895,Z3776,Z3776⟩⟩,⟨⟨Z587,(R (R Z5001 u100 100) u127 127),Z587,Z587⟩,⟨Z1614,(R (R Z5517 u93 93) u117 117),Z1614,Z1614⟩,⟨(R u126 Z2812 126),Z6122,(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨(R Z4207 u100 100),(R Z7486 u80 80),(R Z4207 u100 100),(R Z4207 u100 100)⟩⟩,⟨⟨Z782,(R Z5232 u93 93),Z782,Z782⟩,⟨(R u104 Z1951 104),Z5602,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u57 Z3033 57),(R Z6336 u80 80),(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4437⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4631,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z886 u20 20),(R Z5256 u100 100),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨(R u104 (R (R Z2078 u100 100) u103 103) 104),(R Z5639 u117 117),(R u104 (R (R Z2078 u100 100) u103 103) 104),(R u104 (R (R Z2078 u100 100) u103 103) 104)⟩,⟨Z3231,Z6394,Z3231,Z3231⟩⟩,⟨⟨Z288,(R Z4824 u93 93),Z288,Z288⟩,⟨(R Z1127 u94 94),(R Z5358 u100 100),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R (R Z2319 u46 46) u61 61),Z5776,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3548,Z6662,Z3548,Z3548⟩⟩,⟨⟨Z476,Z4947,Z476,Z476⟩,⟨(R u92 Z1432 92),Z5438,(R u92 Z1432 92),(R u92 Z1432 92)⟩,⟨Z2626,Z6006,Z2626,Z2626⟩,⟨Z3833,Z7025,Z3833,Z3833⟩⟩,⟨⟨Z653,(R Z5038 u117 117),Z653,Z653⟩,⟨Z1737,(R Z5544 u93 93),Z1737,Z1737⟩,⟨Z2858,Z6180,Z2858,Z2858⟩,⟨(R Z4268 u100 100),(R Z7704 u88 88),(R Z4268 u100 100),(R Z4268 u100 100)⟩⟩⟩,⟨⟨⟨Z35,(R Z4732 u127 127),Z35,Z35⟩,⟨Z910,Z5304,Z910,Z910⟩,⟨Z2151,(R Z5660 u100 100),Z2151,Z2151⟩,⟨Z3339,Z6444,Z3339,Z3339⟩⟩,⟨⟨(R u7 Z313 7),(R Z4844 u100 100),(R u7 Z313 7),(R u7 Z313 7)⟩,⟨(R u71 Z1172 71),Z5377,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2401,(R Z5831 u127 127),Z2401,Z2401⟩,⟨Z3663,Z6710,Z3663,Z3663⟩⟩,⟨⟨Z493,(R Z4968 u93 93),Z493,Z493⟩,⟨(R u62 (R u30 Z1507 30) 62),Z5468,(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨Z2661,(R Z6042 u80 80),Z2661,Z2661⟩,⟨Z3882,Z7143,Z3882,Z3882⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),Z5193,(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨Z1832,(R Z5572 u93 93),Z1832,Z1832⟩,⟨(R u57 Z2945 57),Z6232,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z4319,Z7839,Z4319,Z4319⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4770 u93 93),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u92 (R u84 Z1010 84) 92),(R Z5323 u117 117),(R u92 (R u84 Z1010 84) 92),(R u92 (R u84 Z1010 84) 92)⟩,⟨(R u107 (R u99 Z2220 99) 107),(R Z5687 u100 100),(R u107 (R u99 Z2220 99) 107),(R u107 (R u99 Z2220 99) 107)⟩,⟨Z3388,(R Z6500 u88 88),Z3388,Z3388⟩⟩,⟨⟨(R u7 Z339 7),(R Z4882 u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1265 121),(R Z5404 u117 117),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),Z5860,(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,⟨Z3737,Z6859,Z3737,Z3737⟩⟩,⟨⟨Z553,(R Z4987 u117 117),Z553,Z553⟩,⟨Z1574,(R Z5502 u127 127),Z1574,Z1574⟩,⟨(R u84 Z2701 84),Z6092,(R u84 Z2701 84),(R u84 Z2701 84)⟩,⟨(R Z4076 u100 100),(R Z7301 u80 80),(R Z4076 u100 100),(R Z4076 u100 100)⟩⟩,⟨⟨(R u71 Z749 71),(R Z5210 u100 100),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1897,(R Z5588 u100 100),Z1897,Z1897⟩,⟨(R u121 Z2962 121),(R Z6294 u80 80),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R Z4405 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4796,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5340 u100 100),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z2260,(R (R Z5706 u100 100) u127 127),Z2260,Z2260⟩,⟨Z3488,Z6588,Z3488,Z3488⟩⟩,⟨⟨(R u65 Z428 65),Z4924,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1363 u28 28),(R Z5420 u93 93),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2570,Z5966,Z2570,Z2570⟩,⟨Z3789,Z6900,Z3789,Z3789⟩⟩,⟨⟨Z599,Z5007,Z599,Z599⟩,⟨Z1659,(R (R Z5521 u93 93) u100 100),Z1659,Z1659⟩,⟨(R u126 Z2818 126),Z6134,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z4224,Z7538,Z4224,Z4224⟩⟩,⟨⟨(R u1 Z817 1),Z5236,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1960,Z5610,Z1960,Z1960⟩,⟨(R u121 Z3059 121),(R Z6344 u80 80),(R u121 Z3059 121),(R u121 Z3059 121)⟩,Z4451⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4655,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z892 84),Z5265,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u57 Z2089 57),(R Z5643 u117 117),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3317,Z6404,Z3317,Z3317⟩⟩,⟨⟨Z292,Z4828,Z292,Z292⟩,⟨(R u7 Z1135 7),(R (R Z5362 u100 100) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2344,Z5780,Z2344,Z2344⟩,⟨Z3570,Z6670,Z3570,Z3570⟩⟩,⟨⟨Z481,(R Z4951 u127 127),Z481,Z481⟩,⟨(R u92 (R u84 Z1437 84) 92),(R Z5442 u127 127),(R u92 (R u84 Z1437 84) 92),(R u92 (R u84 Z1437 84) 92)⟩,⟨(R u99 Z2642 99),Z6018,(R u99 Z2642 99),(R u99 Z2642 99)⟩,⟨Z3858,Z7056,Z3858,Z3858⟩⟩,⟨⟨(R u30 Z658 30),Z5044,(R u30 Z658 30),(R u30 Z658 30)⟩,⟨Z1755,(R Z5549 u93 93),Z1755,Z1755⟩,⟨(R (R (R Z2875 u103 103) u117 117) u127 127),(R Z6190 u88 88),(R (R (R Z2875 u103 103) u117 117) u127 127),(R (R (R Z2875 u103 103) u117 117) u127 127)⟩,⟨Z4288,Z7774,Z4288,Z4288⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4737 u93 93),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z940 u20 20),(R (R Z5309 u117 117) u127 127),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5665 u100 100),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3353,(R Z6452 u88 88),Z3353,Z3353⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4848 u100 100) u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1184,(R Z5381 u127 127),Z1184,Z1184⟩,⟨Z2415,Z5841,Z2415,Z2415⟩,⟨Z3672,Z6744,Z3672,Z3672⟩⟩,⟨⟨(R Z517 u43 43),(R Z4973 u93 93),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R u62 (R u30 Z1515 30) 62),Z5483,(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨Z2669,Z6050,Z2669,Z2669⟩,⟨Z3988,Z7161,Z3988,Z3988⟩⟩,⟨⟨(R u7 Z713 7),Z5197,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1839 u35 35) u40 40),(R (R Z5576 u93 93) u127 127),(R (R Z1839 u35 35) u40 40),(R (R Z1839 u35 35) u40 40)⟩,⟨(R u121 Z2949 121),Z6244,(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4369 u93 93)⟩⟩,⟨⟨⟨Z87,Z4777,Z87,Z87⟩,⟨(R (R u84 Z1019 84) u88 88),(R Z5327 u93 93),(R (R u84 Z1019 84) u88 88),(R (R u84 Z1019 84) u88 88)⟩,⟨(R u107 (R u99 Z2230 99) 107),(R Z5691 u100 100),(R u107 (R u99 Z2230 99) 107),(R u107 (R u99 Z2230 99) 107)⟩,⟨Z3425,(R Z6518 u88 88),Z3425,Z3425⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z4891,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u121 Z1277 121),(R Z5408 u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2503 u80 80) u128 128),(R (R Z5865 u117 117) u127 127),(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨Z3756,Z6885,Z3756,Z3756⟩⟩,⟨⟨Z561,(R Z4991 u100 100),Z561,Z561⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z5508 u127 127),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R u84 Z2710 84),Z6102,(R u84 Z2710 84),(R u84 Z2710 84)⟩,⟨(R Z4105 u117 117),Z7373,(R Z4105 u117 117),(R Z4105 u117 117)⟩⟩,⟨⟨Z771,(R (R Z5223 u93 93) u100 100),Z771,Z771⟩,⟨(R (R Z1921 u103 103) u117 117),(R Z5593 u100 100),(R (R Z1921 u103 103) u117 117),(R (R Z1921 u103 103) u117 117)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6304 u80 80),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R Z4415 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4800,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1079,Z5345,Z1079,Z1079⟩,⟨(R u107 Z2269 107),(R Z5728 u117 117),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3500,Z6600,Z3500,Z3500⟩⟩,⟨⟨Z440,Z4929,Z440,Z440⟩,⟨(R u92 Z1372 92),(R Z5425 u93 93),(R u92 Z1372 92),(R u92 Z1372 92)⟩,⟨(R (R Z2585 u54 54) u58 58),Z5974,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3806,Z6928,Z3806,Z3806⟩⟩,⟨⟨Z618,Z5015,Z618,Z618⟩,⟨(R u65 Z1694 65),(R (R Z5526 u93 93) u100 100),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2827,Z6154,Z2827,Z2827⟩,⟨Z4236,Z7601,Z4236,Z4236⟩⟩,⟨⟨(R u65 Z843 65),(R Z5243 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u104 Z1966 104),Z5615,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6352,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,(R Z4465 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4693 u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z901 84),Z5274,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u121 Z2119 121),(R Z5647 u117 117),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3322,Z6416,Z3322,Z3322⟩⟩,⟨⟨Z296,(R Z4834 u117 117),Z296,Z296⟩,⟨(R u7 Z1143 7),Z5367,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u126 Z2382 126),(R (R Z5785 u117 117) u127 127),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3609,Z6694,Z3609,Z3609⟩⟩,⟨⟨Z485,Z4956,Z485,Z485⟩,⟨(R u92 Z1443 92),(R Z5447 u100 100),(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨Z2646,Z6026,Z2646,Z2646⟩,⟨Z3862,(R Z7070 u80 80),Z3862,Z3862⟩⟩,⟨⟨(R Z674 u46 46),Z5048,(R Z674 u46 46),(R Z674 u46 46)⟩,⟨(R Z1759 u100 100),(R (R Z5562 u93 93) u117 117),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R (R (R Z2899 u40 40) u54 54) u64 64),Z6212,(R (R (R Z2899 u40 40) u54 54) u64 64),(R (R (R Z2899 u40 40) u54 54) u64 64)⟩,⟨(R Z4299 u117 117),Z7792,(R Z4299 u117 117),(R Z4299 u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4744,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z948 84),Z5314,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z2180,(R Z5669 u100 100),Z2180,Z2180⟩,⟨Z3372,Z6478,Z3372,Z3372⟩⟩,⟨⟨(R u71 Z324 71),Z4861,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1203 u20 20),Z5394,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z2427 u43 43),(R Z5852 u127 127),(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3707,Z6777,Z3707,Z3707⟩⟩,⟨⟨(R u107 Z529 107),(R Z4977 u93 93),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R u62 (R u30 Z1520 30) 62),Z5492,(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2677,(R Z6058 u88 88),Z2677,Z2677⟩,⟨Z4031,(R Z7200 u80 80),Z4031,Z4031⟩⟩,⟨⟨(R u7 Z720 7),Z5202,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1873,(R (R Z5580 u93 93) u127 127),Z1873,Z1873⟩,⟨(R u121 Z2953 121),Z6262,(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4379 u93 93)⟩⟩,⟨⟨⟨Z141,(R Z4785 u93 93),Z141,Z141⟩,⟨Z1044,(R Z5332 u93 93),Z1044,Z1044⟩,⟨Z2242,(R Z5695 u100 100),Z2242,Z2242⟩,⟨Z3443,(R Z6526 u88 88),Z3443,Z3443⟩⟩,⟨⟨(R u1 Z392 1),Z4896,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u30 Z1305 30),(R Z5412 u117 117),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R u57 Z2518 57),(R (R Z5871 u117 117) u127 127),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3762,Z6889,Z3762,Z3762⟩⟩,⟨⟨(R u92 Z575 92),(R Z4997 u100 100),(R u92 Z575 92),(R u92 Z575 92)⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5513 u93 93),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6114,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z4192,(R Z7459 u80 80),Z4192,Z4192⟩⟩,⟨⟨Z776,(R Z5228 u93 93),Z776,Z776⟩,⟨(R (R Z1946 u40 40) u46 46),(R (R Z5597 u100 100) u127 127),(R (R Z1946 u40 40) u46 46),(R (R Z1946 u40 40) u46 46)⟩,⟨(R u57 Z3020 57),(R Z6318 u80 80),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4421 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4812 u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1088,Z5349,Z1088,Z1088⟩,⟨(R u107 Z2275 107),(R Z5742 u127 127),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3517,Z6616,Z3517,Z3517⟩⟩,⟨⟨Z459,(R Z4938 u93 93),Z459,Z459⟩,⟨Z1393,(R Z5429 u93 93),Z1393,Z1393⟩,⟨Z2602,Z5982,Z2602,Z2602⟩,⟨Z3823,(R Z6942 u80 80),Z3823,Z3823⟩⟩,⟨⟨Z625,(R Z5020 u127 127),Z625,Z625⟩,⟨(R u99 (R u65 Z1701 65) 99),(R (R Z5530 u93 93) u100 100),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨Z2831,Z6162,Z2831,Z2831⟩,⟨Z4248,Z7658,Z4248,Z4248⟩⟩,⟨⟨(R u65 Z851 65),(R Z5247 u100 100),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u7 Z1992 7),(R Z5628 u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z3118 u128 128),(R Z6360 u88 88),(R Z3118 u128 128),(R Z3118 u128 128)⟩,(R Z4483 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4535,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z864,(R Z5253 u100 100),Z864,Z864⟩,⟨(R u104 Z2072 104),(R Z5634 u117 117),(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R u126 Z3205 126),Z6386,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z269,(R Z4820 u93 93),Z269,Z269⟩,⟨(R (R Z1123 u88 88) u94 94),(R Z5355 u100 100),(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨Z2313,Z5771,Z2313,Z2313⟩,⟨Z3545,Z6628,Z3545,Z3545⟩⟩,⟨⟨Z470,Z4944,Z470,Z470⟩,⟨(R u92 (R u84 Z1428 84) 92),Z5435,(R u92 (R u84 Z1428 84) 92),(R u92 (R u84 Z1428 84) 92)⟩,⟨Z2612,Z5996,Z2612,Z2612⟩,⟨Z3829,Z7005,Z3829,Z3829⟩⟩,⟨⟨(R Z650 u93 93),(R Z5035 u127 127),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1726,(R Z5539 u93 93),Z1726,Z1726⟩,⟨Z2839,(R Z6174 u80 80),Z2839,Z2839⟩,⟨(R Z4260 u93 93),Z7676,(R Z4260 u93 93),(R Z4260 u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4709 u117 117),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z906 84),Z5298,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z2136,(R Z5652 u127 127),Z2136,Z2136⟩,⟨Z3333,Z6436,Z3333,Z3333⟩⟩,⟨⟨(R u7 Z304 7),(R Z4841 u100 100),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1167 71),(R Z5372 u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u126 Z2391 126),(R Z5827 u127 127),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3653,Z6704,Z3653,Z3653⟩⟩,⟨⟨Z490,(R Z4965 u127 127),Z490,Z490⟩,⟨Z1464,(R (R Z5453 u100 100) u127 127),Z1464,Z1464⟩,⟨(R u99 Z2656 99),Z6036,(R u99 Z2656 99),(R u99 Z2656 99)⟩,⟨Z3875,(R Z7080 u80 80),Z3875,Z3875⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R (R Z5053 u117 117) u127 127),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨(R Z1764 u100 100),(R (R Z5568 u93 93) u117 117),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R (R Z2926 u88 88) u128 128),Z6226,(R (R Z2926 u88 88) u128 128),(R (R Z2926 u88 88) u128 128)⟩,⟨Z4308,Z7814,Z4308,Z4308⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4749,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1000 84),Z5320,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z2188,(R Z5682 u100 100),Z2188,Z2188⟩,⟨Z3384,Z6488,Z3384,Z3384⟩⟩,⟨⟨(R u7 Z335 7),Z4866,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1235,(R Z5399 u117 117),Z1235,Z1235⟩,⟨Z2461,(R Z5857 u117 117),Z2461,Z2461⟩,⟨Z3729,Z6820,Z3729,Z3729⟩⟩,⟨⟨Z547,Z4983,Z547,Z547⟩,⟨Z1560,(R Z5498 u127 127),Z1560,Z1560⟩,⟨(R u84 Z2696 84),Z6086,(R u84 Z2696 84),(R u84 Z2696 84)⟩,⟨(R Z4068 u93 93),Z7288,(R Z4068 u93 93),(R Z4068 u93 93)⟩⟩,⟨⟨(R u71 Z745 71),(R Z5207 u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1893,(R (R Z5585 u93 93) u127 127),Z1893,Z1893⟩,⟨(R u121 Z2959 121),Z6286,(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4399 u93 93)⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4793,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R Z1072 u117 117),(R Z5337 u93 93),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2257,(R (R Z5702 u100 100) u117 117),Z2257,Z2257⟩,⟨Z3470,Z6572,Z3470,Z3470⟩⟩,⟨⟨(R u65 Z422 65),Z4921,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1339 u94 94),(R Z5417 u127 127),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u121 Z2548 121),Z5960,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3778,Z6897,Z3778,Z3778⟩⟩,⟨⟨(R u92 Z588 92),Z5002,(R u92 Z588 92),(R u92 Z588 92)⟩,⟨(R u30 Z1620 30),(R Z5518 u93 93),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨(R u126 Z2813 126),Z6124,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨(R Z4208 u100 100),Z7531,(R Z4208 u100 100),(R Z4208 u100 100)⟩⟩,⟨⟨Z783,(R Z5233 u93 93),Z783,Z783⟩,⟨(R u104 Z1954 104),(R Z5604 u117 117),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u121 Z3046 121),(R Z6338 u80 80),(R u121 Z3046 121),(R u121 Z3046 121)⟩,Z4445⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4633 u117 117),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z887 u20 20),(R (R Z5257 u100 100) u127 127),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u104 (R (R Z2079 u100 100) u103 103) 104),Z5640,(R u104 (R (R Z2079 u100 100) u103 103) 104),(R u104 (R (R Z2079 u100 100) u103 103) 104)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6396,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z289,(R (R Z4825 u93 93) u127 127),Z289,Z289⟩,⟨(R (R Z1128 u88 88) u94 94),(R (R Z5359 u100 100) u117 117),(R (R Z1128 u88 88) u94 94),(R (R Z1128 u88 88) u94 94)⟩,⟨(R (R Z2320 u46 46) u61 61),Z5777,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3550,Z6664,Z3550,Z3550⟩⟩,⟨⟨Z478,(R Z4948 u117 117),Z478,Z478⟩,⟨(R u92 Z1433 92),(R Z5439 u117 117),(R u92 Z1433 92),(R u92 Z1433 92)⟩,⟨Z2631,Z6008,Z2631,Z2631⟩,⟨Z3835,Z7047,Z3835,Z3835⟩⟩,⟨⟨Z654,Z5040,Z654,Z654⟩,⟨Z1743,(R Z5545 u93 93),Z1743,Z1743⟩,⟨(R (R (R Z2872 u103 103) u117 117) u127 127),Z6182,(R (R (R Z2872 u103 103) u117 117) u127 127),(R (R (R Z2872 u103 103) u117 117) u127 127)⟩,⟨Z4271,(R Z7708 u88 88),Z4271,Z4271⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4734,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z915,(R Z5306 u127 127),Z915,Z915⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5661 u100 100),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3341,Z6446,Z3341,Z3341⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4845 u100 100) u117 117),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1174 71),(R Z5378 u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2404,(R Z5832 u117 117),Z2404,Z2404⟩,⟨Z3666,Z6713,Z3666,Z3666⟩⟩,⟨⟨Z514,(R Z4969 u93 93),Z514,Z514⟩,⟨(R u62 (R u30 Z1509 30) 62),(R Z5469 u117 117),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨Z2666,(R Z6044 u80 80),Z2666,Z2666⟩,⟨Z3883,Z7148,Z3883,Z3883⟩⟩,⟨⟨Z705,(R Z5194 u93 93),Z705,Z705⟩,⟨Z1833,(R (R Z5573 u93 93) u117 117),Z1833,Z1833⟩,⟨(R u57 Z2946 57),(R Z6234 u80 80),(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4320⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4771,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u92 (R u84 Z1011 84) 92),Z5324,(R u92 (R u84 Z1011 84) 92),(R u92 (R u84 Z1011 84) 92)⟩,⟨(R u107 Z2222 107),(R Z5688 u100 100),(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨Z3413,(R Z6502 u88 88),Z3413,Z3413⟩⟩,⟨⟨(R u7 Z340 7),Z4883,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1270 121),Z5405,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u104 Z2482 104),(R Z5861 u127 127),(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3738,Z6872,Z3738,Z3738⟩⟩,⟨⟨Z555,Z4988,Z555,Z555⟩,⟨Z1577,(R Z5503 u117 117),Z1577,Z1577⟩,⟨Z2703,Z6094,Z2703,Z2703⟩,⟨Z4100,(R Z7303 u80 80),Z4100,Z4100⟩⟩,⟨⟨(R u71 Z751 71),(R Z5218 u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1902,(R Z5590 u100 100),Z1902,Z1902⟩,⟨(R u121 Z2963 121),(R Z6296 u80 80),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R Z4407 u93 93) u117 117)⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u100 100),Z4797,(R (R Z189 u67 67) u100 100),(R (R Z189 u67 67) u100 100)⟩,⟨Z1076,Z5341,Z1076,Z1076⟩,⟨Z2261,(R (R Z5707 u100 100) u127 127),Z2261,Z2261⟩,⟨Z3489,Z6592,Z3489,Z3489⟩⟩,⟨⟨(R u65 Z430 65),(R Z4925 u100 100),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1364 u28 28),(R Z5421 u93 93),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2576,Z5968,Z2576,Z2576⟩,⟨Z3801,Z6920,Z3801,Z3801⟩⟩,⟨⟨Z605,Z5009,Z605,Z605⟩,⟨(R u1 Z1666 1),(R (R Z5522 u93 93) u100 100),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2821 u117 117),Z6136,(R Z2821 u117 117),(R Z2821 u117 117)⟩,⟨Z4228,Z7542,Z4228,Z4228⟩⟩,⟨⟨(R u1 Z823 1),Z5237,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u104 Z1961 104),Z5611,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z6346 u80 80),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩,(R Z4455 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4675,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z894 84),Z5266,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5644,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3318,(R Z6406 u88 88),Z3318,Z3318⟩⟩,⟨⟨Z293,Z4830,Z293,Z293⟩,⟨(R u7 Z1137 7),Z5363,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2346,(R Z5782 u127 127),Z2346,Z2346⟩,⟨Z3572,Z6672,Z3572,Z3572⟩⟩,⟨⟨Z482,(R Z4952 u93 93),Z482,Z482⟩,⟨(R u92 (R u84 Z1438 84) 92),(R Z5443 u100 100),(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,⟨Z2643,Z6020,Z2643,Z2643⟩,⟨Z3859,Z7059,Z3859,Z3859⟩⟩,⟨⟨Z663,Z5045,Z663,Z663⟩,⟨Z1756,(R (R Z5550 u93 93) u127 127),Z1756,Z1756⟩,⟨(R (R (R Z2877 u103 103) u117 117) u127 127),(R Z6192 u88 88),(R (R (R Z2877 u103 103) u117 117) u127 127),(R (R (R Z2877 u103 103) u117 117) u127 127)⟩,⟨Z4291,Z7775,Z4291,Z4291⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4738,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z942 u20 20),Z5310,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z2171,(R Z5666 u100 100),Z2171,Z2171⟩,⟨Z3355,Z6458,Z3355,Z3355⟩⟩,⟨⟨(R u71 Z318 71),Z4849,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1196,Z5391,Z1196,Z1196⟩,⟨(R Z2423 u43 43),(R Z5842 u127 127),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3674,Z6746,Z3674,Z3674⟩⟩,⟨⟨(R Z518 u43 43),(R Z4974 u93 93),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z5487 u127 127),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨Z2671,Z6052,Z2671,Z2671⟩,⟨(R Z3996 u93 93),Z7168,(R Z3996 u93 93),(R Z3996 u93 93)⟩⟩,⟨⟨(R u7 Z714 7),Z5198,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1843 u35 35) u40 40),(R (R Z5577 u93 93) u117 117),(R (R Z1843 u35 35) u40 40),(R (R Z1843 u35 35) u40 40)⟩,⟨(R u121 Z2950 121),Z6248,(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R Z4371 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4781,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1023,(R (R Z5328 u93 93) u100 100),Z1023,Z1023⟩,⟨(R u107 (R u99 Z2233 99) 107),(R (R Z5692 u100 100) u127 127),(R u107 (R u99 Z2233 99) 107),(R u107 (R u99 Z2233 99) 107)⟩,⟨Z3427,(R Z6520 u88 88),Z3427,Z3427⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z4892,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R Z1282 u93 93),Z5409,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2507,Z5866,Z2507,Z2507⟩,⟨Z3758,(R Z6886 u80 80),Z3758,Z3758⟩⟩,⟨⟨Z564,(R Z4992 u100 100),Z564,Z564⟩,⟨(R (R Z1602 u93 93) u127 127),(R (R Z5509 u93 93) u100 100),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R Z2713 u100 100),Z6108,(R Z2713 u100 100),(R Z2713 u100 100)⟩,⟨Z4112,(R (R Z7442 u80 80) u88 88),Z4112,Z4112⟩⟩,⟨⟨Z772,(R Z5224 u93 93),Z772,Z772⟩,⟨(R (R Z1923 u103 103) u117 117),(R (R Z5594 u100 100) u117 117),(R (R Z1923 u103 103) u117 117),(R (R Z1923 u103 103) u117 117)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z6306 u80 80) u88 88),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R Z4416 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4801 u100 100),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u30 Z1081 30),Z5346,(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R u107 Z2271 107),Z5738,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3501,Z6606,Z3501,Z3501⟩⟩,⟨⟨Z452,Z4934,Z452,Z452⟩,⟨(R u92 Z1373 92),(R Z5426 u93 93),(R u92 Z1373 92),(R u92 Z1373 92)⟩,⟨(R (R Z2586 u54 54) u58 58),Z5976,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3808,(R Z6934 u80 80),Z3808,Z3808⟩⟩,⟨⟨Z620,Z5016,Z620,Z620⟩,⟨(R u65 Z1695 65),(R (R Z5527 u93 93) u100 100),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2828,Z6156,Z2828,Z2828⟩,⟨(R Z4240 u117 117),Z7604,(R Z4240 u117 117),(R Z4240 u117 117)⟩⟩,⟨⟨(R u65 Z845 65),Z5244,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1968,(R Z5616 u127 127),Z1968,Z1968⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6354,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,(R Z4467 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4695 u117 117),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z902 84),Z5275,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z5648 u117 117),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3324,Z6418,Z3324,Z3324⟩⟩,⟨⟨Z297,Z4836,Z297,Z297⟩,⟨(R u7 Z1145 7),Z5368,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u126 Z2384 126),Z5786,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3610,Z6696,Z3610,Z3610⟩⟩,⟨⟨Z486,Z4960,Z486,Z486⟩,⟨(R u30 Z1449 30),(R Z5448 u100 100),(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨(R u99 Z2647 99),Z6028,(R u99 Z2647 99),(R u99 Z2647 99)⟩,⟨Z3863,(R Z7073 u80 80),Z3863,Z3863⟩⟩,⟨⟨Z683,Z5049,Z683,Z683⟩,⟨(R Z1760 u100 100),(R Z5563 u93 93),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R (R Z2900 u54 54) u64 64),Z6218,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩,⟨(R Z4300 u117 117),Z7793,(R Z4300 u117 117),(R Z4300 u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4745,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z950 84),(R Z5315 u100 100),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z2183,(R Z5670 u100 100),Z2183,Z2183⟩,⟨Z3373,Z6480,Z3373,Z3373⟩⟩,⟨⟨(R u71 Z325 71),Z4862,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1204 u20 20),Z5395,(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨(R u107 Z2428 107),(R Z5853 u117 117),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3708,(R Z6785 u80 80),Z3708,Z3708⟩⟩,⟨⟨(R u107 Z535 107),(R (R Z4978 u93 93) u127 127),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1553,(R Z5493 u127 127),Z1553,Z1553⟩,⟨Z2678,(R Z6060 u88 88),Z2678,Z2678⟩,⟨Z4056,Z7229,Z4056,Z4056⟩⟩,⟨⟨(R u7 Z722 7),Z5203,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1879,(R (R Z5581 u93 93) u117 117),Z1879,Z1879⟩,⟨(R u121 Z2954 121),Z6264,(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4380 u93 93)⟩⟩,⟨⟨⟨Z156,Z4786,Z156,Z156⟩,⟨Z1046,(R Z5333 u93 93),Z1046,Z1046⟩,⟨Z2253,(R Z5696 u100 100),Z2253,Z2253⟩,⟨Z3445,(R Z6528 u88 88),Z3445,Z3445⟩⟩,⟨⟨(R u1 Z398 1),(R Z4898 u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5413 u117 117),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u121 Z2535 121),(R Z5872 u127 127),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3763,(R Z6890 u88 88),Z3763,Z3763⟩⟩,⟨⟨(R u92 Z580 92),(R (R Z4998 u100 100) u117 117),(R u92 Z580 92),(R u92 Z580 92)⟩,⟨Z1606,(R Z5514 u93 93),Z1606,Z1606⟩,⟨(R (R Z2743 u54 54) u61 61),Z6116,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨(R Z4199 u93 93),(R Z7464 u80 80),(R Z4199 u93 93),(R Z4199 u93 93)⟩⟩,⟨⟨Z777,(R Z5229 u93 93),Z777,Z777⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),Z5598,(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨(R u57 Z3022 57),(R Z6320 u80 80),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4423 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4813 u93 93),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u30 Z1090 30),Z5350,(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R u107 Z2278 107),Z5744,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3519,Z6618,Z3519,Z3519⟩⟩,⟨⟨Z460,Z4939,Z460,Z460⟩,⟨(R u92 Z1421 92),(R (R Z5430 u93 93) u127 127),(R u92 Z1421 92),(R u92 Z1421 92)⟩,⟨Z2607,Z5984,Z2607,Z2607⟩,⟨Z3824,Z6955,Z3824,Z3824⟩⟩,⟨⟨Z632,Z5030,Z632,Z632⟩,⟨(R u65 Z1704 65),(R (R (R Z5531 u93 93) u100 100) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2833,Z6164,Z2833,Z2833⟩,⟨(R Z4252 u127 127),Z7659,(R Z4252 u127 127),(R Z4252 u127 127)⟩⟩,⟨⟨(R u65 Z853 65),(R Z5248 u100 100),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u7 Z1993 7),Z5629,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6366,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,(R Z4488 u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34895 ok34895)
