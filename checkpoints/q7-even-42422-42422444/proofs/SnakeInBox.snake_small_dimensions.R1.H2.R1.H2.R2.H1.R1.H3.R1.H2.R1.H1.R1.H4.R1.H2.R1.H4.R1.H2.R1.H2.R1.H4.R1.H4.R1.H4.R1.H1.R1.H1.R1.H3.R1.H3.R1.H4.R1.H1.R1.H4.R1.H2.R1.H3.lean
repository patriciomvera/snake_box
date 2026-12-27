import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H4_R1_H2_R1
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
private def s39690 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3342667) (lf 8781505956480817807402) (lf 90117)) (node (lf 1008911880251736216) (lf 6346382606463792283672) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 106115691372719) (lf 9150666019036560490540) (lf 106115691372719) (lf 106115691372719)) (node (lf 131407143526599) (lf 8855491120846208843872) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 10268844169) (lf 3441023) (lf 10268844169) (lf 10268844169)) (node (lf 12416508041) (lf 1116976278525280280) (lf 12416508041) (lf 12416508041)) (node (lf 963883583311200390) (lf 9150666023434607001652) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 132507192090831) (lf 7674593206973476683784) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1812127763) (lf 819754091852234759) (lf 1812127763) (lf 1812127763)) (node (lf 12819226791) (lf 864776895194464284) (lf 12819226791) (lf 12819226791)) (node (lf 53331750363153) (lf 1116998268757803072) (lf 53331750363153) (lf 53331750363153)) (node (lf 2105581) (lf 7305703363693911605260) (lf 2105581) (lf 2105581))) (node (node (lf 10268876937) (lf 123154631229512) (lf 10268876937) (lf 10268876937)) (node (lf 11437512780695877238806) (lf 8855247897879028072492) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15101321423) (lf 1053968763756265544) (lf 15101321423) (lf 15101321423)) (node (lf 3277083) (lf 7010528442413815775254) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1204359) (lf 3440993) (lf 882809992917844030) (lf 1204359)) (node (lf 12013887651) (lf 8264916047727113371672) (lf 12013887651) (lf 12013887651)) (node (lf 12953575609) (lf 8412580087702768582708) (lf 12953575609) (lf 12953575609)) (node (lf 2040037) (lf 9150639029324633423974) (lf 2040037) (lf 2040037))) (node (node (lf 95118293049477) (lf 83571943997464) (lf 95118293049477) (lf 95118293049477)) (node (lf 96218878664867) (lf 9150611964845915668504) (lf 96218878664867) (lf 96218878664867)) (node (lf 12175328513094792527882) (lf 1035927976699035702) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16175194349) (lf 7305766411889671651336) (lf 16175194349) (lf 16175194349))) (node (node (lf 10182728842672787832836) (lf 1026919680415924276) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 132503030849709) (lf 1080949679992668188) (lf 132503030849709) (lf 132503030849709)) (node (lf 1613973) (lf 963875881829974080) (lf 1613973) (lf 1613973)) (node (lf 3162371) (lf 828744804740546580) (lf 3162371) (lf 3162371))) (node (node (lf 1946378261) (lf 125351037075467) (lf 1946378261) (lf 1946378261)) (node (lf 9076653869361651826838) (lf 7896071249239915102252) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6913040483) (lf 117656200593484) (lf 6913040483) (lf 6913040483)) (node (lf 3309867) (lf 8191246163922941165590) (lf 3309867) (lf 3309867)))) (node (node (node (lf 2483134469) (lf 3441003) (lf 1071971072872398928) (lf 2483134469)) (node (lf 12148056227) (lf 8855247886883911794712) (lf 12148056227) (lf 12148056227)) (node (lf 5570601027) (lf 1008905279020564532) (lf 5570601027) (lf 5570601027)) (node (lf 131407411765419) (lf 7674476113383164837896) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1433745) (lf 864776894657298443) (lf 1433745) (lf 1433745)) (node (lf 1351104630041640972) (lf 774704902915325980) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1695823) (lf 8634040096878999814198) (lf 1695823) (lf 1695823)) (node (lf 1666396739890462770) (lf 5682263784414951669772) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 30238247673875) (lf 1053942375476805639) (lf 30238247673875) (lf 30238247673875)) (node (lf 450611) (lf 9150548916650155622428) (lf 450611) (lf 450611)) (node (lf 1108007568553853078) (lf 8855491103254022799424) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3260681) (lf 7305676346494193844244) (lf 3260681) (lf 3260681))) (node (node (lf 4228112411) (lf 1080981567373705302) (lf 4228112411) (lf 4228112411)) (node (lf 16711622837) (lf 94566456295468) (lf 16711622837) (lf 16711622837)) (node (lf 15772442787) (lf 1117021358502264908) (lf 15772442787) (lf 15772442787)) (node (lf 3424567) (lf 7305703376888051138596) (lf 3424567) (lf 3424567)))) (node (node (node (lf 73735) (lf 3391859) (lf 8781587036667273412678) (lf 73735)) (node (lf 10846928735012479320070) (lf 8633941001194523066392) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 15369543875) (lf 8634085131775761973300) (lf 15369543875) (lf 15369543875)) (node (lf 69826572574827) (lf 7674521149379438624776) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 3288473609) (lf 85770362912779) (lf 3288473609) (lf 3288473609)) (node (lf 3288719403) (lf 8486313007608072929308) (lf 3288719403) (lf 3288719403)) (node (lf 14966972619) (lf 8855473083357955145782) (lf 14966972619) (lf 14966972619)) (node (lf 16712130791) (lf 828744804203675660) (lf 16712130791) (lf 16712130791))) (node (node (lf 6715326495144419672198) (lf 1035933474257109003) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 103915996995749) (lf 1035913684658733084) (lf 103915996995749) (lf 103915996995749)) (node (lf 14899822746) (lf 1035945568885194824) (lf 14899822746) (lf 14899822746)) (node (lf 3195157) (lf 8191246162823429537812) (lf 3195157) (lf 3195157))) (node (node (lf 12953313437) (lf 123154631475296) (lf 12953313437) (lf 12953313437)) (node (lf 1564735) (lf 8486511174787770613804) (lf 1564735) (lf 1564735)) (node (lf 1892455) (lf 9150621006130030886998) (lf 1892455) (lf 1892455)) (node (lf 3227973) (lf 891813892429758502) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 155659) (lf 3211601) (lf 855785096081817648) (lf 155659)) (node (lf 1335331) (lf 8264843990133075312664) (lf 1335331) (lf 1335331)) (node (lf 105565935550622) (lf 819754093060210740) (lf 105565935550622) (lf 105565935550622)) (node (lf 135805726941351) (lf 1080987064327864416) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 221195) (lf 100064618266635) (lf 221195) (lf 221195)) (node (lf 1450149) (lf 8486466127796380549144) (lf 1450149) (lf 1450149)) (node (lf 8486466157489704943750) (lf 864791189114060854) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 131407411994799) (lf 828759097586614280) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 10134659219) (lf 98965106786356) (lf 10134659219) (lf 10134659219)) (node (lf 35737416622125) (lf 8412580074508629049372) (lf 35737416622125) (lf 35737416622125)) (node (lf 101553901350691461298487312) (lf 1026926274868248640) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 69826438225983) (lf 909828289194442764) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 12416393365) (lf 128651921014856) (lf 12416393365) (lf 12416393365)) (node (lf 101717107859607) (lf 819749695013699628) (lf 101717107859607) (lf 101717107859607)) (node (lf 1008928926440472734) (lf 1080992560946430024) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3195173) (lf 7674638250666331865110) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1335435) (lf 3375461) (lf 999903583229689918) (lf 1335435)) (node (lf 55528357404707) (lf 8855211858086892765208) (lf 55528357404707) (lf 55528357404707)) (node (lf 17248559295) (lf 9150449850652492824628) (lf 17248559295) (lf 17248559295)) (node (lf 61030076604459) (lf 9150666053121420951658) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 774704907479523466) (lf 83571944030232) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 783720904639398026) (lf 9150620972045170425880) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 15772246211) (lf 100064014434358) (lf 15772246211) (lf 15772246211)) (node (lf 16175194289) (lf 7305793433487435923464) (lf 16175194289) (lf 16175194289))) (node (node (lf 10537312403) (lf 1080962875944468532) (lf 10537312403) (lf 10537312403)) (node (lf 11879686289) (lf 1008892084881031196) (lf 11879686289) (lf 11879686289)) (node (lf 12618104422856248672278) (lf 8855446067257749012544) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3260675) (lf 6272631656766815633428) (lf 3260675) (lf 3260675))) (node (node (lf 10537361549) (lf 128652189450316) (lf 10537361549) (lf 10537361549)) (node (lf 101717107974297) (lf 8633941012189639344172) (lf 101717107974297) (lf 101717107974297)) (node (lf 7181492323) (lf 1080987063388209228) (lf 7181492323) (lf 7181492323)) (node (lf 3522861) (lf 7010528444612839030810) (lf 3522861) (lf 3522861)))) (node (node (node (lf 4630814725) (lf 3260783) (lf 8781541996272953114686) (lf 4630814725)) (node (lf 12148121765) (lf 819738699897421848) (lf 12148121765) (lf 12148121765)) (node (lf 13356277955) (lf 1080962874132234292) (lf 13356277955) (lf 13356277955)) (node (lf 1071986469458493610) (lf 828743704423596040) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1695883) (lf 85770967285788) (lf 1695883) (lf 1695883)) (node (lf 95119232770189) (lf 8486276978811053899804) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449747535) (lf 8412724203990356328502) (lf 7449747535) (lf 7449747535)) (node (lf 16510632114) (lf 6493920523659648335884) (lf 16510632114) (lf 16510632114))) (node (node (lf 47832447000599) (lf 1080963973643681803) (lf 47832447000599) (lf 47832447000599)) (node (lf 12148170899) (lf 8634085118581622439964) (lf 12148170899) (lf 12148170899)) (node (lf 16711950551) (lf 1080969472141819968) (lf 16711950551) (lf 16711950551)) (node (lf 3195149) (lf 7305703368091958116372) (lf 3195149) (lf 3195149))) (node (node (lf 6375858207) (lf 117656200593419) (lf 6375858207) (lf 6375858207)) (node (lf 4228210715) (lf 1035922479140929580) (lf 4228210715) (lf 4228210715)) (node (lf 195719848542276) (lf 136347898544204) (lf 195719848542276) (lf 195719848542276)) (node (lf 3440955) (lf 7305766427282834440228) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1122439) (lf 3408249) (lf 1122439) (lf 1122439)) (node (lf 88859811120685952352403462) (lf 83567984574488) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 47833655337027) (lf 8486529193584326639668) (lf 47833655337027) (lf 47833655337027)) (node (lf 62129856897071) (lf 7305604282303086018568) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1187981) (lf 94567060275244) (lf 1187981) (lf 1187981)) (node (lf 3154468903) (lf 810733703289798684) (lf 3154468903) (lf 3154468903)) (node (lf 16040845519) (lf 9150639002936354357302) (lf 16040845519) (lf 16040845519)) (node (lf 16577781943) (lf 7010456379322219577356) (lf 16577781943) (lf 16577781943))) (node (node (lf 7896026205551422750854) (lf 1080969471201902603) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 103915996881045) (lf 9150666010240467468316) (lf 103915996881045) (lf 103915996881045)) (node (lf 191321466306588) (lf 117656200593480) (lf 191321466306588) (lf 191321466306588)) (node (lf 3162391) (lf 6272586621870053474326) (lf 3162391) (lf 3162391))) (node (node (lf 10537345169) (lf 125353654730852) (lf 10537345169) (lf 10537345169)) (node (lf 8523358271) (lf 1008900882987483180) (lf 8523358271) (lf 8523358271)) (node (lf 13208400242012121219142) (lf 9150666042126304673878) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3227975) (lf 1071957877524906022) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 548883) (lf 3359063) (lf 1071957878195994672) (lf 548883)) (node (lf 3422871587) (lf 8855139800492854706200) (lf 3422871587) (lf 3422871587)) (node (lf 1581121) (lf 8412535051706494795828) (lf 1581121) (lf 1581121)) (node (lf 16175128805) (lf 9150621013826612281444) (lf 16175128805) (lf 16175128805))) (node (node (lf 1269899) (lf 123154362793995) (lf 1269899) (lf 1269899)) (node (lf 1515697) (lf 8412724187497681911832) (lf 1515697) (lf 1515697)) (node (lf 44535120437257) (lf 8486367065097252634678) (lf 44535120437257) (lf 44535120437257)) (node (lf 1080995317913600174) (lf 7674638242969750470664) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 12013723795) (lf 98961147199499) (lf 12013723795) (lf 12013723795)) (node (lf 62126769446957) (lf 9150449837458353291292) (lf 62126769446957) (lf 62126769446957)) (node (lf 131956429430990) (lf 1116998268757835840) (lf 131956429430990) (lf 131956429430990)) (node (lf 1720444884026638398) (lf 7453340366678639755276) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 10404098780955983101962) (lf 9060728904) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 100617327796375) (lf 8412535047308448284716) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101321425) (lf 131949851967560) (lf 15101321425) (lf 15101321425)) (node (lf 3211559) (lf 936849887629803542) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1597603) (lf 3506533) (lf 936856486981271620) (lf 1597603)) (node (lf 55528357404677) (lf 7084360455804573614104) (lf 55528357404677) (lf 55528357404677)) (node (lf 12953526449) (lf 1008905279020531764) (lf 12953526449) (lf 12953526449)) (node (lf 1630361895557480490) (lf 5460866824533992112136) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 253963) (lf 1008889885857349643) (lf 253963) (lf 253963)) (node (lf 1053937981793255562) (lf 1053925884144992280) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 44535388921869) (lf 1035927976699068470) (lf 44535388921869) (lf 44535388921869)) (node (lf 17248952497) (lf 8781532959386884407304) (lf 17248952497) (lf 17248952497))) (node (node (lf 99516071190661) (lf 98964502642699) (lf 99516071190661) (lf 99516071190661)) (node (lf 12953460881) (lf 1080949679992700956) (lf 12953460881) (lf 12953460881)) (node (lf 16577716439) (lf 8634103152771341254720) (lf 16577716439) (lf 16577716439)) (node (lf 3449251) (lf 7305649324896429572116) (lf 3449251) (lf 3449251))) (node (node (lf 103914386186381) (lf 136347495530507) (lf 103914386186381) (lf 103914386186381)) (node (lf 136902151184567) (lf 94563100852268) (lf 136902151184567) (lf 136902151184567)) (node (lf 15504023779) (lf 1053967664244621388) (lf 15504023779) (lf 15504023779)) (node (lf 3309873) (lf 7453340374375221149722) (lf 3309873) (lf 3309873)))) (node (node (node (lf 13221568645) (lf 3375473) (lf 7674737355146901635140) (lf 13221568645)) (node (lf 15369412773) (lf 8855256894083166552088) (lf 15369412773) (lf 15369412773)) (node (lf 15235342531) (lf 8412679166894570913844) (lf 15235342531) (lf 15235342531)) (node (lf 15906726117) (lf 7674512142180183867400) (lf 15906726117) (lf 15906726117))) (node (node (lf 1433759) (lf 1008892084880637963) (lf 1433759) (lf 1433759)) (node (lf 130303739076749) (lf 774704906270769180) (lf 130303739076749) (lf 130303739076749)) (node (lf 6375989319) (lf 9150593966940080570422) (lf 6375989319) (lf 6375989319)) (node (lf 8121147479) (lf 7305577262904345001996) (lf 8121147479) (lf 8121147479))) (node (node (lf 84023517546404981246148614) (lf 105558217064459) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1482805) (lf 8486529180390187106332) (lf 1482805) (lf 1482805)) (node (lf 2039961) (lf 125351037075528) (lf 2039961) (lf 2039961)) (node (lf 3326221) (lf 936849887495585812) (lf 3326221) (lf 3326221))) (node (node (lf 1826975) (lf 1035951066443415563) (lf 1826975) (lf 1826975)) (node (lf 172626681348122) (lf 94566456328236) (lf 172626681348122) (lf 172626681348122)) (node (lf 195719848296484) (lf 1008923972731666518) (lf 195719848296484) (lf 195719848296484)) (node (lf 3375425) (lf 7674737337554715590692) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1122313) (lf 3506553) (lf 1122313) (lf 1122313)) (node (lf 15503581351) (lf 1080947480969412632) (lf 15503581351) (lf 15503581351)) (node (lf 56630687883331) (lf 1026919679543509044) (lf 56630687883331) (lf 56630687883331)) (node (lf 61030076833871) (lf 828752500516749320) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 11879456905) (lf 1008900883591462956) (lf 11879456905) (lf 11879456905)) (node (lf 7449600047) (lf 7896026204447548293148) (lf 7449600047) (lf 7449600047)) (node (lf 62127843434573) (lf 1116992771602710582) (lf 62127843434573) (lf 62127843434573)) (node (lf 25233924214) (lf 7010510422517748121612) (lf 25233924214) (lf 25233924214))) (node (node (lf 153933305790472) (lf 105561572507659) (lf 153933305790472) (lf 153933305790472)) (node (lf 846776247694688404) (lf 7084360466799689891884) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 69825498701903) (lf 1080987063388209224) (lf 69825498701903) (lf 69825498701903)) (node (lf 3293463) (lf 828752501456273430) (lf 3293463) (lf 3293463))) (node (node (lf 15100780689) (lf 126452293746699) (lf 15100780689) (lf 15100780689)) (node (lf 69823350956063) (lf 1026915281496997932) (lf 69823350956063) (lf 69823350956063)) (node (lf 16040911075) (lf 8634103170363527299168) (lf 16040911075) (lf 16040911075)) (node (lf 3408201) (lf 7674728331454972461094) (lf 3408201) (lf 3408201))))) (node (node (node (node (lf 1138821) (lf 3277151) (lf 7674728336952530599984) (lf 1138821)) (node (lf 15235063971) (lf 6715389545532692463640) (lf 15235063971) (lf 15235063971)) (node (lf 106115691421881) (lf 864790089333997620) (lf 106115691421881) (lf 106115691421881)) (node (lf 1974503) (lf 1053967665586847844) (lf 1974503) (lf 1974503))) (node (node (lf 80999653353768227677749252) (lf 810731504870522904) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1400875) (lf 1008889887871205400) (lf 1400875) (lf 1400875)) (node (lf 1477224663142137864) (lf 864791192469504054) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 62129856716849) (lf 936849886690279432) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 29138736029715) (lf 1008905281637974068) (lf 29138736029715) (lf 29138736029715)) (node (lf 11216124826914795126800) (lf 1008892084880998428) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1080987069898670224) (lf 8486466149786613104704) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 17248952545) (lf 7674737324360576057356) (lf 17248952545) (lf 17248952545))) (node (node (lf 10671579283) (lf 117653516156939) (lf 10671579283) (lf 10671579283)) (node (lf 7010591510958326464662) (lf 9150404810258172526636) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 17248821457) (lf 1035945568885194828) (lf 17248821457) (lf 17248821457)) (node (lf 3326247) (lf 7453340372176197894166) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1409359877) (lf 3424615) (lf 999907981276201030) (lf 1409359877)) (node (lf 10773348923200854310916) (lf 8264952076524132401176) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 9445602264933595545776) (lf 1080962874132201524) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 131407546245291) (lf 828739306377019400) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 81605370723245044590002182) (lf 1116976279532273688) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 24741897609229) (lf 6641602571436743295004) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535388872717) (lf 100064014467126) (lf 44535388872717) (lf 44535388872717)) (node (lf 974899) (lf 8781541966586139164680) (lf 974899) (lf 974899))) (node (node (lf 10537312389) (lf 1008906381149601846) (lf 10537312389) (lf 10537312389)) (node (lf 1466419) (lf 8412679153700431380508) (lf 1466419) (lf 1466419)) (node (lf 16577650839) (lf 8634112159970596012096) (lf 16577650839) (lf 16577650839)) (node (lf 3383707) (lf 7305658332095684329492) (lf 3383707) (lf 3383707))) (node (node (lf 103914386137229) (lf 8456339467) (lf 103914386137229) (lf 103914386137229)) (node (lf 12953526453) (lf 1035922479140896812) (lf 12953526453) (lf 12953526453)) (node (lf 15772475619) (lf 1053968763756265548) (lf 15772475619) (lf 15772475619)) (node (lf 3473717) (lf 7674593222366639472676) (lf 3473717) (lf 3473717)))) (node (node (node (lf 11074183301) (lf 3482023) (lf 8781587035567761784900) (lf 11074183301)) (node (lf 125906229436549) (lf 864774696439644184) (lf 125906229436549) (lf 125906229436549)) (node (lf 55530236715075) (lf 9150548929844295155764) (lf 55530236715075) (lf 55530236715075)) (node (lf 15906676909) (lf 828744803935240200) (lf 15906676909) (lf 15906676909))) (node (node (lf 1187857) (lf 1035913683047514123) (lf 1187857) (lf 1187857)) (node (lf 8707709976289488486540) (lf 810733699934355484) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14027448519) (lf 8855464076158700388406) (lf 14027448519) (lf 14027448519)) (node (lf 8523800631) (lf 8781316788803793485836) (lf 8523800631) (lf 8523800631))) (node (node (lf 100615985504407) (lf 1008911876090232843) (lf 100615985504407) (lf 100615985504407)) (node (lf 1387137825643986964) (lf 1026906485403975708) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1818826) (lf 136347495530568) (lf 1818826) (lf 1818826)) (node (lf 3260687) (lf 7674701299961603538964) (lf 3260687) (lf 3260687))) (node (node (lf 12819095703) (lf 1117015861950873696) (lf 12819095703) (lf 12819095703)) (node (lf 12685058221) (lf 8855401020266358947884) (lf 12685058221) (lf 12685058221)) (node (lf 15906676933) (lf 9150611998930776129622) (lf 15906676933) (lf 15906676933)) (node (lf 3522881) (lf 7010555472807673069606) (lf 3522881) (lf 3522881)))) (node (node (node (lf 79791760533807327459983364) (lf 3416479) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 12416508069) (lf 1026904284635693080) (lf 12416508069) (lf 12416508069)) (node (lf 98531217821735768226848774) (lf 1035926878798266420) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 110621361578709332567638062) (lf 6494001586253917896712) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 14027202705) (lf 1116987274648551468) (lf 14027202705) (lf 14027202705)) (node (lf 16040468655) (lf 8633895967397272535068) (lf 16040468655) (lf 16040468655)) (node (lf 62127843418185) (lf 1026926274868215872) (lf 62127843418185) (lf 62127843418185)) (node (lf 2040055) (lf 7305676342096147333132) (lf 2040055) (lf 2040055))) (node (node (lf 12416393367) (lf 117653516124167) (lf 12416393367) (lf 12416393367)) (node (lf 34638307581975) (lf 8264952087519248678956) (lf 34638307581975) (lf 34638307581975)) (node (lf 12913288357932668928030) (lf 1053967664244621384) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3490073) (lf 7010510428015306260502) (lf 3490073) (lf 3490073))) (node (node (lf 15101075609) (lf 131949851967499) (lf 15101075609) (lf 15101075609)) (node (lf 8523341871) (lf 1035922480751755308) (lf 8523341871) (lf 8523341871)) (node (lf 16040911047) (lf 8634112177562782056544) (lf 16040911047) (lf 16040911047)) (node (lf 3162443) (lf 7305703380186586021930) (lf 3162443) (lf 3162443)))))) (node (node (node (node (node (lf 155653) (lf 3375437) (lf 7305793452179133595690) (lf 155653)) (node (lf 1008911880251736208) (lf 6641530511643681980440) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 106115691372703) (lf 1080958477025542188) (lf 106115691372703) (lf 106115691372703)) (node (lf 131407143526567) (lf 9150639026026098540640) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 684626317392527492) (lf 3473791) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1515687) (lf 83571340050456) (lf 1515687) (lf 1515687)) (node (lf 1035941177349128326) (lf 1080962875072053300) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 132507192090799) (lf 6494019600652427411464) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 3422740499) (lf 819754091852234763) (lf 3422740499) (lf 3422740499)) (node (lf 16040452263) (lf 864776895462899740) (lf 16040452263) (lf 16040452263)) (node (lf 62127843385361) (lf 105561572573248) (lf 62127843385361) (lf 62127843385361)) (node (lf 2105533) (lf 855785093665898508) (lf 2105533) (lf 2105533))) (node (node (lf 12416393365) (lf 125353386082376) (lf 12416393365) (lf 12416393365)) (node (lf 105015777091763) (lf 9150395803058917769260) (lf 105015777091763) (lf 105015777091763)) (node (lf 15101321375) (lf 1080990361923141704) (lf 15101321375) (lf 15101321375)) (node (lf 3293467) (lf 7674611229068567592982) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1335431) (lf 3473761) (lf 891817192172601406) (lf 1335431)) (node (lf 15235113123) (lf 8412490000317058220056) (lf 15235113123) (lf 15235113123)) (node (lf 141300197744825) (lf 8486367063997741006900) (lf 141300197744825) (lf 141300197744825)) (node (lf 2040049) (lf 9150666050922397696102) (lf 2040049) (lf 2040049))) (node (node (lf 6346382602072256233604) (lf 83567715745803) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 129204361732267) (lf 1026904286380720152) (lf 129204361732267) (lf 129204361732267)) (node (lf 13893198019) (lf 1053942375476953142) (lf 13893198019) (lf 13893198019)) (node (lf 132507192107185) (lf 7674701293364533772296) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10182836931262867980292) (lf 1053941275965161479) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12953460911) (lf 1116978477548503068) (lf 12953460911) (lf 12953460911)) (node (lf 1605780) (lf 8412724209487914467392) (lf 1605780) (lf 1605780)) (node (lf 3187075) (lf 7305586274501646270484) (lf 3187075) (lf 3187075))) (node (node (lf 1946378253) (lf 125353654517836) (lf 1946378253) (lf 1946378253)) (node (lf 9076653868811560468630) (lf 8265006130714777223212) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7181475939) (lf 1026943867054456908) (lf 7181475939) (lf 7181475939)) (node (lf 3391789) (lf 6272640667264605274138) (lf 3391789) (lf 3391789)))) (node (node (node (lf 4630618117) (lf 3457387) (lf 7305793463174249873470) (lf 4630618117)) (node (lf 15369281699) (lf 9150395792063801491480) (lf 15369281699) (lf 15369281699)) (node (lf 5033746499) (lf 1026919677798481972) (lf 5033746499) (lf 5033746499)) (node (lf 129207851638955) (lf 5534689829625983565832) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1695889) (lf 85770967253020) (lf 1695889) (lf 1695889)) (node (lf 97318390292645) (lf 7895981168451274506268) (lf 97318390292645) (lf 97318390292645)) (node (lf 5436465227) (lf 8855401025763917086774) (lf 5436465227) (lf 5436465227)) (node (lf 2023651) (lf 6051198665889813790732) (lf 2023651) (lf 2023651))) (node (node (lf 47830433718291) (lf 1053942375476805643) (lf 47830433718291) (lf 47830433718291)) (node (lf 417811) (lf 963856090620674076) (lf 417811) (lf 417811)) (node (lf 1843415) (lf 9150639008433912496192) (lf 1843415) (lf 1843415)) (node (lf 3293449) (lf 7674611227969055965204) (lf 3293449) (lf 3293449))) (node (node (lf 6375596059) (lf 1117010363385823239) (lf 6375596059) (lf 6375596059)) (node (lf 12953526425) (lf 963864884029259820) (lf 12953526425) (lf 12953526425)) (node (lf 8634112179769926238370) (lf 128651317035084) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3522871) (lf 855785095276511268) (lf 3522871) (lf 3522871)))) (node (node (node (lf 188423) (lf 3424627) (lf 8191291228506517274698) (lf 188423)) (node (lf 10847144907794593103878) (lf 8855301930079440338968) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 15369543813) (lf 8855446060660679245876) (lf 15369543813) (lf 15369543813)) (node (lf 62129856929871) (lf 8191029983444245594120) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 5435957257) (lf 810742499986800684) (lf 5435957257) (lf 5435957257)) (node (lf 3288719399) (lf 8633886960198017777692) (lf 3288719399) (lf 3288719399)) (node (lf 16040714443) (lf 9150620988537844842550) (lf 16040714443) (lf 16040714443)) (node (lf 16712130775) (lf 7305586270103599759372) (lf 16712130775) (lf 16712130775))) (node (node (lf 7895918115861830975622) (lf 1053947873035026439) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 103915996995733) (lf 8855491083462813499420) (lf 103915996995733) (lf 103915996995733)) (node (lf 794701) (lf 1053959967663112264) (lf 794701) (lf 794701)) (node (lf 3227925) (lf 7674755343157132083220) (lf 3227925) (lf 3227925))) (node (node (lf 15100797085) (lf 1053967664244621323) (lf 15100797085) (lf 15100797085)) (node (lf 4362592311) (lf 8634085127377715462188) (lf 4362592311) (lf 4362592311)) (node (lf 56631493189671) (lf 1035945570495938646) (lf 56631493189671) (lf 56631493189671)) (node (lf 3342661) (lf 909828290939273254) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 286731) (lf 3244369) (lf 882806693846089776) (lf 286731)) (node (lf 2617548835) (lf 8412417942723020161048) (lf 2617548835) (lf 2617548835)) (node (lf 105565935485086) (lf 819754093328646196) (lf 105565935485086) (lf 105565935485086)) (node (lf 131407143297191) (lf 1117015861346893920) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 352267) (lf 9060286475) (lf 352267) (lf 352267)) (node (lf 12416491657) (lf 8634040080386325397528) (lf 12416491657) (lf 12416491657)) (node (lf 44535120453701) (lf 7896071254737473241142) (lf 44535120453701) (lf 44535120453701)) (node (lf 1080995317913796814) (lf 7010555456314998652936) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 10403094675) (lf 98960878764043) (lf 10403094675) (lf 10403094675)) (node (lf 62125695688749) (lf 8486367050803601473564) (lf 62125695688749) (lf 62125695688749)) (node (lf 101553901350691461298454544) (lf 1035933474257207360) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1720444884563640414) (lf 936849886958714892) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1253513) (lf 131950455947336) (lf 1253513) (lf 1253513)) (node (lf 135802102669463) (lf 819749695282135084) (lf 135802102669463) (lf 135802102669463)) (node (lf 1843297) (lf 1117021358502264904) (lf 1843297) (lf 1843297)) (node (lf 3227941) (lf 855785094336987158) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1597579) (lf 3391845) (lf 1071961177267748926) (lf 1597579)) (node (lf 55528894275619) (lf 9150359763266782461976) (lf 55528894275619) (lf 55528894275619)) (node (lf 106115557171377) (lf 864790092957876276) (lf 106115557171377) (lf 106115557171377)) (node (lf 1630363545429098570) (lf 1080992561886003306) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 774704907278172292) (lf 83567984181259) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 8633859947400709554314) (lf 1035911485635477528) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1053955576127045770) (lf 963870381587398710) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16175177937) (lf 7453367386077380771848) (lf 16175177937) (lf 16175177937))) (node (node (lf 12147925139) (lf 1116991672695062580) (lf 12147925139) (lf 12147925139)) (node (lf 16174686381) (lf 1026906483658948636) (lf 16174686381) (lf 16174686381)) (node (lf 12618104419007622332438) (lf 9150593972437638709312) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3293443) (lf 6493992585651732906004) (lf 3293443) (lf 3293443))) (node (node (lf 12684861595) (lf 131950455947340) (lf 12684861595) (lf 12684861595)) (node (lf 136901614297269) (lf 8855301941074556616748) (lf 136901614297269) (lf 136901614297269)) (node (lf 6913024067) (lf 1117015860944044108) (lf 6913024067) (lf 6913024067)) (node (lf 3178801) (lf 7674611231267590848538) (lf 3178801) (lf 3178801)))) (node (node (node (lf 9463472261) (lf 3285391) (lf 7674755366246876266558) (lf 9463472261)) (node (lf 11611185285) (lf 8412535036313332006936) (lf 11611185285) (lf 11611185285)) (node (lf 13624713411) (lf 1116991671688069172) (lf 13624713411) (lf 13624713411)) (node (lf 1062978719843958954) (lf 7010429355525432049672) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 1302663) (lf 85767007469579) (lf 1302663) (lf 1302663)) (node (lf 130303739125901) (lf 8633850931400998748188) (lf 130303739125901) (lf 130303739125901)) (node (lf 5302214727) (lf 8486511180285328752694) (lf 5302214727) (lf 5302214727)) (node (lf 2023543) (lf 828743704692031500) (lf 2023543) (lf 2023543))) (node (node (lf 47832446984211) (lf 100064014286859) (lf 47832446984211) (lf 47832446984211)) (node (lf 12282388643) (lf 8855446047466539712540) (lf 12282388643) (lf 12282388643)) (node (lf 16711868569) (lf 1116998269160849472) (lf 16711868569) (lf 16711868569)) (node (lf 3244301) (lf 7674638249566820237332) (lf 3244301) (lf 3244301))) (node (node (lf 1302683) (lf 1026943869403299936) (lf 1302683) (lf 1302683)) (node (lf 172627486720042) (lf 1053936877918847020) (lf 172627486720042) (lf 172627486720042)) (node (lf 195719848542244) (lf 8412724221582542372950) (lf 195719848542244) (lf 195719848542244)) (node (lf 3473723) (lf 8781505953182282924068) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1237127) (lf 3424633) (lf 1237127) (lf 1237127)) (node (lf 12282290339) (lf 1008889885857742872) (lf 12282290339) (lf 12282290339)) (node (lf 56629748359235) (lf 8634103146174271488052) (lf 56629748359235) (lf 56629748359235)) (node (lf 69826572574799) (lf 6125057697579801018376) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 11879456909) (lf 94567328710700) (lf 11879456909) (lf 11879456909)) (node (lf 4228243499) (lf 7084369465202851627036) (lf 4228243499) (lf 4228243499)) (node (lf 8781650092566125297862) (lf 1053942376819408950) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16577650871) (lf 7305649320498383061004) (lf 16577650871) (lf 16577650871))) (node (node (lf 1253401) (lf 1116998268757737483) (lf 1253401) (lf 1253401)) (node (lf 846777897163571364) (lf 1080949680932519964) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 1826911) (lf 1026943867054456904) (lf 1826911) (lf 1826911)) (node (lf 3211543) (lf 7305604289999667413014) (lf 3211543) (lf 3211543))) (node (node (lf 12953297049) (lf 1080990363466727526) (lf 12953297049) (lf 12953297049)) (node (lf 35738356211759) (lf 8634103141776224976940) (lf 35738356211759) (lf 35738356211759)) (node (lf 13208400242012121219110) (lf 1080981566769725526) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3260743) (lf 7305766428382346068006) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 548899) (lf 3178845) (lf 7305766433879904206896) (lf 548899)) (node (lf 6644097059) (lf 9150287705672744402968) (lf 6644097059) (lf 6644097059)) (node (lf 175926223028272) (lf 8855256909476329340980) (lf 175926223028272) (lf 175926223028272)) (node (lf 16711999717) (lf 1035953267077333092) (lf 16711999717) (lf 16711999717))) (node (node (lf 1400971) (lf 125353386082315) (lf 1400971) (lf 1400971)) (node (lf 1450121) (lf 8486511163792654336024) (lf 1450121) (lf 1450121)) (node (lf 1477224663142154308) (lf 8633941017687197483062) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 1080995317645164718) (lf 855785093397463048) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 12013756563) (lf 98965375254580) (lf 12013756563) (lf 12013756563)) (node (lf 62125695672337) (lf 864776898818342940) (lf 62125695672337) (lf 62125695672337)) (node (lf 123159329751184) (lf 105561572606016) (lf 123159329751184) (lf 123159329751184)) (node (lf 17249018097) (lf 8781505939988143390732) (lf 17249018097) (lf 17249018097))) (node (node (lf 87421711769747) (lf 8456306699) (lf 87421711769747) (lf 87421711769747)) (node (lf 105015642742935) (lf 8486322023603420708908) (lf 105015642742935) (lf 105015642742935)) (node (lf 17248821471) (lf 136347898544200) (lf 17248821471) (lf 17248821471)) (node (lf 3227943) (lf 999900282413105174) (lf 3227943) (lf 3227943)))) (node (node (node (lf 7158066364012550996100) (lf 3539301) (lf 999906881764573252) (lf 7158066364012550996100)) (node (lf 55528894275589) (lf 810731500642664472) (lf 55528894275589) (lf 55528894275589)) (node (lf 141300197695665) (lf 1026919677798449204) (lf 141300197695665) (lf 141300197695665)) (node (lf 13355938164155175485482) (lf 6051162634893771505672) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 385035) (lf 1035911486239457304) (lf 385035) (lf 385035)) (node (lf 1417261) (lf 9150666008041444212760) (lf 1417261) (lf 1417261)) (node (lf 5167996997) (lf 1053942375476985910) (lf 5167996997) (lf 5167996997)) (node (lf 16174948529) (lf 7453376393276635529224) (lf 16174948529) (lf 16174948529))) (node (node (lf 10268876933) (lf 864791188308672523) (lf 10268876933) (lf 10268876933)) (node (lf 16174817457) (lf 1116978477548535836) (lf 16174817457) (lf 16174817457)) (node (lf 14967038103) (lf 8855464081656258527296) (lf 14967038103) (lf 14967038103)) (node (lf 3482023) (lf 7674584206371291693076) (lf 3482023) (lf 3482023))) (node (node (lf 10537312397) (lf 136348770959436) (lf 10537312397) (lf 10537312397)) (node (lf 12416639129) (lf 963864884029227052) (lf 12416639129) (lf 12416639129)) (node (lf 15772459235) (lf 1080989262411497548) (lf 15772459235) (lf 15772459235)) (node (lf 3375413) (lf 7674701303260138422298) (lf 3375413) (lf 3375413)))) (node (node (node (lf 10000375941) (lf 3408241) (lf 8191246189211708604484) (lf 10000375941)) (node (lf 15369281669) (lf 9150404799263056248856) (lf 15369281669) (lf 15369281669)) (node (lf 15235375299) (lf 8486466143189543338036) (lf 15235375299) (lf 15235375299)) (node (lf 15906726061) (lf 8191020976244990836744) (lf 15906726061) (lf 15906726061))) (node (node (lf 1695903) (lf 1008892087766876188) (lf 1695903) (lf 1695903)) (node (lf 6936768500368374268044) (lf 6715425576528734748700) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 7449731143) (lf 1008906380545622070) (lf 7449731143) (lf 7449731143)) (node (lf 8121147447) (lf 7453151215494289850380) (lf 8121147447) (lf 8121147447))) (node (node (lf 84023517546408279781031942) (lf 105562445021248) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 29140480991253) (lf 8634103132980131954716) (lf 29140480991253) (lf 29140480991253)) (node (lf 16711950489) (lf 126450682921032) (lf 16711950489) (lf 16711950489)) (node (lf 3162383) (lf 999900282278887444) (lf 3162383) (lf 3162383))) (node (node (lf 10671579287) (lf 1053965465221333003) (lf 10671579287) (lf 10671579287)) (node (lf 12953559221) (lf 8412679162496524402732) (lf 12953559221) (lf 12953559221)) (node (lf 15369789637) (lf 8486529212276024311894) (lf 15369789637) (lf 15369789637)) (node (lf 3408193) (lf 8781541981979301953572) (lf 3408193) (lf 3408193)))) (node (node (node (lf 40133852209157) (lf 3539321) (lf 40133852209157) (lf 40133852209157)) (node (lf 15503646887) (lf 1116976278525247512) (lf 15503646887) (lf 15503646887)) (node (lf 98530627489893313900199942) (lf 8634112153373526245428) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 61030076833839) (lf 7010501413119470108680) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 14026940553) (lf 1008900880973791243) (lf 14026940553) (lf 14026940553)) (node (lf 11879702699) (lf 8264961085922410414108) (lf 11879702699) (lf 11879702699)) (node (lf 53331750412361) (lf 105558217130048) (lf 53331750412361) (lf 53331750412361)) (node (lf 25233924214) (lf 8191102043237306908684) (lf 25233924214) (lf 25233924214))) (node (node (lf 153933305774088) (lf 9060319304) (lf 153933305774088) (lf 153933305774088)) (node (lf 846777897163456660) (lf 810742495758942252) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 69825498701855) (lf 1117015860944044104) (lf 69825498701855) (lf 69825498701855)) (node (lf 3326231) (lf 7305649325995941199894) (lf 3326231) (lf 3326231))) (node (node (lf 15101075613) (lf 1117021359777448042) (lf 15101075613) (lf 15101075613)) (node (lf 4228309039) (lf 8634112148975479734316) (lf 4228309039) (lf 4228309039)) (node (lf 15504007367) (lf 8855464099248444571744) (lf 15504007367) (lf 15504007367)) (node (lf 3424585) (lf 7674737338654227218470) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 1204357) (lf 3318163) (lf 7674737344151785357360) (lf 1204357)) (node (lf 11476983971) (lf 774702703623634968) (lf 11476983971) (lf 11476983971)) (node (lf 106115691421873) (lf 864790089602433076) (lf 106115691421873) (lf 106115691421873)) (node (lf 2040039) (lf 9150666049822886068324) (lf 2040039) (lf 2040039))) (node (node (lf 81000833945388945089052676) (lf 819738704125280280) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 7181017131) (lf 8486529178191163850776) (lf 7181017131) (lf 7181017131)) (node (lf 1663051) (lf 100060658991158) (lf 1663051) (lf 1663051)) (node (lf 202317723713616) (lf 999900281473581064) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 29139004465171) (lf 1008905279020367883) (lf 29139004465171) (lf 29139004465171)) (node (lf 11216124835161333678096) (lf 1026906483658915868) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 131956429430928) (lf 8634040102376557953088) (lf 131956429430928) (lf 131956429430928)) (node (lf 17248952513) (lf 8191246158425383026700) (lf 17248952513) (lf 17248952513))) (node (node (lf 711654513434574986) (lf 123151745384455) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 9076653869361651925158) (lf 819749698637578284) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1843409) (lf 1053959967663112268) (lf 1843409) (lf 1843409)) (node (lf 3162411) (lf 7305793441184017317910) (lf 3162411) (lf 3162411)))) (node (node (node (lf 2483101701) (lf 3457383) (lf 1071965575314260038) (lf 2483101701)) (node (lf 10773348927598900822020) (lf 8412526029114077249560) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1597507) (lf 1116991671688036404) (lf 1597507) (lf 1597507)) (node (lf 130307900137643) (lf 7010393326728413020168) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 1187979) (lf 1116976279800709144) (lf 1187979) (lf 1187979)) (node (lf 26941055082509) (lf 6715389547731715719196) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436448781) (lf 8265105215404137693238) (lf 5436448781) (lf 5436448781)) (node (lf 811091) (lf 8191291192222633558024) (lf 811091) (lf 811091))) (node (node (lf 12147990677) (lf 1008906378532012043) (lf 12147990677) (lf 12147990677)) (node (lf 3691421747) (lf 8486466129995403804700) (lf 3691421747) (lf 3691421747)) (node (lf 135804653068487) (lf 8855473088855513284672) (lf 135804653068487) (lf 135804653068487)) (node (lf 3178761) (lf 7674593213570546450452) (lf 3178761) (lf 3178761))) (node (node (lf 846763051944411276) (lf 1008923973335646294) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 106115288703129) (lf 1053936877918814252) (lf 106115288703129) (lf 106115288703129)) (node (lf 15504007363) (lf 1117019159478976588) (lf 15504007363) (lf 15504007363)) (node (lf 3522869) (lf 828755800930730020) (lf 3522869) (lf 3522869)))) (node (node (node (lf 13221666949) (lf 3506545) (lf 7674755370644922777670) (lf 13221666949)) (node (lf 8412526040113556504708) (lf 8265006119719660945432) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 55530505183301) (lf 963869284760207412) (lf 55530505183301) (lf 55530505183301)) (node (lf 1080994218402152620) (lf 7010438362724686807048) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 1140957193) (lf 1053928081825431563) (lf 1140957193) (lf 1140957193)) (node (lf 8707709974640019669132) (lf 7896017197248293535772) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14966989007) (lf 9150611981338590085174) (lf 14966989007) (lf 14966989007)) (node (lf 7986798679) (lf 6051207673089068548108) (lf 7986798679) (lf 7986798679))) (node (node (lf 118209782161559) (lf 1008911878976176192) (lf 118209782161559) (lf 118209782161559)) (node (lf 169328347742228) (lf 8634112140179386712092) (lf 169328347742228) (lf 169328347742228)) (node (lf 1818778) (lf 8456339528) (lf 1818778) (lf 1818778)) (node (lf 3293455) (lf 7305793440084505690132) (lf 3293455) (lf 3293455))) (node (node (lf 14966579351) (lf 1117015860944044043) (lf 14966579351) (lf 14966579351)) (node (lf 12685058205) (lf 9150548925446248644652) (lf 12685058205) (lf 12685058205)) (node (lf 15906676901) (lf 1026938371241181270) (lf 15906676901) (lf 15906676901)) (node (lf 3547567) (lf 7305703377987562766374) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9740205138888510980100) (lf 3359103) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1368229) (lf 1035911484024651800) (lf 1368229) (lf 1368229)) (node (lf 98531217821735768159698950) (lf 8855491096656953032756) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 110621361578709332299202606) (lf 828753600028393480) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1204243) (lf 1116987274916986924) (lf 1204243) (lf 1204243)) (node (lf 11745452199) (lf 8855256896282189807644) (lf 11745452199) (lf 11745452199)) (node (lf 44535388905489) (lf 1035933474257174592) (lf 44535388905489) (lf 44535388905489)) (node (lf 2105593) (lf 8191120057635816423436) (lf 2105593) (lf 2105593))) (node (node (lf 1253527) (lf 117656804573256) (lf 1253527) (lf 1253527)) (node (lf 65424633159703) (lf 8412526040109193527340) (lf 65424633159703) (lf 65424633159703)) (node (lf 105785658228184424395685918) (lf 1080989262411497544) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3162395) (lf 7305658333195195957270) (lf 3162395) (lf 3162395))) (node (node (lf 15101075601) (lf 136348502573176) (lf 15101075601) (lf 15101075601)) (node (lf 8523341855) (lf 8855491092258906521644) (lf 8523341855) (lf 8523341855)) (node (lf 16040911015) (lf 8855473106447699329120) (lf 16040911015) (lf 16040911015)) (node (lf 3195211) (lf 891813892698193962) (lf 3195211) (lf 3195211)))))) (node (node (node (node (node (lf 286725) (lf 3391821) (lf 7674728333653995716650) (lf 286725)) (node (lf 1008911880251703440) (lf 702645109585575960) (lf 1008911880251703440) (lf 1008911880251703440)) (node (lf 864796144030826654) (lf 1116987274044571692) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 127008828350631) (lf 1053965466563592288) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1138699) (lf 3539327) (lf 1138699) (lf 1138699)) (node (lf 1368201) (lf 8265105198911463276568) (lf 1368201) (lf 1368201)) (node (lf 1035945575395639430) (lf 1116991672091082804) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 132507192058031) (lf 7231889363602151653384) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 5570224147) (lf 864790088797028363) (lf 5570224147) (lf 5570224147)) (node (lf 16040583343) (lf 7896071240443822080028) (lf 16040583343) (lf 16040583343)) (node (lf 101553310987325458780586000) (lf 963875879145537600) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1941693) (lf 882806691430170636) (lf 1941693) (lf 1941693))) (node (node (lf 1253525) (lf 125353654517832) (lf 1253525) (lf 1253525)) (node (lf 105015777091751) (lf 810742499382820908) (lf 105015777091751) (lf 105015777091751)) (node (lf 14967038159) (lf 1117019159478976584) (lf 14967038159) (lf 14967038159)) (node (lf 3326235) (lf 828759098526138390) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1597575) (lf 3490145) (lf 909831590682116158) (lf 1597575)) (node (lf 8338730055520019054755) (lf 8486276976612030644248) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12953575601) (lf 8633941016587685855284) (lf 12953575601) (lf 12953575601)) (node (lf 136355549855972) (lf 1080990362862747750) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 702640716170477700) (lf 83572212432920) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 129204227498147) (lf 8634112137980363456536) (lf 129204227498147) (lf 129204227498147)) (node (lf 129206509461699) (lf 1080963973643829302) (lf 129206509461699) (lf 129206509461699)) (node (lf 17248952559) (lf 8191210127429340741640) (lf 17248952559) (lf 17248952559))) (node (node (lf 10268876947) (lf 1053941275965161483) (lf 10268876947) (lf 10268876947)) (node (lf 16174686383) (lf 85770363273244) (lf 16174686383) (lf 16174686383)) (node (lf 1761367) (lf 8486511185782886891584) (lf 1761367) (lf 1761367)) (node (lf 3195139) (lf 7674521155976508391444) (lf 3195139) (lf 3195139))) (node (node (lf 1946329101) (lf 126450682920971) (lf 1946329101) (lf 1946329101)) (node (lf 106115288719541) (lf 8412580083304722071596) (lf 106115288719541) (lf 106115288719541)) (node (lf 6778806339) (lf 1035951066443415628) (lf 6778806339) (lf 6778806339)) (node (lf 3440941) (lf 828753601236353050) (lf 3440941) (lf 3440941)))) (node (node (node (lf 2483200005) (lf 3539307) (lf 7674728344649111994430) (lf 2483200005)) (node (lf 125905692565667) (lf 810731504266543128) (lf 125905692565667) (lf 125905692565667)) (node (lf 5570617411) (lf 1035926877187440692) (lf 5570617411) (lf 5570617411)) (node (lf 1071986469458690250) (lf 6124985639985762959368) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 1302667) (lf 85766739034123) (lf 1302667) (lf 1302667)) (node (lf 97318390292621) (lf 8264916049926136627228) (lf 97318390292621) (lf 97318390292621)) (node (lf 5436465223) (lf 9150548930943806783542) (lf 5436465223) (lf 5436465223)) (node (lf 2023603) (lf 6124985642184786214924) (lf 2023603) (lf 2023603))) (node (node (lf 30238650343447) (lf 1053942377691824182) (lf 30238650343447) (lf 30238650343447)) (node (lf 12282405043) (lf 8412724189696705167388) (lf 12282405043) (lf 12282405043)) (node (lf 2040023) (lf 1053947874377547840) (lf 2040023) (lf 2040023)) (node (lf 3326217) (lf 828759098391920660) (lf 3326217) (lf 3326217))) (node (node (lf 4228112407) (lf 1117010364392734806) (lf 4228112407) (lf 4228112407)) (node (lf 16711688377) (lf 1008900880974053420) (lf 16711688377) (lf 16711688377)) (node (lf 1876069) (lf 1117024657037197388) (lf 1876069) (lf 1876069)) (node (lf 3359035) (lf 891813892295540772) (lf 3359035) (lf 3359035)))) (node (node (node (lf 319495) (lf 3252619) (lf 319495) (lf 319495)) (node (lf 10847144912192639614982) (lf 9150449835259330035736) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 125357547602052) (lf 9150593965840568942644) (lf 125357547602052) (lf 125357547602052)) (node (lf 62129856929839) (lf 828747002958528520) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 5436219409) (lf 810742494416699403) (lf 5436219409) (lf 5436219409)) (node (lf 4228259887) (lf 8855247889082935050268) (lf 4228259887) (lf 4228259887)) (node (lf 14966972615) (lf 1035927978309894198) (lf 14966972615) (lf 14966972615)) (node (lf 16712130743) (lf 7674521151578461880332) (lf 16712130743) (lf 16712130743))) (node (node (lf 7896026202252887867526) (lf 1053947873035026443) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 99517816152213) (lf 9150638988642703196188) (lf 99517816152213) (lf 99517816152213)) (node (lf 794653) (lf 1080981565829988424) (lf 794653) (lf 794653)) (node (lf 3277077) (lf 8191291198819703324692) (lf 3277077) (lf 3277077))) (node (node (lf 12953313433) (lf 1117018060974129252) (lf 12953313433) (lf 12953313433)) (node (lf 4362592303) (lf 8855446056262632734764) (lf 4362592303) (lf 4362592303)) (node (lf 61029808136231) (lf 8855491115348650704982) (lf 61029808136231) (lf 61029808136231)) (node (lf 3162439) (lf 936849888703545382) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 548875) (lf 3293521) (lf 891813893100847152) (lf 548875)) (node (lf 2885984291) (lf 8486204919017992585240) (lf 2885984291) (lf 2885984291)) (node (lf 864796144030826654) (lf 7896026217641687826484) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 135805189808295) (lf 8634112179761805312100) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 614411) (lf 9060319243) (lf 614411) (lf 614411)) (node (lf 1515685) (lf 8855401009271242670104) (lf 1515685) (lf 1515685)) (node (lf 40136939708425) (lf 8265006136212335362102) (lf 40136939708425) (lf 40136939708425)) (node (lf 1080995317913796782) (lf 7231916385199915925512) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 12013707411) (lf 98965375221812) (lf 12013707411) (lf 12013707411)) (node (lf 62126769446959) (lf 8633941003393546321948) (lf 62126769446959) (lf 62126769446959)) (node (lf 132506252353743) (lf 1053947873035124800) (lf 132506252353743) (lf 132506252353743)) (node (lf 1720444884563640382) (lf 1071957875780075532) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1515673) (lf 136348502523976) (lf 1515673) (lf 1515673)) (node (lf 105015642841255) (lf 7896026213243641315372) (lf 105015642841255) (lf 105015642841255)) (node (lf 6510338129) (lf 128651317035080) (lf 6510338129) (lf 6510338129)) (node (lf 3309861) (lf 882806692101259286) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1335443) (lf 3424613) (lf 891820490707484740) (lf 1335443)) (node (lf 29140078338053) (lf 774702707247513624) (lf 29140078338053) (lf 29140078338053)) (node (lf 12953559225) (lf 98961147363380) (lf 12953559225) (lf 12953559225)) (node (lf 1630363545429098538) (lf 1117021358905032810) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 253969) (lf 963853892201398296) (lf 253969) (lf 253969)) (node (lf 1053937981860438154) (lf 8855491081263790243864) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 44535388921925) (lf 1008906378532192310) (lf 44535388921925) (lf 44535388921925)) (node (lf 16175177905) (lf 7674728314962298044424) (lf 16175177905) (lf 16175177905))) (node (node (lf 99516339658901) (lf 1116991671687872523) (lf 99516339658901) (lf 99516339658901)) (node (lf 106114751766673) (lf 1035913683047907356) (lf 106114751766673) (lf 106114751766673)) (node (lf 12618104422856248573974) (lf 1008911878103760960) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3318163) (lf 828752501322055700) (lf 3318163) (lf 3318163))) (node (node (lf 86322065875085) (lf 131948912148491) (lf 86322065875085) (lf 86322065875085)) (node (lf 12953526455) (lf 9150449846254446313516) (lf 12953526455) (lf 12953526455)) (node (lf 6913024035) (lf 123153758814284) (lf 6913024035) (lf 6913024035)) (node (lf 3211569) (lf 909828290133966874) (lf 3211569) (lf 3211569)))) (node (node (node (lf 10000343173) (lf 3309935) (lf 8781587032269226901566) (lf 10000343173)) (node (lf 15369347237) (lf 8486322012608304431128) (lf 15369347237) (lf 15369347237)) (node (lf 15235326147) (lf 98964502839348) (lf 15235326147) (lf 15235326147)) (node (lf 1071985919098699946) (lf 7231790284410349322248) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1433735) (lf 963856091224653852) (lf 1433735) (lf 1433735)) (node (lf 130304007577741) (lf 8855211860285916020764) (lf 130304007577741) (lf 130304007577741)) (node (lf 6375989323) (lf 8634085132875273601078) (lf 6375989323) (lf 6375989323)) (node (lf 8523817079) (lf 7010429357724455305228) (lf 8523817079) (lf 8523817079))) (node (node (lf 84022336846697872777953286) (lf 105562176553024) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12282388627) (lf 9150593952646429409308) (lf 12282388627) (lf 12282388627)) (node (lf 2040033) (lf 117653516157000) (lf 2040033) (lf 2040033)) (node (lf 3260685) (lf 855785094202769428) (lf 3260685) (lf 3260685))) (node (node (lf 1302679) (lf 1026943867054456843) (lf 1302679) (lf 1302679)) (node (lf 172627486720026) (lf 1080958476085723180) (lf 172627486720026) (lf 172627486720026)) (node (lf 1603336999258325028) (lf 8486511197877514797142) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3522875) (lf 7305793448880598712356) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1368199) (lf 3449251) (lf 1368199) (lf 1368199)) (node (lf 15503515811) (lf 1035911484024619032) (lf 15503515811) (lf 15503515811)) (node (lf 47834058006599) (lf 8855464075059188760628) (lf 47834058006599) (lf 47834058006599)) (node (lf 69826572574767) (lf 6272631650169745866760) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 14026940557) (lf 94567060308012) (lf 14026940557) (lf 14026940557)) (node (lf 4228243495) (lf 819740898920677404) (lf 4228243495) (lf 4228243495)) (node (lf 1712209) (lf 9150666024534118629430) (lf 1712209) (lf 1712209)) (node (lf 1117028512710705334) (lf 6272640659568023879692) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 13745439023113) (lf 1116998270033264704) (lf 13745439023113) (lf 13745439023113)) (node (lf 846777897163571348) (lf 1116978477951549468) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 69825498701911) (lf 1035951066443415624) (lf 69825498701911) (lf 69825498701911)) (node (lf 3227927) (lf 6272631657866327261206) (lf 3227927) (lf 3227927))) (node (node (lf 15100780697) (lf 1117019160485757030) (lf 15100780697) (lf 15100780697)) (node (lf 35738356211743) (lf 8855464070661142249516) (lf 35738356211743) (lf 35738356211743)) (node (lf 13208400238163494748198) (lf 1117010363788755030) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3293511) (lf 8781505954281794551846) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162463) (lf 8781505959779352690736) (lf 77978150488493595035746308)) (node (lf 11476967587) (lf 702645113209454616) (lf 11476967587) (lf 11476967587)) (node (lf 21475369022) (lf 9150404814656219037748) (lf 21475369022) (lf 21475369022)) (node (lf 1892581) (lf 8855491123045232099428) (lf 1892581) (lf 1892581))) (node (node (lf 1663115) (lf 126452897726475) (lf 1663115) (lf 1663115)) (node (lf 1515657) (lf 8855446045267516456984) (lf 1515657) (lf 1515657)) (node (lf 1477220814650114056) (lf 8855301946572114755638) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 1076488969238724782) (lf 882806691161735176) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 801725406134829203) (lf 963869285364187188) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 62126769446929) (lf 85767007830044) (lf 62126769446929) (lf 62126769446929)) (node (lf 131955422773392) (lf 8265105220901695832128) (lf 131955422773392) (lf 131955422773392)) (node (lf 17249018081) (lf 7305793435686459179020) (lf 17249018081) (lf 17249018081))) (node (node (lf 10671595675) (lf 9329164360) (lf 10671595675) (lf 10671595675)) (node (lf 135802505322663) (lf 8633895976193365557292) (lf 135802505322663) (lf 135802505322663)) (node (lf 1843423) (lf 1008923970718318668) (lf 1843423) (lf 1843423)) (node (lf 3260711) (lf 7231979443291280621590) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1089541) (lf 3359079) (lf 1071964475802632260) (lf 1089541)) (node (lf 10773132750418740527108) (lf 810731500911099928) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 17248559289) (lf 1035926877187407924) (lf 17248559289) (lf 17248559289)) (node (lf 131407546245347) (lf 6272523563778688778248) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 385055) (lf 1053925884748972056) (lf 385055) (lf 385055)) (node (lf 26941055131685) (lf 1080947481909264408) (lf 26941055131685) (lf 26941055131685)) (node (lf 42336231399437) (lf 1080963973643862070) (lf 42336231399437) (lf 42336231399437)) (node (lf 9445818464107209818288) (lf 7674737322161552801800) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 12147957909) (lf 100064618414134) (lf 12147957909) (lf 12147957909)) (node (lf 16174686353) (lf 85770363306012) (lf 16174686353) (lf 16174686353)) (node (lf 16577650887) (lf 9150611986836148224064) (lf 16577650887) (lf 16577650887)) (node (lf 3514795) (lf 828753600833699860) (lf 3514795) (lf 3514795))) (node (node (lf 12684861589) (lf 8456339463) (lf 12684861589) (lf 12684861589)) (node (lf 16711622839) (lf 1008900880974020652) (lf 16711622839) (lf 16711622839)) (node (lf 15369789635) (lf 1117018059967332428) (lf 15369789635) (lf 15369789635)) (node (lf 3391797) (lf 7305793443383040573466) (lf 3391797) (lf 3391797)))) (node (node (node (lf 11074117765) (lf 3441009) (lf 8781541999571487998020) (lf 11074117765)) (node (lf 125906229502117) (lf 819738703521300504) (lf 125906229502117) (lf 125906229502117)) (node (lf 1017924579749298371) (lf 8634040095779488186420) (lf 1017924579749298371) (lf 1017924579749298371)) (node (lf 16175177957) (lf 8781316786604770230280) (lf 16175177957) (lf 16175177957))) (node (node (lf 1695919) (lf 1026906483658555403) (lf 1695919) (lf 1695919)) (node (lf 8707709976289488486564) (lf 7084360458003596869660) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 7449862223) (lf 8486529194683838267446) (lf 7449862223) (lf 7449862223)) (node (lf 8523800679) (lf 7674512144379207122956) (lf 8523800679) (lf 8523800679))) (node (node (lf 100615582834835) (lf 963875882433953856) (lf 100615582834835) (lf 100615582834835)) (node (lf 169328347856932) (lf 8855464061865049227292) (lf 169328347856932) (lf 169328347856932)) (node (lf 136354475983000) (lf 128649974612040) (lf 136354475983000) (lf 136354475983000)) (node (lf 3211535) (lf 1071957876316946452) (lf 3211535) (lf 3211535))) (node (node (lf 12819095707) (lf 1080987064931844192) (lf 12819095707) (lf 12819095707)) (node (lf 12953559213) (lf 8486466138791496826924) (lf 12953559213) (lf 12953559213)) (node (lf 15369789605) (lf 8634103164865969160278) (lf 15369789605) (lf 15369789605)) (node (lf 3440961) (lf 828755801064947750) (lf 3440961) (lf 3440961)))) (node (node (node (lf 40133852274697) (lf 3187075) (lf 40133852274697) (lf 40133852274697)) (node (lf 8486322024707295297670) (lf 83571340017688) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 98531217785703672605851654) (lf 8855473082258443518004) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 69826438324303) (lf 7231862342004387381256) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1450129) (lf 1026915282100977708) (lf 1450129) (lf 1450129)) (node (lf 11879702695) (lf 8412535038512355262492) (lf 11879702695) (lf 11879702695)) (node (lf 62127843434569) (lf 963875879145504832) (lf 62127843434569) (lf 62127843434569)) (node (lf 25233924214) (lf 828755799320117260) (lf 25233924214) (lf 25233924214))) (node (node (lf 10268893333) (lf 5100863499) (lf 10268893333) (lf 10268893333)) (node (lf 1499191) (lf 810742496027377708) (lf 1499191) (lf 1499191)) (node (lf 69825364418591) (lf 123153758814280) (lf 69825364418591) (lf 69825364418591)) (node (lf 3408153) (lf 7674584207470803320854) (lf 3408153) (lf 3408153))) (node (node (lf 12953264273) (lf 128651317035019) (lf 12953264273) (lf 12953264273)) (node (lf 4228309023) (lf 8855473077860397006892) (lf 4228309023) (lf 4228309023)) (node (lf 15504007335) (lf 9150612004428334268512) (lf 15504007335) (lf 15504007335)) (node (lf 3457353) (lf 8191246172719034187814) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 1335429) (lf 3342687) (lf 8191246178216592326704) (lf 1335429)) (node (lf 12013854883) (lf 774702703892070424) (lf 12013854883) (lf 12013854883)) (node (lf 12953575613) (lf 7896071253637961613364) (lf 12953575613) (lf 12953575613)) (node (lf 16712081637) (lf 1080989263351119972) (lf 16712081637) (lf 16712081637))) (node (node (lf 81000834017446539126980612) (lf 864774700399067160) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7181033515) (lf 8634103130781108699160) (lf 7181033515) (lf 7181033515)) (node (lf 12175202411205714526218) (lf 1008906378532159542) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 202317723713584) (lf 1071957875511640072) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 29139004497941) (lf 1008905281906409524) (lf 29139004497941) (lf 29139004497941)) (node (lf 11879702701) (lf 1035913683047874588) (lf 11879702701) (lf 11879702701)) (node (lf 5839151171) (lf 8855401031261475225664) (lf 5839151171) (lf 5839151171)) (node (lf 17248821441) (lf 8781541968785162420236) (lf 17248821441) (lf 17248821441))) (node (node (lf 1286173) (lf 123154362794060) (lf 1286173) (lf 1286173)) (node (lf 9076653869361651925142) (lf 864785691287486508) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 2105569) (lf 1080981565829988428) (lf 2105569) (lf 2105569)) (node (lf 3195179) (lf 7674728322658879438870) (lf 3195179) (lf 3195179)))) (node (node (node (lf 4630585349) (lf 3359083) (lf 936859785516154954) (lf 4630585349)) (node (lf 10773348927599370608644) (lf 8486313005409049673752) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 4765294659) (lf 98964502806580) (lf 4765294659) (lf 4765294659)) (node (lf 131407411962059) (lf 7231754255613330292744) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1187975) (lf 810733698323546123) (lf 1187975) (lf 1187975)) (node (lf 1351106279510458404) (lf 7084324429206577840156) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 5167947789) (lf 8412679167994082541622) (lf 5167947789) (lf 5167947789)) (node (lf 811059) (lf 8781587002582412951560) (lf 811059) (lf 811059))) (node (node (lf 12147925125) (lf 1026920777309929483) (lf 12147925125) (lf 12147925125)) (node (lf 434227) (lf 8634040082585348653084) (lf 434227) (lf 434227)) (node (lf 122609976533143) (lf 9150620994035402981440) (lf 122609976533143) (lf 122609976533143)) (node (lf 3211529) (lf 6494019607249497178132) (lf 3211529) (lf 3211529))) (node (node (lf 1302559) (lf 1008923970718318603) (lf 1302559) (lf 1302559)) (node (lf 136902151184565) (lf 1080958476085690412) (lf 136902151184565) (lf 136902151184565)) (node (lf 15504007331) (lf 126452293746764) (lf 15504007331) (lf 15504007331)) (node (lf 3359031) (lf 7305676355290286866468) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13221798021) (lf 3539313) (lf 8191264204709729747014) (lf 13221798021)) (node (lf 1368103) (lf 8412580072309605793816) (lf 1368103) (lf 1368103)) (node (lf 55530236715013) (lf 8412724202890844700724) (lf 55530236715013) (lf 55530236715013)) (node (lf 1957999) (lf 7231799291609604079624) (lf 1957999) (lf 1957999))) (node (node (lf 3288473613) (lf 1080949679992307723) (lf 3288473613) (lf 3288473613)) (node (lf 8707709976289488437388) (lf 8264952078723155656732) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16040730831) (lf 1026920779055136822) (lf 16040730831) (lf 16040730831)) (node (lf 7986798647) (lf 6272568601973985820684) (lf 7986798647) (lf 7986798647))) (node (node (lf 118209782145171) (lf 1026926274868150283) (lf 118209782145171) (lf 118209782145171)) (node (lf 103916265447603) (lf 8855473069064303984668) (lf 103916265447603) (lf 103916265447603)) (node (lf 14899822746) (lf 1008923970718318664) (lf 14899822746) (lf 14899822746)) (node (lf 3326223) (lf 7674728321559367811092) (lf 3326223) (lf 3326223))) (node (node (lf 14966841503) (lf 123154363039840) (lf 14966841503) (lf 14966841503)) (node (lf 12684992669) (lf 963864886713696300) (lf 12684992669) (lf 12684992669)) (node (lf 15369543845) (lf 8634112172065223917654) (lf 15369543845) (lf 15369543845)) (node (lf 3178821) (lf 855785095410728998) (lf 3178821) (lf 3178821)))) (node (node (node (lf 9740205143287027277830) (lf 3383707) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 12416589991) (lf 1053925882802569240) (lf 12416589991) (lf 12416589991)) (node (lf 118211393151171) (lf 9150639001836842729524) (lf 118211393151171) (lf 118211393151171)) (node (lf 110621361574202983892762670) (lf 7231871349203642138632) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 1543675923) (lf 94566456066055) (lf 1543675923) (lf 1543675923)) (node (lf 12819226795) (lf 9150404801462079504412) (lf 12819226795) (lf 12819226795)) (node (lf 62128917192781) (lf 1053947873035092032) (lf 62128917192781) (lf 62128917192781)) (node (lf 17249018041) (lf 8781415867995595816972) (lf 17249018041) (lf 17249018041))) (node (node (lf 10268893321) (lf 117653516124171) (lf 10268893321) (lf 10268893321)) (node (lf 11437512784544503578662) (lf 8486313016404165951532) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 12913288357382309134366) (lf 1117018059967332424) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3195163) (lf 6494019608349008805910) (lf 3195163) (lf 3195163))) (node (node (lf 864778000343957648) (lf 136347898544139) (lf 864778000343957648) (lf 864778000343957648)) (node (lf 69823216672815) (lf 9150638997438796218412) (lf 69823216672815) (lf 69823216672815)) (node (lf 16577781959) (lf 9150621011627589025888) (lf 16577781959) (lf 16577781959)) (node (lf 3244363) (lf 909828291207708714) (lf 3244363) (lf 3244363)))))) (node (node (node (node (node (lf 548869) (lf 3178833) (lf 7674737340853250474026) (lf 548869)) (node (lf 1008911880117485712) (lf 702645109854011416) (lf 1008911880117485712) (lf 1008911880117485712)) (node (lf 105565935550638) (lf 7084369478396991160372) (lf 105565935550638) (lf 105565935550638)) (node (lf 135805726941383) (lf 9150666047623862812768) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 106507) (lf 83571943604235) (lf 106507) (lf 106507)) (node (lf 12416589989) (lf 8412679151501408124952) (lf 12416589989) (lf 12416589989)) (node (lf 1035945575865442438) (lf 864791188845625398) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 131407411994831) (lf 7305676339897124077576) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 5570256915) (lf 98960878764039) (lf 5570256915) (lf 5570256915)) (node (lf 1450033) (lf 8265006121918684200988) (lf 1450033) (lf 1450033)) (node (lf 101553901283135817486237712) (lf 1008911876090331200) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 17181802684) (lf 891813890684928012) (lf 17181802684) (lf 17181802684))) (node (node (lf 10268876937) (lf 126452897726536) (lf 10268876937) (lf 10268876937)) (node (lf 105015777091735) (lf 7084369473998944649260) (lf 105015777091735) (lf 105015777091735)) (node (lf 14967038111) (lf 126452293746760) (lf 14967038111) (lf 14967038111)) (node (lf 3178789) (lf 7305703369191469744150) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1204363) (lf 3514795) (lf 936853188446388286) (lf 1204363)) (node (lf 1351717) (lf 8633850929201975492632) (lf 1351717) (lf 1351717)) (node (lf 141300197744817) (lf 8855301945472603127860) (lf 141300197744817) (lf 141300197744817)) (node (lf 1925227) (lf 1117019159881777254) (lf 1925227) (lf 1925227))) (node (node (lf 774698310208405636) (lf 83567984181255) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 129204361715875) (lf 8855473066865280729112) (lf 129204361715875) (lf 129204361715875)) (node (lf 15772278987) (lf 1116992771199664182) (lf 15772278987) (lf 15772278987)) (node (lf 16175194321) (lf 8781505937789120135176) (lf 16175194321) (lf 16175194321))) (node (node (lf 99516339626131) (lf 1080962874132037643) (lf 99516339626131) (lf 99516339626131)) (node (lf 12953460909) (lf 963856087936237596) (lf 12953460909) (lf 12953460909)) (node (lf 52232641372183) (lf 8634085138372831739968) (lf 52232641372183) (lf 52232641372183)) (node (lf 3227907) (lf 7305604288900155785236) (lf 3227907) (lf 3227907))) (node (node (lf 10537361557) (lf 128649974611979) (lf 10537361557) (lf 10537361557)) (node (lf 12416639157) (lf 8486367059599694495788) (lf 12416639157) (lf 12416639157)) (node (lf 6778806307) (lf 1053965465221333068) (lf 6778806307) (lf 6778806307)) (node (lf 3457325) (lf 828755800259641370) (lf 3457325) (lf 3457325)))) (node (node (node (lf 4630683653) (lf 3244399) (lf 7674737351848366751806) (lf 4630683653)) (node (lf 125906229436579) (lf 7084369463003828371480) (lf 125906229436579) (lf 125906229436579)) (node (lf 6644359235) (lf 1053941275965358132) (lf 6644359235) (lf 6644359235)) (node (lf 1071986469458690218) (lf 6493920521460625080328) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 1433739) (lf 85767007469575) (lf 1433739) (lf 1433739)) (node (lf 103915460059301) (lf 8412490002516081475612) (lf 103915460059301) (lf 103915460059301)) (node (lf 6376005711) (lf 963870384271835190) (lf 6376005711) (lf 6376005711)) (node (lf 1859763) (lf 6272559594774731063308) (lf 1859763) (lf 1859763))) (node (node (lf 47830836387863) (lf 1080963975187660854) (lf 47830836387863) (lf 47830836387863)) (node (lf 12148170915) (lf 8486511165991677591580) (lf 12148170915) (lf 12148170915)) (node (lf 1761433) (lf 9150666030031676768320) (lf 1761433) (lf 1761433)) (node (lf 3178765) (lf 7010555462912068419604) (lf 3178765) (lf 3178765))) (node (node (lf 6375596055) (lf 1117010363385823243) (lf 6375596055) (lf 6375596055)) (node (lf 9150449853405433594008) (lf 1026915279751970860) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 55531981545509) (lf 131949851967564) (lf 55531981545509) (lf 55531981545509)) (node (lf 3391803) (lf 936849888569327652) (lf 3391803) (lf 3391803)))) (node (node (node (lf 581639) (lf 3375481) (lf 581639) (lf 581639)) (node (lf 10847144912193109417990) (lf 864774699795087384) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1630279) (lf 1008905281033994292) (lf 1630279) (lf 1630279)) (node (lf 69826572574823) (lf 7231817306008113594376) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 9731940489) (lf 819749693805658123) (lf 9731940489) (lf 9731940489)) (node (lf 7449485359) (lf 9150395794262824747036) (lf 7449485359) (lf 7449485359)) (node (lf 16040714439) (lf 8855491097756464660534) (lf 16040714439) (lf 16040714439)) (node (lf 16577781975) (lf 8781325796003048243212) (lf 16577781975) (lf 16577781975))) (node (node (lf 7896026205551489900678) (lf 1080969471201902599) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 103916265447573) (lf 1053928083168247836) (lf 103916265447573) (lf 103916265447573)) (node (lf 630813) (lf 1117010363385823304) (lf 630813) (lf 630813)) (node (lf 3293461) (lf 8781587009179482718228) (lf 3293461) (lf 3293461))) (node (node (lf 15101075615) (lf 125352782102539) (lf 15101075615) (lf 15101075615)) (node (lf 4362592287) (lf 9150593961442522431532) (lf 4362592287) (lf 4362592287)) (node (lf 65427854647335) (lf 9150639020528540401750) (lf 65427854647335) (lf 65427854647335)) (node (lf 3211591) (lf 999900283486847014) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 286739) (lf 3342673) (lf 936849889374634032) (lf 286739)) (node (lf 2886000675) (lf 8633778871607937433624) (lf 2886000675) (lf 2886000675)) (node (lf 105015575691422) (lf 8264961099116549947444) (lf 105015575691422) (lf 105015575691422)) (node (lf 9076870067985174806694) (lf 8855473108646722584676) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1155211) (lf 117656804573195) (lf 1155211) (lf 1155211)) (node (lf 1351817) (lf 9150548914451132366872) (lf 1351817) (lf 1351817)) (node (lf 44535120453641) (lf 8412580088802280210486) (lf 44535120453641) (lf 44535120453641)) (node (lf 8855513644349823500462) (lf 7305703361494888349704) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10403111059) (lf 98961147199495) (lf 10403111059) (lf 10403111059)) (node (lf 35737416605713) (lf 8855301932278463594524) (lf 35737416605713) (lf 35737416605713)) (node (lf 132506252353681) (lf 1080969471202000960) (lf 132506252353681) (lf 132506252353681)) (node (lf 1720444884563509310) (lf 7305766414088694906892) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1269787) (lf 136348770959432) (lf 1269787) (lf 1269787)) (node (lf 105015642841239) (lf 8264961094718503436332) (lf 105015642841239) (lf 105015642841239)) (node (lf 193520556818512) (lf 1117024657037197384) (lf 193520556818512) (lf 193520556818512)) (node (lf 3162407) (lf 891813891356016662) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1597587) (lf 3457381) (lf 909834889216999492) (lf 1597587)) (node (lf 55528894341157) (lf 6715425574329711493144) (lf 55528894341157) (lf 55528894341157)) (node (lf 12953559217) (lf 963869282075738164) (lf 12953559217) (lf 12953559217)) (node (lf 1630363545428901930) (lf 1117024657439916144) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 647185) (lf 1008889888475185176) (lf 647185) (lf 647185)) (node (lf 1053936882281627786) (lf 9150638986443679940632) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 5436448843) (lf 1026920777310109750) (lf 5436448843) (lf 5436448843)) (node (lf 17248952529) (lf 8191237149027105013768) (lf 17248952529) (lf 17248952529))) (node (node (lf 10537345173) (lf 1116991672963498036) (lf 10537345173) (lf 10537345173)) (node (lf 132504104607917) (lf 1053928081825824796) (lf 132504104607917) (lf 132504104607917)) (node (lf 14967038151) (lf 8486529200181396406336) (lf 14967038151) (lf 14967038151)) (node (lf 3350935) (lf 7010501419716539875348) (lf 3350935) (lf 3350935))) (node (node (lf 103914386186389) (lf 131950724382796) (lf 103914386186389) (lf 103914386186389)) (node (lf 106115288719513) (lf 864785694911365164) (lf 106115288719513) (lf 106115288719513)) (node (lf 7181459523) (lf 1035953265466703948) (lf 7181459523) (lf 7181459523)) (node (lf 3244337) (lf 936849887898239002) (lf 3244337) (lf 3244337)))) (node (node (node (lf 11074084997) (lf 3342703) (lf 7453376426261984362564) (lf 11074084997)) (node (lf 12148056197) (lf 8633895965198249279512) (lf 12148056197) (lf 12148056197)) (node (lf 13624729795) (lf 8265105214304626065460) (lf 13624729795) (lf 13624729795)) (node (lf 16175177963) (lf 7305577260705321746440) (lf 16175177963) (lf 16175177963))) (node (node (lf 1695879) (lf 1008892084880637959) (lf 1695879) (lf 1695879)) (node (lf 103915460010125) (lf 9150359765465805717532) (lf 103915460010125) (lf 103915460010125)) (node (lf 7449731147) (lf 8855446061760190873654) (lf 7449731147) (lf 7449731147)) (node (lf 8121147495) (lf 7231790286609372577804) (lf 8121147495) (lf 8121147495))) (node (node (lf 84023517438318590189256710) (lf 105558217064455) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 819754100241744018) (lf 1008892086894460956) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 1843353) (lf 123151745384520) (lf 1843353) (lf 1843353)) (node (lf 3293453) (lf 891813891221798932) (lf 3293453) (lf 3293453))) (node (node (lf 1564831) (lf 1035951068658057312) (lf 1564831) (lf 1564831)) (node (lf 172627486654490) (lf 1116987273641558060) (lf 172627486654490) (lf 172627486654490)) (node (lf 1603336999258325028) (lf 9150593984532266614870) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3350935) (lf 7674728330355460833316) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1630343) (lf 3473785) (lf 1630343) (lf 1630343)) (node (lf 12282355879) (lf 1053925882802536472) (lf 12282355879) (lf 12282355879)) (node (lf 56630687899719) (lf 9150611980239078457396) (lf 56630687899719) (lf 56630687899719)) (node (lf 69826438324327) (lf 6493992579054663139336) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1187977) (lf 963864887317676076) (lf 1187977) (lf 1187977)) (node (lf 7449468967) (lf 819740899189112860) (lf 7449468967) (lf 7449468967)) (node (lf 44535523156041) (lf 1080963974583681078) (lf 44535523156041) (lf 44535523156041)) (node (lf 2039929) (lf 828753600296828940) (lf 2039929) (lf 2039929))) (node (node (lf 153933305790484) (lf 105561572507655) (lf 153933305790484) (lf 153933305790484)) (node (lf 828761849185206420) (lf 6715425585324827770924) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 53332690001951) (lf 1053965465221333064) (lf 53332690001951) (lf 53332690001951)) (node (lf 3277079) (lf 6493992586751244533782) (lf 3277079) (lf 3277079))) (node (node (lf 12953297041) (lf 1117019159478976523) (lf 12953297041) (lf 12953297041)) (node (lf 69823350956087) (lf 9150611975841031946284) (lf 69823350956087) (lf 69823350956087)) (node (lf 13208400242012120989734) (lf 8486529217773582450784) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3342663) (lf 7305793449980110340134) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1106053) (lf 3244383) (lf 7305793455477668479024) (lf 1106053)) (node (lf 12013838499) (lf 6641602569237720039448) (lf 12013838499) (lf 12013838499)) (node (lf 21475369008) (lf 819754096684089396) (lf 21475369008) (lf 21475369008)) (node (lf 16712081639) (lf 9150639028225121796196) (lf 16712081639) (lf 16712081639))) (node (node (lf 1155085) (lf 702645113813434392) (lf 1155085) (lf 1155085)) (node (lf 828759099600830600) (lf 9150593950447406153752) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1477224663142154248) (lf 9150449851752004452406) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 1974385) (lf 891813890416492552) (lf 1974385) (lf 1974385))) (node (node (lf 1220629) (lf 1008905279020367879) (lf 1220629) (lf 1220629)) (node (lf 11215908654132681342992) (lf 963856087936204828) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1080987069898670224) (lf 8412679173491640680512) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 17249018049) (lf 7674728317161321299980) (lf 17249018049) (lf 17249018049))) (node (node (lf 10537361555) (lf 117656804573260) (lf 10537361555) (lf 10537361555)) (node (lf 135802505322647) (lf 8855256905078282829868) (lf 135802505322647) (lf 135802505322647)) (node (lf 15101321425) (lf 1026938369496236108) (lf 15101321425) (lf 15101321425)) (node (lf 3309863) (lf 7305766419586253045782) (lf 3309863) (lf 3309863)))) (node (node (node (lf 872488965) (lf 3408231) (lf 936857586492899398) (lf 872488965)) (node (lf 10773348927599370608674) (lf 7896017195049270280216) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 17248559281) (lf 1053941275965325364) (lf 17248559281) (lf 17248559281)) (node (lf 131407546245323) (lf 6493884492663606050824) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 647199) (lf 1080947482513244184) (lf 647199) (lf 647199)) (node (lf 26941055131661) (lf 1116976278928293912) (lf 26941055131661) (lf 26941055131661)) (node (lf 5436448837) (lf 1116992771199696950) (lf 5436448837) (lf 5436448837)) (node (lf 974947) (lf 8191246156226359771144) (lf 974947) (lf 974947))) (node (node (lf 99516339626117) (lf 100060658843659) (lf 99516339626117) (lf 99516339626117)) (node (lf 8855301943827497320592) (lf 8265105201110486532124) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 14430036119) (lf 1026926276613275712) (lf 14430036119) (lf 14430036119)) (node (lf 3547567) (lf 7010510426915794632724) (lf 3547567) (lf 3547567))) (node (node (lf 12684861581) (lf 9060728908) (lf 12684861581) (lf 12684861581)) (node (lf 136901614297241) (lf 1026915279751938092) (lf 136901614297241) (lf 136901614297241)) (node (lf 15369789603) (lf 125352782102604) (lf 15369789603) (lf 15369789603)) (node (lf 3424565) (lf 828753601907441700) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13221601413) (lf 3457393) (lf 8191291225207982391364) (lf 13221601413)) (node (lf 125905692565637) (lf 864774696171208728) (lf 125905692565637) (lf 125905692565637)) (node (lf 1613893) (lf 8855401024664405458996) (lf 1613893) (lf 1613893)) (node (lf 16175177901) (lf 6124994647185017716744) (lf 16175177901) (lf 16175177901))) (node (node (lf 7600842271574581133446) (lf 1026906486276390940) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 8707655931444491223180) (lf 810733699665920028) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14027448523) (lf 8634103147273783115830) (lf 14027448523) (lf 14027448523)) (node (lf 8523800663) (lf 8191020978444014092300) (lf 8523800663) (lf 8523800663))) (node (node (lf 118207768879251) (lf 963875879145439243) (lf 118207768879251) (lf 118207768879251)) (node (lf 169328347856916) (lf 9150611967044938924060) (lf 169328347856916) (lf 169328347856916)) (node (lf 14966939803) (lf 131948912148552) (lf 14966939803) (lf 14966939803)) (node (lf 3244303) (lf 7305766418486741418004) (lf 3244303) (lf 3244303))) (node (node (lf 14966579355) (lf 1080987063388209163) (lf 14966579355) (lf 14966579355)) (node (lf 12953559197) (lf 8634040091381441675308) (lf 12953559197) (lf 12953559197)) (node (lf 125909316706469) (lf 8855464093750886432854) (lf 125909316706469) (lf 125909316706469)) (node (lf 3473729) (lf 828759099599880230) (lf 3473729) (lf 3473729)))) (node (node (node (lf 9739988966106397196292) (lf 3219847) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11879637157) (lf 1008889885857775640) (lf 11879637157) (lf 11879637157)) (node (lf 98531217821732469624815622) (lf 9150620987438333214772) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 110620845065368920025317422) (lf 7305649318299359805448) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1712273) (lf 1035922481355735084) (lf 1712273) (lf 1712273)) (node (lf 12819243183) (lf 8486322014807327686684) (lf 12819243183) (lf 12819243183)) (node (lf 53331750395977) (lf 1008911876090298432) (lf 53331750395977) (lf 53331750395977)) (node (lf 3080313) (lf 7010528436916257636364) (lf 3080313) (lf 3080313))) (node (node (lf 10268893321) (lf 9328754760) (lf 10268893321) (lf 10268893321)) (node (lf 30239992635415) (lf 7896017206044386557996) (lf 30239992635415) (lf 30239992635415)) (node (lf 12913153249393488019486) (lf 1035953265466703944) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3424537) (lf 828753600967917590) (lf 3424537) (lf 3424537))) (node (node (lf 15100747921) (lf 1117024658312331376) (lf 15100747921) (lf 15100747921)) (node (lf 8523341879) (lf 9150620983040286703660) (lf 8523341879) (lf 8523341879)) (node (lf 16577847527) (lf 1026943868799320160) (lf 16577847527) (lf 16577847527)) (node (lf 3490121) (lf 828759099868315690) (lf 3490121) (lf 3490121))))) (node (node (node (node (lf 1597573) (lf 3408225) (lf 8781541988576371720240) (lf 1597573)) (node (lf 15235080355) (lf 7895981166252251250712) (lf 15235080355) (lf 15235080355)) (node (lf 106115691389105) (lf 8265006135112823734324) (lf 106115691389105) (lf 106115691389105)) (node (lf 1974501) (lf 1117018060370149476) (lf 1974501) (lf 1974501))) (node (node (lf 95118293082253) (lf 83567715745799) (lf 95118293082253) (lf 95118293082253)) (node (lf 90068884478223274941366282) (lf 8855464059666025971736) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 99740291179273090748661770) (lf 1026920777310076982) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 202317723467824) (lf 7231979435594699227144) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 29138736029701) (lf 1026919677798285323) (lf 29138736029701) (lf 29138736029701)) (node (lf 106114751783085) (lf 1053928081825792028) (lf 106114751783085) (lf 106114751783085)) (node (lf 5839151123) (lf 9150548936441364922432) (lf 5839151123) (lf 5839151123)) (node (lf 1157561459784024256) (lf 8781650055176219508748) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 15944730714125) (lf 123151745384459) (lf 15944730714125) (lf 15944730714125)) (node (lf 9076626847213796245654) (lf 864785691555921964) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1859683) (lf 1117010363385823308) (lf 1859683) (lf 1859683)) (node (lf 3244331) (lf 7674737329858134196246) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1409392645) (lf 3391851) (lf 999913478834339920) (lf 1409392645)) (node (lf 11611185315) (lf 8633886957998994522136) (lf 11611185315) (lf 11611185315)) (node (lf 5033730115) (lf 963869282075770932) (lf 5033730115) (lf 5033730115)) (node (lf 131407411962027) (lf 7305541231908302716936) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1302673) (lf 810733704162213916) (lf 1302673) (lf 1302673)) (node (lf 1351106279510458380) (lf 774704902646890524) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 12248998395249496195084) (lf 8486466144289054965814) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 679987) (lf 5534689831825006821388) (lf 679987) (lf 679987))) (node (node (lf 6641530511650192507012) (lf 1035927978913873974) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3557187619) (lf 8855401011470265925660) (lf 3557187619) (lf 3557187619)) (node (lf 135804653068439) (lf 1035933475868033088) (lf 135804653068439) (lf 135804653068439)) (node (lf 3227913) (lf 828755799856988180) (lf 3227913) (lf 3227913))) (node (node (lf 2080595991) (lf 1035945571368353878) (lf 2080595991) (lf 2080595991)) (node (lf 12416622745) (lf 1116987273641525292) (lf 12416622745) (lf 12416622745)) (node (lf 15772442819) (lf 1080992560946430028) (lf 15772442819) (lf 15772442819)) (node (lf 3408183) (lf 7674611236765148987428) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1105927) (lf 3359091) (lf 8191291226307494019142) (lf 1105927)) (node (lf 56628540137507) (lf 8486367048604578218008) (lf 56628540137507) (lf 56628540137507)) (node (lf 11953832472922519257092) (lf 8486511179185817124916) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 62129856929895) (lf 7305586267904576503816) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 5435957261) (lf 1116978477548142603) (lf 5435957261) (lf 5435957261)) (node (lf 1433647) (lf 8412526031313100505116) (lf 1433647) (lf 1433647)) (node (lf 13893198023) (lf 8634112154473037873206) (lf 13893198023) (lf 13893198023)) (node (lf 7986667575) (lf 6493929530858903093260) (lf 7986667575) (lf 7986667575))) (node (node (lf 118209782210711) (lf 1035933474257108999) (lf 118209782210711) (lf 118209782210711)) (node (lf 101716973740181) (lf 9150620974244193681436) (lf 101716973740181) (lf 101716973740181)) (node (lf 1654938) (lf 1026938369496236104) (lf 1654938) (lf 1654938)) (node (lf 3178773) (lf 7674737328758622568468) (lf 3178773) (lf 3178773))) (node (node (lf 10671595673) (lf 123153758814219) (lf 10671595673) (lf 10671595673)) (node (lf 864795044384964764) (lf 8412724198492798189612) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 1062975421309026468) (lf 8855473100950141190230) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3195205) (lf 882806693175001126) (lf 3195205) (lf 3195205)))) (node (node (node (lf 10268778629) (lf 3408255) (lf 10268778629) (lf 10268778629)) (node (lf 1450151) (lf 1080947480969445400) (lf 1450151) (lf 1450151)) (node (lf 127008023044291) (lf 1053941277307781172) (lf 127008023044291) (lf 127008023044291)) (node (lf 132507192090855) (lf 7305658325498614562824) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1812111379) (lf 94566456066059) (lf 1812111379) (lf 1812111379)) (node (lf 16040452267) (lf 819740902544556060) (lf 16040452267) (lf 16040452267)) (node (lf 62128917192777) (lf 1080969471201968192) (lf 62128917192777) (lf 62128917192777)) (node (lf 2039993) (lf 828759097855049740) (lf 2039993) (lf 2039993))) (node (node (lf 12416393367) (lf 123154362794056) (lf 12416393367) (lf 12416393367)) (node (lf 11437512784544503578646) (lf 8633886968994110799916) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15101321431) (lf 125352782102600) (lf 15101321431) (lf 15101321431)) (node (lf 3244315) (lf 828755799991205910) (lf 3244315) (lf 3244315))) (node (node (lf 1008893188419813520) (lf 136348771008632) (lf 1008893188419813520) (lf 1008893188419813520)) (node (lf 69823216672799) (lf 1053936879261270060) (lf 69823216672799) (lf 69823216672799)) (node (lf 15503777959) (lf 1035951068054077536) (lf 15503777959) (lf 15503777959)) (node (lf 3260747) (lf 1071957877793341482) (lf 3260747) (lf 3260747)))))))
set_option maxRecDepth 524288 in
private def p39690 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x47662cd8518a20707442ca81fe891301bc24448018f9e20023bdc8750ef542ce881829b216545d617180dd22060adc8ba50d5810e037415d804101311e5e00a90d50f2d475e04881d72399020e0348082a3ab073406b50fd82aa0452842c093210902e605c869921f9474e272860ea3a30aec06e910084c7019413151cf82ee020a3acc7590171473607c91cb89b6035a8e4d1430139471e19180d68ecb212c3b251c5891e470e34c8506a3831f9439d51bf90ba1f6c3ec8416a37b186428a51bb833a07f28dcc3b3073546de34b8514a36b110c8cd5129a25202e28d9c2e9220546b63f387fb90ee1fea3a9c06101721d4c43a873b00f60014882512b81ea07fa2bec7090af91fa605c912b029d1d5e05c87530eae21d4432873b0fd246b423951b180da0bd406b51af892214128d5c1c1011246aa8d6c00700f51dc61bc8770a35704048d4c37922ad469e01b809ca347130c03084432345469603091a3891e11d28d0c8070a0d45661749158a33f166c289475d8eba02e28cec0b90ea621d439d807aa33718a425051998e7e202a8cbc753017143f687e831aa20b441413151958276148a430c87910c21b028bac09922ea1e5a898c0612261464e39f87ae80fb018403e5131807601da888c06121f51dc6030877110361e5c130800f000a44423b8c0610e861dc48985129a252099a8c8c76d0efd445e00a80b9222e1c928c7c81b0f41463603581db0a66058a3f0c8650fc1462e10a82d88fdf1f3c3f75143a28602e23aac755017146268b98416a30f018406d809900f2461639f874aa30707548c0c2f7081545fe1f48412a2fb21fc3e3c8790f8d45ee0ea8301081545e640787cf0ea145de3d0917590361d3a8b9c86b0fa91cb6396880ea1ab206c39547c5a1aa1f12435c86d10d51d6e3ad80b8a1630cf41ab479b8f3642c418b517185220e6a8b7c41321b343643e2516d84ee0e6a8b5d0e706a945a636b856d0e1d459e19e8354a2cb0754207516385060e8a8b0c34107ee0f3288fc0e9223d21ee43e887b21d9457e0e7840ea2bb137406b514181ce450287cc0bf018a43e28aac33d22a9456e43a879aa2b302e489491028f2721943c9473f90ca1cfa8a6c0652299455e03180b92256054a8aac355043e0f328a9c87d0f894546069840ea29f439c3794181809a06028a6c03900ed1d2643b8748a1ff43fc18c40a7811e029a39cc73910f61c3a8a5d079105144e60458065041e44e414f91498f22451e43b879ca25344a43c940a781da029a8a2c0652271450e3a988750e8d4506047804b014544965648ae1045e2d425fac66116c11e3e025804d03751cbe3308bf48e5b02e4397875c8e471e3c3cb87230e5a1cec3f69124a27f1d5c05c5125a24a01ea89ec8650fd144ee3cb881b0fd944e61078262a26f0acc05351358886149c23d513381ee166c102513180ee000c0a6512f81320c5c3a488770f5944b604a84d701ad449e89380b88edb21943b6512b8eda44a64328756a24f1d64854814c8f631cb43d85125800e11d2891c08f014d44863378b7ca23f023c0d990f88ed321d43b450fb80ee02e487d873a8f03212c3c050b3a1660c5a88ec08f01494436886878ea23706fc0a6511990ea1e3a3bec8770ef91f9643a87e4a22f21dc3aa5115839e0bdc212840aa22704240b0476f8ede212c3ca5111829a01dc887c769221b21d439d510b90ee1d8284bc04b212d44263968796a20f21fc41fc879107d44163cb80b90e5a1d6a881c20f04c1440618b90ff817243f63d590fb90ea1d4a87cc0530145433e05f88578182103a399c73310ad41ee12890b688131b3483d44078812034420347c381a6102a39bc7370f85087e86787c4843b087410f86c8a1ef119c87ac59f0c1d43ce86b90e5a1ca21ea878c15b073d43be36786f0a1db1b3438750c9a1921f12875c33d21d31bd41ab90e790d21ed643c87b48e6321ac39887d50825439639c88670de9438e1838412a1c30d141b650df822e0d5a86ec6cd0de9436e8508032a1b31ce43e850d78db21c3a86ac7390fa21052869c41506fe43463e887bd90fa1ef23dbc7b7082a1cc43ea50cf90fa1eca866c33b06ad432e333846f20c1218e0a4837e8ef3218c36047358e6a1de2864c87d10cd431e39887c106fd204643e8810a18b42fc36450c390da1eda860c6a10e0d42fe016802f0b8542f617e82a8a1770c5420b47dd88be00543ee88750e41146e385869b10f621f442845118a22030c28d42c7842a0b1c15450b98a7a045285bc3b9216b0f4c1b550b38f1e42c643a87aaa15f0f5438350ad8186034c0ff418180d203bc0c08082a1571fac854c84b0edd429e24190a58be617f436450a38192033c01950a1842e0864364509f80de137c240509780d203dc84b509d89d2035a84dc0ef039a05dc0ff509981de01a484bc18b0105205643a8814840f02f406582028403081c05f8200a12b10bc849c0f5066d424617c8692a11f1364846c06f0892120a123c259048e00ca845c3dd0e0d42261eb8706a10f18e4842c2ff0559420e10d82a8a1031bcc2e5907f90d220ae43c882aa0fb1b34307865d20f71bcc386886720f321f443d50778da21bd283ac6d30de941ce37a86b906a941c6188869ea0df0d041f183caa0db086c17d8274a0d713dc832506986220af2833c4f909fe36aa832c46f0925) (ReplayFast.packedGroup 6 0xeec1b952bb84a20dba95cc6eb0a814ade375839ca56b0f4c1288372a5671c6438352b186760fbc1bf49f1a1ba27c2957c3d30e0d4ab61a2836ea5571f2486190b0a55315ac2ad462f8cc218ba4b0c5b30c8920764f8808901160f3c1f481f312c1200e40e8802a54f0bf420552a590d21bd2951c71b0e0d4a8622b85c8a53f04e4291529d8b6e16d4019529ba50a274294cc08d011618ba94bc6d10dea4a568b98414a52707c40f180d6a52304ec1b8528f86220afa946c7a70f954a2e19e83d0a51308541555287811a022c93f52858ac62692941c86b10814a061938438a4ff168c318516585fa459293ec0650fda44f4884913f0016098a93dc08d099e1fe293cc08f01d2035a93bc449090149d6076927380ae4472938c7490fcd472e23a8ea5a38201ea731cea51cb607247314ea5838a071c75250ab83a203dc8e5484d80c6149c42690ab02a549be2dc86448b0b16142ac526d83a6043c0cd526b8226066a934c1c506f20532933c57f0ab1499608581cb034e066a911c4490a7a488a931c0df008612e404e52258ca24892930c0572245497e0e684250409478e0e78204a0c707742c4505d8b82478a303c607098e134482d4607a0c6131482e46018c02181c364525d8b861b22351c6a3066d496e22886c8a4b31fbc239525787b60daa886d10d04c549560c68204a4a703fc0905251886e10bc383524f884a47f2926c20b22624434130524b868a0daa924c4e50911491e03581d901ad10ae2158706a48b00dc24884b900f2490e8c2809aa4834344209441f883e101291fc6970ced48f600b911ca3f70ba4107808b00ca44fc3c991faa4770c9c8a051d580d6475291cc5a10b9d48de06d803700ed48d606a8512a39b0bdc0ee91cca13b077484e51a5841a0a7c8d28238a4671a4c34892318b72192a917c43d08e548b634080d6a4571f3c3cc515d83b201ac8ae522982c600bc240520589d24812913c397071e1b2284ec305213948962d9864aa44713942405177857245da910c33d0795487e25c809aa43b067c090521b89b2120290cc3550f6a1f4c2095217829e42a43945213a422484a90ac4d90a25484e0748514a4231abc3558706a41f030405f840a859f0b4416787068847108c383520d8a5e1202905c03108c948262938152a3431fe48d05207805a096a902c3050d2546468c88190a407204c33c52018a66059a8ffc449091147f60e7840aa3f709841ba84048f3b0384170808b056e00dc3ce51f9a142096a8fbc73f00f547d6273908ca3e7067409051f18b3a1c1a220c4410b9147be32982d485af04240b042d385ae1c1416951ed860a102a8f5c8070a09479e0749122a3a300b4088836d04b5473e39f80768ec31d8403b51c98ca60b628bbc041041a02648bb829e8f37022c15a820d0f35443e8878076a38b1f6420a51b5889a1b228d7c1c30ff146ae02a82d12245469e182840ca34b1e2c3cf519b85c644be06e8041057644ba8cbc0f70a25461e89c8162a2eb014c8f351398dd60e6a89bc53709010e863c9826087330e6436283a0a26b44dc18c50b380ca42ca3cdc2e10f3544be043912ea253021c8ba5105810e4742853c087239121f6032910490f30194894487780de429a43ac0e523891c8e033872290db01ac8e7486581c646ba42fc08d2335216604691b48afb13542be484f85da46aa426c4cd2269212e0439186908713148d2483d810e469a41cc2e9227101ee030807a80ef018403b407980c201e2130c06504c10276043809c853f022c14f41918112064223bc06708ed11d603384748133021c04c449f811a127a239c06708e511ee033847a88f3019c23c426580ca0992134c06504d1099e032826682a7018c0a9414f80c6053a0a8c06302a10536031814c893b023424e409b810e026a250c08d09411de64368778905b21b441c47f390da1fca3e0c86d0f811dde4368776904f21b4416480590f220123d1c8790f451c9e43287268f1721943c5476390ca1d8a3fcc875232d1c8643a87208fb721d43fc47d98fb61f623e6c7db0f991eee3ed87ba8f531f6c3d44825904e20923fbc8270fed20ee42c8842906b216441d47f590b21fd2417c859105d1b0643e86c0903b21f441e481b90fa20d23e7c7cf109d20663e7881c901f1f3c40747e38f9e1f8a409c81b10991e3640d878c8fbf212c40c472590ee1c923c4c8770fbd1cae43b87888d83217c3604569902615a200ac72b00291ca639480148e4f1c9c00a47258e4a0052390c721002946ce03291b2a2370404031911aa17b024c85e42c781260b1a055c08f015512ae04a84aa84eb01b413a42b181260ac2154c09305510aae04982aa855b024c15650838126420a157c093055d421e0499086890701bc241416180d605820b3c06b02cd05a603581688147023c05140a9811e02a20b2c06b02c9058e0358162833702440cd448580de1212243c06f090d12060378480a13f113c84f51e980a24262836c06d20d9479e0d980a4a2bb0c148ae479b8f360a7a3b0c73d10ee1d8409051e580d607340bc8160a227073403581752225478e2df8032a3c31c7c38351bb8f721e9e42c87a6a29b014c88e47ad81c245323d0c3d505a91e7614f879d0f4221dc40d87ad0e9e0c5c04c84112375477e02580e72239029604780e9014947762ee8464a26f023c89b51db8d4e)) (q (ReplayFast.packedGroup 6 0xae40db8e3691eb23dca0488f492570aec15a81b71c6923e647c892b045e2792471c0691cde01a40368e6b0cba238c434887f0dee27b42f3870b13f5238e034802307ba03341548e6d07b61ed4a08916711c5504615b81b71c65503e3da83549193159446454098b421722a01d34f0ded4fe611785d09ccb122c24784f309ee140406580bd00da01ac034805f0042005c73d8e591d2a1484724888d2806502438d93f9281a1c1c1ea83d70146066c71c8e65007e067c04d81bf22855036012801728171764232540989ee13fc4d5540380d2500c74d5407819602f4a02c16b0409500e06580bd27fe50062a38204a7ff033c0658588a7fb193c25553fb8fd2223c2a38886a7f30bbc1718e9d0d523a229fbd3e71d2d4fb69f68938a7bf1edc85851cb802600148e5503f927e40fc2a8862327be22829fac4f711514fce0348e94a79b01bc9e6848f09223d6a9e6c06f00d2393c2458e4c927f01ac37f86f900da24fc1cf833907320f8481f80cf019615142c493cd12fe25ec4c8916910fe1f1c1e693ef831e156a9e6d3cd00d2123c74d493f8dfe40fc49f93ef091e1244037806b1f1e40b40b693f18a423d3a9f7d03f12fe25cc27e862313154fae0128017128f1194291493f8a8a24fc49a93ef12f524fe2a286ff207e01bc03493eb09fe4fc49f789470c2e24fc2378e96a7df05249f753f18c4627029f7c6ff00d601a472c53eb92724fac4dd53ed89fe251a9f5c06b00d2052472c53e9828a050488b53e7891e124481653e58e761f9423953e3a4e2026a9f0c6590e0d4f7e45784ff116d486619d921893e327c496453cba3260c6281fc0cf01964f2c81f53dd84d21dbc0a953db82da3e4281fc6ff27aa40fa9ecc0cb017a4f5e10283d703fd4f5606793d3817a144a9e8c0cb017a08140ff83d7019e484428c53cf878a08127a9ce9b1f2605b47a953cd80de40e29e5c5450b114f2620993c78fb22212459c8b3114211bc4565359819e02f49ac53c58e821fac2478473000e01e29e1c2e310f91c8e3918262a783434420a53bf83a614dc0be8162a77b082c9ddc2ef04c54ee628291f7a3ee202a9dbc04b01ce020a9dac4c3095a127422f87e10ff94ece8518482a763139c24153af8b7219329d6c0c301821a529d5c0f5084a165410153a985ce037489f53a7837e04040a953a580c6071c3ad53a388a61b220bac17502c54e861748268a73f06b494d539d838a054a9cdc5e5011a18a4107887d04c620e43cc83130f9e19da9a1d3430ced4e6623180590bbd4e5e94a86f6a72b06bc94d539389c618f422984aaa723063c1e6538f90d220ac2e4538d8dd61b22857c71d215d4e2e35e8358a713168c2e453878ab24b042a0538588b617229c1d383105e172c35b86bd0de6439c1ac53838f7221bc1ac86b90de54e060e792ea934b430c41389a506ad4dfe33092bf8b464afc315537d869204ac1b8537b8cbe16a4315537987de1052055c057015548c604a809324614dde21c9375860e1a729b9d0351d3a123481d53719cf63f7c2468fe0a6df3f547f186291fd14db64138854a6d7168c2e589f193e220ca9b4c08f0126196412a82daa6cf0924169536584920dca886d10d00f54d8e4088528a6c30aec77a535f89f21a6a9aec6210cb54d6e04a80910ab94d663538518a6af41e438653558caa1c1a9a9c64b0c9a193c34953518cba1c329a7c8690f6a42c29a6c5cb269720bc3dc533b87aa023c049832f26754d2619d811d06ad4d1e047809103754d1633d934390261d6a9a0c3f708114cfe43487b522cd218e14d862c8dbf1b7c43145f18be21b2299ec7330d354cee32b82d8a6730a6c1e8862d266f20ec3e553358b46172a999c6d32665431e86388808e6f1cdc1bf533386fe1bd439bc73710e54cc604a80910abd4cbe01b8079230a20f2869c6d306820f8c869532d8442088c364532b81160b843ad40a7814e0f7488e51ad8996110c23d91ad09414ca62ca8588a64f01941058720a64b133c22185e508f54c8e04684cd0ff14c8617681c9227d4c7e1058234a63b07540cd531b8daa1c3298cc0f5262f073c06b531581ea4c4e0e880d6a623139c24342c385e60b0c987c21505514c368069023039e0bdc2128404a61710c42109012a61310543e987d50f6a41ce4359072a60f013c04153058cce363a43dc87b10cd4c0e2d19080a603174497fd07f0de514ee29d925aa5fb073c2a18204a5f71a7497cc73310dd4bde94a9074a5eb16842d48cd6a5e703dc0748ed49d4b13142478ea508f14bc601b84b101354bbe3a380988c17182c13a51cfa39e1d2a976d18501314bae04982fd01ad4ba6392873c8fd3018c3f452e780ba00ca972c5bb25c71ba436452e18186030434852df85c2083415a829ea5bb1a6418d52db8a6e4b660e9810f02d14b5e29792d589ca121a960c4df25814b4e1a283db06d94b460ea82fd08094b3e16680eb22454b362ca855aa597430c3ea50018536198480050f387ee43ca964c5a10b954b1e096836c86d709241b552c58e2e1c1a94dc10b033527be330870c903b4a6c40e854d13dd4b0e32787068a2f03b428b52c1889e120a95fc5c9104e2102942c7130e0d200e9438803097d27c63dd835493a321a486e49a58d7a172240ec81d134923661f483ce903b27c4434928513a21f1c2b3881d11b14af612a83708777) (q (ReplayFast.packedGroup 6 0x1bc0b985951d6d22461488e8e8b9b05cc03785cd092212342cd859520bd208606780bd0eef1aac28a45cd86f605cc2ca85cd091e14842cd90568b9b01bc290905282e70dec3bb903f13b2224472989cf08de1b3c4dd86f110d220ac0b9848f091a17342a3940c8b9b14840c4828d0b9a3c5c7e745cd819e02f401080170a32484430f83671396246409f85a111e217320b9c777207e276472989cf0d9e1bc4438873506f620840c48173115d20863bb8e53139e22441bd806d00d239ec2f28e9d26b23a6424588209ca70dec290837b1122394c06780bd00d23d8474a848b28223a627b0d03f06f606243bb88af1122394c4ec8e679cce1bda729c521091a123c06780bd00de186428c93fd133b50741468fce91233d941bd8e530eee061444889cb0c3e505481f89d9019e02f428c89d50dee21bc39994171ec22752448c8af282a01d481f89d91122033c06580bd00de01b4035899d0a32275437b886910de20ac3999417092213d47f78f9b0b920a442d08213202e4f0c10281c50842410aa0bc0cb017a01bc0368ff30d3e0a34a0b81ff040a06740d984112835505603793e72819267681f89d90c32273c36785a10de221a44159385133923c611783dd11e13d96729877700de01a47548f651396116c4ce4f6580de01a406780bd0c3e14644ea8eb51ec313e44ce4e538a420dea2f3c8690f6a43321bdc77700de009400b837b0bce3d7c9e68e53133a119427c861f13a9394e1bd806f0b2a3d82476d3cd004a005c232854f115213e430f88b68bcf01bc1bd8f610b221ddc1bd84ed019e02f428c8619139e40fc4ec86cf0de221bc3fa8493088b115c291437b86f61ddc22293d5091e032c05e806d00d63c947a88f3b0bce081421083ad1eb20de449c45e787864952222c37b091e16542224447a4221452222c59b1ec90dee223837b0a9240fa1bdc77700d2394c22385470a4a14c42a1806900da391472488af13b24f5472884c5088a23b41bd85e70de2399e438873502e50dee448837b139d23b606580bd00d2039472384310409111603580691c86032c05e81c513da392a1bdc0691c9211140368e4500d6390c02f837706f6395419c85f0888f01a472988ed0b2a399a222c06900da391417182911c8d0dee89f913d08f60044223844522ae0dec9ff43778bca0bbc89f913d08f60044223844522ae0dec1bb93ff8de21b0443348ed8a9e01a49ff8e528eef033c05e80690b1627ec47687770a2639423bbc58b0eed50069ea8eb4a7d3008400b871b0e0e4abc1eb813e9043148474a477791da40fc4fd858f10421ddc0b9886b0dee061445c45e380da01a42908e7c820b1fdc438410385c6017c3aa875b27861c9488485e70bc6040c08282610d824fa443386f1117123b64fd940111da5054a0c848d283b14849ea8f178312032c05e806d1fe249540ff843103664064208819d23363c5aa0cc189019e032c05e806f00da506428c8ff3052249540ff81b3203610440ce941ba3363c62a0cc189019602f40ff9405034e23e42af5415a80227eca0a848d051a505e03793d51fa15056476852113f650549ea8fcea82b0a34a0054138ff61e423b8c2ed0ee1504630c8518a80b49549ec92a291db27ec06780bd00de23b42898f5e91db50044fd8025002e12349ea8f5d11da119292ac0cb017a4952476c06d1e76032c05e85c50bba3ccc01d820b11da0acc11c878b0e561ebc39e82911e960384171831700ee1044a0248ed817a005c8918ed511da0aec1488f4a91db158c476540193f6033c05e94010a263d42a06c06f0a424f449fe54018a4201bc4fd93d527fb40dc9f8c48d20614eae0dc80a293f701bc03488c913f63a5c9f393f113f601bc46480691d2e40e40358f8f00da3f8427b850109fe032c0b6803901fa4ff439d873d0e861da43a4910b0f6249a481194011e0e50348f993aaa81b01bc0368fe1017a005c80682e322695006034806f1d2e00e40658023013620f40ce82b3217a4eac7fd82b720194ff6034806f1d2e00e40358f8f27d705b403b49fb831a27ea91ec0bd247927ee4fd8e67a07e15524fdc9fb0922232427984f70a0213fc2928e6702d64fac06580bd00de01b40358025002e07fc9ec8205034e10d421093f508ca3e6c7f78fb5a086213c7da53f58e0e19544d553eb9cce05ac4fd84911192032c05e806f00d64f64102843527ea05b49f58f9aa7eb399c065816b017a081421a93d9279a4fae9f58e6b8bb21c1a733c54727e93996366870a93f7063403788c900d201b473f806b1cbe13cc280903f019602f42aa852503fe08142108ea1038a0de4176884f1cd206a40d38e3f1c9e021c07e915693db108410249e58c4a0a4414685e11d1a39d447bc20b2785232627f88c909ee26aa464c48f207e033c06580691192162474d818d0aa92326464871b11ed24ae1f490ec91ef032c05e94009193122c24784f309ee140403488c91d2a01a4757806b1cba01b473e903f019a032c29181890aaa149447b8e670abe213c74f88f90e0e106420548f9819e00949fe48f780d201b473e8021002e155c7558443093a1ff489e93251d621a843838367035e04fa47ac4430939238e1f283ca91935034732848b091e13dc276903f019a01a4011870711920f741ed82a905220a3430c861f0d6a238c47c86f710d220ac47a892b1d06) (ReplayFast.packedGroup 6 0x176c4f246ad8b3610f424584d1019e0334034805f0b9a1ab40e38527030645d472082911d2220843f7847b0bc2179475e86a10d25208604382e301ba1d723cec003020601bc0348e971d2a122c2cd8e988d5b01ac0348e5d0c0f122c73045cd80d24f3472844478006040c0b9806f00da01ac0348e7f1cf6395c7228e7d0a4e06242458e81088e453c14685431d760a4447789551cf1111e06780bd088d000e0b9856b00de01b400186ad0922181c7f08f391fe606242cd85cc8c0f181c2cd80cf27a6181e30386ad0922000c08181730ad601bc03590371ebe062437f828d03061554a0685410bbe1b9ca0286248307060c8f84777a5665012303c6ad0922000c03787770f3a181c1058821051a3f423cec06f10423d7a3bbc6ad0922040c06780bd00de1ddc9fe468f8e7601da303c6ff03120a443568491000601bc9ea901b0d5a1244035800300de4f547cf81730ad6033c01280e105c61e7434785e10c2a098c884888d274a133426a860720c218dc255409d85760272446c89308b622323cec0cd019602f4037801700461aac32786570d4223e43ce468f819e033406580bd00de009400b80230c4a194432c851509561a3c3cec2ab2246416c83090070f3a3c62356c003020605cc05e806f00da01ac8168f5b1f363fbc0c481c727aa414407184c70dfe22540c1859d0e0e22b445a82910d5a405c17188b304c2098c1bc85e120861894210865925fa23c245ac06f00da22d47f748ad82e6040c001806f205a3d6c9ea889520a216740c18707098e038c0358f9b038e01b47f788ad02920a4480b82e31166098445ac20b051a3f32459c06f00da3fbc171805f0f26442489f932b010e400c78a82cb223d1ab6037806d1fde033406580bd002e008c356864f0cae1a8447c90170556448c82a904f20063c54107879d8c521e72456c103000601bc0b9902d1eb64f5444a90510b3a060c3838189019a008c456864f0cae1a8447c88b5055641548278629200522b645b84f91151225603790510dfe131c07181890aaa1494037806d1fde01ac7cd80cb017a08140ff8421034e3ed2396c86f0ded173606780bd0a321bfc2aa806f00d61bfc2a085cd24221bac1b383c688d715dc40c87728007123c246810302e6033c05e806b08d61cb400188ad1166149c8de8f9c8007040c246848f0e5a11ac44a86ff0aaa01ac001859b1f3923b61ba8878800701d4235872d112a1bfc2aa848f091a05cc268810300da071c293888f051a0a442cd8ff11f9e40641058002912b123c08180cf017a01bc8cf93fc8e5b040c246848f0e5a05ac0c4846b091e12340818173019e02f4037806d00d64ff47c68fdf0a2a4d3c359900a88d7123c246810308d61cb69ea8f5c88d7123c24681030e5a40c42a1899c8007000c23593c28e5b033c05e83778a86144a081cf21031a3c8437f8025002e1484232817311da134406780bd00da01ac02f81030e5a123c30f85151e4a3cec0e38527111e271445689c10dee01d4437837726791cb679086ff0206005c01284650bb201a429088ed02e601ac72185271cce265c06780bd00d214544e084f91ca1040e00b802508ca17642ee8f210dfe01a429088ed02e615ac06780cd017a01bc03585430a82144c37386eb0e5a0f1c215861f0d2622547288e471caa040c34c89ea912b1344036806b091e3c9479d8f331e963d9c0e3820b01c20b8c2f2889510f91cb60b9856b00de01ac01280170a821b1429084650bba032c010837107b610ce0cd855a820701b40348e450bca3952001c2e301c2017c001913f02d601cc89e810308f6003c12f9156885710cc21545098e5a1422733c18d280a150c4568e67138923b67908173019602f40378025002e4f542908f5f11da162c27f84f7031a08149ec843527ea1192476c06f00d2393ca0b86ff00d63c8c0e384c701c6017c0c68f27227e1d743c988190aee14944768554a83b10b40d581fc91db01bc0358f2300da3ce4012801711da47740a48f312837082c1304f27817a01bc00b808701123b44793941983524472a0bc06d00de3ce417182911e91505614d906ea823199c2f4540d80de01ac3618540a7d3199c1f7931aa7ab166c9ea53ab820a124a790d3ab00d205cc06780bd00de01b403585211c923d3c7908f350b3614649e886b302d6151c9a78f44a75701bc0348521273739247a7848f1ea14d663628540a69f134402f81c70a4e223c001c0e105c61fe43f4873b000601da8a7c021002e0f641ee813ea28b083c43e505f845e0d6c82bd34b0ba1414e17491449ecb0a64837487b90f643720dad40b0e0d060e0c18021002e0d9c0da813e9ec3066c7344f178cae1c1a75dc0bd002e4eaa758c4051d412556066806900460acc15489551c660ad471a4eaf8da63aae8a790cc92ab0adc15d8e6c91e327044aa831111dd0dee15c8e8282e705cc2cd837a8b9b1aac9f4437b8b9a0dec03488f11d563aec24585211d5d3aae2ca81729ca70ba40348eaa939f1314034805f13963a1404582e90ff21d1c4e78e5313ca3aae35088f90d5a3ac4755939b1d19394e06780bd00d2009400b86590bb6448c2558e751c7a3aac15c84b10139273e327865113c9272e06680690046272c155864f0ca218ec4f2808d1d55272e32c8657059627940438e3c93774d3c86e49198c820ac2478c5cd00d2)))) (q (q (ReplayFast.packedGroup 6 0x122c74a811b038e149c2778e89029a1dac88580cb017a009400b84650bb217749288e71008a04840ce82070bc7153c0fe44ef80d201ac72c806d1cf60b8c07293fa8237029c034805f27aa3a64036806b1d361654464903f13b213bc49c839907c2046a277d03f13b201a40358e5900da39ec1bc811a829b029c034805f27aa3a64001806b1cb203f40368e7b24d2040c74d8595119240fc4ec811b90f62772053c11b01c2036c02f848f029a403c0538efe829b033c05e814d0d6614520a6c06f00be123c9fe811b01b63c2c001806b1f2203f40368fe500720a247e3820b017a009400b8465224613bc2e282b30ece1e3411c411b800600e403b873d27aa000c02f848f00d63e4407e910b0072032c01084ef1e160484223819d03363eba081c1c70a4e053a02fc00300d601bc08d8f8f020605b401c93d5206e038c347811b0206000c035806f1f1e05b407e93d5206e038c2f185952072071c263877707c21da40a68375261a01bc0368fe100d2017c011830705c61e0a2f1c103023601bc001806b1f1e05b49ea903701c603f40368fe100d2017c01185e32072071c26387770ec2403417187ad0e761e0e3fc808b010e3fec7838297059242f23b0c11b0206000c035806f1f1e05b407e803927aa40dc07185e32072071c2638777019602f42128203033a1d823bbc06b00de3e3c0368fe100be0e6481182ed06f2222489345e38206000c035806f02363e3c0b693d5206e15ac4fd88af019e032c2a3932889df02f400b91f32239029e06780bd002e029c909411b8d5a000c0818291007201bc03593d50dfe0a3408d816d00ea3e7c7c38f7309de3e5c3bb8ee3247a178c0d480ff1ed51dde035806f00da05b47bd818d007202f402f8087057608ec0ce811d22064c7c7d0878b098e4c8211dc2bb04160b8c897823b08221d2c3c58793263e09841a88375078d178e035806f00da3dec17193d51f3e02f402f8017247a06a42f18f6b0f061e0404481c10f621d6427a91348bc701ac037819d03523dac0e0819089df01ac037806d1ef60a347b9820b05c6063406580bd004a005c210882103fa0dd40ce82610f221d2411d8ee32816178a11dc2bb0131046e0818003052201bc37f818d007201ac3bb80e300ee1cec3b4823b02363e1c07e92692616404c92a88210b2a0dd480e81c7029908ee0378291007201b40358f7b1fb603f4035806f00da3dec071818d110e017c03b873b0ed208ec7f582e5038a1fe427788a8847701ac037806d1ef61084410925506ea16540a681c71fe9046e07188b9110e00e4037806b05c61eb439d873d0e861da488c872b0f620a343ce83750da61bc44378873106a1f64410888d0416098c08d8f9701fa4c9c2d585e9082a4b7208dd11905c6082c131888700de01ac02f8379111e17a42d585a1264e08e411d80ff0576046c7b58ee30352225a447d2dd09920fb43fc488d80de01ac7b98fc901fa49a2410c0cd01961084202479d80de01ac44d924d04c20eb41d38f73001e227444c926926111dde081806f0d5a4f5437f818d1172115c148806d1fe6406c24982e301c21fd4437828d0de23f44369924c8d5b000c351c1170a4518e618884168bc7032c05e818d24aa07f42ce85cd836e1c1a218c5990e0d040e037806900063a5c081843089e7022c1078724886301bc034806b1cbe03f42f1940124aa01a4037806b1cbe108475081c500da39fc2188e8f05c60de42e680e509e6455c42780871cd206a471f44f3831a4f64034806f09e6130c27a8eb313aa23e43bb45e380d201bc0358e5f01fa17340f9859b0b2a3ad475b8543111e2244034806f00d6397c0e384c700da39fc06680cb05c603948ab837506f23ac22e6c18d00da01bc0348e7f00d6397c06580bd0042440c0fe81ff1d6e10c4210859b1d1e3a8475a80e5098e213c7b04447807e48720c4c1210ec61dfa0c1c0cb004206ac0cd410380d201bc0c18eb5020601ac72f806d1cfe3a5c0678025002e06240b58149028e16742ca8eb7098e153422387070b9a196432b865308ca12ac7548eb3111a12b4148862513563a3c2f0850305c621e22e6c4c700da01bc0348e7f019a02f42e685e305c60bb41778e8f26161a8c75c45e38bc601b403780691cfe033402f8023227e1e4c8d982a91d0d178e066806f00d2008c045808d1d0e3acc31d82aa8b9b02f40378069002e037c8918e3e888f01b403780691cfe033406580bd00be008c21681fd036e0f7471f82a9010e037c8ac8e86831306240818003022e153445c86d1088a05ca0c4c54f0205060e2cd810380d201bc74b818d020505ce37881050929040e29280cb017a4f3c2aa4003819e02f40c185130006040c037806902e63a5c74a848b1d3105ce0b9856b00d6000c03481030b9a06240658183017a08142108e6303fe06cc0ce8431082201b4146844709a218e435685090bc6122c74046ad9c82122c71e46399d1a122c7484509810e017c17180dd12aa4402223c06f00da01a473f8e8f1c7e466c73b41838006040c0b980cd00de01ac034805f0046162c223879d0d5a3aa472f8e4f0b36060c0e38eb522ea131c71f80870086037c25c82911d1e0b8c28490a70d320acc15b8eb91d0e18e415546ad80d601a426886ad1c9a39740e3859b03063ab48ba854d1c7a021c06f89cf139601047428e751ca6) (q (ReplayFast.packedGroup 6 0x158c6aa534d8aca158c59753279b4e159c5a44325864a0a5a990c56515d14c7e1f79168a63315945da530d823a3ab2985c2b520054c260978554a5ff1ba42de86c8a5fb158c65c52ed905a17a296ec45722414b1e22d9120a56b016c23252698a9e2a0a92fcd2b24ab1594588524d8ac62d1a5abcb570ace36d2922c5a920fd48f637386c8a43f115c351521da69a0d6a909cc6523e7159457351b9a3722ccc2b18b4ca373159c2b28daa965746e42b18565165547768de91d19a0e159c58351bd8ac6159458151b99b46159c5a2519ba33636b42b38b4ea337158c2b28b34a31337dc2b18db6a2d745ac620856715b945ae2b191598aca2b628a7cc430ace2b7a89ac05d2253016429151078cde3fec883931a8f1b195c3c647318e621bca890d2ff271143ce33786d50e15439e19d93fea1cb2e6c5ee81491459429e2b6870aa0ff11bc83f86f4a107206c433507f90de418641a85e8a0b716843679080a0ab0cec36e86c0a0a316a43378e68a09f0ccc21c502da7923b8a80ec6e9073d406e06881fca03308bc7b9cf7320e93f467e88c2aa02f44845c2500b84e646e2803c22f20070cec1aa4ffb8b5219bc3154ff5800624d27f5c05522393f6e18382d49fa319bc6114ead87de3ab27e7d07f21b93f363688d209f93114c2e14fb589ae138c35a4fa1889e137c2554f87a38a22127bdc24d05a93dce19d916a9ed71b843074f678dce183a731c3d51cc53d8674684089ebf439c37b48ad812a00cc09f88ac9ebb034c2064e519ca21f227adc3ad07313cee1ea92c49e730f8c97b4f3380062642793c00313192536001894c9e4b0fbc97b4f2385fa07542054f218e2a1c1a78cd1890de93c5619582dc9dc71b641f7870c9d77077c06b421f843e488275cc3e921ba43249104eb79d363ad672888809d67199c204451981ee1462758d16b0ded3ab63db90cc9d5320fc752c8530d3539061938e409d371b54333870a9d2335043338d389d1f30641f78c089b0719843378d829bf719843378dfa9d1b19843378c749d0f057495c4e8581ca468273cc32d05b939de06882049ceb4a2c10f91669cd311bc2f446338b5219bc3194e678cc2017a731c32705b939864438d889caf19842044e559076220c3864e5384ae177a728c86b21b9393e333931a9c9b072c06b478d865e1e32723c24d0bbd39161f491549213000c4844e438d9a4202720c24d05b9086e10d82fb056138fe1fb91611c7b45f438649fb85fe1a424f5c6cd0da6305a4f2c0e32771277636c90f293b304248e849d580ca44a24e7c6d52821272e07193c4938b10fc9da49c1810e4ea24d5c065264126760718ea4909b071c4264875899221d24b0c0f524bd111e07f8446813b010404e44f380ca13ca4aac0df243d24fe17b931892730744994491581be491247cc0ef10d9217e267885e90b3132c42c457d839215f2425c037109523c61ed92c682eb07340ba48ef821e4efa305c3030c1523361f790d691930ee495a483d81b620f245cc65112c122de17e82c6916b0f649b448b385f6420a44ec63b0596225c44e9122915f12ac456c44b0a4522a60bd90ac913b007400f82ab01aa12aa44dc5e50e452266044808b2515225e06080c3055600c4255484189d20bfc06b480389ca14bc93b47a9845e0b0215fc90b0f52249c15f808d010e244427c8841120a0c4447286590ca6247c492845b100521064888567117a21040f9891a90bb246c420c56312211ea632789250caa247c9438841104e168c44b8910857f021c045885d124e195c327865511ca249448f9287108a1ea415f485d811a022c42e8925113220fc42988450f522104413885d124a021c04582bf11ca196448f89110b46172425b869e913318bc498485d810e022c32988e5057e2444328891f0f4a1ea4435882710ba2264496869f096e172435b86f091331e9441389110ca2247c30d881d0b42225e2e4845b1215225634f92f90ded224e21092fc8e47472c3914891841e4e82447c6db0da21b5c713488da592172c2d18db89113221c6c3865f1b19221e33386611b011e0e01b87829043082c17682608f5b075c94d479d8b7a00ca02fc6cd00bd1e3638d86b48f1717e49d8478381b64bb403b477787ba1d9e38c8f168d1b0764206468b8d16035434647618e561e42051c05701451ab602880828a1307fc85781fc89df1b3c2d0938f0de506d62f293ba829b1d2c3c582388007000c356405fa1ca1c2a001c05f000606d42ca859d0006017c0a642078f22098a0dac025002e4f640da843524a9053601280cb017a005c23285d90ab65074383411b8e621bda053d10904c5017e0c680038006029c034805f00d6046c72c848f27aa4f6a08dc003014e05ac02f806902da053408d85250a4e3a6c2ca893f0aa9053603480a702d6017c9f9848b1d32166c9e8411b814e05ac06580bd0236501c0fe85950b3a009400b84650bb21c1c0d5855a823701a4053800302da4f5474c8025002e053423285d9023505362088069014e000c0b693d51d32053402f84c500da39ec2ca81f31d3648f40e38e39040e49442848e88840f045c38283730a86233408e89148237029c0b593d902350536012801723b9046e951806d00d2029c001816d1cf605ac03593d90e0e10a41cc8e9306f24fb2053c069014e000c0358e5901fa4f5474c805f098a) (ReplayFast.packedGroup 6 0x272aa6dc64f2a714c961ed94da813b037404e4175821205d211dc0db0475449e0319126a1670a74859513b8bca4c9489d8266865b124401e8078863f0cb418f80d6aae30134041556f905617421b5c3d906d555b632e869aaad70f64383556986920db2ab3c2270ba1559619e9563823a43a2ab0caf92abf159c659555d85f24c52a34d4692a11556e16e82db063e0ac273cc09f1cf1556606880d30d21555e32388b30c1d4f4e1f493d2aaab05741cf555382aa0e7aaa8c27d07450e7636386c30739553e2db82432a9b09ac112554b8efa1cf2a50c6cd2941182630486c8aa9315642af858503ae035aa75c46329d5551e9a3812f282d542e0608e76a977542c6a547838f063a4a447c88f29750c869d686b484b30b6c16e83210561049e12c812690c719bc2d48862aa8b0d14972554385362362aa0c57f0ab554fe2378decaa7b0ad4209553b88c2148aa9cc67f0c8d54de15a9220a6c32e7c2b18ba29fef073c90782049f773fdc9b08fbaa067408481987092069545e04a9516aa6b0fa41e65533a9de4e32a98c4db0b1154be63c8c7f170a16a4a96c29b0c6154ae1f18c16aa53065c2ad5527822e3d7aa92c2f305f2191aa91c2f30551548614d83caaa3f16a43379338a8b302fca2c551d83a6058aa8dd0091e060aec7e1495580862552a8cc1d3021e0582a8bc44b0065545607e814eaa270bf41585511873e0e6c0ec8162a97316cca5c47b78f6e0d52a6bc70f21ae535aa50c88f2941049e1ed8126a86b50d42af550f860a1a52a86c4e50905064e0c981cd022953e6a7c8c04a5631b64958550b87c633c2a84c3e90829461e8c38398aa0f065ca819505a88a157aa81c5590ab612ac0cb90a2aa0306542ad47378d9a1cdc86e54ff8536087a093c24729e2049aa7ec6e929de1b22a73c3e929cd049e093836ca9f71124a7854f9853638b2a7bc531214153d63258683055153ce0938032a9e30d1c1a48032a9d70f6c23094eaa9df0d2ca7754bd80da0334a5e45398a721b22a5cd4b90c8d53be1a68032a9db136c28954eb8276538aa74c1d1280d539e1fb8c96a9cb0fa4387917d079d538e9be8371068e00ca7e8cfd11849538609d8372a9bf1baca6ec34d0d9143c637590f082b7056c1cc54db825a0dcaa6cc3e91c7a0f3aa6bc6d519c5535627c9064a9a706542af54d182be4ae2a67c7c11101533637294c6a99704343644cc58d9a3312a64c0c301a60812a63c34d07353aee0f48ebaa98b46b4823421fa2ce0fa410f54c3a67e4372a5cc5b30ca6192c27183dd049a0b5435494b8a9831bfc81854bf87d2393aa5ec06b0196102c1cc54bb8d9e378aa1bc6f321ba50daa5cc3dd05aa185484854b787ee301aa5acc4909ee30e2a59c653215d52c61f089eea43b08bc90e54af8cc252b61f78408a0af21fc7cec82b27113e6e82b83549cbb3e7472e848f1f3552ae6498a610292346aa54c5a32709529e36686d11bd5529636686d319dd4e3e117938e91d3000c47454a381da4982a50c6d51bc1527e24d8630a93b020c14b549b88921212a4cc5a30c55525ea1986f0a92b1c7432d92aea92708bc758ceb10d7a520aa48c45709dd39a632f8e68a91f30041178c809d4b20ac7524cc58dae1b64662548da78e1c3239cc56b0e71522e2b18c42a913158c6da54878dce1b243cec5bb0f39521697f8032a9071cb42e5548185ca0394880504f8e36413a9b1d36310cd4b7696e8522a8ff209c86185cf86b60d5408b86bd0b9e148aa3ec241049e00caa3dd081044e42da3bcc33b0db21de2a3cc5bb247945e68bc85048e5b20bc39650e78da6439aa3bc45b09dd4d5e9ab8850a8eb0eaca39502d87de198481654498eb21f7c2bb53c986224f220c2c185037537ee6fd94491c1151861179460a8e704ec1b645cf88ae173a72ace5528e3168c316472f8cde1cbaa37c22f26d546fe8df869ea8db0c44838946ba8b6104aa34d2cb06ad1dd63da8774a8cf158c6a85465845e4b22a31d1b508c9518619d89f0a8bf196c383545d81861622a2dc7330fad51660698512a8af19849e754558ada3a6aa29d1e728a3015c0dd544f8cc23b8aa26c6d51ac1512e188869c9037206c42854498cbe37faa23c6610db21c2a388c87f0e21511627084aaa8874f3497c90eea8831e0439451e7a3ce06eaa1fc6610d3550f62d892e2a8770c44398543986761b4c1be54378d9e31e2a1ac4e10b11228600188a0a8671b3436986cf19c950c60b18398a85f16dc12185dea85b000ca15c9730ac625faa14c4e127d9509e27e84ff185950962d4865f0c594c269848522a847158c62654218ac6311aa0fc563189150761cc86eca82f02ec0628204a82316dc112540f8ac63442a06c6d30da2322aa05c4ff20e1501e0dd80e9040950161888412a8030bcc15553ff8da21b4c65d53fd88aa00ca9fdc5631b914fd62b18dc4a7e7158c6e053ed889612aa9edc6611cc9437e35f90dea7b31954942500b8dd2402a9eac68b20814f4e9e4870ca67b21bc27c933ca7a3045c1ab87bb10e641da9e7d2fb21b94f36333869aa78b15b402f50dfa1be148a865c4f921954efe9fc936d20e14eee2778bf2a773159c5b353b58daa199c2b6851aa75308bc366938ea7431b343698ceaa4330c4411792189ebf3d7c1ad538fa1ba420443486bd281d4da65718567188d4c9e9a69326a69f))) (q (ReplayFast.packedGroup 6 0x4b4a7e7c6cf0cde1c2a5a4c55b0abe114ca224b458cce4d02594c66725922cdc41583e110a64dda428c4f908b6152e34d936d0b910ffe1a2947487fb2c1c2a5938f07fa2d343118b4b16521c043828b4707fe0c1c3338851169219445a285a10d3a214c415947b0b9121463808705168e0ffc19386970c4e4d721ffc3c508720f84727888310a218845a243fda71e2d1c2a595c116960ff43288b4907fe2ca2467c40927564f3a1ffd0dd10d221bc41f873326f612bc9e643fda71e2d1c583854b1f9e57045a5866711a2233c5a294b1075a1024a4090ef15e60ffc1fe95b0a9632d14ae08b4b0dde52c2ae0c6570caa193c5628b45169219bcade89d0a71f1864583854b1f9e4e3aadfd3ab13dd56f641f95b7853651c29c7cb4b0c362d3436695b707722b7430a8b4521ba4e3c434886f158a20fc399865316922ca4addc66122425264adcc4ad0d3556de5a5861b296218545a254b1969a1b34382870121ba219c83c95b7158a0c9c329843929622d22adbcb4d21ba21a43e386cd271e2b7447c8af32b670fdc8b095ab90f655ce0c792a89f9f2c1c11385db168a3f3c5a3861b169a1b349808b2928f7116c58c4fcf8e0a1c04a3d8b4b1f9e188c5a654818daa0ee41e28add271e2d32a3dc5a10daa199c9648b3710560f848408853169a1a741e295729f9f3f3c96453ab87c255ca9b9c29924414bb626381c92901447e41a8882a16f13e49e64e65a7561bc247cc3d32b55214633385a1105e20d439985c9139e1a6c2458b188a972c1c2a5886910de219c415873320f2214430d83c50e2e2d1c3108b4511f2188c5a586671c9e4b2434e83e1060e10e41ea90b691f3152c4348621168a186c5a3882b044e4b22469c4f9165121464288b45169a234c204861f11f22d2a469c851168a187c5a588d311f3199c30a8b4691a72c1c4288b450a9621a43da83f715e6234c56e91670c3e2d2c19e8b4d13760fe41fd886720f221bc39988d1119e399447c869b2b524f3a47cc7c70d364f3c2638313056a1d541e8877d8efa03fc0c848d387a60944ad54851960e2d34366854b10ce41e4437873310d220ac46888cf10a22d2c4698ac5271e2b741dc83d311f21a6c732870d0d3a131c0e4830b06261d543a4934115e656acad68227223e172c96493010b4e2d1c43e895504e63bba4bfc4a90ab123e65a686cd10a22d2c562938f15ba23e41dc854b10d21f1c32e86610cce2d245a385b90c8e0a6445983cb07c20fdc57983450dd20e6a47cc6bd067251ea469cb0710a22d2c5a686cd0a96219c3de907910de21a43e387b511a625fc15983d5064e4bb473182d505324dcc5a482a511f2102472792210cba2d1c56e85b924de0ee41b5924b06e60ce4362834915e6014c1be803304ba113c30748f9960e234446783e107ee0fe41fd8af3075a56c43338b4704e60a5c1cc804b11f156c6433907910de1ccc34d8e652b521a729b9c6612aed4bb611382492b65452e0e483fd2b5121462a588691056186458c8b470b424e14594454bab622d2c86e8b4d0c360f143108b47168a2c642d086670a960c1c149869d10a62154415882d0b92273c22b8467091a122c9b98e9909ba42422a5d5b1169643745a6861b168e199c3108b450b421c5c1e2854b158a4bb4428869d216e452c2e583d310662b74adac7bb22cd42de562822f05760ad456e83d3216e0dcc21c8347223e42f477a485190a6214441590792592393c11783e115ba0f4c21c52eda5da2d2cad8c6232b614bb69768b47044e199c86e8b4d078a1c5c3108b4525922cdc419882b07c21eec429869d060e10e41e995b3a2ce2b72976c61b2b61152e1ea83272b662d142a582272b62452e30d83c50e2e2d1c21c83e1166e188c5a54b379c9e452c964454bab662d1419383d505ba43745a6861b078a1c5c5a384390daa16841f080e9039e07fc2a58b370c462d2c58c8e4f0cce11bc9768880ab671884ad8d0dd169956be1169166ab5b0e9487055ab874a492aad4c0e5098e4402abbc5a3105e20ecabb85caab4f454c1e64ea99d5218aaad2c05d2a2d568e11382dca18f1b6486390d6ab4349440fe559f8396066a8e1c0e523854676030919cab3b17fc846554b8322552c03c559b8996110c2394223855a0aa41118644885310a420e8706a413071c90455998b2253b24fdc64113f5565e2d98646ab1f563c3e9503f81c201ea4dbc6d121d50f961f28412932f0f5cac940cfa07e265c06789b70dde3fd41d98554936f40fc4cb80cf12fe41dc4339079136e4c7cacb83c31299565e81f8f938dde15524dbc9b712fd033e4bf907710ce41e406780cb0b12565c7c989b6ab2f25fc4db907710ce41e4001806d00d645a41f0839912693e4e036856d1f2645a24cbc99712fd565636b90c722d13e4e7c98fe6ab271c6c96155918c8212aaac7c7c72b15563619d9562ab170cf41e649978ac6265a4dbc563136d56262c6869aab0f197402f5363a6c641da7c9c06b06f23e4aac2c18f22c140fe4bf80031e4e40fc4bd856d132125fe001897ea5f34be437955839fc2149c7f355818d8e1b0c1cf557f867a1b02abec7b5067a437c360557b9cf6179474b556f90d2115cab752e9a5d201eaabcc34107c60df2abbd471044e0a6416a5575a23a0b72ab9c307087154e699682b08f2f082c3cb88209c830f5472049cb898a) (q (ReplayFast.packedGroup 6 0x14bc76b569b82221b22b4cc1611d7d5a4629285272d215a5e180802d02265a5c364938d0dce09d2b4bc02d0602180c1c28274ad2b19042af43198d320c6220fc41f1d9558be76582791d854b9e31382b085170a2c76152d9891e164476a51f7898a130c2648ed11da63b642fc95c4a34716442c4518d82f646321c9d1b525cd00362b780671d92039401d807b0e761f9488c800d1d8a0b8c105922b04c23b641ba84e909c63b5c76993232b36071c0e185251d7e4b64760400d8ade3b24072803b00f61d14407873b0fca130400685e12d0e3b6427484e31dae3b4c046959b0a4a149c75f817b2c5e54741c98ec11d9a07048fb400d898203948d18ed309c63b6434c800d0a155a4e07792f31c6215bc01d968cad2305a475f568fa3d2148ab46c0e300f515be247848b1c6247a47674475856a0c621c4c3891d95003624784d31086468c23c800d1da615bc23a8ed6870b0e147655145a13e3b42347c08b22890006133887922320004347568ba456211ab42c013036948ae07282ef091e226a886c2e300ca21f487f8209041e0acc85e8ec6908f38c4145c28b1d951a36000800b221911d6262868d108e44f423a843b002648aa346c4e1012a01b40de82e70d32131433b8627288a155c0178ec1038206fc7668ebf06020e4c06b868d03ea0582915c2e70d321314a2285570c4e3b040e081bf1d9a3afcb428ec50bca19dc9158262ad0b0e4c8d0c1791d95003600682e70d32039426280670eba46844079684ad0f3b2417380e5091e226c76296872d1309e476556879d92123c34c84c501ca3b0c01d807b0e8a203c8e196858ac6142ab41c2831d954806900968182fe3b2a0bcc1bd23ca05e408781671d820704766842111260304202567f852a3b2a955d2ab2b1517c62fb85f0acfb0fa469a5605ac0a0f8c672567b99ba0f8c69b567987d20fdc647567787d25812b3ac5350d9159ceb368b8707ee2ebab36c3e907c62e6aa73d4bb07c6299aa5dd66d14a93dbea7394ba9dbf41d466e4edb87ee3232719ce3305720ad476f4e339db60adc7b7479b8f363cf476382bb1e511e6e7958e331d9203843cd567187be1c1a7b1d6711ec612d476a5671897212b476951f785ca4672283c0e323ee141ab2cc08b2cb14cbe06d932e8a0f12b4283565dacba0b6ab37c01108e559b61f48a46acd7303c5c7822f19913dae2dc8f6a81e703ccab85669998e0f8c69056679956159c57856659aea158c6ad544d8dae5132b31ca690ac629aab30cc9b0ace2bb20c4c189032104b60969346acbf0c448b750c9a0ea43248374e418cb23902b2ec0190052597297cc3db02764d1a466d2f911994726047809323915976195825aacb7023c04987010e060b6ab2cc2eb224d3cae15c82b71e5551a63299230a75f025404993aea4670a6c8b74f4da4661922737c16d1e9938de19e94689c6b38d4719ce6f1c660ad471b4e6f856e0ae47375353818e031420552818192031c04a809326a53a0e015801908c939b61ea92809c6b38d473682bb1d05595e018802f069d59561249324a50b195c942565387a64df2b28c6d12241593e2af95e1abc21562b26c093012a4892729c65908c6394ab25c2db01d64472b24c3d904920b52b23c3e9291b5234a84564587d2563ca845643a59217ac113964184ba0a5ab1fc2730c4958f63078624ac7703f40e3814e82a303f40a84211841608441aa51c1a382566a076c0ed09ae14525a7c3fd169d4f8e06f959b09624f8ab1cc275052d58de0e29514ac6b03d416e432d81c60cb2b19c4b113c958c6521822f154158be0b0802d04e902e607280b8ac5b1ba41d1562b867a58a614d83d0ac4f194c2dc8646a257072c89556258772413ab11c3c5250156e632f95b926f53f6e1f1906f08260a647ed561d8b46587437956218a5e427aa65d4cb0065587e3da845721bd587643488672c374484b0cc4572af91eb62af87ad0ab155b6ab6860ea4170074905513181c244c21acc6a306b1585e27c869eaabb13a4aae561589d2138493756138b9a1964930560f80c2583ab08cbaf174e393c5d5560f80c6019c72f560da32644c2b05c3f706820f2aa6dc5b929b55826085855aac0f0e9c92556059a7e0fdc648489b89a6226ab01c0db00f5580626c8486a2df41bc1f1916e8d7f1afc29552f9a78e4de20a6d2f90d3d010602082bb029a0272affc02d027d57f6080814eabf7532c09f50d5820206421bdc04121aa0dec04c55f9a65a0aa2afbc5910ab557d62268464abe717749c75193a3260c5aaf8c2ed0ff157be01b8078abdb02fc0698514abd7135c9f655e989361562af3c19b2bb7006caed55e5805e006c3288464abc70d041e655e183ae066aaefc1db02cd577602e803308c24e3a2ebc5d7271d02e617380b8840f0ba4103479b9d923b0c3cd8ec6abb700bc23255d988ca575e018802f069e46d2aeac08b05c20ad488055d39fc20de481155d187ba194c79055cf81de073410255cd839a501aa8ec10f2a39572e0778204ab93059c0b280bf2b8f006c04155c589be113c24455c3801a5706009887cab2f1944acb55b189aa19f2279c06300ca0e02103c4f3040d52c61699481a76e0a5a3d0c6570f411c2e1e1904e8ae319ac2b8870aa8f704240b25475826a0dca9e5c0e1279601ea283c4c30a0d4e3e02e825aa6ef15ac2ac535d8276) (ReplayFast.packedGroup 6 0x7dc768889b24564b64a768ed4815f043c7608111005e05e429f8ed1015e070c76b81f78a7a429424440af804e008433d817901ae4bcc0fb8ed92d3e3b2434c84c901b202bc76682811d8a043c760808909424432300c53d2435128629f8ed109423b4c2f085372b8915f62f084828a7f07dc76c8027004219ec0bc80d705023b1413e80d92cfe4bcc267c56f113638c2250c49b021e157a0fbc027004219ec0bc80d7015e3b341408ec5021e0444017857d0c123b4c29f84cf03ee1b2431f840f1d8e0dd40ae91b30f221fec25044cf8cf602bc2678ecc8a7f19ec08880af1d9a15f43048ed30bc2180429f8ed08c1318f426786c88afb05e40578ecd022200bca8785e10c023b4429f84ab1da514fe01380210cf605e406b80d905023b1413e84cb2cfe4bcc2b787231c61128631385b909425a8c2218ed0899f0e5c2074179821e05e476884e509be15820bcc53f1daa0a0476284cf02f23b1c2608065021e3b04044827d01f615f476c84e909c63b5c76981c308861d643ae8781100206442b3849c8afb083c260810f1d8209f400d81b50bca1e6434787ef038615f476b844309c23b4a29fc4cf02f23b1c26080c3015e3b341408ec5021e3b0413e802709b2457426d8ed11db23b5c2f281c30d1d133e0578ecd0cf65adc76a967f1c62038476484250ea505e60578ecd099e3b2c1c38178899f13041408ec500ca043c760808904fa006c3ad913f0eba442489e8801099e3b6429f84df09ae3b4476a85e52d0a15f6061884310da38c229fc10f1d82022413e84c105023b14032875d1002133c01682b11da61304044827d00ca1d74400862711721304017801b094210fc2328ece899f130401684e709c63b44769844325cd02be057810f1d8200b41e48ec72d2a0ac20fbc55b0cf607dc76884c51daa133c2658ed2899f1a4c28793930d9214fc2c441f78a7a5a8a0bfc021004e19ec06c96b701ae137476a40af821e3b040e082811d8a09f407d8021004e00b433d8ed902fe0364b5b80d71daa136426d84d71da23b5c76985e50e1202bc42487ff2b62216431382b11d8d02beb5b8ed509b63b5c05787810fbe06442bc819d0b1622a20bfced9021e3b040e082811d8a0194044827d03ee133c3ac913f0fbe44f40bf85250afa3b442f295c108f515f6292853d0afa3b5a0bfc10f1d82022413e81c105023b1403284cf0eb6204c017817f1dae18242f284851da11826384827d2b62189c9e1417f899e00bc9248ed11d9618240bf95de8c130a0476285e5021e3b04044827d038223b2267c111021e135426984cf1dae3b4476990b92b8907de76c82811d8a0194087802f0cf65a9c36186e70dd2059c9e181f70992134c76a921b1da107de31385e11db23b040e0808904fa00b43ad88130cfa1c2476b81f709c21824b0a41f78042009c33d80d703ee16229e1c10f1d8200b49e156a7821e3b04088802d0d9216e49e1c2b126530f24763428187120a02306c2852c5e38c2140c111005a09d41408ed10c0b181430686c88503044401682750c063b640878ec104fa5a9c1408e3127864ca40e18ed709b63b54b17c27f2d0d4b9e97384a0a653180c1408e311db2134c0338089265258bab53d6ab004e008433d80d701b2044401682750c063b642698067021e3b04044827d26525a9cb17d62f21f55a9e01380210cf6035c0e18ed725e64c54b4353298cf605ac0b386e70bea1b2213ec2df2d4e3b6401696bf04fa17ec13a43858cf648240a98ed70a4a4ca213ed6bf04fa3b241728384ad4f5a9cb5f46098c9a194c15446038c061822b5fcec505c63b241768ecd05be493ab5ec1c902f20e1c76656b5acea12128edc4c905e244fa427c5f925ad1d4e0bd91328cf75aa43a991db1daa213c76880d309223b3c84685f90cf63b623a9d1db1daa1d4c2618ed3098e3b5c42796211da11d4e8ed8ed52d6e5ad4b418ec5037a59fc0e581cf1c623b04766808905da1d4ab5bc0e32d515ad6b5485e1109e3b440de80d32d6e120c96084491da63b3c04696b4ad6f5a0c76282ed2d6d5ad601e919c909f213cb5a56bb891648ba427d1db1daa1314b418ec52cfe072c0e881cf1c623b0476b8ecd01c6149c42756b986f220828edd1db2d515ade0e78eccad6b073475f51db81a602fc33d91db1db15ace9608ed2ad5b0384b54d67f1c610e161c28ecc8cf75abc03081cd039607440e78ebf1d823b5c76696831d963b14b5682912d5219eab58c1db0ab519ee1788709011206f4069875d109e1f3c29285270cf63b442f08486ad5f134c26a84cf1da23b5cb108ed2ad5b034c05f869705223b2434c91d91da95aae1408e30ad53038476453c381c24f0ab53c2e7278509f613e8ecaad4b038c8ce56a389ce1222b50c1d902d158be01d962ead3f03d48ea53dd898610fc24f53c384fe3b22140c2811d9544de76482911d9515fe76c8699099203942f082df01aa149489b8ebf00c607141348ec505f63b1c99588130cee19ec31487091da615fc76b4269838a018c1bc93a7227e455c3c9800f04d14e9e004800b27b944de23f9136a687022c10793c28aff11fcb4f8ed90a4a178404582df018214f42bf85571d7e3b0403181bf274e3b24a7694451daa189c34c80e526854e9e16f82f505ee3b14766820f06f209a43b793a69d0b1a64742569f9db2134c26a8ed12d3b))))) (q (q (q (ReplayFast.packedGroup 6 0x3b641828ecd038a46a2161c0f902f23b040bf8ed70aae3b4c14582f51d8a15f476880af1d7e09f42f28269235a3b3431482fd1d8d03e606a828b02fe3b5c0578ebf01f602b4b5b96ad1daa3b2407c82f905e6054c76c8ec70ed61fec244428b85ea3b140bf8ed70afa3b4414596b72d5a0a1c76a8ec901aa03e417c82f31db23b1c2f2889128261222145c57d1da202bc75f852505ea3b140bf8ed70042009c16181c51d9a59fc2ca828b1c623b6417d90ab1daa48ac7649315084a53240c68eca85f7035449c42c38ea602bc75f838502920dd417d8ecd0afa3b44031827d227e1cfc20f82f51d8a05e476080af1d7e018c13e802d0d1e21f4763820b217a4b4476182c3056610448808ec8883f11bc03e96a8870b14940bf8ed7070a0a2c76c42fb8afa3b440578ebf05ea3b14031827d06f20bec1c28ed90c1644fc39f8793083e11bc41084a1108e3b0a20fc27d05ea21e4762438585ea3b142be8ed104fa17943a9887885f705fc76b81791d82107c17a8ec5015e3afc031827d227e1e4c17d8ed905fe46cc76342fb8afa3b4413e85e504cd0bd60bf8ed7070a0bec76383031db2022c13e82f51d925ab40578ebf00c60c0476681c50eba2004244c1791d8215f4768855710b23b4a1c2c17f1dae05e47608113015e3afc13e80fb0042009c016867b050e0e142448ed90c06182c274827501ae0dd48ab81c51d9a5a5c2c481fb0815122624482851c6215f4b178ed0870b12242be8ed1070a183476c4385815e3afc3008147029205fc76b82870afa3b44031827d01f6182c274875921520e12300d6ab0afa3b440578ebf0a4a12240bf8ed7050e09f407d802d0ea618040e28ecd05163b6492796868ea705fc76b8179083e3b02300c063224e1d7488883750fde001c13a85e1108512260bf8ed70042009c8558ed4883f023417bc5571da50a1e01080270cf60364b5b80d709b63b520bfc17f03ef5a0c762417f883e3b242be8ed102fe3b642f282f7015e3afc33d81f7050e180217bc57d1da202bc75f80fb05e60bdc7638ecd06f21224904417f883e3b240578ebf038e15f4768852704fa03ec33d82f902fe182c8ab828786ea0a1a305c02d0116023476389191da518262f281b4883f5ab40fbc0af1d7e071c2be8ed10a4e09f401681b50bca3b640fb808b011a3b1c769828185fe24620fbc0af1d7e09f40e38ecb0afa3b4429380fb0cf6455c1ba8608836b49f4ae1847a82f306d40bc8ed90042009c33d82f902fe0a040bc8ed9015e3afc0df80890afa3b44031827d0982138c27484dd0eba3b4c76b8ed50fde110c293856f08e506d60578ebf2d063b140fb83791d9a0dd40da876e83ef06d42be8ed10042009c33d81f71d925ab40bc8ed9015e3afc0df80890afa3b4413e80fb22ae14942938ed7051713a449c41f78982131497980d6836b05e40fb8ed882f35a0c76280af1d7e06fc2be8ed104fa179426981b502f23b24b5687df06f21d4c766417982f206d62be8ed12d063b142f280af1d7e19ec30581b52d5a1804764828786f2107c76641b58afa3b4426996831d8a17940578ebf037e0224031827d0eb61d7488487ef0fbe0a1c764828b036a38c4009800508f6052487d4287815e3afcb418ec51d9615f476884d3037e09f404480630eb644242f28287277a3b0a3efc57d1da2134c0578ebf037e09f404496831d8a179443c460b8afa3b4426996831d8a17940578ebf037e022413e837510f218062be8ed1015e3afc07d8021004e19ec06c96b701ae3b5426d84d71dae2134769457d8c0215f42ff8ec48afb02bc75f802f0afa071c76b84e5241915f613e860b0c0217840578ebf0afa0de476687530afa0dd43b7c67b081d1d4e17b82fd1d923b1cb56868e8c1715f41ba80af1d7e00b433d96af1d963b643058ec50c130de43048ecc8cfb3b349758ec681f302bc75f8021004e19ec8e680f91d9a46c41bc8ec48c0300bc30084828c1310848d346018afa0dd40578ebf04fa03ec017802d01aa030c26084e509be136413a8ed71da63b5476281c7011a5adc1bc8ecd1d9618043f4816b11261212300c02f0a4a12122bec0af1d7e09f407d802f0afa130427284df09b23b5c7698ed5038e0234b5b91570a4a12142be84e51dae02bc75f84c1038e136476a96b704fa137c769808d00c61d6c88485e10bfe099c762457d8afa3b54979919e8afb00bc240969d2d6e00bc24185e1090214940578ebf04fa03ec0e384c722ae02249d38ec11d8a044c30244a1894201ea29fd03f0943001413044898ede2242140c0f501ad055e1bc8260815f02bc0ab8ed9021e3b040fbc3051d9a0bfc9944157821e3b0405781571d9205e617b8ecd05e64ca20abc1571d8a043c76080af06023b3417d932882af5ab40bc80af01aa043c7608089005e07dc76b84d502ae38c41458ed10afa5ab4140428bad5a1794140c8f70515055e0bc8065021e3b04044827d227e44f43ad91090cf6055c76885e5036a21e4009800506ea11ec87d852502d6059a0abc0af01aa19ec0ab85372451055e0178157090107de01781f70992134c76a86011da107deb568179021e3b04044827d015e0354017867b03ee3b442f2887906ea48020fbc53d090105e605780d50182043c760811104fa00bc0108027015a070c0e08ed71d9a4274b3f893f06023b647188ec91d8a) (q (ReplayFast.packedGroup 6 0x46cc13082671d8e00142f080932b8a47fc06b8ed31d9e0bfc1618ed885f309a403b8ed500023b44b3f8e31016e49dc767426982fe000476882691d7e071cb4e42698002063629b8ed082ff01dc76a807d00023b4489b96831d8a0b8cb3f8e312d5a05fc767803d09224674346808d0bc25aca0bfc0011da211241348ec7012601dc76a80011da201bc89b867b02fe120c97580d709023b3417f857e82ff01dc76a807d00023b4489b96831d8a5ab427384df1db23b4c34c808d031a12142f0817f221a3b320c6d67f1c62018489b96ad2d063b1417180011da2137c76984e51dae4c8c3d580771daa139c76c8699063610441348ec70cf614940c692a71d99063689b96831d8a0b8cb56967f1c62018403e80011da2137c769808d0eba20642728ed726461eac03b8ed509ce3b6434c831b08221c242bd8ecb0b160634a64426980ee3b5403e80011da244dcb418ec505c659fc71896ad00c219ec045868f265644fc2f088130e7e02dc767844925824ec42418ed31db203543148699017219e420883e923f63b3205bc03d09225a3203bc28700023b4426c806f2cfe38c489b96831d8a5ab433d82f904d24bac76382fb0bc2423c767803d016e1ff439f879300ee12848d940b780023b4426c82fb0bc2120c21d80b71da63b6433d806f05f209a4975885f1d8d0bee05b8ed31db2000476884d90cf601bc17c826925d63b1c31496831d8a01f489b82e320a61e643e791b70ced0be605b8ed3011a000476884d900fa01bc89b96831d8a0b8cb56867b05f21a3c0bf867c85f344dcb418ec505c65ab405b8ed3011a59fc718806100fa3b6493d87ab00023b4433d85e1211e3b3c01e90fb02d60be20bfc07d226e5a0c76282e32cfe38c4b568061015e19ec43e8879000a0dd41bc90fb02fe3afa134cecd09b219ec0e281c91d7e3b5c29e91a2816f000476892c10bc25a0c0008ed1226e02dc766807d1d8a0b8cb56909f0a4a09a429b8ebe816f0004768844f09b201f403791372d063b14b56867b25d63b1c90d92c10bc24d0c29b96211d7e071c76b407d89820004768806f0cf65abc76c807d1dae131c2668ed51da644b4960868523b101f6b578ed90002213c7684001815e19ec00080b700fa0e14292800dad02058a000c0af0cf6107c1ba80011d7e05ec0b040018002107c17d8ecd2cfe38c489b96831d8a0b8c0068ed503065ab4391867b038e3b5c76592d9031a27b2250c375015e19ec0b581452d31107e000800d1daa59fc71891372d5a5a0c76282e303060a1c76c8723091a3b3c13387990f9e128420f913b1da6135caf585150c4e48fa20fc16b015e19ec2928147083d1286b418ec5001a3b540c1967f1c6244dc171826722321cec3cc87ef00025ab4057867b00ee001c23d852502f23afc0e38ed70913136c49c4001ad063b140068ed5030644dc171967f1c625ab4057867b00fa0e14292816902c60dd40b58000830717940c14385891213441c28ed68913003476a91372d063b1417196ad0c12060a1c2c00d1daa136cb3f8e31070a4b642894385801a3b5489b96831d8a0b8cb3f8e312d5a226c0c1407d801a3b5403e8183850e3b6203ed1372d063b1475f800d1daa0b8cb56867b09a6182429285271dae1644a98400d88ce44dcb418ec505c659fc71896ad0cf648ac006848f098a3b6439185e1070a3b1c04982ff01ae01ac75f8183111601843fc913f233a1d5c39d8793000a01f40a48260830707140c18ecc870b5a0c762967f1c6244dc17184c52d5a123c39185e124563b64233800d015e0e1476683050912060c75f924701223b040e1918d1dad060e182867b037e071c7608ed70122481406b86a50d42060c3834489ad063b14107808b098a59fc718848f226e0b8cb568061015e19ec3fc913f0eae1cec3c9852500fa09840b58149083d0e16b418ec5041e022c262967f1c62123c89b82e32d5a0184057867b070a1fe489f87570e761e4c292807d04c205ac1bc841f82c63afa1c2c4c52cfe38c424791372d063b1417196ad015e19ec0e28ebf05f609843cc91190e7640fc03e800702d6058c292925885f7071475f837523410be6173859b2266104418d86970a210bde76596bd038e3afa17ac48f2d190b0e27684911ec6141c21f968d0cbe1cec3ed849e82ff05ac0b0400d9da23b140bf800d1d8505fe17180672d6e1304057867b2d163b6427184e91da63b5c04684430ade05fc3ad87f9227e442439d913d08e65a441ba84a1108d05fe057867b038e3afcb3f817f1c62566c3f687ef22121d1403e84a102d60b0a006c30701aa19ecb47800d1c610b0e1ba8160851716cc2ef428781ee1a9c26e91d884fb11243c5417f815e19ec292817982f6058a07cc65305b902be2be8ed102f23b0405784d109960bdc76b40af8042009c33d817f1dae03e41618ed909d2035c97980f905863b64305817f1dae0a1c14582f51d8a15f476880af1d7e018c13e8021004e59fcaae856f1c623b243ab82f90fda1fbc88487450a7e051403e42f98afa3b442b7817f1dae0a2c0bc8ec12b360bda161c0f902fe3b5c01081791d820b0c76491d71daa15f476882f51d8a0a1c13e967f099d0b0e2be8ed105ea3b140bf8ed701f20084013967f215638c49158ed481f30a2c17a8ec502fe3b5c0bc8ec1015e3afc13e80fb0aae3b4c04680f90586) (ReplayFast.packedGroup 6 0x4e1289dd579226f20e483751338ac6153c63051279d8e41da880c54d18fa4404434882b0c3e18646358c3718e616849c28c46a21b16842f451098a9a31f2880d0dd18fd3dee32c83d5064e3dea2b7c3d50e3615ba87fc6cf09de115c87790fb90d255f443350f1845e27c285ccfff1e1a0adc8084e219c42388c3378e289c4319843338e20a157389c717865f1c59423e8c38160a0a7552425380d7207f161ca804ea58cc23a949c4501b8c96191417f8692a0331c749574f9ba6ae1a6a283c6670a0d38ce2cd9196812f025c7198edc9efb03d41024f6dacae496a7b1c6671c9e447c2f5416f829205ba79dc54d1e2f2ed42b18bb09e2b0a5c180827487570eac9254ed9880e3b62103c20f040d3b660a48f8a9daf4c6455f4ed58a9a2ed21ffc3db07fd3b4e37d8706851719441454ed187c21a82767c34110c13b362d0887f110220ac41696428e6f08bc39b45cf845e20ac3da85ce9d97167c35b93510c8d05c6031806102e13b2686e8ec79d8621ca762c8851d871f64a844ec18ad63afe2ad8e31831e59124f6c6bd293d24661f4916891ef3edc7e183791ee123b609c852127f922a60018f2708122642449c5332bbd224631485c3217e007409f488b867a3e6a43cc0f52b4121b603794fa812f025c7198f6d05763df242fc097056e3eea42cd25b0901213e060901a815303a4054484da0ae511a424c66128e1211e1f183f71a05210e17a84c527c9015602c80550375208605d80c50405200613590f08fff0a6ca12415b876609bc200815a8fdb18b499b83ca8fbf194c79d47cf868a5514a4247ab87aa3c5a3c2d29d04aa12823bac3d904aa538a0b7c11d02de1dd48664771875643823b7d25b09091db638c92c28eb7561c307475987d2322a3abcc8d0ac632223a9c4f9237d160e2c195008e9b0efc992474389fa1a6a39bc82b0f6a4e2c2e547238cae092c78a46838d0648b21ddc3d307750ea61e988f900b256b2098c345075204c41b746a185320f2a347c6f702de1cd4438468d868a0ea4878468587b24af233ed46b0d3919ee1ec82492c0d19e61e9834511f20e948b684388c5300bc00f813e8c1b30045f384fd179d182e04a84e12625182638087050871180e17891768c033e447a8816d1d3115fe54b8563150115f685685888af711bc2f7456f865e10e22a5c5b90b66189229fc27f087114f604382e1056e43fa283c5a10a95139e32788b92bea191226ec6cd25b913660c783c90abe126c88344d3a3760d52267c65f0d35128632c85de88f31974acb447787b64a4217bc66126bd06360c682f708eb437443487c72b6510861fb8341083f052439b4389a55221ea1c2c29b2c150bde0c686e921ba21a4415861519920bdc5c79493181e09e61ed86c504f10bee22b956685f3194cb1382d50cba4dd217bc6e90c2a33240c690dd10d21f1c37386e10d96327417c908b05ee1c6c646930908ae448466694db05320fa4ad588d885ef1b2c37486151992327417c908b0dc20bdc38f42f98ca633349638cac85ef1b9c37082c383d615520c6c6151bee1b9c6e8907710d220ac36286e10dce1ba4669818d18ce0f6c13cc13b06e207de113852308ae17420c6cdd1031a148c22b907710d221cc41587b50f8e1f640fb901917d217449c483dd044e381432987070e3e0c9c16a82992516063c2ad82698abe138449c41f7a0322fa41ee86570e0e400c38d82271fb634b20c6c33b27a237420c1c6c70d860e6a0bfc4c703921fe20abc305262d02be1eb92a280fb52ec1fb94e680ef03f41bc8796800f131c06f84b103221e143c088010e9a1274003809a80270f4cad6400d80ae545a004c68b0d26138c325400183ee3b2c00082e305223b22000c0010012003476892f323ee131cb4e400d800213149794009801200342108eca801b002400080c10cf6102a004c001001203d4764400980020364b3f8e3100c2003475f8ecd038a002489f87930eda1fe439d80c300fa3b3c0098ec506f21dc443c853f02ae01dc2f08073001e0bd49ce8ed10a4a47fa009c00d1d7e3b340e2967f1c62018400080d900121fe439d807d1d9e3b2c13c80131d850026766800d1d7e000405e80af011602340058ec71da6002476182152b4a3b3c03e873b2232055cb448ec480fb0004b3f8e31016e4bca004c08d1da600240068ebf1d9a0004b418ec506f220843ca911921521cec9ce96930a4a4512009c0010186004a03bd2f30001004eb49959d1da1003600080f5001a0634764807d1d8a0b8c006852502fe1cec3f2911900ee09a40c18263002611da134c00d0a4a05fc39d87e500ee3b2403e8ec505c644640578ed5098a11cc009826106ea4794765407782fe1cec03e8ec5001a1494b3f8e31091e3b540c1853300ee3b5a0bfc0af0cf605fcb40816082ff3b2403e8ec5001a14941ba817f0a663b5a0bfc2e32cfe38c400084d125e615bc17a853f000e49643cc407d815e19ecb40838902c101de26887e5000259fc7188479091e4bca006c0af0cf60032000c0011da205fc03b84e505ee3b5a03bc0011da244dcb418ec502fe01f475f81c51d9a19ec0df8ec1012201bc0e38ed7213a3b6403b8ed50d324bac76382e32d5a0be43a187b108ea3b2c1468ec280fb09a403b8ed500fa0004768806f226e5a0c76282e32cfe38c4057867b02d20dd417c873b2232))) (q (ReplayFast.packedGroup 6 0x1b432e86670cc2261c7b58988a93f16e430740cf8a9a15140675485aba63e5aa35c6572ad5514602d9450877707ac2a8854f23720f0c0f5854707a643841dd86d10da6599a1ddc3bb03d6153c113944796561bc4ab78522a84309ecb1e54198c8a192c17f95f8a8270bf48f253fd86820cf460753f78cc613d434d462b8c561a6a9f2c4b110794f4614d8df09c9b024472640b9899202e277fd3d11e16039477f53d181ba037c80751b78da246da9e1c4c90d32142a9cec1c52cb14e2e2d98eb520354e1e3798869107e08d415a862ca6eb20ac41f938909664dea979c5b325e54da62b18567169d4d969b28cfe8a1f143c35a53659b1e364475c8c3885d301148d2420f841e0ba414f53518ca617041528646a68b16442884e6f9cde3a4a6d4c3d926c92d2e5a58b310aca36a2938c4e32b21498e8d0927124c521060498840a35f02248d7462b895a18aa9a1d33f0de14a0e877928328494cae034804d29954ca64cd9448833306642c3855aa19735442b38b1a943f28a45168a25143e432c50e5325970a2df45c08b7521962dda991c5bf09521932990c4a726413a162648e849e573cac00053218b02157298cc4ab0ab14c5e0e68160a627022c170913ea1573884855530d8116021c77c52ff874e4b4a97dcf871c9d4bce12684a0a5cf089c8b352dd87ba0f5458892e707b20f741ea8ae71622296c5a092dd0fa254245b652eb854a1704aa652e787d22db296ed15320f2562c0c7855b16da15ac968c6d70e1d136643f87c709b247da040c081052d4b1e1528224a57b1704112525f87c61f1496c525587c61052909d4ef006617049c65205ab1e10528f9c5631659474604782d2988f311c20a51bd804e04fa760c2992c4d3ad6344926e969b08fc1258032960f4af458983f715d5296e2a183d507ba15141ec8a5b0dd62d3496e8ec9160e4b741ea83d907ba151452d86eb169a3b0475a91d09d834b741ea83d907ba151452d86eb169a11d623a8c0e9d6b46f471b81a12c892d369738eb518ca2d346958cd1261a151c54b4eb5a3e649542b28ec11d6946f623a8af294b74b7452d92ea9d6b233457e4a5b94b63ad4583c3d507ba46f252dceb50d9a0f541ee83d9160e296c60f4eb59d6a45f62ad856b24193ad60c792c70ad6484c96e86cd07aa0f741ec925f0aca3ad48be8a5b867a151cab18a5a9d6b0f541ec8eb52409497e92f8add160e45f6495917d23ed497e2b18ec91605484e1ee854525ce0f740c7854507aa0f6492f964524254b1e2ac83dd24da150422784df031e0f541ec8705270e21dc2f9878b06724bac37b88690f8e4b1c94582990c8e3e82963c7c7258e4b44a9a8c1ea5d715141ee91b8a5cf2db42b28e0aa5bb0f748cd4b4b8ac6159c5a552d987c6578a968c5651d922b52963d32118cd4af61f483e315fd402681390090d3240aa862d26b218a066a957c7050bbe0a2c5a452919ca247da93ec3f724f721ec37a856b10d2156c3e39584a4b309fc10d82d2a497576c2915249abb6593a923c6d319710bae17682eb1fa948feab28b02a45b49cc169522ba0da09d41819596a4370e0c203520d87d221ea904c1d524d5481660f892b18cd480629991ffa4da156a8fdd6792cf547de1f4958aa3cb1b14a9c51d982225a828ebc547213e12048e6c4e50ab145a61fb9168a3870fdc86b51bb8b46586a8dbc6d30d9a331a8d8c0570a4546a609281330065429e36b90a6a34f0f54b1151a38992470a882c02d220939e61eb8e7891eb132c47a47ab8e361eaa8d0c4c52d75467e0c3957082f307340bc5177877e59522ebc2190bad1e8606d95ee865f0cbc3d05173806e580a8b6c1772b9d145e26b851693f7138c4fd488f8dde223a876d0ed29ad44ce1ea955aa21b193ca7a42598cae0962884c6d120fd441600d950693b3006c4ec488f8d9a223a880c34b25fd436e224852288d711aca8a4f5b81d249ca63fc0e9283131f602c90da98f706fcafe442780ae112c232441b8836109c3834c7385fe19049444c6b83921c249a24c61a7ee40da3b7c6c30d8e1dba62ac13902521e72623d17321b930de18686690d3930967d0855895c7195c8454a3f87c6248a347c1490d1d15f60e8857c924b0f74942407380e65084630407380e64422491c3410dbd15d636b83e922fe4f1c387407380e631fa11ad2fb0de5050e274869080e701cc2b5887b07d230940f9936880e701cc38a871d18fa30947648c7e80eb122c886407398fe153463e86cd226628fc8bb910118f6248c492823521ba21a44378867105620143fa873310221a7c34d866b0cda2b8c6358c470a8630dc62a845b270a4c0424c86bb0b4a169c0398075028614a42ba91050ab212fe24d84be96ff09cc7ad4ae38a9a31f463f910118f645dca21861518e508d663f910118f6153463e91770d9a1bd4437873316fe45dc8998a3f0a9a08d4623856721162b8a11acc7f18fa1b3437a886f0e66467c8808c7b18fa1b3437a886f0e661964635869b0cd61a7c18a830d0566311c43388110fea21a44158923124a150c61b916d18aa116c9c285d108d2126435d85a700e6050c11a85290f0e15d43fc519fa20231ec5bfd07116fd463633386d51f3545de880917718f5050e0a38143222d45de61b84f9188d45b663e8c370cb231ac623845b1cc944ce8998c46a2bb195c85751458b42) (q (ReplayFast.packedGroup 6 0x15acaf45623ab86348ab0dcd230aca2c22b01d48b18b957f61d2935ca83f507c63155f5825600caaa9cc710f9f559455141318dd209cc1d9955302621f3aaa9c34d2aa54b2e8b392cb22fd57be0cb8114abbf04a401955dda26a47e2ae6c56314f1570e2b18d08ab830b940bf55a59a6227bc69b54dda9ba5442098c24f02612c7e6aa8567163d4d3e9a78d6eab43028423247438cc21d0aacacabf0ace2ec242bc1cf10ae07faac2c3d32c49543e2548644a4f7497c43350c782920d041fb90c70dbd40f681e8ca71b2649eca7d525f87ee41e48a9925f21ad4fbe0a49594a4f70d041fb854f0a8629cc6b386df0292431e3df95df218d497e2b593ee919b2334ab9925ea07b49ec81e950f068256843698b25187a43a42b2811d1aea153c53a550f9952302457689bb2b0a04742a78a48a4f749eca8795dd2b430fdcaf795a4a4f7211cad288690f8e570cad0503dab8240f4ae6927b07ee573e59285671ab549ee1dd95cf0da649eaaf7c87b10d2577e2b587c727df4fbcaf155cf964a29d4ad2856510ce35d43de89230a8635a2ae6c8472b9a5706b30903dab82573c369813b07b61bc443487c72bba45840c781bb2b5a40f2aeec1f32cc9574e29184270abd573eae088472b9b1b4c37888690f8e570eaf1818f1e720e2468155c1ab82543e0f9950eab83211cad055b5864e520473155b1aa520d3aad6c3b91b5156ae14c8ecaa87320e4a1c4ec19d82582aad2c6f321ba1b4c65455a19952329c6238c86ab3b1a1c34480d6908f56744238c86ab3b0f8c1f48ca8a0bb417493742afa65a0aba43bd25b10ed56460ea855aab1f159c6ac55878ace353287fc5a121fd2816502856714d155760b585549643557459043bb826a0eea920d241147d52c62099221060e0a64a584b1b963615946b5558595da159464e556f853649faab3c54d162b2c542b385651a9d2c5658c8563162921064208d7286530c7419480d6aabb159c6ab555b9ab2159c5915557960255362b38cf2aa9307340b355458186034c0fe553d871a0a5a2f1c5e3040540f60f791751eff49842914ee19dc23dc415c8f7ea05f0cf4a374f05a07a40bc25884ad1e0940be81784b91e1140f6785903d096a40c2873c45721be439aa99c22f1115545e2b18cf2aa1f32742b18c9aaa0f1534a78550399e6158c67b53c187c64f0449154fd9aae158c6b8497b92f635b2a7dcd590ac635caa7acc310ac630b2a79c3dd0a46482ca7184272992081445780f501f153c6a338d6aa9df5474ae654ebaa32573297fc13b25fd539e82d8c349e4f03447935463a8c6148a8e3c331238d21062b28b228007000c4204e4d80063932909c003242531f60018c7c969b000c5a651a9800646a262ac00318a9414e001905291db000c476477580061dd23c2c0030f09182e001860a8f3b000c3ce54878006521a3e7c0030f9d1a0e0018682a25b000c896400d800600321c9c0030725538e00195a482af000c0ab54d7800653f294ec0032539471e00191c6a997000caee431f80060c7aa5ec0032ab93aee0018ebaa977000caa4547d8006545aa35c0032a65049e0018126a8b7000ca78542d800653aaa15c00329dd4f7e001947c915b000c456538180064e0298ac003262924fe001893ea4f3000c93c529380064a4a84ec0032139091e001824681af000c06b4033800600ca9ccc83f106d4cf630d8a6ca54356d4419505da13e183a7f8c3db25853dae08e93de9e673e842a04f278006034c9494e69844e398a4c8c5b92aad263623193990a45262e029852293131b9c2aa498790a6512a4bfc00312fe00ca4c1c9730d9125ee2b18d5292e7000c82e494d8c72516ca254479853211e249ac6530e0d2426293926291d3000c09b94f291874cf437848a18212058a219d69b02c509e62468ff0819f16a473440cd887a117a065c425073101b63da93488043089ca614003a85a000c03681f301960084219406d8b2a50b2034c1350aa900960a281c92665008e32f944a802f0c347fa400380d2000c4a68017074e0f0449a8f391319005e0368003130e3ccc4508909019e09e408e88c3000626344a686cf0dea219c83c886f0e6621a43da882b019a009400b8023285a0cf44b9897b130623a415495030c3e565c7b5898a9307000c4a6865907ba4acc4c594bf132125ee36780031306168436092a121bd25ce001894d0ad648344c848a98cb2422a13cc00300da261c067898d0d9e1bd443487b521622422036c06d019e3c9a037c24908ed01b6001827912f618644c5806f00da2644454865d0cc23d9c2dc898884f309e4454c6ef000625344c883e9115109e603480030bc218644c5942b13061bbc799907710d220ac037806d13221984a3589890e1216e483e86e912e60f1c2b38279118551ae906894ca85718544c352bf895e4afa94bc3e32a7a41ba869c3dd05a93fd6367865f04693dae32e944a9e67000c7994ecd8cb23f6a05ec0ad00f101ae38c946a80d325340348ecd1e4e032c05e8ff5040a01ac036839907c2000c2a18f6a9feb25340348ecd00d601b41cc83e11e4e000c2a38f6ba52e25ea766c0031d9a3cce2a7942a9d9b032c05e82051142000c49a80691e4e25342a1897b0292434a034d4bd0c4618847fa894d00d23ccc36c80031316260c7b58ee311061ccc34e83070c363b344c34f6b80de) (ReplayFast.packedGroup 6 0x46dc4619561271236dcad28caeaac346dc6e1927d19655376225852109565114a53c0d32bcd502e1af8522871318541c4533988c2516a577d6bd2d962bbc2b3933919112bbe5788af915de116cb2853398ace449c6554ecfade62e7a5f6cb130ace344a1c4c61907120eec5f6940b07112fb61c483bb17d90bee17d919487134ce4374834504e60e9c1cf838907a623e44ec83450dd20e9c139839b073e07641e9962f0752520a1c4d339068a1ba41d3827307360e7c0ec83e107123b3c0b194dd004e529c378886910565c949cb8d32a92b2ad46a48a3f1bd54ce699c8bed0dde52542aa54e196c62bec566838516d52fb61c494a50de621a44158bed29c204ec29184572712558467354e1a94a1bcc43487c72dfe538464a8ec919dd5acea529561a4fa38aaa70d6e52dc52ebe1ed94e087132ebc1c483bb28170e9c3748273068a0e6c9a9813087132ebc1a286e9074e09cc1cd839f03b20e241e988f9075258bc4ec9482a75711fc3074389a7560d1437483a704e60e6c1cf83e11d9e54741c44ecf868a1ba41d3827307360e7c0ec9181241e102c76780c71f254eae1a286e9074e09cc1cd839f03b24eac1e9940b2c5d520e9989486a8170d1437483a704e60e7c97f9200a7570d1437483a704e60e6c1cf81d907c24604907840b018e3b3c1138f930866167ca4193971a6d3e4e1a286e9074e09cc1cf815d25ca4f7a767c3a7255a55c414b4baf8dde40f499c8baf07763b3cb94854f236e1bc443390792e563334649891919813b3e1dd91b72dee153c378886f0e663e4c09a8ece9f27334c5cd940b19313b3e37888730fb2148c22b91212e4d2ebe99c85e11f261bbc81e91b70de2219c5d78ecf07a60ee438e81f32756497cab053ab9cae4eaca2b4ecfa36e1bc443987d92e525c748db927c975f52548db86f110e61f64b7b8baf173618e464c4baf8de2219c3de8869107e2ebcb8d91212606168c943845d2d66299c4b78ecf1a413e4e99c8f92ae573ce469391691a355c6e6a288730fb2219c3de971b175d5ca686e8869107e395c33091fb2b6e59ca99cc54326715c76b8e8b94ab4b437443390790d9a3ce4ad2572797fe5c6c6a253a190da521a99cc5470dde1b9cb93971507b64be409d919511d20db41b984570b7611fc19c822728a6063ca8c85410ad6508413d865d0eb64624b7a93010d6e4ce49d057278dde0ee438f971307b6517ab92c59f0b7616f42e495f508895c8e127805b06e55c862b18d22959715945654ecf86823b3c28f820aae3f57d49ef8372ae3b324c5eec31122fd2ebe5d78a2d147e2f72b8dc31107c6104ab8cc3e91cad5c5e1fb8e56ab7f1984429887f2b7e1a7235fc1490d7e1b7aad2d1fb2b495c5657986d30de649ec8cd571395e63ce48ee57118232082ab87c661214d5c3654885651415082e3de81490dbe0e0410582ed04c61e4439285af0a3a1b02b85c421189958a61a09628ae131c0438182d4ae0f158c53f56d9adb2333ab82cce705362e5ab81c56714fd5c062b28a94adff2bec5b18acd282a2c3ab7ecdc70ace2daab7dc34107a1242681390231f164084781890920511eee8b387bb10e61bd436986cf19a959de1ee80a10e4555d600e823f2ae95816b3b960496ef01cc60e8b77282a3032b7cc5a926715a9e36796a6ada35b4457956f7ad6e33720ead20903aa4a6c1b656f597a2158c5f446558caa02bab66ca83147e3682635cc991a42248c53348e9826e093c12088e8826f0f6c92b8373026e516a474c3db11d2516c1b64af3ad9a2bca26ac4d518d55bce1c28d0c95e72bbc2b18af2ade334242b38b08a49b159c92656a78da21b4c65f4a0dad4e2832b77caf70ace32c27f5cfeb05a95bb607482d8add7118401956e9a7b657a431756e78dde40f2b72c5671e4a371ab71cd0f0ace2c3ab70cb97192a304ca9b8cee97db385466c8bed2d6634cab6fccb50ace2beab6ecc490ace2b923a6c2510e995b6e23083472be95b662b18cb4adaf0944a3a56d58cb64222b69cdb70ace2d62b66c5652d995b467b9916aad9f15642af86c90b0e49aab66c56719595b2e65c856715fd5b2669b8ba5070a34c2b63cc8f2d8b3b2466e56c38ace3422b60d6c1141533266648563195d5b062b38a78ad7f37c42b28b52ad7b2bd42b38caead771b343864e019c0234a466796b317c95ade69b8e1917e25ace14d90c8ad5f307c2b18c1a8307060c21945b188c216c2b56cc5f0ac63112b55c56318c55aa66cc856716755a9e2b38a7aad47159c58e56a18a9e4c22b4ec2991ef55a6e38e9088ad330944b0356978cb242bab4ac253048600cab49d5e91ff5108e20083988833106421145b18b62118ca6b569187b64aca2f1c0d30bc55a2e1ef876cad13159c56b54df8b66537ab3dc3e9183d0ebe1d7840302b20e628f9d1f32cf547b60ea91ec9fd73fac16c42038186034c1014ae195c2159c6225537a1ba21cc3ec88690f8e0fa4a61953722fd5a1e5a885671b5d5a1685f94dead07159456f567bacf62d1ab40d32d05a959fe2b18d98acf7159c6d251f38aca47ca270c55b09c21eb2b3cc1750731088e1118648abcf148caf3855aaccf58bc1cf545d817e5172b30cc4d2cb3158c6335655809a148ab21c05305b90e461c88540ac7b296c16d562f868a0e1c0b1810906d957d609e95f4ac4b16240eb855eabd3)))) (q (q (ReplayFast.packedGroup 6 0x495240acddd154a28fc69c43ed8dde15541f68aef2dcd1eee8a28cb287db002c3dd96e71e720fb4b6196a70de221a441594a914b21bc4434882b2712115ca548523022e1a3c68243edad4e0fb45808b0916162c142d18579a0fe19bc58943edad4e1bc44348af52dce1bc4434882b07da282ca548a0687db1bc443388110f7a21a441583ed228a4cca1f6c5a90b162c9c237814922121afc296866f0ce20fb42bc88150ad12bd64158b1d16a252a45964a4f949e1ccc41a865f019e512c5614a4f8de221a43e396fe8f77002cb5386f110d220ac79c8cfd1a723a1469847758eea187ca05800b2d4e1bc4434882b0dde40f43dd8a4f15ea58bc6288a4b21fe2932628d6a72ac92bd65698af721fe2bd2527c07315f2559452747bb8dde1dd481e940b078e002cb5386f110ce1ef465d9299274e089c98187bb18a23084a06ca3f14754e9e9d3889b21ce3ce452e53a78de2159c195886f106a4e9c2d4940d04ba0a5c9db82d30532432460d540d8bda11bc61f5299a532439c999ca0b167228fc584529995b62b5451f8a0299771bc443387bd10d21ed4415807326663abc94c95611975502e3ba86ef25d301ac2aa4a8b9a5e52a468547758dde1dd41e392e9049a002cb5386f110de20d4545940b2dde4f0c6098afb2aca2942a05c6f110ce1ef443487b528165034a1693492e0550b659f8b0f147e2842a06cf39184d502e12686f110ce21bc41a93c3103a4e9c7b98eaf2d5213cc50653c38b524a0c32f8ff5053217ac18382d304ba52029d3cf3918452a2eb5386f110de20d40398a8b19462be466f8ce7149e3304237956319d61af44e74a8b9d5e045c54592990a46115c9d393c3155a226c5b153c390de1fd4a6a8b1ea74f29f444d8b2e8eeb4ba4126813708c2118c2908774826f0f649be8137027a148a999cb53153a4d2403952e98dde002c312529996b604745524a8b967a047454551d999b2335466b80cf1979469e9c494a9196a01d465851059a5e34cc0678d1680eb197c03a84ce9d0b45146864cbba28a29f21c8c6c50721143e38c850e816703949e140b1816602c21ddc3d307750e261c4919497531c5c8d34965805e44124b1c38f23b101de03280768f2f01943cb495d80c24ba211dc037047514f606e853c92830b9c7424843891e210a3bac8b50ee9226e369958c90bf0c1c42f40b181624e9a003c1c3000d21f6070960c8f0b03a4b0942ef85de226a3b0c653297104de45a8784819f1b6c0674127824e04da360c82b2926168c9c48b8d08ae0d4e368957c84c732ac2b18cba84171bdc43387bd292625945d4411fa82a285a005c6190c2a1bbc81e811f04c621f41a9800b19b232f43688caf1186198466e400b80de047c377903d04c621f41a986f710ce17843698f730416002c4ae8a5d09e6345a005c5e1001621a43e3941489e701143de833b09e65c42005ca2300162f4a105cf730da61bbc81e83530dee0acc1058a5d0016345a105cf73044e1b4c37786f710e61f6443387bd10d21f1c1e3957907c60974a58400b808a219c3de833b09e621a441f81190292082c1c0800b25324ef43b0823886a71bdc43487b51056219c2d19389266a52a4873845706a6437c36086d1195521f6a01826287d7045ca16426380de047c1318c272b4a301a131c6ef207a098c03786f710ce1ef46088a3b147e3142131c6f710d220ac08f94a900de502c08fc6150dde40f403780730dee21cc3ec88670f7a21bc39988690f6a1784b6b89411a6237544f18cd7153a3854368833b1ee6052485d811f0dbe0e041f583ed0422098c43e879109ea1cac8388238928301bc377903d2dae01cc37b886910561784758823304560d4c4a1894112c525965138b95147e2f5a4b1c6f710ce1ef4a0694ab14c2324c4b2896326660e0408c801505da029a4a0c06f128201ca4a1c4590b4a17224a0c6f710e61f64433881110de1fd4434882b1e72293c6608ce71286250465990bb02321b44675845b09f2230c9c284990cd619b435d85a502da445c9cb81c90a514b660c792d8adaf01cc37b88690f6a20ac757835719ae1af49c28cb2ad6713e4838562f982252a460550e78dee21a43da882b0b46439c9c455a5ae2e30aaab0c11d167a28fc58654f3a80601caa16c869105611162229388a817312460d8c0b295e31321ddc3b92dae0eea1c4d2f928590c76138831d052d01be1c4806f077e0f641249474941f159c57c436b94fa159c507406f871201bc052c3272b5a0ee41248baf027a0dac0529258a7571b9c36393ab28b54d9e16e82db063a0ac2037c38900de19ec1248baf2b4a0e2433d806f1b5204f41248baf0c2a1bbc81e940b06d60c1cb17436b86d6092414b93b701064d9c06091e4a8170e240378da9049245d492c406f8712185433d8249050601bc1ec937d0dce150cb8986f70276465423b886908ae0ce4363882b0f8e40fca7994070ab2063c2b5852f0eb646249c483cd19d60f8c6a2406f871209241ec86150cf61864141940b06e201bcb28884f2ac1594601884e18f5a12ac069929b09c155861c483d90492185433d86190506502c1b88291056245d49b3540b8dde40f436286c72816115cab0865d0c1e200c612562fa36e1bc457788730fb2105c93e8becab4b150cb8955618dee21a441595612b4a4e248fd84091c395696b598ce6aac3) (q (ReplayFast.packedGroup 6 0xd0e2d4886f106a21a44158c0d120624046088b6f08de442499a8943045208c42f6867304c21e44392851f0686218212fc6ef2d4e1bc44378733106a21a4415825f0eee15521f5c82b2c5d097eb5391a723b1052e105807107da002cb5386f110de1ccc3fa8c931982052c12f8b9507d6187c67343eba896199c675425f928a08b430f845719ce5354659414bad4e052c378420b80e2002cb5386f110d220ac1058cdf2d4e1bc443787330c3e3384658935f0cc23392116c659049a1284291942f0b6a04e4aef420b99be3354a548cb0823f0fb400596a70de221bc41a87f510d220fc41586ef02762bfc2918457023e4bd40a59389197a476483292e9172232bc257952c829721a441587bb19ad047e66a938919bd01c61f6800b2d4e1bc4434883f029601c408f8a0b183233f45ce8cfb21ce33e430f87ff19fd047e57f96e680e3052c1f6800b2d4e1bc4433807114c2047c577820b07d6187c2d486f110de20d423785ed04be019483f8671019e219c40887bd0fea28dc5318969175641540a486bf1ee608b43ba851f0a3a14b439384571356419427d8d0e87d729842d496a720fe11bc37783c71fa216a4b5386f10dde439c3ba8a5d293605247c78c510aa9082e434883f0f8e2e845528d170c3e1ffc68e411f8de221a4415813b15fe148c22b93891a5e345c2d4907f0cde34da038c0710c3e082c27985a90296002cb5386f110ce1ef44378835023e033c884866f2929047eb5386f110de1ccc43487c7023e197c461944b1785047ea0a8bd880e31bbc2bc83c7041613cc2d4814b00165a9c37888730fb2219c3de886f106a1fd443487b50a5611bc2f6825d023e50348018775044e115c24a8071052e0c1c20b411f8de221a43e390e707d61a3c08f452b90d21f1c2958aa5a1ce2dda2bcc20b09e616a40a583ed00165a9c37888690f8e20ac09d8aff0a46115c9c4852b221219bcb5b452ba82a2f4a279c20b02960fb400596a70de214ac279861f103a1bc4437873310ce2a9457a8579154e289483884f914f52bd6437873318ea2df483884f918892a96437873317aa377c83884f91b3113ce37888670f7a21a43e384f3154a439c51f811e954b207454d857918d114ae43387bd10d220ac09d8aff0a46115c9c48af48417052c1f6800b2d4e1bc443387bd10d21f1c3778b09078e01cc757820b022e2a94295861f10ce1ef454e8a3f1ba914ae437873317ae11bc2958149144e29f4b598aac98a305940b380271e4d2f5e5eb8de52d66366a584c13b07b6148c96c945295ff09441c4414b87da002cb5386f110de20d437783dd02962c2467e8cfb18a20f1c57f96e719fe09349e14c5184920e24b734b0982960fb400596a70de20f7443987d910d21f1cb73824d1d99052e1f683dd15fe052a577c81d18a2308a0a5c6ef00165a9c37883ed0296298457783c710ce2044437883519762c24067846f14c60524296856b0ab25404a94909f02c63e3a584cb091a3932ee00596a70de221bc41a83ed029629843778aef146e219c40e8c5194be15e468c4aef90de20d4434882b0276092497485230712115c9c4910494c35a9c378886710221ef453094ab1a362bbc69c414b87da0f740a58aff8cae1bbc40ad2b30aa913ce62990e71ba5052e377800b2d4e1bc4434882b10de20d439988670f7a20441f6814b15fe0f1c3da84f318a22054801822727863c9455a4c5189e61bbc00596a70de221a4415886f106a1ccc43387bd10220fb40a58aff078e5a9c37888670f7a28fc5848f251bd52c262d486f110de1ccc41a865f099e4f0c2f488c3044e093424593011b2d13ce005814b09e62a9ca578aaa89e72c24005881d0dde5a9c3788869105621bc41a873310ce1ef440883ed02962bfc1e384f318ea314462244f390d21ed4433900309e64332628d6a70de221a441594a907ba219c3de886f0e6613e434f830715ea2c9e126865915d92c26005814b1bbe52bc6f14aff8276092497485230712115c9c48af515fe033c2378a9f07c61afa57fcdd71b2e197c9af4af5953628fc6e9414b87da0f7400596a70de221a43da86ef0296195c19592e9078e01cc801822715db0b5416e906d2901052e1f6819d00165a9c37888670f7a21bc39987f510d21f1c3da882b0dde2bb41e380732006433408b8045154a2bd4237852b0292052c0908a7d155a1d9427c87410d3e44c424b452b90ce204443487b50a56437ca4d8f8f032705940b3811103252bd61598de51b364d7c8a28669234a41ba576c8670f7a21bc3fa800b02760924291838908ae2a942778db11baa535470a4aa59bba28fc5524a37983a308c0678c26902b29040678a368eeb21a43da886721be41522bccf7309e63aba1f6c00b07da15e440a8774949f159c6444815ad4e1bc443788352abe159c64d8cab1962033c30f96de8eeb15e40058af115ee2be457685a9221219bc57f4579902a0fb42bc8f392a9a002cb53861f0de221bc41a85672dc6342c0678d048af320543ba800b2d4e1bc443487c70af22c04a0a8abe902b20545058cfc8af3205400596a7149e2c2c58285a90af1293e3ba83ed102a002cb5386f115ea187c3788a4f10dd2bd643487c7282a2b2240ac00b2d4e1bc443388110f7a20545058d1b14c252ac577c46f0d7e14b429586bb20fe1c246a24a0b80165a9c37888730fb2) (ReplayFast.packedGroup 6 0x2e326a2c4f709fe29fa69cd0bd02ae1932697c6531cc53386b738a7284e309c467080d715d61822694c7170c363232691d09f0bf21932675c28b28fa4892670d59d04e249bc25280d699bf4c443264cd79fc2123c7f240098012191a66ad09f0bf222e2661c6470c9202544b94ca39f6e3bbc15c8fd484f309e465148598bfa2162660c0c101a207fa65ec6ef00de189265dc3d3068a1ba41cd8403068a1ba4b334caf8bfa496c851885899473a0473e848b1cfd09e613c8491091e3fba13cc2791fe52dde01c8037000122264448b76992712442468f9e991b3c5421c4c6990ae10e2630d307010604f41b94c518cc23e6a606cab31bd2300467681491dc12bbe6308aef27e23a625fac3bb0aa92f4e2a68bd283ab07542ad4bd387761c5c1de83d317a610e4856857d01ea0c8c5ebce4d0ab52f4e1dd83bd0cf20f4c0ea8ab10ab52e5627c84ff19592e4636385bb0b7a2e36afa836c96ef360c6c84b2789ee3712584c51120812bd632f8bf495df4f9c2458e9495d703548a84ab183ba418c06a840e954f1774b6d90b48cf31b941a288f90e2e0ef41e98679080609ecb334aa59cc23632545d29d28d529866c38e2517f25acc6de4a5d88c64a7a527d0830de5282e5f695571416159c5829051161528de35f80cf1b29282e6898d0519e641446854a098d9a19849c3495b8cca112c2af49018fb61272471d2e50f3a535a14ecffb2bd243ca108c6d12489082e14e88e280170844005820b1966082c00585631999098e11382c0801708440054247844e3ac2005c20b0016098c5799331025e2594a9d8665031e091c4808c8d181e4a4466949018ac6322460592911971098e105800b15e6151c09782630da2148c22b91211991082e005854f0016151c36989010de6219c83c820b12b6158c92f8e0492b7369c6e1931f1b35240610589010422349a480c20b120122d6049808f05b521f632b8093011e597416c4685877e4aea1c4c0e300f1095614c928284173ce410582118a9e002a09bc8b504aa04dc342953b08c6516a105d1dd0016153c005820b0da61bc4097821119ee341c4ad953b10de1ccc43487c712ca148c3328463031e00cc1a083d105320a6c5d183dd0cb2187c12282d51a520c1cb0b4211825e05aca9d9517266225941088247848e0e22108d53b0a46115c332818f0da61bc443487c70f6a21bcb57856320060844b158b9e8ccb54142ad42118e661fd4159861f1a1e13fc24c869b0d3e199443e420b8da61bc4434882b041633dc69194a91a0d082eae186d32242082c108452bab0e2c5a17dc2fb175d049e8ca92f908c2049a1f6c13902524a721a1c615164d002e005852b06860fb42a18ccc8a5b293c5754343941214ac579800b0a860d0a1f5c29b0cde51c21a1c52b07d6465422b8aff0dee21a4415834287d728241f5852d0a561d5c37b88730fb2282c7648c169417282c9cb86392cd9282eb828eb919dd0fae00585430c3e0faa296c52d1413150c005452d8016296c295852d0dee21bc39986ef078e0fac12686590c2a2bb418396d91fea1a7c6508ccb09ee32c21f5c52b19921bdc43487b510564e2422b8523022e5b9c85883ea8a5b1864377861f0dee21a44158a5b0a5a089c99a96c6928b1984a2b8e5727b64bb434d493d85ca56a2481cb6726922ac2421c43d108514ae79c852b0016150c69389018ac634323bac4ff178914ae295800b0d83150c100452b8a561b0400587750a861b4c37888690f8e2404a5794152de924067008f250f77158c6e346bf89fe133a295c00b0a861b043ba86d30de221a43e3852b0c2a1b4c35f85631a5237ec4618cf68eeb1bbc005852b0cb21b0484585430e3d1b0630f852a8d7f3b3c689468facf6319a296c3c70a3d14ae2958f390a5919c63d685228a5b1b4c005852d0a86588a296c6f110d220ac005938908ae4654296452b8a563ce436986f110d21f1cb6486d30de221a4415938908ae1f1c3da8523022e43345b8829b2c1630aa2f6c543165514ae79c852a8af313fc6d1452d8a864772295c00b0a561b4c37886192dce14b460d90e71a1114b6437873310d220aca548d3326be198469b452b8da61bc4434882b0a562a2c67d452b94b61b4c378886f106a21a441586ef078e14ac6849335044e4f0c28f8d0e8a57296c36986f110de20d4434882b0dde0f1c29582270da64c0c2a197208a574f0c28f96e7228a34ca28fc32b0cae2bb227dd06d052d13ce4279278895f027c06b4495a92246521f6c56319650d0e9c48cc884bf197c9bd84af0d35084687396ae8417115c8ca414b9472051e2b18a34823f28242b18a0680e3280c2b38a3480170fb400596a70de221bc39988350dde01c408f8c871942328cb738aff078e051c5c480230c3e32920a3c24d0c3e4f0c652411f80e20fb400596a70de221bc41a811f0416052c0a382111916033c30f8c948423002c1f68071023e082c0a581470c3e01c4105814b00165a9c378886f106a1bbc39983ed023e0f1c0a3821104be033cb70425f971a008c30f8cc2842316a4b53824d0c3e4f0c66191090cde33ba0a3c6ef078e5a9c378825f068616a4b5386f110de20d4279846f0bda01943fa88690f6a219c88486710ce6084413087930d8224f452584fb08ae526c832849501c644fc0de814702ce3e3a27dd0fb0de113ce65e94931719))) (q (ReplayFast.packedGroup 6 0x18fa5c6cd2d07c6334a3a6d01b01aa232231fc1271cfe02942a2863e8cf3030406186928c7f532449c85588c6b1a2c4b9863f0c6a031c33c41279d9a348c09380a50e3e45dc3a68625232a3a0c383865b0d0e1a2475d444d8b7e32f2093c0a51a46505c47481271d423a0400f802f0062348c0528555027646541b68b8d089a32ec8f386c50a824eb40eb82049d9b1a948604ea18c323a067408e9f9a463a5657f86249d0b3e648d68f969d0316ec052871f1cfe197469189890aaa144457f813b232a2ebc292903d08ae53ac38385410cb615ac31382270bc2101c147827b1d022a9c54a94c520953a068fd8f6f26021d6c35b94a50da6214465c4e7f9a4602544748e7d889646523acd66907ee1d6272ed64b05a913ee8ef84fa9a47348c2a78e5c9cc7002c8558e271a7a3b8c6714c61a0ce3182730c28b0ca251f4a0c4e5d9a4639742a891b89cbf21b4b2784a3115d3976691813528ea09441138547236e511a4ecc9d902c938963298d389bc3389c6fe856d1bc1380667681491bd12426a8d89089427159c5094b8d839a2e32694c68b00163dbc855902a9a47348c1b9836d0a46090412783491a51348e691812b1bcb567c9664dd590da4f7a6cbc43115dd351631191b89a73002c8dc4d29a8fa593a4c4c6e11311348e0528200997b193c8868644997751f488684e690db00bc4364caf9a6613e46844ca5954a57d25fac6230aa92e462888aee954b12a43d649779b92159c5b648c985520022436c4a92c9d213650985671501208e13d96788cf316fc66190a30d25161e2df864c8b0b50d42ad44538d92114c3d643d3894e16121ddcdbb0ace2d7a1dcd03f1baa52ea144d327169646e4a2b919a814b0ee4052427185a60b743299538814b0eec05283d304e1029605295fd051102962c380a48b1f02540478f0512ed029605282890772049e1248bae814b0a241dc81270cf2188c1e983b905122a9433c871b08720f84052903d10460f4c1b686c506720dcc11381eb03c22e34998871b232a3fc443694530c3215040c7856b0b1e462443d8e1717de547c708458f85f620a4418882f20f2209443788c90b1e13dc876884d1b92168ca199080919343b4a4b8e0a909b43b46e1482382760a2233cc28907a60ee4a39828903d61b14552933105120ee405283d30276465443694532a3215042b58678903f13fc2c7467987a60ee49988289232a21b40528545207a0d1c33c8baf0d8e1b14a108625103e1a24464481f851202942a283b9232a115c65e884d1722207c411882b0e660bec70d8db51c3e0bdc70b4b918ac6163c8338dc4909b33447038e031c1621346fa4aa5a6622a92553ce6f1f152a9614483b9014a0f4c8ca972308ca112c191833129750a2614485878a860292144c0a50a8a0a241e9969917ea189447c8013014a3e4c04a87ac86cb32945528c9a85130a242a280a485130d941448b910b0e4b046cb458787720d945c88bf5014a0cc4191933107a60a243128373216a2a9c09e86c50d8e516c22a84a32402035c2c3854097234cc41dc80a507a632bc23f8b91247a0d241a3971e995f0d9414483d307722fd428883730a42185465d4365877202941b283d306e609041e9836d06921b1c36283730a46538cb67436587762fd41dc8caf068e0d9414b8d23198209d2691cbf5195e0ee409e933128b60294288861508fe40f42908aee995f04ac09e9331014a41eca43862497eb0ccc5fa4c698dce1e74307486dae4621b25fac3bb07a61c6c1dc8439039e02940ff80bb17ea004c1d48345271a49940958973169130962478f8e97eb0f4c38d83b918d12e36889956902c126762978c2487ff38d404b83ff16ee26740b68f2b1e8117ce2f9967495632ac45c6848d0922411a558d0451d3e123c82143ff87fe05b40008f4b056e3d0a1ffcee51f060adc7c443bd8b7248f2052cbf50a9a02945fa8717077a0f4c1ff9195175e049c90586790ab20a24558843897eb02940f98bf498c3363c6ac84fd1ae502961dc80a497a7052404b4a7194e229a427e8a6a971b3a842458ea2814b0eec1e980a504e303bc63040a587a60294ac9827091934c3c325915f0c1119e6b91809508962e32138c0a504e219e446445fb8bf60a5a464c54b07760f4c2aa85210e3a40640fd8373002656b44648e832bca090414494e308722bac69c467984e20f4c33c852106e52a566a28a9509f229da138c0a51a52152c5e9828b0c4a0f4c85a834706e604f447c9331171a1b141dd85552032194c13882972a46348c22a86370c1d09c60fd827f03ce09c25e9cd29077609445e9862507a609041279331171a00bc1dd82510aaa166c2918365195e32ea694c0a507a6186c33c88f9216a0dcc99886c7068e04f45c68d290fbe548c66f8da38952115266fd09f19bd19e61e9871707760a2433c84390a9a215a6cad09f262222e2552c4fd193919e61dd8678814b2a94052933107a60dcc09e90b5068e2e340fd8d95052e0c8c6d181e71bab128c06b4da3814a365eb29964e9b2b2a9405283d311f21c7413f843903ce335e180840e9927335c73d460782da3e3a0eace5d1926181a052caa5014a0f4cac2859503a9029655280a504a20f4c38e82890872196c2144cbb95de40f25e9c62504f632ea303c6071cbd02961dd80a4954b0eec5e98554911322245524b8da8b6) (q (ReplayFast.packedGroup 6 0x9f42a0856b00be2e34101c5631a260f8c65c4127ae2646e2079c6950d6901a603480f30c3e049c2a383db014a09b4aed854f040624e4190426d826a148a079c0f300d2049c1ed861f2bb63794136436387260dba190d59f0ab509b609380a507b60802079c5230a421aa460681270a9a029438283db00d2187c81e813d080e1c0c190800b1ede03cc2a1826d0bf50c8660686a90a86049c2a6813d02560d8c3769331130503ce07982930642020a354c0a5024e01a43118897024e01a431180a506d20f6c09e812b06c6101c1ec86a91ede348c8a080f30526020c05d80bf12e60b5c2aa96750d9214c44844d23814a01a431181270d523dbc1b4861f207a04f40958363181a101c1ec8705266225cc69146a9814a01a409383db0e061c1435480f305261ad432e89d90812466a354c0a5024e01a431183690c3e40f409e812b06c6303420383d90e0a4cc44b986a91a47348c661864511664b0414b86b31561348e3538ab12cea4c42354c13d02560294093933112e63034034862306d2187c81e949710de20d4a1983d90e0a58148fd85a10d52330c32288b325820a5c3598aee8d53197435496410bd5303630c80688c6b170431a4baf801630140058e2d1a965054678489787b634e217dd525066d09b6aa2848680d30bec128826d00d2153431242fb80d2153413680a5080e0bec44b8d289323118c99c489784da01a42a586252502118c230945b0ce31b242a186ec85f709b4052812707b21c14291813d025619c417d8625253a177a338c26d0c7e1892136c61b04da185481e426d824e0f6c136867106d2224e12887538ea6492429147538a3e148a17dc00b018e032417d4671824e09b41ed86710ea60f6c290836f0692593a3a9c61529b919c609383db0ce201a42a18127014a186c136800b1ede0f6420383db213e153c2fd85230a8657248a0800b1ede101c09e80f301064b8444b80f1201230322fdc59b15610db6a8c88930ab50d86af6929b2bed09b630a81270e0a0f64136852306c209041b695db29c50db62dc8eb5261e192a1b0c12704da1c1429180690a8602942dc83d906de1b141a38349283251f484f8051132217ec344909284db049c38283d900d20d8c1b480a50a9e04f41b0840704da0db4905902086db01a4093854f014a186c1b683db0d972c1c2b38bae84db01a409387050a9e0da409e83d906c60d8413685b9044a029430d836d207a0f6c3658753197b46dc37896bd24f65b4a3a9cdb51c362fbc69a83110ea51b2ea3d845b175e0a64203932d0d9617f46529485091632f45e78d1128da371265ec6f110ce432465dd25f17d9329665b939719112ebe7b7875920ee219c3de89f72d965b345f649f787ee0fa464443618b7217c432388b30552548c060949c858f28fc6cf4069824e01a412882c706d2093c1b089f70a4611948da86f90c4927de052800b07b6186c8dc42c7824e0f640348251049e09041b48705058e148c3a6c4652bb651f42df874c858f0944127824106d21c142dc85232bb651f43258eb5058d27ce7ab8f59091e392a1b6c363077a0db2034c12707b601a431089f313ee0dbc1a48bae97a749b4af085571e652ebe291851f2c9d27de09383db13e6594409383db06c601a430d89f30c421be43648fc90f5927ce09383d900d2186c1ed870513e627dc1b786c7068e0d2446480d1033616124fbc127014a1c141ed80690c42186c4f989d9080e2c5409e81350a2227dc018920b090a2ac404180bf28ba4a6c2ad49f7825604f431a9281194918d64b986350126330a4f9c54500d3029409383db00d234e228fd429294e22ba034c06906de0d241a386c70d8a049c1ec87052832147c4f98625213e1c144c886890a4651f402890950bf527ce30a828b2456398446480512a4a0a5a4ecd1dd07d2466a478cb690ace371228fc127014a0f6c1b9c547040101a6052812707b601a469c436d80160d8c1ec923d027a04ac2de879d0b76428c06382fa80d301a40938363077a18940f6c5210515049e0938d2306e61db44788251049207b428f89d9049e02944f9854d080e002c7b7813b232a0db48f391e90672063c5538aaf156e28aca8f8aa893e718641b9c1270a9a0dcc74f48f1975e348a474d523052d161e64b8a65175a2f4c68f43739a4651cc691837325f223a217dc69105f50dce6918cbb0c36185436386c5024e348c2c38da906e6508447888fb8cb647c2478c02b0d0f1a1c34492928b0f04ec691451f8a86049a096c0d51eb9049e69180a5024e04b217dc093080e27cc47d89ff13ee3dbc80042379bfa158c6dd41279a4608dc28f80a5024e23c400585870c3e188c81e8619080e4654224813b175e48441b69453051e0ce40c78cbd05f6387c708866f1c2d0bee17d95a7105132f6824904d091e3a9a478c0310952113228fc619049245dc28f4587814a188c7b7800b0c9e16fc73e8644847b532449c42379a4632ec2c381271a4608dc74a862102761bec6d4945e846f186c2dd88f104f62eba002c237000a08f22c3c01f005e00ac01881270b7e32f432285870ca60aa406880d512fe16242a281270b7e32f432286530b0e22cc69188b90c4a23c600f802f0056183c63486c511e2155265ece7d1a45049e69180a5024e04b6474812d282d049e6918127197711248ca463f84a20a2a093c1270aa2) (ReplayFast.packedGroup 6 0x4dc002806b026e00140d1864f2d2202e20d1c0a500d20f040d18c971a960efc5328137068e1f243e089230a86347a05cc1a3014a01a41e080b8834704dc00280a50016193cb488bed000a04dc0358005026e0294005864f2d2214b40528069000a04dc1df800b0c9e5a4430c82ef1ca21084af1818f0346550458241a3814a01a400281370016193cb488e512bc606840d1876d06ce02a400042ef948e297c93d90ee840713bc22b92b306ce148a0a2c3410db20e1414d87c90f9a45bc72a87c1110a0c3c18486750dbe0dfc86b8145289104de052813704060b1e5c683e91db5080e101856313ed04de03483c1026e02940028619058e382c6688dab1bea37f481e914524be20a2163d40f058e23349fd42c78ac632da09bc069078202941639433026e40f417793970dea21a441580a506be158c8a28d2486bf029424a8d0a85df50cc37a88730fb21054b1142c78c32001209bc06907820294002861923722764a19903d026e1bcc434882b10ce47cc8a28ca524be466a09bd1fb2d8e4bdcb0d407da75a143a012d2c10ab2543429d92d4800b01a41e080a500fa009400580051a8e33b471786d90c2a42acb23400580fa2bfc052806907820094005897706a201f42e280a5080e094403483c1004a002c7b783ff0d1642ac7e582c7056600143c391190cb20bbc09b8e4f10fe1f1c1488283202a59247f6830d053241bca0d42ef8016325c68086d906e10b1e0058f6f058e0d7c1778e4f110a1f64209831106dd0ffe30a807c86bf002c6a18c97068e198436c8e3c85df002c6718e6317ee0fbc9e4424980d20f044bb41378016398c9e3937919c502e668885671621009603e80a500d20f0430a8137004a388c6a38ced1c5e1b5405c41738b66089467540b9aa12591c3e9865d0f8e3d94acb4025826e02940128d491e7233ba012c0a500d201f430a9433026e101c31f85b30ca209241488457077e3b2437988670f7a41e443787f519fe34ec64a896714c625a49a083f721ae0d04012837d0bca124c05c9012826f0294203807d0c2a18fc2d98651049201a414a828305220f041af8f6f026e352c678834105de30140b982990f8a0f2a09bc0a500d20f041af8f6f080e01f430a863f0b661944124829505060a441ff8521026e0dbc177c31128da104c7ec8e8b20261f5c071848f0e660bbca25436f97ee199c1b743ff9ede340469e86671c9e220c399935f1a210d7e1ff80a500fa1854a1986f310e61f6431f8521026e0d7a1ffc0a500d20f0403e86150c7e2bfcb2685b3132219c48ee43719f3613e4688436f86de25345cc436f87de4bea1afc4150c7259ca1aecaa119b6248c6ec43478016350c64b838517590b1e0058c051c5e352c67894f92cbd01f603483c100fa1892124d2c123ea19120b9c6532c9105963b78cde80fb01a414a82c702e6059412483db06ba0dc4362834700d201f4148835f084e0d862ca855886bf09c42ca80d5069322bc2ac434780fa05940b9824907b60d741b886532ad60d241a38069268e0a4416e80a10b2625fa1aec13b02c905ce163807d02ca0f6c034828d050604ec1b8854311f60f6c36293470d0e05ca163d19502c9075604b816d1c6905960ea8753014a01a414681d507820d7c03e8543207a0a0c14885e1077e189c29195db241605941ff865d0be217dc344835d06c23dbc20380ab2bf2161c1b7826d0a3e33143868f9b110213e43e08cb7058e2a021ffc5b90a8605cc36283710e0a0f641ff41738b7205cc307435f80fa150c052806907820efc36581d50a4601a4052800b0b7201f42a183bf24160d7c382835d07b217c41ffc647109e0aa21afc069077e576c0b280a5001616e41468283052217841b886c502e6183c83e868906be0d8632982dd084e593a1afc6f710ce1ef463588730fb2002c3138407015657e4209836f21ca0c44b7e41738b7217e484f927720ba193406a817283ab01a4141828d00fa02941e083bf06be0d9c2a1852128f6101c81e81d500163dbc8528ab109da0ffc136851f198a314413ccb650ace37020eac5b90be21b242fe85b9275e40f4203854328f614841b08b07154a1eb4afa82250c7610c413c81d506f25b2c2b389f686c314841b08ab08a3f380455943ff9f2a396c2468f9686f72bf42b38cb684db37b455b814919e108ee5578ab30cc22ada0b9c6532bf101f603483c10c4a01a414a8069077e0f04052807d06ba0f6c2aa83bd1a71048e28f924880fb01a4141828d0782029438f83bf00fa048c23b86c50d8e15548458653133a183c093d2e12ab20812091c07d00d20f04052871f1c4a1c1a03ec069051a14441418291014a0f041df81270aaa40f403e937d0276465497c847706721b14363921b02e61c7c383865b0c4e53aca29819d0bc20d4481f826d2742200c01a80570ab218ec10280d904760dbc07e81230ec61d943a5874127d638ec1bd8e7286df3de404b88391f0108ee7978e4b00023d1c11d8f3684db189c29294eb0bc2183c4f9865d0c6e421c74281a904da2acc515894d14c909b61ff816d0c1a3a8a0b9c6f710d21f1c9c8945280fb1c7c383813b207a1554a75919508ae3dbc03e91fb0dee21a441585d10b921adc09d96730cb6189c23b86c70d8a465422b92f904da3d9c9d584671006015c0b985590c76025c0b680010f360aec78c426d8cba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x21bc3998869107e1ed42fb82111112326c616869d2006573caca82b52dd117de2fb8b2e8423525c433907910de1ccc434883f0f6a08446de8cb117923114a2b930b2dd1084632f942504221a7461f8bc319560ad47b945f780e632cc9a4854f14f9178ea4b886f0e661fd4434883f286615e62b3853b163e097c58e453b918613e457a849316b611bc59e442d885a1854a4b88672336497c579450f9aea13e46d6442d8a86187c30a842d0dde1bb432885b30d92114c06895f90011114e9358584885b1bbc0cc828b0c2a1bb4328871d0e0e143cacb932d2bf2153c06086ad085a114a287c6150dde0664145861f0dda19442d99419094e1c7438386790d26424418181f90d5a10b414b446b885e47a414b419988d614ec52d86ef000a002c14586510b66593472984611cba0f4c152854700660f1c0cc850e8a77002c14585b308d61bbc002861f0c2a1bb4364853b0226156c2bc858783a216122bcc55b264224e229dc34f2c9e0a949a884a70cf24244916451fa046409c2478e928a1f0ca41a1446b8c2a187c37b886708d65b7c92f96fc88d71bdc43987d910ce41e42358495ace61054b08446b8dee21cc3ec846b2d962f74296446b82361bdc65d886682370c441f1811a87831a6ca258774874f2e045668b97269228a21b7d35f2b2a512caab4367854a1d8219ac09f014256741bd402397a2344c6de80231b850c965c5916117a10c3e0e3846a826346d4098424f8da24d8a107c0290056170a0ecd1b32292083a0a2d2c12762192209ec5b920b904c6850925c80ab01548f340258aca158c5604005804a04c437380a5000a0e9c1a28273073605149a98025068a0e9c139901d02ba04f4a434145814a00940988005068a0e9c139901d02be1a3496992ad1f2602ec0fe4131804a02940a2824f000a0d14374827307364d4c0988345203a1ba41cd81d904a354742c2424f8a9e001401286e9068a0514139839b203a076430a95111142492a120c05726cd01a6a9f8d92804b051401292ff00d1076e05d8082826b36d42b18df4825713e42bc407d8d860d9c8fe4025828a01a401286e5068a01f41b780690dca0d14956827b073e1b249368b4880fb05141278069266204d4436812b27be0f02037c6d70daa374a012c025028a01a437583452662151c037812b066a0dba037c14500d2093c1204025804a05140348345026a093c3428752804b02940a28069068a01bc012830f025604f42aa807d04f614840ed80c101a2020c94d855b0b222bbcaad407d828a04ac09e833500d20d1412880a52c0e0c9413786250b3601f2192c1db0c4a03040418324866b4cc40348dd50781094609e812b028a01a412883352d3213842308494861f051403492ad049e224a120c345255a0904128830e80fb1c1403e83bf0bc61a521b8c26b04de2322127c14500d219ec19a90e1255a1c14120824f0a460dc43a644958e0a4abc2ef80912539114e83688e8889b368c019443189fe234a1ffc5bf128d0dbe22984e086d3482c8da85c280df01bc33d800486c72a54538406f80de094400283a706c65a6438283690bbe4ab41a292570b6a13821b4c06f04a200141d3852125590d8e0378005066b09441d392ad026a09441d3964d07810bd601d82f483473cac794406f80de18640d1407d866a01f20d1c369000a05140d185430dd64d741a2919b16564c9c3669303044e4ab40958bd316921b220d1c369014a00140a2935d0346093c1b7849b0f5a0d8a0d1c0a5028a00141b4935d255a0dbc24d81a286df223c378886f106a21a441f882b06de5bc476496d286df223c1b785a3141618c41ff8ffb086252a414d8bc88863449c6b043ffab9e52a414d8bd086df2c7c1ff836f1a190ffe2b3914516b50dbe6e191271b350da61b78241049e00140a28431089a0ffc037864f0dde0dc42918369102911361a280a50dd64e341cf839b0b7e05749a993de886309ec1b743ff86de093c120806f026a148c1b8c4652bb651f4226436f800a0514956834506de04f4095938d266225ca1b7c371000a051495680a502560dbc1e0d2ad025604f44b9834524ae029443695f504d6089415381dba3fa461c1cc81db23fd0efe381827f0d690dfe13791fc86e305141b8800486f7330c04989732a1e00ca1b8c1352559020604080d686df03149a9928102c60e721b3c30505fa191a037c005068a0d1c374806f0b721b221b1c52306bf1194aed8e5e86bb115ca0443478dde1892187c5230d9242fc1b143098da21b3c6e9424989d2406a101c6672895068e09d87ac828b0e9c0024137ae02284205cca210aca2802002c0050c3e029405c8005026e01a41e08f6f0016193c8fd86190406581205cc137000a01ac0d18005026e1c640528069077e0f0405c8ab71c3e33c41248ff129f22ebc71687c90f961f0441d892324fe37b424d9266817301a41e081a3017204dc002830907b61db40a28b9919d210543e987c72a860bbe0c792cc828b0014034813706120f040d183db0eda0bbc05c858b077e0c3c1a38543218e270c4e381451bcd0d1e2a190c717b50c3e70b8bef070a1f243e0854306b90c2603483c103460dec46680b885df02e40d18137000a01a41df83c11456294c17783db0eda2abc3e2838485df01a41df83c1109a068e00280b90c32068c97b8ce5252a43ba0d1cc470173) (ReplayFast.packedGroup 6 0x49942c2445380e610be3ff8b8486cb086c8f282b1005a461a0ccc46308c22a2a055c4530d91025e377842f06ca025c0cc80af06620c8c4b281eb0aaa297499880aa8863151c097953b098110be0cc8431012e0c1c377828906cb025c057854306ca1094217846b02ea148a217c097085e128229dc1e7033513062c4931888d709fc1cc44318666025a1b0cb4b264e395c8cd42c38bee148a04bc615012e1bbc05781f305861c0499883610bbe16d42919309027204a4545436183d60d821dcc26b28210d8623184612856174c9c6855485870d940cc80970dde02bc0f983d7087207bc2008429266217644b28a5d261202ae1dc8a8a812f066405780970cb20f5416e91df05aa086c1614097833211ac00280970c3e1bdc437873322d62d2c9938b1523361984366869b06c65594218409786c20014057846b0a86223c378886f0fea0d940cc85f70a461284a9d866524da02ac22b84850c3e0dd4af584ab03ce3bfc06a84c1033610748f482ad01f614ec04b951b1f763cac0ea939c8a771a2c4479595143e4c94ab28acd0a762b02250c71d1cd511ae0cc861f0822153c2a3888f0de221bc43388350e6641e45a59327162a466c9b48661146e36648538da481e73304856919701e50d961d680ae85870eb414b41998dde02bc328964d051616cc0cc846308c250aca1e861f06ca4e341614365875a4e34235832704fe0d941d7855488d711ac7ad8d2e88d70eb41b8829706ca02fc0f286ac86cb1614936819b073200b420088c88687562c192cc3d18f2316c626906b18cd0c7e5b08b6b164a2d0c59a84f908de39920ccc0af075a194430a861f05161c7438390af0b660dc4235411b87ba0c9c0f58342815f0014057811b0332002c1eb861f063e5a5c32c83d32db24cc431f895b0dee063c43487c725160a6416a8307112a2e541b2431f800a02bc08d8199063e0f4c52e800b07ae1bdc43487b50f8e42c408b91e7031e0c942b18cb32c562e2a192cccd2c562e3a18fc671023706643288005015e0a2c08d861f064a422c377871f07a61bdc43487b50f8e1944b26819d0dde0c7c2aa816b2d3a0622192d6d907a61bdc19283d709423b243ab44a1a5fa334a192c86910de1ed43e3873322ce42c408b9453031e4a2c14c95970cba1a7434d82b506490626a0191672516488402280ff038206221e9cc0b0ac6303a192cb8b09f22e2208dc6510332046c2ce908a82370014057828b0c3e0664328969b2dc2115c30a86f710ce41e443787330fea046c2a1832507a6298465c8ca929aa331a1e9d537297e2e4a192cc891922321ca6a8c8a823721cc3ec8c0716de2f7460b40af815e066408d896500160f749f0965b07a612844ad818f0da61bcc43487c71ef60a64b7d411b815e0664377811b064a125630f86590e3e422a192c0af0332196414584610dde16cc729964d02360c7c30a8f7b0dda0a943648033022607842c240af833202bc08d86d3000a0c9429181171d5612540394325801619544ad818f0bce1b4c37988690f8e19242b183252c5645846e146498da61bcc43487b520061f1c43386a924be1a122f3c0730da61bcc43487c70bce158cb148b748bcf58a45bc44958da61bcc43488670f8e12542b18b75070a313224ad25f18cd0b1e2b18b74815f1b4c08d80af0de621cc3ec88690f8e1ed430f8695200618542f3867b031e156c2b58495058e158c32492971a250b1e36986f310e61f6443487c7058e21ec94b8d2c892b1b4c37988730fb2219c83c84948bcf1b4c37988690f6a21cc3ec87c70c9a219a057c005033202bc08d83d70516185436986f30d12179c08b9453031e1aa433dc6d30de621a43e387b520061b2c342856317a2356c94584ff0cf51a165f4850f0d091b2e43487c722c11aa636986f310ce084436986f310d21f1c8b087ba8d131b4c379886f0e6621a43e38689085a158c3188c5f279a319a34ac6d30de621bc39988690f8e001434486490d1b30ac5c28c4d2d6630f2344c6491905046e08d81990d0f0f742ce93e08d0b4a2c33dc2b51129046e08d86708ceb185463c4671833207cc005411b8da61bc443487b50ca20664b4d828b02364334801804508ae189c43987d910ce21bc39987f50f8e187c2e285430c9a497c30a867114c2432494b8c37234919c669f8d131a065354690464da006497c6a49297180519269a084792c15046e0cc86512d361b4c37888690f8e187c0028649000a1b4c378886724be2e1408d8c2a8c9356cc641463f89420fb61f6852287a719642db929d014244ca18fd03f1cf20f741e99053063e0a8c16a40af8ca202ba31bc0f105b918c627c9427186118360fd86828bfb196416e45fb987a13e462645f78c521382108cccf24be38220ccc19904225a5cb8a442d989a302c5a28c448423187c1088b4b042210b40cc8411000a17dc2fd90dd248e1bc22fdc86f0e6617ec5978b4f166a399c33095888bf7219c83c8869107e1ed4377916b23362bcc14493270aca400cb7482b5178917de0cc841126d1084600282110bee312465a8b311136153c53f45f78422529437888690f8e10b42b394e08423185410845e380e62cbc659934914f90846002842d0a86525c43787330422178c22b8523022e17dc44484b70d3517dea198005118617dc2b38af48bef01cc7578a0e8423150ca4b886720f2)) (q (ReplayFast.packedGroup 6 0xe4617884d480ef011403b438b8aa25a821b7d35b12fd07d606a938a83cb09ec92c406d90561302012c39103ea05cc01281e5165650cc3788869105601b41c541e58cba017c204856b07c21c2c0f2836e804b0e440b98b2b0722466c1c89433000a10441e080248723153ca1986f110d21ed40fa865d000a05cc37784310722017c2b583b8886350cc37888691056001421884c18982173c1c544c1989a31e48a28c3c886307d432e805f0ad61bbc1dcc5430ab6156437693930d92044c29d406da8661bc4434800500d90e2e5fc838b178101b62e7916a804b1bc40128869169e28845bc806d171d07d60fa817307710e2e8a28bd083eb153c0fa838b03ba56421f8c00502450e2e1c580052546193c0b98122871705cc1c543c1a75245aa1c8caa316b231c49a48cdc83eb07d40e883658396156a0fac173072207d41b2439187220ee6a19800516560ee42d091f287731bc4434882b0b92115c291811721d645aa1c8c00507161db4091438b86661c6c38286b50b220dbe2ad93952bcd0d9e2cd86b486cb0ccc38d83c303f2182435a94ed0a263ed42ac41238bee048c16143618cc218aa192d34b27f10bee2e782a18ace2ba2127c709049d097e55c856716e90896b2b93a282e7185400b415995de163a057d33129ad01f62ff8390804751f42ac40178046005c04b86ef0c3e1c7c454800500fa005c0ac80230dde02bc04b855512ca187c9988a5d253a1bdc433907910de1ccc434883f0f6a4e340cc83390696148c08b899d11da0d5c24d941f2d5e54bc1b0867a82b31bbc04b80170046187c38f88a92662008c00b807d015e04bca9d896514ba1994019942b032a10c406a82ad077101f63778023015e084c2aa80af0dde005c30f83b30046025c109888f0de621bc39987f510d21f1c14584632c9a1184a15871f115216cc328837108ae0014364807d073205540ac817d02e6161414b8299031e0c1c112889525160c94b5786310cf5089637988690f8e4a2ca0f4023812e02bc17d80170a9e008c32c83dd044a18fc2318461285625942c1895b006609aca0882a1254e0d9414881a905b90896014808f26cd008e17d861f012e00142a18225111e1bcc433907910de1ccc434883f0a46045c1b3802306c253cc12f84c086c30d8414e82f72e3233ea1b3c88f0de6219c83c8869107e0d9c1b78deb136e320a1b7c29d06c10d9e6ef89b718e90d864dd8072844b150c447861f05f6025c002846108c6115c05780170de621bc3fa88690f8e25949988665253a00cca15818f04d6089414c82ad01aa4fb42ac856b06c20d9c94586ca86cf219c83c8869107e5ba443d805f07d23a421b0c361180638acb158c8286c3017c1b0872f2c563a321b0c0731d723502011c0230d0a0a74a5f8d0c85f70a2cb26801708c6118417d88a906ce00cc2c9952885f7005c2d9861f051602bc32883712c9a1184231942b0a9e025c0f886ad05f60a5c364831f07164a4c1b081292bdd0d86b268033054e05ca18fc581094e156218ad57312550a2661f856715b5084eb26828b29be066200bc213012e0dbc30f86f710de1ccc41a831f002e2c545a59327146e47ca00bc6ef0dee219c83c886f0e66149458a8b4b23ba4c9c8cd828906c247cc35f80171d364fdc18a83f1133e4ca218fc21306de187c37b886f0e662c548cd8b4b05ee4c9a109c61f0dee21bc41a836f0a860c7c1098dc71b8636846de80cf1ab5084e18f80af0a86223c04b836f0c3e1bdc433907910de1ccc41a837504263b1c50543a1ad263f3a109cd0d134e36e46cd8b1f1b7e4f342378eb31d36199c61b850309ea273c2bd89ab04260e8218fc543111e0dbc30f86f710d220fc437873307824ee42b3831f16c256e45b543c18a86223c1b7861f0dee21a441f886f0e6620d43fa8567078215e425b94430d3619845ad43c196c62c8459f905116b90dbe32a919b0caa02bc2d9964d05161184231942b271a223c04b861f0de6219c83c8457000a0dbc3448033169647741e085e71a9a353ca2a8d528bcf16cc9c686f323ba0f0443487c72c9a19248d490fd0bce063c8fb43c18de621bc3fa85630ace19c435494d5168d0dbe44786f310de1ccc3fa864d06de2d2c8ee91f329aa199c1e04655815e16ccb26828b08c2118ca15938d111e187c379886f0fea115c0028655063e153c34a86cb0ace559454146cb989a30f463c94d518b51a5664195651569195605785b32c9a0a2c230846328564e3444780970c3e1bcc43987d908ae00142a786492a121952338c6f310ce41e4a5f96a28cab295c60c95651601192632486f310e61f6443787f50caa5424338923f14b1195632486f310de1fd489386710caa535452f956516151956587956514c51926379886720f221bc39986950c92555ca5f8d608c93195432486a989f2159ca218b3a8d2b2cfc62b956515191a2613592c68d0b2f2462295371a150dbe379886f0e661a141b78d571762080c6a9436f8de621bc3998b2106de199cb51468599fe33cc67d866706dd19ee5ba8c4904063112338cc2718365354611464d911e1bcc43787330c9a2ecc6b28d61040633d2326c88f0de621bc39986550c9a36745e182031b31193632685672d662cfa32acd1d1a3242dc682464d9586159c5e14649a97e36622f3d159188113065308d3e894303543e1446b8a46) (q (ReplayFast.packedGroup 6 0x1b4c01282272602420422b85a300e60094a5991350a46153c28145298a460164281d207027d13d6905938e849f159c12783a7848e0092127cae9004a089c86e88691056174422d8eb115ad009612781732da6093c0b983a7004a0f7e7648d08874f001412781732da60e9c0b9824f07be159c59c86d10de6219c83c88690f8e2b7c18ac31523ed135614c84d487bf093c0b985ec874f00940b9824f2de10a8613985c2849f0014012824f23363b248ee424f849e0a846268b35067a0e9c36885431b410e9e874811d24d10a8612780250542437443488670d9a0e9c59791bb15b10a86012824f05420e9e7648c1b137604742a78a5885434374433907910d220ac366802516062b64150865307fa0cc6b0c85c885430cc456c424f800a093a12fc11d2805093e12f824f0542159c1ef83a722421b44366919b0a862d0a1d3cec916cd0a86012824f04be159c5f68b0d0d9a0f7c890425f849e01cc2b3916b15d213742a785f6849f0a841d3825f21fe0f7c127919b249a3ae41f482990812135632e9626883f16e4a6b424fa1fe159c329824f0a861bdc4348867105641e42e486b707fa2d8437482730c3204f4b7e865d1186573a1feceb907d256aa1efc56708ae116c1ef919b0d4626ea1efc5430a46045c4db8b1685430e9c2b38ec915d1097e1d3824f02e6097c758949321fe158c2b38ac515a2449418f886d07d21ba42dc82730a86120483e425f874e00941ef82a10d9a159c1f4916b04be50ec3b68ae4874f009412783a70ca6159c8ee8ad521fe2c2c374827317da150c86e886f0c32555c09e87332dc619749af43a7804a159c56a94931579093e012800b049e00148b58af323ba1b4c31394930de621a443387c70f7a55e487f9136849f0e9c12784f507fa009420f43fd804a3ac400586cd21ba0ff443488670ca620ac3e3907909aa27dc2e486bd0d423b2a27ac24f000a302c36986f310ce497c626424f849e001427a86cd0da65b2a27ac567004a13d400585b90de6219c3de85032d96150c2a78b13168628fc50a4503a92605ccb7386f310ce21bc399925f0ace009400596df0a5a2aec9af86530cba191c14c8eb889eb2b4c369927d15d1135622b85c72af9130686e886f0e6620d42d084ef279a122c4e743fda1ba21a43da93a90a9e13521d3c025074e0ff420fccb91e72344a1fec1732dce186422d84ef0ace2d821d3c54f004a002c3278719000a0e9c4fb84090cba0ff4195836687fb0094b45800a874f009400290dd10d220ac005864f02e6159c383861907be5b9c52d914516762bdc2108a0c851300148b54025804a05cc1448b2a86d721a4437883f0e6618aa191d49317d10a26012919b0512009420890dd10d221bc43387c70e6641e41b5936916960e9c15983d5064e0c8c2b288cb118e25149a686531a5e0b5414c82a32516063c2ad855f01d2182a191c327056600945a590dd10ce41e44378733082205cc377899b133e25149938d2f0646477c92f83c3052e58fc57943a790560ff42b283a715810ff64158bc5074f1cdc90f93f886d70a24012841126d21eac86e88691056009430c836b0aca2b04a328b2c86d72f14a328da48663524c56043238d9a0ff4ab28a7685130014012916a82e313e49c2806d8dd209cc32e90f7092500962a7806d049e009447c82730dd205cc2a1806d075a1bbc0b8424f82e60d1a0b8d331024621b42dc831f090205c430782970662079cace41718dd24cc4091886d2202152ca6b932b00a2148a036c54f004a23e430c81730a86223c036914f02e21f3c5ac417182e6009447c8171075a0ccc2a1806d229e186444780a921ba21bc41a96c12d0e432cab28ac7167211bc8288b53063e121c1b58fc480db093c01288f90a8618640b8888f051201b49524289a752565414490ff17910a2686e886910564ea42b391451591093e01288f9075a0ccc2a181710c3202a412790dd10d220ac12f828915c213bc82d84570a4618a42428323185a11bc1b5cf0705764032191c567228a2b5a127cc5b0da21bc430c806d10d105c619983ad0e3a195c99d832f07aa39b40fd957508064e04a8986830a1a1e32012c54f02e600942a18cbc804b00940b983a7049e0c8c15994b3074e150cb7391b70de621a43da81712d96433408b852308ae448448141718de60dac438873510ce41e4437873310d220fc3da80050822178c943894502e2229a1b5c6f310ce20443de886f0e6621a4415856705ee4e14461836b15f22cf435d86bd0dbe0524260432382e6524c2a191b706461bcc434886710561ed440884d5083e5b9a26aca1d17164d24560441f8ace4e144618a0115762b0c35d86bd0292107c260c7090a510c8e5cd8ad1113628b2127c173004a0e9c002871d0822093c15983d5296601cc38389eb057e1bc489096e710de219c22d873320f2243c4a28c4c849f05cc01283a7000a150c144825f02e65b9c1278a352e16302a17dc3310646079c06b424f93d61bcc434882b0ace0bec461938514062b4c35d86bd083e052412743a7800a0e9ca5984d5294a1bc4434882b0f6a13d49c484c114fe32d49a48b3089eb2ab45b1934919cd135600296dc874f5294b6e92a50f6a173c1d344c188b65b9a218c0830d5a5952012c7ab0c3200921dfc705077d0e2e2a3838a83eb19440fa43c1825223b21dcc00523f1) (ReplayFast.packedGroup 6 0x976311865a81970eb43298787084a0a5a037c0ab075a1b9429686230e2e09741c6827b04fe14fc037839b2daa0b4c2bd80a128c501be201840103de035c1f086e50c46186c3648585094e167c0c785590ad6032c8c4806f1bde20946f940cb875a186c065453f8dca186c05584030e6a100c372872e815702ac1d6853f0afa1562055c3ad015619241cc40ab875a14fc372852d0c361afc7e480aa8d7f188c30d83ad04fe18245d486be914f4a9c8c082d884ef09dc16c48a187aa109444b489b8cb216dc12285de912f5bb47f548938a8e196412695b504de09ac7bd824d04260ac2438c1cb1ef920e65a682d28ea71bac3a948258daa3d8a40fcd6b08de37ba342c81b0ac636cc6a88daf0d0a36c240dcddb1bae357c6e9812b23191a5634a8b6a902b287c50d4811851e177a400d2d52b8a156217dc6150c42153c17d82c32156256c0c788110ace2d945af8ae710022b3a408cc4b1b762f3c6e08801867a5be217dc62111e2153c05486150b6619446ca831f131a0bec0f388050a46115c4008b2316be2d045b68b330cce4d7ca6a87f310a920062b38d59189636ec5e78d9f150211bc08e8800900b04fc450802d0845200629180011e92177415d8f308f9f1944b4d47c5a79a163474d442386e2108c464462da73218b23e1c6d721e6447c82847bb8dd619442d9821329be506425496948f3743744388825103d0ae615c8ff880ff01fc84c43ed8ba60fb21bfc649073a0dfcac0478d84b64e3c89447878dca5772111c4a7044501be037870f10fe158c3e3958b18851dd62b281908edf168c330885086cb000479582bb1e7902ae1b280aa8e1707841eb843903de100438547578c52436a1b3c64f0666079c38e81fb0d060d9a3a9c34d2aa91d360af81d125711cde21990bf02c51cd686285848e5f02ac2c2929b0336006c1ff453f8e2e07841eb853f07251c2e32780d70d063ed41114703a9421c3a1b2c57d06c9092612485588d7f192435f83988cf70d2c33d46cb8272514429146bf873a0dc21c9d4cd286107de38b85450dca188c2e281e1211225942c2865b031e0c9c5d483e12a2611ac93281a905a607dc1c988290672569a31fc3f907f656a21a1d3f31c05032e2a286e50a5a1f7c2e280cb085a078496a858909d2113406a863f08c9032e38b85450dca04e429181ef07ae001422b945100a201740c7951d03c2032c137827f01ae10e41f0838d094e1564364856b0b3e1724414883120f2454c3fb83430e1e1ae41e640cb81960a5a35dc34b04d6428499692bc8d534fd47034649aa3a5ac42c2444d8a4604e40948973089904261a681090c911a8e82b89ee8d434d5ca254689978208bc61e46858d7e206c067413398c2381c5938d8e824b049409991a9169a50ac975467b847e4baa338c0691c4d19566cf846f1b7519369fd8e0a8c9309cc80e463f85524c8a306c05904b5182e1a588008bff1b347e645ed9d1a01ca2f3c2a50859178e049808f05b10e6ea89821b0735171e32e86530279163e32994692b3a04f2182c0d5060a120430745818802035a2bdc1b303c914ee04991d08a5b00b41a5826b2a21130616a821b052d09261248644897f46148b94475800a0622216d52906dd0fd61eb843723910f4e38d8ae286fb2714a4c432381ca038474c421188fe00ca0c4c52d04220c8c12783d7033a0df46268dc719721b4c4dc89b50dee21bc39988690f8e1ed441590ff22ce42c4b0e8dbd044e08ac11981171b86148c17c8457053217249108189251616941fa8119288206421bec5630af60c8c108824f2cb21bdc43487b50b8a334c87f916721621b4c6ff8227022e58740c685231c0a575cad08d2e84230c8c159842d08ea08442b1837d07a511d6366961c87a70f4c659437d864610b415990dd10d221bc399821106fa158c3da85c52dce130427f869b0cba0f4c3298cb124de530c8588227022e34bc2138522885b093c208832305664374437873304220df443390790ac6302c4878911128a01cc216934113ba45a42dc865d0ad630fc91e93512b610df6296832305660df46248cb507a7437443387bd10d21f1c36683f72c3a12fa1bec563042315ec29690dd10ce1ef483c886f0e6621a43e38323056610441be821107a632b44cf899b128a14ea1e9c52d0af60c8c1be821107a6437443387bd10d21f1c1598475199a14ee1fb84bfa1fe50e49104475a1ba21bc3998869100a20ac3668411049e06742e286532dce116c9c284f926be4c042cf814d0cba19b489784bf0c89084686e821110cd0df62bd852d21ba219c83c886f0e660c8c159841118c6245c48d894518c6303c86e88670f7a21a43e386cd07ee0d041be43d3a1ba21bc3998869107e1b34add43238af60f4c191942329265bd2191c32318cd0f4e2bd847507a6524c86e88670ac614ea1e9d0dd10ce497c1e9453ba4be2e2a23ad0dd10ce11d4a49925f171d14b63d5824f0af60f5cac985810a5a1b4cb30961d0a7514b62968c168b03093c1eb95930af6160430c934121ba21a43e386cd0b1e4ea4b0e90ff17e5163e0398385202d160686e88690f6a0f4c8b385c507a659ac2b193a9171515ee0f9824e8af31684884453ba9262ffa296d49317350df6b058b4510720df2127c5c5000a093a281c1e70c19093e1d3824f0a06306c6058f251899140e8b5824f1816)))) (q (q (ReplayFast.packedGroup 6 0xfa411b922110bf1f1c402c7d32a1108de113880505320ad411b8bf6900b0eec69e83e908261f6442f4237877634f4761880507ba0eec69e83e9110a217c18381d523de388438682370a865282402c3511009217e44283bb1a7a0fa420987d30f8e217a438c3bb2a1234f242fd58b031e08dc412d54125521c0a402c3bb1a7a0fa463b8b5f1ed63b0c55488850a8e1c0c2a78de08f831f0436f43bb846e07cc1dd47bb800a31da305d2312b39108e14583af8c2a1a2a1b8c6dd0daa33c21b2ce8f18790a9e00280728447158c51c41d58cae434a0d1cc1f18c60c445bc415b9896158c632415583aa0d940d14125803a57fa040c0052c9a0204092825c810302041d68892824b02049798e4100ae19ecb2696eb02aa0d34017808125e6390402b964d024a31fc08a40818f7619442d9964d075a187c30a837102b60ebc121834b2a9e0a9c04086510696553c2d982a70846088a040d1c70101108e4fd824882b7056c1d6861f0c2a19442d9842302aa05e20adc6510b660eb430f815b0c16185446447bb800a593412e964d0f750ff6002854f07fa13ee2a1825c87fb153c0028019004e00ac0f9964d027e251a08dc6151ef63904193824d023613ea198cd9107fa363c4028cff014a0cc44028cff014a30e41fe8d8f21ba21a43da92e707fa05cc6c7480587d2201420883fd1b1e102432e88251b12565c002829926c9209630a8d82900b0ff46c7800506611cde1fb93ee87fb1534a7e433198721cdc6ab8d7b1b224ea45de86cd0de6219c83c83310ca636441fe856319fe52cc6b843318de621a4415833110cd1cde6c886cd0de621a44338d7b187246ec6c4467fa60a36121b0c67f0e6e357c30f83608a570fdc3f643618e6e357c310852b1aca35a46b383611ac24374433907910de1ccc4028cf50f8a07cc6ae4805900a35a2411c24d02e520161b0944d07d2523439b8d5f06c2358432e86670cde35946b195970532187475c8d668e6f0d846b08d690e6e206c4028d6490370fa497d48059ad21cdc76486231acd1cde19e83610b8a35a4a268d6112fa25e467a87371ace40f437994c3275221a4437822717660eb43e3873307aa18fc6b2904f1da20cba31fceb70cce1a6c204863f279d1cde19e83611ac2206c3118d6513e208bc1e28bb3100a1cda40dc3611ac20f545d98815845e459c3dc882f259120161b08d611ad21c5ca2695bf26ea35323e1c5cf130d1cde3ef8d6286c3186c1b0467f800a30ba1b0cd690cfe359440282b306c219744be89791ace1b349e7840900be1bcc17281c910de1ccc34d83e92b5119fe40286151ad2357c1b0865d0cfe358c3e18d670d9a1cdc20486f3044e21a441f947105320cbc1f48cf48f871f0c6a648059766001461786151abe35a49d4861b1acd1f0e2b1854d1ab90d8630d8d67000a30bc1b08bb30c2a524c6af4787844e05ca1b0c3610ca6185430d8d6706c25b9c09ec6e904e604f21b0c61b1ace0d8439b86151abd1cde6b185a31c8635a21b0c61b1ace358c11381731abe168c6b486cd21ba21a44379121107e1ccc30c8d6506c2353239acc09045e2e220edc01903b51bee37990dd0df51cbe6c983e91a011bee3678d868d87364c61d92cb1a011afe1f48c1884af27dc626424584ae0914019469596ee01e2349cd671ae6364c680856d0ae90e7636186c72aa20e72342c16328d60582171c2e32835090602e82408cb73154291464988ea002a301c61f226a15ea2c7c0c1261d15ee10a800504b514fe22d935f26da17420fad22503ea4c3a268c22f09a113a6117923889a3001460a40dd81ba4c4a235c4c3095a2192229c7690fca149c268966f0205100ea6486791cee1a4a1f8c2a305b50e6ea64919686ff21c40dd4367a992146217dc0c124690b463ab848483733c1c71c848f1e15000612e80010c923fdc1cc400197ea06e4000426f838a46720dcc25d04de155413f827b040206e41ee86e5036609c20dcc3dd0dca148c37d8271126a06a44ad416597ca158c5e6400184e6189413f828504de09ac12e82a90a220bec000865b0d1620040b2852115de1bec79d88890e0e06e485c41658a461bec4ad81ab0e0d0006137826b055209cc13d827f050a189c0b28649089a0dfc8fe83710e0a1484a29819d299239340d4869301b20b445538367000207545ce83e9178100067aa8f2d0002180c79f43678a224e6c0ea96f507d24d8217dc25d04010b462888363102a403c42f8f0a84bb01bc30f825d00de5a5c1688615002e223c1d6822704a617542ed85dd03e6079c2918805022e208c37883e110d21ed441f835b00e63d8434a845318f1097612e806e85a301bc12e81f300de0eb412e96970c3e0bea12ec6210aa907deb188a2a8247524cb3040cb804a46e2055c4e923a501be05581fb08620eb4065842500de1ba42968273080602ac0fd82970f1a163c0f9812283073f842688fe6819702ac1d681e700de1ba4139818316fd01be05581f300de18941b383f081571554037c54d075a1b9429686230c361c5c1ba80ab07c21004201806f0a7e067484481ef01ae10c4065868b2a261cdc1cf834d04ba0c9c14b822704960b445a6858508d6128c0c780230ad60e6c0fb936f11123c3474e8fff202200dc4ea41f78c46186c2bd81f70d0a37da2bdc6230c3607dc40d86850f8637ba1cdd15500e5) (q (ReplayFast.packedGroup 6 0x3a625c804305263f5c04e874b0ea21f8440791a31fd21e2c0668fe0818705ac06140e78992131c7f494bd1fcd037602d86ad1fbe547429288ef051e0a4c7f093b71f6e3f5c77782bb24c5030e02d80828133021c154828105663fa404c82f1228502fe84f8fe280c71d148b9405b80b6156c031819d01ce02fc935406381ee3f9402d8fe701ce0e4406c80e91dde021c07780f51cf63f5c030803700c603747f080c3021a3ddc13790d51f4a14d411080991fba57043a3426f84fa1dfa110c0f51fae03bc73d80e70722482429a81a7109605b479a410d822214dc0bc40c380b603747f08fe701ce070c0e381c91f4a3ddc7ee838f25b5018e07780e91dde016c7f380c3016a018c2f98fe1053e3f8a061c0d901ee3f941c8805b1fce131c0748eef01de39ec07a8fd7044204347ef80e70aee14940618f7712c63f74172826e844309f440b40c380b63f9c06185250a4e49dc7f0410d897245e44aa40f188963f8a02dc0f101ce1b1c36280bf01de39ec17a8fdf00b605ac21982e11eed016e17a8fdf0176030c06093151fae02fc93c8eef01de39ec07386c5072203dc7f287a10e76456c2fc84b11fc6112c2ab94451f4a189c29a884b033e3cd4086805b006631f41108fb725be3f522fcc3910f421cf43a480e701824cbc04e82b30bf10bd605f80c1018649e477780ef1cf602ec98a8fd701ce0bd415982bb0bf30adc7db8fd5042e0aa217ac0f71fca12e417a453581ce1b1406082b3056e14d2078c0ef0a4a03c47ef80f71fca39ec2978fe1007a210a078c0f71fca03c426288031fc114d6afc8fd481e3149407380f71fca03c429785331fc23ddc29a80ef1cf6272c854859518f63e9490481e903de3fda29ac0ef0a6339ec170c16d112509be73d8037010e0e4406c919c81e33f7405d80c301824c547eb82e501d23bbc0778e7b006e021c1c880d90a6609bc7bb40e781de03a477780f11fc239ec07380f71fca13141c880d905c245ca25fc52523410b8601b873d0e8a1d24407809b0aca1412073c0e91cf63bbc1c8827d01ce03a477780f71fca12c47f184b91fbe155c7d294290176030c06080f11fc24c547eb84c500ce24e429885330d923ddc31e81bf13823fa2078c0e7018614bc42c92d481cf030c07380dd1fc203c4852848681e314d443b40dd817e030406180f71fca3f9c93c8eef01de39ec01b80f51fae0e441708fe3097e13f406e8fe905ce4f2c7f284b91fbe3f5c15982bb056e3edc7ea805d01e112fe1708fe3017e030406180f71fca49e4777808701de39ec03080f51fae131c1c884bf05660aec15b8fb71faa31cc9448fe90c4e0b9c34c894110ea15cc901880c897f02fc06080c324f23bbc0778e7b05eb0e4425f883c85c303dc7f280f51fae02fc06080c324f23bbc0778e7b098e110c25882e127ca24043a342e181ee3f94258839101820acc15d82b71f6e3f549448627093e09f43fe40e79fce039c7f080e91dde03bc14f85f31fc50a7e0778e7b006e0bd407b8fe5098e0e444f280dd81ea3f5c0778e7b010e019c07b8fe5098e0e4406c80c3017e02ec25c85f927263f7c7ea844b05c212ac31380dd0f3e451c8c7873f0eaa4e943d080eb03863ddc0b5805d1f4a043c34240dd856e0b84033829f25be08247db94e304fa03740e181c71f4a043c7bb45f9897249c42258fde8a7b14847ef42f59fd219dc043806701ee3f94263839101b202fc17380b310162024403873f0e921fe40bf91af01de03ac0e38fdd1f4a39ec2f98f77006e1e847f1810f115e05ac25c81611fbe0e5c85094e281e317742bd40eb9cf60bd47db40e79fce14f40738fe3089e03c477780eb0cf103c67f3853d01ce3f8c22785f91cf603c433ccfd705ce0b844638fe88bf303dc7f284c70cee0e442fc880b04fb1cfc8b940e781ee3f94263867910161cfc33b839105ce039c777917311e1039e0738e7b1fd203dc7f2827d016e3f7a33cc39101ee3f9406c8505096212b47778fdf01d63f5c17387ec8a7b018c29e45f9872203dc7f280d90a1602cc34b8fe90bf219e2031c0f71fca3f9c263839101b2030c04388131eee018c0e387f90eba201c40c850509723f7c2bb852524ed204e07b8fe51fce131c1c880d90186030405d80ef2d3e39ec7eb803700f627943a284b9101e3f7c05987ed84fa3fa22f9ce7b006e03dc7f284c72c660e4647480f701860e442fc80ef0fd90e4647480c311da23ec7ef908d24ee17842f985371eee0e4433bc0f51fad0e461c8853d81d23bba1c8c0f71fca3fa434c82e71fce071c03184c901b2021c9d2839110263f7433b8627282614f47ea48fb81ee3f9424888f181de39ea476c0f71fca23a406188030a5e3f7c2408491003e426473d48e981ee03bc64948d39f4a23362ab8fe6918f49c47ea48af8136067498e48938a423cd23f6ce7b1fca324c248908d1fbd16061d683d703de160421c43cb853619841e587ed0f9a1adc44289ee8e1b1984ac493da80eb1b7432f85a307ee56fc883870d18a220ac44088830b9220b439980751389213e1f48f9a89b30cf41f4866f0b524c6c26c87ec8bcf194c1ee82dd23de02842f34115aa8a213c72691d5022921c6a1591388f7705fc8f54237846e389a04fc70107ba027cb1a43bba2aa562c11387c705aa1f4c87142378f7608dc8b387b50fa621c211bc3bb1a7a) (ReplayFast.packedGroup 6 0x1c008909f192601ea066d1e901873f9401e8f35007e001c7ef891512aa39ec3a5913d0ec6048401e8f3501fa03fc7bb8fa502fa23bca8e84bf1fc101ee25d807a817f11248eb8554816700f479a80070a4a14dcb1d8f76809f001c2a184270a8e187c076804e8023149401e8f35000e016c00880bf2c4214dc7f38f77038e545485487410f4202ca008c0111fca02de26b8e328023016c00880b3818639ea008cfe1007a3cd4292800713961d9400884471f4900462928fe1019a037c003803d1e6a00fc03c84c50e761f94239801101ce3ddc0e985331fce019c043809500b605ec05984e301ae055c16f817f1fb902ce7f084c5000e00f479a803f01be01e439d8067010e3fa40598fdd05e205fa059c007007a3cd401f80df00f21d14407873f016e3f5c05989c10ae629d2073c007139642a463d810311a50336276805b1926030e2a386ac817f58847f3855b09be427c02d80bf06ee3f9205fc525007a3cd4003805b098e14dc7bb830f0a0202fc77781a924e502fe043803d1e6a001c02d80fd038e1fa416f8e4c816b016c90a94ed2b050266196919908d50186002813e807b14f402d803d233e39ec04c8eef000e01847f285911fce02d47f184cd087e12d406180bf0ff9030e24e8fe2817f1cfc91b40b5807a02d405f4061817e016c8cf8e7b00c2131c2618fe72c423f8a04cc05b0132453205fc05b233e39ec7f080bf1fca1314030853c817f166c01e4061813200f42c5800700c20cb48cc8864813302640d98eee8133026429e40b58a86427a056c1bf000e1da43fc911b05be0fcc1ba84051fb902767f482e71fad026601e819d000e016c8cf8e7b122a166c7f2407b8f42036c921406180b612e48a68eee809f0d8c7f2403d809e3f94030804f1fca14847ef807b000e02642a381871cf600f4196873d0f12033422f8fe1087e02fa04cc04f1fca14847ef807b000e016c53595711cf600f4196873b0e7a1da43c480cd08be3f84008843f1fc6427cb108a750a4a14dc7f38573029e3dda03dc05b0922467c73d40618a4212dc7ef404f80b6013ca768558809f016c26b8512800f001c7f2859b232e001c7f284db09ae1562021c00504ba059a01bc59b0c46144200dd2110a21001e0218007015205ac02d8043009e00dc0fe8061015a02d438e8411000e477c00d8fe10566142416782cd1fae464c07540378086001c8ef803680c3010c00380a900b605ac0038043009e079c8ef8e7b01c61c74208801b1fc2131403382cf0a123edc16582cd00c1013e021801b1fc2019c003816b00b607fc10081bd039607440e784111f4a3f9c7ee8089009e450491d82b3127a3f5a027c05b02d6010c0ff8037839a3ddc0038e7b02da00da021c01b1fc21314033800709da05ac02d81b303523cd47d280431cf6324c0b680391eee0734027820500f6018c291407b82d607340e18fe70a660942031c4111cf6038c0448063085249447ee8fd705ca5a92031c05700b646ac7db9261259e0b2c030cfd72baa3f52027c007008639ec07181a91f4a06dc00d8fe1098a019c02d85950b3a3f9c38381c3009e3f7c02b91ab259e448c0758fd705961cfc9898fd4809f001c0d48fa503663cd40218e7b0b2a3f9c0e1858b02da3ddc0e68039003613b464980ff01123f8421e80e3098a01ec8ce89e512ba1d1416f84ad2396203c93c8fe30a16138c3348fe88087001c0b593b68037001c0b593b7000e006c01bd1751e69006e73d816b02da3ddc0e685372a3a427c91484e50ac1001e02d816b00863f7c0038f770d5a14c2003c0371dde037c0b581cd003605d40b381632a3a3cd4016802701f63e9401f80e7033e013c7f0806700c215542ca8fe7000e070c7f18099072e018c7ee4099a22a531a030c1cd02ce0e4c2a68960809f006c0ba8f351dde05aca8e8fa5033e07340b180fb00863f7c911909f1fce001c7f1401b8a6e3bbc0e6816b009e0b5c79a803f2a323e940cf803702c2009c073801b0a4a037c276805b1fc2019c0308fe327c6020c6494061839a05ac16b8f35007e54647d2819f02c200b40308fdd0382018e1e48fd505e60262030c1cd02c2009c212812d127d013e77780431fbe00dc0278063033a3cd401f852501be021c276816b00b61ab473d80610a6e14cc7f08c931fce060c9f18fe3012a112c04e80b71fba21c40e482eb00ba1fe465192ee816f150c4b0409d833a3bbc79a803f0dd60bcc996924f1fba072404c40638ea607340b5805b03fa10947ee908f2b3e0d2c7d283c91faa0bcc15895230ca621e2027c0430a7900de0218fdf23d2010c7ef82970bba017473d80631dde05ac02d85211e6a05b47bb81cd009e3f842628037096203c42324037806e5a3439e874901be026c4f2819d0b1607fa027c449009d018e276816b00b61ab473d8c930892148479a816d1eee013e08685370185010e77780df02d6016c25c8043091612447f08e7b051e020c1498fb7003e3f5c15d809d0f161d3c7f487b105ce0c62021ceef0972010c02780e900c602dc04a8fe3087e117a05bce7b0972010c07380b713ca1cf43a4856512a9018e0278e7b1dde1f8c03140e9809e39ec7eb8eef04fa12e43a587fd101620f404e91a305660adc7db8fe91faa085463982ff05563f8c31393dc81874294242404f9dde030c00f804f01d23eda07ac1791eed))) (q (ReplayFast.packedGroup 6 0x18c49af8e650cd611ea0c3c5b90dd21b241a691010a4611341c58139042201ba0c1c45b186105f662e8c6518c605f462084b72886319a0bec4ef18c905ee620815702ef1984633417598621cb49c241578b46055a0b3c5a30c4e1bcc1b580b282af21446184151875a0ccc385414f816a01cc48f89448297549c291414787ba1c7c49a412d8dfe3d4208ad4091056214c41490790cce393c2838e9b27d2452c34e410f8cce4f3a086c54f0c51040e0d484f2819b03345cc40fb87aa24d207ac227004903c630c80710ac643fc53d40ed800a01c204cd34515dd01c60a5854d1486026451d80ed00e22902076ca350ac628e430f8a3b0132153452140998dde02640768a448133291404c80f10f562902078c0f5028e03c207ac6ef145e11d400586d314621bcc4348867148a1f1c83c80ed295a4fa432e8ec1147903c65228a3901320ff4377807301e21c7452280ed0cc20f541d688ce81e3291404c8a4281db290c50b90dd10d220ac41f80ed00e6168c99a8a09148218641f58a3c81db290c0768a3108ea28d42b183fd147103b650b8a4321ba03b44398a3d0fb2186431c8a4081db28d45219477146501c60388a330dee21bc3998a3509f205cc34f80f1146203b403982f7148903c6188824d142d03b63e7822281c71b5433780e281d3001461d40e780e619bc64240e38b5218b42f440dd8b6a177a06dcc0507d22eb2066c4d119b502fea3d8192817b10b43ff8072816f001460940b598920274b5540b3a24201ca056c3fd00e502760568c83013a24a42a7854307d20974613409d9906437443487c7013a102443d865d0ad6156c0c780b30bda565c14c83ce8167185404e40ad9906150c62b8c130842153c520409d98da02746098189184e41d443387bd0a9e29042a18a3f18ad0276636809d184e1bdc434882b0f8e320c62480ad0d7a4834ab99534815b4e14198409d9252153c2a1806e81333b24518407b968211bc59140798d9e293c2f5406388e216ac2f4405b8052024c00c809504b6194c325404f8062007c12d404baaf63a72023c3e9081100f614d83410a55004652d85fc801f1b3c1b8400781ce00f479a80471cf600e4008800700963f94071800f10063f9c88780b2801f003c008949b0c3602fa007c00f0022473400884490a861202025c01100b6166c90a4047807a5a3a008c047002207340bd805b0b364f5c0784047808e3f840078fe3007a3cd40038fe500c6566c3f78745009639ec01c83888097013c0ce807b1dde018c0078fe3008e3f84acd87e7221647a40254063809e067403d8eef036e06a4649878f2131013e02380111fc2003c7f1803d1e6a001c0318fe5009e426c73d8c930072038c066404f80c63f94008803d1e6a162c027817723be3bbc03d819f01ba3e92027c0631fca003c7f18fe1099639ec649804e80c7166c00881cd00b605ec0ff404f801e3f8c01e8f35000e00e4071809900f23f7c3a2880f0a0a12c47ad8eee808f011c2928011039a00f402d817902f6009c08880430229011e2928011039a00f479a8007033a011c73d803901d2013c7d285850b2a166c7f38fe51926070c071954a808f149400881cd00b605dcae3816280233f8402d8f77008e004429285271fce062c881819d276e3bbc05b807a802300440078fe31fc2018c3b587fb11e9018e0078fe31fc23ddc00884430996011c01e8f3501fa019c046800702a2040c63d963706ea3f9c7d28fdd051e3edc0228063093e1ff4393820d22ca3f52031c05b01224274007916526dd011e7bb8fe1001e3f8c01e8f35000e39ec01c804700c602b4acd4063808e00f479a8e7b007200447bb80fd001e3f8c7f084430996019c046800719260a1c7f480ed1fce071c08192170ed61dcc10487fb0fde127c23d862726de19cc3f480e101b63f5c77782c52801011e73d80111eee3f8429285271fce07442ca80472a62324a023c03d1e6a00e40078fe31fc2001c2448fe501c601e439d87db11e9004601e8f351eee03f40078fe31fc2132c00380631fca02747ef84b51dde425c73d937100223f9c0e88597008e1494a984047808e48bc056c7eb0fde42a43a280bd2a2902767bb80631fca3f8407a8eef015a036c01e8f3501fa003c7f184cb011a001c02d859b0a2253b405a8fe7038e02743f440f59eee018c7f29275036e03c62cd801a80c7003c7f184b1095a3bbc7ef80571eb631fc0ce8fa500c6038c056d1e91cf5018e0df803d1e6a03f48c881bf09da00f479a80fd001e3f8c7f084cb00ce023400381031fce07448f48e7b192600e403c8063015a1cea04ec6b30d4e0272076c05b2b3103ae320908481d300f479a80fb01fa03d2025c05b009600f479a8fdf008e001c88e8c7f033a494c7d2400f801e039e01e8522816f166c0c580370aa9004608185270ee61fbc917400f807a3cd4003800f1dde004484f8fe1016e3f9403d80df033e3e948f48e7b19261a5439d804f1eee114c466404f821e05e2007c05700b6447493084271152003c7f284d70b32144a007c05b24c2015c88e844b084e171401e8f3523d239ec01c819d009e427c7f082b3012a001c24780e300f21cf4885872b024203ec007824504723eda066d1c100f1030e2868e3280f73f9406f803d1e6a00fc00380cd1cf601ec7f191cf25e101ee0668e7b01863f9401e8f35007e) (q (ReplayFast.packedGroup 6 0x21bc399886720f21c342b181d314fe187c53c41d38b9e137409d807083830ed40028545000105ee0e08e4e81db03b4198817b0c3e05420bdc27d02f6286c0e98a57014a01c453a93a914e505ee0e98a57014a01c453a80ed066209f4539847521ba21a4a6187c7044e05ea0e9c1d304fa29ca0ffc6230661074e7648a7481db03b40e98a7303fe054453a90dd10e61f64437873304de29bc9d48a1b0ca63384451889f1d62089ca848a570c7e0eb4ada827314d907fe0e98a730f0e074c0ff8a7283a718840e9871704de29bc07d8a1b014a01c419e815121e24cf2140c62102a1074e52b81d314ea0fbc00280711146227c31081512432186c53693e90b4221fc44087792c3e04520e9ca5703a6286c188800500e229d450d8a57259608bc10a41d39492001403888a503a60ed41408a5b050f1534000428184de29bc3298f212cc509be137827d8a9a598a137c0ed04de0cc430f8a0514e6054453a90dd292621bc50d83dd0cae0cac30c95770cde29b2137ca7304de054453a90dd0b461b34330886910de448441f87330c5629a2137ca0514e6171453a90dd10de219c39990790e1a29ac0f98a57289e08520e1d0dd0cc2515c43785650812017c17285670e66070c34d41038396040a031c6db00c5095630f84228227044c1a742518ca60fc2122c0b5190100ee01d9110847316cc1ff42358b7218d2017c02f1cbd088e90683e90536550c2b59521031e27b42ae4221aa12434451f40bf817e3e2a10ac15103a60082104cd0106222efa0e9c62103a60824108c6150df621a43da820d8f0e459a104c61f2b1e263c1a8854f09f6364c680872f0412045c85892ab0f66063c83c855b2a8215ac968836084132c8c52e898f2a76150ca158361287a1b5c33f964683a753ec0e9861f1046082430a90dd10de1ccc434883f0662222402f869b0b1a35b46b787ff176908261988bc11b1a185414d92831b0d074e0e98173044e07fe99f86f683a7074c30f80810e3e0d441988d0111522efc18886c30d26089c10941d39082187c040871f06a2194441196708043054465481d3194e00840b941d39936158c2a68c9c838f0f5c96241c381ca131c3dd415182a2071a0bdc71b065e0a6491083e1030505466bf815119f2541c7648d7c82a305ec311815102f61c6c6bf8d7d0d9a1bcca6181c310d2089c3e39373065d05460bd8d7f176e541c6be903d0d9a1bcc434883f0c3235dc0a888631af105460bd898507fa054458d417ba9e2150c0e98c9f02f633e4052898528ce35ac2a7806e83fb248c1b041d386ea5b9ca838d7c82f705eca7841c7800a30ca0e1c3e11afe0fdc64f8183875a39b20bdc3311afe0fa40bd8bb7062245fc33e87d50cce21ac6bb90dd0c3635f20bdcd7f07d20cc4159817b1afa00142048c330cda1984a618eb905d226ea0bdcd7f02f635e4002861b186613646bb417baba2432a0bac0b318ca055c05e882302ce3172059c0970c46318a04bc157017a05d463280b308ea317412680968167319434b815702f6317c30a80b318b905ee0ab80bd0bc21b3c0c1417582ea01cc05e87df02ad05d60ab80bd02f631740ba8c650c2a3dec12a8c5e82eb05ec3108c5c82af05d403981c918c6319c33081c718ba055c6204175a2d6070c62f81d3017a194c0fe81750386186c62f4175988230c422d81c918c618c405e83dd18ca05d444a86b7060e568c98041fd839202f4329908b0e3e02f46208c3108b617140e18c5f123a1b840fe80a10b72194c36480af22020d3425494d3066907f663381c90a22318c6208631017a194c0e18c5f183e303c36c83ef1f3619749378407084e41120e9c61518b907260e1861918bd071e0e1861518bd070e2f081c318ca50dc43987d918ce542460f41c38c46318c6338c310386220c39990b71881070e3118c6318ce52fc60f41c18b42199c43f8881110620ac41687332812273c245869a836f1b7433381c0817b02f46328621186206dc62f8c5d0b42068c6318c670cce214462041c187de1a820dbc0bd0c3631920d1c0bd0c4631920c9c6f310d221bc3d1873302fb41a423c944a817b05f462f86cf16f2319c0c98c6322d61bcc75b810f10d2068c41f816718ba15ac0b98253048602f20b3c16708e9064e0be8c5f0d9e1bcc434882b0c3e31746189145188105f65bc861518ba05f460784750da6307c63383ef28761864631417d96f2185462e86ef0c32318c0be8c1f18ce1b34347943a83130fdc1e5418388221bcc433907910de1ccc63182b3122e246c62f8c671d36393c33381c907f208d4ad493cc82ef020403941678dde02ca0a8c71b02a102ce6328c410166319c86e88691056059c2b3819315b902ce620817718ca319c3668183016505de38d864f0ace422456e416798ca313c3688c4102ce0624039416798c605dc0b3418998ca318c0c4817c83270f5c6208547186252a48a2845b0ba201cc62f82272b2605f41d682730ca656d20c4c2b30822245c48d8c670326062462f4193a1ba21bc399863e8313319c620856715ba4374434882b0b721ba4364834d2202194c48e818303c2174419a8e6882fb31942e28375123a05f462f86e918ce4374434882b2bba310401283ad04e6001c0c185c90b4e09943cc87ef0312062e0f5806e83134374434882b18c617242d28c4110de1ccc36685251862) (ReplayFast.packedGroup 6 0x1bac01890a10a8e016c2a2854308ca148c08b80cb18fa428c05d851300c24be4081941681970164972800302161992018c54701a600c402d80590dd6296c97281090e02148c232805701960c9c0c1840104e1032e018852300b2034c972805b08ca015c52d85430a8a1bac06581bb2a16072c7be82708213034c02c92e50062016c2a281092c7a049c09fd5a10a45049e2a180ca8213296c45a80d300b24e342fa910100060424a4381272a261bac8b8412794b600c48d882dc82131bac0ae95130745034e52d80590062016c2a280030c4a195c19582d50dd64e3499685c3236a148a026c6eb06d24e32018c05b0a8a00c432b862504e6034c02d803100b24b942a18545256a049c9c686570be204fc026829503b60424634413f8a2204fc16b829102b2315458a413f8a76315406540d380b600c42a280d2824f016402d80310a8a4294069c6570c49014e92d821d0c0a170a018c00314b600c400e80528063016c02c80030dd64e3401880d3043a0a82069c03101a6296c45a80330252150c2a280ca81a704fc09386eb00b20e8c9c6803114b616f4996848305aa03540698319081504fe09386eb00b20e8c9c695810062296c2a1805b0a8a000c2a081dd0e0e106438f813f265a050a09fc6190b8500c602c938d024e296c00186eb006211442a08707027e56041d1841903ba544c0a1d1812e1104fe02c8127271a150c2a2800314b61c1c10d813f2e11049e0af815d00b6016400186eb240204e429986c9290615642ad8fc9273e4cb4b1e405b8a86296c02d854527c20eb430f871e80b701649c685b70cb2000c52d824d00b6118c291805380a64d9a02dc059271a16d452d8659049a22d4545854302ba151c02d854500064f84093813f86320bfa093c659049a130202ec6a9015619342b18ea51b81016602e80030696016452d86570482262c391405d80b201742a286c71ca6189202ec003069601642a385430d8e296c02e805704821c044ce81e5027e049c7b3413f803e00641a68183064e504c41c40ab9c06382c6d58e071ae61dbc6fa407dab3e256a02ec0590006007c291813909c101662a180ab0a8e542c2a280ab00ba195c02c854729921964001813f0d2218941a5834d006611fc03e8c68827f017432c834b0006479405580590a8e53240e89279262a0b4c2a28657069a00cc36386eb028604fc932855f089e508209fc34b069a00cc36386eb21b6508202ec0ab00ba422c1b940ab80ba000c1d680ab2116151c66091e5114239b2055c34b069a0d142a380ab115a593a055c32700b20d2c0f7865714b601740f083ad027e15141a680330d8e1bac21c9227071a100406b847d26b202ac312413f8d8e196402c834d0332391a02cca5b0126150c02c8f7b14b6150c0648059267614642a2802b068a11942918117020702540478327075a14ec78282271366268c9c1891280bb150c3808a5b00ba50ac2f1843700b10176380800314b6151c02e9251020633048f2889682071c0402e842924a2040c001813f0a4605141cc821b04f65c220a2c34d069614cc011413f82061c0402e92510852000c52d81b324ca0b6410d83990a66156a02ec54702061c040018a5b0402017409f81b3028a03440af81cf23ca09dc1cc413f8a8e0804380800314b6436c09f874d18fe05161028f7d01820bd202ec34b0a8e0804380800314b60172081c701069a0d2c0018a5b086a01640198547051a080402ed36722ea040c86d813e80b3551c410400380ba0d2c1a680590006025425480328007000c290805900ba0d2c1a686530d8e192c049803308aa14bc2ac405980060164029865314b6150c38385450289000e02e834d06961b1c32986eb14b6150c001802f2d9e15142918707226a00340a2c7231a5e1c7a017c0190ca6296c84580a1226a027c1289052800701741a6834b0d8e194c52d8003116a148ca3e864b054600bc845809f297504fea7494d1280d00be02e834b069a296c3298003116a00bc019405ba76e18dc041400380ba1b1c00280032c9a016a001c05d06960d3401986c7000600bc3298a5b0a4606eca3e82c90c95000e02e834d06960244019800303ae436ca68400380ba0d2c1a685430d8e194c52d819b211610b42a2837b0aae192c00181ef1d9a1c7a02ec145027e4e34291805d0471051609f938d0b7e16cc4a3813f271a148c52d86530a8a015c18782dc827f4e342df85c1000a1bac0a2813f0a8a0c3e195854a827f296c8e491a9130604e409f4145a71a296c2a2832d065e0c3c9c685bf077a194c743832502890cbe0ae86eb22c64ada196ca5b2b26152a192d38d0c8604a43d6431988360e72187c1dd0b7e1704329840b254e229c9079181018e014c01981291fd504fe32991c90c5231f4b21813e85ff0cac38f42f5a3ca0b62179c325200d019603295f085e318846e542eb8ac62f22174c00518a50b963ab848085c33dbc28f42d785222bba167c00501690b360028244858b0a3414542ab86ae01ca055c0c90f3a02aa154c05d07710a7e2b1817485274cd40394103820606a4aa2427d8b9e1f4c31c426f87ba24d20e9c005078d03c64e881d3105609f413785a30b92115c8ca80f084fb074c4e8882b01ea4cd20e9c26f13a2074c13e861f144509f641195cc84df437443788670e6641e4386970683a7158c2b28a0721ba))))) (q (q (q (ReplayFast.packedGroup 6 0x15142a883f70f9226f43e088b080fb03dc03e833d0ac615142a889b91156266439b893680fb1c5c03e4103a66e18ba07bc5510a8a021412e40f38aa20972069c5650197158c46540c38ac626b2049c09313b502ae002892c8147159c4d840938ac626c203ec2bf2112024a028d33b00b900c602885630dde11d4324807d049e00bc1ee930908ae13bc32993ff0de621a4439882b0f8e1f642e88227006234947ed8cca806301442e286ef08ea01f4127802f2612482caed903d27fe1bcc434882b270a167c0c680310d9101f6028804d08ea1924313807d17462e3c5da86d308b61bcc277886910ce1f1c3de913a80fb158c028c04d08ea01445c58f39173d01462e286ef207a093c324847507ba09bc32986ef00a2028489a82dd0d621c7a028c24f0dde11d42e2802f0c920f74aa3930908ae01f490595db0ca651f44b986450c96197414c80a3278a15e46898051219232c2028c24f0c9209bc23a86ef00a1028e68290c9195501f6277804d08ea192401793ff0de6219c3de88690f8e32b468386272275014e0028c1c80a3186438f404f8652179a026c0050246013c23a93a921ba21bc433873320f20134afe816700a213bc22b83ad0f8a02d41c5804300e101460278475075a01349d495fd02ce4374433907910de1ccc36685c52662158c622861904e602d400385710e1a01cc0c3845729ea509c3cd814d1cca15cc2b6830b062606d2027c0051d924ea4b57404da7520a22021c333005a010c02693310c9e1c6c28186b4809b030c021c04d00863512026c043005a188c02680810e3603ecaae86eb0d761e34012404d82d60ccc01680430c3e014430c871b01f60134060804f024a1834b1c404f809a05ac016861f0666014430c871b01f6148c06080ca809b05ac02190ad1982440c5eb4043932e00b60b586230c3e1864055804f005a010c1eb904f03e60ccc1e9955d0a4613d4a9e804c808700b40b586230156010caae804f0a46187c30c968500f9010e0b5802d0a864cc412e402d80a6188c30f903d266205ac055804f0c320ccc2088697005a07ec0f3804301a6166c2ca832322ba18047a984c70a860b4457780a30372021c07982df06361ec49d28c251cb103ce19980cba41613d4b1c40438086058485f81110a7100b60b580531982188c055804f0c32187c199855501960f54291802d052e482c13a402d8f1a00b4a7b832081a73d147c2816d1d11032e42b904e818f0a5c10e8c8c80a705ac31180ab009e186430f83330e360f5c29183d3241613d4646404f80a6187c81e80c7083a073c30c83330852484432b804f19ae0a5a027c04f0c1a13d410c82172d6a2bba063c6190c3e0ccc827856f07ae0494306829704ea03541818e33077d014e30c83330e36014c3049089018e09742a180f2818f00648de40538c3e014c21486570c1a00a410c8217271a0972029d17506660a5c1c68395083a073c1f086190c3e1c6c766921104d614843648891041e3f24029858109d63c14577856b1ab221ec6ad40ab82d6014605580512ca902ae07780828127159445e4061a16205d202ec093012a031c0648f4c8067085461d402f8022150c1b940118006296c2a380110066150c29181bb005e1b9c02e94eb29d215040818449027d0176052802f0dce004452d80330a461b2c00186152bb100be00880330a46256c0088a5b006606ec36585230a861514329893504720174081871f084e00ba02eca5b0ca624d42a3800324a210d457680330022296c0dd8935086a194c29186cb0472000c164864b0236109a019ca5b00221b2c09d81290a8a000c02e840707a600cc055865926621894a4396570cc901762908a5b00221b2c09d81290a8a01841e9832703664cc402e80030dce521c1a79657265a20e2055c01114b61b2c09d81290156034c19380ca81a74cc43ce40ab87a614842a2933100b900ce1e980110a42296c365813b025215140018653126a08d41fa8033207a02ac065805c815714841e98653030210ac0554033827604a42a28a5b00221b2c001889b00660d3ca3c805c8197000c52d86e7247a0d3c10b96808157150c008851115de14bc2ad40618a42150c52d8547030204ec08b85450006074c03089350e3e187c81e80ab1ede47ec30c9605292e1684434882b270a500c12b40aba0423a4c24886af204d01860e9800b1ede4084749806109221234813902301ee4852030cd011b26329c7568c3a80bb08b43124011834e0042017c6a50c89004603087ab0a460044230801f00c202942a28543000618942a389892bb100460308523064e00bc232824d03520042017c547000654640308327014a104429184570a8a150c0c78a5b05660074050802f226a118c028825905a6267414c960f00ba192437b886910de219c3e3873320f24624945814e80bb04cc055856300ba36d2030c5470006546403080cb0006002c2a28f6f01a6040e2a285430929034e00184070a8a151c0e98523033a0acc232813f00a23c0c553878281971514005854703a6150c291801f08c21124a64950b232e072c84c840d05c240f2030c5450a46150c52d89350e3e187c030801f08961a9427340618a4600bc232405ba3d2180202cd18b05b900c6002834e800700c414686eb0006016402d803100c24e348508fc904f60e7c299855880c300c4125805925ca) (q (ReplayFast.packedGroup 6 0x2264166408d800a21a43e3889900121bbc30f8244810b016404288690126023400484750162278ca5989cd0ac62682058c0091046024a046c3d5001211d441f808d011618bc4f393e10e3a042a049c09311ce21a43e3808b2c1623fa049c0b1000a002423a88690f46021c045891f04c605cc0044085801221a441f8059010a4a1c049804d29260014056409390d2016404287c7002621a43e3889910d21f1c41f8085250e20ac04980b310d220ac042809329662172060c00300dd02ce44c807281270d1447c82272592172c40e859f25c5004e2e28089010e022c44c88e507520e9447c80130af63bd47d3939f035a43e2042c00510d202140498177016321a4055c7c71131024e004808b2506185440e40858f8e001403ec899123d016602c88690f8e001405540598dee002603e8059010a002202cc05901260024060856511e501660588009018201642b2862313ad02c6043808b251e1e9c3eb8638814743648bf400980b2153400480a2815722644824093812602ac2b389b88157024c00488e08147034c46840938126159400480cb0127002403e80930162022404583e911b2028c044808b11b21f3444294bf103a186c02c40a38f92209c329805900fa028c05980c3015600140e440ab8f92209c02c806b01ee185c48580ab1221030eab5892681670164059854d13ad02ce02c80090166187c46a8617118a02ac46540b39ed6016405980c18a9a0162058c0590182030c0758565016103ae06080c300fa03ac081811b0aca042208dc089011623644b441098112022c46c895900d62412081c89901d70304061808d01161f2c41d92870c6603ac40e40f7924e187c48f40eb80b203ac2b2854d139903ae30980588187016400488db11ba03ac3e5883b250e187446a40c18012023404580c10aca236c08180ea8183023404580c10c5e21143e680c30ace03ae004807d0112022c46c88c08187030c03e895081870234045862f108a1f3404488d881830164058c54d13a5028e389871513ad024e46080858ace2542004c00900b3024c4fe807d10be25aa004c07d0a9a0214051805900120ed4044808d010e022c7848fad1ffa3c8c81283e901d5028e00480590162101c044808d010e022c05188ff12960f8caf18fb11e221f2c0d887a710764a3c4fc871326aa4b0c4f3928713e9028e004805901620224043808b11b20fa43e587cd0f4e22149bb91c30e1e028c36a928f103a185c4a440b1811225c449983f722c21f34442937721ad028e044808b0145016602c80858246256202cc05907d2042202cc009016201642ab8087011625c447f80c1018603dc3e987a30f8e4a3c44c80851262180c1ed83aa81ef188c31c89f881870224043808b079e1f2c3d3928f0c4627e2060c8ff12e20224043808b080e252c1f195e31dd21f2c44e87a7251e27e438985cc816301642ab8089011602c44b88125080e252c1f18fa8816301642ab8089011602c408d80890116101c49983f71f5102c602c85570ad6022404594e507d21b5436c86d71f52101c0ee840b06023e9c7d1838701623da202cc08b018201642ad808703523bea02cc0590186207406080090112022c1e787cb107603dc09f94db13a64a1c30889cc81ef0164044808b079e1f1c3e980f682130224045885f079d03de2b1841512a10166060855b0012151402c812701d603dc084814c81d706c40d680ea824f15b43848126818715140614109810e022c08440f792e2021c0458efd23da3bdc1f181091295030e2f080c10ab60024ae280c3024e03dc4e481a9261a11bc4c940f78112022c2b686d529b2255a075c089010e022c4b888ff07c603ac4a540c38bc25714060855b0352030a075c7711262226473a87cb045e1e9c4f3928f27b20212061c08701164c342f28eed018645ec77b40c3810e022c02c814d0a4e030ca8e8edc8183156c0048087116603ac7918143055a03440cb82af0dc61b9437081692b8a207406080f7028a053477885e51e1d0536384897107c6252a0a2cf131e3a3b9c29387588183002415680c1035a3dfa0a1c55b0c7606ac769413f8112021c045895913be23cc4eb88d9251a4a3a093c089010e022c4ac89df11e6536446c86d50f9620743d38617251e275a092c08b0112046e1da8fa682130ed477a40c3810e022c1db8ef4810b25a41f489f880b3255c1f489c88013249406180850a8a154408d8195021208142a28551024a1564137865307ba046c0cb80c10012148c1bf809f00b2538a004c5590952194c49283dd02720dbc11a82a505b600243708c7c824b046c0ca945d0409046e2c3855a81872494061410b8216277a061c1a90236049406180890116048c093813f1f563ecc17e91fc827f13fc27e8974824f049c27e83e91371049e1ee808901163eac16587070dfa3eba092c5170abd048e2b18950823706a405089d713be157c4ac80850112023404588d90f961f3441d88850c5e52fc4e9881d095216e42ad856b29ae470c49d410b8ac626e2084c10b01120234045895913a6275c08489de8217158c044808d011625444d689b9134e042631788450f9a236207bcef31e3e179478d40aba28a2072051c8e70db2539203ec07d0a9a02ac05188de815707cc03e4093913202aa03ec07d012502ce2a888b080fb001407b807d0166277c49d93fd1132) (ReplayFast.packedGroup 6 0x8ac02687c70f6a0dd43138079004a25ec0ce90b104e6001c0ec826524424a2c3c883fb0ef9011e01980212dce0ff40198005008e032c61e4047808e00cc010815129263ac4113805d132a2f04027c653063e422c2c18593009d0176019802102a200fca49804701ae0cc4b73815100f23ac411386f710de1ccc32983dd00ba3b2467d82f905460c7c94940478066008401f96e7000a0cc40a8809f01862c9456b8b0100f23ae402384d51639030e0028567185a0e9c0a8409f8066008437b887302a2001404f856701862f047618b9c8187524c616409f957e524c56b403f804200ccb738021006600fc06180e901f600cc37b886720f2027c76b800306c2040c58c89191601040e2b28ec719ed027e04f803281f7030cae740e98e3603ec0198021007e0ff40618ed681af00cc0818bc08187035c01980210c32027c01f80b3000a0544061803281af00cc01081510c3200fc00280d70187030c5b940d7825e001432783dd03d221f4291920b2bb6077c341967706f5027e0a8807d8182153c076403f8dee21a40028151009a173c060854f00e1008601980050042027c01f861f066100fe37b886f0e6621a43d1803f02e6089c0be807c813f00841ba85c5042a00cc002882316e501f60408c188043187c0028033066201f4010809f02e6089c36986f5082221a443987b50fb2400c1b29404813f00cc002802102e6089c1268f7316e500862e2802080fb00cc00285c5004201f443487b5013e05cc113900329e9027e2e2802102e6089c8018c19185a1f3cb44407d806600142e29075004100ce07480331b2605440d68d01034a0cc403e8bbf041208bc965407d9b26563c591801106c21b5c6ac85631ae606940d68d010662263c397807d1b161984b23407d8b0609bc18f807d05320a8c10f809f01ad00ce2e28d5906a2158c6b9854f0a8603b41b08d93218e00ca0d6d55b03e653ea0d2c0e929f606945df861f02a208bc8b387b320f2364caad81f31a021cbc722818f0c3220920d2c6572ab60f746ac8563256635ca0cdc25302e5027e113809e83271944408418d8aca05d20c3c6f710d21ed40c1c0f522cd05fe002960282ef1ed48b3916a818b03140648588824b459c0ba40218042302200bc01702ee374c0928823046d05de0bb82370dee21a4415817f1bba3664a54836082ff05fc5448177046e1bdc43487b5000a314c00b86532162047459d908b1b32158c2ce8dcc82ff59fc2a78dcc82ef15440bb80050b8a26fc1da828682ef378c65f967f1b9a05dc68c817f10e6153486e823682ff0fbc8e2401785d2005c6e98bd5045e05dc68c817f1bbe0c449658de282ff188c00b8dd317aa08dc002949318a5005e00b81258a9a04920bbc1250a9a0ba411b967f1b9a07e444781f31512559459d4017846e001400b8c52824b59fc6e6410f878a010a00bc6f710d21ed48b38227002d01e633385a106ea1bdc03c8eb7021e416c204886f05c620d43998793139e4f3426280e50249037623080dc82d309cc805951d2c59059e19c835882c31b34188819328ae01ca0afcb8516ea0bdc5b9415da0e250fc615403f807e05ca0a2c151009a2f0202fcdf7009a2fa201fc22702ba1e9442a817d2c9a524c34b82b302c20a6415e82c106160c4c0a284ed007e5a540b381f4807f0204113815d1102537c2ff86f310d21ed41aa835b0d7a0cfc0d2803f00bd0516040964d044e057442a86970d36197445c815f2d2a12940b3858f0a29017e04094df0bfe1bcc437883506ea1a6425d809b0e961d1c3c982610bd6185469f895f2d76051402f4161844e05743d2885502fa524c91295970cba1a6c276816102cf0dd4227844b051a0a3c577821482c30204b2682272d2a057ea6f85ff26850576861907280cb0fdc61e4009801201920a7c0090385053600487dc8077002401d4077801201da0a2c00902fd050e00491da827f00243cb41278012445a092c0091355048e004872882370024392411580121c8200ac0090029042e0048726821300248ab40f7a06217747e340eb848e034e0f98024818303dc0608719000a034c3448ae304be2c92069c0d3018203dc11783fd01d61c64012826f02073b245ce40f781a618641fe864f01d6001461e8c3518324acc27784570a4600940d7917c81a7186437d886720f221a441f800501a630f4039829d1869034e06080eb0e3208bc0128ae3018743fc5dc40c19d62001461e90dd10d203040698619018503ae00282270c3203ac06088690df503ae30c8227000a030c75880d3800a30f45b994b30197306435f93968187524ca7340c190561ed48b382928167000c2aa40b1a84e52d2055c4d320d1024e15b82bb1f79023600280c081171b6471f40858afe2a04509808503e62992044c0090229021e8b38070810b2adc0028071067a0fa404280871566187c0fb87b6810f28ac0028071062245fc96587d103ee41e4a5f8615046d0216042884d0eee15fa042c84d07d2001445d8011151e2a0436b8563152e021411d9646810b01c418f807d05464a4a03ec26f0ca60f741dd818f0b26156a009c647116e5072004c0090026016643486f6802702ac3e380130112022c00288d91261004e00486f700b221a43e38085011a024c00287c70f5601f441f87c70f460024043808b08ea4a1c009804d0f5202b2049c0090dde))) (q (ReplayFast.packedGroup 6 0x133c33a40338dee21bc3998097000a50fc0f98032820f00c4079800b07ae089c7af8117268e54ec4b29694820b025c00280f3044e1bbc12294a52685040e66a8d9481e705cc01840978c3e00c600280311d92029a018c097001603cc12780310b060c7c99880a70dee21a49cb824f001654ac2e7966d0ca609bc1ee8eb1044e0412053c0f30062008404b81030a9e001408386f10a8625bc64c8d1314ce30ac43488671a420cec22d90eb111620ac3de86df0292250ca048045023208ac1f98381014e0052083c6ef004203cc12780310a9e437443487c7012e074c2c1800b063e4cc4203810710f615ac2a1836d0ab2156c7c5909f031e408c293958b1839041e41589f7296e116c2e785d12ce6089c329826f07ba0416194970905ba0a8c25741038d9a1b4c64c40f3812e03cc64786d30dea219c92f8d3681f744d41dc40f39e725b1204bc475012e03cc433918908ea497c66440f3a1ba3b7a076c02509ea14a204bc1f3012e11d401282271ee65af204bc475014a03b463680f32916025a079c1f3014a11d48a740ed814a11d43d58b7b182203b4079864f2d36453a079c0a501e631c2076cb7b18e205d407680f380e6437443487c7070903b64cb968281d72bbc01040e988c2118ca1540d78cc201ca032c3e900ca3ae2065c1eb0119030e22d8020818313e401040b1abf6148a045d0eb0ad2046408a407f804a089c5958eb122d501f60028c7080cb1b3420489bb29861cc43368045056a4692024cdef009a2f82023c6f7020a125a010c07f004100fe002825c8043008430d897b007e01940108717008e422459285650091019601f8065008e0084b328f2107ba573a032c065007e2f040028c3d067a0dd4878821480cb00fc6548bc12cca00fc0028c3d1a06008403281510c3a154c198854901da0c441b088472481019601090070f6615443de854901da211c0fe403f80fa0194010803f10362e74045854d1dad022e02381c7004100fe023808b211600fa045c0210e2e1c5440d950280cb022c03288150429022e00280c30662199c03286d5181201d40108c190a8a2434079407586224f4a032c075016205442d080050daa008406083310cce518448380650a8a4c6c59b918d0682022c1b0887f046208a443081070a3a20aca0484b70299030600280210aa203b40879461183101d601081b703fd011e03f800529ea011c06087050042032c0a893d906621c049f0865101ae03a42b180eb17762ed42a4854f042a0d8403a80ec81d7035c38280cb02a200849ec83310ca20c4410a902d0a9a4d3a074c0d70e0a1c04065815127c200849ec83310ca235545d88311205a085206bc7050042032c0a893d906621c049f08651178236341889233042a032e01081ff01ae032c5e0804704fa340a065c047019633cc06580d701d20cc45d8822f0c9e53fc6aa40e98196035c5d887c30196199c010861b1aa5032e01081ff01d2158c06b80210c3603ac06586670f85032e065802081d73b5401040e98ac6011c010854d19ed035e329807f269e01fcb32807f01ae03a46a7870500424a14198854506c23b14b8740e981ae171403f856313021c14010928506620d442a283610aa203b403a8c9d01cb0ed40004075829201d206bc047018301fca814075a89e533c958404780ea011c3298d550042158c2a68d6e808f02940238c2d053e01fe2a68020808f008430d80d701620544382804701860cc401083c5014a1c0403f8ca90e6a2ca203fc0b102a2008419d90f11e7501d603e8021078a01d4058815080eb011c0528075181201fc8178b8880ff011c010807f0c36328203ac02100ea01fc30d803f03e625ea03fc021008e1c1438080c117520c9c59481cf219e2bac207822727020c04169829700fe4eda03ac341014a1c1438080e901ca03040c48b2916e608cc03a40e98c360082072c3411b0e06245dc40d79aa6158c065c54d1ad9030e3118020818300846ad8563009102c6310802080bb03948594047808e0084052803f0a8a19640f5933100dd011e01080a50a8a011c47580f2808f0174010861b07621514a26862102a2011c03e8887014a1c1438080b1165208bc03995bd2b7d02c6010862102a2186c05280471b0240bc61a407d83fe008202ec021050202940238c3d1b1a40bc5e040498a9a35d2023c0210ca20ff49988551038100feab38020806702c40ba402180660084002803f008e054432486f710d220ac02e8293187a01cc9c480490dee21a4415886f0e6620fc061807d066101760198021008e054432486f710de1ccc434883f105600fc758823300ba153c07680c101d60cc40618ec919f9030e9c4866106fa50fa04fd3890b46586202ec1511d62089c01281510dee21a44158d8d2712115c2d180051d621a243da88670022437c1b086d12afd011e0198021007e084430f8331000a241c039804715ae053c61e404783e600144118b7300e6187c1988c190622515c61e403f807e054401986f710d21ed4106800529e900fe01980210c9200149a794f5007e0cc430c90ff12f500fe01986f710d220ac9c484570b460014a7a886f0e66219c2e2804d007e000c1a98360807f05145da874317610086019802102a200fc0028047009a53d4758822700ba1c7c012826f1e2d0176b3296e7075a054419880050dee21a4a7a8eb1044e) (q (ReplayFast.packedGroup 6 0x8ac0b8808a809b219c83c8869107e004c1ee86ef005e015434b871f126a01b40268d0c80bb004c02a86970dde017404f81471b85027e37b88691056004c0028c4d1d6200844a1854f005e08ac119858b033a36844da8a830da2022a02ec6f710d220ac99a822708ee313437b886910564e2422b85a30dee21a44338013005e55f43688da080b3196c364405580b2004c02e83dd0022027c32b861907a6254c6898d051a1643744348867105641e49598d070ada4f147e7865d1a1a4d4402a835d0899027e009805d00b217144d78d0f019611d202ec6ef00ba061c166405d802601643d58657004a089c6898b032986306c1ec92b30aca341a02ccec900b2371c30c90ff1b7901667648005189901366cd89191b4d011e6868ec91b8500568b38c448027005423a8013008e0014026805900ba0b1c0d1405d8026005423a86f710d2011c026805900ba193c38d87b52112060a02ec005075a010c5138be303d62b2a02cc0050dee21a43da83fd03e6060c039404d800a011c00a84750dee21a402685cf0159011e009801508ea1bdc434882b10ce168c9c4933508ae089c47c80590c32011c0268b8517f21b3cabe4059802a11d437b886910564cd411388f900260eb40218047009a00940f580f11441011e00a86f710d220ac99a822701a5004e02c86f710d220ac43386ef000a004c1228c030d9a027c02c8015002611d45fd83fd02c9004e02e804700b21bdc43487b5105642c408b8013088a2ffa009c047002a11d437b88690f6a459c1198059216201741d687c71056219c1ba85c50d9a05c409181150025048e37b8869107e01b63308e672bd2526202ec047002a11d402c86f710ce21a431383fd21fe017403686cd075a1f1c3da882b06ea459c8588171046601e45f0811584e6001c0ec928b2442042e07f813e80f313fc010406d97d213f45e8405d802a11d437b886f0e661a6c32e80590d3e0b9c1fe85c500ba0bac024405d802a11d41d680590dee21bc3fa837508221ba413985b9000e183c133846700421e4c3d7831701c2125a023c01508ea0eb400280590dee21bc399837508222e1403c8b7d0dd209cc003805d00e616e4036869b0d3e1974336860f04ce119c3c980210f5e0c5c070804680db00141fe80bd09fa2dd202ec4750dee21bc3998869107e0dd4208943f10920174a2b4059802a11d437b8869107e20ac02685cf00b201b400283ad07fa01cc14993890cc2198c32f8c7904e6001c9de956f0f2212cc21f87fb093901b637b88690b9e0b3a02cc015000a11d437b88690b9e013441f83fd2b6e01ca00ac01500b2524c0a74015802a4d8400a8b9f00b200540028b7102161bdc434886f0fea20ac5d590ff0a86030c5d385ff0b92008403688c2821700542e28115170d005602c814f0dee21cc3ec80591d92300c85d80590dee21a43e388730fb23b240d68151028a1ed4858817d105606247588233045623f460181a5021621bc399819d024e06c40a180150d3613c45e8401580b2051437b88690f6a42c40be88fd1d6208cc115882b031200548c781230f02300c3e3819d0cc64b7c0c8928a82871a740a1869e836323f419e81ad02461e040c883cc835b0f9c20a41a5861a0f920c4c943004105f608c854f145905c62d284412afd054676496f480b3051402c882b02fa18640b881a508ae148c09d8189018605445e88bcb09b22f220b8c0590b9e05c20d2d389277505f60d6804d02fa1bdc0d28005009a3b245c241ad8c9e5a4437b805902a2173c0c481a59d8e43fc30c8bf8831305c4a49861921fe2e9a0bec04d26c105c600281518c3205c47648c1b02a2308a0b8cc4d18f2054606184ee829f001437b886f0e6602d434681350dee21a405a886f0fea20ac366807900423b2460d8c231186030c0b8406d89f201b20a2c0050dee21a44158025044e05140a6c0c30ba105161278025044e1bdc43487b5105617142e592c90d7a0d5462286e92bb904d62e28030822b0dd4018410792b6148a082cb571c3e04140f98134820b522469a967d1bea001463792cd0207063c90240f3a55642c40c787b30e72156a051c0a323ed02c68328020814f1c346db409796722bc4a308ac280a7014c682854d0ac63452029cd1f012e014c68b40978dee21a43da8005041a3072029c6ef00a6347ca4986f7174221a40028c1d0f6a171468f90ff2162005c08b86191a3a341469085ff0042029c26e88c30dd209cc2e38d1a80ab57142ac84e52c49004e5f98bfb17d601e45ff400b80160a3c079400b802603cc11380052da203cc01882530016004c00286ef0bba175430a85430dda02c2005c0f3006217742a780970a2201542a38031001603cc0108103051a2bba02ac547012e1444018802107862bbc30a88008027004c1c580310bba03ca009c03101e617740094033ac9a532c094819700a9004e04b80310066004c3e785110b6603cc00280210a460a340824013806200cc2d980f3012e0014377802103a6004c28885dd0a460416094828f15de040cb3a8217069d004e01880f30bba00c407982430062150c01981030dde074c32885b32c9a03cc1138097000a00842919549022e04a414783c10c2a09ecb4a8d9715de1bdc276886910de08943da873300260d6c32e869b048900ce01880050016041408380730dee21bc39980330bf6) (ReplayFast.packedGroup 6 0x7c002955316b1007e37b8023003e150c016401f8046004400f800b004205ccb2694df0b66187c0cc81f52d2a0b140c98543089e2e42011c01f0042001401180450062208c0b985b30ca2185412180331b2a0b140c98d968063007c01180450eda00c400f805d0045011601181ab259900c60248031008a1bdc437873300420074002800d016a2decb598c20808b007437b8869001a21bc39987c70f6a00848b38ec9195e34cc5d28045259900c600e800d07bd008e00f86f700461c141ee802d02e616cc30f86150336090c46480d101aa16242164023803e008c01686f680470074377861f0ca2478200fc01f008e259437b88690f6a007400286ef0062004419596770eee4c24905895b004606542c480d505620754113801380260492018c0470dee21a441f87c7003a0014006803100e62dec610822300f900c600680470dee21a43e39403022e041c0c780311d923864b158bf0806300740068d312c562e92016c86720f221a43e3800d231200b418a8030803f011c00f8049001a00740268ec91a65013637b886f0e66008400e800d009a342417b8d30809b5c64002800d00ca01ca024c6f710de1ccc010801d001a38746db8bf12d6634da00fc0470dee21a43da801d000a00340248339003e148c08b8357016a01cc610971900f9007e02486c7008e0d1c4ad8195009a028400f404d80921b1c0058047001a1bdc1a3910104e61ba44b2886f0e6600842328023089215ac307875b0cba38749af8db6803f002c13986e907ba00444b2801d0dde007c1258179009a0e641d98291016609c42ca80d526310136182840a8093011c005801d00220d1c4b293310092256c0ca816911c64b948c192a7014220e2024d33100161bbc291813911c61892023c9652662001441181730c3e089c12194cb0296007437b886f0e66008400280b500e6011c27c815d02bd011e00e8005016a306c5ba8161189900c600e800d2c4500b6006817e80530034595401d801a00c4014802d07ae011c00e9593009237cc37b88690f6a00140308117001a2f7c05e81250f8e148ca29818f25160ad444a812b0041012601683d7003a564c0068031000a011c37b886f0e6621a43e387b50ac636cc5e38c4322ce42c408b852300f2514c022c69f031e0ad4945401d808a011c0058029005a0eb4002800d008607ac00e4045801a00c4023800b00521bdc433907910de1ccc434883f075a01241398007008a158c6d8800d008e158c6d986f7001a011c2b1886720f221bc39980a6808b1bdc43487c70f6a0dd4002800d024a02f40308df317be017c6f88a09067a0114b1595210b5e042a024c00d009a37cc5ef8df10ffe0122026c00d009a386470687c51c290136006804d17e2384c3ff8e1c809b003438683a11c1d011e00580290dee219c83c886f0e6621a441f87b5006200140b980810c3e089c30a8125000a083405a80732d5a1c34217402d806200a400586f710d200340168047000a1f1c3da800d0aca02f4030820d03425afcb158bde805b00b430f86f710d20134016802910ce41e441f800d2d7e2d641d0861916a101360058029001a011a016c02900160034016804781022caa016c02d00521bdc433907910de1ccc0188005017a02d403985650e1a2ba2016c0310dee21a401487c70f6a0034106833d21625afc016856503422f7c9e883d0805b00a437b886720f221bc3998411001a2d3c5aa870d16b100a60f985430a9e002c1fe86f710d21ed41d68031000a00941138087005a097401280050052006405d80c903b6096c28a82e50bba0562018c00b006207ac07a803103f2208c37b88690f6a0014006812522ce07acb4140319046000c002800d0062089c0468921298627a2018c327000a14ec037401d95462a440788a9c802b0054570856715d252fc56a4015988a3134a5f8c1a802700342b183df2311003600985c5000a00c40128011266204d40c59331006200940028015002600740068563009e055a006c021003a1bdc434882b002a4e1435e86b70b3e004c33d80312662009432987c707ba171437790e9022e148caed804f0166011c0c7928b05320b6c006864a808f574c0c2401d8dee21a44158013006200941ee8015008e007405081392cee148c01091e9270a52a48a285630d6e014418382d3009a0ac42ca80d527da1562028c6f710e61f644378733082e585c6a0404d8dde02cc6938df907663c64374831d060e09c2023c0470a46045c01086f710d21ed44158005002a4e14a5486bd0555011e01880250dee21a441580150b8a115c9c484ef0b92167c023854f025e482c23295db21b6158c6fc80230dd209cc2b5875b1c09011e00986ef0166171490595db0b2a008a018c015044e1bdc434882b0299005600985c5006211d437b886910561ed400a95fd008e013411385d1266a2234149845713521ba40b38058809b0c9c29d80ca808f005400980310ca6014423a85c5019500c60188015804a089c12786f710d220ac2e884570b96167c82d85c5226a148c00286f710d21ed4012822700fe005408680ae8063171401880550dee21a441587b5009a0d1403680472712115c29181172162306cb8c8c4c80db004c13780550d2e1bbc38f801300bb1674137404d8dee0174026854f000a162c36688691056219c0ce8ec9129e306c52c8eb10466)))) (q (q (ReplayFast.packedGroup 6 0x5d20abc0cb016638dc0274127824e01b20a2c547010a002c37580030a8605141d6803b0a2204cc81880fb0186041c7e341458a420492093c00b2a6605d2092c5450a86000c0058523000a115c092802d00da222c2b18106824b150c0028157001608bc005852308ae222a02bc4a12a26160c1c1832911c6015c16941238196186414f8245004600b402380c1003e07cc04e83e928d9043e37485b90ca22634a0c84a929ad03d6254855e811f023c25740f3811e0254782812481c31684068921d0195004e009802c819f40d4049903a817b091406080ca815b07cc2a6801e805f1eac01740298196187c061800a8027004c014402189260082054c4990041029e2348020813f11b4010409989160082049c48d0041022e2478020810f1244010407b88b2008203ac45d0041017e2378020808b0bc407a4043800a043a020c5b3032500ee00280428067038401d402382ae008c0358244804700cc00580230cba01040654023808a008434b80130066002c01180ca808b011c019800b0ca6032c2b18175215e153c2a1809d010a03c41f490c7004205ec046813d029d010601180208067032c14f80cb0cb2011c30f90af048a008404e854309f20fa407886d700660104628801c808329744548761054a164c2164033808e1964857854301e21b5c30f8245006616cc4368e530a9e02741f48123010a088497d808d083e053a019c09d008e004cb234029803a011c0148087017900a61228029013a07cc00f402980ea0fa435c83ca804b1ddc045402389f2011c42886b70a3615ac22d8ea5003a14fc113802307d2027419385e7003d008e27c88510d6e3e6a00fc01f0ace00140658033024e017c0028023266201ec04f81268047007c2b38005019600cc09380d324be1ecc9a48028803f001401280410132007c139804500821ba404980a7006601ec01186d7015a4cc407981170a46115c2d880210016576c27c86a32c9e3e6c00e909f0cba527a022c099003e4cc4019807b024e0fa4022809f8a9e097204cc07b004600cc093854f218e0212049c619008101ee2a181268083049c2a19331006605840a78127013e187c053802100f6051406880ad0082273c41b882d0f6a215410180b3000a07e412e80cb010a4d240694041813e0084400814f0c3e167c2d4801d0ca201040c985df02ce0a3404c4041824e027c30f80a7029e00cc333880100f600840a2816101a216a400e831f0ca2167c12484a90b5a171405485dd00824244148903a8083024c9388f1d203e01047e9409382b6024c77c82b51e01024e04982b880f7027c30f80a70042053c01986670daa159c01184f9216e146c42a856b0fe620b403d80cf0b3e00740b3845729a9059e2ac84a90ca24cc429185df2c125a5203dc14f00f6273a04fc161029e002c0b38567013e0014012822f01864a842744167800a0584068814f001620540654165800a011a053c0a70ace02ba0b0c161006700cc2b3804e82c300840b081270c4a5a5c0a781650ace02bc40d80b282cb053c36a80ad014e011433384f9109d0586093806b80d61eac09a8567009e032c02fc0b307d2017a0afc0cb102a03420aec2f300b1056e7de8eeb056e3f0209ac1350ecd041e065822f01a102d627b802081170f4c03f81570296007426c8619029d021e2b180ca80ff02cc2b180ec80e702ec2b180f480bf3dac014c54f0109007600e805f005e0014039802900fe1b5c04583e901e6045c718810680bf056c043815d003a022c02f831108261f5c39980b52c2e00820aec01d01160fa4014415b80be187c005801d011600a415383e9067a08bc3db41058c2a053a005c00b02090216005808482af002c0ad40cd801603320a8c00b0d51039e00580e681b7002c06d407b801601ea0a7c00b046d053600586708297002c32641478016523a0a2c00b0ca901a600580688267002c0994143801609b209ac00b25b904be00590aa8257002c7b74127801646e2092c00b1365048e005892e822b002c4b6410d801627fa085c00b1bd103d60058dce81e3002c62c40ed801634aa06bc00b1a8d034e0058cb681a3002c5e740cb8016312a05dc00b1b3d02d60058dc08167002c68840af80163712056c00b1665029e0058b68813f002c567409d801630a2046c00b1829022e0058d42810f002c714407f8016379a03ec00b192d01be0058c0080db002c5f3406580162eb202fc00b17f901760058c0480b3002c66840558016352a028c00b1c5d013e0058dc8809b002c6f64049801633c2023c00b190901160058b108067002c5b6403180162f6a016c00b170500a60058e2c804b002c573402380162d0200fc00b15f9007600f81f30039007e0058278803b002c1a14015801630045fe86611809004e0058c8501ae0912006c00b02662c22005c00b0c3e0014006801f01da153c009400b80161bdc43487b5001a007c0028025044e0074aee86e922ce005200ec6f710d21ed430a820d002b004c37b886720f2007c00e8005002a0272009c01f004a089c37b8869000a05da006c00b001a004c00f802504960934002854f004617dc1af82c280474cc400f886d083d004e00f8025049a00a2006c6f710d21ed400e801f004a093411380050026007c012824d003a00bc00683090dee219c83c88690f8e00142a780232de20c548a74023801a) (q (ReplayFast.packedGroup 6 0x54cc018403381460122011c03322a90086002802300b20084005804f00f60186061888a80b30124016804700af02f4a3682448043008c0248003004202ec06880af0622027a010c04907d2002c00180210216051c7228033a8fe063c44080ac8043002c06180490066030401080590fe1008e00f854f00ae008c024880500b31f1c17791f680af00cc0058003009e015c02880c3018200843f887f71056216ca0493890d3602040a74049803e01b40248061001602cc02a80030066030c002809d0eee035c0608ea50a0e008400e814f0fe21fdc329805910b604ac34d865d02790186036807e809301b4059800b000a0274061806d2a660192019c0610c3201b4024801f01520234005871f026609bc00e806700fe01a4019805080d304cc36b83e918a20542033c04900e50186024800300c2053a024c01f0a9e023c024805780da000c09584070286074c05f40498006007c054854f011e01240a6827306ea0234005852308ae013c30c8051111608ac034804d014e019c119808508ce1ba406080950232046c3c88265000e089c90595db03e2043402b860f0cba00ec00e85832b39015e03680030d8e16ec2dc866500ae05a204ad0b1134a1ee442a882f0d36172432e90f48093000c00f80a90a9e023c026810d00da0154042808d033a119c005811721621ee43d9882f0e661ef451f8049009e030c09a80512812053c3748c5504e60304ab6408f811e01b400180b5012a053c06783e90199033e0a7806d00061c0c44287d92a12033602f8052816b01b4095840703a616548144095811e02a4036801f00160254059806d0006014c36b819d026a035c06080c31d4a146c040c01d0cba020204ac08f003e02a4046819d0016000c1f48135019a02ec08580c301823a9400e8653027a016432e8710811f02a400f856b07ba01b4046819d001602d42ac855b026a126c04a8195019a02cc06b80c311164dfc113801d094e0ca407c91ef0546023a066c3e9014502d62b5806d00063afc02940a9816a02a4066806d00aa0234005827d00a1033600180b50c32053205ac08d001602a411791670f6a1f4c3d990790f7220bc00180b507d239145ee818f015a042c30c92c9029d02d6054808d001608bc036888b018602ca056c6d725521c3a054c06d011a000c06d806500620174051c6d71d8a1c3c2b581030ab5027e2ba957301450236002800301e2017c091814e8103194c09e407b80ba002c1178164808f01b4002804707d20272019c33d26d6000c9848457271220a441888331056454c3fb87d910a6082c01080a90d3e027c2aa816b035a00ca03ac0030ab25854b124073800601ca036c06d03d6007a036c003015a1552030c05f00e5016632987c7244207c40f182990c16589a01ec8a9003d00ee2d1803b0d363aa442984b31f3900ee25b92be805f39c47b8816d1e59004604586071e9d003621381a90abd000e2a280810a86151c00680050a8a000c008802f03a6002c01e8563018601ea008c545005e18640a78545000600bc0068011000a021401d800b09ea057c095840701864082017c005001a1514008800b0a2204cc27a878d0a46086410b8117005e030c1469030805f1514006800b01c248f40a74011802200bc2a28543026500462a38011015a1514002800d00221eac017800b0006016401ec5450f560034005800301a60344065803d0676265ca37801c80b302d403080588023000c2a281d3001a0014017800b0256101c7e186c1002203342a1810700c3030c05a817505e601b2017c00500c2150c17d9459005e00f40f794ed225a1562017c0610a86516417d8511000610342a2800d005e002c2a381d302563f0c3598107018640842b194a32a3601b2030c0050a8602342a2800d0016000c03081170a46115c03a856300f705d40ae806c80c300342a2808d0016000c030815b0ac601d606980cb05e60342030c00d0a8a00f42a3808526620234005800308ae01ec06180750a46034c083815f025204e47e3814f00c2521c14186e71eea0d3c7dc8141265a081c7df408d8a8a0206008801e801b151400685430c3e04cc28880030a46151c2e98085011a074c8f48080811b15140068547010a148c2ec85d308c6150c30f81330a22000c01e9099010210d484440818c0214e4088931680973c2c7d7819f1ea1003630f800c801f053c345812f04f6033c025400d8a8a14842a181330a2200f4094813b001a000c00780f30baa0a3cb4a80412cae59d2007c28d001b151400f81ed0276151430f85430a2204cc2908117001a185409793d4801b151430f8011000604cc2888295003a18540a785a904aa04bc007800d20b23af4858809320c21ee2030c003222500f62a2801e801b0074046802d008e039c01e40038a8a000c092808100060eb4092861f0a860ebc30a812f0019000e00180610272007a030c003024a118c2914003824a151c0018543003e505c29180e90dd60fb43644003800604a400f4041828a40c2001c1250c3e1bac00180612c9a16cc10986512426066411394190a860b14020844f0a2204cc07b81459d32024c81b4061824a187c08b8543003a000c09280050dd6055c2888133266205442b180ed00da018415781990f720a6c80287a7097a4a3a092c0050a8a000c0058125022e05142a181570186158c0adc06d20be) (ReplayFast.packedGroup 6 0x1514006800b039a05ac0b19549004e0d3437286c90a9a08041f681c0803f002c2a6816b01de007c01a8082803f007c1428006803f00348b68f9102d6572c0e79027299203bca858e4d1f5e04040de91e92062007c9838fc6803f0de409f96b9087610f43ca90372152120429281528037002c311801a803b1544005401b800a05d400c8df70036115c445800d0016466c00d8457003237dc7048d2d02ea143c9df8be907ba36b4113801d014246fc18380f91c0a00ec30d8dfa803b0034005801b003205d46fb8e0924161544aed947d08ae34b428793bf17d2000c00e882b28124e246ff80291c090076006800b1532374469689e10f7e28fc0728cd28037002c70480191bee14442878dad0186530200ac54d0015003600583c5003600540068f5a8037002c00180150a4200342a8854d00361f7c856857d0691006e0058037001600340528551003a006c00f8623005628a45c0811d1599007e0058551003e188c514401f80160034052800300862e5c5ec8b8102de2b3200dc00b003a000c00680a50aa21534208801f26d2006a00fc00b003a186c00a8457001a15442a684110c4200ac05c8023023a2d3c5688ac7159201e4283401d8016005422b800d014a15442a68003003a1b94310852d0c4657cc015801f004201c4a99970c803f009400f81368057002c00180150c36526c29085511ea23d3c01f808b03b63922012cb552a662b92010c00b0c42000c00a861b2936148422b800d014a153420880230042009403c8b4e804b002c31080150a4200342a88003025a3f1c01f811d045e235a011c00b002a148400680a50aa21534001817500f2016c01f951d009622fa00ec00b0c42002c00e8043014a000c00a861b2936115c00685510046009405b8c7518ae017c0a495491f1d00960128cd916aa05bc6eb402585e6417c08e8afa8047002c00e86f9014a000c00a861b2936148422b800d0a9a10440108b4f00f240dc07d8fc7224a017c04b8ada8043063408e8f511e9e417c03c881f0089007e08e818c803b002c2a8800d0c360054290854d198247a40078363023e1be431082a9241609d414b912b0095005600a81810a45006e50e8b8b16ea2f0c0b78ac08033188400540158016153431185110016186c37f800d014a154400182d101d50036005855103de10c400586230a9a144400580150006003437f861b0df202940758f6d0909005600586f90dfe188c30d800d0aa21534001803f0a5a0064013802b01924ecc28c8158801b002c1eb92c50016188c00585d90c36000ca4d86f90dfe0f5c290934708ae02942a8854d03de00fc35695492c1e0034038801500420c9c13f84250036007400f8a91153e2a6c5438aa300f24ed200fc22f145228940448a2c803b28641178a4a8037002c38b88f714aa292c5288b291499005600580030aa20f5c2909347007e176437c80a501f6092caec400d8016000c2a883d70dfe14849a3803f2a9207bc356854d003a176430d949b0df2029400d80150c02003400f8e391c923a5c06f84c5004600bc07d823f0fbe044c0984023801603f437c86ff044e0084212827f1cde001c03b81c505da0de405381088043002c38b80c6803f002c290871703761e14006401d8d56144200dc00b0006396400d8f8d0126021c7c78f910c36580200dce59002b002c29080030c36526c008801b0c01004e30d800a801f188c005c01f0026002c30f806d0e3e003c01e800a8027002c343800f800a01b400780b30016187c007806d00aa019400180530016004c00e829b020a017c0714013801e01b42b180ed00ca153c04280d700160304001805300aa1b5c04e811500260dd4087814f0cce017c7cd869b10a621543da882d2162459cad785ef00c6046409f4013810a01b4001805300fa55240e9812b1db1003e00f800b001e004c14584570b6619444c680dd2662187c00a83e90042015c0164021a662002c30f80130b66003c32880dd131a0a2c22b80152c8a18540c7855b0ad60fa40018f870e0500560368003009e01740268051018241c4a36885502561fcca6b80b1029d004e00a81ab00da002c30f80130e3e1c1c00a81a70041004e00180150a9e5474042806d031e002c30f8013001e07c42ca81a703521564291953b095647a406a82ad066e0554b22805c8043176429140158006156c2af8665094624e2007c00b00461184a9d8117044e187c00782c5003a004c1ad80210f721ccc068806f002a030434d4021867a0a6c01080ab00a1003e14780030016008c230800f2a7606bc0128707261216642c9803101d500962ed800a801f002c30f855f01ea3e84147800b08c2185400740238006008c0cb82692a51008e00593312d2900861f4800b0006459c9658e450c3e1ecc188818f20f202b4085400b800a00840018025003e4c2422b814b0016158c093400b80920fa400580030176032c0838022804b0084005806d0006007c9848457004a1c7c099826f02960544752801c804b008400193092bb6482c00280252cee51f42ac84e70d025892014c65300e90086010806b00da00a402380050042002c06d822f0c32053c030815e8063427c2ac4029804218640108005006200a4024800b029e50248e288328063002c018804f0186008400f819d026a01ec44540318042007c0ce800b000600cc05d80c3026a))) (q (ReplayFast.packedGroup 4 0x3c00d8cef00f200d400f402b802a003c001801b007237aa014c0150013003c004402782d6149402f81491f1e00c42434017802e004c00e8aaa802f009c0098ce52782000c00b4027804e000c0174027804e00740154027804e00a201cc0790071009e00980268073144400f402782921494013805f10023e3a004c01d0a220d8c00f400781323e3c7839039038a037c4aa84c7050a1d1c0048006806f408404c90228047433c011400d801a0e6a01ac00d06cd00ce006840280630034a64402f801a014a016c00d040100ae0068a6680171bfc0054029801a3262013c00d1a7d0096006823c804700348f1401f801615440128523001600340098023206e153400180251ea2007c37c91e91d3200e4a6482012a160674015805f1526009c7d780ff02421d7c3b2877b0e8200a47c881bf0ee900a60068201282e542ca64801f000a00a2015c00d0402505c0ce950b29923d4401c8003000a007c54280271f5e03fc090875f0eca1da43a08c7b1f2200a60e6969f29de10cc80783dd0bae44c47e34027833a000c00f951d035239347c88f0b01b203f409087630ac61d2c04d40258016008430d8023a5ae4b042ac40218a420604075401f803e008430080030046427c29080408047002c2a6800d0042007c300816b0402069c2af40218016) (q (ReplayFast.packedGroup 2 0xc00e80190012001c002855b01220002004c007000a0314000400780060074aa48015001200740018017002600540188023090e0034010801f000600740188487005a06740128011001e00cc00d93b723d200dc003903280373d4c55387091d39003600e80150019005e00b8013002a00a40b5802b004e) (ReplayFast.packedGroup 0 0xb002a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39690 : (runProg 6 (evenMask 217) (s39690,get4 s39690 0) p39690).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H4_R1_H2_R1.H3 := by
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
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
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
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
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3951 := (m.poolC true [49] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4001 := (m.poolC true [11, 35] [2] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4005 := (m.poolC true [11, 37] [2] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4077 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4449 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4549 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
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
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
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
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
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
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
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
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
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
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  intro h28 h29 h30 h46 h64 h80 h84 h93 h100 h102 h106 h108 h109 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u45 := (R u109 Z2295 109)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u105 := (R u121 (R u109 (R u106 Z2115 106) 109) 121)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s39690 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3670,Z7659,(R u1 Z4 1)⟩,⟨(R u80 Z807 80),Z4734,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨Z1584,Z5310,Z1584,Z1584⟩,⟨Z2651,Z5847,Z2651,Z2651⟩⟩,⟨⟨(R u84 Z184 84),Z3883,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z1004 84),(R Z4857 u102 102),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R Z1813 u100 100),Z5415,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2854,Z6813,Z2854,Z2854⟩⟩,⟨⟨(R u1 Z398 1),Z4253,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1172 71),(R Z4979 u100 100),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2048,(R Z5596 u100 100),Z2048,Z2048⟩,⟨(R u126 Z3201 126),Z6985,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u80 Z583 80),(R Z4488 u100 100),(R u80 Z583 80),(R u80 Z583 80)⟩,⟨(R Z1365 u28 28),Z5205,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u109 Z2429 109),(R Z5698 u100 100),(R u109 Z2429 109),(R u109 Z2429 109)⟩,⟨Z3446,Z7229,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3760,(R Z7733 u28 28),(R u65 Z25 65)⟩,⟨(R u65 Z854 65),Z4777,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u80 Z1638 80),Z5346,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u116 (R u84 Z2707 84) 116),Z5864,(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩⟩,⟨⟨Z290,(R Z4002 u100 100),Z290,Z290⟩,⟨Z1050,Z4892,Z1050,Z1050⟩,⟨(R Z1897 u45 45),(R Z5449 u100 100),(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨(R u116 Z2905 116),Z6849,(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨(R Z462 u42 42),Z4292,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1212,(R Z4999 u100 100),Z1212,Z1212⟩,⟨(R u108 (R u106 Z2177 106) 108),(R Z5624 u127 127),(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨Z3317,(R Z7043 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u46 Z659 46),(R Z4531 u102 102),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨Z1392,Z5238,Z1392,Z1392⟩,⟨(R u57 Z2509 57),(R (R Z5724 u102 102) u127 127),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3524,Z7275,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3805,(R Z7762 u28 28),(R u1 Z41 1)⟩,⟨(R u84 Z892 84),Z4796,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u1 Z1668 1),(R Z5366 u102 102),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2761,Z6726,Z2761,Z2761⟩⟩,⟨⟨(R u71 Z321 71),Z4071,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z4926 u102 102),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1977,Z5477,Z1977,Z1977⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6885,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z496,Z4353,Z496,Z496⟩,⟨(R u57 (R u29 Z1248 29) 57),Z5027,(R u57 (R u29 Z1248 29) 57),(R u57 (R u29 Z1248 29) 57)⟩,⟨(R Z2241 u105 105),Z5647,(R Z2241 u105 105),(R Z2241 u105 105)⟩,⟨Z3355,Z7111,Z3355,Z3355⟩⟩,⟨⟨(R u7 Z719 7),Z4610,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u84 Z1435 84),(R (R Z5257 u100 100) u127 127),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u121 Z2551 121),(R Z5748 u102 102),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3575,Z7515,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3835,Z7826,(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z938 u20 20),Z4834,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u106 Z1746 106),Z5399,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2827,Z6759,Z2827,Z2827⟩⟩,⟨⟨(R u7 Z340 7),(R Z4119 u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1132 7),Z4947,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2018 71),Z5500,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z3046 121),(R Z6907 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z540,Z4451,Z540,Z540⟩,⟨Z1319,(R Z5050 u127 127),Z1319,Z1319⟩,⟨(R (R u109 (R Z2347 u105 105) 109) u125 125),(R Z5675 u100 100),(R (R u109 (R Z2347 u105 105) 109) u125 125),(R (R u109 (R Z2347 u105 105) 109) u125 125)⟩,⟨Z3413,Z7155,Z3413,Z3413⟩⟩,⟨⟨(R u80 Z787 80),(R Z4672 u127 127),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨Z1553,Z5293,Z1553,Z1553⟩,⟨Z2613,Z5809,Z2613,Z2613⟩,⟨Z3635,(R Z7590 u28 28),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3690,(R Z7688 u28 28),(R u1 Z12 1)⟩,⟨Z811,Z4744,Z811,Z811⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z5315 u100 100),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨Z2657,(R Z5851 u127 127),Z2657,Z2657⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3915,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u116 (R u84 Z1009 84) 116),Z4871,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1817,(R Z5432 u102 102),Z1817,Z1817⟩,⟨Z2864,(R Z6829 u28 28),Z2864,Z2864⟩⟩,⟨⟨(R u65 Z415 65),(R Z4266 u100 100),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1184,Z4985,Z1184,Z1184⟩,⟨Z2054,(R Z5602 u102 102),Z2054,Z2054⟩,⟨Z3231,(R Z6995 u28 28),Z3231,Z3231⟩⟩,⟨⟨(R u108 Z588 108),(R Z4498 u100 100),(R u108 Z588 108),(R u108 Z588 108)⟩,⟨Z1375,(R Z5210 u100 100),Z1375,Z1375⟩,⟨(R Z2452 u127 127),(R Z5702 u100 100),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3489,Z7243,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3775,(R Z7738 u28 28),(R u65 Z29 65)⟩,⟨Z871,Z4781,Z871,Z871⟩,⟨(R u80 Z1642 80),Z5350,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2735,Z5869,Z2735,Z2735⟩⟩,⟨⟨(R Z297 u102 102),(R Z4006 u102 102),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R Z1070 u93 93),Z4896,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u109 Z1914 109),(R (R Z5453 u100 100) u127 127),(R u109 Z1914 109),(R u109 Z1914 109)⟩,⟨(R u116 Z2911 116),Z6856,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R u106 Z473 106),Z4304,(R u106 Z473 106),(R u106 Z473 106)⟩,⟨(R u84 Z1220 84),(R Z5005 u102 102),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R Z2212 u44 44),Z5635,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3323,Z7083,Z3323,Z3323⟩⟩,⟨⟨(R u80 Z680 80),(R Z4540 u102 102),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1423,Z5243,Z1423,Z1423⟩,⟨(R u57 Z2518 57),(R Z5735 u102 102),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3534,Z7334,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3822,Z7781,(R u1 Z45 1)⟩,⟨(R u84 Z901 84),(R Z4801 u100 100),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u65 Z1689 65),(R Z5370 u102 102),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2769 u125 125),(R Z6738 u28 28),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4078 u102 102),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1108,Z4932,Z1108,Z1108⟩,⟨(R u7 Z1987 7),Z5488,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R u121 (R Z2964 u105 105) 121) u122 122) u125 125),Z6890,(R (R (R u121 (R Z2964 u105 105) 121) u122 122) u125 125),(R (R (R u121 (R Z2964 u105 105) 121) u122 122) u125 125)⟩⟩,⟨⟨Z503,Z4359,Z503,Z503⟩,⟨(R u121 Z1271 121),Z5038,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u108 Z2274 108),(R Z5651 u127 127),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3373,Z7121,Z3373,Z3373⟩⟩,⟨⟨(R u7 Z725 7),(R Z4619 u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u29 Z1461 29),(R Z5263 u102 102),(R u29 Z1461 29),(R u29 Z1461 29)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R Z5752 u102 102) u127 127),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3593,Z7532,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3859,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z943,(R (R Z4838 u100 100) u102 102),Z943,Z943⟩,⟨Z1767,Z5403,Z1767,Z1767⟩,⟨Z2832,Z6772,Z2832,Z2832⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z4206 u100 100),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R u7 Z1141 7),(R Z4951 u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2023 71),Z5504,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z3059 121),Z6923,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z545,Z4459,Z545,Z545⟩,⟨Z1331,Z5054,Z1331,Z1331⟩,⟨(R u46 (R (R Z2370 u42 42) u45 45) 46),(R (R Z5679 u100 100) u127 127),(R u46 (R (R Z2370 u42 42) u45 45) 46),(R u46 (R (R Z2370 u42 42) u45 45) 46)⟩,⟨Z3422,Z7176,Z3422,Z3422⟩⟩,⟨⟨(R u80 Z795 80),(R Z4692 u127 127),(R u80 Z795 80),(R u80 Z795 80)⟩,⟨(R u29 Z1557 29),(R Z5297 u127 127),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R Z2634 u52 52),Z5814,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3645,(R Z7596 u28 28),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3716,(R Z7696 u28 28),(R u1 Z16 1)⟩,⟨(R u1 Z825 1),Z4748,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1606,Z5321,Z1606,Z1606⟩,⟨(R u116 Z2693 116),Z5855,(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3947,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u116 (R u84 Z1014 84) 116),Z4883,(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z1831,Z5438,Z1831,Z1831⟩,⟨(R Z2875 u127 127),Z6834,(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4271 u102 102),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1197,Z4989,Z1197,Z1197⟩,⟨(R (R Z2077 u100 100) u102 102),(R Z5606 u102 102),(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨(R (R Z3235 u61 61) u64 64),Z7003,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R Z621 u45 45),(R (R Z4510 u100 100) u127 127),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨Z1381,Z5216,Z1381,Z1381⟩,⟨(R u108 Z2485 108),(R (R Z5706 u100 100) u127 127),(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3500,(R Z7252 u28 28),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3782,(R Z7743 u28 28),(R u65 Z33 65)⟩,⟨Z883,Z4786,Z883,Z883⟩,⟨(R u80 Z1649 80),(R Z5356 u100 100),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6713,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z308 7),Z4023,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1075 u93 93),(R Z4900 u127 127),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨Z1928,(R Z5459 u102 102),Z1928,Z1928⟩,⟨(R u116 Z2922 116),Z6862,(R u116 Z2922 116),(R u116 Z2922 116)⟩⟩,⟨⟨Z480,(R Z4311 u127 127),Z480,Z480⟩,⟨(R u84 Z1225 84),(R Z5009 u102 102),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u108 Z2221 108),Z5639,(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨Z3333,Z7088,Z3333,Z3333⟩⟩,⟨⟨Z686,(R Z4547 u102 102),Z686,Z686⟩,⟨Z1427,(R (R Z5247 u100 100) u102 102),Z1427,Z1427⟩,⟨(R u121 Z2535 121),(R Z5739 u102 102),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3550,Z7364,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3826,Z7798,(R u65 Z65 65)⟩,⟨(R u84 Z905 84),Z4810,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u65 Z1701 65),Z5384,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u126 Z2803 126),Z6743,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u71 Z330 71),Z4095,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1121,(R Z4936 u127 127),Z1121,Z1121⟩,⟨(R u7 Z1995 7),Z5492,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3021 57),Z6894,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z517,(R Z4427 u102 102),Z517,Z517⟩,⟨Z1288,Z5042,Z1288,Z1288⟩,⟨(R u108 (R u106 Z2284 106) 108),(R (R Z5657 u100 100) u102 102),(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨Z3380,(R Z7132 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),Z4655,(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R (R (R u29 Z1472 29) u30 30) u61 61),(R (R Z5267 u102 102) u127 127),(R (R (R u29 Z1472 29) u30 30) u61 61),(R (R (R u29 Z1472 29) u30 30) u61 61)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z5801 u127 127),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3614,Z7547,Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z141,Z3863,Z141,Z141⟩,⟨(R u84 Z950 84),(R Z4846 u100 100),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1779,(R Z5407 u127 127),Z1779,Z1779⟩,⟨Z2837,(R Z6796 u28 28),Z2837,Z2837⟩⟩,⟨⟨(R u71 Z366 71),Z4226,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1149 7),Z4957,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2033,(R Z5508 u127 127),Z2033,Z2033⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),Z6962,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R (R (R Z571 u16 16) u28 28) u44 44),(R Z4467 u127 127),(R (R (R Z571 u16 16) u28 28) u44 44),(R (R (R Z571 u16 16) u28 28) u44 44)⟩,⟨(R Z1339 u122 122),Z5195,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2409,(R Z5690 u100 100),Z2409,Z2409⟩,⟨Z3428,(R Z7205 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u80 Z799 80),(R Z4707 u127 127),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨Z1563,(R Z5302 u127 127),Z1563,Z1563⟩,⟨(R u116 Z2640 116),Z5839,(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3653,Z7607,Z3653,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3754,Z7707,(R u65 Z20 65)⟩,⟨(R u65 Z847 65),Z4769,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1633,(R Z5340 u100 100),Z1633,Z1633⟩,⟨(R u116 (R u84 Z2699 84) 116),(R Z5859 u127 127),(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩⟩,⟨⟨Z268,Z3986,Z268,Z268⟩,⟨Z1023,(R Z4888 u127 127),Z1023,Z1023⟩,⟨(R (R Z1844 u44 44) u52 52),(R Z5442 u127 127),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨Z2888,(R Z6843 u28 28),Z2888,Z2888⟩⟩,⟨⟨Z443,Z4286,Z443,Z443⟩,⟨(R Z1205 u20 20),(R Z4995 u100 100),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R Z2081 u100 100),Z5620,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u126 Z3304 126),Z7017,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u109 Z638 109),(R Z4519 u102 102),(R u109 Z638 109),(R u109 Z638 109)⟩,⟨Z1388,Z5220,Z1388,Z1388⟩,⟨(R u108 Z2497 108),(R Z5720 u102 102),(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3506,Z7259,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3787,(R Z7751 u28 28),(R u1 Z37 1)⟩,⟨(R Z887 u20 20),Z4792,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1654,(R Z5360 u100 100),Z1654,Z1654⟩,⟨Z2749,(R Z6721 u28 28),Z2749,Z2749⟩⟩,⟨⟨(R u7 Z317 7),Z4042,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1082,Z4921,Z1082,Z1082⟩,⟨Z1937,(R (R Z5463 u102 102) u127 127),Z1937,Z1937⟩,⟨(R u57 Z2941 57),Z6868,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u106 Z484 106),Z4342,(R u106 Z484 106),(R u106 Z484 106)⟩,⟨Z1235,Z5023,Z1235,Z1235⟩,⟨(R u108 Z2225 108),Z5643,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3341,Z7100,Z3341,Z3341⟩⟩,⟨⟨Z695,(R (R Z4551 u102 102) u127 127),Z695,Z695⟩,⟨(R u84 Z1431 84),(R Z5253 u100 100),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u121 Z2544 121),(R Z5743 u102 102),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3568,Z7496,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3830,Z7811,(R u65 Z69 65)⟩,⟨Z910,(R Z4827 u102 102),Z910,Z910⟩,⟨Z1715,Z5388,Z1715,Z1715⟩,⟨(R u126 Z2816 126),(R Z6754 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z334,Z4103,Z334,Z334⟩,⟨Z1126,(R Z4941 u102 102),Z1126,Z1126⟩,⟨(R u71 Z2010 71),Z5496,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z3031 57),Z6900,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z525,Z4443,Z525,Z525⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5046 u127 127),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125),(R (R Z5661 u100 100) u102 102),(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125),(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125)⟩,⟨Z3386,Z7140,Z3386,Z3386⟩⟩,⟨⟨(R u71 Z748 71),Z4666,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u126 Z1544 126),Z5282,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u116 Z2598 116),Z5805,(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3619,Z7579,Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z163,Z3875,Z163,Z163⟩,⟨(R u84 Z998 84),(R Z4853 u102 102),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1790,(R Z5411 u127 127),Z1790,Z1790⟩,⟨Z2849,Z6807,Z2849,Z2849⟩⟩,⟨⟨(R u71 Z370 71),Z4246,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1165 71),Z4962,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2042,(R Z5592 u100 100),Z2042,Z2042⟩,⟨(R u116 (R u108 Z3105 108) 116),Z6975,(R u116 (R u108 Z3105 108) 116),(R u116 (R u108 Z3105 108) 116)⟩⟩,⟨⟨(R u80 Z578 80),(R Z4477 u100 100),(R u80 Z578 80),(R u80 Z578 80)⟩,⟨Z1358,Z5201,Z1358,Z1358⟩,⟨(R Z2425 u45 45),(R Z5694 u100 100),(R Z2425 u45 45),(R Z2425 u45 45)⟩,⟨Z3437,Z7218,Z3437,Z3437⟩⟩,⟨⟨(R u80 Z803 80),(R Z4727 u127 127),(R u80 Z803 80),(R u80 Z803 80)⟩,⟨(R u29 Z1568 29),(R Z5306 u127 127),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u116 Z2645 116),Z5843,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3661,Z7636,Z3661,Z3661⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3671,Z7660,(R u1 Z5 1)⟩,⟨(R u80 Z808 80),Z4735,(R u80 Z808 80),(R u80 Z808 80)⟩,⟨Z1585,(R Z5311 u127 127),Z1585,Z1585⟩,⟨Z2652,Z5848,Z2652,Z2652⟩⟩,⟨⟨(R Z189 u100 100),Z3884,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R (R Z4858 u102 102) u127 127),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R Z1814 u100 100),(R Z5416 u127 127),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2855,Z6818,Z2855,Z2855⟩⟩,⟨⟨(R u1 Z401 1),Z4255,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u71 Z1174 71),(R Z4980 u102 102),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2049,(R (R Z5597 u100 100) u127 127),Z2049,Z2049⟩,⟨(R u126 Z3203 126),(R Z6992 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u80 Z584 80),(R Z4490 u100 100),(R u80 Z584 80),(R u80 Z584 80)⟩,⟨Z1368,Z5206,Z1368,Z1368⟩,⟨(R u109 Z2431 109),(R Z5699 u100 100),(R u109 Z2431 109),(R u109 Z2431 109)⟩,⟨Z3447,Z7233,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3761,(R Z7734 u28 28),(R u65 Z26 65)⟩,⟨(R u65 Z856 65),Z4778,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1639,Z5347,Z1639,Z1639⟩,⟨(R u116 (R u84 Z2710 84) 116),Z5866,(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩⟩,⟨⟨Z294,(R Z4003 u100 100),Z294,Z294⟩,⟨Z1053,(R Z4893 u127 127),Z1053,Z1053⟩,⟨(R u109 Z1908 109),(R Z5450 u100 100),(R u109 Z1908 109),(R u109 Z1908 109)⟩,⟨Z2908,Z6851,Z2908,Z2908⟩⟩,⟨⟨(R Z465 u42 42),Z4297,(R Z465 u42 42),(R Z465 u42 42)⟩,⟨(R u84 Z1213 84),(R Z5000 u100 100),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R (R (R u106 (R Z2187 u105 105) 106) u110 110) u122 122),Z5632,(R (R (R u106 (R Z2187 u105 105) 106) u110 110) u122 122),(R (R (R u106 (R Z2187 u105 105) 106) u110 110) u122 122)⟩,⟨Z3318,Z7046,Z3318,Z3318⟩⟩,⟨⟨(R u46 Z661 46),(R Z4532 u102 102),(R u46 Z661 46),(R u46 Z661 46)⟩,⟨Z1393,Z5240,Z1393,Z1393⟩,⟨(R u57 Z2512 57),(R Z5732 u102 102),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3528,Z7320,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3806,Z7769,(R u1 Z42 1)⟩,⟨(R u84 Z894 84),Z4797,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u1 Z1672 1),(R Z5367 u102 102),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2764,Z6731,Z2764,Z2764⟩⟩,⟨⟨(R u71 Z322 71),(R Z4074 u100 100),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1103,Z4928,Z1103,Z1103⟩,⟨(R u7 Z1981 7),Z5478,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2955 121),Z6887,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z497,Z4355,Z497,Z497⟩,⟨(R u57 (R u29 Z1254 29) 57),(R Z5028 u127 127),(R u57 (R u29 Z1254 29) 57),(R u57 (R u29 Z1254 29) 57)⟩,⟨(R u108 (R u106 Z2269 106) 108),Z5648,(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨Z3357,Z7113,Z3357,Z3357⟩⟩,⟨⟨(R u7 Z720 7),Z4613,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u84 Z1437 84),(R Z5259 u102 102),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2556,(R (R Z5749 u102 102) u127 127),Z2556,Z2556⟩,⟨Z3579,(R Z7522 u28 28),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3837,Z7834,(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z940 u20 20),Z4835,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u106 Z1758 106),Z5400,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2828,Z6761,Z2828,Z2828⟩⟩,⟨⟨(R u7 Z341 7),Z4190,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1135 7),Z4948,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2019 71),Z5501,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z3047 121),Z6910,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z541,Z4453,Z541,Z541⟩,⟨Z1320,Z5051,Z1320,Z1320⟩,⟨(R u62 (R u46 Z2362 46) 62),(R Z5676 u100 100),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3415,Z7158,Z3415,Z3415⟩⟩,⟨⟨(R u80 Z788 80),Z4679,(R u80 Z788 80),(R u80 Z788 80)⟩,⟨(R u29 Z1554 29),Z5294,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2629,(R Z5810 u127 127),Z2629,Z2629⟩,⟨Z3641,(R Z7591 u28 28),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3691,(R Z7689 u28 28),(R u1 Z13 1)⟩,⟨(R u1 Z814 1),Z4745,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z5316 u102 102),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2658,(R Z5852 u127 127),Z2658,Z2658⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z3927 u100 100),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1010 84),Z4872,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1819,Z5434,Z1819,Z1819⟩,⟨(R Z2872 u127 127),Z6830,(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4267 u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1186,Z4986,Z1186,Z1186⟩,⟨Z2055,(R Z5603 u102 102),Z2055,Z2055⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z6996 u28 28),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u108 (R u80 Z590 80) 108),(R Z4502 u100 100),(R u108 (R u80 Z590 80) 108),(R u108 (R u80 Z590 80) 108)⟩,⟨Z1377,(R Z5211 u102 102),Z1377,Z1377⟩,⟨Z2454,(R Z5703 u100 100),Z2454,Z2454⟩,⟨Z3491,(R Z7248 u28 28),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3776,(R Z7740 u28 28),(R u65 Z30 65)⟩,⟨Z873,Z4782,Z873,Z873⟩,⟨Z1643,(R Z5351 u127 127),Z1643,Z1643⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z5870 u127 127),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R Z298 u102 102),(R Z4007 u102 102),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1072,(R Z4897 u127 127),Z1072,Z1072⟩,⟨(R Z1920 u102 102),(R Z5455 u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u116 Z2916 116),Z6857,(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨(R u106 Z476 106),Z4306,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R u84 Z1221 84),(R Z5006 u102 102),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R Z2213 u44 44),Z5636,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3325,Z7084,Z3325,Z3325⟩⟩,⟨⟨(R u80 Z681 80),(R Z4542 u102 102),(R u80 Z681 80),(R u80 Z681 80)⟩,⟨Z1424,Z5244,Z1424,Z1424⟩,⟨(R u57 Z2521 57),(R Z5736 u102 102),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3545,Z7338,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3823,Z7782,(R u65 Z62 65)⟩,⟨(R u84 Z902 84),Z4807,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u65 Z1692 65),(R Z5371 u102 102),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2770 u125 125),Z6739,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4079 u102 102),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1112,Z4933,Z1112,Z1112⟩,⟨(R u7 Z1990 7),Z5489,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3018,(R Z6891 u28 28),Z3018,Z3018⟩⟩,⟨⟨Z509,(R Z4367 u127 127),Z509,Z509⟩,⟨(R u121 Z1276 121),Z5039,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 Z2278 108),(R Z5652 u127 127),(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨Z3375,Z7123,Z3375,Z3375⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),Z4650,(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R (R (R u29 Z1469 29) u30 30) u61 61),(R Z5264 u102 102),(R (R (R u29 Z1469 29) u30 30) u61 61),(R (R (R u29 Z1469 29) u30 30) u61 61)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z5796,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3594,Z7538,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3860,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z945 84),(R Z4842 u100 100),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1768,Z5404,Z1768,Z1768⟩,⟨Z2833,Z6793,Z2833,Z2833⟩⟩,⟨⟨(R u71 Z363 71),(R Z4208 u100 100),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1143 7),Z4953,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2024,(R Z5505 u127 127),Z2024,Z2024⟩,⟨(R u121 Z3060 121),Z6952,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z546,Z4463,Z546,Z546⟩,⟨(R Z1336 u122 122),(R Z5055 u127 127),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z2401,(R Z5687 u100 100),Z2401,Z2401⟩,⟨Z3424,Z7181,Z3424,Z3424⟩⟩,⟨⟨(R u80 Z796 80),Z4698,(R u80 Z796 80),(R u80 Z796 80)⟩,⟨Z1558,Z5299,Z1558,Z1558⟩,⟨(R Z2635 u52 52),(R Z5815 u127 127),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3647,Z7598,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3742,Z7698,(R u1 Z17 1)⟩,⟨(R u1 Z827 1),Z4749,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5324,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2694 116),(R Z5856 u127 127),(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3951,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u116 (R u84 Z1015 84) 116),Z4884,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R (R Z1839 u44 44) u52 52),Z5439,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R Z2876 u127 127),(R Z6839 u28 28),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4272 u102 102),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1198,(R Z4990 u127 127),Z1198,Z1198⟩,⟨(R (R Z2078 u100 100) u102 102),(R (R Z5607 u102 102) u127 127),(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R u126 Z3301 126),Z7008,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z626,(R (R Z4511 u100 100) u127 127),Z626,Z626⟩,⟨Z1384,Z5217,Z1384,Z1384⟩,⟨(R u108 Z2486 108),(R (R Z5707 u100 100) u127 127),(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3501,(R Z7254 u28 28),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3783,(R Z7745 u28 28),(R u65 Z34 65)⟩,⟨Z884,(R Z4787 u100 100),Z884,Z884⟩,⟨Z1650,(R Z5357 u100 100),Z1650,Z1650⟩,⟨(R Z2745 u61 61),Z6717,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u7 Z309 7),Z4030,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1076,Z4901,Z1076,Z1076⟩,⟨(R u46 Z1929 46),(R Z5460 u102 102),(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨(R u116 Z2923 116),Z6863,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨(R u106 Z481 106),Z4319,(R u106 Z481 106),(R u106 Z481 106)⟩,⟨(R u84 Z1226 84),(R Z5010 u102 102),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u108 Z2222 108),Z5640,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3335,Z7090,Z3335,Z3335⟩⟩,⟨⟨(R u80 Z689 80),(R Z4548 u102 102),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R u84 Z1428 84),(R Z5249 u100 100),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u121 Z2538 121),(R Z5740 u102 102),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3563,Z7365,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3827,Z7800,(R u65 Z66 65)⟩,⟨(R u84 Z906 84),Z4811,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u65 Z1704 65),Z5385,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 Z2807 126),Z6745,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 Z331 71),Z4096,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1123,Z4937,Z1123,Z1123⟩,⟨(R u7 Z1996 7),(R Z5493 u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3022 57),Z6895,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z519,(R Z4428 u102 102),Z519,Z519⟩,⟨Z1296,Z5043,Z1296,Z1296⟩,⟨(R u108 Z2287 108),(R (R Z5658 u100 100) u102 102),(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3382,(R Z7134 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u71 Z742 71),Z4659,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u126 Z1539 126),Z5279,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u116 Z2589 116),Z5802,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3615,Z7551,Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z156,Z3864,Z156,Z156⟩,⟨(R u84 Z952 84),(R Z4847 u100 100),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1787,Z5408,Z1787,Z1787⟩,⟨Z2838,Z6797,Z2838,Z2838⟩⟩,⟨⟨(R u71 Z367 71),Z4227,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1158 71),Z4959,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2035,(R (R Z5587 u100 100) u102 102),Z2035,Z2035⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z6968,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R (R (R Z572 u16 16) u28 28) u44 44),(R (R Z4470 u100 100) u102 102),(R (R (R Z572 u16 16) u28 28) u44 44),(R (R (R Z572 u16 16) u28 28) u44 44)⟩,⟨(R Z1340 u122 122),(R Z5196 u100 100),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨Z2411,(R Z5691 u100 100),Z2411,Z2411⟩,⟨Z3430,Z7208,Z3430,Z3430⟩⟩,⟨⟨(R u80 Z800 80),Z4716,(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R u29 Z1564 29),Z5303,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u116 Z2642 116),Z5840,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3654,Z7613,Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3756,Z7713,(R u65 Z21 65)⟩,⟨(R u65 Z849 65),(R Z4772 u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1634,(R Z5341 u102 102),Z1634,Z1634⟩,⟨(R u116 (R u84 Z2701 84) 116),Z5860,(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩⟩,⟨⟨Z269,Z3990,Z269,Z269⟩,⟨(R u29 Z1032 29),Z4889,(R u29 Z1032 29),(R u29 Z1032 29)⟩,⟨Z1871,(R (R Z5443 u100 100) u102 102),Z1871,Z1871⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z6845 u28 28),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z446,Z4287,Z446,Z446⟩,⟨(R Z1207 u20 20),(R Z4996 u100 100),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R (R Z2082 u100 100) u102 102),Z5621,(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨(R u126 Z3305 126),Z7019,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R Z646 u93 93),(R Z4525 u102 102),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1389,(R Z5221 u127 127),Z1389,Z1389⟩,⟨(R u108 (R u80 Z2498 80) 108),(R Z5721 u102 102),(R u108 (R u80 Z2498 80) 108),(R u108 (R u80 Z2498 80) 108)⟩,⟨Z3517,Z7265,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3789,(R Z7753 u28 28),(R u1 Z38 1)⟩,⟨(R Z888 u20 20),Z4793,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1659,(R Z5361 u100 100),Z1659,Z1659⟩,⟨Z2755,Z6722,Z2755,Z2755⟩⟩,⟨⟨(R u71 Z318 71),Z4044,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1088,Z4922,Z1088,Z1088⟩,⟨(R u46 Z1939 46),Z5474,(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u57 Z2945 57),Z6875,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u106 Z485 106),Z4343,(R u106 Z485 106),(R u106 Z485 106)⟩,⟨(R u57 Z1239 57),Z5024,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2232,Z5644,Z2232,Z2232⟩,⟨Z3351,Z7102,Z3351,Z3351⟩⟩,⟨⟨(R Z703 u110 110),Z4594,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1432,(R Z5254 u100 100),Z1432,Z1432⟩,⟨(R u121 Z2547 121),(R Z5745 u102 102),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3570,(R Z7502 u28 28),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3831,Z7818,(R u65 Z70 65)⟩,⟨Z915,Z4831,Z915,Z915⟩,⟨Z1724,(R Z5389 u127 127),Z1724,Z1724⟩,⟨(R Z2821 u102 102),Z6755,(R Z2821 u102 102),(R Z2821 u102 102)⟩⟩,⟨⟨(R u7 Z335 7),Z4107,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1127,Z4943,Z1127,Z1127⟩,⟨(R u71 Z2012 71),Z5497,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3032 57),Z6903,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z529,Z4444,Z529,Z529⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5047,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125),(R (R (R Z5662 u100 100) u102 102) u127 127),(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125),(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125)⟩,⟨Z3388,Z7145,Z3388,Z3388⟩⟩,⟨⟨(R u71 Z749 71),Z4667,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u126 Z1545 126),Z5283,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u116 Z2599 116),(R Z5806 u127 127),(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3620,Z7581,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3880,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R Z4854 u102 102),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1791,Z5412,Z1791,Z1791⟩,⟨Z2850,(R Z6808 u28 28),Z2850,Z2850⟩⟩,⟨⟨Z387,Z4248,Z387,Z387⟩,⟨(R u71 Z1167 71),Z4963,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2043,(R Z5593 u100 100),Z2043,Z2043⟩,⟨(R u116 (R u108 Z3114 108) 116),Z6979,(R u116 (R u108 Z3114 108) 116),(R u116 (R u108 Z3114 108) 116)⟩⟩,⟨⟨(R u108 (R u80 Z579 80) 108),(R Z4478 u100 100),(R u108 (R u80 Z579 80) 108),(R u108 (R u80 Z579 80) 108)⟩,⟨Z1361,Z5202,Z1361,Z1361⟩,⟨Z2426,(R Z5695 u100 100),Z2426,Z2426⟩,⟨Z3441,Z7220,Z3441,Z3441⟩⟩,⟨⟨(R u80 Z804 80),(R Z4730 u127 127),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R u29 Z1569 29),Z5307,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u116 Z2646 116),Z5844,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3663,(R Z7645 u28 28),Z3663,Z3663⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3672,Z7662,(R u1 Z6 1)⟩,⟨(R u80 Z809 80),(R Z4739 u100 100),(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R Z1600 u93 93),(R Z5312 u127 127),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2655,(R Z5849 u127 127),Z2655,Z2655⟩⟩,⟨⟨Z194,Z3886,Z194,Z194⟩,⟨(R u116 (R u84 Z1006 84) 116),Z4869,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R Z1815 u100 100),(R Z5417 u127 127),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2858,Z6821,Z2858,Z2858⟩⟩,⟨⟨(R u1 Z402 1),Z4263,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u71 Z1175 71),Z4982,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2052,(R Z5599 u102 102),Z2052,Z2052⟩,⟨(R u126 Z3208 126),(R Z6993 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u108 (R u80 Z585 80) 108),(R Z4492 u100 100),(R u108 (R u80 Z585 80) 108),(R u108 (R u80 Z585 80) 108)⟩,⟨Z1372,(R Z5207 u127 127),Z1372,Z1372⟩,⟨(R u109 Z2438 109),(R Z5700 u100 100),(R u109 Z2438 109),(R u109 Z2438 109)⟩,⟨Z3449,(R Z7238 u28 28),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3762,(R Z7735 u28 28),(R u65 Z27 65)⟩,⟨Z859,Z4779,Z859,Z859⟩,⟨(R u80 Z1640 80),Z5348,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u116 (R Z2713 u100 100) 116),(R Z5867 u127 127),(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4004 u100 100),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1056,Z4894,Z1056,Z1056⟩,⟨Z1909,(R Z5451 u100 100),Z1909,Z1909⟩,⟨(R u116 Z2909 116),Z6853,(R u116 Z2909 116),(R u116 Z2909 116)⟩⟩,⟨⟨(R u106 Z470 106),Z4299,(R u106 Z470 106),(R u106 Z470 106)⟩,⟨(R u84 Z1215 84),(R (R Z5001 u100 100) u127 127),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2189,Z5633,Z2189,Z2189⟩,⟨Z3319,Z7048,Z3319,Z3319⟩⟩,⟨⟨(R u46 Z670 46),(R Z4535 u102 102),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨Z1421,Z5241,Z1421,Z1421⟩,⟨(R u57 Z2515 57),(R Z5733 u102 102),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3530,(R Z7322 u28 28),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3809,Z7771,(R u1 Z43 1)⟩,⟨Z897,(R Z4798 u127 127),Z897,Z897⟩,⟨(R u1 Z1674 1),(R Z5368 u102 102),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2766 u125 125),Z6735,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4075 u100 100),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1105,Z4930,Z1105,Z1105⟩,⟨(R u7 Z1984 7),Z5479,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2957 121),Z6888,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z499,Z4356,Z499,Z499⟩,⟨(R u121 Z1265 121),Z5036,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u108 (R u106 Z2271 106) 108),(R Z5649 u127 127),(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨Z3359,(R Z7118 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u7 Z722 7),Z4614,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u84 Z1438 84),(R Z5261 u102 102),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2560,(R Z5750 u102 102),Z2560,Z2560⟩,⟨Z3589,(R Z7524 u28 28),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3854,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z941 u20 20),Z4836,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R (R Z1761 u100 100) u102 102),Z5401,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨Z2829,(R Z6769 u28 28),Z2829,Z2829⟩⟩,⟨⟨(R u7 Z344 7),Z4191,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1137 7),Z4949,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2021 71),(R Z5502 u127 127),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z3048 121),Z6912,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z543,Z4455,Z543,Z543⟩,⟨Z1322,Z5052,Z1322,Z1322⟩,⟨(R u62 (R u46 Z2364 46) 62),(R Z5677 u100 100),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3417,Z7164,Z3417,Z3417⟩⟩,⟨⟨(R u80 Z790 80),Z4686,(R u80 Z790 80),(R u80 Z790 80)⟩,⟨(R u29 Z1555 29),Z5295,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2632,Z5811,Z2632,Z2632⟩,⟨Z3642,(R Z7592 u28 28),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3694,(R Z7690 u28 28),(R u1 Z14 1)⟩,⟨(R u1 Z817 1),Z4746,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1604 u127 127),Z5318,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2659,Z5853,Z2659,Z2659⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z3931 u102 102),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u116 (R u84 Z1011 84) 116),Z4873,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1822,Z5436,Z1822,Z1822⟩,⟨(R Z2873 u127 127),Z6831,(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4268 u100 100),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1191,Z4987,Z1191,Z1191⟩,⟨Z2064,(R Z5604 u102 102),Z2064,Z2064⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7000 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u108 (R u80 Z591 80) 108),(R Z4506 u100 100),(R u108 (R u80 Z591 80) 108),(R u108 (R u80 Z591 80) 108)⟩,⟨Z1378,Z5213,Z1378,Z1378⟩,⟨(R u46 Z2456 46),(R (R Z5704 u100 100) u127 127),(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3495,(R Z7249 u28 28),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3778,(R Z7741 u28 28),(R u65 Z31 65)⟩,⟨Z881,(R Z4783 u127 127),Z881,Z881⟩,⟨(R u80 Z1644 80),(R (R Z5352 u100 100) u102 102),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z5871 u127 127),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z304 7),Z4014,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1073 u93 93),Z4898,(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨Z1925,(R Z5457 u102 102),Z1925,Z1925⟩,⟨(R u116 Z2917 116),Z6858,(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨Z478,Z4307,Z478,Z478⟩,⟨Z1222,(R Z5007 u102 102),Z1222,Z1222⟩,⟨(R Z2214 u44 44),(R Z5637 u127 127),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3326,(R Z7085 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z683,(R Z4543 u102 102),Z683,Z683⟩,⟨(R u84 Z1425 84),Z5245,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u57 Z2522 57),(R (R Z5737 u102 102) u127 127),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3546,(R Z7356 u28 28),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3824,Z7790,(R u65 Z63 65)⟩,⟨(R u84 Z903 84),Z4808,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u65 Z1695 65),(R (R Z5372 u102 102) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2771 u125 125),Z6740,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z328 71),Z4086,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1118,Z4934,Z1118,Z1118⟩,⟨(R u7 Z1992 7),Z5490,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3019 57),Z6892,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z514,(R Z4422 u100 100),Z514,Z514⟩,⟨(R u121 Z1277 121),Z5040,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 (R u106 Z2280 106) 108),(R (R Z5654 u100 100) u102 102),(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨Z3376,(R Z7128 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z4651,(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R (R (R u29 Z1470 29) u30 30) u61 61),(R Z5265 u102 102),(R (R (R u29 Z1470 29) u30 30) u61 61),(R (R (R u29 Z1470 29) u30 30) u61 61)⟩,⟨(R (R Z2584 u52 52) u58 58),Z5797,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3596,Z7539,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3861,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z947 84),(R Z4844 u100 100),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1770,Z5405,Z1770,Z1770⟩,⟨Z2834,Z6794,Z2834,Z2834⟩⟩,⟨⟨(R u71 Z364 71),(R Z4210 u102 102),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1146 7),(R Z4954 u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2030,Z5506,Z2030,Z2030⟩,⟨(R Z3069 u127 127),Z6959,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z548,Z4464,Z548,Z548⟩,⟨(R Z1337 u122 122),(R Z5056 u127 127),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨Z2407,(R Z5688 u100 100),Z2407,Z2407⟩,⟨Z3425,Z7203,Z3425,Z3425⟩⟩,⟨⟨(R u80 Z797 80),Z4702,(R u80 Z797 80),(R u80 Z797 80)⟩,⟨Z1559,Z5300,Z1559,Z1559⟩,⟨(R Z2637 u52 52),(R Z5816 u127 127),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3649,Z7604,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3750,Z7704,(R u1 Z18 1)⟩,⟨(R u65 Z843 65),(R Z4750 u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),Z5325,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u116 (R u84 Z2696 84) 116),Z5857,(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3955,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u116 (R u84 Z1016 84) 116),Z4886,(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R (R Z1842 u44 44) u52 52),Z5440,(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨(R Z2877 u127 127),(R Z6840 u28 28),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R Z436 u105 105),Z4278,(R Z436 u105 105),(R Z436 u105 105)⟩,⟨Z1202,(R (R Z4991 u100 100) u102 102),Z1202,Z1202⟩,⟨(R (R Z2079 u100 100) u102 102),Z5618,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R u126 Z3302 126),Z7009,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u109 Z629 109),(R (R Z4512 u100 100) u127 127),(R u109 Z629 109),(R u109 Z629 109)⟩,⟨Z1385,Z5218,Z1385,Z1385⟩,⟨(R u108 (R u80 Z2487 80) 108),(R Z5718 u102 102),(R u108 (R u80 Z2487 80) 108),(R u108 (R u80 Z2487 80) 108)⟩,⟨Z3503,Z7257,Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z35,Z3784,(R Z7747 u28 28),Z35⟩,⟨(R Z885 u20 20),(R Z4788 u102 102),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u80 Z1651 80),(R Z5358 u100 100),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨Z2746,Z6719,Z2746,Z2746⟩⟩,⟨⟨(R u7 Z314 7),Z4034,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1077,(R Z4902 u127 127),Z1077,Z1077⟩,⟨Z1931,(R Z5461 u102 102),Z1931,Z1931⟩,⟨Z2928,Z6864,Z2928,Z2928⟩⟩,⟨⟨(R u106 Z482 106),(R Z4322 u100 100),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R u84 Z1227 84),(R (R Z5011 u102 102) u127 127),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u108 Z2223 108),Z5641,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3337,(R Z7097 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R u80 Z690 80),(R (R Z4549 u102 102) u127 127),(R u80 Z690 80),(R u80 Z690 80)⟩,⟨(R u84 Z1429 84),(R Z5251 u100 100),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u121 Z2541 121),(R Z5741 u102 102),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3564,Z7370,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3828,Z7802,(R u65 Z67 65)⟩,⟨Z908,(R Z4812 u127 127),Z908,Z908⟩,⟨(R Z1706 u105 105),Z5386,(R Z1706 u105 105),(R Z1706 u105 105)⟩,⟨(R u126 Z2809 126),Z6747,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 Z332 71),Z4099,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1124,Z4939,Z1124,Z1124⟩,⟨(R u7 Z1997 7),Z5494,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3029 57),Z6896,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z522,Z4434,Z522,Z522⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5044,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u108 (R Z2293 u100 100) 108),(R (R Z5659 u100 100) u102 102),(R u108 (R Z2293 u100 100) 108),(R u108 (R Z2293 u100 100) 108)⟩,⟨Z3384,(R Z7136 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u71 Z745 71),Z4662,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u126 Z1541 126),Z5280,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u116 Z2590 116),Z5803,(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3616,(R Z7568 u28 28),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z159,Z3866,Z159,Z159⟩,⟨Z969,(R (R Z4848 u100 100) u127 127),Z969,Z969⟩,⟨Z1788,Z5409,Z1788,Z1788⟩,⟨Z2839,Z6798,Z2839,Z2839⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z4230,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R u71 Z1161 71),Z4960,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2036,(R Z5589 u100 100),Z2036,Z2036⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z6972 u28 28),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u80 Z573 80),(R (R Z4471 u100 100) u102 102),(R u80 Z573 80),(R u80 Z573 80)⟩,⟨Z1341,(R Z5197 u102 102),Z1341,Z1341⟩,⟨Z2420,(R (R Z5692 u100 100) u127 127),Z2420,Z2420⟩,⟨Z3433,Z7210,Z3433,Z3433⟩⟩,⟨⟨(R u80 Z801 80),(R Z4719 u127 127),(R u80 Z801 80),(R u80 Z801 80)⟩,⟨(R u29 Z1565 29),Z5304,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u116 Z2643 116),Z5841,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3656,Z7615,Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3757,Z7715,(R u65 Z22 65)⟩,⟨(R u65 Z851 65),(R Z4773 u102 102),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u80 Z1635 80),Z5343,(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R u116 Z2703 116),(R Z5861 u127 127),(R u116 Z2703 116),(R u116 Z2703 116)⟩⟩,⟨⟨Z270,Z3998,Z270,Z270⟩,⟨(R u29 Z1038 29),Z4890,(R u29 Z1038 29),(R u29 Z1038 29)⟩,⟨(R Z1893 u45 45),(R Z5447 u100 100),(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z6847 u28 28),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z452,Z4288,Z452,Z452⟩,⟨(R u84 Z1209 84),(R Z4997 u100 100),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u57 Z2097 57),Z5622,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 Z3306 126),Z7021,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z652,(R Z4526 u102 102),Z652,Z652⟩,⟨Z1390,(R Z5235 u100 100),Z1390,Z1390⟩,⟨(R u108 (R u80 Z2499 80) 108),(R Z5722 u102 102),(R u108 (R u80 Z2499 80) 108),(R u108 (R u80 Z2499 80) 108)⟩,⟨Z3519,Z7267,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3801,(R Z7754 u28 28),(R u1 Z39 1)⟩,⟨(R Z890 u20 20),Z4794,(R Z890 u20 20),(R Z890 u20 20)⟩,⟨(R u1 Z1663 1),(R (R Z5362 u100 100) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2757,Z6723,Z2757,Z2757⟩⟩,⟨⟨(R u71 Z319 71),Z4059,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1098 u30 30) u54 54),Z4924,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u46 Z1942 46),Z5475,(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u57 Z2946 57),Z6877,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u106 Z486 106),Z4347,(R u106 Z486 106),(R u106 Z486 106)⟩,⟨(R u57 (R u29 Z1242 29) 57),Z5025,(R u57 (R u29 Z1242 29) 57),(R u57 (R u29 Z1242 29) 57)⟩,⟨Z2233,Z5645,Z2233,Z2233⟩,⟨Z3352,Z7107,Z3352,Z3352⟩⟩,⟨⟨Z705,Z4595,Z705,Z705⟩,⟨Z1433,(R Z5255 u100 100),Z1433,Z1433⟩,⟨(R u121 Z2548 121),(R (R Z5746 u102 102) u127 127),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3572,Z7505,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3832,Z7820,(R u65 Z71 65)⟩,⟨Z917,Z4832,Z917,Z917⟩,⟨Z1728,Z5397,Z1728,Z1728⟩,⟨Z2825,Z6756,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z337 7),Z4111,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1128,Z4945,Z1128,Z1128⟩,⟨(R u71 Z2013 71),(R Z5498 u127 127),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3033 57),Z6905,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z535,Z4447,Z535,Z535⟩,⟨Z1315,Z5048,Z1315,Z1315⟩,⟨(R (R (R u109 Z2345 109) u110 110) u125 125),(R Z5673 u100 100),(R (R (R u109 Z2345 109) u110 110) u125 125),(R (R (R u109 Z2345 109) u110 110) u125 125)⟩,⟨Z3390,Z7147,Z3390,Z3390⟩⟩,⟨⟨(R u71 Z751 71),(R Z4670 u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u126 Z1546 126),(R Z5284 u127 127),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u116 Z2602 116),Z5807,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3632,(R Z7588 u28 28),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3881,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u84 Z1001 84),(R Z4855 u102 102),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1802,Z5413,Z1802,Z1802⟩,⟨Z2851,Z6810,Z2851,Z2851⟩⟩,⟨⟨(R u1 Z389 1),(R Z4249 u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1169 71),Z4964,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2044,(R Z5594 u100 100),Z2044,Z2044⟩,⟨(R u116 Z3115 116),Z6981,(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨(R u108 Z581 108),(R Z4479 u100 100),(R u108 Z581 108),(R u108 Z581 108)⟩,⟨(R Z1363 u28 28),Z5203,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2427 u45 45),(R Z5696 u100 100),(R Z2427 u45 45),(R Z2427 u45 45)⟩,⟨Z3443,Z7227,Z3443,Z3443⟩⟩,⟨⟨(R u80 Z805 80),(R Z4731 u127 127),(R u80 Z805 80),(R u80 Z805 80)⟩,⟨Z1571,Z5308,Z1571,Z1571⟩,⟨(R u116 Z2647 116),Z5845,(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3665,(R Z7646 u28 28),Z3665,Z3665⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3689,Z7668,(R u1 Z7 1)⟩,⟨(R u80 Z810 80),(R Z4740 u102 102),(R u80 Z810 80),(R u80 Z810 80)⟩,⟨(R (R Z1601 u93 93) u127 127),Z5314,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨Z2656,Z5850,Z2656,Z2656⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3895,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1007 84),Z4870,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R Z1816 u100 100),(R Z5431 u100 100),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2863,Z6822,Z2863,Z2863⟩⟩,⟨⟨(R u1 Z405 1),(R Z4265 u100 100),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1182,Z4984,Z1182,Z1182⟩,⟨Z2053,(R Z5601 u102 102),Z2053,Z2053⟩,⟨(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R Z6994 u28 28),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126)⟩⟩,⟨⟨(R u108 Z587 108),(R Z4494 u100 100),(R u108 Z587 108),(R u108 Z587 108)⟩,⟨Z1373,Z5209,Z1373,Z1373⟩,⟨(R u109 Z2440 109),(R (R Z5701 u100 100) u127 127),(R u109 Z2440 109),(R u109 Z2440 109)⟩,⟨Z3488,Z7241,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3763,(R Z7736 u28 28),(R u65 Z28 65)⟩,⟨Z864,Z4780,Z864,Z864⟩,⟨Z1641,Z5349,Z1641,Z1641⟩,⟨Z2719,(R Z5868 u127 127),Z2719,Z2719⟩⟩,⟨⟨(R Z296 u102 102),(R Z4005 u102 102),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1062,Z4895,Z1062,Z1062⟩,⟨(R u109 Z1911 109),(R Z5452 u100 100),(R u109 Z1911 109),(R u109 Z1911 109)⟩,⟨(R u116 Z2910 116),Z6855,(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨Z472,Z4303,Z472,Z472⟩,⟨(R u84 Z1219 84),(R Z5003 u102 102),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2207,Z5634,Z2207,Z2207⟩,⟨Z3321,Z7061,Z3321,Z3321⟩⟩,⟨⟨(R u80 Z679 80),(R Z4539 u102 102),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R u84 Z1422 84),Z5242,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u57 Z2516 57),(R Z5734 u102 102),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3531,(R Z7333 u28 28),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3821,Z7777,(R u1 Z44 1)⟩,⟨Z899,Z4800,Z899,Z899⟩,⟨(R u1 Z1675 1),(R Z5369 u102 102),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2767 u125 125),Z6737,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4077 u102 102),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1107,Z4931,Z1107,Z1107⟩,⟨(R u7 Z1986 7),(R Z5480 u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2962 121),Z6889,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z500,Z4358,Z500,Z500⟩,⟨(R u121 Z1270 121),Z5037,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u108 (R u106 Z2272 106) 108),Z5650,(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨Z3372,Z7119,Z3372,Z3372⟩⟩,⟨⟨(R u7 Z723 7),Z4615,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1443,(R Z5262 u102 102),Z1443,Z1443⟩,⟨Z2570,(R (R Z5751 u102 102) u127 127),Z2570,Z2570⟩,⟨Z3591,(R Z7526 u28 28),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3858,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z942 u20 20),(R Z4837 u127 127),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1765,(R Z5402 u127 127),Z1765,Z1765⟩,⟨Z2830,Z6771,Z2830,Z2830⟩⟩,⟨⟨(R u71 Z361 71),Z4195,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1139 7),Z4950,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2022 71),Z5503,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z3058 121),Z6916,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z544,Z4457,Z544,Z544⟩,⟨Z1326,(R Z5053 u127 127),Z1326,Z1326⟩,⟨(R u62 (R u46 Z2368 46) 62),(R Z5678 u100 100),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3418,Z7166,Z3418,Z3418⟩⟩,⟨⟨(R u80 Z794 80),(R Z4691 u127 127),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨(R u29 Z1556 29),Z5296,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2633,Z5812,Z2633,Z2633⟩,⟨Z3644,(R Z7594 u28 28),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3696,(R Z7692 u28 28),(R u1 Z15 1)⟩,⟨(R u1 Z823 1),Z4747,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1605 u93 93) u127 127),Z5320,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2665,Z5854,Z2665,Z2665⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3939,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u116 (R u84 Z1012 84) 116),Z4874,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1825,Z5437,Z1825,Z1825⟩,⟨Z2874,Z6832,Z2874,Z2874⟩⟩,⟨⟨(R u65 Z424 65),(R Z4269 u102 102),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1196,Z4988,Z1196,Z1196⟩,⟨Z2076,(R Z5605 u102 102),Z2076,Z2076⟩,⟨(R (R Z3234 u61 61) u64 64),Z7002,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z599,(R Z4508 u100 100),Z599,Z599⟩,⟨Z1379,Z5215,Z1379,Z1379⟩,⟨(R (R (R Z2479 u16 16) u44 44) u64 64),(R Z5705 u100 100),(R (R (R Z2479 u16 16) u44 44) u64 64),(R (R (R Z2479 u16 16) u44 44) u64 64)⟩,⟨Z3498,(R Z7250 u28 28),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3780,(R Z7742 u28 28),(R u65 Z32 65)⟩,⟨Z882,Z4784,Z882,Z882⟩,⟨(R u80 Z1646 80),(R Z5354 u100 100),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z5872 u127 127),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z306 7),Z4022,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1074 u93 93),Z4899,(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R u46 Z1926 46),(R Z5458 u102 102),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R u116 Z2921 116),Z6860,(R u116 Z2921 116),(R u116 Z2921 116)⟩⟩,⟨⟨(R u106 Z479 106),Z4308,(R u106 Z479 106),(R u106 Z479 106)⟩,⟨Z1223,(R Z5008 u102 102),Z1223,Z1223⟩,⟨(R u108 Z2220 108),Z5638,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3328,Z7086,Z3328,Z3328⟩⟩,⟨⟨Z684,(R Z4544 u102 102),Z684,Z684⟩,⟨Z1426,(R Z5246 u127 127),Z1426,Z1426⟩,⟨(R u57 Z2524 57),(R Z5738 u102 102),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3547,(R Z7357 u28 28),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3825,Z7797,(R u65 Z64 65)⟩,⟨(R u84 Z904 84),Z4809,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u65 Z1698 65),Z5383,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u126 Z2800 126),Z6741,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u71 Z329 71),Z4093,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1119,Z4935,Z1119,Z1119⟩,⟨(R u7 Z1993 7),Z5491,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3020 57),Z6893,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z515,(R Z4425 u102 102),Z515,Z515⟩,⟨(R Z1282 u93 93),(R Z5041 u127 127),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u108 (R u106 Z2281 106) 108),(R (R Z5656 u100 100) u102 102),(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨Z3378,(R Z7130 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),Z4654,(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R (R (R u29 Z1471 29) u30 30) u61 61),(R Z5266 u102 102),(R (R (R u29 Z1471 29) u30 30) u61 61),(R (R (R u29 Z1471 29) u30 30) u61 61)⟩,⟨(R (R Z2585 u54 54) u58 58),Z5800,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3613,Z7541,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3862,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z948 84),(R Z4845 u100 100),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1773,Z5406,Z1773,Z1773⟩,⟨Z2836,Z6795,Z2836,Z2836⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z4218,(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R u7 Z1148 7),(R Z4955 u102 102),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2031,(R Z5507 u127 127),Z2031,Z2031⟩,⟨Z3071,(R Z6961 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R (R (R Z569 u16 16) u28 28) u44 44),(R Z4465 u127 127),(R (R (R Z569 u16 16) u28 28) u44 44),(R (R (R Z569 u16 16) u28 28) u44 44)⟩,⟨(R Z1338 u122 122),Z5193,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2408,(R Z5689 u100 100),Z2408,Z2408⟩,⟨Z3427,Z7204,Z3427,Z3427⟩⟩,⟨⟨(R u80 Z798 80),Z4703,(R u80 Z798 80),(R u80 Z798 80)⟩,⟨Z1560,Z5301,Z1560,Z1560⟩,⟨(R Z2638 u52 52),Z5838,(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3651,Z7605,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3753,Z7705,(R u65 Z19 65)⟩,⟨(R u65 Z845 65),Z4768,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R Z5326 u127 127),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2697 116),Z5858,(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨Z247,Z3974,Z247,Z247⟩,⟨(R u84 Z1017 84),Z4887,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R (R Z1843 u44 44) u52 52),Z5441,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨Z2878,(R Z6841 u28 28),Z2878,Z2878⟩⟩,⟨⟨Z440,Z4285,Z440,Z440⟩,⟨(R Z1203 u20 20),(R Z4993 u100 100),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z2080 u102 102),Z5619,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R u126 Z3303 126),Z7011,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u109 Z632 109),(R Z4518 u102 102),(R u109 Z632 109),(R u109 Z632 109)⟩,⟨Z1386,Z5219,Z1386,Z1386⟩,⟨(R u80 Z2489 80),(R Z5719 u102 102),(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3505,Z7258,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3786,(R Z7749 u28 28),(R u1 Z36 1)⟩,⟨(R Z886 u20 20),Z4790,(R Z886 u20 20),(R Z886 u20 20)⟩,⟨(R u80 Z1652 80),(R Z5359 u100 100),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨Z2748,Z6720,Z2748,Z2748⟩⟩,⟨⟨(R u7 Z315 7),Z4038,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1079,(R Z4903 u127 127),Z1079,Z1079⟩,⟨(R u46 Z1935 46),(R Z5462 u102 102),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u57 Z2939 57),Z6866,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z483,(R Z4327 u102 102),Z483,Z483⟩,⟨Z1232,Z5022,Z1232,Z1232⟩,⟨(R u108 Z2224 108),(R Z5642 u127 127),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3339,Z7098,Z3339,Z3339⟩⟩,⟨⟨(R u80 Z692 80),(R (R Z4550 u102 102) u127 127),(R u80 Z692 80),(R u80 Z692 80)⟩,⟨Z1430,(R Z5252 u100 100),Z1430,Z1430⟩,⟨(R u121 Z2542 121),(R (R Z5742 u102 102) u127 127),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3566,(R Z7491 u28 28),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3829,Z7809,(R u65 Z68 65)⟩,⟨Z909,(R Z4826 u100 100),Z909,Z909⟩,⟨Z1712,Z5387,Z1712,Z1712⟩,⟨(R u126 Z2813 126),Z6751,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z333 71),Z4100,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1125,(R Z4940 u100 100),Z1125,Z1125⟩,⟨(R u71 Z2007 71),Z5495,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3030 57),Z6898,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z523,Z4435,Z523,Z523⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5045,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u109 Z2336 109),(R (R Z5660 u100 100) u102 102),(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨Z3385,Z7138,Z3385,Z3385⟩⟩,⟨⟨(R u71 Z746 71),Z4663,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u126 Z1542 126),Z5281,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2596,Z5804,Z2596,Z2596⟩,⟨Z3617,(R Z7578 u28 28),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3868,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z997 84),(R Z4852 u102 102),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1789,Z5410,Z1789,Z1789⟩,⟨Z2848,Z6799,Z2848,Z2848⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z4234,(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R u71 Z1163 71),Z4961,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2041,(R Z5591 u100 100),Z2041,Z2041⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),Z6973,(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u80 Z577 80),(R (R Z4472 u100 100) u102 102),(R u80 Z577 80),(R u80 Z577 80)⟩,⟨Z1355,Z5199,Z1355,Z1355⟩,⟨(R Z2423 u45 45),(R Z5693 u100 100),(R Z2423 u45 45),(R Z2423 u45 45)⟩,⟨Z3434,(R Z7217 u28 28),Z3434,Z3434⟩⟩,⟨⟨(R u80 Z802 80),Z4724,(R u80 Z802 80),(R u80 Z802 80)⟩,⟨(R u29 Z1566 29),Z5305,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u116 Z2644 116),(R Z5842 u127 127),(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3658,(R Z7633 u28 28),Z3658,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3759,Z7717,(R u65 Z23 65)⟩,⟨(R u65 Z853 65),Z4775,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1637,Z5345,Z1637,Z1637⟩,⟨(R u116 (R u84 Z2705 84) 116),(R Z5862 u127 127),(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩⟩,⟨⟨Z287,(R Z4001 u100 100),Z287,Z287⟩,⟨Z1046,Z4891,Z1046,Z1046⟩,⟨Z1894,(R Z5448 u100 100),Z1894,Z1894⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z6848,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z454,Z4291,Z454,Z454⟩,⟨Z1210,(R Z4998 u100 100),Z1210,Z1210⟩,⟨(R u57 Z2099 57),Z5623,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R Z3315 u127 127),Z7035,(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨Z657,(R Z4527 u102 102),Z657,Z657⟩,⟨Z1391,(R Z5236 u102 102),Z1391,Z1391⟩,⟨Z2507,(R Z5723 u102 102),Z2507,Z2507⟩,⟨Z3521,Z7273,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3803,(R Z7760 u28 28),(R u1 Z40 1)⟩,⟨(R u84 Z891 84),Z4795,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u1 Z1666 1),(R Z5364 u102 102),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2758,Z6724,Z2758,Z2758⟩⟩,⟨⟨(R u71 Z320 71),Z4060,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z4925 u100 100),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R Z1947 u54 54),Z5476,(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨(R u57 Z2947 57),Z6884,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z487,Z4350,Z487,Z487⟩,⟨(R u57 Z1244 57),Z5026,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2234,(R Z5646 u127 127),Z2234,Z2234⟩,⟨Z3353,(R Z7108 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u7 Z716 7),Z4604,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u84 Z1434 84),(R Z5256 u100 100),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u121 Z2550 121),(R Z5747 u102 102),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3574,Z7507,Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z88,Z3833,Z7824,Z88⟩,⟨Z932,Z4833,Z932,Z932⟩,⟨(R Z1734 u42 42),Z5398,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2826,Z6757,Z2826,Z2826⟩⟩,⟨⟨(R u7 Z338 7),Z4115,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1129,Z4946,Z1129,Z1129⟩,⟨(R u71 Z2016 71),Z5499,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3034 57),Z6906,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z538,Z4449,Z538,Z538⟩,⟨Z1317,Z5049,Z1317,Z1317⟩,⟨(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125),(R Z5674 u100 100),(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125),(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125)⟩,⟨Z3412,Z7153,Z3412,Z3412⟩⟩,⟨⟨(R u80 Z785 80),(R Z4671 u127 127),(R u80 Z785 80),(R u80 Z785 80)⟩,⟨(R Z1547 u93 93),Z5292,(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨(R Z2611 u122 122),Z5808,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3633,(R Z7589 u28 28),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3882,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R Z4856 u102 102),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1805,(R Z5414 u127 127),Z1805,Z1805⟩,⟨Z2852,Z6811,Z2852,Z2852⟩⟩,⟨⟨(R u1 Z392 1),(R Z4251 u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1171 71),(R Z4965 u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2047,(R Z5595 u100 100),Z2047,Z2047⟩,⟨(R u116 (R u108 Z3117 108) 116),(R Z6982 u28 28),(R u116 (R u108 Z3117 108) 116),(R u116 (R u108 Z3117 108) 116)⟩⟩,⟨⟨(R u108 Z582 108),(R Z4486 u100 100),(R u108 Z582 108),(R u108 Z582 108)⟩,⟨(R Z1364 u28 28),Z5204,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u109 Z2428 109),(R (R Z5697 u100 100) u127 127),(R u109 Z2428 109),(R u109 Z2428 109)⟩,⟨Z3445,(R Z7228 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R u80 Z806 80),(R Z4732 u127 127),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨Z1572,(R Z5309 u127 127),Z1572,Z1572⟩,⟨(R u116 Z2649 116),(R Z5846 u127 127),(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3666,(R Z7651 u28 28),Z3666,Z3666⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39690 ok39690)
