import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s38921 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3277119) (lf 972854491231944716) (lf 90117)) (node (lf 1335331) (lf 7084369463003828371480) (lf 1335331) (lf 1335331)) (node (lf 55531042054213) (lf 1008906378532257846) (lf 55531042054213) (lf 55531042054213)) (node (lf 15504023779) (lf 1130514566271811592) (lf 15504023779) (lf 15504023779))) (node (node (lf 352267) (lf 3539321) (lf 7969849213937586257956) (lf 352267)) (node (lf 1400875) (lf 8634112137980363456536) (lf 1400875) (lf 1400875)) (node (lf 15906513099) (lf 1053962166686400570) (lf 15906513099) (lf 15906513099)) (node (lf 7449960551) (lf 1130517865746268182) (lf 7449960551) (lf 7449960551))) (node (node (lf 10403111059) (lf 1116991672963498036) (lf 10403111059) (lf 10403111059)) (node (lf 3959840787) (lf 8486466138791496826924) (lf 3959840787) (lf 3959840787)) (node (lf 1761367) (lf 1026930672914825288) (lf 1761367) (lf 1761367)) (node (lf 1117028512710705334) (lf 134701583302698) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 101715631349909) (lf 119856096297044) (lf 101715631349909) (lf 101715631349909)) (node (lf 16711688377) (lf 1035926877187506228) (lf 16711688377) (lf 16711688377)) (node (lf 122610245001371) (lf 8486511197877514797142) (lf 122610245001371) (lf 122610245001371)) (node (lf 3490065) (lf 1103512765085892696) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1335435) (lf 3293515) (lf 855765297221992468) (lf 1335435)) (node (lf 1351717) (lf 1035911484024504344) (lf 1351717) (lf 1351717)) (node (lf 15503843529) (lf 981884782781349942) (lf 15503843529) (lf 15503843529)) (node (lf 1099008066820260036) (lf 1130496974353940492) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 11610988677) (lf 864774695634010123) (lf 1071950177184907306) (lf 11610988677)) (node (lf 1053937981793255562) (lf 9150395803058917769260) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 6376005711) (lf 128651317035066) (lf 6376005711) (lf 6376005711)) (node (lf 909393) (lf 1130522264061280282) (lf 909393) (lf 909393))) (node (node (lf 10268876933) (lf 100064887291958) (lf 10268876933) (lf 10268876933)) (node (lf 103916265447573) (lf 9150638997438796218412) (lf 103916265447573) (lf 103916265447573)) (node (lf 9076798002144061571222) (lf 8412724213885960978504) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2105589) (lf 134702925594672) (lf 2105589) (lf 2105589))) (node (node (lf 10404224882845061103626) (lf 1035947767908483083) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 1548469) (lf 981883683269722164) (lf 1548469) (lf 1548469)) (node (lf 69825364451407) (lf 9150612001129799385178) (lf 69825364451407) (lf 69825364451407)) (node (lf 3277083) (lf 7231844327605877866504) (lf 3277083) (lf 3277083)))) (node (node (node (lf 4630814725) (lf 3211615) (lf 8191120063133374562326) (lf 4630814725)) (node (lf 11611185285) (lf 8265042148516679974936) (lf 11611185285) (lf 11611185285)) (node (lf 5973352521) (lf 900825483422728250) (lf 5973352521) (lf 5973352521)) (node (lf 6913040457) (lf 1130491477332590612) (lf 6913040457) (lf 6913040457))) (node (node (lf 1695919) (lf 83572212875288) (lf 1071975465952673840) (lf 1695919)) (node (lf 8707709974640019669132) (lf 981879282807029804) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5436465225) (lf 1053947873035190336) (lf 5436465225) (lf 5436465225)) (node (lf 2007219) (lf 1103500666699710496) (lf 2007219) (lf 2007219))) (node (node (lf 118207768879251) (lf 136347495383047) (lf 118207768879251) (lf 118207768879251)) (node (lf 105015777091751) (lf 900818886352912436) (lf 105015777091751) (lf 105015777091751)) (node (lf 48933972287513) (lf 1008923970718318676) (lf 48933972287513) (lf 48933972287513)) (node (lf 3162371) (lf 138002266783818) (lf 3162371) (lf 3162371))) (node (node (lf 103364831690900) (lf 125353654730852) (lf 103364831690900) (lf 103364831690900)) (node (lf 12886466734) (lf 864791188308705334) (lf 12886466734) (lf 12886466734)) (node (lf 122610177982670) (lf 1053965466563592288) (lf 122610177982670) (lf 122610177982670)) (node (lf 3326247) (lf 8781505937789120135176) (lf 3326247) (lf 3326247)))) (node (node (node (lf 9739988966106397196292) (lf 3285391) (lf 7674728324857902694426) (lf 9739988966106397196292)) (node (lf 15503515811) (lf 8486466127796380549144) (lf 15503515811) (lf 15503515811)) (node (lf 58829174300739) (lf 109959619084346) (lf 58829174300739) (lf 58829174300739)) (node (lf 131407411962059) (lf 1103500665894404116) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 14026940557) (lf 1116987274916986924) (lf 7969876249829001691198) (lf 14026940557)) (node (lf 12819226791) (lf 8043681230626878980140) (lf 12819226791) (lf 12819226791)) (node (lf 5839151123) (lf 8486511185782886891584) (lf 5839151123) (lf 5839151123)) (node (lf 8523817079) (lf 1103512761596231716) (lf 8523817079) (lf 8523817079))) (node (node (lf 48930482233365) (lf 1053947875249963072) (lf 48930482233365) (lf 48930482233365)) (node (lf 12416639157) (lf 8633941016587685855284) (lf 12416639157) (lf 12416639157)) (node (lf 136903761928345) (lf 123153758814292) (lf 136903761928345) (lf 136903761928345)) (node (lf 3211529) (lf 1103496271069052996) (lf 3211529) (lf 3211529))) (node (node (lf 35736342700049) (lf 7895981166252251250712) (lf 35736342700049) (lf 35736342700049)) (node (lf 1153027620231151776) (lf 8412580088802280210486) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 141302345441489) (lf 1130485978969063432) (lf 141302345441489) (lf 141302345441489)) (node (lf 3375413) (lf 7010429357724455305228) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 155655) (lf 3440961) (lf 7231979437793722482700) (lf 155655)) (node (lf 3422871587) (lf 8043600154838469885976) (lf 3422871587) (lf 3422871587)) (node (lf 13490495683) (lf 1116992771199762486) (lf 13490495683) (lf 13490495683)) (node (lf 15772475619) (lf 1130522262853320712) (lf 15772475619) (lf 15772475619))) (node (node (lf 1400971) (lf 3359103) (lf 855775192826642470) (lf 1400971)) (node (lf 90067113590792198824411146) (lf 1053925884144992280) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 15906463885) (lf 1035951066443415610) (lf 15906463885) (lf 15906463885)) (node (lf 8523735119) (lf 1130534358420930582) (lf 8523735119) (lf 8523735119))) (node (node (lf 14161240211) (lf 864791188308672523) (lf 14161240211) (lf 14161240211)) (node (lf 12282388643) (lf 8412697176895033917484) (lf 12282388643) (lf 12282388643)) (node (lf 12618104419557713788950) (lf 109959619182664) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 136905775325369) (lf 1103486373719425066) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 101715631349897) (lf 125353654517844) (lf 101715631349897) (lf 101715631349897)) (node (lf 34638576115755) (lf 8043744285419708792884) (lf 34638576115755) (lf 34638576115755)) (node (lf 1126021967331803290) (lf 9150611998930776129622) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3277077) (lf 6051162634893771505672) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1597603) (lf 3342673) (lf 1071957876316946452) (lf 1597603)) (node (lf 55528894275589) (lf 7379562404179991855128) (lf 55528894275589) (lf 55528894275589)) (node (lf 117661570236610) (lf 9150593966940080570422) (lf 117661570236610) (lf 117661570236610)) (node (lf 1099008066820014244) (lf 138001058463756) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 647185) (lf 83568521052171) (lf 1071957877793341482) (lf 647185)) (node (lf 24741897609229) (lf 7379517379178834346028) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449862223) (lf 8043681241621995257920) (lf 7449862223) (lf 7449862223)) (node (lf 202317522141232) (lf 1130494776672829472) (lf 202317522141232) (lf 202317522141232))) (node (node (lf 810731505810817156) (lf 109955995090951) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9002857884217955877012) (lf 7084369478396991160372) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 66526426882133) (lf 1008916276150272072) (lf 66526426882133) (lf 66526426882133)) (node (lf 2007229) (lf 138002265882672) (lf 2007229) (lf 2007229))) (node (node (lf 14698111123) (lf 119856096591962) (lf 14698111123) (lf 14698111123)) (node (lf 35738356244511) (lf 9150593965840568942644) (lf 35738356244511) (lf 35738356244511)) (node (lf 105784551419033653416149022) (lf 1035947769519194202) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3211553) (lf 765686706665242632) (lf 3211553) (lf 3211553)))) (node (node (node (lf 13221568645) (lf 3318163) (lf 936849887629803542) (lf 13221568645)) (node (lf 15369281669) (lf 9150485864056349065240) (lf 15369281669) (lf 15369281669)) (node (lf 14027399365) (lf 1008911876090232890) (lf 14027399365) (lf 14027399365)) (node (lf 827465) (lf 1103475377126588436) (lf 827465) (lf 827465))) (node (node (lf 2214731789) (lf 94561892663303) (lf 1071961177267748926) (lf 2214731789)) (node (lf 3288719399) (lf 1116987273641410604) (lf 3288719399) (lf 3288719399)) (node (lf 15101206735) (lf 8412679173491640680512) (lf 15101206735) (lf 15101206735)) (node (lf 2023603) (lf 1103475378200330276) (lf 2023603) (lf 2023603))) (node (node (lf 117657945956498) (lf 9329164346) (lf 117657945956498) (lf 117657945956498)) (node (lf 135802102669463) (lf 1026919677798334516) (lf 135802102669463) (lf 135802102669463)) (node (lf 66526963769369) (lf 1117010363385823316) (lf 66526963769369) (lf 66526963769369)) (node (lf 3227907) (lf 138003608961118) (lf 3227907) (lf 3227907))) (node (node (lf 2214846491) (lf 126452293746699) (lf 2214846491) (lf 2214846491)) (node (lf 35738356162593) (lf 981884780365168694) (lf 35738356162593) (lf 35738356162593)) (node (lf 6510338081) (lf 1035953267077333092) (lf 6510338081) (lf 6510338081)) (node (lf 3260715) (lf 8191237149027105013768) (lf 3260715) (lf 3260715)))) (node (node (node (lf 9740205143287027277830) (lf 3457393) (lf 972878685319921696) (lf 9740205143287027277830)) (node (lf 127005875298467) (lf 8412697165899917639704) (lf 127005875298467) (lf 127005875298467)) (node (lf 12175328513094792527882) (lf 125351037141050) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 9224444023324234498250) (lf 1130488178931875862) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 936836693155217544) (lf 98959939239947) (lf 8781587032269226901566) (lf 936836693155217544)) (node (lf 3288719405) (lf 8633977040986658373676) (lf 3288719405) (lf 3288719405)) (node (lf 14430134419) (lf 8486529200181396406336) (lf 14430134419) (lf 14430134419)) (node (lf 8523800679) (lf 137999849750566) (lf 8523800679) (lf 8523800679))) (node (node (lf 10330573015638421438472) (lf 105562445430848) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 106115288719513) (lf 7896107282434980642868) (lf 106115288719513) (lf 106115288719513)) (node (lf 1117012018962432152) (lf 125352782102612) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 3326217) (lf 1130534361507938372) (lf 3326217) (lf 3326217))) (node (node (lf 10625756967207516225552) (lf 8486276976612030644248) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 5033730115) (lf 864791192469504054) (lf 5033730115) (lf 5033730115)) (node (lf 1153045214564909264) (lf 1103472077786349576) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3506485) (lf 7969660049559096819724) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 548883) (lf 3547567) (lf 7010438369321756573716) (lf 548883)) (node (lf 12013838499) (lf 9150404799263056248856) (lf 12013838499) (lf 12013838499)) (node (lf 13490495621) (lf 8486466144289054965814) (lf 13490495621) (lf 13490495621)) (node (lf 15772442787) (lf 1103463281961631756) (lf 15772442787) (lf 15772442787))) (node (node (lf 1206973497100812292) (lf 3473791) (lf 936849888703545382) (lf 1206973497100812292)) (node (lf 96218878664867) (lf 7379508371979579588652) (lf 96218878664867) (lf 96218878664867)) (node (lf 15906414733) (lf 1035953265466703930) (lf 15906414733) (lf 15906414733)) (node (lf 131407411994831) (lf 1130496975293464602) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 46732801122323) (lf 963870385144250422) (lf 46732801122323) (lf 46732801122323)) (node (lf 169328347856932) (lf 8412724198492798189612) (lf 169328347856932) (lf 169328347856932)) (node (lf 122610110881943) (lf 8486466154184659615816) (lf 122610110881943) (lf 122610110881943)) (node (lf 9445854497302812229816) (lf 1103496269324222506) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 6789122479188201341064) (lf 136348770959444) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1414164371814629402) (lf 8634040095779488186420) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 794709) (lf 9150639020528540401750) (lf 794709) (lf 794709)) (node (lf 3227927) (lf 828743704423596040) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1409359877) (lf 3490133) (lf 8781505944386189901844) (lf 1409359877)) (node (lf 10773348927598900822020) (lf 8412580072309605793816) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 126458200178882) (lf 9150611981338590085174) (lf 126458200178882) (lf 126458200178882)) (node (lf 16040911075) (lf 1103496267310956556) (lf 16040911075) (lf 16040911075))) (node (node (lf 647199) (lf 1026904287253135384) (lf 8781505956480817807402) (lf 647199)) (node (lf 1351104630041640972) (lf 8264961094718503436332) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 16040730831) (lf 8633977051981774651456) (lf 16040730831) (lf 16040730831)) (node (lf 811091) (lf 134702523744288) (lf 811091) (lf 811091))) (node (node (lf 47832447000599) (lf 119852807700491) (lf 47832447000599) (lf 47832447000599)) (node (lf 34638307581975) (lf 8043600170231632674868) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332287348761) (lf 1026930674659786824) (lf 53332287348761) (lf 53332287348761)) (node (lf 1720444884563640414) (lf 138003205521456) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 12684894363) (lf 1035951066443415563) (lf 12684894363) (lf 12684894363)) (node (lf 69823350956079) (lf 9150611980239078457396) (lf 69823350956079) (lf 69823350956079)) (node (lf 123710025195735) (lf 8486529217773582450784) (lf 123710025195735) (lf 123710025195735)) (node (lf 3178789) (lf 855785093397463048) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11074183301) (lf 3391845) (lf 8781505945485701529622) (lf 11074183301)) (node (lf 8412526040113556504708) (lf 1026904284635758616) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14027399305) (lf 1116998268757737530) (lf 14027399305) (lf 14027399305)) (node (lf 61030076604459) (lf 134702523645972) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 3288473609) (lf 981879282806915079) (lf 1071964475802632260) (lf 3288473609)) (node (lf 4228243499) (lf 7896071249239915102252) (lf 4228243499) (lf 4228243499)) (node (lf 15101206673) (lf 963875881829974080) (lf 15101206673) (lf 15101206673)) (node (lf 1859795) (lf 138001058660388) (lf 1859795) (lf 1859795))) (node (node (lf 1253401) (lf 963875882702389312) (lf 1253401) (lf 1253401)) (node (lf 135802505322647) (lf 98964502691892) (lf 135802505322647) (lf 135802505322647)) (node (lf 136904298930391) (lf 1035947767908483156) (lf 136904298930391) (lf 136904298930391)) (node (lf 3293443) (lf 1130511271360757822) (lf 3293443) (lf 3293443))) (node (node (lf 2080595991) (lf 128652189614186) (lf 2080595991) (lf 2080595991)) (node (lf 175926222913568) (lf 1053942375476838454) (lf 175926222913568) (lf 175926222913568)) (node (lf 6510288929) (lf 9150639029324633423974) (lf 6510288929) (lf 6510288929)) (node (lf 3440941) (lf 5534689831825006821388) (lf 3440941) (lf 3440941)))) (node (node (node (lf 10268844169) (lf 3424627) (lf 7010528450110397169700) (lf 10268844169)) (node (lf 12416508041) (lf 981868290106933272) (lf 12416508041) (lf 12416508041)) (node (lf 15772278987) (lf 8456405050) (lf 15772278987) (lf 15772278987)) (node (lf 9224444022773874507946) (lf 1130496975025029142) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 5570207763) (lf 98961684070411) (lf 7674755369545411149892) (lf 5570207763)) (node (lf 3288702993) (lf 981879282807242796) (lf 3288702993) (lf 3288702993)) (node (lf 48933972369429) (lf 8634112159970596012096) (lf 48933972369429) (lf 48933972369429)) (node (lf 7986798647) (lf 1103489671985922086) (lf 7986798647) (lf 7986798647))) (node (node (lf 119307280507029) (lf 963880277192015883) (lf 119307280507029) (lf 119307280507029)) (node (lf 136901614297241) (lf 8486403092794760036404) (lf 136901614297241) (lf 136901614297241)) (node (lf 6376087635) (lf 1117021358502264916) (lf 6376087635) (lf 6376087635)) (node (lf 3260685) (lf 1130525565817438282) (lf 3260685) (lf 3260685))) (node (node (lf 15100813465) (lf 810731501447970840) (lf 15100813465) (lf 15100813465)) (node (lf 14161584323) (lf 8265042165009354391606) (lf 14161584323) (lf 14161584323)) (node (lf 1153045214162190496) (lf 1130496974085505032) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3424567) (lf 6272568601973985820684) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1204357) (lf 3342661) (lf 6272631656766815633428) (lf 1204357)) (node (lf 15235080355) (lf 83568521330712) (lf 15235080355) (lf 15235080355)) (node (lf 13893181635) (lf 8412697182392592056374) (lf 13893181635) (lf 13893181635)) (node (lf 6778560549) (lf 1103472078054785036) (lf 6778560549) (lf 6778560549))) (node (node (lf 1187981) (lf 774702701744422923) (lf 7969849215037097885734) (lf 1187981)) (node (lf 783720904639398026) (lf 8264952087519248678956) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 129755929673868) (lf 1053968763756265530) (lf 129755929673868) (lf 129755929673868)) (node (lf 1076488969238724782) (lf 1130507970409906202) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 10182981044251920580612) (lf 1053942375476805643) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 101716973740197) (lf 1008900882987483180) (lf 101716973740197) (lf 101716973740197)) (node (lf 14430134423) (lf 8412697192288196706376) (lf 14430134423) (lf 14430134423)) (node (lf 2056411) (lf 1130525563669954602) (lf 2056411) (lf 2056411))) (node (node (lf 7969822190145161576584) (lf 1035945568885194763) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12953559221) (lf 8412697181293080428596) (lf 12953559221) (lf 12953559221)) (node (lf 69825498701915) (lf 8634085152666482901082) (lf 69825498701915) (lf 69825498701915)) (node (lf 3522841) (lf 828747002958528520) (lf 3522841) (lf 3522841)))) (node (node (node (lf 2483134469) (lf 3424599) (lf 738672805482364950) (lf 2483134469)) (node (lf 15369281699) (lf 864774699795087384) (lf 15369281699) (lf 15369281699)) (node (lf 44535120437257) (lf 1035927978309894198) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577781927) (lf 1130534357749841932) (lf 16577781927) (lf 16577781927))) (node (node (lf 1433745) (lf 1053925885017407512) (lf 130854232637488) (lf 1433745)) (node (lf 846771849111306380) (lf 819749698637578284) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1827023) (lf 981890277923520576) (lf 1827023) (lf 1827023)) (node (lf 2023669) (lf 1130511269347491872) (lf 2023669) (lf 2023669))) (node (node (lf 84023517546404981246148614) (lf 126450682773515) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 11437512780695877238806) (lf 8633895980591412068404) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 53332287332425) (lf 9150639012831959007304) (lf 53332287332425) (lf 53332287332425)) (node (lf 17249018081) (lf 138004682096688) (lf 17249018081) (lf 17249018081))) (node (node (lf 10805747853) (lf 1117018059967332359) (lf 10805747853) (lf 10805747853)) (node (lf 96111964126363120197550110) (lf 1035926878798266420) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1008928926708973774) (lf 8634112177562782056544) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3211559) (lf 999900281473581064) (lf 3211559) (lf 3211559)))) (node (node (node (lf 73735) (lf 3391851) (lf 936849887898239002) (lf 73735)) (node (lf 10847144907794593103878) (lf 83571340115992) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 119310502109321) (lf 1008916274136809530) (lf 119310502109321) (lf 119310502109321)) (node (lf 1630363545428901930) (lf 1103489670777962516) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 5436219409) (lf 1035922479140667403) (lf 1071971072872398928) (lf 5436219409)) (node (lf 7449600047) (lf 9150449846254446313516) (lf 7449600047) (lf 7449600047)) (node (lf 5839167571) (lf 8634058116775067467840) (lf 5839167571) (lf 5839167571)) (node (lf 2040053) (lf 1130514568150859812) (lf 2040053) (lf 2040053))) (node (node (lf 18143619768329) (lf 1026926277485690944) (lf 18143619768329) (lf 18143619768329)) (node (lf 9076626847213796245654) (lf 8043645206227906461748) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 136903762043033) (lf 1026943867054456916) (lf 136903762043033) (lf 136903762043033)) (node (lf 3514795) (lf 1103500668712976446) (lf 3514795) (lf 3514795))) (node (node (lf 6375596055) (lf 774702702684110872) (lf 6375596055) (lf 6375596055)) (node (lf 141300197695649) (lf 864791189650931766) (lf 141300197695649) (lf 141300197695649)) (node (lf 123710025179297) (lf 1130480481410842632) (lf 123710025179297) (lf 123710025179297)) (node (lf 3211569) (lf 6124985642184786214924) (lf 3211569) (lf 3211569)))) (node (node (node (lf 900803498022609028) (lf 3408249) (lf 855785095276511268) (lf 900803498022609028)) (node (lf 11141415048) (lf 8486529178191163850776) (lf 11141415048) (lf 11141415048)) (node (lf 129207314800843) (lf 1117010363385823290) (lf 129207314800843) (lf 129207314800843)) (node (lf 1941733) (lf 138001058545686) (lf 1941733) (lf 1941733))) (node (node (lf 10134659219) (lf 1035926877187244043) (lf 8781650096957661364312) (lf 10134659219)) (node (lf 3691421747) (lf 1053936877918912556) (lf 3691421747) (lf 3691421747)) (node (lf 5973385237) (lf 1053947874377547840) (lf 5973385237) (lf 5973385237)) (node (lf 16712130743) (lf 1103500667102363686) (lf 16712130743) (lf 16712130743))) (node (node (lf 101715094462601) (lf 1035937872303685643) (lf 101715094462601) (lf 101715094462601)) (node (lf 12416622745) (lf 963869282075836468) (lf 12416622745) (lf 12416622745)) (node (lf 6107521051) (lf 8486484176279750525014) (lf 6107521051) (lf 6107521051)) (node (lf 3244303) (lf 1130525566220091472) (lf 3244303) (lf 3244303))) (node (node (lf 123705863905425) (lf 8486313005409049673752) (lf 123705863905425) (lf 123705863905425)) (node (lf 1859779) (lf 9150485880549023481910) (lf 1859779) (lf 1859779)) (node (lf 7181492323) (lf 138001058430984) (lf 7181492323) (lf 7181492323)) (node (lf 3440955) (lf 828753600296828940) (lf 3440955) (lf 3440955)))))) (node (node (node (node (node (lf 155653) (lf 3350935) (lf 855785093665898508) (lf 155653)) (node (lf 2617548835) (lf 7379517368183718068248) (lf 2617548835) (lf 2617548835)) (node (lf 11953868501719538221060) (lf 1026920777310175286) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 15772459235) (lf 1103496267042521096) (lf 15772459235) (lf 15772459235))) (node (node (lf 614411) (lf 3187075) (lf 8781505953182282924068) (lf 614411)) (node (lf 32438747504683) (lf 9150620972045170425880) (lf 32438747504683) (lf 32438747504683)) (node (lf 14027415693) (lf 1117012562409111610) (lf 14027415693) (lf 14027415693)) (node (lf 8523735147) (lf 1103500666028621846) (lf 8523735147) (lf 8523735147))) (node (node (lf 12013723795) (lf 98964502642699) (lf 12013723795) (lf 12013723795)) (node (lf 12282405043) (lf 9150548925446248644652) (lf 12282405043) (lf 12282405043)) (node (lf 52232775720983) (lf 1035937872303784008) (lf 52232775720983) (lf 52232775720983)) (node (lf 2039929) (lf 138000118186026) (lf 2039929) (lf 2039929))) (node (node (lf 101715094446217) (lf 123154631229524) (lf 101715094446217) (lf 101715094446217)) (node (lf 136902151184537) (lf 1053941275965423668) (lf 136902151184537) (lf 136902151184537)) (node (lf 120410684874907) (lf 9150593984532266614870) (lf 120410684874907) (lf 120410684874907)) (node (lf 3178773) (lf 1130534362850115672) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1597579) (lf 3342667) (lf 855785094202769428) (lf 1597579)) (node (lf 55528894275619) (lf 1053925882802421784) (lf 55528894275619) (lf 55528894275619)) (node (lf 15503909065) (lf 8412724203990356328502) (lf 15503909065) (lf 15503909065)) (node (lf 1099008066820260004) (lf 134699570036748) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 1417357) (lf 864774700667502616) (lf 855785095679164458) (lf 1417357)) (node (lf 1417261) (lf 810742499382820908) (lf 1417261) (lf 1417261)) (node (lf 7449747535) (lf 136347898544186) (lf 7449747535) (lf 7449747535)) (node (lf 909361) (lf 1130525562596212762) (lf 909361) (lf 909361))) (node (node (lf 12147957909) (lf 105557411708935) (lf 12147957909) (lf 12147957909)) (node (lf 101716973625493) (lf 1053936879261270060) (lf 101716973625493) (lf 101716973625493)) (node (lf 1777753) (lf 8486511190180933402696) (lf 1777753) (lf 1777753)) (node (lf 2105581) (lf 138001460478000) (lf 2105581) (lf 2105581))) (node (node (lf 10404368998033136959498) (lf 1035947770391609434) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1548461) (lf 8412724202890844700724) (lf 1548461) (lf 1548461)) (node (lf 69825364451359) (lf 1026940570264436826) (lf 69825364451359) (lf 69825364451359)) (node (lf 3293467) (lf 6272631650169745866760) (lf 3293467) (lf 3293467)))) (node (node (node (lf 9463472261) (lf 3244383) (lf 855766396733620246) (lf 9463472261)) (node (lf 15369347237) (lf 8412616101106624823320) (lf 15369347237) (lf 15369347237)) (node (lf 48933703852041) (lf 105558753935418) (lf 48933703852041) (lf 48933703852041)) (node (lf 991335) (lf 1103472078591655956) (lf 991335) (lf 991335))) (node (node (lf 113261375783050) (lf 810742494416699403) (lf 936853188446388286) (lf 113261375783050)) (node (lf 1062952877763625100) (lf 1008900880973905964) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 6510223433) (lf 1116998268757901376) (lf 6510223433) (lf 6510223433)) (node (lf 2056439) (lf 1130522264463933472) (lf 2056439) (lf 2056439))) (node (node (lf 118209782161559) (lf 136347495383051) (lf 118209782161559) (lf 118209782161559)) (node (lf 105015777091735) (lf 98961684119604) (lf 105015777091735) (lf 105015777091735)) (node (lf 66526426865689) (lf 1026938369496236116) (lf 66526426865689) (lf 66526426865689)) (node (lf 3187075) (lf 134704134553680) (lf 3187075) (lf 3187075))) (node (node (lf 103364831690892) (lf 1053968763756265483) (lf 103364831690892) (lf 103364831690892)) (node (lf 105565935550638) (lf 900819985864540214) (lf 105565935550638) (lf 105565935550638)) (node (lf 1843297) (lf 1117015861346893920) (lf 1843297) (lf 1843297)) (node (lf 3162411) (lf 7453367386077380771848) (lf 3162411) (lf 3162411)))) (node (node (node (lf 79791760533807327459983364) (lf 3309935) (lf 828753601639006240) (lf 79791760533807327459983364)) (node (lf 12282355879) (lf 8634040080386325397528) (lf 12282355879) (lf 12282355879)) (node (lf 58829979639883) (lf 117653516222522) (lf 58829979639883) (lf 58829979639883)) (node (lf 131407411962027) (lf 1130525562193559572) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 10805715081) (lf 94566456066055) (lf 8781532989073698357310) (lf 10805715081)) (node (lf 16040452263) (lf 8265042159511796252716) (lf 16040452263) (lf 16040452263)) (node (lf 102157552558725185994768402) (lf 8634085138372831739968) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 8121147495) (lf 1130534359360454692) (lf 8121147495) (lf 8121147495))) (node (node (lf 48929945329673) (lf 1116998268757737479) (lf 48929945329673) (lf 48929945329673)) (node (lf 101717107974297) (lf 9150449850652492824628) (lf 101717107974297) (lf 101717107974297)) (node (lf 1117015867454570696) (lf 1035953265466703956) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 3227913) (lf 1103500669115629636) (lf 3227913) (lf 3227913))) (node (node (lf 53330676293657) (lf 8043555118842196099096) (lf 53330676293657) (lf 53330676293657)) (node (lf 1153027620231119008) (lf 8486367065097252634678) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 123709622460577) (lf 1130488177992351752) (lf 123709622460577) (lf 123709622460577)) (node (lf 3391797) (lf 7231790286609372577804) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 155659) (lf 3473729) (lf 7453340366678639755276) (lf 155659)) (node (lf 6644097059) (lf 8412535036313332006936) (lf 6644097059) (lf 6644097059)) (node (lf 125907571876035) (lf 100064014532662) (lf 125907571876035) (lf 125907571876035)) (node (lf 15504007363) (lf 1130525561388253192) (lf 15504007363) (lf 15504007363))) (node (node (lf 1663115) (lf 3383707) (lf 855785095410728998) (lf 1663115)) (node (lf 90068884478223274941366282) (lf 1116976278928293912) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15906513093) (lf 1053965465221333050) (lf 15906513093) (lf 15906513093)) (node (lf 69826438324327) (lf 1130491477735243802) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 7748434236364146507923) (lf 900819990360948790) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12282388627) (lf 8634058105779951190060) (lf 12282388627) (lf 12282388627)) (node (lf 12618104422856248672278) (lf 8043744296414825070664) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 141303956054201) (lf 1130507971483648042) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 119307817394313) (lf 126450682986507) (lf 119307817394313) (lf 119307817394313)) (node (lf 34638576050203) (lf 8265105214304626065460) (lf 34638576050203) (lf 34638576050203)) (node (lf 1126020317460381850) (lf 1026938371241181270) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3326229) (lf 6272523563778688778248) (lf 3326229) (lf 3326229)))) (node (node (node (lf 873787397950750852) (lf 3227987) (lf 7231979442191768993812) (lf 873787397950750852)) (node (lf 10773132750418740527108) (lf 864774696976515096) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 126457663258818) (lf 1008906380545622070) (lf 126457663258818) (lf 126457663258818)) (node (lf 1892455) (lf 1130507969470382092) (lf 1892455) (lf 1892455))) (node (node (lf 253963) (lf 83572212531224) (lf 7231979454286396899370) (lf 253963)) (node (lf 26941055082509) (lf 819749695819005996) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027448523) (lf 8265042170506912530496) (lf 14027448523) (lf 14027448523)) (node (lf 974947) (lf 1130496975696117792) (lf 974947) (lf 974947))) (node (node (lf 1237015) (lf 109955995090955) (lf 1237015) (lf 1237015)) (node (lf 9002857885867424645268) (lf 7379517383576880857140) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 48934106603545) (lf 8486529204579442917448) (lf 48934106603545) (lf 48934106603545)) (node (lf 1941693) (lf 134704133701680) (lf 1941693) (lf 1941693))) (node (node (lf 119857170497674) (lf 1026943867054456839) (lf 119857170497674) (lf 119857170497674)) (node (lf 69823350956091) (lf 1008905281033994292) (lf 69823350956091) (lf 69823350956091)) (node (lf 105785658228184424664121374) (lf 9150639022727563657306) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3244321) (lf 7010528434717234380808) (lf 3244321) (lf 3244321)))) (node (node (node (lf 10000375941) (lf 3514795) (lf 972878684648833046) (lf 10000375941)) (node (lf 125906229502117) (lf 900803496814116888) (lf 125906229502117) (lf 125906229502117)) (node (lf 14564270277) (lf 1026926274868150330) (lf 14564270277) (lf 14564270277)) (node (lf 991305) (lf 1130496974890811412) (lf 991305) (lf 991305))) (node (node (lf 3288473613) (lf 94561892663307) (lf 909834889216999492) (lf 3288473613)) (node (lf 4228259887) (lf 94566456180780) (lf 4228259887) (lf 4228259887)) (node (lf 123709085573321) (lf 8486466149786613104704) (lf 123709085573321) (lf 123709085573321)) (node (lf 2056419) (lf 1130496975964553252) (lf 2056419) (lf 2056419))) (node (node (lf 963870386017198226) (lf 900825487919087680) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 105015642841255) (lf 1035926877187293236) (lf 105015642841255) (lf 105015642841255)) (node (lf 66526426767385) (lf 117656200593492) (lf 66526426767385) (lf 66526426767385)) (node (lf 3252619) (lf 134706147819630) (lf 3252619) (lf 3252619))) (node (node (lf 2214846487) (lf 1117021358502264843) (lf 2214846487) (lf 2214846487)) (node (lf 175926223028272) (lf 1008906378532044854) (lf 175926223028272) (lf 175926223028272)) (node (lf 53332690018385) (lf 9150639028225121796196) (lf 53332690018385) (lf 53332690018385)) (node (lf 3309867) (lf 7674755336560062316552) (lf 3309867) (lf 3309867)))) (node (node (node (lf 10268778629) (lf 3482023) (lf 7674701306558673305632) (lf 10268778629)) (node (lf 1035927981531652258) (lf 8486484142194890063896) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 12175328519692063694858) (lf 126450682986554) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 9224444023324234498218) (lf 1130491477466808342) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 1204243) (lf 98965375107124) (lf 8191327250706466537534) (lf 1204243)) (node (lf 4362477615) (lf 9150485875051465343020) (lf 4362477615) (lf 4362477615)) (node (lf 14698569923) (lf 8634103152771341254720) (lf 14698569923) (lf 14698569923)) (node (lf 8523800663) (lf 134702523793446) (lf 8523800663) (lf 8523800663))) (node (node (lf 88520954929301) (lf 109956800512007) (lf 88520954929301) (lf 88520954929301)) (node (lf 136902151184567) (lf 8043681235024925491252) (lf 136902151184567) (lf 136902151184567)) (node (lf 9150593986187843141784) (lf 1053968763756265556) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 3178765) (lf 1130517869235929162) (lf 3178765) (lf 3178765))) (node (node (lf 87046201075363972919787536) (lf 9150359763266782461976) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 5570650179) (lf 900819986669961270) (lf 5570650179) (lf 5570650179)) (node (lf 1013431976446263456) (lf 1130493675550572552) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3522869) (lf 8191020978444014092300) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 548899) (lf 3195205) (lf 7674521155976508391444) (lf 548899)) (node (lf 15235063971) (lf 819738703521300504) (lf 15235063971) (lf 15235063971)) (node (lf 125907571875973) (lf 9150548930943806783542) (lf 125907571875973) (lf 125907571875973)) (node (lf 8634112179769926238370) (lf 1130484879725854732) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 9887652990688889487364) (lf 3506559) (lf 972878685722574886) (lf 9887652990688889487364)) (node (lf 129204361732267) (lf 810742496564248620) (lf 129204361732267) (lf 129204361732267)) (node (lf 129756332376260) (lf 1053967664244621370) (lf 129756332376260) (lf 129756332376260)) (node (lf 131407411994799) (lf 134700509560858) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 46732801155093) (lf 1008906381418037302) (lf 46732801155093) (lf 46732801155093)) (node (lf 169328347856916) (lf 8486511174787770613804) (lf 169328347856916) (lf 169328347856916)) (node (lf 16577667287) (lf 8634040106774604464200) (lf 16577667287) (lf 16577667287)) (node (lf 1121531563521802424) (lf 1130517867088445482) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 7969714099905612644488) (lf 1008923973604081750) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1414164371814563866) (lf 9150548929844295155764) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 191321466421332) (lf 1117010363788755030) (lf 191321466421332) (lf 191321466421332)) (node (lf 3277079) (lf 7010429355525432049672) (lf 3277079) (lf 3277079)))) (node (node (node (lf 2483101701) (lf 3539285) (lf 720658406972850198) (lf 2483101701)) (node (lf 10773348927599370608644) (lf 8486367048604578218008) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 1646665) (lf 1026920779055136822) (lf 1646665) (lf 1646665)) (node (lf 15504007335) (lf 1130517865075179532) (lf 15504007335) (lf 15504007335))) (node (node (lf 647215) (lf 1035911484024225803) (lf 8781559999676346351658) (lf 647215)) (node (lf 1351106279510409228) (lf 8412535047308448284716) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1695947) (lf 9150485886046581620800) (lf 1695947) (lf 1695947)) (node (lf 811059) (lf 138001058627616) (lf 811059) (lf 811059))) (node (node (lf 47832447049751) (lf 123154631229498) (lf 47832447049751) (lf 47832447049751)) (node (lf 65424633159703) (lf 8264961099116549947444) (lf 65424633159703) (lf 65424633159703)) (node (lf 66526426882121) (lf 8634112164368642523208) (lf 66526426882121) (lf 66526426882121)) (node (lf 1720444884563640382) (lf 134705073340464) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 10403094669) (lf 1117015862219309152) (lf 10403094669) (lf 10403094669)) (node (lf 69823350956063) (lf 1026919679543509044) (lf 69823350956063) (lf 69823350956063)) (node (lf 123710025195727) (lf 8634103170363527299168) (lf 123710025195727) (lf 123710025195727)) (node (lf 3195173) (lf 909828288926007304) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13221666949) (lf 3457381) (lf 8781623039076013375510) (lf 13221666949)) (node (lf 1368103) (lf 1035911484024717336) (lf 1368103) (lf 1368103)) (node (lf 14564270217) (lf 105561572507706) (lf 14564270217) (lf 14564270217)) (node (lf 58830516477995) (lf 138001058529300) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 5435957257) (lf 981879286095626284) (lf 936859785516154954) (lf 5435957257)) (node (lf 7449468971) (lf 8265006130714777223212) (lf 7449468971) (lf 7449468971)) (node (lf 123709085524113) (lf 8265123235300205346880) (lf 123709085524113) (lf 123709085524113)) (node (lf 1859763) (lf 1103486373316771876) (lf 1859763) (lf 1859763))) (node (node (lf 18143619768341) (lf 981890277923356679) (lf 18143619768341) (lf 18143619768341)) (node (lf 7010591510958326464662) (lf 7379562419573154644020) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123709622509721) (lf 1053962166686400596) (lf 123709622509721) (lf 123709622509721)) (node (lf 3318163) (lf 1130514569895690302) (lf 3318163) (lf 3318163))) (node (node (lf 4228112411) (lf 136347898544139) (lf 4228112411) (lf 4228112411)) (node (lf 106115691421857) (lf 1116992771199549494) (lf 106115691421857) (lf 106115691421857)) (node (lf 53332287299617) (lf 1053968765098475622) (lf 53332287299617) (lf 53332287299617)) (node (lf 3457325) (lf 5682263784414951669772) (lf 3457325) (lf 3457325)))) (node (node (node (lf 110511187435657) (lf 3539315) (lf 7969759141945038684196) (lf 110511187435657)) (node (lf 12416491657) (lf 8412724187497681911832) (lf 12416491657) (lf 12416491657)) (node (lf 14698504387) (lf 1008923970718318650) (lf 14698504387) (lf 14698504387)) (node (lf 15906726117) (lf 134700241125398) (lf 15906726117) (lf 15906726117))) (node (node (lf 1812127763) (lf 981883680853491723) (lf 7969930296323065118788) (lf 1812127763)) (node (lf 4362477585) (lf 1008900880974118956) (lf 4362477585) (lf 4362477585)) (node (lf 5704933445) (lf 9150620994035402981440) (lf 5704933445) (lf 5704933445)) (node (lf 7986667575) (lf 1130514568285077542) (lf 7986667575) (lf 7986667575))) (node (node (lf 88520954929289) (lf 963880280748900424) (lf 88520954929289) (lf 88520954929289)) (node (lf 12953526453) (lf 8633977045384704884788) (lf 12953526453) (lf 12953526453)) (node (lf 6376087579) (lf 128651317035092) (lf 6376087579) (lf 6376087579)) (node (lf 3293453) (lf 1130534361910591562) (lf 3293453) (lf 3293453))) (node (node (lf 12953329809) (lf 8043591147639215128600) (lf 12953329809) (lf 12953329809)) (node (lf 15235326147) (lf 8412616117599299239990) (lf 15235326147) (lf 15235326147)) (node (lf 1859683) (lf 134699301601288) (lf 1859683) (lf 1859683)) (node (lf 3522871) (lf 675616913140924428) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1335429) (lf 3162443) (lf 738671705970737172) (lf 1335429)) (node (lf 12013887651) (lf 963853888912834584) (lf 12013887651) (lf 12013887651)) (node (lf 14430052547) (lf 8486484158687564480566) (lf 14430052547) (lf 14430052547)) (node (lf 1603336999258325028) (lf 1130493675819008012) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 11611021453) (lf 774702708119928856) (lf 101166478655530) (lf 11611021453)) (node (lf 8633859947400709554314) (lf 8412526040109193527340) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 129756332327052) (lf 1117019159478976570) (lf 129756332327052) (lf 129756332327052)) (node (lf 131407344681134) (lf 1130511268944838682) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 10268876947) (lf 1053942377691824182) (lf 10268876947) (lf 10268876947)) (node (lf 101716973740181) (lf 9150611975841031946284) (lf 101716973740181) (lf 101716973740181)) (node (lf 16577716439) (lf 8486484168583169130568) (lf 16577716439) (lf 16577716439)) (node (lf 2105595) (lf 1130534359763107882) (lf 2105595) (lf 2105595))) (node (node (lf 7969822190145161560200) (lf 117657073336406) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12953559213) (lf 8486484157588052852788) (lf 12953559213) (lf 12953559213)) (node (lf 69825498701911) (lf 9150593986731289870426) (lf 69825498701911) (lf 69825498701911)) (node (lf 3162395) (lf 7231817306008113594376) (lf 3162395) (lf 3162395)))) (node (node (node (lf 4630618117) (lf 3490135) (lf 828753600967917590) (lf 4630618117)) (node (lf 125905692565667) (lf 900803493995544600) (lf 125905692565667) (lf 125905692565667)) (node (lf 5973286981) (lf 9150639002936354357302) (lf 5973286981) (lf 5973286981)) (node (lf 1108016365720846502) (lf 1130485979774369812) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1695889) (lf 1116976278524854279) (lf 972881979022753840) (lf 1695889)) (node (lf 1062952877763674276) (lf 864785690750566444) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1958095) (lf 1008911876090396736) (lf 1958095) (lf 1958095)) (node (lf 2056437) (lf 1130514567882424352) (lf 2056437) (lf 2056437))) (node (node (lf 84023517546408279848181766) (lf 128649974464519) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 105015777091763) (lf 9150404814656219037748) (lf 105015777091763) (lf 105015777091763)) (node (lf 66526963769429) (lf 1053952272424058952) (lf 66526963769429) (lf 66526963769429)) (node (lf 17249018049) (lf 134702926594110) (lf 17249018049) (lf 17249018049))) (node (node (lf 12684894349) (lf 1117018059967332363) (lf 12684894349) (lf 12684894349)) (node (lf 106115691372719) (lf 9150639001836842729524) (lf 106115691372719) (lf 106115691372719)) (node (lf 123160269373654) (lf 9150621011627589025888) (lf 123160269373654) (lf 123160269373654)) (node (lf 3227943) (lf 1071957875511640072) (lf 3227943) (lf 3227943)))) (node (node (node (lf 188423) (lf 3441003) (lf 972878684917268506) (lf 188423)) (node (lf 10847144912193109417990) (lf 8043744270026546003992) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 119311039013001) (lf 1026930672914726970) (lf 119311039013001) (lf 119311039013001)) (node (lf 1630361895557480490) (lf 1130514567077117972) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 82209907429036952849055752) (lf 1053936880133685292) (lf 999917876880851032) (lf 82209907429036952849055752)) (node (lf 11745452199) (lf 864785694911365164) (lf 11745452199) (lf 11745452199)) (node (lf 6107603027) (lf 9150566950839874437184) (lf 6107603027) (lf 6107603027)) (node (lf 2007269) (lf 1103496268921569316) (lf 2007269) (lf 2007269))) (node (node (lf 48930482233367) (lf 1035933474257109003) (lf 48930482233367) (lf 48930482233367)) (node (lf 9076653869361651826838) (lf 8265006135112823734324) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 136904298930377) (lf 1035951066443415636) (lf 136904298930377) (lf 136904298930377)) (node (lf 3547567) (lf 1130522266477199422) (lf 3547567) (lf 3547567))) (node (node (lf 6375858207) (lf 7084324427007554584600) (lf 6375858207) (lf 6375858207)) (node (lf 869299194305118368) (lf 7896071254737473241142) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 141302345490641) (lf 1103463281693196296) (lf 141302345490641) (lf 141302345490641)) (node (lf 3244337) (lf 6272559594774731063308) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1138699) (lf 3424633) (lf 972878685588357156) (lf 1138699)) (node (lf 101166211170440) (lf 8634103130781108699160) (lf 101166211170440) (lf 101166211170440)) (node (lf 129207314768067) (lf 117656200593466) (lf 129207314768067) (lf 129207314768067)) (node (lf 15906676909) (lf 1130507970141470742) (lf 15906676909) (lf 15906676909))) (node (node (lf 10403094675) (lf 1053941275965161483) (lf 10403094675) (lf 10403094675)) (node (lf 3959857203) (lf 1116987273641623596) (lf 3959857203) (lf 3959857203)) (node (lf 48933972254741) (lf 1116998269160849472) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577781975) (lf 1130522264866586662) (lf 16577781975) (lf 16577781975))) (node (node (lf 119307280507017) (lf 117653516222471) (lf 119307280507017) (lf 119307280507017)) (node (lf 16711622837) (lf 981883680853753908) (lf 16711622837) (lf 16711622837)) (node (lf 52232909840411) (lf 9150566962934502342742) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260687) (lf 1103512764549021776) (lf 3260687) (lf 3260687))) (node (node (lf 123708011454617) (lf 8633886957998994522136) (lf 123708011454617) (lf 123708011454617)) (node (lf 14161633475) (lf 900819989488533558) (lf 14161633475) (lf 14161633475)) (node (lf 7181459523) (lf 1103486371437723656) (lf 7181459523) (lf 7181459523)) (node (lf 3473723) (lf 7010528436916257636364) (lf 3473723) (lf 3473723)))))) (node (node (node (node (node (lf 286725) (lf 3375425) (lf 936849886958714892) (lf 286725)) (node (lf 2885984291) (lf 819738700702728216) (lf 2885984291) (lf 2885984291)) (node (lf 11953940559313576148996) (lf 1035927976699134006) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15369789635) (lf 1130517864806744072) (lf 15369789635) (lf 15369789635))) (node (node (lf 1155211) (lf 3219847) (lf 828755801064947750) (lf 1155211)) (node (lf 58827831877675) (lf 1035911485635477528) (lf 58827831877675) (lf 58827831877675)) (node (lf 15906463941) (lf 119855223881786) (lf 15906463941) (lf 15906463941)) (node (lf 7449960527) (lf 1130522263792844822) (lf 7449960527) (lf 7449960527))) (node (node (lf 14161207443) (lf 100059450884107) (lf 14161207443) (lf 14161207443)) (node (lf 12148170915) (lf 963864886713696300) (lf 12148170915) (lf 12148170915)) (node (lf 12618104422856315822162) (lf 1053952271081701448) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 8121147481) (lf 134702523826218) (lf 8121147481) (lf 8121147481))) (node (node (lf 119307280490633) (lf 125351037140999) (lf 119307280490633) (lf 119307280490633)) (node (lf 16711622809) (lf 1116991671688134708) (lf 16711622809) (lf 16711622809)) (node (lf 1126021967331868874) (lf 8486529212276024311894) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3195157) (lf 1130534363252768862) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1335443) (lf 3178833) (lf 936849887495585812) (lf 1335443)) (node (lf 29140078338053) (lf 1116976278525132824) (lf 29140078338053) (lf 29140078338053)) (node (lf 15503909059) (lf 8486511180285328752694) (lf 15503909059) (lf 15503909059)) (node (lf 1099004218327990436) (lf 137998104920076) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 253969) (lf 900803493189844999) (lf 936849888971980842) (lf 253969)) (node (lf 26941055131685) (lf 819749694074175532) (lf 26941055131685) (lf 26941055131685)) (node (lf 6375989323) (lf 900825484228100160) (lf 6375989323) (lf 6375989323)) (node (lf 7449747505) (lf 1130534358689366042) (lf 7449747505) (lf 7449747505))) (node (node (lf 99516071190661) (lf 105557411708939) (lf 99516071190661) (lf 99516071190661)) (node (lf 9002857885867424759972) (lf 1116987274044571692) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 53332287348821) (lf 8634085142770878251080) (lf 53332287348821) (lf 53332287348821)) (node (lf 2105533) (lf 134703328297008) (lf 2105533) (lf 2105533))) (node (node (lf 10404369013426501148682) (lf 1117012562409111563) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 1564735) (lf 8486511179185817124916) (lf 1564735) (lf 1564735)) (node (lf 69825364418639) (lf 8634112174264247173210) (lf 69825364418639) (lf 69825364418639)) (node (lf 3326235) (lf 738665108900970504) (lf 3326235) (lf 3326235)))) (node (node (node (lf 10000343173) (lf 3277151) (lf 972859988790083606) (lf 10000343173)) (node (lf 12148056197) (lf 8486403077401597247512) (lf 12148056197) (lf 12148056197)) (node (lf 5436416009) (lf 963875879145439290) (lf 5436416009) (lf 5436416009)) (node (lf 843849) (lf 1130493676355878932) (lf 843849) (lf 843849))) (node (node (lf 1187857) (lf 810742500255236140) (lf 972881985465417790) (lf 1187857)) (node (lf 1433647) (lf 1026915279751823404) (lf 1433647) (lf 1433647)) (node (lf 12396644407632502259728) (lf 105561572671552) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2023651) (lf 1130525562998865952) (lf 2023651) (lf 2023651))) (node (node (lf 118209782145171) (lf 136348770959418) (lf 118209782145171) (lf 118209782145171)) (node (lf 101717107859607) (lf 981883680853540916) (lf 101717107859607) (lf 101717107859607)) (node (lf 66526963769417) (lf 1035945568885194836) (lf 66526963769417) (lf 66526963769417)) (node (lf 3195139) (lf 138002669437008) (lf 3195139) (lf 3195139))) (node (node (lf 103364428988556) (lf 1117019159478976523) (lf 103364428988556) (lf 103364428988556)) (node (lf 12819284142) (lf 100061195747382) (lf 12819284142) (lf 12819284142)) (node (lf 6510338137) (lf 8634112179761805312100) (lf 6510338137) (lf 6510338137)) (node (lf 3195179) (lf 7674728314962298044424) (lf 3195179) (lf 3195179)))) (node (node (node (lf 9740205138888510980100) (lf 3375473) (lf 855771894291759136) (lf 9740205138888510980100)) (node (lf 15503581351) (lf 9150548914451132366872) (lf 15503581351) (lf 15503581351)) (node (lf 58829979607107) (lf 119852807913530) (lf 58829979607107) (lf 58829979607107)) (node (lf 131407411765419) (lf 1103512760522489876) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 14026940553) (lf 94567329153068) (lf 8781560010671462629438) (lf 14026940553)) (node (lf 16040583343) (lf 8412616112101741101100) (lf 16040583343) (lf 16040583343)) (node (lf 14698602707) (lf 9150593972437638709312) (lf 14698602707) (lf 14698602707)) (node (lf 8121147479) (lf 1130496976098770982) (lf 8121147479) (lf 8121147479))) (node (node (lf 48930482233353) (lf 1116998268757737483) (lf 48930482233353) (lf 48930482233353)) (node (lf 136901614297269) (lf 864790092957876276) (lf 136901614297269) (lf 136901614297269)) (node (lf 1008925627905540248) (lf 1053967664244621396) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3260681) (lf 1130525565414785092) (lf 3260681) (lf 3260681))) (node (node (lf 10625612834976808763408) (lf 8264916047727113371672) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 1153027620096901280) (lf 8633941017687197483062) (lf 1153027620096901280) (lf 1153027620096901280)) (node (lf 141302345441441) (lf 1103469878763061256) (lf 141302345441441) (lf 141302345441441)) (node (lf 3424565) (lf 7453151215494289850380) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 286731) (lf 3506497) (lf 675621311187435540) (lf 286731)) (node (lf 11208532131) (lf 8486322012608304431128) (lf 11208532131) (lf 11208532131)) (node (lf 15369543875) (lf 8265105215404137693238) (lf 15369543875) (lf 15369543875)) (node (lf 15504007331) (lf 1103512759717183496) (lf 15504007331) (lf 15504007331))) (node (node (lf 1155085) (lf 3408255) (lf 882806693175001126) (lf 1155085)) (node (lf 90068884532267570048622602) (lf 6715425585324827770924) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14027366541) (lf 1117015860944044090) (lf 14027366541) (lf 14027366541)) (node (lf 69826438324303) (lf 1130493676758532122) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1220629) (lf 100061195714571) (lf 1220629) (lf 1220629)) (node (lf 819754100241744018) (lf 9150566939844758159404) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 14564384979) (lf 8265105225299742343240) (lf 14564384979) (lf 14564384979)) (node (lf 1153058410315284696) (lf 1103489672254357546) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 119309428072601) (lf 128649974677515) (lf 119309428072601) (lf 119309428072601)) (node (lf 32439015923739) (lf 8412679166894570913844) (lf 32439015923739) (lf 32439015923739)) (node (lf 794715) (lf 9150621006130030886998) (lf 794715) (lf 794715)) (node (lf 3162391) (lf 630578717843881992) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1089541) (lf 3391829) (lf 7674701299961603538964) (lf 1089541)) (node (lf 10773348927599370608674) (lf 7896071238244798824472) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 126458200129730) (lf 8486529194683838267446) (lf 126458200129730) (lf 126458200129730)) (node (lf 6913024039) (lf 1130511268005314572) (lf 6913024039) (lf 6913024039))) (node (node (lf 253959) (lf 981868290979348504) (lf 7674701312056231444522) (lf 253959)) (node (lf 1351106279510458404) (lf 7896026213243641315372) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1712335) (lf 8412616123096857378880) (lf 1712335) (lf 1712335)) (node (lf 974931) (lf 134700912214048) (lf 974931) (lf 974931))) (node (node (lf 30238247673875) (lf 5637619723) (lf 30238247673875) (lf 30238247673875)) (node (lf 1499191) (lf 819754093865517108) (lf 1499191) (lf 1499191)) (node (lf 53332287348809) (lf 8634103157169387765832) (lf 53332287348809) (lf 53332287348809)) (node (lf 1153058959936815292) (lf 138002668585008) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 10805797013) (lf 1026943867054456843) (lf 10805797013) (lf 10805797013)) (node (lf 35738356211743) (lf 8486529193584326639668) (lf 35738356211743) (lf 35738356211743)) (node (lf 105785658228184424395685918) (lf 1053962168028708954) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3277089) (lf 855758700152225800) (lf 3277089) (lf 3277089)))) (node (node (node (lf 11074117765) (lf 3195235) (lf 7674701301061115166742) (lf 11074117765)) (node (lf 125905692565637) (lf 963853888913047576) (lf 125905692565637) (lf 125905692565637)) (node (lf 13490495625) (lf 1035933474257109050) (lf 13490495625) (lf 13490495625)) (node (lf 1925227) (lf 134700106907668) (lf 1925227) (lf 1925227))) (node (node (lf 5435957261) (lf 900814488306286599) (lf 936856486981271620) (lf 5435957261)) (node (lf 7449485359) (lf 7379562415175108132908) (lf 7449485359) (lf 7449485359)) (node (lf 15101206729) (lf 8634040102376557953088) (lf 15101206729) (lf 15101206729)) (node (lf 2056403) (lf 134701180649508) (lf 2056403) (lf 2056403))) (node (node (lf 117659959230615) (lf 105558753935371) (lf 117659959230615) (lf 117659959230615)) (node (lf 105015642841239) (lf 1053941275965210676) (lf 105015642841239) (lf 105015642841239)) (node (lf 103971162662587912732344344) (lf 1008926169741606996) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3260675) (lf 138004682702958) (lf 3260675) (lf 3260675))) (node (node (lf 4228128799) (lf 1117021359777448042) (lf 4228128799) (lf 4228128799)) (node (lf 175926223028256) (lf 1026920777309962294) (lf 175926223028256) (lf 175926223028256)) (node (lf 53332690018337) (lf 1053967665586847844) (lf 53332690018337) (lf 53332690018337)) (node (lf 3375405) (lf 7969930263337716285448) (lf 3375405) (lf 3375405)))) (node (node (node (lf 110511187370117) (lf 3359091) (lf 8781505950983259668512) (lf 110511187370117)) (node (lf 12416508069) (lf 8634058094784834912280) (lf 12416508069) (lf 12416508069)) (node (lf 99740291233317385788735498) (lf 128649974677562) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 9224444023324234301610) (lf 1130493676490096662) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1543675923) (lf 864790088797028363) (lf 8781623061066245931070) (lf 1543675923)) (node (lf 35737416605713) (lf 900814491930394668) (lf 35737416605713) (lf 35737416605713)) (node (lf 14698569875) (lf 9150611986836148224064) (lf 14698569875) (lf 14698569875)) (node (lf 8523800631) (lf 138001058676774) (lf 8523800631) (lf 8523800631))) (node (node (lf 84122774184073) (lf 109960491597896) (lf 84122774184073) (lf 84122774184073)) (node (lf 12416639129) (lf 8265042163909842763828) (lf 12416639129) (lf 12416639129)) (node (lf 1117015867454455960) (lf 1117019159478976596) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 3195149) (lf 1103500669518282826) (lf 3195149) (lf 3195149))) (node (node (lf 10805780625) (lf 774702707247513624) (lf 10805780625) (lf 10805780625)) (node (lf 1614019) (lf 7896107283534492270646) (lf 1614019) (lf 1614019)) (node (lf 1153045214564909216) (lf 1103473177297993736) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3359031) (lf 8781316788803793485836) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227973) (lf 720657307461222420) (lf 77978150488493595035746308)) (node (lf 11476983971) (lf 864774695634288664) (lf 11476983971) (lf 11476983971)) (node (lf 15369543813) (lf 963870384271835190) (lf 15369543813) (lf 15369543813)) (node (lf 1876069) (lf 1130485979237498892) (lf 1876069) (lf 1876069))) (node (node (lf 1206988890263601156) (lf 3539327) (lf 999900283486847014) (lf 1206988890263601156)) (node (lf 129204227498147) (lf 7896017206044386557996) (lf 129204227498147) (lf 129204227498147)) (node (lf 114362766885004) (lf 1117018059967332410) (lf 114362766885004) (lf 114362766885004)) (node (lf 131407344877774) (lf 137999044444186) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 46732801122309) (lf 1026920777309929483) (lf 46732801122309) (lf 46732801122309)) (node (lf 1387137825643986964) (lf 8634085127377715462188) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14564384919) (lf 9150548940839411433544) (lf 14564384919) (lf 14564384919)) (node (lf 1153058410180837560) (lf 1103500667370799146) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 7969822190145161576596) (lf 1026938369496236043) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1414162721943142426) (lf 963869284760207412) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1826911) (lf 8412724223781565628506) (lf 1826911) (lf 1826911)) (node (lf 3293463) (lf 675614714117668872) (lf 3293463) (lf 3293463)))) (node (node (node (lf 4630585349) (lf 3359063) (lf 7231844335302459260950) (lf 4630585349)) (node (lf 11611185315) (lf 8633941001194523066392) (lf 11611185315) (lf 11611185315)) (node (lf 48933703852101) (lf 8634112154473037873206) (lf 48933703852101) (lf 48933703852101)) (node (lf 16577847527) (lf 1103500665357533196) (lf 16577847527) (lf 16577847527))) (node (node (lf 81605370723245044590002182) (lf 1035911486507892760) (lf 114361557975088) (lf 81605370723245044590002182)) (node (lf 103915460059301) (lf 8633895976193365557292) (lf 103915460059301) (lf 103915460059301)) (node (lf 14966972619) (lf 900825487046672448) (lf 14966972619) (lf 14966972619)) (node (lf 679987) (lf 1130507970812559392) (lf 679987) (lf 679987))) (node (node (lf 84022336846697872777953286) (lf 125351036928011) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11437512784544503578662) (lf 8412535051706494795828) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 48934106505241) (lf 9150620998433449492552) (lf 48934106505241) (lf 48934106505241)) (node (lf 1720444884563509310) (lf 138003608223792) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 12684845205) (lf 123154631475296) (lf 12684845205) (lf 12684845205)) (node (lf 69823216705591) (lf 8634112153373526245428) (lf 69823216705591) (lf 69823216705591)) (node (lf 123710025162959) (lf 9150612004428334268512) (lf 123710025162959) (lf 123710025162959)) (node (lf 3227941) (lf 936849886690279432) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13221798021) (lf 3539301) (lf 828753601236353050) (lf 13221798021)) (node (lf 56628540203047) (lf 1053925882802634776) (lf 56628540203047) (lf 56628540203047)) (node (lf 119311039013061) (lf 109956800512058) (lf 119311039013061) (lf 119311039013061)) (node (lf 1630363545429098570) (lf 1103486372243030036) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 3288604689) (lf 1026915279751708683) (lf 972891881070067792) (lf 3288604689)) (node (lf 4228243495) (lf 8412580083304722071596) (lf 4228243495) (lf 4228243495)) (node (lf 1008921229322158224) (lf 8412697187890150195264) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1728691) (lf 1130507971080994852) (lf 1728691) (lf 1728691))) (node (node (lf 13745439023113) (lf 1008911878976176192) (lf 13745439023113) (lf 13745439023113)) (node (lf 9076653869361651925158) (lf 864790090139303988) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 136903762043081) (lf 1117012562409111636) (lf 136903762043081) (lf 136903762043081)) (node (lf 3449251) (lf 1103496270666399806) (lf 3449251) (lf 3449251))) (node (node (lf 6375596059) (lf 136348771008632) (lf 6375596059) (lf 6375596059)) (node (lf 106115691389089) (lf 100064014319670) (lf 106115691389089) (lf 106115691389089)) (node (lf 123710025179345) (lf 1117019159881777254) (lf 123710025179345) (lf 123710025179345)) (node (lf 3522861) (lf 5903624713299868942348) (lf 3522861) (lf 3522861)))) (node (node (node (lf 13490069641) (lf 3252619) (lf 855774093315014692) (lf 13490069641)) (node (lf 101166211170440) (lf 8486511163792654336024) (lf 101166211170440) (lf 101166211170440)) (node (lf 15772246211) (lf 1026938369496236090) (lf 15772246211) (lf 15772246211)) (node (lf 1941739) (lf 137998776008726) (lf 1941739) (lf 1941739))) (node (node (lf 5570224147) (lf 1008905279020367883) (lf 8191291225207982391364) (lf 5570224147)) (node (lf 11215908654132681342992) (lf 1026915279752036396) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 5704933397) (lf 1035933475868033088) (lf 5704933397) (lf 5704933397)) (node (lf 16712130791) (lf 1103496269055787046) (lf 16712130791) (lf 16712130791))) (node (node (lf 101715631349911) (lf 981894679258415176) (lf 101715631349911) (lf 101715631349911)) (node (lf 106115288703129) (lf 9150485879449511854132) (lf 106115288703129) (lf 106115288703129)) (node (lf 6107586635) (lf 136347898544212) (lf 6107586635) (lf 6107586635)) (node (lf 3162383) (lf 1103500669920936016) (lf 3162383) (lf 3162383))) (node (node (lf 15100813457) (lf 8264952076524132401176) (lf 15100813457) (lf 15100813457)) (node (lf 1663171) (lf 8486403093894271664182) (lf 1663171) (lf 1663171)) (node (lf 6913040483) (lf 137997836484616) (lf 6913040483) (lf 6913040483)) (node (lf 3359035) (lf 7010501415318493364236) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1597573) (lf 3195211) (lf 828753600833699860) (lf 1597573)) (node (lf 15235113123) (lf 981868287690752024) (lf 15235113123) (lf 15235113123)) (node (lf 15503794371) (lf 8634058111277509328950) (lf 15503794371) (lf 15503794371)) (node (lf 125909316706469) (lf 1130494775330652172) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 11610988677) (lf 819738704393715736) (lf 855777391849898026) (lf 11610988677)) (node (lf 1053937981860438154) (lf 8486313016404165951532) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1695823) (lf 126452293746746) (lf 1695823) (lf 1695823)) (node (lf 131407076245678) (lf 1130514567479771162) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 99516071190675) (lf 1116992771199516683) (lf 99516071190675) (lf 99516071190675)) (node (lf 99517816152213) (lf 1026915281496997932) (lf 99517816152213) (lf 99517816152213)) (node (lf 14967038103) (lf 9150566955237920948296) (lf 14967038103) (lf 14967038103)) (node (lf 2056429) (lf 16443179056) (lf 2056429) (lf 2056429))) (node (node (lf 1269787) (lf 1008926172627337306) (lf 1269787) (lf 1269787)) (node (lf 1581245) (lf 8634058110177997701172) (lf 1581245) (lf 1581245)) (node (lf 69825498701903) (lf 1008926171754922074) (lf 69825498701903) (lf 69825498701903)) (node (lf 3195163) (lf 7674539163777948139528) (lf 3195163) (lf 3195163)))) (node (node (node (lf 2483200005) (lf 3342681) (lf 765694403246637078) (lf 2483200005)) (node (lf 125906229436579) (lf 7896107267041817853976) (lf 125906229436579) (lf 125906229436579)) (node (lf 48933166948361) (lf 1053942376819408950) (lf 48933166948361) (lf 48933166948361)) (node (lf 843877) (lf 1130488178797658132) (lf 843877) (lf 843877))) (node (node (lf 1433739) (lf 1116976278524854283) (lf 972891874627551280) (lf 1433739)) (node (lf 1062944631225090188) (lf 900814488306401324) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16040845519) (lf 1026926274868314176) (lf 16040845519) (lf 16040845519)) (node (lf 2007267) (lf 1103496268653133856) (lf 2007267) (lf 2007267))) (node (node (lf 84023517546408279781031942) (lf 128649974464523) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 101717107957927) (lf 819754096684089396) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332287332377) (lf 1117002667207360584) (lf 53332287332377) (lf 53332287332377)) (node (lf 17248821441) (lf 138001461477438) (lf 17248821441) (lf 17248821441))) (node (node (lf 12684796045) (lf 1117018061242564708) (lf 12684796045) (lf 12684796045)) (node (lf 105565935550638) (lf 1053941277307781172) (lf 105565935550638) (lf 105565935550638)) (node (lf 123160269373646) (lf 1035951068054077536) (lf 123160269373646) (lf 123160269373646)) (node (lf 3260711) (lf 7674701293364533772296) (lf 3260711) (lf 3260711)))) (node (node (node (lf 319495) (lf 3457387) (lf 999900282681540634) (lf 319495)) (node (lf 88859811120685952352403462) (lf 8265105198911463276568) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 972891882211803272) (lf 1035937872303685690) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 131407546245347) (lf 1103496267847827476) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 9731940489) (lf 1116987273641295879) (lf 1071975470918910040) (lf 9731940489)) (node (lf 12819226795) (lf 900814489111822380) (lf 12819226795) (lf 12819226795)) (node (lf 6107619411) (lf 981890280339488832) (lf 6107619411) (lf 6107619411)) (node (lf 2007221) (lf 1103500666968145956) (lf 2007221) (lf 2007221))) (node (node (lf 48929945346057) (lf 1053947873035026439) (lf 48929945346057) (lf 48929945346057)) (node (lf 9076653868811560468630) (lf 8412580087702768582708) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123709622395033) (lf 1053965465221333076) (lf 123709622395033) (lf 123709622395033)) (node (lf 3383707) (lf 1130525565012131902) (lf 3383707) (lf 3383707))) (node (node (lf 1318945) (lf 7379472332187444281368) (lf 1318945) (lf 1318945)) (node (lf 1153027620231151800) (lf 8043645207327418089526) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 123710025113761) (lf 1130484879457419272) (lf 123710025113761) (lf 123710025113761)) (node (lf 3260721) (lf 666609713886167052) (lf 3260721) (lf 3260721)))) (node (node (node (lf 106507) (lf 3449251) (lf 1071957877390688292) (lf 106507)) (node (lf 12349390984) (lf 9150611964845915668504) (lf 12349390984) (lf 12349390984)) (node (lf 8634058124478159274122) (lf 1008926169741606970) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1941677) (lf 1103489670912180246) (lf 1941677) (lf 1941677))) (node (node (lf 12013707411) (lf 1053941278180196404) (lf 12013707411) (lf 12013707411)) (node (lf 3959873587) (lf 94566456393772) (lf 3959873587) (lf 3959873587)) (node (lf 5704818709) (lf 963880277192114248) (lf 5704818709) (lf 5704818709)) (node (lf 16577781943) (lf 1130525563401519142) (lf 16577781943) (lf 16577781943))) (node (node (lf 119309428007063) (lf 117653516222475) (lf 119309428007063) (lf 119309428007063)) (node (lf 136901614280857) (lf 1008905279020630068) (lf 136901614280857) (lf 136901614280857)) (node (lf 122610245066955) (lf 981902374967394390) (lf 122610245066955) (lf 122610245066955)) (node (lf 3293455) (lf 1130534362313244752) (lf 3293455) (lf 3293455))) (node (node (lf 123708011454609) (lf 9150395792063801491480) (lf 123708011454609) (lf 123708011454609)) (node (lf 15235375299) (lf 963870381587464246) (lf 15235375299) (lf 15235375299)) (node (lf 7181459491) (lf 1130507969201946632) (lf 7181459491) (lf 7181459491)) (node (lf 3522875) (lf 7969759128750899150860) (lf 3522875) (lf 3522875)))))) (node (node (node (node (node (lf 548869) (lf 3408193) (lf 972878683977744396) (lf 548869)) (node (lf 2886000675) (lf 7896026202248525037592) (lf 2886000675) (lf 2886000675)) (node (lf 97926681115941660810297348) (lf 1053942375477051446) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15369789603) (lf 1103500665089097736) (lf 15369789603) (lf 15369789603))) (node (node (lf 1269899) (lf 3416479) (lf 101166210220070) (lf 1269899)) (node (lf 58827831894059) (lf 9150638986443679940632) (lf 58827831894059) (lf 58827831894059)) (node (lf 13624713357) (lf 1026943867054456890) (lf 13624713357) (lf 13624713357)) (node (lf 8523735143) (lf 1130525562327777302) (lf 8523735143) (lf 8523735143))) (node (node (lf 12013756563) (lf 100064886734902) (lf 12013756563) (lf 12013756563)) (node (lf 12148170899) (lf 8265123224305089069100) (lf 12148170899) (lf 12148170899)) (node (lf 103367511432038939215151126) (lf 1117002666804412488) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 206716307161176) (lf 138001058709546) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 119309428007061) (lf 125351037141003) (lf 119309428007061) (lf 119309428007061)) (node (lf 9150449853405433594008) (lf 98964502904884) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 1126021967331868826) (lf 8634103164865969160278) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3227925) (lf 5460866824533992112136) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1597587) (lf 3244369) (lf 972878684514615316) (lf 1597587)) (node (lf 55528894341157) (lf 83571339903000) (lf 55528894341157) (lf 55528894341157)) (node (lf 15503909071) (lf 8634085132875273601078) (lf 15503909071) (lf 15503909071)) (node (lf 9003074083391570215076) (lf 134702523580428) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 385041) (lf 900803493189845003) (lf 972878685991010346) (lf 385041)) (node (lf 26941055131661) (lf 7084369473998944649260) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449731147) (lf 7896107289032050409536) (lf 7449731147) (lf 7449731147)) (node (lf 663601) (lf 1130493677161185312) (lf 663601) (lf 663601))) (node (node (lf 12147925125) (lf 105562444922938) (lf 12147925125) (lf 12147925125)) (node (lf 9002857885867424759956) (lf 819754092120686644) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 48934106603593) (lf 9150593976835685220424) (lf 48934106603593) (lf 48934106603593)) (node (lf 2007277) (lf 138001863180336) (lf 2007277) (lf 2007277))) (node (node (lf 85232590957989897410068490) (lf 1117012563684425818) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 35738356244535) (lf 8634085131775761973300) (lf 35738356244535) (lf 35738356244535)) (node (lf 69825364418591) (lf 9150621008329054142554) (lf 69825364418591) (lf 69825364418591)) (node (lf 3178785) (lf 828753600028393480) (lf 3178785) (lf 3178785)))) (node (node (node (lf 11074084997) (lf 3293535) (lf 855785094336987158) (lf 11074084997)) (node (lf 15369412773) (lf 8633977029991542095896) (lf 15369412773) (lf 15369412773)) (node (lf 5973286921) (lf 981890277923356730) (lf 5973286921) (lf 5973286921)) (node (lf 991333) (lf 1130494775867523092) (lf 991333) (lf 991333))) (node (node (lf 1140957193) (lf 819749693805658123) (lf 999903583229689918) (lf 1140957193)) (node (lf 3288719403) (lf 1053936877918699564) (lf 3288719403) (lf 3288719403)) (node (lf 14027448521) (lf 8043744292016778559552) (lf 14027448521) (lf 14027448521)) (node (lf 2023635) (lf 1130534359092019232) (lf 2023635) (lf 2023635))) (node (node (lf 100065759912082) (lf 8456192011) (lf 100065759912082) (lf 100065759912082)) (node (lf 135802102669479) (lf 1008905279020417076) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332287234073) (lf 1053959967663112276) (lf 53332287234073) (lf 53332287234073)) (node (lf 3219847) (lf 134704671424600) (lf 3219847) (lf 3219847))) (node (node (lf 103364831641740) (lf 1117019160754192486) (lf 103364831641740) (lf 103364831641740)) (node (lf 1581121) (lf 963870381587251254) (lf 1581121) (lf 1581121)) (node (lf 6510338129) (lf 9150621013826612281444) (lf 6510338129) (lf 6510338129)) (node (lf 3244331) (lf 7969876220142187741192) (lf 3244331) (lf 3244331)))) (node (node (node (lf 9740205143286557491204) (lf 3408241) (lf 936849888300892192) (lf 9740205143286557491204)) (node (lf 15503646887) (lf 8265123213309972791320) (lf 15503646887) (lf 15503646887)) (node (lf 12175256455500754599946) (lf 123151745450042) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 129207851638955) (lf 1130534358286712852) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 14027071633) (lf 819754091852234763) (lf 7969930293024530235454) (lf 14027071633)) (node (lf 1071961176664260774) (lf 8486403088396713525292) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 14430134467) (lf 1008911878103760960) (lf 14430134467) (lf 14430134467)) (node (lf 8121147447) (lf 134701314867238) (lf 8121147447) (lf 8121147447))) (node (node (lf 10330573011789929414664) (lf 1116998270033264704) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 12953526455) (lf 900818887158333492) (lf 12953526455) (lf 12953526455)) (node (lf 1117015867454570648) (lf 1117018059967332436) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 3293449) (lf 1103512763743715396) (lf 3293449) (lf 3293449))) (node (node (lf 10625756950164884619280) (lf 8412490000317058220056) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 1597507) (lf 9150449851752004452406) (lf 1597507) (lf 1597507)) (node (lf 141302345375905) (lf 1130491476527284232) (lf 141302345375905) (lf 141302345375905)) (node (lf 3473717) (lf 7674512144379207122956) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 286739) (lf 3522881) (lf 828744804740546580) (lf 286739)) (node (lf 11476967587) (lf 8633895965198249279512) (lf 11476967587) (lf 11476967587)) (node (lf 15369576645) (lf 8412679167994082541622) (lf 15369576645) (lf 15369576645)) (node (lf 15772442819) (lf 1130534357481406472) (lf 15772442819) (lf 15772442819))) (node (node (lf 9887652990688889487364) (lf 3441023) (lf 909828290939273254) (lf 9887652990688889487364)) (node (lf 90068884532267569981440010) (lf 7084360466799689891884) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 15906513037) (lf 123153758814266) (lf 15906513037) (lf 15906513037)) (node (lf 110621361574202983892762670) (lf 1130494776270176282) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 29138736029715) (lf 100064886947894) (lf 29138736029715) (lf 29138736029715)) (node (lf 1482805) (lf 981879285223211052) (lf 1482805) (lf 1482805)) (node (lf 14967054551) (lf 8412679177889687191624) (lf 14967054551) (lf 14967054551)) (node (lf 1153058410315284664) (lf 1130514568553513002) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 119309428007049) (lf 136347495596043) (lf 119309428007049) (lf 119309428007049)) (node (lf 1414164371814629418) (lf 8486466143189543338036) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 745557) (lf 1035945570495938646) (lf 745557) (lf 745557)) (node (lf 3211543) (lf 666607514862911496) (lf 3211543) (lf 3211543)))) (node (node (node (lf 872488965) (lf 3473749) (lf 7969849205141493235732) (lf 872488965)) (node (lf 10773348923200854310916) (lf 8043645190834743672856) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 126458200178888) (lf 8634103147273783115830) (lf 126458200178888) (lf 126458200178888)) (node (lf 7449927719) (lf 1130514566540247052) (lf 7449927719) (lf 7449927719))) (node (node (lf 385055) (lf 1026904284635267083) (lf 7969849217236121141290) (lf 385055)) (node (lf 1351106279510458380) (lf 8043600165833586163756) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 14966989007) (lf 8486403099391829803072) (lf 14966989007) (lf 14966989007)) (node (lf 974899) (lf 137999447097376) (lf 974899) (lf 974899))) (node (node (lf 30238650343447) (lf 9328820282) (lf 30238650343447) (lf 30238650343447)) (node (lf 30239992635415) (lf 7896026217641687826484) (lf 30239992635415) (lf 30239992635415)) (node (lf 66526963769431) (lf 9150611991234194735176) (lf 66526963769431) (lf 66526963769431)) (node (lf 69826438225983) (lf 134704670638128) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10805797005) (lf 1026943869671735392) (lf 10805797005) (lf 10805797005)) (node (lf 69823350956087) (lf 8634103146174271488052) (lf 69823350956087) (lf 69823350956087)) (node (lf 105785658223678075989245982) (lf 1117012562812010586) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3326241) (lf 936823494652854280) (lf 3326241) (lf 3326241)))) (node (node (node (lf 13221601413) (lf 3342691) (lf 7969849206241004863510) (lf 13221601413)) (node (lf 125906229436549) (lf 1008889885857841176) (lf 125906229436549) (lf 125906229436549)) (node (lf 14564335817) (lf 1053947873035026490) (lf 14564335817) (lf 14564335817)) (node (lf 61030076801067) (lf 137998641790996) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 2214731785) (lf 94563637493771) (lf 999906881764573252) (lf 2214731785)) (node (lf 3154468903) (lf 864785692092792876) (lf 3154468903) (lf 3154468903)) (node (lf 14027399313) (lf 9150548936441364922432) (lf 14027399313) (lf 14027399313)) (node (lf 2056371) (lf 137999715532836) (lf 2056371) (lf 2056371))) (node (node (lf 117659959222418) (lf 105562445086784) (lf 117659959222418) (lf 117659959222418)) (node (lf 105015642742935) (lf 1116991671687921716) (lf 105015642742935) (lf 105015642742935)) (node (lf 123709622509769) (lf 1026940568519524436) (lf 123709622509769) (lf 123709622509769)) (node (lf 3285391) (lf 1103489673596534846) (lf 3285391) (lf 3285391))) (node (node (lf 6375612447) (lf 128651317035019) (lf 6375612447) (lf 6375612447)) (node (lf 1441187619047604256) (lf 1035927976698921014) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 53332689952801) (lf 1117018060370149476) (lf 53332689952801) (lf 53332689952801)) (node (lf 3391789) (lf 8191291192222633558024) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13490004101) (lf 3391859) (lf 828753601907441700) (lf 13490004101)) (node (lf 11208532105) (lf 9150566928849641881624) (lf 11208532105) (lf 11208532105)) (node (lf 14698537163) (lf 136347495596090) (lf 14698537163) (lf 14698537163)) (node (lf 9224435015574619766954) (lf 1130494776001740822) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 1812111379) (lf 900818886352863243) (lf 8781650082664010203198) (lf 1812111379)) (node (lf 4362477613) (lf 963864884029325356) (lf 4362477613) (lf 4362477613)) (node (lf 5973385299) (lf 1026926276613275712) (lf 5973385299) (lf 5973385299)) (node (lf 7986798679) (lf 1130507971215212582) (lf 7986798679) (lf 7986798679))) (node (node (lf 101715094462613) (lf 963880277192015879) (lf 101715094462613) (lf 101715094462613)) (node (lf 16711622839) (lf 8412616116499787612212) (lf 16711622839) (lf 16711622839)) (node (lf 1794139) (lf 126452293746772) (lf 1794139) (lf 1794139)) (node (lf 3244301) (lf 1130522267282505802) (lf 3244301) (lf 3244301))) (node (node (lf 12953329817) (lf 7379508360984463310872) (lf 12953329817) (lf 12953329817)) (node (lf 13624713411) (lf 8043681236124437119030) (lf 13624713411) (lf 13624713411)) (node (lf 1153045214564843680) (lf 1130494775062216712) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3408183) (lf 6051207673089068548108) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1138821) (lf 3260741) (lf 7231844334202947633172) (lf 1138821)) (node (lf 12013854883) (lf 900803493190123544) (lf 12013854883) (lf 12013854883)) (node (lf 1026930679425286276) (lf 8265123229802647207990) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 6778806309) (lf 1130488178260787212) (lf 6778806309) (lf 6778806309))) (node (node (lf 11611021453) (lf 774702701744422919) (lf 1071957877524906022) (lf 11611021453)) (node (lf 129204361715875) (lf 8043591158634331406380) (lf 129204361715875) (lf 129204361715875)) (node (lf 129756332376204) (lf 125352782102586) (lf 129756332376204) (lf 129756332376204)) (node (lf 131407344877742) (lf 138001058578458) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 10182836929063844724740) (lf 1035927976698888203) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 169328347742228) (lf 9150593961442522431532) (lf 169328347742228) (lf 169328347742228)) (node (lf 14967038163) (lf 963880279876485192) (lf 14967038163) (lf 14967038163)) (node (lf 2056427) (lf 1130522265135022122) (lf 2056427) (lf 2056427))) (node (node (lf 7969822186296669536392) (lf 1035945568885194759) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 11584834533905444192282) (lf 8265123228703135580212) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 53332690034775) (lf 8486511200076538052698) (lf 53332690034775) (lf 53332690034775)) (node (lf 3490073) (lf 828744803935240200) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1409392645) (lf 3408215) (lf 6272631657866327261206) (lf 1409392645)) (node (lf 12148056227) (lf 9150449835259330035736) (lf 12148056227) (lf 12148056227)) (node (lf 5436416069) (lf 9150620988537844842550) (lf 5436416069) (lf 5436416069)) (node (lf 16040911015) (lf 1130525561656688652) (lf 16040911015) (lf 16040911015))) (node (node (lf 1187979) (lf 1053925882802143243) (lf 118759604551728) (lf 1187979)) (node (lf 95119232770189) (lf 9150404810258172526636) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040714443) (lf 963875879145603136) (lf 16040714443) (lf 16040714443)) (node (lf 1666396739890462770) (lf 1103489671583268896) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 84023517438318590189256710) (lf 125353654517818) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11437512784544503578646) (lf 8486322028001467220020) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 66526426882073) (lf 1035937873914544200) (lf 66526426882073) (lf 66526426882073)) (node (lf 1720444884026638398) (lf 134706147213360) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 12684845197) (lf 1035953265466703883) (lf 12684845197) (lf 12684845197)) (node (lf 69823216705567) (lf 9150620987438333214772) (lf 69823216705567) (lf 69823216705567)) (node (lf 122610245099727) (lf 1026943868799320160) (lf 122610245099727) (lf 122610245099727)) (node (lf 3162407) (lf 972878683709308936) (lf 3162407) (lf 3162407)))) (node (node (node (lf 7231862348606289805445) (lf 3359083) (lf 882806692369694746) (lf 7231862348606289805445)) (node (lf 10846928735012479320070) (lf 1116976278525345816) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 114912455598217) (lf 963880277192015930) (lf 114912455598217) (lf 114912455598217)) (node (lf 1630363545429098538) (lf 1130507970007253012) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 5436088337) (lf 1026915282369413164) (lf 999913478834339920) (lf 5436088337)) (node (lf 7449468967) (lf 8633941012189639344172) (lf 7449468967) (lf 7449468967)) (node (lf 1728595) (lf 8486484164185122619456) (lf 1728595) (lf 1728595)) (node (lf 9224480056518695862450) (lf 1103489671851704356) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 48929945346069) (lf 1026926274868150283) (lf 48929945346069) (lf 48929945346069)) (node (lf 9076653869361651925142) (lf 7896071253637961613364) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 119311441666201) (lf 119855223881812) (lf 119311441666201) (lf 119311441666201)) (node (lf 3482023) (lf 1130517868430622782) (lf 3482023) (lf 3482023))) (node (node (lf 4228112407) (lf 6715389545532692463640) (lf 4228112407) (lf 4228112407)) (node (lf 141300197744801) (lf 7379562420672666271798) (lf 141300197744801) (lf 141300197744801)) (node (lf 141302345490649) (lf 1117021358905032810) (lf 141302345490649) (lf 141302345490649)) (node (lf 3178801) (lf 6051198665889813790732) (lf 3178801) (lf 3178801)))) (node (node (node (lf 13490135177) (lf 3375481) (lf 972867685371478052) (lf 13490135177)) (node (lf 12349391012) (lf 9150593950447406153752) (lf 12349391012) (lf 12349391012)) (node (lf 15772377291) (lf 1035945568885194810) (lf 15772377291) (lf 15772377291)) (node (lf 15906726061) (lf 134702523662358) (lf 15906726061) (lf 15906726061))) (node (node (lf 5570256915) (lf 1026919677798285323) (lf 8781623070961850581072) (lf 5570256915)) (node (lf 1466419) (lf 1035922479140995116) (lf 1466419) (lf 1466419)) (node (lf 5973385285) (lf 9150639008433912496192) (lf 5973385285) (lf 5973385285)) (node (lf 16712130775) (lf 1130517866820010022) (lf 16712130775) (lf 16712130775))) (node (node (lf 119307817394327) (lf 1035937872303685639) (lf 119307817394327) (lf 119307817394327)) (node (lf 136902151184565) (lf 900818889976905780) (lf 136902151184565) (lf 136902151184565)) (node (lf 6107586587) (lf 8412697199984778100822) (lf 6107586587) (lf 6107586587)) (node (lf 3211535) (lf 1130522267685158992) (lf 3211535) (lf 3211535))) (node (node (lf 15101075617) (lf 8412526029114077249560) (lf 15101075617) (lf 15101075617)) (node (lf 1728707) (lf 8633977046484216512566) (lf 1728707) (lf 1728707)) (node (lf 7181475939) (lf 134702523547656) (lf 7181475939) (lf 7181475939)) (node (lf 3391803) (lf 7969732107153134878732) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1204363) (lf 3244363) (lf 765693303735009300) (lf 1204363)) (node (lf 8338730055520019054755) (lf 1026904284635545624) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14430101705) (lf 9150566945342316298294) (lf 14430101705) (lf 14430101705)) (node (lf 130307497435301) (lf 1103475376589717516) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 1155205) (lf 83566776221707) (lf 972870983906361386) (lf 1155205)) (node (lf 1053936882281627786) (lf 8633886968994110799916) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 5436465227) (lf 1117021358502264890) (lf 5436465227) (lf 5436465227)) (node (lf 1076488969238724782) (lf 1130517866014703642) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 12147925139) (lf 1116992772475125814) (lf 12147925139) (lf 12147925139)) (node (lf 103916265447589) (lf 9150620983040286703660) (lf 103916265447589) (lf 103916265447589)) (node (lf 16577650839) (lf 981894678385999944) (lf 16577650839) (lf 16577650839)) (node (lf 2056381) (lf 16845832240) (lf 2056381) (lf 2056381))) (node (node (lf 50031738740763) (lf 1026940571136852058) (lf 50031738740763) (lf 50031738740763)) (node (lf 12685058221) (lf 9150566944242804670516) (lf 12685058221) (lf 12685058221)) (node (lf 69825364451415) (lf 8486529214475047567450) (lf 69825364451415) (lf 69825364451415)) (node (lf 3244315) (lf 720650710391455752) (lf 3244315) (lf 3244315)))) (node (node (node (lf 4630683653) (lf 3178845) (lf 7010528442413815775254) (lf 4630683653)) (node (lf 12148121765) (lf 8043681219631762702360) (lf 12148121765) (lf 12148121765)) (node (lf 4899512329) (lf 1116992771602710582) (lf 4899512329) (lf 4899512329)) (node (lf 8121016421) (lf 1103469879568367636) (lf 8121016421) (lf 8121016421))) (node (node (lf 1695883) (lf 1116976279800709144) (lf 999913472794427440) (lf 1695883)) (node (lf 1062952877763674252) (lf 94563637608492) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1712209) (lf 1035933474257272896) (lf 1712209) (lf 1712209)) (node (lf 2007251) (lf 1130517866417356832) (lf 2007251) (lf 2007251))) (node (node (lf 100615582834835) (lf 128652189450298) (lf 100615582834835) (lf 100615582834835)) (node (lf 101717107957911) (lf 864790088797077556) (lf 101717107957911) (lf 101717107957911)) (node (lf 66526426865737) (lf 981902372551442516) (lf 66526426865737) (lf 66526426865737)) (node (lf 141303889002688) (lf 134703329247300) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 87971266199692) (lf 125352782102539) (lf 87971266199692) (lf 87971266199692)) (node (lf 12886466742) (lf 1116991672091082804) (lf 12886466742) (lf 12886466742)) (node (lf 123160269340878) (lf 9150639026026098540640) (lf 123160269340878) (lf 123160269340878)) (node (lf 3309863) (lf 7969849198544423469064) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1122313) (lf 3539307) (lf 8781505947684724785178) (lf 1122313)) (node (lf 12282290339) (lf 8412679151501408124952) (lf 12282290339) (lf 12282290339)) (node (lf 1663051) (lf 1117002666804314170) (lf 1663051) (lf 1663051)) (node (lf 131407546245291) (lf 1130517865612050452) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 10805715085) (lf 1116987273641295883) (lf 1071978769453793374) (lf 10805715085)) (node (lf 16040452267) (lf 7896107278036934131756) (lf 16040452267) (lf 16040452267)) (node (lf 5839151171) (lf 8412724209487914467392) (lf 5839151171) (lf 5839151171)) (node (lf 2023543) (lf 1130525563267301412) (lf 2023543) (lf 2023543))) (node (node (lf 18143619751945) (lf 1053947873035026443) (lf 18143619751945) (lf 18143619751945)) (node (lf 106115288719541) (lf 8486367063997741006900) (lf 106115288719541) (lf 106115288719541)) (node (lf 136904298930329) (lf 1117015860944044116) (lf 136904298930329) (lf 136904298930329)) (node (lf 3178761) (lf 1130534361105285182) (lf 3178761) (lf 3178761))) (node (node (lf 35736342749209) (lf 774702704428941336) (lf 35736342749209) (lf 35736342749209)) (node (lf 9445602264933595545760) (lf 8265006136212335362102) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 141302345490593) (lf 1103464381204840456) (lf 141302345490593) (lf 141302345490593)) (node (lf 3309873) (lf 828743704692031500) (lf 3309873) (lf 3309873)))) (node (node (node (lf 221195) (lf 3506553) (lf 7231979450987862016036) (lf 221195)) (node (lf 12349374600) (lf 1026904286380720152) (lf 12349374600) (lf 12349374600)) (node (lf 14027415749) (lf 1026940568519524410) (lf 14027415749) (lf 14027415749)) (node (lf 1957999) (lf 1130514567211335702) (lf 1957999) (lf 1957999))) (node (node (lf 14161191059) (lf 1116991671687872523) (lf 14161191059) (lf 14161191059)) (node (lf 3959840803) (lf 8043744281021662281772) (lf 3959840803) (lf 3959840803)) (node (lf 12544182333624451366932) (lf 1008916274136907848) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 16577650871) (lf 1130534359494672422) (lf 16577650871) (lf 16577650871))) (node (node (lf 88520954912905) (lf 117657073008724) (lf 88520954912905) (lf 88520954912905)) (node (lf 12953526425) (lf 1026919677798547508) (lf 12953526425) (lf 12953526425)) (node (lf 122610245066907) (lf 8412724221582542372950) (lf 122610245066907) (lf 122610245066907)) (node (lf 3326223) (lf 1130525566756962392) (lf 3326223) (lf 3326223))) (node (node (lf 1008911880453030032) (lf 819738698957897752) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 1613893) (lf 981884780365381686) (lf 1613893) (lf 1613893)) (node (lf 106993846205060452603936802) (lf 1103489669972656136) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 3211583) (lf 855760899175481356) (lf 3211583) (lf 3211583)))))))
set_option maxRecDepth 524288 in
private def p38921 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa1c46880ad010246da434c0ad239e3c6c0408717239a238c5658b23050e21a41e388e5236f030479c91b722fb3b1c887c3d51e9921a61df919f239e3c6c8e683c105c20efc38b8b23159602b4434917d0d9e1b0c7448359235a0dbc1b0836d09ba2c9455189ed0dca441c17d910f10ee222c43648e5a39e3c6c8e683c7239e3c6c565871716460a1c4718081015a3ce48dc8f7d11ca1c7c38d83c506ce0f948eec0e723b712b406151cf8e2e472e04491caa39b473c1e391cd015a1c6404091db1f0a477c06082c505c23bfc79c805d23b9477e04083c7015a0f141968343069e3bfc02e8207059e095c3db87430fae3ce48ef82f4a3c3021404381c2a3b702048e783c7239a02b48d991db078a0cb41a1834f1dfe017410382cf04ae1eec3a58779016a477e06283c70e3e1c6c79c83e52372032c0688f7d1c72383c042804302e601e426380c2a3b746cc05e82c505c2470477f8f391d4a01748de857b2372032c8ed8f72a39f473c8e651db9efa120c71c51cd815a1c6474491cd1f0a477c1e080c105ba170478d8501235b476c07580f32359477e8e68f851d12016c0568719078e477c06082c505ba3ce478d808123bb46dc8dc8ec722563df28a3c08b228d4736744805b015a1c648d9859f2362020c2bd8ea5010e06ac8e680eb1e36476c1e391dd23bf0f141b38f4ca3bb02b406082c51e7246dc8de8ec7019606bc71c51db80b60efc1e0832d058a0b8409e8eff23b31e54103825723af1d4c3df51b18e321c5c8d851d583ee17ba8e9c88d10b3221c42c51d18f7e02d43a9877ca39f467c1df51c18e3247028e6c71723970b7414e40ada38a3b1c0568ea503a23a247a691c98686471e1ea83be815b471476380ab014a06b40d78e671c7200dc047876d0e8e1f6405780a5015a0f041e382f51e71471638c81c903963a9474491c3810e47028dfc20704ad02b605780ad0e3202f406082e105ba470c77f8f1b1f0a081c2e085bd0a0247141df832d04ae1ef43a78793237e3a940d580eb020203ec7448e67039604e476381570bb23e0a8dfc1d1236b467c74448698e3221a41df91b5017a030416282e105ba3bfc79c8f1b00ba02048df91c31f0a16f48e2d1c51d4a07240fb8ec6a38b1c640d581f702023b1c0e58e88a3871c640ec81d51d123a948e0c101035546fe1e3871d0e321b2c35d91b71d8e46e47be912b1f0a46cc8de80cb1c72123431051bd85ea02d43eb91bb91061dd28dcc7190e2e036417a87d70e861dd405a849f236146de38c80d505ea1f5c3ee87430e9e1dd43d680b523663e142de85c303d146d643483c4a3671c6438b84a52363455c7b9515f81720f12434d15f0e361b0c35d836f0e1d1d5e3ab8868a35f02e48d0c3e50781457e8d091af0c96457a570cae10b1e2b728afc6bb0e3a1b2c31086c30c8646c431d844b22bd46c62078ae6a35f1b2c35d871d0c42103c57591ab0c8a2c7a8d5c6cb0d8646ba8d0c71d0e361b2c36186bb1f0646848d586210e1a2bac2208f7d225a46be133863aa35b469c75251ab8e3a1b2c35d840f0c4146868cf91a0a353091c8aa51a78e32469604381aaa34346847c1871d0d9a1b2c36186bb1d12188431d91a50a4212e41f6840f0855469638c91a50a063e1425c85c0a34b190c58051a387da1c6c896842b097217a28d0c3411e99467e1a18f4ca2fb1c64584858f15e91fce17283c08eb71d6c3f94219a2fa1fd210bc21704321b5a8bbd177162146768c1875d8eba22228cdc14306b1466604c849aa32f1b8439a5173a2e61fd28cac2fb23271c1c189919190f21f8e44387e2a3171b748c5518f90120f2a3aec75d10ee1c1a8c6c3a10e59462e1818326a3131b843835187842200aa8c2c75d1009460e3768734a3030f3419b87ed900a1f9644587ec8eab1f941e68755101145fe444917d91161f828bdc2f9062545e60988336a2ef164457a487190e21ada8bac1090f2f041c36b47598eb21e5a8b9c88b10ed45c636c870ca2df07dc2f8516d8eaa1fc419b4835911620d28b5c87d0fc945a604c81f50385459e37985310262141a8b2c6cb0d7a445a8b1c2dd0531458617981e107a1457e321826715cd457616d829aa2b719d423b849290cb22244458864a2b31bb41d78334856b083c15a82988a2f147428b810aa2af022c25983f508f9455636e837307320c9238ac7390e29454e3db915191061f5a2dcc4b90a3a16e28a7c39b0e59453621586fb085105fe071817f00f1452e4308792842702fc01542118422084c36b5149896610a28a3c4b508f94516073818b2287116c03c5141897a030a89fc6c50da2148289ec73b0e2944ee37a8712a273038c0c5845900f144de2ad8714a26b1b6438a51338bba44c625784d499431c5c65045e78bce1cb22edc5db0e5944be700857b1c1544b6256844907da10aa891c4ad224544ae2ee84af0b7944a625684510855449e072845700f1449625684510851448e22884d4a243093c11e802aa23f1b9c88ec5490e0d446e1d1872ca2331b3435f9117873a1cb288ac215053121464438850a22718dc87e511181fe04240e0510f8bee1ada265c4cb09a6030a886c733221721dc884c88b1111441e37285370e0d44163738706a2071c1c880c6af062143fe17e83a7071d43f610a82db04d5303687e8bed0a8a303287ec52f0a662fc287dc2ef0559) (ReplayFast.packedGroup 6 0xa2c3dc922d910a1f123a7c0ad0d461d3a915c04311c51f7e3ef87baa45307dc1f2522580ba2c0290fc0b50122485e3ba88830ed547ee38f91ed00f205cc0b681c0a3db1c7c0218045038947063bc80b4a34312d42e04da584020a82580c20704b11d3e90980ad16021d3c90d92291d2a3c0c90c8f351dd218bc38c87170d961b0c8ab8f290c7619442bd8da48e9f46840528b01015a484c77482d700ba39d49148f03040e47046fa80cf1d5e06bc8f68e9504ae03cc3de874f0f2604d40aa81b91c9d470690980ad160248a478f8ee91e061c7436586c30d7609cc31d8ecf0c4618bc8e086a11e59470638b848d09063c9c79486190ca237128d0cb01010a484c77480ad244a48a478191a10182485c8e091faa42f081c16b805d243e486c74a922305ae01743dd874b0ef202d40ea92171e6946869098ee9015a2c049148f03040e0214912922305ae017436786c307820f141b3832d23420d6412b80c324361eec74a874b0ef202d40ea84b91e6948a6042871705ba0a7415b83c1078a489e1b38276a44b1c5c03f80811d2a3c0c8d382dd243b009415051fba4460b5c02e80b50ef21d2c3dd91fb065a0f1416e8f03040e487a8fdc05d0e2e095c8df82011e060b7415051ed865a47b41df51c1810a47048fd91f5835e3aba580c0ad2446484c77482d700ba1c648fa8e25239e01f47818b01077e487491280b5078a02f406091c11d5e489c73a81d91e6a07dc2de51c18392072c74a91c11ce9489e38c921b1d2a075490a8f34a44b081c16b805d0ef21d2c3dd921f8c5e096290ecb01077e38940648eaf23db0f5478f4b01a42602b436586c30c7648747968ee923ea473c781820705ae017419682570f7a1d3c3c987bb0e961de4712807d24461c6436786cd0d8647b405a80c50192031c7578df52256487c79a83591cea0db41b3827303fe3b3c2f182a90c5e3cc429085031601488e38c8717094e48868ab8f28a43f389403e871922563cd425480b5018e37d490d871f038a0114228817ea3db1c648f6921b1d2a07540e48f3522563aba90ecee923ea473c781820705ae017419682570f7a1d3c3c987bb0e961de4712807d019a128c05a91ed24363a540ea92191e69486e04391c0a43312e490bc719242b14742e051ed865a3ba402e86cf0d860d6473a91fb06da0d9c0e581d9234e0f047578f3501d603ec8f680b91c9e14040ff81390bb2055c7985213815a0b841e083c506ce1a8c78f5211a2ae3a72907c061000604d2906c08f05ea1db4905c8850fb1482604584ab0185481e43a8790a40b1e443efc8750ef11d4e3a987dea407480c75181d91cd1480e0e881d51d0d480603f80811d2147ee74a81d11ce947de76882a51e0d47be441878ca3bf016c8ef51dd80c246ee05a91bb0ebd46d643087a0a3431c7c38d80df23411d0e38b91dc815b1c7c38e8717015a47dc0428743236a0b8415d91dd842a0a828dac7431dc63bfc101805d015a0a8c38f871d236a02940578f3905760b741e283c1239b0cb41e391fea2a7454c17a51b59e721d0c7718eff040647dc04280ad05461c7c38e871705760b741508025234e3a9403f91b522fa035476384c11e9946d616e91f7010a47bc24e80c2a2fb0b2402e80b5237a1de41e3874b077e1eec196825691cb23943db510f85c20d623a1d10f065a47dc0568f392402383c0688059236a3b1c15b8f1b058e45f41e082e103723bfc73391bf00621edc3a1875f00c23d340aa83431d1145f68da917ca21f46d4763910f077d46d68da92011c1d46d68fb80ad056e3c6c8fd82e11dfe081c79c82c7010246d41df83c723b946d68fb80ad1e720adc78d8207058e0cb48e691b4a40309cc7a651ff85ea454c12b51fd91061eda8fdc1dd0e3e1c6c1e283c106ce0f928fcc8850f3947de05691f58e3e1c7438b91f1857e0b0c04482dd23e147be056871f0e3a1c5c05b80b923de0afc8f9c2c323e3083c15051ef813602b28f6c7190b8216ec06081f7078147ae05a879d23d322143bb40ad815a3d328f3c74323cb1e9c0f351af8e3e1c6c8d7519f8f6e220c3d340ada33e13040568f38a3c71d0c3af806089830f541e040ada39e3c6c05682a51dc6467c76382730982383a8efc0f3016a1dd43bb87790e861d1c3a587a70f3a1e440f381a30b2e04da260c2c701020f141e0834306820f1c7448eff02b2081c260519f815a473c78d8081058a0b8477f8f39040e0a94771919f077e0f1c1ea8ec723ba09cc70751dd898205440af81591cce3a248e2c0f9028d130606a91c500ba07943d387ab0e861d2c3ba87b70ec602d412c806900c218ac26080351efa44b47b4519fa39e3c6c0568f39054a3b8c1538e3905c23bfc10382c5065a0d0c74482731c1e473476381af0372467a8e6c05d04ae1edc3a1875f01a247148e68159000601828e6c05d02b204d48dbc257235b1e4c43087bca33f3a9407981d100ba399c1398e0f02aa00c40688b0f826a0184585c78d11cb220c3af48d38f5221a64428784815b234c1df919f0e3221a458788d307820b841df80ad239e3c6c36786c3074a3a241ac91ad06de0db43758b0d13c61ccc885910691c7114403c48d38e3e1c6c47183c506ce0f9447183c7239e3c6c38c886915821c5c585828711a6234405680811e7246e48ee8f7c91c70f1c8e78f1b0e3221a456087171616)) (q (ReplayFast.packedGroup 6 0x18bc34b8ea486030a8c38b91cf252249ec7488e97248e130493b929914463a2c73481591bc5045e36786c30e2e045c94883010f0a486c410835904ce1a5c3a7478586023a5a1c4c6eb0b361cd2180d273022f0e24791811707123a6490d8e7b0546374c785828306021fd444587e1054a0a9c71581b31cae03b43c28c2785f60c4208bc38906021fd444587e105460cb417e8c271042374c78581171dde3cf413692931da9045e19688210546374c785811725270a94791511d9ea6129c7af4dd3810e1c5c6e941179e7a021c15187171daa0c441398dfd1e46045c71582a71e163b2e107829e822f034494b921b1cf606cc72b80ed02aa49049458116984f0cb41c48e9910434a441e2438985461c7c38d8717074a0e24410832d05fa0ed41d389d119f2309c748829f004a085474783dd06620dfc0a38e68984f1c5c4e883a505461b3c88e9155177a309c6e9c29f004a469a613c6bb0d961c7438b8c271d9520861c483a506021fd444587e10e3e1b3c361871b0e2e4a946e983ab2526208490d835707ba2f92410c2a30e2e3a4441080892539374e1c483a505461c5c4e88dd324363a44410929d84020a7a949c6bb0d961c7438b929306ce0d845b083110442188c95352938d761b2c38e871717ca4a4c188822125394a961c483a50d9e1b0c38b82ff25490c0636786c30e2e0c041d28389072a0bfc17e92a585f6208490d8dd307564a94954826d25260d745f252a9a436021c38f86bb0e321b3c361871706ae2ce419380fb03554a9636786c30e2e4a94949915506ae2ce2952c71f0d761b3c38b8b6117ca0d84192482185461c6438b8e9101120a7c14e8029041e085406082c505be11f47468e8f1d2a3a9474e82ab00ba095c04184a71c2e1efc424882108d20fa474d848d25471a9474f438985060e2495192a507564aa474b929904da378c7478e9500b203448df82a70f7e385c42487670d4e3a7c2468e9b255710fc01a8064a5533a3474b86bb0d961c7438b8623254e2f94617822725254a9e1b3836116c2089c67552a58e2e30f474b871706ce3a541778cf8a5470e241d2871f0e361c5c1da83a719f23a5c1b9837f1d2a0f845de8a89054e385c0dc92a19c7a4a6e0898d72984f089c3118dcc87130e241d28717184e0ed41d38cf9223a4a6c38b837f15121b3c8aa8bbd2436021c35d87190d961c740d580fb253e188c6e682271c8a3a9a94fc281035e490c71282a91d9d4a6e38f871b07be06bc71482a91da1447638c87171b5a1c7c38d8cf107be07dc2c68dc099e3088438f871b0e2e0e041b9837f07c2375c5de8a89062207dc3f58dc11022220488f4c27a4360e241d2871f0d9e1b0c38d87171ba60eac6788221253609b41ae8be525260e041bf83e11876283c18886e10fd607dc4088c271102447294dd21b0e3e1c6436786c30e361c5c94d4cf1a4361c7c38c86cf0d861c6c38b8cf125370d5c60e8be507be07dc2c68c2699e31b3c38b8cf106c245545f24cf1a436374c35d86cb0e3a1c5c6788b3917ca0e041bf8c3b141e1b8494d929d844e188c617529b8e2e0c443f5881111021c1c2a18c0699e31aec36786cb0d861c7438b835d06ce0dbc1338cf70c4633c431f8cea9ba71aec36786cb0d861c7438b8c3d06ae0d741b7826d04ce375c3118dd3252b18fc6e6430187220e4c18082fd05f60a0c3c2c785252a49ec6f18e97253309cc74a82a51d194a5674c8dfd243639ec94c8e2b036606bc72b8eb502a6486c73d81af1d6a072c0d98e5700b604d43c68793110621843c187bd022e46fc01e8eef04de3b523c2c719252a3a64043921b1cf64a6c75a81ab035e03ec7158e57018e05543c2529ba43639ec06781590f0b4a5c02c80610ec222143c281171c564a661538f22822f06cc08b8e56a52f00bc0188e2b0366395a94ad29124f60f0438b8e9725270d9c1b98b38a5230b943a75253a4a60f9293dd21b0d9e1b0c38b874f05ca494c1e2927b06b14a3e17e83b507214a360ac81551c8206bc7094889911622248cb528b8f0a22143b051af9d22194474e512f81c646ba2d1d12f1bc5067e24e84b7096212f40cf91bd01b23de47b5857b1d3d067e0cf85a31d454a2638b84bd0d354a1e3a7928585ca4a0e38b928189761a6a93fc4b1018549f616382c91dc949ee1338696a4f31294925527786860f1293ac0fb234d391672281531cd949ce3a782e524a5495e17d9256a4e30a2c8f4c0b523d21f12932c8830f85490e93292431c4149be38c871722ae3c3a8bec08905ba1c5c14e82a1054608048be526d90ea1eea935ce711c9637c4934c1550269499e06880cb1bb1499615582a71d95498e3d5876390ea1d8a920c05d248149863288ef2a4bf05640f2525d8e321c5c253924aa4b7016c05a92050279496606c80b4a4af0c4410c8390a4ab222c3fa525387820d9c1e25251889a01e2927c5e303fd493603e82ab0125492e8ab8ef2a49303540688de6a48f0dfc1b683bea48b01e426681fea4870a9470d417f808a05fa920c03100c148fe36786c309820d641e2523d910a1db291dc7170e32455a91cc32d237d48de90c8f78a46b1a1c3a5c6811b591d1e90c8f190af60754041805d24361d1c05a80c501b203447898df108a247ea3a3c08300ba1ddc3bc87470e9620743dd82592467004c2335231810201741038b01245f) (q (ReplayFast.packedGroup 6 0x1c6438b9278a56b0b6478d4b0f80b2483c42487bf04ae003c0028b0ea41f01643b38795241d46ce25491b28fbf1f7c12d52b38e3230841d58bc8a563455c75d51e3a3c61dd2957c4a501694ab679183311ce94a1e07981d101020e2c19881a1250e4aa6903879ea54f0c0462752a58efa0a243e5c8490f954a869508ea4a54714440a452a187163c6a40ac87510294a7e10782bea42f485c05a529d8eee02d294dcf0307163c8a94cc089139d4a564e883d0a4c7498c0f2487b912621ea949c059018e023c031928d8ec61dba943c0f302694a0e1c58288a45f0204144515182c6057471d4da587560f2a4e7c717139d33c64468ca1910e1fda64cc059019e072c0f281351927481c3d54c3d90c21f2261ac71f234e03ec0e3808d24364a3471d815f1cd530763e588490ee52c8e0f781c0956b07ec2f849d1907620224e7c21505b60a823a8c8490ea1257e02181c691b721843bd4893912639ac0b28de0912705740ad8de690f73a1476181591c1120ee43e887a905b1df405a47f59d32486c73d47d99076212c44947c3910e20b21d4c1530625067e17d8312822f045c943819f07521f0c79188db0e3e1c640d580fb038e1f644af92830fe9258638b869a92bf3c8c78582c70e2e030448c82e31dde1e1491849199e461fd63518f5e8fb3028c6e947c391b60ea490d8e7b00b63c8c38c8717035606bc012802701f638ac72b807d019600dc047876d0ed6221444187770f861f6415080c1058a0b7c23e8f5f1ea61a942538f57016a44ac0ec8f5c8fb338ac03e8f231e160b1c1458207040a3bbc76a826d1e791d0e791871f0e321c6c38b83c707c206ac0d7802501f638ac72b807d019600dc047876d110a1f6417a82c5058e0a8478543a9a436236c38f87190d961b0c38d871d0e2e1fd43a183a912320f741f0838106e606ac0d78025057e0b0c150826d04860b7c31d895f12c22ef461e82fb19e125864af8717076a30ec617863f1869257e38b8c9f192618fc64c474391b61c7c36786c30e3a0d741ab82630e8609b41b382bb12c11fd646d871f0d9e1b0c38e83c712c20c041ae835704c61d0c9494301878e1c5c180419fa50e1c5c74c87f5033e0f1c180d185060232820cfc117250e3a643fa83a91d2a0b2c38f871b0e3a24641ee819f1d2248044af82bb1d1e09cc1038de30516034449fc7c322a20bd20cfc71b0e3e4a1c74c87f512320f841ee837f06e6067c74a871705b60b7c7478ea5127e2ef45448c3d066239a40a380f9254124fe38c89ce92331c5c48c47f5833e3a549438e990596045c36786c30e2e0cb41318e8f06aa0d741b3836106da24fc14082df1d4a1fd474583c919f21cbc94e47f59d4a3a5438c871713a21fd44e78cf893a33a9474a87191942273e3978ea322564a8a3fac71707562ef454482fb072a1fd444587e125360c4a4b0c717158e2c8c1d58ad6927f01747489201040e48bc8df419fa50e045c49f819f1d1d24fe74c88db0e3e1c6c38b874312be24fc5638b2307562b5c1b383dc927f1c7c38e893e92bf3a6438f871d075224fe15d826d1d2d24668c28c4e87531c5c55a8ac6833f045c46d92870e3e1c6c12983a9078e0f741f0836707020dfc0cf48db8e3e1c7438b8089010a0afc46d419f80ba3a549438e990596045c38c8717127e257c61e8919183a36943db88830fae0bd406280d901863a7c0cf912b1d4a1cbc751495f927e3a549438e990596045c38f871d0e2e0ed41988b231bae39a40a3802505423a4415d923104864a5249fce95250e3a6416581170e3e1c7438b8ac717a2327c1988e69028e00941508e91057648c4121863f19250ea67478e95250e3a6416581170e3e1c7438b83a919422b1c49f893d189e0ebc6d287bb10ea1f1c1468e910542083c05182c28753257c745928725323a3c74a8e99022e1b3c361918506aa0db41d480c501a2036406581ff1bc63a7c70b91fb010a132a1d4d185065a0174165871712c20eac1d489d11b4a1efc424877d253e273c05a529f8e2e1274061869b01ce3a942518e9e9b4b017438b8da492c3017438b896105ea1f6c43a87bb1b4b46fc12b8da51d21257e94392991d1e017474a8e990596045c38c8717039a0f2406a895f19b233e48de85a1253b486475152999d1e3a6436786c30e2e39a41ae8331230a2f42949c26d057549de94883c0956b2c8c1da8ab4a30b1c5c8c283a7076a33e28c2c717187a0eac5f2493b879613068c287f486030ebc5e84117822e328435d86cf0d961b0c38e87170602130490d893b24ee3c8c9498c4f075e2f441ae836104da2d347678623044e324a949c2a31ba63c0c90d8e751e4624ec38f871b0e2e0d9c1f08bd1253e0cc41368ee8a4ef24ec1518dd30e2e1c7c38d82ef189e0d9c1c0837306fe0f845e88c9f169a288c17c81af03ee490c6458221223e46468c883109277486c650871f0d9e1b0c38d871707ba0d5c6278bd1075e3cf2260ce971d2a045c1808e990e2e328438f87190e361304060893b1d1a0a9474882df1d4a1cbc75185bd05de313c765c1f707c124ee08b83011d323a542608717127e0a8c1368ecb1d1e030474c8e9505961c5c49e893b1d220b9c103828f0f8e21d43dd924796021e16315869489830b2c38b8117127a24fc49d82a3053a3a441528e8d04da3a3c103828f0f8e21d43dd8b010c56) (ReplayFast.packedGroup 6 0x1dec43088450eee221440e877511061d7c034872f0b56130c98f474b8112273c77482d903a601a403f80590e321c5c06084b905423cd4100872f0e9647423c2d2850f0a492e25d931c8f0b1c6425d8785242b074c0e892148f0b4d5c25d807f0e2e1e14777931105924d54785478580fe01649ab82cb016a1ddc442881d0f3a12ec03487190e2e1a543c2838b034e0044007932908ce492a3c2c4bb0e2e1a6c16f84450f094d5e03f87171e46074c25d9311263a3c0c774931526ab081c9a9d3290d291e1603f87171dca1e1496853518e321c5c94d8f3919021a0c642534d9e464d3c79c5347a4fa0b3c7745343897212ec9a1934d268e4a249a7c71907161cbc642534d897612b47be5343895a3c4a97ac4bd09623de290ad34b242a39ea969c5c1268616f2944c7190e2e3c647c2915707164b4c7b85253a5ea3d7a67cd29900fe1c643979289190a16ac280838b0b9e172c9378cf91d563c5c738817724a605229a5c1d303aa3d723efc7df01694d2616791bea68f12b47ab52e7a5ce119a9a2c88510394c7e98f8466a6831c6438b84a1093e4b5a998c177265b14540a4530587160692968c059016a1dd4441875f00ca00148e852898e5e16ba929c0eb034501a6982932d00d10a3625780c280d34c14146806905c24a24909428da4a64b44929867f051a1c6438b9341223b455c88e5253a6620a347af933d00d1224e7af82e507821c6438f871b2256494a034d305051a4cc438c85c10b7a01a42e1850100be3d5c99b9335243244ac44981c91cf603cc9758f5ba3ce1e32034d331051a01a498e8f5f0946484c79182cd1eb54d0e28785f080d30a340348f5f09461d3c9a0d2d91eb74c1438c93310b821404146807f00b248642878e7b1eb603cc0e8815d267f02d4902813680d34cc438b8069058a1a6a034c28d26621c6438b933d00d2455c24f8f52a67b1c5c99dc2e50d3501a6982871926621704146807f00b248642878e7b1eb607440ae844300d14ce60428496a66b1c6499a53379eae17547ad53359eae44ac75a5333869e0f1223ec08b08f94cc625c9304851b4c14146932d819e034406993218e323abc8958f2c851b1c6438b915705194bc638b84a323620b8c34d4f7788721312146d2f10716074c982807f00b21c64996849d0b82140414692190a1e39fc7b780f302ba04dc3c888750f3e0682146d30525e24cb438c849d0b7a170c2e0838b05a2074c03f805f094e127c2318f77263a4c847be92190a1e1e343c9912b11062184763887b0f4e1f240f5828d05de3ce27bbc719093a16f42e083a50b2a1c7c38c86cf0d861c6c38b92190a1e0d741808c4f07c207ec8958a23265605747bb532f8792313a996d2f105a2074c982807f00b21c6405a877910ea1e442bc9219097239fc2e080f30a02143c09b815d1edd4c8638c84b90b82140402c93210a1e03cc09b815d1f054cae91b8e80a653016497e5321a4323a22986c1d300fe4c3298fc059000e0192978c7190e2e455c0e993050e324c6c990931f0946129c97792191ed602244e792f1225649741988ebb25823ca298fd32105b2074c982807f00b21c6405a877910ea1e4498f9299243212e473885c101e61404287813702ba3c5a98fd32105b201fc0e98059016a1de443a8791260a1c6477d8579243212e498f8e7e9df7016438c9219097239bc2e080f30a02143c09b815d1df54c9e02c92ad1e6239d40ae813aa64b08048e8532385b201fc0e987191dca486425c931f1ce14c86982931b074a1c6436786c31e363dcc04489cf1dfe4c8424f846324323df41ae8e8922560c04079833119323b1a990cf1b0112273c77f83a525b2074c03f8719243212e4744931f8b8203cc198850124b54c6e25e931b263b0b8c95d531b8e3212f42e081d3262a486428793111dca3c5c738931982ba4c5e1988b0ea62b0b2c16a8ee8a6271c6425e85c10a02074c03f921926223b949868e70a6231c5c987c2df0d354c36079833124b54c2e19683c49ebf02b47af53058e321c5c8ab9304a6131d8c3e35307896e2582982c5730af23dc2981c0d1018e3892980ce2f057e0a9c97152ff8e3e1c7438b8089053a0a84061820f01c20b0a97ec62b23a14bee78c8e211e2615ec2418f0ea5f33a247af80f30716069a97bd2e708d94bd68ab8f530ca211aa3bfc77f01694bce743857b1cfd4bc674484a71cfd4bbe93784a71e350b4e95a8f0b05a63d7a976c0b50eea220c3af8064a5d701640ac8136a35f045c8d78ea488db194423652b585a24ad2974c763104d4aee38b92baa5cf0b441c580110026069c232828e99f303cc2bd81a28d1315e464046858e2e1a143448cf89933056464c52e58eea02d2971c3c907162aea970d2bd05963c2a900d2011d22081c8e852df8e321c5c2529210a5bb1c6438b84a525b7455c7a952d9a5b20b5c16c8eeea5b33bfc16a8f5ea5af455c7b852d587923372969c651190147468e88258a5631c6438b84a725614b4633f874ea59f221c43786b6a5671c6495983a7075e3212966c71917ba33741da8c46a587016496143b987160ee2965c7630fb501a68dd8068a5930fb421452c7819e4b1602c8068a58700cc03052c182b2033c1648b0ea57f01648ee52bd85a20b1c79151e380b2478a95dc6370d3d4ae601780311c3a06cc72352b780b200d421f8062a4f3)))) (q (q (ReplayFast.packedGroup 6 0x1d1c9818f23010a0e2c06182e31dd2029c9108bc907ba4ab41bf814d143a051c28a80f91e62058c72740a7990a12c416980d301a21d1c791838b00d20314981808501860b8c77480a5014e494a642c2d30b3b034c0688f2c88db12ec06142d385a61d3c169846d093a4cf2169c46d00d21c7c38c871b0e2e33e416991b31ed247fc2ce838b190232143468f8522560f84763887b8792311a2cec46d05a61c6438b911c85a711b424e931d246a33e423680b101661274169805900be1c642ce92dd1dde3d742e093352256147428785011cf621ec07992eb0f1a1e4c44188610ebe1ef40308b01006a18ac77d459da46a01a438f87190d9e1b0c38d92330b3949869108ecba4320d722cec59d0e3201a467c838b08da1c7c38d8efd1d962f24910833107ba3a1c1bf814d143a051c28a80f91efe058c7314ecb871601a49308efc8b3b33e41c580690e323214236859d18fa49e438f871b24de3b2c910526f80d2498605880b324a701fc02c832d237e1efc42487a3034948de1538ac0a46b33e4236849d05a601a438c86cf0d861c5c7ab931d07163bdc8ab8f6b094a4cac91b833106ba2f22919d12b24320f841ae9221a5664b3267cc46d093a01a438f87190d9e1b0c38d871719f246cc7b491ff1f06129c9778089139e488489583e12562455c90c835d1ea6488e1e492cca4431c6438b92d69f071c7c38c86cf0d861c6c7af8f1b1f0a02244e785bd225617541f08ec71f060f240b292cd145e48561b68354a3ff11b416987190e2e3df425391571ed53da69118f3899f311b43be8f0b24de129498d8f188efb127498847479e5a3c0c261c2df25fd11b6236874f0e2e11b417282d309861d1c258869a8e8f492c77b44c389861d1c163846d05ca0f1419682d300fe016438b91bf0f7e21243be80b503aa4bd434d474788da0b9426182d319f212c495d84c305a611b41728cf90962485438b869f0c564c1c78783c5065a19fc1d2807f033a0164772889324fa1f7c3a3920299f30f1419683c1078e016438b8f130112273c8e782a11dee0a8c10082c923fd11b626182d300d201fc02c87190e2e4884236929925c202d43bb88850f3a207467c923324a648847b4523399f2130c23692991b5b1a8c78d4cf985a6488403f8059098611b494c92e1016a1ddc442879d1b5a48cc67c8f56a46701a47b4c07f260936b694c8f1319f312c498e446d85a64884034807f00b21c6438b92ab25b202d43ba87770ef2220c44288750ebe1e7440e87bb19f236b47ab8eef1ebe455c7a98b0108da18ac1f48efba25a3d426d6c06925b21c6438b838b190248ec6d692611dfd36b6169922100fe01a41c581a7000603ac38c8c8500b246fc5808061065a1a1c0a8814725f133e6169922100fe016495592d9016a1ddc442881d00d21c6438b8cf91eae3bbc8ab8f531b5a44b47a883e908cd36b605a8777110a2074315923323a133e6169922100fe016495592d9016a1de443a879100d236b477f8efb19f23bf26d6c2d3244201fc02c92ab25b2130c03487190e2e4c7c9448dad25ee0304315923500fe016405a877511061d7c8d89327225a01947b48433087a10bc9ad8f82a5134aac26182d300d21c7c38c871b05ce3c6c9a1932325121cbc4d480c301ce0f8496a8eaaa63f1c6438b8f131efa48d497bc089016a1dd444187d70e2e1f7c8e8832d04024acc14f82a305e936b604484c30e2e0a846d6829ca5570b4c910807f00b24bdc95e80b50eea220c3af931f26823bbc1039329225a4aac7a8534180fe016405a8777110a1e740349304a63f0b4c910807f25ee4af425d871726aa3bda97bc4bb25ee4c4478552f785a6488425d84c305964c449378ee500fe016405a8777110a207425d80690e2e1a549199328a443074c0e49335269536b610082a326a1130e2618dad0e9d485616e92fe9b5b130c1d282d31e5a01fc02c87170cfe12c417292ff078a1a7c781832d0c564aec7748893059e3cd40ea87de89870b4c796806900fe016479181d326ae3ce416c80b50eee1de444288750f3a1f1440e8791098636b494c92f71e0536b62568f231e72074c0348ee9263e3cd467cc72f0e321c5c6d686cb0d861a043c2c63b1b510b4e169849d0946127c8d892f1267a128c24f91b12682127403487190d9e1b0c38b869b05be49bc8ab92191ea63bcc1ae8e7f0e970e2c1988bc889871c6438b922085a71e143a784c30d4a1e1467c929905a601fc02c806909864d640e980b50eee221440e87c50f3a1d2a67cccf90e3248543c284c326b2130c352878525b201fc02c80b50eea220c3af8cf923623bfc99380650866110c21c8f831ed20fb4214935b8a0214549868e88a64f01fc02c80b50eee221440e8069000e119a67cc4c30f0a4c9c94c82d326b2074c03f8059016a1dec43088450eee221440e87c50f3a4a643c2806909724a2467c874aa64f12e49a5878509864b6499393598d4a3d7a993c785018202fc38b932705420a7410082a326a21a9477f535180fe016405a877910ea1eec03491bd04ae0cb4959532780fe016405a8777110a20743e2879d0f0a01a4352874ba3624b9c78d44c38f0a01a403f80590e321c5c7918f3926a2074c8ab82d90112273c79480b51dd21de443a87910e964c7c2618f34a63f1c642e0851d0a02143c99344c383a601fc02c82d9016a) (q (ReplayFast.packedGroup 6 0x1a4346859c815f167493d859d00d20b841e2834f25321d1c90189cf246501a691d80690b3a02bc3a7478990c21e22057c59d24360b941e083c5247e0f1c19680af097a4cf2057c719010e06ac075921b0e8e02bc64c81d91d8902be73581cf1d0d01a63a380a5015e167403480590e2e3a3c74a878d0112473c16e82a105460f041e2820123991e362ce871724660b94940468d8d1a484a3a3d23b0b3a1d1c90992850b391d1e3a38e8101a201a474a47478b3a1c6438b8747058a0f041e283c7065a1e34043921b035648fc01280eb05424d1c77d478d80d23a3c1648e948e8f16743a78747093a4cf42ce47478b3a1d1c9488719010e06ac07580252436167402c871707820f1491f82a1078e0cb461a8efb010202d43ba8779110621d43d3879103ca04d473547478b3a0e940348e951d3a3a3c3a384a5094e127c75188931d3d1d1e0348e9d0106167402c80b522fa1de49198e9110ea0b943dd92390789167638c87170b3a4b6c034859d0fea3a6438c8087035603ec72b81551d024a5c08b80830e8e3bbc94c8f0b1cbe19447af878d257e07647ae89cf897a4c723c6c49d26391d1e04180690b3a1fd474c8719010e06ac07d8e5702aa3a0494b92410ec222143b6874703963ad40d780911c551d1e2ce8f2300d21fd474c8719010e06ac07d8e5702aa3a04920875f11061e343ba82c9010603ac02c80b5026e127425285010b823d722cec7190e2e455c2ce468d896e4c722cec069022e16743a392992466486c8ff859d0e8e4a649198719010e06ac07d8e81243601a408b8961256a016402f871f0e36273c8d88e7f1cb63c3c01881550102478c05a849d25e246cc3468f6b1ee244ac2e083e12562143c1e481931471273e2ce8747253248cc38c8087035603ec740921b00d2045c4b092b500b2017c38f871b01062c3c4e780b5093a12942538463093e399c7c28f7d02aa1704895850f07c23b1c0c983c9145d273e034811725322c3c02c877511061d7c4e78651190a392a4e7c77511061d7c02c8c851ccd1d1e2ce80690e321c7496c8e3d24361d1c0eb81cd05a639ac89581af092d1d1e2ce92d91c7a1c6404381ab01f63a0490d91f50b3a4b6471e808724363a0438c81ab004a03ac07d874700d2045c7348281139e3da425284a708c6127c7c18f7c939f374c0418719010e06ac07d80eb1d02486c02c80b50eea1de444188750ebe1e4490e8ea1257239bc4e78e469d43020c02c80b50ef221d43dd877511061dac1518069022e1a048e8825b000a080c19880931cda0adc70a4e698e32021c0d580fb01d6486c91a91d89c7b01a475292331d2a3a747478083094e38f40eb82d3243239a271ec0d100d2045c02c80b50eea1de43bd888310ea21843af87d70f76211471e8e6906621a043ef4e3d81a20224034871724323a8c3978ef7004a03e414f82a11c7a0a8c05c924105ea05440af81630d4a0f1c7458ea1249e3a7a77bc08900d2016477b92c300c23a340168035041e00ac1f68e9a9def01a490c8ea300b205440a38149065a140428a82570b5a3a84002854700c93a161e481e4961f447474449619e523c0c3288f388e8f1c5c06082a10e8d167625d931d097601a438c9253010e486c0d580fb12c20b7c2ce80ab03ae076c0e682d31cea38ec7388e6b0b82143c01881af22563a1470a932b22a20a9c22192928b3b12ec929808724363a0438c81ab01f6258416f80eb262a016477b85c10a022c3c7728e6f1c8e3bcc0408155026e1e343c9888310c21d7c3bd859d01692c3e25d87170d2a12ec38c8ef70b821404929808724363a040d580fb12c20b7c075931500b218ac5878b010102081c3df932910921d9c3ca859d1cfe0cc409e459d8d9e1b0c1ae8069022e1c7c38c871b093e118c2ce922122560f8277bc4bb24a6021c90d8e810e3206ac07d896105be4c5402c8ef71dca4ae47378e471dfa02040aa927923b93bde25d9253010e486c7408719035603ec4b082df262a2c3c934920f1ded49a638b8694a41f081c04080590c564ca458084a50f7e3a1c7318849066205549074b0f9c962c3c7385253a62a01a438c8e951d3a3a3c06892530b8214742878e691d42075c98c525380d24c44748820701063a54068871705a63a8c96f9352a3eb3bcc77bce7f1cb62c3e1988155161d3a0606780d123ea4c0a72fd2bd25c23c0a2cec59d1dee3a0472f81552481476602c8e891e363bfc0eb833123b2487291ac719010e06ac07d80eb243601a408b80590106129c3288ee51c9639c40aa8331026a1e4c430877b016a033c0638eab035e3882919c069235d3bee7388c991d551d1e24e8069022e01643a38081016a1de443a8791243a19447798e7f1df6396a90ec0591d12399c77d8efe8e8f127406080bf00b2017c3a38ee51ce2020c19880b5240a49aa8ffc1d71d1239fc88ec6511ce13bee198926899f30b547724c858062273e0aa80608e8f01a438c87171d3a3c3c90e81aa85a7075c0ed8e8724363a8a034c2d3018a0344069806926063cb4042874f014f0b9493f406985a6034c06880cf00d2029c3a39321269a3cd23a3c06905a6034406980a7019e1c6498193211e463ce478180851e6a273c3978ee90e8e18bc6d4474785a603440539303010a3c0c4e786cb0d8618ea053c2d301a6034406280690e3e1c6438d8c850962) (ReplayFast.packedGroup 6 0xc0638d871f07c23b940578cf885134c540e9807f00d21c641808e011de63c3c02e8207071616bc144874b097a16f48958e668e9701a4700804307163bcc02e8f29262a074c03f8f710e9622143bb879d1ed61f1c0c48f408f8f038c471479d81b2128405a474b80fe1e740dc8e471cb50a267878f290e3e1c6438e82bf1c5e0a9c0658ac105122b2c3e288850eee02d42d08f712256125a2d7cf0f07163bcc02e80691c023ca498a81d30e3e1c6438d83e11d760f2406a85af01ba010c3a584bd0b7a17042e18e870be21144620807902a207ac3d588750f761914580474b8e32311c62980691c021c6c7b8859f0b3231146248e870bd916be7878f290e3e1c7498043018e322004180912b01ce1f1c49188c90b5e010c1dc8e371ded0ee6021892307161c64895931503a601fc38f871d0af63bf402e874b110a1ddc3dc87ff158e02d473183b905da3d2488e91be8773039c38c912b03a60ee444981732489398e073871f0e360f7471bc18911c52b1e02191450e3244ac7bf871708c61144246817f1eca398c27d8c6c8e9701fc78945af8e3244ac98a81d300fe01a46f7874b0b46382c02e82071dee12942d78175110a1ee43ff8ac724724882563c38b03a601fc03486bb0d961c741e383b9065a051c012801901d6069c3d088610f920a2415182a51bd612341b9862104a123261c5931503a601fc38f87190e3a1c5c15f8eab1c6e0a9c0658ac111922b1c2bd84631dfa02d410392a49d5701a438c85a3246e3762491c38b0e3244ac034871f0e3a37d479a857b1dee062413982bb1d9e2b041548e25008606e489391451c9e3c9c79884fb18c91f1e073871922564c540e980691be23c0c7728f1900ba12942bd8ef7031248ac0348df100fe388406580b50eea1ddc44188850ed61e74065807f034609cc0019243011d0c0640084b1262a074c03f871f0e321c6c38b83e106023b947748ea907160f2406a8923189e311c231857b016a3bf43ba85bd1106170c3d381e886031c6c38f83e1100212c498a81d300fe1c6438e805d015e16f42e085d50a023a44755838b040e45448c28edf239a3b0c18091cf1d720bb475982890f8e21d43dd8257223b0ebc565827305753ae624684cd223a3ae28e7d30d243239aa8e6c05d09621c5c1e480d5189e118c8d8d2fd0d29461603487190e2e379c92483c9189e311c231930d243237828a8c80100ba02bc98a871b0e3e0f8425887190b8216f47488eab0716038428085d500d237d47578f3100863b7c1808ec522a2078478f92871cea05e48bec4cd00f1454624684cd1e4e447621d8c4086031b3c361871708c6313c90c835d06013b1698692191ce93aae38c84b10b7a170c38d871f07c24c5438b8f031d560f2406a8edf1d8a313c23193129dbf1b3c36192609d8b074c03f86cf0d8607a43d688610ef602d42318ecb23093a863bd80b4815f017438d871f07c24c540e9807f0e2e21ec7488ea1071644747bc857b1d8a0f2406a8c4f08c602d43bb88850f3a1f1405782a51dbe09cc7a44f7980861c6c38f83e10d761c6436786cb0d861c7477b9221188e0d741e48179224e09cc3138eb91ef23a9a88ec0430d761c6436786cb0d861c7479a857b1dee48841ae8179224e09cc79386271d9e3de630c8c7e9d43010c04680e50e361c7c1f084bf0d9e1b0c7818eab25f6488c77b835d02f2238a748c71f038521ee03487191be237d46f385a3071621ea400c71910023a847488f791f073e0c77e4e919d423b941c58ee910021c7c38c871b07c2321475480dd00860f24623857b1d223bf2750c8010e323a8477d8f79897a16f47338c849e2f127c92c4e678086038c38e81f11ccd3bee02e931503a6321477d838b1f063de424f8f169f07321402180e30e3a15ec77b81891ccf399c03c4f1780fe3cd406c80b50eee2214789c79d0372391c7314efb9e061a9c7894e378e3e1c7415f87191c4a38dc2bd8ac1248609cc77bc71f0d9e1b0c38d835507ba4882750c801262a1c7c38c871b07c2321406e80431cd23a4625e85bd0b8217c4743c5530a9e01e2734c05d03a601fc67c838b1d0e1ddc442879d1cd206940d080f325e53a1e7408f2d1d7e3de406a92ae9d03127c05a80d901ae3aba734c0dd0e3a47ec733c44d092533e638d85ef0e323c0c7558f191e260f242bd85cf19a5200698a81d300fe01a46f78e051be237d402e80d9093e0e2c10380b50eee1dec44288610f3a1f144008289054e376467c81b91bba391e07781a099f30e2c0e980690e321c6c6f38cf9079212f42de85c1077217c419885111bc138f632892a6903b01a438c8def1bc2383c2d18e0b066220723a3c57b269e1d1a715c55d0be133e638d85ef00d21c642d18e0b1c0a379c2e78c7c990b1c7424b4093a42e024a61ad2191cf5224e2bd92f306623bf240ec72f18411d2e36786c306ba01a438c8def1bc237f42d1874a8f1b3d7475a87190e361c5c2f78f570b9e36623a3cf850e3617bc7be871907164d3c63e85cf1d8d1a3603487190e2e37f47008e0f0716194464092190b4516be40e87c50f3a15ec03492e71bf916763bd8861108a167490c8f188b3b01a46f881731e1e3c6c2538e911e161c64397857b0b5616bc53885311e2e114c8fd434f869e0b441678eee869f33e478540af8512003c10381a71de615ec77e4069815e))) (q (ReplayFast.packedGroup 6 0x105a236c7471e990c0638e804300921262178d29900d237d492583008513492c0574201a3d20a3a057c0af08da0a2474a871922560802144c46d015e3a7404182891d4a1a8c74a42899d32130c2c98e971d1e3a8c96f82d300d2378c98a86bb0d961c740c4827305fe3a343118e9b0c323a54258871f0e3a1c5c144869b05e60bc416f82bb15a9164e7478e951d464b7c74c82d300d2378c071805d262a1c7c38d83c707ba06241398e8d0b3a48ac70b44c384023a52236c0af1d1e017474e80831d324c5474a81170e3e1c6c38b83e11d1607341e480d508da130c8d78ea50112129c8de82a30d024c9414f44c39d323a3c08b86cf0d86130c2318ecb2445130e06a81cd0d4e0a2474f446d815e3a6474793151d2a3a2c06a81cd1d464b7c10082890d463a92144c05d0e2e12c434d869505be18ac90042018d4e3a7a057c0af1ea6080448c81dd1dde3c8c0348dfd05124cd42368ed504e63cf2236c4bd00fe0e340e88c34871b080c06c849f0592017438b91b085133d742bd8f3d00d237f407186bb0d961c7438b818904e60a2417f8f510c4e0e3404482df0542114400d8078871b3b54791871f0e321c7478582bb054a186458442ff8092449a144cf570d4e3c8a100c0af1ea624647918eb51dde017410084bd051212fc06a81c90e3216f42e092190b864cdc2808e7b01e6056c7ad8136851312f438c871b25a5080675a81c900fe3d7425282010962130c2588f2301aa017416480b50ef221d43dd8f0b0592017438b924684033ad40e4807f1e46035402e82c91eba129405a877b10c221143bc88750f761dd4441883f0af619fc38d871f07c21c647ab85ef0f1a173c6698c7d1b3a16a43758733111a221c3fb886f04020e3c87f82ff04ad0806329838d0d6e13642c940af851202bc38c8201225611b434447478e2e0e2c71e46899e721a9c7be446d8d4607743509320877301a43528e0484030a241dc8201015e0a2423686888d1b01a46f885a3269e382a344d31503a601fc03486cf0d86383c77f8f8501c601748d9857b1dee48840c48273065a0d74771820303fe095c2e187bf10921e8c42381a30b5203ac280814884030a2410083b99e521a8c7b942018e361c7c1ee80af05120ee4100846d8d4611b22cec2ab019646f2100c46d078e4c540e9807f00d21aec38c86cb0d861c747078eff1f0a0624139805d236615ec1008e3900860d9c31d86230d0a0cc42ce8e888d0b306c31e8c188b3b01a470780e300f2022438b8147004a0a7c15191b908a23df2100cee301960aac100446d9e723cd42bd872f1e723ba438c86cb0d8618bc3c243b98e361c7c1ee80af051201a423686850b3a37bc7728efd1f0623241dc934e8b3b0a24057846d0d0a129c17386cf0d86167404280df0d120d7440e91db1df51a2605784a70b3a037c042828905ce1c6438b80c30d121a341c586511df60ee4640468980d237c42568efa8b3b0174057846d05124c540e9807f00d21d2c4648e211be2032c071859d01691a16034871f0e321c747078f1b25423e14139857b05763b8c2d7c2a5158111b60348df51dd23c0c4918efa84033bfc02e91bc83c31c5c4b0929b254d02be38d871f07c20a2498a81d300fe01a438c80af1c023bcc7948f731d7601741e480d503c208047b88e91008603742d785bd0b823a1c2f8846d0f5a21843bd8685016916be24e85ae840301a47008ebb03a601fc38f91b3016a1dd444187a723da070c0f481e501ba173c2e681511ed6450c7b741e19e523aec1e48f730e361c7c1f087171e1e0e2c627868318a502be38d871f07c20a24057820103c21b3c361921906ba15e491045af80ba022438b80c1053a0a8c8de446d8b86037402181eb02a245f20f0c71b0e3e0f84144871908da1a241e485af1dfe497477e857b12a60782344c6a31d8d16be38d871f07c21c6438b83c90b5e15e466c868319b916be06a805d262a074c03f8f85236615ec05a8ef724461de419688750f7609cc12b82031dc511b603487191c1e379c2d18e0b07921cbc66e42018e361c7c1f0931503a601a438c8df51dd23abc7b48f3900ba078479a846d097217042808201243239d495680f3236e04f2100c0890e2e0804101829f056e3b3a2d5c05d04b111b638c8e25019211b406085c10a023b12236c0890e3e1c7438b91f30539078698a81d300fe1c6436786c30af61cbc77b922119ba0d740bc8a7103c607842d580b511b62112057c71b0e3e0f8414482e708da02bc1808e91010a037425c80c2860301a438b8e0f1be2379c328838b265d02be144871b0e3e0f84236830110f63a441c58689015e16ba344ce9110f64c5473487471df911b638c871712c24a6c34442898e3e1c7438b828901120b7c14e82a1041e0b0c3be80df08d91df614482df0e2e022414e82a3262a074c03f879d1de63ca475d805d079203543be91bc8f3b0a2438e871f0e2e022416f829d0542083c16182a3262a074c03f80690efa1e7425e80c301ba1f1c6fa479d8e361c7c1f0931503a601fc3ce87c701ba11b23e3c0691bde379c924805d079246f23cec0690e321c6c6fa8eaf1e6a03742bd80c3096217bc79685cf19a631f41d58d9c8e971d2c464892319091d2e38f871d057e1b3c361835d00d21c646f88f031dca3c64738857b06623bdc5578273248516be77e857b1ef1) (q (ReplayFast.packedGroup 6 0x17fa3e2c80310791efe40188288f77200c40c47b79092218a3d9c86110891eb643087ac8e9b22143a64745910a1d123d0c88510251e7644287b28d6f21cc35b478190da1ada2ffc84f0bfd1d3642685fe89c720ac27140db8f02036a00ac74d00291d263a480148e8b1d1400a47418e820052329c0cf00b2194a3cdc05d26911e4e044915c8f2302248b147158db21c523c6c6d922750ad604482b48f0b1b6489e477d81ca448a3bdc0e72265188e36d862286531b74194466b8e2e19aa150c08905410a6604482988537022414d429d81120a723bcc08922290a7e044829e8b0f1c642c3466f8e2e19ba2c4c7190b11162e38c858a8b0b1c642c246218db61882314c6db0c51189636d86248c4f1b6c313466d8e2e19b2338c7170ce119a638b8668864f1b74193432b8dba0caa192c6dd06491c3e36c870e8e271b6438947118db21c423bbc3f522911dd6024913880d301a4704477380d238023b6c0691be11d460348de08e9701a46fe4747891e1cb23a1c93f05151c3633c872c8d1b05940f3468982ea051a329d26300c116be0b591c48b47183c015459d856211b63f3846590d61f4a231c173028d11862aa86f70e190f6e16583da87c705e40a343db81aa0f2417a434fa4161f12178c62b085d0b4e2f184d4851316f42df84e50b15096661e87a083cb0f8c39283da83c3200c41140b591061e6a049c25901263d02057d1bf050a454a049c09304b23cf2049c1e5015e06b40d78083033a1b3c361921b04b20d5c08b871b0e3e0f742d7922108c602d494c8e5f1cf2016c0eb81e104de490c7688e531c5200f4065809283c3096478f41ab8962125a05ac0af033a1b3c361921b04b20d5c08b871b0e3e0f74910846303ca16bc38c8087035603ac00c81af01061aec38e86cd03c20a2498a8497093244ac8a282ff08ae0b4c388852102a207c473c81350f2621843bd80b505e2032c71442f19e6a3cc42818c0d1825079612c8f3d015e09641808083033a1b3c361921b06ae045c38d871f07ba488423181e5253209bc72f82f11cbe3c7c75981d700b603541e491f723790bc6041921b1cd639d432983c90b45079605786cf0d86486c12c83570e361c7c1ee830103ca486c0ce8117262a0a240f0922108c60bc4043871f0d761c6436786cb0e3a06ac01280eb01f6071c19380dd01460944310848d081e01e40a88e7903ae04d4902846c84b302bc90d806904b238047a98f291cfe09c4139931500b63bcc76c83310406095c3df88490ee60d3c0d78e2f071b01f406582ab0072023a1a7c0af04b201a470082711de609cc76c82031ea64c5490d8e7f00b60cc412b87b711061f5c36786c306ba3ca40ce81170e3e1c6c1f08ebb01aa0f245e082f5050a0a8c6e98f0e84b3067408b921b010e1c7c35d87190d9e1b0c38e80830b3a09c4139835d03c20e340d780e3031206ac16181ad0032374c1948079069e0964230924308ca0f1c0fb874301061c640eb8689237a127425284630b7a3bf41988aae8d131b2c35d871d0c4603640658e1d1c66386c19882ff1566186471644658d761b0c38d81ff070e156c3864461869e07840418ee91c9e38947678f03255a00f4154820304ae1efc4248773012909660f08e6f1cea39b470a8e3b2486080c0658037011e1dbc43a87b50f7608bc31e8258871b486c0f0859d033a07943fa8eef1d6a3c8c76a81cb01aa469c10182c90106067408b802701d603ec72b803d071a474412c84610d110e36041862b0c5e3d7c25d9129071a3d5a0f2c71b0e3e0f8490d86cf0d860d74041819d022e488423184652436078498a8653010e1c640d580eb01f607947548ea71c820cc4101803d04ae1a2600a87510f7d079638c8087035603ec0eb93152436078434480d5079202d48de87750546220c6e987a703ca054c72282a51c951a260f08ee91c9e3b3c9568203236e0ee2329d21b1cd639d473681cd01aa0f248de82a3054a374c738459d80d237f46fa85af059616722d7c083035a06bc90d80690e3237d46f092671bb23774165805b03ae00dc2d7808f0eda22143bb8f17016a3814252912b1c1516be03482a3054e374c6f845a3a5321c5c4ae924b161d167690d80691bea49246f08de703ae0f2493a8ddd01da054c034921b1bc2016c041871903ca1eac3d6887510c21e443bd8137016a140424e84a50b82382a2c9c0d501063c5c2e991e70ee911b60418e81016a3cb406a8ebe877303b40a9813485130a2473c430180d237e2178c0450e3e257a144c3311dd9078602d805d1cdd02be03480af03c2378c1388e9683c302bc0348289015e4a6438f86cf0d861c6c38e82f103c209c413783dd05763d0418089cf24320d5c236430187161c6478f8f490af62b041528ed083c30bc41c581e1015e4a6403483010772164c1368df88b2701a46fa871f0e321c746f582bb0b5d0ee603489cf0b450c060348df50e32383c346912b07710bc6057929900d237c41388f0683c307840578069051337f41388f3c83c31c6c38f83e1015e4a6438b81e11e523aec78783c90716314c627924b0d063dca0f0c71b0e3e0f8405792990d9e1b0c38e82f105120c04072859308a209c413782bb23f60d5c0f087471d8e3b8c15292e28b274a646d68f02860302bc38d871f07c20bc435d86cb0e3a0c0413786230e3a124c22684c387da) (ReplayFast.packedGroup 6 0xbc0484f13a51a023a787c6790c41222e01f888a9e17022416e80c29e0f455c781c6750cd53bfe06880609dfb10f427d80632516046277dc3d507793bde05c83bc9de7016c99f4eef80aa00aa774c73922e13b96071818b00f13b8e30586fd0dad3b7e05d80b90d350d3e16382f5069e48ba76cc2c7040a0a941454ed58202053a768c50f1d4712e42174e8789663b4273ac30307420c9a737c2dd077939ae8b5880893930a1434190b0938b0ed48ce49c38146071a1bec37d064d26de2af85ec93630e043c249a182460c9a4adc23f064924e639d872c91f313942c348d98d061cca459c9a11166271436c871912722364743872c91b324e44e4807d01021c8c47c89b70cf63a8c33988d910be1f5c4e187d511221a0c15789c911662714177895b07020f7438783a50dbe1cca47cc67d11b239bc39189391166271403e808110be1f541588eb91cd6089c4ad89b111f207dc1bb83e4927301fc041807d01021cac1d183a111b223e449c82fb072a1fec23287d70562088411389b71cea188c4e185f30cb50ad616f82b487070e0c3884e878e723a1a768c3f508553b3e18a8ecb8d66186a763d1710d8a188a762c7eb06213b0e36986269d7f07742f6491788ee38da459c8b30c8e26da459c8b310f23284735891713613aee1d583929d7301f40408e7a9d47272404180810ce63a8a4ccc6e10c0611dc2c289990cd1262e37f8356916722cc4d889c90dc21c1c29d898a9d671cf42f44e9580ee066a4ccc67f0b2a1cc24bcc2f9075e0cda459ce95116625e429f898a91673a54291867900f613342078493131614a42a189991d6622ca75ac3990e593ace22e86210c52011c20f841b0c06181c23e802b0b62050489f4eaf87320c9a48bc91712713aae23b858a9d5307c42f54ea78ff245ac0cf4ea58b2a161a751c9c31d3f1a0c32c4e9d8c0619a248bc9c900fe02041ca928f07260bec48b83a5075623e44ad835f07421cf474dc1f707bd3a6623b85849d2f181c0154e95a3122722748c2dd07813a3e43c87069d1b1b6c3864e899d120c4a745c6070c0a00aa744c6af0e0d3a1e73589b09d0327441e64e7f83ea030a73dc2ef055d26864d0858f131539e63ea82b09ceb180c3114e7185f60e52737c6750cf2270c4db8e6d810602047334e6b8b22262a734c83b0e0d399e2fb865a872f0bf41da83969cc70b741e24e5f8e56124a72dc3ed089610a2146c0e70519395e8f7876a9c9f00d4068843f00c9392e30486689c67032c71944638202118a2dbc5b71c8f13942c24e458cfa1262720c0bb017221ac304869a9c7b15742f54e3b879207343294e3983ae0cc409a4e3789ca16c42c24ac787da14745634e338076023a606c6731819383e28a844f0296383c4af4e2d895e16fa714c0a30385389601980648b4718442d14e1d8c6218d436b4e1b8ade170270bc05104f5385639584969c1f0cfc1a48e0b87f20fdc36b4e09888a0192702c3a10649080604082d107160802700c8e50b5537f6256842a9bf3113c2174df5865a051a6f8c6c50e1d37be18183249bd7114c03c4de7897210c26f1c4a11001378601784391bbb20f40314dd98cea19ba6d6c7ed079533e6301862099bb0e2c16880b524ca3364007828e99b30e2c0e981a0927f24fc34e4c938c1219ba642c149004e10a2640c1e718a7024491e87a8989f0fcc20b4c47897a21aa61ec2e5228130d625c851d085d3036301866e961f1e1c3b74b01a35a096a56ad2e909892b1e25c842890a71d8c3c3920710a6018a560c83d00c12ace17d838e939f309c10c838e92c3105c33c849692bf12b4214495d86221f8c40383ca92a7174c0f3493f8d3618c4337492381720f0248cc5cd0a06079c649813691c747bc3c148db90024792464c02504a1224e08f82370055222e27d8118910f04dc95481a2910b14440a6488382321e2400a487d8cde180c308825090f70fb42184875865a0ef2439c21104a121c63b1806490df1b7436c838690db1e043f0486b85ca1a72431c4ad08610af633b82ba85730af439582b890c319d4396485d881e19e48b2862090af111c962474381020a94102874290a704642938136909f4c24032484d8ffa0f321f9c3f307e21b5a425c2e5078521263f287e090570b2401cc0cb00720aac415484786b60522422c323107f0144094483d8ec220e691e809086b71bfc1aa435386a61b241ad40af80ba02ba418c1d523bd1d0e1638742905701f4906482980ba47423efc05d0fbd208e0409282903b034c7bb481b85aa4c321dcc1cb077120660e592c090270b3c91848118db244da032c05900c9018602c806080cf0164033406380b2018a0d0c07f0341095e02e8256812b01f404a428b81020a2a0d1c07f0345069e03f81a6811f01f40474469810611a20d2c07f0349097602e825c84b7017412d413d80b604f209bc05b026d04e602d81388277016c09d413580b604d2233c08308cd11ae041846a812301f4048428f81020a3a230c6d908c1203e43e8870900721f441c47f190fa1fc23e7c8870f9d138e43a84e28e9321d43a447b590ea1ed23c3c8750f0d200644192e48e83220c3a047ff9106206a3fec811101d1fde40887fc8fd720443f547d590221f523ccc8110f31036e42580da8feb212c41847d790d621723e9c86b10a51e0644587808f8f222c42b45ff9006))))) (q (q (q (ReplayFast.packedGroup 6 0x1a5634a80c10d2d14c629585310a6e357a921c58708f91d763ae8730a48300dc640523f8f7216aa2f0c5e10e5948ee36386d506b93da62b981a28f6b0aac10182c9007249341e3876f0f6a49b47b48257061e0cb41c3523985de0f4291bc1bb0e5948d60eb91faa467160424b52318102081c3a2522b81920242912c0370231488e3c3879e961f00dc0648b0ea4431c8c24d47478bc21d1a90ec3311031486e3af8060a4330a1487f52178d0e0ebc7ae483390661fac18b520f8dca1c1a906c0d105922004779875f00060182905c2071051481631791b6a4070b3c912520190f21f8c8bd4209841608243c051ff8c02188a8fdc2d5262d47de3f18316a3eb160424381bea3e71b8439851ed88ee19a28f4c67d0146126a8f3c20323793dc60e88f70961f02445878118a3cb1be41b59166a3c719ec396495d85f22572436c86d0621477e3d08402a3b309748d6813ca3a30dec09451cf875e460c8e6c3cb238b1ff444a49c38746270a8dfc7e30625404e0ac815f20253b0e7618324a37b0b24414518183a2074c8c051b9820e03f40e051b784060b5c2d54871898a21c44134c1d8086037403c481f893e119c2018815103d208e109842a8f9712ec21547a385c24cca2bfc0ef034506862bf91a4811f0e2c153808f0342000c0078c1c811f1e8c8da87cb0ee2208c002808ea36715ec0d34c1d858e30728d8c05b03b220b28d7c3fd0dad467605b83ef00a600aa0b5c16b02914636167825ca30b041428c814ea2fb075c09e516d88de16da443c1d101e6054c443514f8a9e132c2f450c789ca1abc35585870b0a067422f83911f061952767c19d08be1622431c7c70fc120be37f86d68fa71cf48a746b190c6117230dc4010fa613fc35886b50c3644e418947d3905e20cc3e987eb1d9d41761b18e74a08313947438584a00719548e98730815b1c5c05682e50d2d0ad63018c0d056a19a278dc47709313b1630086209c031a042fc865488270e8c33e80a3057d102e20584130055324e1d783cc9367022c0448c9292671bd48b348559d8a2152125c085011219ec12582c0925f08fc19548ab915624bc88a8932933b3804032492f8b2224ba455d1151155258604580850046005c489c961092922ae4558913132326cc2c8899093030e6419249139226249c4c090031305260648989270b2216344c049139226264c2c8897e9227244c2ca899d1353022c04385889227244c1ce85011e361cec1de80bf017a0f142df83df03de26a24dac6f50e1d26a6044808720ba431c1da838b118204c4820499d936a26742cd89a8936b165c2cf89b4a2cf1cec3874913a22a244a88fc5511f0922ae455911ea2c707ec1f2515d80ee066289dc08b011230340428023002e19d489d5129876a272288fd115130644ac801c58f133922ae894808b010e400c2c8858d1156260488f89270b12162c43b897f0b2a135c41a9166a00702140439002a2a71a7433851518cfe1cca8a4c2470c45450e2ab8520a2831f8c0cf513d8a86044c8c9513b8932125c2668416a2731f4c3f3513784860ae2899c085010e071288ac39d010a021c88a512b817e022c04389270b7e1622489c913225316444875127a2d6309a7ffc2a9054a3ffa88ec8790fc6309a7facff5054e41d288ac1f7038542c637991789e370e74042801f002e021c1bf83731e35428e14283950cae3e0e3eb87fa9d6b1b9c75a4f7da2da223a75ac3370e0e1d6c44049558dba3ad24a5c4d5092d249e045808711d713942c543bd91d6007c0a3812b010a021c7c190b11efa25541de894b0e4a249a1dec01f028e02f40428087077a400e1ce81ef03853cee37382fd0626212419b494b92960e740f783de92ab0214043872b124f249c0e1494b8116024c4a586dd2319252e0458093222a252c1d1894f223a3cec396494f810a021c0f881c2929744548949003129e14ec29f8955224e252a801c6e705fa02140448087074e440c8519003066e07743f787f1037e1f8c404810d07960c4c15388c4a253243c29d853f1226242c893c1f1224713342f8511da23a14ec4a783a7121d44764aa83a712254456044808720b6429c1c590c4a2071b9c17e9079874e46027bec01f028e42c47c188eb029e02f47be872b0e4a0e8c1ce83a1077a41e2858c085010e05d40b781bea0f3022c042801701123e1448f896711c20e9c8519003050a0aa44e6887d20f13df6042808723c2249e2d781c491d7007c0a3814f010a021c7c190b102de16bc47589451f0a1c940e148eba16216bc04280870386007c0a390b1024623ac48386e705f20434095839d0626249c3f087e51efa0cda858c01f028e24bc0428087037e07c42c889329f0b1bdc3884f83810a021c0b88177037d3dfe1cd83e49efb0ebc4a44f79961604d27bbc21b043a1b5a7b9c5d90b7d3dc60798ef29edf23e423e4f6b810612944004f69840608aa7b2c125065516b62e585ac9ebb1ba43994f5b890a1cb27abc4bb085d3d4e10782989ea3201c40487e31076440a7a6c04700f13d067a08d749e93369c2c78d6c9113222443b4f418b1e36ba79ec58f1a393ce62c78d189e6b17dc30d4f3180aa313a740ce8122093c6637b8f189e5b3fa40ae8fd09e53039c06f8fe69e4f15ec2334c1d854e023c60e922e9e4718dc1354f1f8ee2024278dc12903893c662a88ee89e2f) (ReplayFast.packedGroup 6 0x1c3a9e5c40b0c414f2634192e6a78f0dbc38953c58b1a4f0e2c88d56a7831ba468853bf8d0236f29dec6830dda1cc29ddc4e526f94ee62ca9388a76f180431253b586fe066a9d9c04904f14ec61248628a7574eac9d253498a7614fc2a18a408b3b16741884c178b1e164460b4d55a69235529d7c40f0c414eb63768732a75714f42a08d26a75335842a28d08a74f30a429c8bf8a4830be4373833499774e9c65d4b7d96fa2dd45d4853917092df65be92410a8a2d9a5becb6d0a7e2df29d3c54519493006600853f17e1334e2c8858f19a54e9653b8a490a72295a9d1c4b50b7d252e042808b016e02fc4a552c1a74e4d1c2c68b7aa5234e9494892c127454e569d29291272a295c2988d48a74b4eac9d493a4a75735046af853319fd4ea6294853f1a194e9e9a38b7ca74b349c2938d82a74735242968d06a74329bc2c78a56a73f17e43408656a73b4e745d0859717294e762cd859917114e6e3258b70a733192c5b953978c962db29cac5490a5e151451e51e1816e07fc8f053938dce1b945ed53918382071406f81fea6134c2424c538f85de0f2a9c6c2490c494e2e08c88d303cd464e3709192a7131a0c8f9538784da1c3a9c2c1f307c14e0e37e82670c0218ea994c6fd26514e061d2937fa39a1cca9bec63b26f712ec21452db8cf24b6a9bcd2e7075e4732966d2cd0fa14dde34186550d561cca9bac5590f194dce2b0878ca6df4dbc9b8c5910b1a354a9b7cd991ab94db63f188369a5b191c3258d2ca6d70bbc113895ca6d3220488253078b324c1a9b3c6fd0c1a1b5a9b2c59f0b32360a9b1c59f1afd4d8630382390c454d7e37d86d6a27344e479a535d875e4d742e885c5079a47148c1535d875e441497f88770b9244248c1524d8dfa493298fc68b263e474c7ae535b97fe16346005353a6a6355a9acc65523a647ca9abc22726ab0ebc4ae52f5a5ea32e26aacd550b1a357a9a9c58d1ac14d466a7858d1ab14d2e98f91d326954d3e2c78cda9b33163c2c88d98a69b015420b534b8d161ba43984e8f85f24b3c7475101a2d644029a4c5910b1e366a9a3c58f0b222e5a9a1c58f0b22367230dc5410c354d062cd8730a67f0be43788780a67b14ec5d24e978c52188c20a8e96a27344e418b5337a39a4b9a99ac6fd06b13b2e2c88ce49b7f16446df485190a21f8c18b831109fa3b2a8c8d19122094cce37f81430a414cbe29f9104a6571be41b7870ea653099c90a5327844e4c9617c8310a35f0fec8d75323844247fa990c5290a7635fa98fc5f90d16195298ec2f926390ff61fe8612a63b0884188531b9b6a14946c452d9a5b22ef2426c84d11294c6612182baa62b1b843748dc6a3230be48c853138956135296fc0b901764b7a988c19f06260be45e6530d87360b0a8fbd1f70e0d4c2623e84ab09354c1e2cd8d76a60b191c3248d389cd31b84734530386ce0d4a980c39b12713a061d38e80a5ff0ebc74052fd804a009c15080c108f94bee0ce8e70a5f3009c00e8128a5ef00948d252f58b1a32ea979c4cf01854bc60ee83cca5df1b6439c872ca5d7139c0155295a52a1c1a973c6ed075e1cca972c10d033a0712971c21915654b8610e820f0c454b7e150802908f9349629d853f1a494b768bf8732a5b7103c76252d9875e2ce296bc0e709a94b5637486870e614b4e3438d6aa59b45ac18b52c396a60ebc5954d3f8b32166c69f52c18a5e151467e51f7a3ee21e295fc4e90dad4af62cf8d8087a339ac1e852bb8b1e365295cc6b90e5924e636c8938a56b39c410c8c26a5671a046b7488991121c1a958c3ab19294abe266855b0bd148069009104a55b1b843758b92a5571f5c4488732849b10541268626a5531a1c7ae52a7994243fa952c3ab24ad4a861218628a53714e429d8d2ea533090c311529780ee064a949c21505b60a82948c5390a76149468a528d8a5e2932945c44d04f14a261da928f250f33c439952418a7214ec5ba487181a621c2047c2cb011d271637689c4933319d44cc4893848a224a48cc1cf1231383e0be8e0e8403074c1004fff8192490240fc3e9103d3fd67ff8ff48d1b033c34645ad894216b2929c08524a548960779224a463017491842b58e560ad28d9c1d5236526de0f889b69bc303346f049a187422682915c03724553c8e1718f22a50b0ebc8c143b980b60ee2408c7391021484603f87170e32020c9084e9d8ce63a72125c39f0495447e39c911ea0bb048c82e477985b61de2941c04d04a14a0649a927d80fe0204738527b897a49e616f80c29cf312e42878e5a91eb089c15848ef9cda089c73c885e855f0abc47786790c9223da157c723055e19f446182ef11da23d447f86790c8e23da47dc4cd22dd23d61c0881111ea164447842af8106020433a88fb055e3a7c48142af90be1f5403e8081055e19f4461526f8032009c20b526b8c0619cc3114e3b82be00c471d5269896e0b7c3328698a31b081c8c64c918c8e190c6484dc58c8e190c6e252678dde1b943758dd4a4cb1bfc37e842ca4c71924322864b1b8d34ee9318d370d0234ea931c6870d0634ca930ca490c86291292ec63d0c92191c69a52599a5e190c69541a182120682929c0dd1879493e8d6813aa49b1b5c1f9924b8c1a00aa924c3ed12bd1e4e10a8792a48f010421b86190809491625a85810b793bfe33a860f08ea19a234bc0311dfd)) (q (ReplayFast.packedGroup 6 0x53c61ab826d06b953be28f86d6a9db33fca4e54eb827e0d62a74c573232d539e37e826726f9535ea6b8cc2811f032c0474f9582be054c7ca54e58da61b141ab54e384be087aa70d1f90ec1514e3709452a9bf0e740fb81c6a9bb16542f654db830e061413e54d9875627fa2dbc5b7018532ae684858f1a3d30066008caaa973071c0e180fb107d4f460298128a6cb0c2c8d24d3fa6ca34fc6cd5267a97233ea890c6ff27a11b8e93386e2879f27441e7424f849e4482a6bccb30a4e333a84fc3a1038e070c08f909ea9ab0c0c77152dd87564b7461354d3850a0ab20d8c5b1299e06c42f65463a8c614a429f8ca6a99f16c447c54a98b2a1cd2431c8630cad4bde1528ab2a57f1bec95f509f810e00aa84ec779299141de2c88b16a0e71c940e35071a5ee0a627fdd0a7216e0a9c8034ff59fea42747fd82ab20e1400604594a89ffb1c64a674ff79fee427c80082a920ed3fde7fb82a505563ff27fbcff7054e41caa68c3af07562a92a67ccff105d2b4e567859115a553364758e2d0b11532e1d38b3ca7771b1c9dd54c9a8be1ddaa36c1a928d920be272882ea98f015431054c5841e0a7aa61c101028d53060e19275038d52a61f7802a98b352a462c853f18cd52a629d94a8a97f03b409b54bd85ba0a82a50d4a1154152c60a48358980330042a294b08eab1d541885453a4ce514a890c3a122414e8e9d1858a8d3f0b9434f54bb897210aaa4fd49f164925e63768978a973328c1d38c3ea96f0eac1e64847a0ba0c0c42354b588e6124a423c84706a52126992884912f152ce8258fb7216e424c40c9068a9632fac5f8853b17f1448689094972961521637e8cff0dad4eaea4293aaa963047c19354af87562f0a765cecb198552b63e38656a9570fb4a4b54a98a8a31529e2d0bb21020a948575343a78a4d0aa53c359294b041436b54a399fe0d52a50cb4f050a2eeaa4fcdd7050a328aa4ec6ff257d526e31186d30c0a181c1949499823e00aa571cae30a762b72a4bc305060e00aa67fc30919fd4f6e8d28141032133fe185802a9483290451d854919fd29062a1853b14814436370910c8ebb1b843ae520d80ba48329d5cc51076a2f9a69fc59b1af5297669f8a5ca74b4eac9d293db1abd52560d4858aa9270eac39a8cf1072551a65159468a9131bfc274830b0dad4ea68d281c49a53522469493a8a9231bfc8cd548f8146125aa46c14306a5522e091832aa74f1b541aa4ce587564a1c1c94cbb87560ebc5e34caba74e302229cccab1966330c29c8ce4995732ec29f853b1955522669e8d750a72370a694c53f0a7634a2a41d2e729061cca6a6c3ab071d299e1d38a2694bb35042cf8d4c94b7296c533859f14b9521e62183b517b152161d7948387562f4aa40c3ab071e33c439b547f8fe2223aa3ec6f928ed51ee07e80ff0dad50de3709436a8f302ec0ff547786160d520f6c1ed018551d661383ab25c54a663018677253151ce07d81c28403081c100547187564aa2a37c097038551b627685868dc71b8c6c74b3f96520ed459f4ba9970a16445d4546b8cee1c5c3e95469a8d6330a515ca2b0a5228ac2a18a2ca2bb07c40a1836d22b951760f89468945732dc29b8a2aa8b75174a2d85410a563452a35cccf0a5628daa34c4cd1c79519e4f8854b16cd293629f854b1499519600f944495df2bbc294854313c12bbe577853713bd518e6528533196d5186240872ca8bf1bec31d545d9a92295c29a8d06a8b729242938a64a8b32bec581852b13d5515e0988ab6a8ab3b540e054538dd23632a28c4910389513e1f6842ca89b17dc32a544b84fa3d3413b5449a8360c92a23c3af0795136e26d84d9198d448e2a79122a88b005c0949132a8870bbc9ab54418b1e2e72a1fc6ed28730ebca1c543d8f9e0ac2a1dc4cd00ee157422e54398d060bbc9bf54378dd61bb46095435a38a1ccaa19c3af109a4b9aa18c6f5285f1ce42ad9170a85b1ce42ad9122a85702ec2e043838e72157c1c15429899a38aa264c4d10992030aa13c54914a150962978d42a8471bec36b924b8c16492aa10d3670055507e3758131250a50763ec850691131b844444f358b223542734c3891cd2223a42ac8551e69167617c859ca83708dc122802aa8330be4376880ea82f1f3c403541589ce3b8aa09cdb50b22359aa08c7ff0ed5503e12283289d1f1b9c747540d8a8614a452e5385a70a030aa05cd950b1e356299bc3af0d064cda9b6c31326da141aa04c9331b71501e75087b30b51186e089861a90db0be44365343a68635828e6c2ef23992c1e583858f15e5501604f81c6a08b0bbc82253bf8d064efaa01c5911ac9500617c811306254ffe2c88d68a7fb16446b953fb833a07029fcc591170d232602888c892670e0449951d3a7de474c39b45558aaa1c4a9fbc37b0e254fd61c28712a7e716342c88af0a7e34a148bf9324965f1bac3768b2e8b3b089c2ce4a5b8b32166c52d52aba5564fbe2fb8656a59b089c96682b09a3334642c78d00a7cb16449f253ed9cd60c4a9f5c59117054fa60b7817503814f9e00d802502514f962c68d4ea5e7131c97953e39c1610c29f0c1c103864f7e0258128a7bb02ec2df510da21a1c1a9b8d3711ab94f6e2a38d06a7b304140a553d786f226829eac37513414f4e1238624a7a3139c36b51358e1e44d437b8564a79f013c0e253cd870a) (q (ReplayFast.packedGroup 6 0x10c4a6789a7138e02f431e89bd2bb6273434c8681214244dc47050a18bf224044a2808b01120bec14290a30af242ca4adc9c7017e02f40448303128a57cc4b3836112b62384177863d137a576c4e68699050a1a0485055f3938e54ec31e89bca95b534c14294ad0f9957c61429576abdf24fc33655ed825206fa9f6c2fb27d9252e33c894b1f4b103ca7a4f8d8da618927c5c6790c453e267c58fa51f120a947c64fa5854e0aa47d255eb8cf247faaf4c08501123fd289bc085011244daaf3c2a51fb94d167eb86191fc5454e05e83c09f47163c4b648419f4621027d4c0bf017a022c04491529f474d142334f8b9f163e8c1558fa8abcb133424b4e978cf23a5aaf1ce871bfa125aaf0c029004e0c32aefc23f29154e161d19384abbb11bc2d98584abb702240458c0ca86b0eaca1a94b6abb31c842a985f0abaf12dc43555d581c63d32ae9c6470c862eb2ae8c0ed03b204daadcc0d301a23caa8a7d5b903ea453aae7c1f70bd9453e390914f0185573610195cb859216aaae4d23d2455571e0e78ffea67f128443845f58bea4cfaae2c0d32a11570e3938492ab5b348494d8d008327064cad655c18092130aadfc6db098556b6ad684f920f31b6c36c9078ab5b13e432595acab7b150c3238a42ab5b1b6cad4c6471a0141e66b386491a0d064ead686db0db21b740c984232b6e56ec83c95a8ab771b6c36c93b4a29f16d48a755b98e42132c2f855b78db656cc2a186470c8629e2adacd5b0a92294a83cd0790c7a2ec2a8fc9fd044e29f29f4c53b0a8629d29dacd670c7a35b283cc6db0db256a4089863d14f9064ead684230db2064c83c84f91ad941e627c95b28327190c08680772b5a4e3431e819289e307bc9da4193821a148c36d86d90dba359c5d88c3109e20be4378907906fe33b464a83a727d2064c0ee83cd100e202496787f10c5a543a9f4c3a705f21ca409593e9066e06743f78ca12a3d41e636c86db18621bc436e8bb105f2065c0cd812b03ba07bc676907919294e361b6938cab671b6cad8c6430c8e358aad7c10d0e5244caad6c6d92b5a13e46a455ad89f21b6c3238d42ab57150c52f55a98db21b74ad3ca8302262edaad2c1f10bd9568e37e835cab430bec1cac2850729567e33b959d8c1219aaacdc38107b9566687f8281057515f6287877687f70fec2be847cab2f51ec01555958486564e33d8622a9db53b40155591897a12d4725558f805e4bb2ac6c72b0385562e38c872ca83b1baca0e8734a71703b40e5938aab130ed417e838e871b1ee491e838cab0f19e4314558586c237baac1c08905be49faac0c729038155fe6c68a830a5635b29d3c2d504b533d636393a6989b33d462683b517c555f60638064aaf70b7c1505579895a10baabbd0ff074e24eaabac3672a7155ce8e28c928fbb0e6419183e483d307a43d687dcaae347e40d1556f81e604daab6c0f3034555ae1ce81c2aad33ddc14c556788924922ab2c02f00c5403637386e517d93e5617e83909f1f40347ca8f8e869f0814152834ea47f0b3c91f47439fba3f5c3a18fdaa8af27aca2b8b02aac700a4013830d07e555860a98fdea78f1be49e3555f874619dc977555d8e7217c24a9c0d712a5556e0808148aab30114094555781c607faaaacdb11ac614ec6e3555389660fd421855298ce654a2aa8c4a90d1d553e02d805d067148fe918923eaa9b03e40a551bf822646faaa5c143033155262128cff2921551e02a82508aab1bdc2aa4df186f6091caa283250e561c946f88622aa8b1b24369870f0e46188aaa1c265018539a62978e68823b525c015811d064d51661238601064a1cac3114af38daa1b2429049e595e6279429d89de962f2bec58b853d13d52bce2a4854315e52bbe5779458a9ab1b74a6a55418b52068c8fc8840aa7f1c5c33a8938aa7b099c37e86090c7554ce1cc9532aa770e64123953288f711ec2c2553984ce09daa9bc9330702479487e8276844b089461355358aba3aa28c5c35f231554ce1af8deeaa63015480048498dda2122a97ccdf0b2232f27bec6ed1efa460a976c05925d954b601880ef019e068ca708062a97f076428194be9dfb1124563429d81de07240d1421d853a0a6410e86688d1b17340e7868c87af00c477e43d387ae0f4c396552b8cca4c3a806c15f02b24032a94c6030cd55476a8e8806aa4f424c19890c4aa4b034403255238dca4652a90c76500c5547e1d3951aaa3b3284a8dc2fb0721546626c8504aa2f32841c7551582a60f329d7c6030ce64ebaa89c6d30d8a0d62a88c2fb0f01543e17e83a7066954367bb82a0aa17054ca854e4581463912a45c3a12915475639e91d4849b19f41264f1b8cea3c6a4dbc739136d05ae07c816aa3031be439c837129f91ed606387b490a7055c429428783924602057c287015d20c603f8830aa17072ca5f5509887200d403155078f7a1d9403080050b553dc603f8f70a30f011c8c343d187a2067aa82c04500f1256e1cf895aaa07099431d55018c424d8420554ff873e1cb2a7ec55f0e2149fe073927ea7db4fb4a5b51498c0245229c6c0770286155c0cb4d5d86160c24300841d08164e3467f4d259a4a34142a28d5ca9f7409c7db8155209553e604b82c2a0f7013c02981be905742dc83d90071056424aa7bc3ab26fd53d6042808b0931296e52d9342a9e71bf4133814506b1) (ReplayFast.packedGroup 6 0x16c489852df82065292472c8e500c94ac60a88159028e3f423cbc51d1fd5199e21980c51fce3ca4072844f1faa3e1c7f481652589164e2518fe68a373f740d084b91e16384c70885931fca1ddc2c092df0a36469433387968b2712e478580c505ba016c041849f0efe07842c98fe91cf2143c7f1842907d211a4014864d0541164e02d815b0b2546de28082d701ca12b4115862f236d08ae3dc87bd245a1e748a5813b026e0cc400180f31fbe3f841398f0b1fae3f6c1158fdca36f46dc81c8fd6802300440098137235a16aa905c137001e16aa036c06d245e482c933c1751fbd497e24f84a11fca3facaa98ff71fb948be0be8fde80db05ec036521b91ca096a039c2c91fb901b60a18e131c2205cc0368fe724363f841a683511c164492036c1790286127c2518fe51fda022c1fa95530eee01cc37e863700da528a905c19b068a3f647c3814302a20cb4054849d1fd2384c708819b06920cfc1a18fe124363f9c22192c527c61d7c315920aa437050c0a8832d015212747098e111f463e1c0cd834506920cfc7ec93e31c1618ac4af84491fc64adc3af920ba3fa4e9a777c3f5224901ce24e808b0942128c7f58fed07ea10a40398c3c87e70fcc77751f3801e095a8e8c0d300c946160c48fdea2e70d147ef514982f60bfa89bc3411fbd446e040920aa207096c3ef91fd0002486a872c2a5102542ce07290a188aa30f282fc58122ad264e317899d132540e61398fde9fe73f9c31582c9133a115402f8e131c224b4425184a11fda3fac7fb8fd501d230f47f0921d1fa214747f98776933b0004006899ca037020c24f92d09fe7107421184550c6218ac7f9832d274e47f43af92c500ca05440168149020a52127fbd01b0ef63fda80dc4b9084616fc2ee8ff78d4e3f9a7f9c14f230a040c70e4fef9fa23cb498b4fa584da3f7a344cfa51faa1a240808fd303a6471c7f04fa58392073c7e98feb0a3a3b527d1c1791fbd08ae10282a5045648bc520cea72a3507a61ed83c9039a07a204bc3a3012e071a2a2d3a514824d242a58545149d38562a185491ab132769588cec989b32f41d58c68962f313464e83a718712b2e6198cef074e325a55dc89d0c7e299e5158be1076a312a515c3af07562f3244ecc4d075e2272289c5130a1a1b5a4f2c9e5154e2aec1da8ada93cb534455c83a7159527064c48a67147126264c48a12937b4eac93349af819e497a4d1c9a305520a947f949a39fde0a9c81c499f93ca2c5a4c5ccff1315266e2728e9893270b5c9684991809e56fa4c4d4d91401260e1d483cc92ff16446db497581ca54124b6c4d9283d25261d794ae926f302c63883a71989249e63d8c15074e3342489c6eb2781235e681858f1a3522761d58bce90db006c014841688c31b9c436445588c211542c7889c9183099c13e446188aa1184325808b010a163c4a586792bca25b22bcc12322651156460845511560c0c2bc91a9129115e62bc912b03f61cf449b48c188aa1184042802311822524aed86790c964c242078974918315e4460872b0cf222742c8894f124e1182460c0870116162438c86dd08c21c0c042849707421cb42ed873e88ab118405f80b70116021400b80890042021c46b958d1312070c47587250746125ca7a89371226252c26a8251118211547fb4937810e022c4758579017e008ca14842891af235c4c44913922614a429d8992922725fc297898291af118404580851226235c24b94f5099a103c44e8591124f191c4d748d78af202f400b80210cf219f44608251124e44ac0fd893711ae0f041d595e89227021c0458589010a008c00b877b1225262623089490c96190c4ba92db134525a6177957692b319e48a4489d88c2191c4c44579913a15e248dd10522e643fa2bcc085010e15e40df489d913a1184323864b12b2246c4a4495992b23e8c4ba49598cf23e924a4c4610c8e267a49bc95908c1249e2308647126d246e2c7898891af118432389c09183118432388d6913b022c042801f135244ac2ee889d1c2a511244ec461225607dc4d485df010e022c2c586d10d7e1654493871903ba0e843968991113a25a44a489211182266c0989102913b022c044889d0cfe19c433c895912221a0c48d49598c8e2562488d573250922768f9888f107626f444e9107122126f63ae94331455264605e912b03ee0f04043808b0b161b54363801f124e05241b083568af30214011801f002e008484f812888c315e44c880170046008400f89bd104602fc21884610af21cec37b901b20bd26f62bc80bf00461bd44de84291266406c82f870f137a15e405b801712661bd405f80230852406c0ff8085010e06fc00f91d0a0bf1c948f0501b8ab245c43898725203644ca4dec9330af226f482f80850ac202dc0ff8023002e008484f505f8dea4fda4dec6f5137a15849fa501b810a021c0c081c2937b15e405b8085003e005c04381ff2bd9256e15482a7203515e605f80230af23c642149431086115e688a80bd0782256c4de89670af225124e3c67d223515e64e680bf017a022c0428089010e275434d8683075643944e4905f11c215e44d385890746070c33e85dd092d26f633a89b292b702fc05e8023010e10c44e394cf134e256c31e89bd2bb6273434c8681222a275448f80bd0116021c4b383c3075e43942bc905e92b7256c04380bf0046)))) (q (q (ReplayFast.packedGroup 6 0x764250925b00fe47647e98fd9020e04ea329c1a70866199c8a587650ca63e1c7ee86891e5a112c7278fe28d1353449624661889e112479692b71fc50fee0d380251c26384425184a11fda3fac79186610616417c1fd810a8ca711443294671aa4a001412b4667834e3f440138e131c22199c0ec81cb03a23fac7ea8fd3230a041c0848f87027210c470e93c08273069c7e880eb0a02143c79681388ccf069c7e880eb026a19447c38f2d089e194e9288fe68ca3461422994af1fa916b679185178d463fb2100c33104ad069e03980eb004e384c7088101020604147e9807f034e08049d28fed05ca0b7c1718fdd1fc23f6c7ec94d10716017428b85ad1fd6194c7f291b3094a47aa28bd3a50ca23fb2265c4471fd108060d380b902023f4c00f81d503a63fac7f081f9987a4f020d3c01f03f2030c0d38fd51e520804235cfed0d4a3f720d3c2011fda3e8c0808fd303921da47ec82011fda18bc3b48fd902023f4c03f8073003e07e406180c5034e132c7f04201834e3f840828103004e384c708851704021b5c1e2814508d508060d382011fc119467088e130206041470e451783f2069c7f081050206384c7088e1d0d3d132e98587de88d718249fb420186a20f120fcc7691fb207e42358fdb093a01740808fd300fe01cc25c84b309763fac7f28fed03aa15ec328877f03c208020fcc0d303f111ae0d38fe108d63f7c1a1868888d712cc0808fd30ed23f6401282a11fca127403f807300ba1dfc0f0864d040215ec25c8fea8403127423541a7834e12ec0d381050206384c7088e1d004e069c2d681a7099604047e987691fb2009c08181050cce145c8da80eb004a384c7088feb04023f948d9838b1fb60a8433186d70a3e4fda100cfd324860174326866504023f6a333ce131c2216b47f584a51fca194e9fb865329dd16b628e93f68a2f069c26581011fa6074c3b48fd900ba01fc082810300e6009c00f8e131c221d94750849d018616b47f58517093e3f9428e8e1d2aa5145e0138103020a069c3b281011fa6074c03f80730ed23f6402e84cb1d42007c24e80c31c26384428b45ad9c26384425085179c3a199c3e544cb803e031406980c309623f9a0d3c01f034e031406980c303f312b47f341a79fda04047e981d30ed23f6402e807f00e6069c0fc8ea10f66132c28081011fa6074c013801f0a3a14547f58fe90e5e16b47f392f31bf9132e0808fd300fe01cc0e987691fb201740fc882d0f6e132c7f5862f0e5e01ccaa8864d2319132e0138de683f3040c08084a9094e3fac7f285172aa5069e7f687691fb201740808027003e18ac8d886c50df61bf40a6918d034e127425484a31fd63f9c2df84cb12bd069e326862b1fda3f4c0e9807f00e600944168ea10f6e46d43d6868f0e5e3fac0d384b52b2219c433b8298834f05440e980eb003e030c2e085bf0ade170c0fc81a71faa0eac0f5518d82023f4c0e987691fb201cc012918ca36318ac7f681011fa6074c3b48fd9020a040c03980251c26384436b8609231b0a847ed911b1f47040c0808027003e12a42518feb1fce4bcc28b895e8ed345cc0828103004a384c708826b027718cc31c86d680e71da40398e131c223e8c7f2813b0cc3009c0128f230c6e1984185918c9f4701cc7d194a506161da403980271c26384416c82d11fda3f6c31b8663231b52749fb50b3803e03948ed4fa388be1da403982c5004a09ac7918f6f8cea392a09dc13b1fd91da6162802505423f6c1638fdc80e701cc7ec4653896e19847b745cf83b61a241a18fe08a371da43df881c800705640e580030ca50fe625182d9238108ae16480d50396080c2d587b90f7a475c3d087b304563fac25091b10b9e446c0418fdb1fca19943bb91570a0215bc2d4422b8976143c73c84291fc60f9c92340b3819e0594031402381660fd41f6849501660074072807900463e8c7e8402381660fb47f1851b1fd210ec25c802301ca030c162801d00f20fe48c28fd502560654139837f070a4d143128fdd195a34bc68083c91fc214a4859822b1fd9146e2ea877c845746147ea81cb04e209cc7ec8fd704564812059c4b9297602cc7ec86371fda11543508fe701ca550a09dc2cd1fb902ce059813b1fce46147ea8073297618ac25c84290a0214747e881cb0f2a3f84069911b1ee23f6c28d8fd2816704ec7f391851faa12e4214851d1fa2072c28094bb0c5602cc2518fed0f2a3f84172930b16011e56198924f274d04ee8c28fd5097210a428e8fd103961404a5d862b01ca46dc7f690b31fc2115419880c302760b7c3ca8fdb23ae46328dbd1851faa3f440e591b6a9b3007403c54af82b63fa2069c0d301ae52ba4c9c2d71325534606a80d1295f3f548c28f86a94b44dc7f054a38a2a15a2a22c4a90946129c7f58fe71fca113c2be541f81023f6a9fbc4bb08611a6617184bb0d3146168c2927984e23f7a8c2d2511fce11448c252518d4e3f728c2cfd9278249e47ed820724a2038c8c28f4d00f23f5c9a2801d005a1f2c31592030f721e74af3822ea4a3461402480e324a14f067f693a58d463f72580cb0102753dce2878f72a4f312ec071808924f14d263528fec84bb075c02d833123b2470492d926d001e09728ecc00b001a47628dec081040e46f298bcfed0172128c25484a71fce3fac7f293170c123c0a98bc42322ae) (q (ReplayFast.packedGroup 6 0x3f6416480af1f0e534402c84ad2782115406182df1fb6020405491c122361d8c3158e4f225a3f8a054d3c1095a115406182e5015102c60e58fd481533f8425681d703b607347e88feb1faa14742ee85be814f3f740d38fd9059202bc7c394d1093a029c054822b1e5a3f847858fdb01623f9c09c81751fda44b47f1803500c21d7c8fe862f240502c60588feb1fba069c7ec82c929a202bc7c380a7015208ac7f084a3093e3fb47f2808b187905d609c8fed094e3f94904849d1fba069c7ec82c929a202bc7c380a7015208ac7f08f0b1fb618ac98b92030eee47f43af8660827302c47f58fdd034e3f6416494d1015e3e1c05380a9045642847f040b19fba069c7ec82c929a202bc7c380a7015208ac7f084a1095212947f38fed1fca0b9490440a9814e3f4424e8fdd015e3e1ca228fed01623fac25084a51fce3f94227920901520b4c7ea40b1a88a3fb40538fd11fba02bc73c850f1fc602c47f3844f01a63fdc7ab40b1815e3e1c0588fdd034e3f6424f84391fca0fecaa940a7815e3e1c7ee81a71fb2008c7098e11014e051c0a4832d0a32145428e8fe91fd6128425484a51fce3fb47f2845507ea482422382df1fb61e6c8fe875f2a4a393c0168fe319fe493489640a7816202bc7c38fdd034e3f64a68802302a201b40a785150a3a3fa47f584a109523f9c7f68455088e029c2358fe10f563f7c0ba81391fa9069e31880c1034d18d61f6802a8c6349447f385cf895a164e22a80c28a2f3f7c2e781d91fa111a621c83e923a21a043af87ff08d1132e9588fd487c700cc472434f8f2e3f42057cfdd0a2e11543538fe701ca12b406194d1230a3f5401182e305be0b947ec8fdb1fc20f2481c8fd704ee1d0c1a780af065a0cc41f18fd088d70b24a6880230ec649b4962867102a237d479643fb897e0b24a68862b20363fcc7f2422b9fa2075c7f741a788aa030c17193c08277073c7b541398b9a0f240f540d39faa3e1c7ee80d31fb23f547c380a9093a03ae31b869c81a702a440c921d065a0f147f040a985c60b947ec921d1fc10296332957a804711ac0118fd90c6e4f02039c107021204ea011c0a91f0e11ac3158139065a069c7e880270662008c7f08fdf014a07640e5812f1fd63f5425c83d51cde3f6c90191fd0ebe4b1421984290a1e132a011cfdd034e3f4409c8fdf06623f840548f87004611ac315807301d6009ca6885170976034c1ea8fd502b2541c8a581370a0210a4219899d25a1034e2358073004618ac0d38fd102720cc47f0887505ba3f747ed94d1223502a609c81a71fa2164c1fd846b0046069c7e891851faa072c05490b31fce034c3158e131c223f7c1398fdd1fae479c351807f1fda3f4c31a863122e902a6315826505ba3f747ec8fdb29a246f2011c0a91f0e04e40d38fd10456008c2c9cfe106620fee93c8fd8804702a47c3849d08d6009c00f802301863c2c17293171fda44942c9402380ea03940118fe709423faa115c0a91f0e46147ea846b0c56069c7e8801902a219440ad956100f23fa4138827301ca51147ee8fd91fae3f9c1158fec815304e419681a71fa200940548f2d02b251147ef8fd51fda3c8c7ec83310d123f82054c3fb015202c424e846b0c56069c7e8807301d6009c96284330852140409b914b2a0e3f6431b8fed288a132a1fdc05f016212740d38fd101d61d7c8f791fd026e14043478fe7093e497c7f283fb1fb203a4329468f804e127407580b1034e3f443af91ef026e1404214844f1fd2140c7f58fdd0d1e134c2df468f8ebe47f424e846b0ca63f64333c6370a2d194e235862b0272069c7e8833124063f847858fda88d7069c7e880eb004e11ac218842b0a0249447f3844f08a23e1c7968653016202a409b8b0b0cc1194e013846b085649447f384511f0e11247f18035089e069c7968433086214047e880eb0ca63fac0ec813722961d9403346539fba009c235842b24a23f9c2288f87034e3f4400f94d10ca6072c0eb8fd51fc23ca40fc4653804e11ac2158433086214040d38fd100e603ac32981371de6452c00095208ca7009c235842b086604e419681a71fa23cb40ac844b1fbe3f547f180350cce3f6419886531fc23fb4344c3d51095199e03990fd1fb60204976446b82720cb40d38fd100e603ac00c8025018202ec24e84b9096612b425d826b1fd63f947f38fed1fb2076404180d306623f847ef846b1de605443298079238e3e1c0ac8fd48ca73f44219865113263e1a235c4ad1fce034c0d38fd100b6127425c8feb03b201cc2598fe5010620043af8139004e14040988503085a3fa422584531fc654247c34139827212b409ecfe7097611aa09cc1a71fa201cc01380190ca610a421585010c56199c7f381391f0e461485980e51faa01e40e5826502a22c047ec41399fba199c7f380270ca610a427485010856069c7e880eb0272143c7f581d9027a452c34481591faa3ca41694689a9a218ac0d38fd100e6384c70895071fb204ec31b81071fda3f4c2548f7082733f74a6880270ca610a4274914d034e3fa42908f2d0272452c3b288568ccf009c3298429034e3f443338feb0a1e3fa43478f870d123f72347d1850046056c7ea4689804e194c21486671fd6143c7f481a70272452c79684430eca1a22333c0d3004e194c215862b085213a428081a71fa201cc0758e131c22) (ReplayFast.packedGroup 6 0x20660b0895311a6222a1ebc0ef07ad1ffe2528f268fbf097ca4847cb850a4e7a3dbc0ff25d51e6e1b6826307765232023c36d008d1e5e32b8f83071d1dfe18194d528411da6705842c808f1bec133919b02861b5436786c10da61094a42806b008e09d23a1ccbb17b51cbe9d58c3e8e2734fc6e1402da4c600b234fc67523d91a3e0148299053e0b7c77f46898c22051a338c18512e9199e1bc948a8cc354049b08e8b08164ec22b0c5610df21c4a329d32522fe4b9a328cf8d235118d61cc953300a2462a0cbc3a30381011e0288047032d0d8e1818363292118c629f8d5684b319f412c4531873e08fcac244cb8a62132c2a185491a8116b69f495b48a4b022c25a80c28a3f1c8c39583dc899714c42658d828a2f133424d44cb8a6214f46a4446da09240940aa8fb488d71a8435190be88d335e42cd8d9687730ee453b8a570a4a29921fdd4fb07f6403c0b18f9687f705740ab8f9087730ee4a068a4e877314ec946434f8d8e1b541ab43478e7a0e7474d433d8c862ed2178c2cf22350b4e0ce838b0b16117c98f425d88da0c4212cc6dd29fd095e0868f3a84570cdc2819182842f5624947828b04b2068a100d3a30b0d07e6142958883d7046c4e141a78cea1bec36381a71d31076ea2a8190834f56442df414788ee376209ec67d291d04d669f873081d31b4c362835481a71a042fc94ac818b19ec12191fe816312840ed8800815f26244e083af076a2852055c331077246b49d340a9873a0f82053c0451bd5025e06b8de280db0e648c5402da4ba4962011c6950d3a12dc337400d88e23dba000cfdd00020b2c7f082c71fb60b347f682c91fb244dc8894001800201b47e880a7015e494479493a501a63fb2000c0a91fb200340368fd1014e02e40578f87000205647ef8fd506823bea000c06d1fa2000405880a724a23ca2000c00d01523f6400080a7018a02bc7c3805923ba00b401a803300463f8a000c06d1fa2029c06280b9015e3e1c7098e11010202ac000800b1fb6018410a875f0f224a4c8f78677026a025c1e98874815300340578f8700da3f440548fdf02b23f541ea813c815300340368fd1015e3e1c0a383c701521d940d387ad1faa072c4d740a9814e03140578f8700c203a400080a8834f0f547ef4147801a04f649180a681d3029c0368fd103963f5479481d91fd603140578f872a124b147f184431cf23fa2054cfdd00da3f4405380c5017602bc7c38059100247048ee920d0ebe49b40028501258a16ac21982f0801b3f7405380c5015e3e1c02c806d1fa23f840eb800d238249b490388010ebe02a405d80e91fc604f47ec83310fbe0804315800f22fa140443d413d815201b47e88fe103ae02bc7c38059014e031400688010ebe03a47f1813d005a00cc011cfd7041a029c05b80230c6904f6054806d1fa23f840eb80af1f0e016405380c5001a20043af802323ba4ac47ea813d1e5103a60578f87006a051a006c0a91fc201b47e880230102020c000800d1fb63f940748fd7041e54c47f181470ebe47f41008fa51fb1051e05380c5015e3e1c011813900c23ca426540e9815e088413c80a901023f6c33390fc81533f8405480e91fb104f60578f87014e031470440e99fba03a4005832d00da3f4405380af1f0e1a9c7948fd507923262074c06d1fa2075c05380c5015e3e1c02c88010ebe1e9c09e80e902723f8a09ec06d1fa2075c05380af1f0e3ca47ea8fdd079226ba074c06d1fa2075c0578f87014e031405b80231c2638447ef833d068e03a47eb8033088a4bb2074c20d07e502a60368fd11fc2075c05380c5015e3e1c8fd832d00da3f447f081d7014e031405d80af1f0e3cb40ac8fd51e5202a40748e5b1fc503a601a813908724bb43af800d23fa095a054c0af1f0e029c0368fd11e5a094c7f081d7018a02e405b80231c26384428086ff103609741ae8fd30c561b548d2850f0b0a41041fa8433089633fc016805704824bb4ab4941e80db01b428a8fe9015e3e1c223806d0a3a3fac28a8fe9015e3e1c7ee80a91fb2029c062846b0f56209c0748fe70942172c26240e980da14747f585151fd23f740578f87014e03140738fd502ca073c2e681eb1fbe0f1c1e48fe106863bda054c023015245cc0a340a99fba01b47098e110286146428f82170b5901b60118149245e008c0a7814900da054419680a7018a02ec0578f871c2638440548f291faa066c7ee834506860d2419f8fd91fc24f8c16481cd0c56440a054c0af097e008c0a480a724ce03a2053c13d014e12e428b8fea814f04f40538fd103ae07e47f040a7845602a47f380a71fba069c7ec82c9015e3e1c011814f02920cb40a882d30ebe47f43cd825704b63f6c002862b0112554c43d80c31fca3f8c16f84691fd90b4e11580a91fce02bc7c38fdd29a204e49628fe308664b22115c22b1fc204f41698fd103f307440ec8fd31fd6021c0fc42d381523f9c05381a71fb23f74a6880af1f0e145428e8fe91fd6110c2e5846b104e1312115c13d03ae076c1a7417588661dda09ec1751fb602240548fe71fba04f406182df269104f6054813c82eb02a47f380a71fba069c7ec82c9015e3e1ca6880590102446c8e0862b0ec604e47f183ed02ea1f2c9a44175815e3e1c7ee81a71fb202a47f3876302723f8c219844b08d504e601a843923a102a60538fdd034e))) (q (ReplayFast.packedGroup 6 0x180c8bfcfef149945f619883db05962d843ed428b840e0b3c1455175853a53843404faf8d421a8c7d751738cee184414a866aa2a343f4335492f873e24ba8a3c77923960d528a0c4ed021544fe044927aa26f140c5c84b8b9756167c5c5511da6c636da885d10522164b9a87bd4bb227d304e0229596942313942904a05940a304c5088529140d304e2958543182528165028bfd0a6e30224adc95b000142f687b86a32179446e6ea863d1b9d444e58f863d1635443e1df90c2a20f1024a5a46818062033c0af80608b6f1a042db4e7586c239d2881c84d255142fe36486d30c7542ce1108c26a1430a5430894e2a0830a5410f503d88ee3dba81cc19d202140de4a48c60a03712c426a5011aa3a0f32807c5e90be216540ee89109fef3e4c0ae90109fe70a04acf4ff1a282201a7f7c6931c95262e05e8cff13153fb603f857b094a501a7f5c235048200aa4c5c6ff221e262a7f4c1dd29b93a261e6880710121f8c41d8e889fcf0ebc1d58b269fcb532c5a84fe38c8631aa7f0c3a71f291e560eb87949fbf1b4c18593ca9fbb09c41ae4fdb81da2c3a168c2d505a24212565c2212549299e5338aca9fb30eaca8d4fd78d921b0436786d52a193f567ca838f172246b49014fd38206053a7e8c6d30d921b3c36a8f77252655ec31d4871894621c2282c4dd0b3e14121c4c3b507113e961da91829f471b9c3708c149f2f34fc6d74ba783922e9a2a4c1e30a9119461238650933b07244ce4f918dd64d027c6c39b2b353da60ea8f689f0f0e74a7c4bbd8da22ef2047c1d3011d1da635e8768973b1cf4ae745618cfa2e721b8c3710ac13e0e1c293748d3318dc34c40a7830a029a7b9c4b91ee53dc61bc95de9ed71c5caaf4f3bab6656ea796c0c72ac93ca6017957c896f12dca954f2782ae52fa371c7030dc53bee39c92ae8ce3116c3384cf98ce633e277bc71709761c648ab933b01253ba61d0949a90a703b44294e398616529a5dec4eb27752eee38f94c083631c940d8482f8e3220ba371c6e10dc528f651e945a976b0c249b34baf8eee492424b457f8afe488c9124ba78192079a5c8c1d12add2e0e0c1897496e717c4391849296c3481c93691f31c712ce62c091469233056c48c47698d8a1b4c365876893a319e4266840f09251526a5b89d10a912a7e0db849693f70e9c74d496d8fe20cd243dc38526e5219643d845c8a1706742c5433d867a4fac5d344bf86d60d1a19ecef717760cf478c8b90867b12fc5de88651dee2eec39c833d0b2a142c995893322e22ce45b085230abe2e0c4b689fa8a17142c5b9486596e63bdc5dd86f50a1719145da44bf8a163bdc5dd87392862156c9958bb50be226c459c942f0de212fc5b08bbd25b21b1431e8687175e2194aca82ef153d142e77b8bbb067a16540f881f713f62d8477486df0df21bdc59c8bbd25b22e449428131111e3df440186b50a153ba619e85d91dee3ba45dd4e9b85fa42c2720c6eb075636948e287349c2f13342494e11821a4fea6fac367068d0cf66fa833d0e7238426fac33d0e723a6c5dd4b9d881e4a825a6c26726050cf619e8efa91fb52e4161433d867a2e745de85510ab62e0c6fa8b6116e639045a68b7325de23f470b4b4d8e32510247ec67917221bac1d18b4d153e0eac17788650d0e23f45da80271e171bd430091ff270e4df2432c73310ca1aa247ec67911fa19fc3438bb50dea3b1430091ff081a105431d820d005537d619e855b16e619144998bb4867b0cf4ae78b60867b3c2c4fd8bbd1d7e0cf45dd91710df21bd459c8bb50d0e50ca19ec6e1067a191c5d780c5153e0bbc6fa92949e471bd48b84f0b9cc63bee5dd8ef7a7323a6e19e864725b62eba731c55f070a1c525cec4bf173a07c42f74b9d970612fc2f489fb173a2e442a8854f1c234e645dd4b9d977a12fc2f781dd03ee2d847088bbb0ab62dcc5ce8e418cf2385e3248bae973b12fc2f786d90a02163c5ce8719246e1ddc24b4e119c22441a709c6db23c5384644087fd296e2d32704d50f102643fa6fac543170537be33d839b26311a0634186871ba116de6ea86811bad11e62db84790185183600e895e8543182430682a0949b19bc33482df0d39255639e8954947b28f42998a4c947b28f429b854319f928f651d85291479379e04092709347014c20b49239246268c7f84de38c024d7a6c1c25322b1350617d831485c30b84135436586ca37ba647c207247d323617e92ce988f17cc35591510cd52f6e0a386d11d5515262a49188949f44748c449c1a24e216a49fc0e90c750d2e297920e8343068439087270dba293c17289c10fe60e740e380fb010e12f41a58bdb248a24fc24c8e6327a20da41f24bdb8db61c8439386dd0992448caec898909350d2e04385bf2856132491941a185ca06841e2433b8c92191c69e41a1949e0b944e087f3073a071c93a84bd03420d2c2df873d188e1bf472086d706760f921a5c2e513821fcc1ce81c701f646945279275010e311c720882f06960cec2128ffd008a385a585cc710b22323a580cc6f0b22323253bc1cb03cd293e1728c3d010e2706ab583c0935f0584445499d82be54b24c9c40f2b0d262602992f9082d248e04689a3206e0aac81e48e59c1610a2469c02500523a5c20b4875824e047c925485780a6313a416c68327dd209e1d383b51969206e25285cd0b51) (q (ReplayFast.packedGroup 6 0x45021a5c6fd20ba0e8418184551cea09a41b0958504ce0d2c449406b80d641741d0864308aa39d4134958511263d441b083030dfa099c1a5c425296101ae0358643069632445d68dc914f21b8479c8d62869701ac32587030696108c926833b16de290c3708f391a010d2e1e7806b0696297c6c58b8d18ea1b8479c8d4286974c2c74482670dfa0d9c1a58c970b361d74444867f074a24fa1a5c6e50e0e21e43f18c27044255d2035c3cf0c86192c381834b0a5e55540f7836900d639a4687434b8c863d440f7836900d60d2a734c36926650d2e325834b1d1101ae133845502865524090806b03210d2e13386fd0e060d2c110827b00ee0cec7348d0e86970d2c6c58a4f18e90d2e13386fd069621e43f18c27192e39a673492df074a19fc85f9214879f0f3c3218f518b22358a744c59116fd15267a883ca879f192c744836d261615249ff86e1079e312c5ae8a311e7232f21e7c3cf075616446344e898c964d049858549268a0e949819305079e3a245d945498e06493419d8cad0a92290a9a2c26706a61bf4a3b842302914d0613386fd26824854a4693450a7650929a2c267217e19fc32587032666493419d8cad075644329a0c64b0e060e94999833b195a56b498c533380ee2302744c1e31d12044c6b443cf879e078c9825319a31222043fe910d262f1a8c1e5530b8a76509a1e7d10d23121a8c1e7530594fe39a42118a5ea607108c6778e6919914c0671c94b0a5d7192c69052df8b3614bc3ae52d9a83654ca968c4e728454ac65b3858f16d507f60fe83e4a4b70dfc8fd42b386fe0aca923c1532715490e654858f194947ce11086529a4f349c2c88d06942316c45084bf197d616445f85163874a132a811c7e3264d3fce1d18e289e73150c8f94eb5850a4aaa740c1310b3e3df24e2cff3156524be142882c89971cf40fb80a884af095c62f8bf91a7a0ed43768d2f1a0e132c4978d1c8997163c68342b38e7a458a12bd5a90c8e0acc926833b17e62dbc1da86431a563ce42658523256214a492d8d0f03e213940d885b11c6e1bec2f58521090604ac12b81c68997443433f8683207a34b2159c4cb056634f46978bf918be341c37683b5125f27143fb892e938b225439992a911b219fc69a903d1a7124be1da86ed251e56240ce82810b22349ca678bdb1a2a34e426c88d90bee323444642b3a49a0cec92395a90dc20ed449792b10a86048c1bc89c5077e191c15949c589f2408a497c33b248e3ad401642b3925e0ed41d08ae5148607bc0918667038e0704110808d033a4a3c3fd87f708ca225415986a30e650bc61da82fd0dc2442c8828e8110f221dc44089c5039e32843f287fd0952562419a8da501aa0bc27b4c88d11b124be1b98f71125e08fc921812704fe1c8c7c380789d6b1bb41da82fd0c561c1c75a89c510f221dc65087e51f2a0e3c19a80f324061ee48fc8f68a5932fac2a18a02a56f47ec60052b1ab7a56a2923d24717e54abe11f91c686770cec69852a597d634662c78bee8d271a4434980c28997132c3238d18904f25244138bd6a5431a9c87348279292209c62050378d2212cc7254949a06e0e9c4a48bfaa5371ddc725528d9eee0a7a93dcdad13f549e605c82e300f209e293ad1fd264947ae37991eaa4e3348c2c68d1aa4930e8c9245267aab64e42926d24d18bd2396af088e4a4cb1b54472450b89ae117c285525f8502104a92ec7ef2161316662c8c5ea4b74a6c6905259873a54fa928c67d2601493e1d3895ca4870dcc1cc823f248549363238c5aa49319f405182c0a48f191c5fc5243925e09fc0bf83e4a47f16548ea5233882a33e223dd18b08f600aa917c6770e5948a60939498a43b03e40a45213a5be0522906c6c90e1d4816128827a92ab19d44aa51fd8442471a8fdc73d073a48a28f9c113232947b60ac81531bb547ae09882f926d9479ea0b90faa3c7088493551dda3fa1d7ca9251d9890216128ebc24724d547461d182baa38f0e8c051867d058546f61d1867b25dd46dea93904aa3671a7c3688e98a35b07cca374b9780a64f3a411c6690cde0b7cab446398eee3a72319c40f1e1d181e2ac86f727e9164e303820d0c4509a60138e7511265612039cdb3050a321a038c26900e21ddc89295c300e210a425c86370eee208c892806b04c2164c042802b04e218cc31c8269182601cc8d691b303162e5c24951b38f1a4a448d8d0d521831a8435390c0a35b07c42f78725038101c62c9808504ca01c421380c2a337192462f459384ca01c48cd85929a5b34b49828dcaa353021c061519b895a09a42598494972f1c8c38785ef0ac52e2e9ce8b8b172d44be39085e891af1c8439483e49047484c049426984e209bc024844d07da09a4274844d00920fb4137944f085602fc06080bb00f2050c46b4269889a01241f6826f04d2208c21580bf0182235e469826a9047113402483ed04de13a6af5841684d31134024826900f20124226825f07da099c411944f09d210aca5d93330ab2154c8b688d71e7a44842c8864b1ad944866cb858f1ab53cf63218d5491af235c32184cb9e7a341a134c3ed089a499402495bf016e02ec67f842b08520d5c1348633225e132a7d1cccf19f6167c66d4cb98dca3e8a265d12129d90ee626583b889bb137465c518d8e321b5c8c5c4ed09d600aa28bc67d0a2d254e0e58952a30b) (ReplayFast.packedGroup 6 0x92467c86030e2e1b6c22a82672706196433f83ed221a33fc1d283492b4516f609f816700d6190c32586e30b7a2e048d18b668dc7019c035813f0a861b8c1b08303048e51644c98d948dc704fc32191931772019c2a186e316be35fc5a546e38c8604fc8c980670a8616445d2806b1b2a1cf442e465999f219cc30187170db61bf41338e3907da4c2a09fc16700d6190c3258067027e49ac67c82210cb21b8c88b8a528cb301ac6cb813f80ce0544325864302ce01ac8c986e3223a1c1c43b9109027e35ac6b78d450d06236496f83a51ab63f8c3218d7f1bea32fa203c2852b423b3c32c413f82a2447437181131e7247dc110899318b9019e09f864b0c86059c035806719f2101c529c40f1a05101e3018a8119f1019e09f86432326192c6818d6f1ad61a0c0b3869500d6103c3218a530c96340c03b836d1a8a01ac30a90d125be3eec01a8d5b00ce15743b086b10f420f9c203413f827e48cc0358cf90c065654207926b0c06192c321858f1a36051c34f82df1ea548ce0358d978c0633e40b38a8187da4b6ca73413f8c96190c0359193027e2a1469b85911b7a29ae207943a827f464c035813f1b2e103c321806b08aa50ec54086830b1e29ac33c89d11e1e198422f85f328da16549ac4d97a32604fc035840f02ce464c09f864300d6115433c8661083e1644263858f0b7e51b46cb52158b22360209fc6430c9601ac22a8a450b1e346c33c921526c210542068cff027e00aa90ac06b08aa561c78782490da6163c7458d1b027f04fc1e7c11b079d464e0b3806b2326468e9c186fd04ce12ec99d8ef708aa357490a92f6a32701ac3008167228708e4a7351178226150c8fb498baaa627423e9c73d222d1f0e8c58584883f554c249423987da3c3a0b3c16700d648cc11c86430c961f0a0b3c70300d648cc0cc81670472107c325898b0a861f4c6ca4e69874a0d1a6cac64b0c8601ac69b8b712a7632bc6bf8c5c94eb091cac245bd86c20c0c1238e04883f01ac91986430c9608e453a841f0a46150c2de8d02883f29d43258643047201ac919841f0f871f4c681441f80d648cc20f87d31a6d107e08986e12312464c8fb88790d6a08843e1841e94eb01ac91981990c9608e40b38703131749843e9c54f0b79187633d87d28b7b1bfc22a8679260619840a28a10883f13fc1ff9586847301ac919841f048e08e43218e88847301ac20f8239044236540cc816724661bfc22a86430b5a3afc37086791fbe19840a294f1074a16f48fb910d02261a0c6b545bd94a6164453a441f9b2a264c03541998dfe1b6c22a87170c0619cc9358cf922ba56549b093332a620fc4411416782860db437f806b0db6115473482490472468c0b38077271a155c0cc87b72286107c20d8cff131616f4417828d0c3a11728d1c06b1cd208e4124814324661b6c22a8d950aa643dc78791a307da53b26cac06b2466190c3258d951a4539a61b6927900ee09ec1318e68a4f301ac33c836d028601ac31194e5074a48cc87b85230c86192c69d910d1a6d48ce36d84550c02099c9c18423084a3bdc213948924664c2c999867324f21a6a999c249047200aa93cd3b70a5e49e2985c455260b47fc9b08249005548ce1338427270611541b6948d2a9248cc99d5303881e274467c9156a5ef180437e86db0c76108497b43498692484a97bc6fd2676484cad1501b9dbe406a975c07706da09fa926d2291ce9457636d87170c0652228a0c3fb14b6436a314c4550c52103474b50f78c0a43da527d18911021ff443c8ca10756293c97b8da487670eccad58d42a23b44746a2853714a544762a1852914c13cd62c68f349ea329cc29d8a509d7f36f42c88d6e9d132e942c88b809cd716446a24ce199c2164465f4e6980ee0db422a85572a96107c0f64d958b22340a673d11d1b29087610e866c86870d0c1ac4c91831a05dc1ac4c7da84a35621a1c3030686052407c832698eb0264061493fa09205647da487f8b1e164463e484da452071a3acc5430a7e27ba2cdcebf079914be02a93b28a0f33142c88ce686772134399406b8c8e01aa0b3c54f22b901ae03588890676190c03581670e06141c53c8ce90c8637246488d7f0a86358a19dc70300d6059c32585070a5e0cec52186e106962dbcad48f3918b514be21181668a0f154c0a18507005a0db403b81f10331141e2a98455008d0ece29b852914a10bde18594ea8337309c7358da482cf059c381802d00d6190c6c28dc91112190c674819b14f214dc6bf8c908337190c82e81f106da157403b8bad0336358c08685292a4632420b3c06b1112059c65e81670c960bdc52883b31a8631a429b8d7e8767059c6b442f78a5e34020b3c06b0b3622242a1834b02ce2d7466481132a46312a0b3c34b04ce1bf449f85431afe462444087fd10fe1d6443b883510f21f0c370864b126a2d2463a8113237e136498c916123ee13fc17b83a507620ecc020835d0256141c0b385a525d935fe1d59318927f150c5d98d8b0226548c64b459b80d6166c444c36723f5166e325859b195a14bc518459b8b3629fc52f852926320eac50f459b8c961c0c297833b1a1e14a498c83ab18b514be1b6933280d701ac3218db125d6108c0358d5900d6190c6d8834b174635fc37292eb2642483c43c87e30a5e29cc79c8c868a5f099c1b6807704f642cc64343cf8352)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x36cc8c892010e0e00f427a811110f23a3c65085fd0bf600543a091b50f6208bc64380732b422acc0e981a2821f0ce40f183490dce190c323806b04721c1c43b810f0b222e8c6ca8a728673078c1a486e70c8e01ac19c83cf00ee496c3838877221220d42308d2916fd1186035855d0dce191c23084cd08463aa46c384df8b2a5462230c06b0aba1b9c32384cd08463aa42ca93892a32362a1e7c06b0692190c32395d31b8a01dc92d8ce91a46372219cc1e306921b9c321864700d61c1c43b8239079e043e4c38b7f14a226146b282f92322480401e810f0672108c6a143398fca04c4858833904060b542d587b90e8a17ec26f8780879f191c1a4806b079e29ec2668a7f0d06442c3ae923f14610f3e1a4864700d6365419e84cd17661a0c885875d247e2d7211cd5d31ac6365453c41e3869201ac1e7846118020f3c0358455047211841e783490c8e01ac22a85611ab2294420e866706e632f40f18c7c8ac3191c03584550b2236cc20e866706e6337c3588db688c30f3c03585610a4611841a486471b0515861e7806b0ac20d24323806b08aa2a7455d8ceb227a373255dc64708aa01ac54e8abb14621ac453f4abb80d6019c3238455153a1b9c38388770fca442455d8a6711b12aee0358cef1576108c6c54abb93f6325a54ec373083a199a358c68322150f3e1a486430c8e358c1e785911b610f3e1a48dc50c86191c1e7854314f20de434a8dc90d0613e40919028879f0d241e745618aba11861bc81f102463a521e7cdc50c86191c7f18dc90d062aea1a4c06b25b601ac1a480770c8615847a88455153a103c4c986791e1e148c5b682210cc217cc369860508c21ac427781411ab60f3c79a43499ea201ac321856106922a764c9822123223a222b0c06b25b615821cac2fd072915860358a6b00d611542b089d10cf2198454e8fbb22ad2a767a886db0cf201ac2078f0f0d961f4c4c982210dce190c88e9191067a2a745af9439177144f61d793189803108c600411d823a0094a2450d184c24a2a823c1310a113f8e1b991fa9f7706a4a67440b8da60c14183840b27a53ec609889789ea301ac774c24713253b3e96d806a956b1cf455a4d8380d6108c1d94d299aca349665e8d691a470be434192e70ca6223c11082790fe2360a63ed2ff1ad107ee39e81fb28510ace1cd82b298b3300c2948c0e9857411c0ae8fb0984b019c3238c029803191c5f7463f8c7e22725f8c58f170d2c5e2bd917495772aec886489d913a2c5a2ccc59918d12fbe9908c7c8b33300c6b28af5243232f2234c4690b324af22d6c5ad0c7e2b8a55dc06715752df66b4854314fd2db699e8b8095c738547a846678e0a091411b8666923730ac2c88c0a8e0b0e84702832b024e525a333c3a12452525c19345d1883a48a211cd3d70cce0c141838245083a00aa035c23900d61c0c016824708aa19e429dd587082a3ba2112c6e50dce3042035c0670e0601ac3258257027f090c8e3406b847214ec325806b027e1c1411c870312362b8c5be854324c2496c3218d3315ce0894657406b847204fc325853b0472246c571806b0c861742035c23912361b9c0fb839d0c8634cc0358ae695c7190c62e491b80ce190c5fa45d19a662b9c62e891b195d14ee11c864b15c62df429d86431a45089614282f921fe0e9cabb87f919420bb48b587f1100e067c1128337079a13e42e8938a95c7192c5718b670b222db2571c64b15c6019c3818257047248048c882210cf2188c2f98e8f09ea2df63218d0295c7019c5f84a53980a1644612406ba32a1c1c0868879038232840354881848e199a30fcda30b2e362a2a4d517111914e637087328473294c0628a5312b2192c11c8add16ce019c5f58fbb04424c946828ecf1a1108e611c8a53048e3eea11cc0670c3e192c2a4870504720cf45488b5316560bbc5bb83af288e471446c42398a9214a43828a530c3e192c03386010b1e13e429c888105f20c4c3f087e32212201c11c8ae315d22bb41d788d895c70bbc41383ca8473180422a9463195219e411c85b117dd220629192c9254a2fb42d88e371e1e11fc75445398e063004692853915c60bbcaf88c588a93187c32580670a922a445a98b2b05de441444087fd288e2dda2a4ca530c3e192c5be806715522f5c177867923fe0884413854897df47fca36933296fb464411095ea8c3f187c29f8a530c021c0c5f78d291fc62df492d87589fc74c74af54d298a7e148c3f092551a521cf48b781f70db619e4787848d17761f4a694c7031a4a34a457181f918b12fbe033870325920dfc95b461f9f76294c30086db0c962fbc787861f0b1e2dac38c87d30b224e5a5f7c2210db6019c8c88f0f0c3e163c5f787190fa62fc27ddd5eb14a53ce63f087e522b13b3e3f0925503f231526cbc3af25551836306807892370a1448d4d958dce0be489e4ba59e722f32583c54b0a7e2942540c70304ad294e03387030c96095a432c6050471217603a88648dc74fcc5834659820a0d5a314c04d00a2071a2dec60107da4df21a4c6430b590d0613f834104f1059e33c8628827f190c9cd406b833a5682033c06b02ce04fc03381510b7a49ac1238659170e2de4321853706922e0232cc06b0b7a33e4033813f0a8619642078d948cb3192c033854300d616f4935824702a204fc0b3834925b62dda1a4c06b24d6) (ReplayFast.packedGroup 6 0x1a61b9827e809b0134034423d9e9a01e4022832a809b1b3c38d804d07320dcc8aa832702fe1f72034c37300d107f615c82c30cee5432034c04d047a0e64034953300da18d4137817f1ab20d8c03c8a75016e0d640164069809a08f4455866700d20df44408ece80d322ac333801d009a0e641a6807901720f140f2404d847a0dcc0268069068e0eec0fe4069809a417426e91e500d11376026953b009a08f437f83030c6a1b7462784dd0b69213633a8d868b6b013411e953306b24794016404d86e647ec02641fda22a0e640fe80c30b6a13248ea40698ada01a2026c8ab06e601341278399048e3492026c39906e60134193812727aa08f46a4856d04ae118469484ad25ad118626183de809b22ac1b9823d073211840f78123291613c40c883e520e6144402681c1292e4f6c2398e4688c30c144558373047a0e646a4825708c225d42568cb709aa4b5c21280e110992c466118c871b662c448948db69d9f10940164ec38c922c6a757d19b1929352637b916689bb021404580b7017e137265bce87095a44b465b84d50e46038424c446188c252aa6a3c821099501a62a2806892eb15b41efc3df088e10ec2208fc48f0b1c5c304834a86ef1c5c304851286974afc968802a847b0e641a58373047a0df43c2434dabaa352211ec37323f60dcc1a583990ac60ddc091811f024e05fc4ba8c1d00f202e41f281e50e46126c24b823d06990dde1b9834b073201b41958327060e0ddc1f29073029e349e0ca8c1c86ef07bcaea434daa660f121a5c34b1a4e1cec1a6837723f61592693c34b0ac61cf41a685688697351c1a5837323f6349c206894b049d3a5602a84c29a4f0e641a5837308c2130a328cc1f0b1e30221a5c6511d2a1cf49488d2707be0d2a693ce950e7a1c8c754434b9a4e0d2c0164d279502349a754c777095a126474bc09909a913c609184f0985330242c88c289d2b3f8c1a68a3d1d2a0f7c12b802d06be0d0a74ac39906e612b465b43df87be10dc21f8fcc869b07bc091834c9d1f1ddc7ab8e9c8687099c1a14e138c9229f26e6c777092929965328a6f0b3e2a2a6e2c675104537060458475022136c633a8eff0c1e360c3374d998cee4c32694cd2903c9361e011866a9b070b7c14c4d5b8cd619b404585a29ab30e641bb873b07c935260bf832a87bf43cc2228fc686eb18dc7ab434d86ea0e641a683de8f0b1cec8b391350d9207f47a6832486fb0dd41cc878522ce0614364837c9a8f0ddc3c24d2998da457c26a4d258cf21034761434387320c0c37e835506061bf41a1423daa620fbc11e8416869b0c9c1a681909a4700c4017800099d709b49be41fd8e7a07f21c6c203071a572a671cd490262302266fcbf50c7a2fca669c4bd0b7d32de96b83e4991748341934c7d8b7e31b606083c4957716dc55d4c678dea0dec3874c658e32384a631c473035200aa62cd1c7082647a409e820f2a6251b497e4b1584420ac2558caab0b222ac257ccb150b222be2617c3b5255130b61ff8516984b334c97a4c1795fa14a45824b479ad214a46c54a99a6a24f9495d44db9526164454c43ad968616445a34133875a04cc19b411d89b60472607c581234130062c88b5497bf0a04ac44ba5a3d2400409e4ba397be16445ec4b6d98da16446454abb8d2a437229dc41b292d092e125867b0a752a7606b924694e7180487b4a558e322182529c39b235909a61d082688a0b1bac2824a2b8d823f42469c02111a5286e4328e9692ab1c5c4aa4a0d8e763e321a6c34d1fa526b638f871d058508ae375822a8f6b00bc3da477f8dba1dfa4d5c1d52a81214e018885291a7006c469481b839e206a1ebc16307ad025e0e7809683d303540f449858a9e453a382d11d2afd093e127870492ff55340a583071d5d215e6718591198114de29b85290a86286a29bca190a6e318a3a0c6c724c91ac633e94f88bfb39fc0e04057813e015a29fc6dd10ae503c62745338a66345c2948d0886b30c0c37e836104ce0d6436e8145282a506a299c5330a7e352a2ccd3fd1b8115864bf8d6889bb135424a4461848a014c19543cf8a4617c41dc407380ee048c039434985de369219cc6e306723664142887e86734dc4142823998ca1634633422f982e4d6a112c3b51d35078e6a3813114a9047626e8cb682230de4a4b811c821f430485e406ba8fe236200ac06b021e005453581e2802b01ac321810f002a019c22a81e3045e04446028b37141a044c2a1858f1836264c33c82210cc247dc7dd8224845f01ac774810e83c7190c00a806714a60446767810f802a190c323806b00ce30bc616810f022215742118c0f18b2483c43b9109099a30cc9dc8ea8821f019c00a86471416043c59a8c2518661b845d241db98461644601410f80ce01ac32380150c8630b40878455153a2f846198a2b263104460338647002a308c2c88c24821f282c2a18c02802b0d24321864700d61c0c00a810f18025552087c1e30692191c035810f16fe3594088807724b63492088c3490c8e043c3218d631b060052087c01503c60d24321864700d614a408783cf00ee496c2118d87171a33246918d8a821f0ecc2118238802b078c1a486e70c86191c03580670672043c03b801516fe358c8c892010e0e0884086842310f2328403991c70b3101ce1ce837f03de076a00ac6e70b1e16445d189ab135a)) (q (ReplayFast.packedGroup 6 0x1c5c1bc86dd0a2525d66768c31075e373a491c92302aa3e22435c74b251a3b0c142886a929f15043248d66924f15a451e8634916b38747b7451387be144c2b4437786ee15a2458c5e10baa4762440ca870d062a2a435d03f02aa3eaa3eec3a10686013c9d4469ba1ce11147df455780420dec034873f0dba095c1d0861f002a25d2010c3a1004114ee8178fbf21da439c01888708817467424b43c38c2204421ded001092d0c96234802a84d7005405e80bf064908f63048fef1ea619ba119cc95050a2c6a091d313093104462d182130112356a010c123046601a41df8111002a1a5401088110aad008611983c30cce008400b8085213e0ef44a780b7022201a400a83bf024608f429d8df10816258413585e30fb914ee4de83bf0a750f0e0348111002a08cc1e18811137a0efc091853a878708cc1e18739191608cc1e18739223e048cabc897f07da3a8c24a81b90bdd0f0e09181110d2a01a400a83bf0aad04461198717022219d497741118466044489d866684d722d431e88b0822308cc1cc81111c0a091c091802c822308cc1358f71022109ae09186d31f52199c00e83c304d51066855907f05524022135c23302461b4c7d48667060a0e6413543c3847e0d0a135c27f04ee09ac11e4399881219d423a8e168247048c1cc4191950e289453e8a8b1d6a27aa091c123078651644d08233083201a434d412380d20efc119841907861b54183892711023dc4091894f03e2199c0e08ed50322065403b825710d61a3c4bf83ed002a26f48d285850baa34b47578ec3050a42ac4c0c4372159249e49383988d37107434d492787861b4c119841900d20fb420e93d30d3728f42b4869a91c3191c1d9469b877e431420dc9bd0c8e299a20cc73918cd0c9634d8324878710941ccc4550ccd0d8e06083c2846701a41198926864b02241df89cd11c225144ea89bd139108ce1928eff046601a41cc8981064e21941df841b06c611cc2758585083216fa1b1c3630b7643ba4c0c069077e219477f92af0d1e260477f8b110c9234ea588c069077e43221ccc3251dfe08cc1938069064a3bfc00a89bd046621941cc88270aaa25fc1fb8419112616fc2c2489386c616ec86f4327912616449df83270b312606588859118d235a46b289c915e9224e449868325a508ce20e8325084a256477f80150466095c4bac649282508ce633897f07da1c8c7548492845b40b47c9843920550016116800504650c96034897f0af2199c1f6897500d200541fb83ed077e1a5420e84252036124c3918c67137a0c92493c6670af315e48f04325924e0c924bfc08b07ea199a4bac67529ea39144b6c667126f183c234c68f08d1249e66985848cbb02e405d869c84271a542d186630cba02f410947438e86249a44ec6ed0e6625b444747438e860ed465d8c4491274acc6b9434d8d0635d2192c563252216ec1a690ea824b420430c90e082230c946e0913b024a044411b8db090d70c946e08609024a08dc4264847992a33b46e794711b8d0cae49b948707560ebc5e24325848a3d92092c71706560c9409286d50d921b4c4234861802a16dc6ea8cf325ce30da426c6751bb2360c33448478dba37046e2453b8d2a14ea18ec31d22351f7661590c48e27133433a849a8e23187c00a47018c96384a320c7390e2118d6870843f1f7d187e38b88608aaf26f429dc5b7219113c676885ee88170e64413426b817209aa1a1d4970d1e0d0a1ccc89d0c82299a1bed06520da1a948354373a0ca1a9c83543438da611a4a4b40739b9e1a0c6e5406980d24174034804d00ee01cc27843278d0e36e2039c069009a155c039804c863b190c3238dc885c3183c234406d8532361a034cfe3009a0dcc1cc831d064e1b248b3806900da22ac1229497046e0d0c1be8c6d083a0b844358567077209f4228810e86fb0dcc18e806d068625fc0268399064e1b248b38069047e22ac12294970da61b3c36a82370dba159c1dc841d07ea10646e2829f0d2a07940f980c30b7e0b9c2c2826f22810d0e1cc8373063a0c9c034806d1156091429d804c863b047c026840b23ca01a41b9861f0686159c1dc845500ce4b6418e83bb0c690d5e2dd837c863b0dcc1a1811f23ca0c7411f82370e020d5c55d470184c6211a1abc29906ad18d620492f32aa6106463a849486af0d5c362884c8c3f0134205811f08aa106c96c42138c1e356c109869c88d311d46ec435783ca05ac1ab440b88d201a445582372452102c18e824506e61b7430f8719231608040d681e51ab231f438091af0b09187e034840b048e187c54c863d1e69187ea05863d224116d62c88dba89bb36842c78d6688d301a4455889308360132205c04d00d222ac20e889286fb0d3486d436386c60df431e93070c3d0df62348da90b2e363a1b1c3630c7a339a1b1c4691b790d3669f87131f2e165c6c94069a38e1b741b983990656260436786c90da60c14a9988ab00d2304c02686d506c609dc1a6841d04d60b8406081e50b7e06b42c3434d86e609dc3bc804d13021b248b383632a6601a403788ab08160c14183837d04d60b841a682e30a3e356a1bec3730dba0e6419589810d9e1b2436983052a6622ac609841d00990d361dc85670d2a16ec1a64363809a0dcc4c080690dba0e6419586cf0d921b4c18295331156106c609434d802a16dc88d8d3f21f1) (q (ReplayFast.packedGroup 6 0x26aa010c281033a2f6a002c005048e264c034802106f601cc002824701ee092c12240f780d20014123802106f601cc07b824b002a26f40ef810f255222543fe83cb05de191457541df802a33dc5f382e70d061bb4943410f802a30dc4308b1f075e473207bc959000901ce8eb8004809f45b423b8a4c800b00841bd810f063a043c034804f002a00841bd85b7077e26f434a837900e608fc84182a3061e09ac002863d002a16dc15c82812491001600a89bd0b6e211c6e58dc7262a325453e8c31000a22342fc931f286a1ec46508c8d03be3e5405a857501ee068a135c37b00d2084a039c015137a16dc039824504260a5c1358b1f1ba20a1415ccc371ba21bb46cb426b8c7a326a109c31919e5013e087804f00d200841bd8213047e09ac182831b1aea3d042c882b91b850c6e4de8677073e4aa44468ca106320c1cacc863d18610c6631e8cec860f18f464a43059ada16442c78dbb1b4e0ae623b84cd0279084e010837b021e013c034826b063a26f41098297a55222543fe863d192a2c6c1a48cec842733cc61b8b1f1ada326c17785910b1e55dc8e78dbb1b4e0a042ca84cd28da456c8d981470d121044109426b80420dec087806906f20c7413586430c8e29e46748d630a864c62135c63f14cd087e05c865d043906462ca867f2365043e957810e824b028c2048516821f01a40878015009e00841bd8379024a0efc13589bd048a0ae40c8806906f60de4219862b064609cc13694c5052e50dc3a58567099a087c33f8733111a225465087fd05ce0c6418f86dd083a3874a0d92f122210b9e00a8cf717ce2b640fc8c50843f0c7c136827306460de417384210bfa39fca61821e852f0a5c1a142b98846013a14bcaef28d20bbc14b9020824b01a4010837b021e00540278379077e09ac4de812505720984138826508460644182856707420ca4183814b099a108473f821e860b09ac2e842b9824a013c2298278848b00545928ca319f630fca4f8968824b0e84034802106f6043c00a89bd04d60efc0278379024a098413887930ba20ca41838423029606441228aef28d23fdc177829782c63eb2092c06900420de41bd83a1021e00544de826b077e01cc02782970652047c211814b032209e40928aef140a51a417783cb20ea422482187fd0c2e0cbc1998ce309de1ada0c8c881032250dc5454297883a525c0378278824b049485d82ff254109169e29457209d01ce00a807312ea2c6c6188dcf19da4734973410fa55e043a10fc37307be0e62087c02106f60de436e8305046e0c6408783a1226609143c283210ace170c29182730442182438b804f086601a4234884d099a187ca0d84770bca175c0e381c12222023404c8487033a1b5c34986df1e060a0410f89e5137a1c1ca1e8878843f0efc10f82b906361c1c43c8ca107260a5c50e858f14310c8636e8305046e008418c810f074244cc122878504da09cc1108069077e182438b804f08660dec1bc884d0c3e11c439f85c3099a117424381c7038a077473f832105ce0a0420d853b15de51a48f383cc87bf0dcc3538f8e860b013c087860907420ca4183830508d244cc1ef802b00af01bc02b4399a0263ef21bec6091e061de431d4343a13240bc85d8fbf215e00c48ee920286431b7420e8e1d0212506a18dc46b052e299215cd0e31f8243bc874803f267d0a5e1be815f1f5d087e7c9902d206240ac01a8870821f0084190831b06461824027837906f601a436e86750c3e26cc39f84cd073248a4130821f052e0d0c1bb82b90846029c22684cd0cea124c389915b096e06e42f58595021e2bbc502946911c20bbc8e78f4086ef19d404c9169092e11dc83842b984c209e2027c02106f600b42ab802106f20dec03486dd009e3074139827107420ddc00a840b038e071419483bf04ae26f40fa84630daa1b3c36486d3060e28ac8d2807905720074024937d142222c46968eaf1d860a144c08418881730740228b8300f202dc76f88752992130c24a4377874230741bb81c7065244cc0fa8693217d0dde60e86dd008a05fc18d8b83023e01e41bb85f10e464664469840a845b17bc73c85f0809f4abc289822d0742155c010837906f601a436e8635002a26f41df82570e96139c027832908c214fa027c6dd0aae0e8411685130c6a01a4010837b002a26f41df874b09ce095c8998379060e1a6c2b494ab009e50149d485e51eb638da34dc7dd147a1a6a3eec3070d920e842128417172e013ca618a11275118d611685130742182423483df281e105a230c6fb048a15a42304513845a049c26144e7891a122c2f381c687bf0c1c18286d3074244cc42684770fb908b6957822c868718241309040845b0e842ab802106f20dec03486dd06860054273822d077e095c4de874b0e02253c2898634845b139c0348343002a00841bc837b0dba0efc12b89bd07be1c04493822d0a2a1bec2868d2d10d63aba289c5e30bc2123c0e344e780d20d0c00a802106f20dec36e831b024e047c1df825704d626f43a58701129e249c31a850d28450d0e1d0802106f20dec03486dd04ae139c89983bf068608dc12283190f0a249c32589bc86870e84194913300ae0d0a273c0210e2e155c36e831b0a26139c4af83f707ea22d2273c31b0646182438b86dd0df61b5c273827904c244ec914451380420c6c1bd82570c12) (ReplayFast.packedGroup 6 0x22248f283670ad64e541ce863f005a18ac37e82670c2e096c3ed8c1d116a4cd41859559038d1f6e1b3839d065a256ca59425b86ce424c1dd83c7065a42dc164825b24da1f6c17a8c1d2baa20aa17ad093216e0b247db827501a20bd41518f5325063fea31fc02d06ce18fa515ce91057d0b3e6698304840f081c1678de692b7556c4ad48fd874623f2001c0031931284623f94cc843308646a0409b873607948f883bb01352816051867d0af252e48f486b1024507ae0f881ea8cb3196436b49f58af247a24eacea32aa610b41fb858493931ce4995498ba5b6262a2a4c5490e65268636d89a091231c5c33987d2826b1a0c2fc87cb2146216c3eb819d101e224426b92d51d4a04d24d0c6fd1aba099c30093831dee4c02124c249084a33fca79933292b311cc4ac49818c02450a4bfc2670c021bf436d93831dee38e425d953926660fb467c86212676147a4bac6030d3d25b661282ef0dc51da63b4944f0c411c6e37c870f0e463b148ff871b0c021b641338e3907da4cca4add21d03811036206841519fd1c7e38f92130da221c24acc4eb296a38b42c2494f9b7e35c204dc09b0185249e000895b0556407a45ad21d038d22c6133878d06a651f499648938826028c8e38e45041e07141208c6291030e741a9851f03ca4a4c0d782be8f870c243e1487d9b8616446ba48758da2544c438d55b04011b260028d5508ee131c43a84110d92013c36384e50c2e462a027c675009e21c43db44118822027c78d4875926e21cc20b821c90e724dc1ce867508ee006c04f884d1e36125c36885d10ef63a62027c675009e21c675581a90785218638c826710c2556c10086f90db221ae36886d526011d2e430955b000a499c3a5816b27c121861338847a66a0d4c3f990be8e970c2c07c874a904718f45db41218736099c0f781212a91137e41b84de843b3c6c10e8e9722b51f7e9be802925061f72314c6fd0da6492c64886288fbb1ddc5d784988e27182438947c3846a42823dbce990d3e051c9ee913e8f6309ec0bd83528eff19d474c847704d51b2621186c88eb316444fa474b84ce4cd2028c05104a11c4e37e82670d2618ea367cb190b222bf2364c6fd0c12185c42646c3a7f22eaa34dc3090fbd0a5e38c82968d130a541bd44cf899e105a333c089010a0afa32ec717245d028605084110a2d0d56a5e929306a9011e1338553291a454c023463f84ce1bf45a69477029118d633e82352a624ce47f54617804a0c2412f94b08bfb07c471545d78b461a7a2e8c41713465012234c7e3194211a22bcc0a30746270c29881c28aaf0944107887c8a7f19d424b86691bb2026489f44c9a2fe1322135c26b0cd111d623a802a86f751b41bd425981461cf412c81f71775131e0518675261a0e7426394b8843b19d40608471043a14f633a84710962124a29dc42912be12e48ea404f8cea013a289c51300f1036606c80d11f6914c607d93d0898f07cc33e80a3261a104c14980c308e2391409e84c724fe3bfc9a6451381ca4662273c6c325710486090940488f719d423b869f0d262932235cac30b222afa08fc1f7014655ac33e91150b02104c26582dd023d0ace051867d03ee0e7415994b926190f161e282dd05ca3c0a181c39d06fe0c0a234c19f1c22546a20cc2470d3e1fdc33f841888c74b9c0c8928488c302842088f1a88bb44243f2822a88332254973440b8cfe567a1efc2811a990de63ac946681d70b8c07543618ce60de2198c33106c10e8617e8fd4873f1c5c4114399800a21ca1c9c1d51fd903ae25d80ea86f726a423d4379818246121b2c3091fbd0d8616a8b6086b34454aee80c280e712a40394319873a562a183c3a318c90c1680087c2860707bc1f242e78e7a562a14bd18b0efd09a6745918c849710248984245a636359a088c477056901a667c8014803f0bbc19240058222007c37d8069000a0d84181826706aa454c088830300d21bec1b0826706aa49dc1ac8318824f1a8ca69401f800a417408880050dfa0c0c12282672962007c134411182220dec09386f7223e001403483a10af2199c18186dd26561c6c70542378e4a4caa093c11106f637c403483a1000a14c473a8365024e08dc1a185790496199c99586950e460c1c1938892842715949e3411f8992125a088c3a1000a29d414b93b5022216446da863d1b750446034829702220e840029585044214c453a93b5046e0c0c08f86dd060a0e4a088c00506c214c4088411f87420a5c03480050a620d8482e8e7514ea5614093811f044208dc1738212860f462c239858b0b0a06cc71684968427084c2db8379060e0e6431e8dd51ba2514c1d592aa87330de418391130c7a0a146e84379992a371c58d83791b950e4e9a7858f1b4e320c5868dab06f30bbc0694307860e326a1b9c8370a1102de05b807886871be439c870e866732746e742338466372a197cd670a7a36d2194c02b0f6e03e429043259f1e40547cf815520650c869358014863f256c80c431b9cd63602182c82f07fa38da173c2e706090c661818e04860b168c19242e7a2a63ea40a494e482230c0c70282371cea049c08f824b0cea44ec088846924990ae63498f02852f019c002426b897a2932125c3a100d215e44b642479fc2008487f424586c2001211fc591190d077e62485911885043e79a912081ef056c1e6407381e6)))) (q (q (ReplayFast.packedGroup 6 0x1c647464791800a2eda3a5c39d0db619e41738f488e8b0bec397c2850e0b458c1c744bd821a1cbc382888909791cbe1ce873d0e2e3a349318d348e0b1cf46b68955176e07dc2669429224647545418d8d0e0a165426c91ea8e3f033c46d46c993661a4a34ec69505c643f46c3469ba5862dda34bc0050679042e36886d30215197e4118bb0863f30045ad41a19246249c18f4199a4a60682036c4b90b7d000e94c93af2bb6001438b806d0332000a036c06d06ce576c4bf8e8e80db19cc30195db06ce1e6c34d897f00d91946077857b135519063c884ca847b19cc67c80c510ca4ccc08d81c7090e08f231cc73929f918a614285e9a5c6067a2cdc13121623df43f885951012166a1f2c739073a07dc1c083e4897f1c6471b85b1036251842f443079e3202b217bc6ed066a51fc8c1425f8c021bd467540ad815a18a205bc3b50f2d02b605b8d1705ee329c68886870c7202b456f92591a2617e462b82fb050a1e5c1da91e517d902b631c80b71a22345c34382f7194e097c6878307237a3dac056869518ae12fc7af83b517d90c1e17b8ca70c721cec12f8d0f060e342c2c68d0c8c73345405b86431a210ea61428863033d0bde68b8c57016e244c12f8d0f05f60eac17b92dd0e660884446889519421ff46a68da505020a9456f867b23a10bde05b86871a2109ee1d1959884bf02dc31e8d10816f0bdc05b8933194d02de17b80b704f62fb205bc25f1a2e343c05b867f0c5625c44b783a90c5300145b443a9a5ce22543fe888f0fe222343f183af0ca60be48bd897907960f34111822922b20ea40e5950b01da0bac3c780110e890bde12f8d0f0c8e345213dc36f068634342c88cfc84bf26040628adf04be34544998ca717da18047c582ef000a2da411093551a2d097e5f680b70cfe403400295eb16d2088499287e12212345c39983b518ad02de12f8d15016e191c68740b7816e54a4304827b213a3a7213dc0b70cee4a6c05b425f816e18e46878d170dea18240028b69126618ec653877704ce392c5f6867728862b7a05bc0b7002a345205bcd13000a2da431589731266329c68b80b71a1e17dc34182f7044208a412f8bed05f21bb41d793c900d64aac44692030fc6216496787b922f651341f580f12461097e37a932b278e0dbc13391ab0e72097c13d863b02f6544a17bcd171266329c37a800516d225cc3298bed26564f1c1b7826723561c9439c907d04be18ec17b8628816f345c4998ca70dea344c0028b690c024e0c31d8bed04a60be41d7806b8dda01ac19a4017802e02da31fcd3d19660eac62f45bb9666164459640619a4601822d9d1bf24b915ae0e381c301f6556229fc515029514f624b8493013e105a264cfb31f7215ec7cc44bd849a0d5e12c82b2849b30fc126823b0ca109361ab8ab6847730a423b8675123e1c5c11d8be70fa6093435e85b3099214fa1a8c6b307be311a11dc3c70e5e30fc5e9800516760d442ca823b18510d461a8800516760beca408737050222346508fd9033a2f6c1ab8413156d0d5e61d8c2918121a0c151858f183e001459d8357047708ec1268be686c330341b08f52880f103c30192db0cf2293429e8e9c81270efc0494357956e30fc1ab888d0e322f4c42c8ca105f60a146a693ef17ce30c41fdc39d07771cf474643578b2a16c4a1b873084d32394214424d8e320e7439e91d5099a2fe47468649186108ee5e98351078e08ec4468357290630ec48b943684770beca36891f194221647ec8d4d033a0a042c3858917b61afc36386d10daa117c61d944d080e30c455b824d249208ec134435797ce2f4c9d594830e6e50dc2ca90c686a319fc3418687187640f461b430b93d60a1451242f5893e2072160c29305810b1ea3c92d684eb10bc21680bb29b1098e37c864084bf019c07f42138f720744079957081ff03fc001856504261e349ca83571e8e1bf4423871f0e95084e2b2821284b73074aac817f28e5084e9e3939513aa0d5a0f2d55720e503fe1338213005901be258869c8007000c037806706ce268407f406f80ce0d9c03780030db60fec8fd91e50ad64e548f2836712fe0d5c55d86030f6d01be133800300de019c07fc98b23ca0d9c1dc8567275e2aea037c00300ce479451e856904ce098c12f83671576180c339813f00d9000e44491e506ce000c1dc856700de556407f80fb00ce08041ab406f86ce096c8f285670772409c001806f04ea0d9c8f283b90ace07947a386fd083a099c30b8cff10ea463213ad1e500ce0d9c1dc85670d922aea0f2c5bb0616436a082d51f13d5000e12d91e508660d9c19681050776000c13a83b90ace42dc7db81e5243a20fca59904b004a0b1a0f2c3671f6e42dc1dd83c703ca409c1a880310c2e549496582f487f71b1c4354003820a0eec12d91e506ce0f1c196825f0f460ee42b390b71f6e412c0f282c7000641a2163c0d11e8e10cc0d681b903e6416c80380c307a601fc0e8802f093a4bb416682c721ba429c32f957a83cb42dc82583fb03b2436c2df84af097a46c2082c36704fa0d9c0f2825b23ca10cc13181050772159c86290b71f6e412c06882cb03ae0fec0f981ad20b6030c0dc807f093a563c80343fba0963edc19683fb204e1a5c0768f78820b0d9c0f291e52ab605ac0a48105040216ec1dc856721b6409c185ca5b1716044c52e935284b7) (q (ReplayFast.packedGroup 6 0x8de11b8ecb000a0e8c5d48b0105ce21f21a9c00517510b4e1d3854e8583462ca4a802a846f08dc09f86472a5d08de11b813f0543191c54c4237802a019c09f864703b615849ae8463190e22346508246843b013c0f686e308d62b4c367821d0b2a08dc0338ab0846f005474c86d10831087602781ed0dc21b8c2358ad307561cd44468ca100ce2ac4123801483db41dc57d40ff85f60eac374868b0bf23d743cb888d19424b3c7ec84d705a5015e37586e11605013e43a804f15a6015c41180ff156207b423582470fee2254a3886ce83db013c43a805710462be40f691771296164c0d484ed28da162c2ca845f26961b3a0f6c04f15f211ac02b8ad301fe2ac400281ed09b503fe41186cf000a136c23583ab28e2440c44681dd046e11a202bc005009e21d438c86d90e06015c1b7932b04ce4f1c124884722561c940a18bbd176a145407f817702e205eca02920482870dbc1b8855510c1015e027887508d6001426d82fb15a62ac41d3814322ee015c160847715f207b636786830a15015e43a804f15a62ac400284db08d60e9c150819d1f2a1fe43fb916b112a45ec086835303da015c1bd41ed809e2ac443a8ad3043a07b21bdc08710ea06a4925804f15a611ac55883a7033a3e543fb88950dea107401582610c7619fc3ed4353809e2b4c43a8ab1000a06a404382a10dea1c6436c956306a613a4868802a86a7013c569846b15620e9c00284db033a3e543fc87f105f614bc12991590d9d0b0643a804f15a616242ca82c103ba244436742c18b1613b4275800509b611ac17d83a702860b0483d841706a621ec09443538dea0704392844b22e10b062c4800509b61bd416087e122f604340df81c101321c9472f9171089e44c2160c5890b2a11ac1d3910923061b3a150c00509b611ac11093250fc2442492a824703db2be49e486ce82871bd438c86d90cf2252c8ff85930c023b1411081a909da51b4a3d87550b1607748fa4123835213b4755404f809e21d204ec3b5075e077a027d12b013a013c1d187190db204fc33e80a30246050c883813d08de471c11a8feb18b2184c0d485bf038a1bdca3d4143a2564bcc20991c70522050c508840903523faa0a1d1c70482462c09f83a30e321b64722889308e60ff47f581a928f61bdc1004123814619f489583a30db207b40a18e2d28da07fc09189591fd61ac20ffc0a30cfa04fc1d1871908fe161436386d51e620b0a0a1c13f23d204f493783ef028507b609f804f0e321b64272916d0dee104c8e38f772a1a090405c84d523d249bc5d2409d8dea013c00283a32256104c949809d0c160a8405c80c103da16fc2118f8303fe28120f6d46d02873fac8e3409d8c7612ec987404f82861b6433b92992256013c37a8609206e051c33b800507461c64149829503da4634120809c83db0c3408391b928f607b49c8409d87460274161404f809e0b04120823506f50b0633b83a305860af404e8688809f19dc1d180a308ee3c6c09e826b095e1b44027846125ae183c2e84143828619dc3e1912b058209041bd918b009e0dbc133878d206e211c28885be8583050c1d1912b0cee028c358847705823c6c23c95670279050e8e383a30cfa028c51581432526104a0a1c235048244ac8c580a306de00141d1835328fa3fac5d284731c8a1614204877b1c5a050ca5c482d8d06471c2098221050220b4955910110b521d63719343184a08e41d5854f10c521ae2fb92ab0d5e1e5a11cc87f0471218e00292c090570eac2a7450b8dc64b9c010888d111e2be465088590bee51347f0850b2831208e589859115ed1f6e97386ce80431bb41da8733111a3284ac48021251d1e46992822106411d2e110874585de4d522c9c8652666286a124c67912964b6c8ff82491301105633c86f90db21c6476292db0c02105420686d7231a164c5de46fb8dc62a6461292c1045e4d5c9a145b78dea1bec2b44471874616da0d5c47103563a722dbc6db0cf616dc396435b99fe0d6a2dbc6cb2b2916d61218a1a897b12f464d454f8a9e04340cf87e124aa497c559454f81460e8c4e181c503ba40e225ecdd5062b1e440c8c19119e60c542a794750502104c25e454f862a064467991fd097b0bbc58f4315832233cc1d583cb0336201c6508ab32a360674140822124922c7c1428dd117b63d22173c3ab01460b9c40387e31942067c972951a85cf52dc0ee8e29238e067456541918322326a159d2f3027906466b684bd032219ec36d839b0b1e369c17385b4832312f40c88da7000a16341598dba832335b43c88dd5061e153c25e839b105630dc37683b503221fdc18a928f021a569c0ce8b228323225439981910e690c562a7882b186e0bf425e87eb0fee0c543ed95888a9f371c6e885f71ada153c22f8dd51ba220ac61b82fd097a1bb41da88d9111a163c2c892cf1b4e36ec26b811f0b09153e6b68dc70b6a3744415858f1b4e16dc3a2864909b234d46c685b10a9e2e722dbcdd110b616dca2647458bee30dc17e880f0dda375225ec79110461cf458f874b1b8e218c3f387e108ca49543a284bd0cea537c8b2808d11ea132c140866f2bae3c0a3a2c823163e37443a28c9a90c71d2c6e3882b264e30da41fc6db1121208e4118dba905735b444485b4904716446b6481d86ce3dfa3edc2810736088415e47b786ce1e8e34a90a88f37) (ReplayFast.packedGroup 6 0x21f207fc04f0546043c00280030286077c0f78191050a0bec10783a501fe084407480671d9508460018ce081ff000c02782a3021e050c0ef800503220bec0f78683050a1c6431586e90bf21f2c321869501fe216c36c86f906de203c85484d72519050e087804f0546000c17781f3074a0eac5b680150d062c041b780e90d2a42e2074c36f0df244ac0028267082a4cac0a1878d116203a439187b11f061f7a0f9c04f05de00141e588071016201442c875722124aa410881f3067a0a1446c86af041d08465b6868326ee2364354873708be1bac2ca85c71c8e31ca0f9c3cb100e3284027819b15660884113828503e657ac108410f800a000c02782a3184a4d0c960810f26de0ce411c83ab05f6083a087c0671aaa0dbc37c86d90006013c151896d184a1c5c22a82151532180c1248cf90b26043c20686590d0e1ba49c042158006013c151896d000a4b046128227033608e20f7c00310ad03fe0018b011d960c5407f8ba88323000c18f409b8de20ebc343937e8007000c033809a826b0d9c4bf409b813644ac09a804f054607bc3918215126e048c982809b026a085481e867f0006191c0ed81910ac1085600a800283df000c323813501361c641ce8e8d03b615840c8867f207a005209ac00303de019c09a41f9800a16ea0f7c09b009e0a8c001801502cf11dc091836102cd07b6142820e826b000c32381db115615840c8809b009e0a8c09a41918136013c11f83b5000614e4010888d03e632840fc41358cfe0c9c09181ef0bad000e001835323ca04d492c8003000a0cf42dd82fd032204d40278285071e1fec3eb8003273e24cc7444191826a000c1da86c2826b0ff4001c09b0e320e740f686db000608545804003813607b410c887d026a253c2308003047504d602782850c9a07b410c887d013644ac17d82a30d06083c1d283b518520d9c12481910f6e1ba414f87930d1e04d400d835a8433026c38c86db073a085639d870c83db07b4a09823f05f60e04027823f24b207cc142873b073a158410783a507b9083e341838f0f2e1fdc355828883e7500c6d941ed81361c641ce81ed127207cc580804f044e270443e894f160224bc02741f383da0c3c22a809b073a1c6449c804f054624dc09181ef0b46051c015869f0cfe085423b8557160221f40109227047507be208887283db07cc02782270cea083c17d81ef050a07b41d289ce83db013c14282fb0136089c28f81ed10aa4ad43f383ff033a11943eb82b11cce023422f94cd092907be31e81ee842336e42c88d6a841f18f4499820198d6164464441ffa9a6449c3e841f3809e0a8c5808675129e07cc1d2851f06ce09341da887c83e717dc14282fb044e2acc3cb87fb08ca049a0f7c1ef0b2250220f7c9331ad507b6027822706d6309c99381a7978a16445e5409b813619d433c8a99002a3554499863d021d026e04d80c11aaa069c08795eb0541069e0608f3c8243193400a40c1873a030204dc39d01363554060c73b0702139c8b3409b85421c0c110800525820e7422a801500ce33e4117840f2322192c321854524e207bc11e404f834e106402780671aa9013e09081a7009e07b404d872106ce028c33e839d23e20f7204dc121034e013c38c81ed014619f41ce958b0402026c36886d30d8a471c10883550825026e0f6912b0136030405d846f056604f4722913103fd026e02781ed0cfa028c0d3839d2b160804895812103e611cc107809b1ffa09048e3420186d20d7c1ec88fc813744ac33e809b0e3207bc1e9887111020802107c67d073a562c38c80a309ca160c71481c507a60f640b5834e83e744ac09081a703da07cc36386d509da471c0f68e450e320fcc107841283e7391409e912b0e3216142df86ff105e104c8e38f771fae015405c824b058104860d3804f0e3207b4051867d027e0e7423b81231e3604f489581fd096207cc1488147149a107414a8055052e0b3c1b38121098d07ce23b813d073a07f4258867d0d7e1c8435e8e9922fe0a3440e41a783da19f4027839d043207cc23b813d225607f425881a70e421af48bf83c52709069e23b813d073a44ac0fe84b101463c6c09187190cfa0a440a38a4d052a069c20e805507e60b0418684090099107633e8f8708f50a4636986c50c22198c1f9924883fb028c78d812308ee1c6433e869f22e619b436886d30d7a1b1414983f303f908660f6813f08320a846aa41f383da04fc20c81f30ac2191c43e41f3883210743238c290dda253c2fb8b01076a08640f9819d251e1fdc144c89511b1086620c8c29076a0bf43768219033a4a3c3fc87f7101e225427791830b8a357a10cc1ed0832013c1ce8e2903de15141dc88eb0846117c98f84bc83e71064614912b0e3207b4051804f073a38a452981c503de04342d781f308d6030414484130522471c2398281044248a45808ba904325622235c525051a04f220ec1ed027e106400a9412847f08fc63441f3809e07cc38c81ed0cfa10642c3858911f21afc88c846f0ace0f4c1ec80c3236e0b6c20941ed88321b8c0f6846b083a2ac432391770d9e0054230c9750cfe008220ec41900ce07b220cc419009e1b641ce873b083a208c37187190e1a18f48bb441d9266013a20cc04f24b2494411bc933141a1a543a7421d838a0a0497d404f809e08dc10e43fd800a0eb21bdc00516fd))) (q (ReplayFast.packedGroup 6 0x114c7ff8ff9183a05ec923903a836b069484685c32122050c25c81b52076077c7d381bd211e15f42ad855d14ae019c44241df88a605ec64241bdab8a4ba417a41b5a122418c06b803b203a423401f9246834b00ec80e908d2122424c0d2903b01da06d483181cb103106d60f8908d212600ec80e84fb02861c5452b801519f2191c52841a5a11a06940d9d0930076407427d814303e20534131806714ad06968469091212610d401d901d09f600fc2f584b90be21c940e085c10ade160440f908e82db1334001411b8876424a053c0350165014e2e1804b8286146cae2403b8286014c846804b212200ec7fc81b920c606cc82a81c90006170c06b81e70f561d8cae28fa70f5e1efc3d491f90f4e029c84985eb16e610d426284a3212e494c25b908b210a33741c5864d034a15bc8ab40a78286014c846804b212200ec7fc81b920c606cc82a81c90006170c06b81e70f561d8cae28fa7021e029a025c053211a00ec7fc81b920c606cc82a81c9037a000c2e181431dd63bb40258fa7006a033c0f387ab0ec6018c21e87472125012e01d8ff9036641540de804b0006043c338909308a201e40b6903b01e6170c7758eed0906123c84785db212a15ec28184a51355014e01d8ff9091a00ec7fc81b900960214001810f07da014c7d381f9089a17c42f580790e4652ec08d809da60a130a029c03b1ff206e483181b320aa072400185c30286424406b81e70f561d8c9638445212100ee001808d007642340298fa7013a418c0ef9055010e03ec0da9091049a10cc11684430e460fb484989a3049e4f442a98bae836b077c82a81b5013a418c0298fa7007642340018eeb1dda07ec849848b0bc107ee01780c71dd63bb424580910bb61dc484a87ad0d19077e04e906300a63e9c01780c70006170c0a18c53174d02760298fa7005e00ec8468003028606b482a809d207605ac28094cf03be0a0c0f7d0911f4e110c0f741df83e2031c02c85c30286177423f9095211e0e4c2bd82c5115a12b473f409d828607440ef85dd0bc6425484991370f1e47e4ab6857b0139077e7d39091005e050c222828280a700ec846805303f6418a029c1df000600ec846810f03f202340ee85f10e4a070c226805283bf000c01d908d03be043c0fc90930b86050c22b821502fe40ec8318a770f56481c1f68053047a08420efc0cd0192424483181f105fd00ee001803b019a031c06490911f4e418c266817e8077000c08781df21260a4481d80a70076170c0a18fa71bc242442f182888523077c849803b0006170c0a180f902e24a8c84a81291f4e378484885e320c6073c64041df83be40ec14881291f4d0a4601d8143051b10f414141df8076000c2e1814303be14042819095051a06b4144428d897200ec82a81d101e602443b580b51c36068a0efc03b1e3e000c2e1814322961eb45c88a7703be4152144d06318a629da141cf2d018e20f212cc2c50185093606b8143005e3772125ce57172104a607c804502da04a2124c1852a0908fe17c8f3922f507e60c281f880a7014c261808701f60fb433c81b3260a578a11ec5010a0610a425c909484732e4481d422f8c7a190c53e421fa3be1d8210cc3e9080508560b682fe84232e4482a4143828609f2100c0190bc60b1c89884d5073a12ac0e291a51c8e15920a1c151021e512c0a18451212107ee226817e83f31164a254129800a04a20f9c103266107be28a909283bf06b483141db8a2a556a087c10f032342440a1c6a7210d043e072827c81a705c490e409d88fe423a027c25903ee028c0fd85790a2d000e04e83fd009e000c04e81df05de034c17c81430cf2043c188822123fe080404d8b0a821f034c001810f013a077c5b687e122124f24585414381a6013c001809d03be08fc9b583af1615027602782a3021e034c04e82ef074e55dc142833903e6166204ec0d305fa013c08780030a0e07bc04e81ec821f19d4069804f0546043c0a18477032200842b08603034f3034970884c8323050c087804f0546059c11f4143821e4d0c11c8a9910c6034c3768003184a0e9c0278143050254a433f8653054a4dfa0a1c003184a478ca3a410f8006034c196804f054618540878c25268608e41d386ed05fa050cac48fe101020a0c143800525821bec99382270eaa0bb43f093f11092194c2e487e5095215cc02d883113f6501a0a1c0d3009e1fe48b5932710c5043e0698003009e043c0108507048e1fe48b59327000a1b0a010c4770cea0ed4010867f236619b42ca8281230633c4ac4410f81a6000c02781df1616118c002888d20460eb207fc2ef074e24ec12340d381a607e402780ff01a60bbc151822f034e246c1d5819b03e6089c0b381da81ff034c0018ba281a7043c895804f0546034c33a893708ee048c07f8609260a213400d81430132125c2678f1a828740f433a86c881ff043c069812308ee013c15189370cea44ac0b380ff0df20dbc10f814308220dc42aa86170055050e23b804f054624dc33a853d2262135425891b281ff048c33a80030e7e03a41e18411005903a623b86750d3e1dfc1358a4d0d7e16242588a9f0c3d034e02782a3000603fc283859916160bbc14280e9064e1a5475f86430c7a034c43e856104421be41b79545228e42a2074c04f0546043c5858599050a000c0a1836f01d2472c84d414380ce) (q (ReplayFast.packedGroup 6 0x42540ee803b006e041c84640378032424c21d80098012425c063908b039a006484990950016423c041803b203a043c01b8fa70062033c0848174806f002484b80c72116425408781b1013a00dc084d13f05a1027600c90950322016c81d90930076407477e8451211a13ec4b54037818e422c0e6800b211e020c40087a7028606948434009818e422c0e68019212642540ee800b211e020c01d901d05b20024846809d1ff200dc0648191023604240bac0590365046e01d901d013a3fe40648009211a031c84582d9039a006484990950016423c041843302363e9c02c91c110a62b1c81d411b8866064401d8009211a006484a81dd020f043c024810700f10276004908d0032424c84a81dd023606d47d3809d02e906d622181748237031c84582d9039a0064849800b211e020c01d901d02363e9c02c8031019e06ce8dd80b2823700248468019212a077401d811a82eb1234848411b889a2b1c69340098032424c01d901d09f605d4004811b0016423c1f4803b203a00fc0a18403102e1e2408c411b8032046a0bac019212610ec00c9093018e422c0ba81b181aa421a0bac00b211e020c0e682d907d200ec80e84fb007e470440a8402814f016421e80cf2376029a063c0192126002c847803b203a031c846803f09f60fa40ba8fa7087a087c05341758076407400c9093018e423427d90950286043c0ba909724a630f47fc8087161e03bc82a41758d46421a063d095032200640ee803b018e04267d382ff020f3bf40ca40cd891a3fe2063c0192126111c0c8848d03d23fe204ed093007610cc21a8c1d211a01b656381948033006484a404b891a08547fc4019821e0064287804b0a1e01b2029c50f0ac5006625c85d5089e1352005c00b0322113c00c857d2129006602990630322002c00c81410f1e48f40fd40978ade11f2029c27d00a63fe4005810f0086062c6f5405380a60334131909080a7014c01d901d0522423401f81ef0015014e0ba810f0076002c148808d203a06440298fa7211a00fc1164053a28a062c22d82008033117c3bb82630499002e00c8ff9012e002c82a8053212a075401d901d01de00647fc9093028613ec44587830f1647bc05a87c51e4e068c81d8483212210d42e588190a9a418c280859f03663582029c0191ff2121c84684891dd63bb40299063246e177c001405380764074849800b20aa03bc0a1888b0f0e072440c80532121002e04e9091212600647fc8487211a00ec80e84fb007e002c81d81af20c6174c54e400b8016031c84a400b813a424400c8ff9212606bc831800b012f121c846400b81ae172c0a181cf03ce1eac3c387a70116117c01d901d021e26bc004800b049e096404b409d8032120c7fc4019a12600ec80e81430032418c1448191212a027482a847f211a13ec0638fdb2075031e2c091c2813b0064831819100a61e1c0de40538f5606d200cc45f0032014c84a8fa72126027482a81910bba491204ec0c7007640741eb8239013a423200cd093007640740a18eeb07ea0a4484684fb0322114489281b1051a140481d801920aa48944718b90803346941fa84b3229a3a1c3bb808b004a006408481070a421e1482f429188fe0642146c173212600ec80e8143021e3bac7768e8700f23d34024906f000a4edc3c6908d0a8a13ec51d89f114a210d411390910902277c1d185e6851300ec80e80372126050c06481cf0b9a32020d8c03b203a424c7768eeb021e11fc84684fb090212cc3bb81430512425426a85c30362571c83141b18362179a029cfa7018e014a144c56f007640740a1851d0b0240ec82a81d10afd098e2418ff90196421a126c44f08a2014e849908f007640747d380310286093484884430b961284029424f8966423a126d0931f4e00ec80e80310286120c23f8ff9051a4232125c0c7158107a684381e90d46425a0f4c191096208e47d382ff08ae115408784d5032212c4843810f0186170c16f82e5210a422c15381e903e2418a11cc03b203a00dc116c143050507be2879095028220e43c74141807640740a185010a2a574481d409d886602742be909308fe1104848409d88661ddc2808e8707de022c01d901d0286043c84a809d20aa08b423f8485090e01248488ff900f200dc0668091082e1dbc9829207028208e204ec4330eee140474384b307de022c23f8485090e42447fc80cd0942092c81d81ef0202012404e424b80fa00ec80e8143021e03b40ec8ef3058a46a2116cfa708661ddc280803b203a00c40a1905508fe121c84881ef1ff2033481d824b0121085601d901d028640ec0e58fff0b861df2108c03b203a542cae4878e837b00ec80e80ef0286424c44581bc83f700ec80e848303f348ac7fc41b5a10e00ec80e80ef03921e7c0d1856f021e48240fc814301aa06940f3908b05ba06d484983f5089e455c78386091bf906d62e181b50b9a16e484a41f982860b9484381a5211506d601d901d036a3e9c06783d7037b11fc84641b583ba00ec291819520764074077814305fe4234445878323de2e442808eee834b0354742404ba122012c1f6827d089a4dec350909680a72b54031404b834a42342e1909100a617642f290950942012c7d38453031615a44da827480a7423401d901d09fa424483180d7034a00ec80e908d007e170c0a181b5212a12840e780531f4e) (ReplayFast.packedGroup 6 0x95c0fd81b71266096631e8a44836f292c51481b70756285a0dbc0050282292c0fd882d036d03c634193c905f21bb444687e310b24b3c8bd865507d603c427a8882836f2774002814103f6292c0db8a168033006450b425782422922128c3b52759093ea5485ec843f1afc10f424d805e0a0a0d5c673035508de38b8236847b0fc420b413ba5b62602081c103027508ee0e8956c801b1a44006423989a20dda116c7950741087e3668740843b26a418242199c2a0cba099c6f302650856a5b87ed13f5081e100820703f5084665982ef15d5081e0fc800300ce341c62f82fb1a7a1b6c33c813f15d6163c68e87190fa632cc31f82ef03da369469c88070c06051c65083de840307ec48582070b2604fc5f5820115522fec5fb8bc305f607b41d28827073a1cecacd420797f20054485859302464a92100c1231a3107ee0fd8cad04022fcc10391e51a5d081e100806717e5080600181fb195a0e7462d8207040216541968a811a5e01345b781f7136e2e742348a430aa21fbc74d80ac840f34c41da8c5a840301b469081fb195a0cb45408d2f04020e941c08346840301b469081fb195a07dc1ce804d16de34c48c1888d08d2316a0fdc20103f607e4100c00318b6095c5f982fd1a620eac68082010dea34aca38809b111a0bbc00287e315ca49d45b742019e3202b439c8bf322e200142af8b6f0b66290a0fdc0671a5d07e64e4800283df32844e241e99112095a0eacdef048654da079d2e7111a32847f081d521fe223c3f883af0056543ca1a833701aa0a2c07982070f9216848da81a283cf19fc01540878ce640dc04341e18dea16f431241df86de1c6a0e4c3b503d906f611385f705f60a1461392b510aa1f9c3f0803f08ca1f5c92a88f529a6195c32d8ab301960b6425381d3243d06de4978227138106d60ce8a408363178c16341a580ce00ec0d281b1097906ce4f58aa102262bea0d8c113045d069603393b4832320cc27f41758442089c4c98da082e700140a0414f8ab6000a0a5cf19000505060a0814f000605cc4f7814b0c9227da0a5c14f000605cc4f7814b0c8a27e20b9d431099a27e431e89f70cf2103c20f414f82821b644f880030b1e154439c84bf13e505060a089fc829727c43ac88650cf247fc39c825f1369050e0ee955c8283192c321864713de27e496d89f682770cfc0a5411b800a2dd2087d4c70c45042613685bc820f1ba49bf410195922c941d58ad8819f1b6c6f140cd8476307a064cc1d0ad5031e3779518816f1b6c30e40b3874a37d2053c28510d50276a188002810f180472d862080db170c0014063922e000a025c3a301460874924402980520074128403baba6197a01bc0d11db200cc42740198bf21a2c00c402b875e4dfa00cc28505fa02da004c27d00120642005cc1d0929002600490630016178c3be400b88a200248318eeb1dda002cab3912d00920bfc0b984c3091629cc9b0845506961dec579400b80764074849908d09f6002c84783e9007e00248318143003205cc81d80ed02321e2c3dd843b0805006601d901d2126423427d8451028610ec51d4009832200dc2278037005600240e7800b211e00ec80e81430032012c7fc80c924563ffc3b7876b0b2e481c09d950b00b240ec7d384ad0282077a025c04b00c600da00cc04b006e002c8478019211a00ec80e8009094a01b47fc8063821e3bac776806280db0fa4915941108cd018e256848f036e178426a404b8016423c00c908d07d2002401d901d20aa15ec14e87a503c21ffa01bc02b0016423c00c908d001212940e780830076407484980a71f4e00dc82a804b0ade018c8e1809c80c7002c84780830032423400484a5039e00ac05384511f4d012e005908f010600648468009094a073c0159093014e3e9c228909300764074005908f00120064846803720aa020c25281cf0056029c7d383e9013a012c420881a809716540058eeb1dda140476a84ad12be10bc1fb8ee30b0a4d9201bc0ef0af626bc911829c80570b1408785ce8033006481d80370422033200cc0191f4e00ac82a808700960164005908f001212940e780830286043c2e684ad04b21c7a025d0930a2a559a015cfa700764074005908f162e002200cc00b211e0024252803b203a0bfc0bd90930b9a00dc00c865120a90066024801908663bac7768087020212b41f69567229a00ac28c918711a5006600c909301664154043804b00c645247d340638016423c004803b203a050c08780590062033c031875f02760b148ed404b807640740a1903b00963e9c01880cf00c61d7c8f7806c8167006484980090016423c01d901d0af6267414e8fa70f3e0bfc903817b207601b6a8580378a02559a00cc009039e050c2e6801903ce032406640198f5248f4246803b03f24072004c1dd0016423c01d901d212a00648498009093e424403680371f4e00c4059875f23de031c8468449158e0fb481d823d2a15031e0ee90950032002c8478009093e424403690930076407401b8fa7006202cc3b087a109f6086201bc1dd212a0064005908f0012127c848806d212600ec80e8451006e423427d809d0a3a30d44af878d004e341c033814e813b00ec80e909309f607740a1903b032a03b460e8b0f1ff101b6849803b0866111c7d380370876423201bc06d05fd00260c88019212600242238fa70866))))) (q (q (q (ReplayFast.packedGroup 6 0x459423b8e992bba051c8bf811f0472030a040cc2704ad01fe03f8a8a80970434025407f83c201fc4f583ab000a050417d81ed05de2a1c0cd822124d6041203fc3ab000a153c0a0407d814652e203dc07b00ce020c4a3816700f6191c040807b00fa01fc87f87f903aa26fa03fc11700f601fc040800511ce4ad4110864724d62452041c0b700fe020403e807b0dc2339404182c5900e1a8c6d241fd8d4655da05bc083111a01f448292850b2a4b9c33f807b016e191c49a40b7822e01ec74e8069010621e403d91050e0624b423f932f0a8624ac001953503c1020e0028083044202da041c07b00ce32843f1807d00fe020a05bc0b703f9020e1628fe124fa020a162c8e9264a24120fecca100f6001432382c4822f005403d40b7864201ea041c00511cd01f603d82d10c8e001404188f711ce23a4481807d0102045c3fd87f708ca225461788b3018a57ac58a88c281070014168807b0c8e02dc03d80830c8622ca041c07b010646240fe82c5126a24543fc87f705fa0ed432587f1112a08ac5408423132907f603d807f00fa020406295eb04424ad448288cb03aa1f44158408380fe02044df8947010657aa05bc1fd05a221e403d8647194202dc48a89bf126a045e03f8081072d02de08b82c7016e000a08bc07b0c8e21e4650807f022e0b3c48a88d5072a24d2167c85901024e7c459867925b6013499187e30f9e0b3c17288c6859f01f404082b0822f21e408b800519420b3a08bc07f022e21e465082dd000a230c93e88ca85cb4c9446142dd85ba001417242dd80f6191c43c8ca124fa0bb449888790f9e020403e82b10442328493e807b0c8e24d430195eb05b90bb62c78675130e1b6c3e9800285cb01ec32388790f9e01f404088f7162a180caf588f10b1e23cc16ec0030e7a03a2168c06700f50b3e19e927d12790b1e38b82c6858b4a0447b41fd80f6019c168830f121201ec162895703aa1fe40fe42c58c8e01ea157c4c11b4907f6476927d1249059e00289028107088495a407b80f61f3492a82af02ce259403f808113a63aec4a1407b82ce01ec46f82af1d72259203dc16707460abc4b2807b010601f44a182c50ff61f5c16789a513a60eac051813f137639b44e5847703fa1fcc80542cf859e059e0b3800285b30bbc04d42d1800a23b20b3c6d90e72059c7b589c7058f020c03e80810e3248440518e2105ba38ba0b3c2af000a0b1c73181671e321ce416c416782ce0b1e47688c311d201fc03e80811cf61f3492a8ebb1205059e041807d01020b94089858f058e24c4465892505a2251c73d87cd0f8e059c74f893c85cb01f404088a11132227c93e87fb08ca39ea16cc94d115225f4496927d0ff21fc44fd932b12190b4603e808102264b341638934855f000c39e82d11362156c2af804d055e0e740fb80c905b2233c461889902260b1c46542d9810602047b582d90e3248443b6877305bb4bf48d342d98db2271a157c9b10ab601342af82af11e20a8c39e839d03ee032416e92ef0cea3a344c682d9130d0abe15189b10ab601342af86d905ca0abc3e9839d03ee032416e42e59362157c2ad804d05461cf4172839d03ee032416e92ef0cea3a3445b82d9115d0b96151807d0102044c9668113058e26c42ad804d0abe0e740fb80c905ba0fec49a42dd810248446e9876c85a30b4400182dd139651ac35f898f0b1e269408f8e9885bb001447f82dd137639b442f87f724fa250a16ec13f05a3237c16889cb00061cf400288ff05ba1f848fd830306ce22f448e9401131d0b7603f92552b42250a16cc07d010223ba168c8df000601f4040883f1376001444488ff0b3a2472167c58f131d0b1693e82c4858f3a9c93e42c5800a23fa05fce5d1c9a1a9473240bd8112022c05e80bf2bdd0b061038b74856705fc03c80dd03850a8694f82c2852f022c23a42918e020062146ce511ca61cb2081d3d902061b5a145c77712be1252144c19f22f62a92141c22f000a00ec08995b1276908be1178a7904c7191c25e425fa06a3e840aa901684b30e8c32e425784b2287c12b8a231432078436c80030b1e1ce450e8679027e0c644ec8a15144e0bbc99b89c913fd095e12b8a1f04b30784324863d00320274510425794324a642c781671439078651281e100ce191c4ff8a1f0642001411081410a6e4642101c005070d078651280150006286448b858f143907568b5879082e70dac18040f38c9200660b980f31492006432381fa8033006452386730db603cc52487171476000c2c78a3f122e04fc3e98a4b142e28f44ee8a4f145103ce079873b03aa4cac50141d5949603cc4998a45009a050400c8a470c7a07ec9358221264a1f848848c2f142d03ce51481d5149600140a081e103f609643158a29000a05040ea8a4b075e07840fd936b13ba080c37682f90032229450b86a30ca603cca4090e505ed080e00c8a470cee0ebc376809b00560f2c522867f100e18243358ca117be285a0f0c019148e4a644ee874b24d5075651481d513ba0bbc0028141142e292c4ee8a290336089c10341d58746006452386770e2e4bbc00140198032292a0dbc60103c100660028141003228a40db8615114e229410383af05f21a0c9e4933700d6194c44682ef040608843f189dd2b2645ec2f9803d01e1006612b81b7126607548f28a4513ba280c00c8a4a836f) (ReplayFast.packedGroup 6 0x1ec060804d0e7601a436c820106320862060c07b0182074465542018b1e34220e8c069009a1c6400183a325dd0306060807b000a2ddc1968206818301ec5fd8aed000601ec65a804d1cc63c6400c82ef015a209c93d8c6080f701ec0e88005044501ee18781d1018201a41008c2f111a00146508a9100f6090c13d41d1840e0c3c1da82f9065a0304374862b0d0e30bc040888d111e1f8c65088590fe24c940cf8ab32a9e0cd419b803d01de081412a81d1000608dc2b7823b042e1e7c2fc8e0105ee0fac6464237846e2b82187c0c1157a18f409f81fa846f0e8c034804d0db21ce412c92ef0d2a08dc4138f5e84530e8c23440c184520304103c63d040d0b0617794f6845300140608223965608460fc804c840318f40fd40c18dd21a1c06082ef00550306100875b112a30bc0608c408403013403d80c1021e0064100814b0159080617c832d03d3209c858410f854e0132060c04d00d2030203dc04d000a01a40608b5280d30014108807b021e01ec595806900f62d4c5bb933705de19f4548410f8cea0cf203dc10f0cfa01ec5768069196a08445fd882726d501ee034872300f608040f48bd6840301a403d867519621a0c2fb867d159a0be437693270fce1f843eb91090f0219549de84d70aea117c2ca8585195101ee33e8201119a19d457485f70d06084455482f900f5084639181e884031c8c11382ef0e8a066c5e181e9a65601320eac131038d01ee9e483af0ca6071c44688950452088c3f187fd130601ea0e3d3c928fe25e208dc3af0b3501a6395804d126601a433c81fb2a7e18f4699406980d2043e33c81fa80d301a430a810f038e337a087c67d021e071c31e811a838f24cc026411b85fa34dc0e48ae6821f0134499867903f618f462e4069a3ca01360268069002902ce60e9505038d01a603481fb0c8e0132034c06900ce0132034c069021e0bbc026800501660c84110811b112a25244ae8b7708c64ac208dc3c70ffa1fac992869b271d043e026800500d202cc190822104862a4457686530d464d52059c615040101a6002806910f221dc3f19109000618541008673107e2d4c992822123fe32bc65a8827255101a6301804d0ce6043c30a800504021b9c383806906424d8400180b303aa223c08d883f2485046eaed89172316266429940b38a461c5c5a9837907762ad423f82b4809b046c62f8d3d05f60c3c0268cb30756153c575821103da36940cd8d39100a088411382c10cea44240fd8c2f063d0136001804d107e07a2026c04d16ea317c0fb873d1a720d1c69e80b3103a2baa059c2fb016607b21a3cd39009a2dd462f81f7073a2fe469e808b8dda0ed42348f68811302240458dd8867f2b141778c4a819b033461d432f992a089c5a7432786ce0d1c001431fa3fe12f2100c20116550c6e193834b14c20cfc6658005171e0c6c2e189c918220cbc3f087e32212201c18f83388697000c7318326867f0d3c6c2834b067e36021a7cd45242a0c9c4d8855b0c9202b21a5c3e5064d0cfe193873b0b1a35e41ce879a864f0c9c25e4339932e363c94283af19264b9c25483cb01aa073c1668314865f50046a243279a8a019c6088d8f0b1e35e400a802118ed0c7e2c78d44813b07e404e42dd813a0c7c0fc8cc2813b0b7465f809d0c8a329216ec2dd19860c7e04e864b19490b7604e8ca505ba192465e42dd85ba000c39c8f19010e3c8a16ec005018a2b3c660831f1989027616e8cc3013a000ca1783238d8a18ca18fcbd916aa0be4621832b03d90b7616e809d813a330c3238cbc813b0c7c04e8cbe863f18f465e41b784e206da023c36d008d03c65bb83b5168101ee03d80f0862f01ec46d40b180f602c218ac07b280d0c3603d83f8861701ec750430580f64a72180c07b10010bfe03d91c085ef01ec3a442f580f620a2176d59d09790b962a8800284bb097487d42399b5a490210cc2391a3e08646d1930300050b76207806885a34a6400a42cf891a11fc0d58a4c8473192c6d78239054f398c0014239847236bc0028a711742355c6ca8067184108e653882a71afa00145d08d5709b208e400189c918420b1e17c86f302620aa68df8372854f3c649e18d9c847308e4538854b0a8e14d46d78d9d1e3235f211cc5230c6236bc1c286070e2a35f42968d9c843308643238dae8433086400194310c7a36a210cc6491a3d076e0ed82a905563c020edcec9054e3b320bec7210e520f84437402782fa113c28a81db004e383c36c856883c3211419188c883b7113c28a937a820705f408187090405040e0be886f020506f60be81da82cf08bc2d682190c7a12f208bc6b52839041608290b90d4e4362082c6a10d4642d205bc3b31b11020e6fe80e529b10206376928880ff000c03d808101062a1c00281411176471c4f5807f14fa02dc082407f80fe28dc1ce873d0db619e4ac593a0820b00140a0807f146e020c04091c7150e041418b825706161f8417d92550e09020603f8a37010200141cd81f700f90206002814113d602040418a8714fa17dc1108117062e1f9c23281e1024f049c1d44117800a02044f58a7d01062a1c0a088bb022d047e03d81bc822f01ec05bc1bd04ad020604087e124aa078409f800502820bec0418a8700fe28dc39789ea8103088400280810281020e03f8a37073a19d445f8a570006163c39e8a6f2232)) (q (ReplayFast.packedGroup 6 0x54478e80611c9a058c0af81551e5e3ab473981bd23923c8416a80b11e6622142ec8367272101860308f171c4501860a886dd27be06e407c8ead02b239ca01ac6db006a38947948065258a3b34711803102a2393478e80a303c100d609c8f250db61c9c21984431e5e0fb44c889a30fba3934030851502aa39ca019c023004e380c77a8f2b1db656e41f195cc804700d401386db0db21b740118f2b007601f4056803301a2089c1528f1105de43f41b38cec81a3009c03795b9006a1b6c36c8023005a10cc05680331c4a1d9c3a9826d1e561ca439386dd01c20b0c15d90fd06820db40d28f551cba0f6c0dc8ebc815b009c7a18023806a02b415187790d7a1c9c35386a100463cda056c0d1015a01bc01a86db0e521b6439386dd01d643f41b6834501c2069411782c30d4e393473981b902b23ab2075c0ad006a1ca439382bb01c31b6c36c807d2225008e171802281a302b413f40418db61b6436e804119d902b613686a71e3901be6f980270d4e380a01ac035004e3cac35086371e6d00d601386a30d4e18dc7bd40339db609b47a14027804e00cc6f98279006a18dc3518e0c806b009c0198df304f21a8c0378e0c806703840ea81db004e00cc7978ecd1e4a186413c80350db201f425e86db063a03ac3438f36806b1b6c36c8423015900ce01382790066075401381db0db61b6401a863708461a8c7708f670c3202b626680ac806b1a8c01a407d8d7a1c9c03380150d3a454201ac0270db23cec01981db006e00d427b8ed6806f18f41314035804e3cec01981d503b610cc01a84f71ece3c3403e8698806b3cec36c86db08aa0b6c87e806725d6059c01a89850a563622019c1d50866009c0708edd00663db40d880d10d463e0434c92690c9a00dc78a40d18c6e1a8c7c04033804e038476e81db1ec618640ea84330066034403287610f420fa420241db8892075607080270db61af436c8727003200b413c81e903b611fc24681d50c6e19a20f4c43b087e381a0edcdff088e3d8a0eac7270e520b0c36d86d9002a1e4c0ea40e1804e1b6c35c86d90d7e113c00c802d04fe09e4133826104ca18dc0ed856d10de03841ac91c706fa005432484dc81c31b6c35e86d90e4e03847c386410cd6074400a8ec283b7061c1bf806883ab074476140698db61b64016863704ce039c00c86bd0e4e01a424186691386005436d86d90f263b0c20d83bf1da63c841528f0880d31c9c03487dc83a3076c7118e19054a387a037c2e300dd06c6013827881cf039c2f184ad09a905b61a68d7080fb193401b4041844e2d8a019c0331bfe01046f4402783a205b4013404d987a17b400140358db61b64117807f08462382013c1b1006a006436d86bb0db210fc016843b03aa09b43158e071bda009c6ef804d06da536c0c6837f1bb63794055884b1bf5013600c80350db61ca436c86dd0e0215b42f1804d00fa07820d8c03500321b6c35d86d91bfe111c0ea8f630362009c1bf8e7d0e0215b40ac85e31d6d075636d86bd0d721b64016826d0c7506c600c86db0d761b642238f6304da009c73e81d50e0206c40ac8eb683ab3c9477880d102a20db491a83bf1e9d00d601a8f3f03a301540b9c6db0892130a028c2c92436549201ac0351e3a1a8c7a540358db61ca439086d90e4e1b7413e8637041a00d47138f1d1bee393c0168f3b0ec2113c91e8f4709f60a3402882a31c6500d610686db0dba4a0c34c86bd0e4e0adc241866e806700d40198ed6821f10dc00c4109887e10dc70140ad97de091203dcca30d06327a026c07b087e013203dc25f1bfe057c72c40698aa6000a026cddf23da379200cc005009a000c39c80690db201ec4d8855f0aa2006405687d3073a07dc18c80c902e605343a88131254903c637583b522f101ee0848c41009a000c03d801901e20c1a03dc04d03a201ea078c10918aa03c4089810903d2013400187390b8624a4100932b1785042603d804d0dea07a407880030e72043c1d58f1922e202b42af8019265604240fd820717d64dac0ea420783d21bac07882fb00d2044c26c91bf033e17a43f7888d0fc20a0485888d90f02311c5fb41d583d203c4001804d17d62b740ea8f6b1a0904ce0898200821f013403d86f5000604cc02680030e724cac00c80f105f6209c5eb8003009a3c6405685b3194901ee0f4807b195e043c1d58c5c821f01ec6578d0301e2000c026810f17ea460400c811318ba29042f4819d050201ec62e858f1a36153c5ed8ae7050a34ca087c07b195e03c40f486ed021e01ec6818977009a000c39c85c318ba081c00c8113280208049f687e1015a07748848551049d081e00181330099043e03d8d0303d225dc07880030b86013437b86f9015a2fd41008113021e0062100c3af05f20c4c3f1880701820f320f4c0f104220134001873904021bd44998f19279a02b400c8d0917f6500417c87e10fca07a2084c04d0dea000c39c870f1e3201a48ff81091d89080603d8d3681e32ddc001804d060e2d9c07884d904222cac376807b16e201a434d8b531682080400c89fb0fde1d6c6508c8d112a43fc1a892e70c9e0cf2100c04d03a31bd40018133870a18e2078c211165601ec5b8804d0dea000c39c80690db20e0c0788b4100320bf4740831916d503061d787ef100e22348ac90b102660f2c94292e705ae03542d2831680f7) (q (ReplayFast.packedGroup 6 0x8c36d86bd0d721b6401480d100ee04a47a38e6104e202b2014c01700461b64014817b294500a600080230db61af435c86d9005a18ec1388f46802f005c0008f810d463cba00dc0010d7a1ae4a814017802e008c3938453006639e42be85d50925005e00080230d7a1b6400b801b005200bc22d856904e2517c041402f8052008c00b80e50d721afc29084510c1900a600d8721002e008c0c781890bda1df200dc023005e01dc0178029002e008c00d88d7032a000401186db0d7a1ae436c802d0c7609bc034402f8e4e1c8400b80230db61ca436c8f471cee116c33880e705220a340a98eb08053008c0c28f468037062c7a34017805e000401186bd0d721c8436c80d1003600a4212863b084e01c400b856d0bde099473f4029806a1c9c74384928037008c39086d90ad2158c0c585ee8003008c01482730036008c2298001003600e40118451089a00bc020803f1d9a1a9c76d40419e4a1a9c7b0403f8db61b6427d86191acd00be01f8f2e8003006c0118001005e3cbc228803f8d4e3dd2017c0030052000401780230036116c22c8727007e04a402080438372126a020c72100b217ba01fc0230036114c730402f8046063c02940018a46006c01187290db21c9c36e802f007e0b0c000856b00ea01041dc8aef03a2560c89f912e8083006c01187290dba01d401482712ab203e4012946525f2011439382c30a461ae436086d9065230f489f835d03a221bc265899e80031c9c394803f058600bc00d80390db61b640008aef0846444a01fc6d9007200bc03f801b0db61af4393803f097601040218e431c9a18646b3852b016e108c3538695149a120c72e40438046010c04285230d721c8436c86dd25f206e4aac8129004a016419485ed077101060118e59037204a475b815b1cf900fe011844d003500be01f801b8052008c00c8049031e060c00d8e61087600d472c401b807241e4024802900460144393872900820b0c13880dd0cce0a8c0bc818f02a2006c00c8721005e3b047978e831df245f40268f5880a309cc0114041803200e436d86d91d86006c01180290092060c1bf836d007201447218e4d1c7e010415283c91c9239bc72a40518036008c014804906fe0db40c780190072018402080511e5e01bc1528e6f1e29018600c8edd00a3064c29390788003390c72682ab00010126030801b807200a401187290db21c9c36e80e3031209cc0bf8079183a006c02482c300a206cc0e882df0536199424c40518e4e1ca416186db0db2390c7268e59000218641558b1a807300a4011805103ba062403e80390046017c36d86dd00ce191c0598d6914fe2ecc619811302d21e649b4403980ca00a405a867f221a008c028818901c61b6c36c8727002a019c43780c901a200e40dc8e610d920a0a01cc3c71e5e38d4165803881a3114c01140c9804609cc2298edc816b01f4014802300a20624059c52300461b6c033864710de2b8c5838eb308a2006203ec029004601440c480e30cfe1c9c2ca807d0eba005436495b680fb00a4011805103121b6c03e864716f901f639487270052008c028827301c644fc15d86db00fa3cbc76e8f15054a191c58e407d9ee60142037cf591e5e0f24760405180ca0144014802308aa019c03a8c3d00ee05f2032c64b0031018601187290dba032202cc02900461ae436081991fba05f2029c1831cc10146001802900461ca439085ef0bda039422d818f016500a60148002807f01dc011403580461b6cae040299e3a00a43538f428053133401180291e7e01240b940298db21b6c016862b0046039400c87290e421c9c36e843b1e8e18dc338800904ee512c146855302f600fc89287dd1cee0f9c01482b701da323c78240338db2014a017c5270325009e35991be8047009c030801900ca009c0378061003200d4011802f0d4e1b6c39086d91d7a057c351828300fe108c32383cf1c76443453f402f804602d401380350db61b7402c86a71cba27d40f04023816a01bc03080350046009c36c807d1dea00cc72e802f03723b6c3da8e30806700cc36d86d9050500ce013802300fa3bd405a806f00c2006401a86d90c56108c019802f1cba01442b383b91ee900beadc86db03c206e4151802f1c61014636c803100a20cb40fb8202805f00bc7898f28816b008c13e40ad8c760a0a03ec6a700690186011827908661b6c030807d1d2a37fa03ec02702110186013844500c204247b04061888a10cc36d802700463bd401a872707da26449a695e31c623b6c315838c80b3008c13c4035804e3cac6f98445004e3cac6f995b9006a1d943d680231dce00640308059021a3c7403e82790db201fc36e81410db60884117864700ce108c65c83b323ed01f60c3816f03023cbc73989531d5901660138f2b1be6008c77395b900c201641268e2280b3009c7958df300463b9cadc8059004e0064032c7210bfa000a02cc0610db201fc7268031006a1d943d6876110d21d7c05a91ef0ec601640328e73246a03b4790811900fa02b45c8950b1d2606bc75640ad9e5e1b6403f8f1d0a021b942b385c314ee3ab494a81af07aa176451c8e931e66167c11d407d8a52064a032cf1d1c9a0194aad81bd0a02064c79740659e3a393405a8e932b0203bc06f91c91e420b540e980b119b20c347998f01227e3cda030c0350ec248f43af80590e52) (ReplayFast.packedGroup 6 0x4340ce8197037e023458d87cf1cf60a045ed8232823330ec64f83b51bad044686790cb0af6415a084c9a327a2180c04e40c38a5e09e411e80c281e33e6c2bd8fc281db0e8ca5c405580aa49bc33e83bc81d303cc4f340e7a8da0872072c00301ca398c51680e50e7203a400c800516ae039c66482dd0c36089c2c78ad101d7005c38c80b481d3039c66480e5000650c431e831a81cf00145ab80e701ca333466886830cf24d844a8813f15a2311414f828505f607b43a1836f03be1e8a073c0e50c0619cc38b82dd0006163c9778739002e04448ff80e881cb039400c864b199d039666780e50c8e3322072cccf01ca28b4535800281cb019c3238cc9000a2d5c9c9801524d6088488b82dc81c350c418d40018002096206fc00104d10376000958a81a3000430f40c980021f4a061c001073102fe0008a54816f00041cf40b58002271a059c001246d02b60009488813b0004a3d408780024f8a042c0010bb501ce6518bbf1b9e2c946eb806d8bee067c3f38465044e049a026c11f075100e62548316806b30cc53f8d951ad100ce000839d009a000a00bc0030066006401c8035002e191466b4017802e1ce401a803900da28bc0398bdd1e46001478c852316b2027408e82c7198d00e600183e5002d00ce0019303002e000c2ad89b1286200cc01a863d19ad00ce01a80170066335201ac00500da00d40568085173201cc59880b3007203140438a97067a0bbcaf88b44807300d40568b8916f6136401c8019028214d40398b3102621bcc5cd82190a121f6490b40b3802e00d40018739007200647918645173502b600b8f19006a2dec01a93468073005c0a5806d006a2e240398b31010a2e6400b8b7b028204c429580030072156c54b814d2089029617e81c8810b001400b80350c7a2e6c0019431009d020e341833c80ef46040014035806a01b61538016806b01b401a40718c8a006201ac01700061ce40428073014a50c400c803501063c6403b4035814a000c01a808500e208641d780ad28021f8c403938e815b005c39c8d4f1e460bbc99b8f19010e354a052c00300e601c410c80a51aa20b645ff40a580e601c410c80a518361ba434382c11791029600b8739006a044c10c9401047e1f843f1804100ba4424403855104024b9c3438338810b01c410c8035002e089c0018739015a02cc30d80190ab602949e38084816718f46a840ad802e1ce40388227043200d4a1880190c361d149958bfe814b010499340858c2a1a12041c073183101f617c83af0ea901c6001821900fa01c455788d10b8600d400b8f1915e204cc57f407d80e2000400b873904b20f1c4e39157012501de21980170cf221947858645183500d610c803500ee278c039943f141100d603b89e304ae00d41138050806b01dc4f18073006a1d2c504407787460864173825680eb035418a4073800601c64e48016809732843f18c27033e0884025406f800a014e090833c802f005c029801480d312a418a4053802e01a4002805300ce191c3218cd518322e6410c8d9f0dce0be41d7860900de2c24177938f047200ac404880504a619fc41d87f12212517c383822b1aed01be00b806700d2191c60c80051732014c66a8219075e0be4151801b18fd01a600b80618c964ebc00c4059a47a0c12029c0030002005c1ce804d8e7a1c42024c6ed076a3e94078928f0e6601cc19b4017843201246d0813f0cf2014c02c840f1b562c346418019134e005c8ff8221000a2e7c02682fb026a072460f40598002014c6d580491b4204fc586867900b21b2c3028601261212f40468c830f960a1442f87d5000639ec3e98cda80b301247878da080a701246d0926b000201246d086790e2e086409f8b0d1906000c3e98221000a01360298b9e8093320c0248859043201346d5892f0bee1a0c586865508be192409e8e4508920062026c04d009f192400c404d809232843f1804d161a00145cf82fb2166028c10c92491b320a046a68cda809b01243f18005173e0bec0ba83108093086444680370c92001400c8b9f00922c340ba8c83009e36ac33a804d00a7336c028c2ef0335013e4e0892e809b000438b87d31b3601342118d7a809b3e441c4867f2a7a307a024c3a3014619f415f8649003200dc4468c830092455c0264049852a0124052804d827a11247224049800a2e7c10c84232a7a35ec60f83891f4a0b4c6cd804f1f45010e33f868705d901061d787e10fc6442440392851fd20f3201fc401003100e62ad87390cf6090c763403594d249ac5364033829e26c2017c005176500a637083ab05f600a4189802d8fc21f8c8848807262e1cca014cd7f09f2300a00dc64b0032190c370864d003633a4014881308462acc66487f90fee20ec3f8889504561c1a014d241113a1fbc33f81ee8037190c00d881324822274011c7f10d46463a00dcab32aee1fdc35188950a71005e322864b09790006011802908a200a40118077002e1ca439086d90dba519400084230842006c1e78e7f07710006014802300ee005c36d86d902ce005c2918001005a1c8439380430be10006011802900ee000436c8017005e140405f95af0a460ee489780750db612e4061801b050500be00b8001032602fa016c023089a00a6014800100461b6c35e86b90db200b4138863a8053006400b803508763cfa00bc0170002)))) (q (q (ReplayFast.packedGroup 6 0x533c09d41b18d2e01840298155105604720b6c58f029d001e003816c80c7001c0314073800e01ca021c007008501ee003807a819b001c06641a5800e0cba03fc00700fd068e00381b28203001c0804199800e12f20cbc0072941065600394d68327001c8cd418f800e26f20c4c007293d061e00389008307001c46e4181800e258a0bec00712cd05e60038c7882eb001c5c94173800e31420b7c00716c505a60038b4e82cf001c59d4159800e2e120aac00719ed053e0038d708297001c61d4147800e2f9a09cc007181104de0038afa8267001c56c412d800e2c82095c007164904a60038cfa824b001c6514123800e30fa090c0071ae904760038c9e8233001c56440f5800e2f4a077c00718dd02fe0038944815b001c4a04083800e2efa037c007156d019e0038b0280cb001c5504061800e375a029c129000e014c1d283270231014e003805303ee253a029c003000e0e74002833d1642014c0318227193e0bec6eb85c30e7a11a461392570fde22343f0925523f60c0c1b3807f187601242b9918280a7001c64f8005067a000c0fb8053187604646eb86ed073a0bec23487ef106e223419a92a92306094412984bd0b2a19fc30091d5173a148c22794c928be14ec1fb8d910a0a00aa029c007000607dc1ce8c9f000a0cf46eb89cd064e0e94234888d255204d425e4035800e2c843418b248067001c0418bbe8037161c00b4015a8da005a003c00705a2014c03080330c8e00545188a7f000e20ac50f401580c2014c323801500ce00d200ac053002a150c8c488790fc6044c32380672621005601980070546014c3238c69189a0bec03380150036300a030c00700ca000c050803983d603d2014c0d5059a00e2010c13b001f02b42c94007802a01840298647001e2bd46b48021197a019c60182f9075e0bbc9c78643239e001c404402180ce000c323800f18d235a40298c03076a00848c48879073a07dc234402180ca000c39e852311f5003e00780670066014c3238021179a00a45f04021801e191c01980150b1e005c05f80211895003e03386470066299c0328053163a00d46198cef02a24e3c40480bf001d014e002805300c2000c323802f000a2d2403780ef16b901be037873d012903be002864701de019c59a40c78b4a031a044c609011202e414982b881ff266c00b40f5899a049407a863523d103d60f8924901460e8c0e1867d099a38f40928497174a2ce4332917281b70b847f54095873a0342015c585002d004e10992028023044c55f400f802e1b9c41d87070e06191c0088013001e108c1bd8529000a2e32009c6e710761c1c29187f122d645ec08689790256163c0018a5103e24a5a008c703168e108c18e400f800a00ea003c6e7107646243f8916b01de0ebc9ae80150c9a456419b81d90a06003c1e68807100a20343e791090a7212a4008854302ae0574096917b000e004c104857109c6210c2d4400789520b5c17a85ab0f721ef43e0922d247a1e743d9828f0b521a8c2b886470d42203c06d85ff000e025411890fa802312a416b850303b203fa007c83b23121b9c1d787f1066e140c0ec9159002a19340ad811d005603541648011001e572c3dc87bd229604dc32380f50e9a203a007c00f1231047641d91890dce0ebc3f8833702b6140c0ec915926ba005432682d709521a8ca23880501ff03fc2d48843240e49b490540ff85ae140c0ec8571101e082432380110b5617fc3e040ef81de1b9c08e87f12a1e20ec17e918902424d7407f83af0fe20cdc2b98577239e244440780d502b6082c53b919f2b9504761d787f9111e04747ca91970ae6005a090c3af023a005c09087f9111e53a47ca4121823a005c17e86e70fe2543c316862f101e15dc040411d8042005207fc2fd075e543c19b80ff1b4a0f3406a82c902b629dc3d587a924da47e42d592030476003c48c949281ff0bf440388051942442422e8049045902fe00180150c9a02fc1d7864301fe03bc0ce94cf0242465c2ca85870da2193408e867f03fa0a0433587232a520ebc3218121232e165400182f10a46191cad283b282431b9c446888f112a32843f887fd271e382208ec2fd075e190c3738733058222744468813254d03fe00a8003017e1b9c32384550c9600640918477082213344e885a3027a0cfc0f3869e81df02049478ca1058902fe3238015017e000c37381232276091c48b80ff0ff220ec3838c170b6a2d1a05fc64708ee325c203806480c7018c26e408d9b5a42c2031c005176202fc6768dcf192a0ccc2a78b1b017e33b40028bb107560bec03181ed1b95018e0318dcf1b12504c64a86eb017e33b40028bb107560bec0778735111a225465087fd07220f340ee808c81df00145d882fb017e33b41d586eb0ade26e42ca85a7023a1f8c6508313062235341c880ef007a08140ce81a30b0e16243cf84d705ee4b3c2fd84771b9504762d385a5017e33b41d585c30dd600145d889b9100e22341e683cb0e6603541668317061605448da8121023a2902090c1dd0b2a51b42d3800517620bec05f8ced07561bac2b7819d03460a7427085e906264f8414087e10e560e8c3c08c47046502fea09812916360e741e381210e7a373c618800517620be405f8dcb03923252094c3570005049e0a3801682432224676411f855e3f6208ec1131acd023664a87e3033e) (q (ReplayFast.packedGroup 6 0x4dc2c78003020204ac00780130042015c0f540078002018c009800f0cea001c613863d0fc21f8c0cc9255100e1bf43048267001a163c0a78dd9109a02dc14080250612037455983a524764ca40a4400d8002004c09082dd069204da000c00f0cea02f438b80050026001c01c813f0002018c39f91c70442309c31e87e10332495437e8609001a022473f8ff31386067404e8e710502036a007c005002601240078039074619f409f80a305f6018c001802b04420b0a015c855185a013a007c049000a004c015828500760bec01a800f0252074412e400f800e004c341814b02fa00f42f985f700c64e0c09d8ef7001d00f600380130d06052c0c082dd0752000c026811300c601fc023813a806b01240cc87cb0c7a216c031916b184e08844c98070805701240028013026e04ac099806505f600ac0cc85f90dd251c444687e3259e13d40cf402b802604dc095800500ca163c17d8101000e00ac0108002805704ec033806309b21bac2fb812c8043040400280650026001c02380dd026a068c0da801a802700140778125015a05cc003816900260464177802b00f600d40108063034a21442c8880710ce22340c9923907961aa41d880d7007a108c0bc403d8dd61cc42d280b1104a06f2010c601017e163c0538020806b01ec0b982ef024a066431e810700c60e9433c8199017e01c41b286611326103c31986c529e2000c0a284cd083d00ae01581990c7a018c301863300e100ae0158099017e1c4a015c937006a19d405f81e100c6000c0c984cd0056125a01ac675033218f4031860303562934015c58f029d004e09f8063006e04fc03180a302d203bc05f800723fa471c00180130092064c04a851700fe0ffc0899138802708d41208267014619f41d187170112003473f8ff3138603b407d83c106da2e9414b8cf5010a163c015400782ce0474034818f0026048416e81390dda000c2e180350746030402582f3007a0a040218049000e022c0ee9434807b3534a3a87f9194200f43f8880712f2491ca5b40438cee0af402191f280974cdcabb809b26f20124140840b033100d609b8745014a0bbc9b581968027059c08e8069031e012c009812300de07b42c780cc802704740c780f5002604ac4b4936b0b1e0a040c48063029e3032009c6ed0b1e070c0ed82ef05d60bcca5b8183018e06640f58049006a071c107806b00260202063c5910b1e1bb46178687111a223c04087e30fe2200c143940122f625e418b84f9018e221a07ac147025204cc37681ed009219d42c781eb029e0664343863d0102018c0ce860304d606fa025c18f00d2059c08e80f5028e04a4376804b111a30bc46c81990092163c0f540f5831e01a42a7816681831bb41d182a3033e4fb43f081dd22121f9492a808b28e23822034c16701de05cc07a80ad023a063c092858f0b2207bc08c81c305d60bcc8e3822106221d549f888490ca61f8c0e580c100d1070e99b809b26f201240cc867f038507be9b5874505de50fc0cbc0630442026c0248673032d059e0b3800502d1059e002816683d719d40a786091ede19bc33f82810a91076e3768807100a32848848f951f4a23640ce859503b5049e1408609024d059e0b7815902ce163c01c80830392019437682c083d3165400a41db837e012207fc6030e2e053c07f8c0d109a09ac10d81da83cf053c74e86030cde0b7c7a9862683c304ec8ae93048223053c52640198222006426441db81ba033a0e8c221044e57ac031417fa09243540ae815b1f6a05fc83340c99f9615ec7e7406182b20194064816f05de020c1d5858f03920b0408386eb0332018402740c980ca00ec33a81d10192000a0cbd1ff033104f60a781548153076c869409583e213347f9945d0846303c09e4073896a09aa019c03323aa47ec1b3839d07ca1cf42668d471d1a013c0314033a3f60d9c2ca800507ca02a439e839d06ae02542658049074a49cc746806300e6065c01a80330c5201ea0cbc04923a61cdc0cb888d0fc604741894117822e3df20e0c0dd005502a60fb873d111202a41d28821021a0f9439e830300fe00141ab81a303ee0e740e0819d012a0eec031803b044e044c92b80ee83bf41240a9906683b7435c2bd905883b300145af41d58ad21ce40e9c5690b6e1c3a0e8c0650e2e00ee019803a8393020c33f80330d0e06640e1c14f1edd06fe0a78016837b10cc2624019887200620d9c445003106c621f80188353150400c4187887600620bac447003105b629a8018802f162400b41558b16005a0a7c477002d04d62d8801681cf13b400b40dd89ca005a053c719002d02862568df880c3108c0ba4039800619f405380190746018406e80a30142145c01c85790bbe0a8407340a7827e1924031406180c2005a01dc1690092020c0528167029605bc0ac80030b1e005c38c80a70e7a0e74746803a814f061c0a5816f026a0d9c0318e69014d052e16083ab0d5e07b2096c80f111e236208ec2fb05f203d2030c58f02b1014e0d48016809305b40a7805302aa06c409681b302960474001859105de0bf4030805302aa0ebc00b83cb239e201c40488050b2a32843f89109251e01240ce807f299e16242c3945d08de087a0d9c1b1025a05b400b805302aa0184001811d07560184029815505de0f2c402910925520664002833d0336047c113819d00c6) (ReplayFast.packedGroup 6 0x2e42ec85e3002200e40058025001d002e004803900060044064818d0bc6022c05c800a8073000c0648099011602e43bb4025835e1252008c009000607d406485e3011602e402d804912c20094008869306f9009643680b5014601544d640118012009406480490022017401d401180d6022c00180b900b649bc0648775234e00443c980c280230024045800300b602e40648775031a009404c814d03ba49bc8d3800510da551c4c480c304a600240ce8025000a00e40d080bf009a0f3440388050fc632848848011067a2a8c9e48a8c80d70024045800300b602e401280c9000a06344c48099012601ac0dd87dc81271caca28406b8162071402ec4870125016e30086330012032402480030132016633c800190ca0002008d51b00220a22026c06500b2017402682f900d500e600e8141015e095c7fa901100ad00a601c8008802f01f49f888490ca64d540e7805b0051003e0078016803330140898b368013000c06980d5015602a4004809f012a028427840098152178c00485d9013a02ac04f80d7035e1ddc00c801681af02a42f180ab013e373204ec0a9013e0274055827501ab02a4055809d013e0752069c0a90156027404f809503a6513a067c63d1ad103362ca80cb812a17b2054c0a9000500d601a8fe500dd03260458097012a000a003c00703b1031e00381028127001c04940019e160002060c0070e8502be00380ae817f001c4f240bd800e0caa05dcf6b000102e6a178000816f50b400040b3a8620002058d2ef000102b677d80008157447c00040a98e2a000204fc55b000102762af8000813315440004097a2e2000204ac739000102463848000811f1be4000408b8dea0002044c00717c9021e00388a2810b001c0724083800e0b72040c007146101fe0038a3480f7001c51c4079800e2d7a03bc00716b901be0038b6480d3001c5194067800e2f8a032c007154d018e0038a0080c3001c594405f800e2f8202ec007151d01660038ada80af001c4ed404d800e2b5a025c00717d101263858000808f001c5e0404580023c64070404380020ebc0a19102807b000413981b680730e14000403780021ce48074035800e3f9c59f40319e32000200ec007077d006e33a81108013000401e8001001201dc00e4009800e00d4004801d006200dc0bd8185031641248129067003618ac055910e80370004018801d003615642174037806a09f200dc007093a42d400d83632185006e01b803500120b2402e8031003a006c01c830105fe1d7c198904902f605c40bb8fb5204a1a048334039806200740eb81cd209205dc83340378062007406c80d50316419a01ac001003a00c42ac8375020900c6000878d21aa00c4a278187219900c60008607003b00040038031003a001401a8fb5183a09d488f8f850e4a096c0f24035803a05d486a403180021e3400ec0310002433401b81b11f6a3074772801d24420a2c37b870e806300dc01a90250eea3ed401880388077124405940398eea3ed400d8f730496401424381af008900de00080030e7213c4000911f03a900d60008f45000a4be401a86f50e1e1c8c39c85650a1a00dc86681b11f6a488404f8512806f4f444c480fd019d00d60028ed11d0e00d421680bb04923ed40d881c1219a14c40544035a5f210aa00dc03500361ddc01c9067006a00ec01b846d02fe010c2ec81ad008b02a400b4043803600d401d803708da05fc0a885648037001c0008037007611b4002803920ce447c0dc815128f24be40d686f7006a05fc7da8f45226a06c4287850d0e46433400d84970212025a01dc0010076447c001403b8072419c01b8fb502a205ac0a6902502c64354000803502a20d0c2b24039806e3ed40b2815f127e4354812851501a500d60038001000a00dc7da8f4502a21554408803528f200e4824846d02ba06e486a844b25f210c437a92210e1d00e6003800128f2053437c93c7118207cc04340358002155400280371f6a0544833815f127e00d4812955b265603e439293e0806f000401e8007000a00dc01c81df204a01140a89505183a02e480290b52ab24f9c07d905905660e8c1e082992186023c8524039800200e41728001007600f64088002807700040a880390aca0d0c0a64039800a00dc833815121aa056c0b09049204a03e4aac4037800e0544aab8001068600040718151006e1ce488f8811029a541403c9049204a00740ab90d503a610b201bc00702a2555a01ac05f02a205940af893f21aa409407c853e806700042ad94310176134c42e402b83f20002012c36f0001008617d82f917a9004e31e8a7e801f003c0098021036203247ce4021a1e215ec83040138366043c078400f801e06cc0878fc8801f3f3c0d890f4801b275c1138a0a800f00cc0014001800600cc0098005001e19d4000800702de0564041806500c2018c2c781c901fe4ab416040078002003c33a801305f6001c010800d026e04cc080858f029e03fc6068e9d00ce0a0433f86eb250e3532006c021000e000400786750026009461387e70fc21f8c232910924aa201c00683490b1e06040a780ff275e079c6068e9d01ca06541ff82810cfe1364375819105620ab45598731022a032c04882e9076e169402c4025801e478c0034021801e001c30180010cea04842c7814f034d001e0318007044e004c17d80370002))) (q (ReplayFast.packedGroup 6 0x2e2003c00500020504003882b04ad001e0008005028200c400382570056003402889d6800f0be41d786ed000e002c177936b239e026c52f80090b3e29e40f58256801703a405984cd013e010c4f4400993ce50fc53d400785a6095a000c0050056001c00a8113021a003c01c80190006025400d80b30002013c6b440018116025c0058083018a0004300800915fa1c74008801e803700540898c0b05f21fbc3f18311044235bc0388993019d006600a80070226003c60580391a960174041400f801e001c00a81130106006c001801903ba054c00e802525ce008c4bc401d8062020c5fe86eb178a007446c8683029622341148aaa803b00c45fe80950106301c05d8aab05de39040cd8595044e00842f74019802a001c0898083001e006c0018031012a05441e69103101220143f891090032002c01385950bde0074027802100fa25e47d8822103c649ac6a14021980e0084601401d810623649e4801c804f1cd48c1801d8dd62ff200cc113010600647d8831a8037000c0078007002a044c0418095006202cc04f803300360be4012921702360c6a00dc08302a2243c00c8687220605340ee815302c2032c8278c3d20a5003e0038015022602f2003c007005600d2003c0150036001c00781dd0072000c05c86df004e00b4017801d0cfe0cea00ec02d02ae0544196814d09f2002c5c08687003a4142017c0830a560212016cb870a562e52013c01b065a00740038003013e0544007801b065a00e40a681dd209e04c40138b9522060112007c003016e001e01780030062054400d832d000e2fc40a6806f026200b419680a716a2007417e904f011a003c353803d2099001e00d802f0262000c018802d000e02541968117019a16542cf800f014e00f42f7402f800600c4003815100360cb400a810d00e2053418d8085009e2e3400480c5064a0bbc54a402d835205b45bc40078016001c0388bb8800f006c0018031001607740168687000e0c6c10a8b4a805b002c0ee80712866001a00dc003002a00c400d802b151a2cf40308b2f05de4dfc33f86870d06006419e808b06f9006e035802b1659005600a801b005600140018095005a016c596402d800600c4002802b002a006c016833d006a00bc597803716f2236444787f1044a2d0a01bc00300d6006a017c09500b62e1a016c0030176006e002802d0036005401b807715362ecc1778003017200bc047809b166900de31e8003005f02e404f80b3011e2ee403c8b37099a00da016c01b000a00ac00a804f005e01dc59a8a9b0dda0ebca1f82ef26fe0cf404d80030cfe2eb401886752535009e002802b00c204c4042401b800a006c00183230171006e01580150036000c04a8031004e2a8c59e802d007e0cf2016c2ef2be22d42013c0150056006c0018031012a00fc19e802d0352009a01fc67300021da2013cb2f0d0600b401383af0b1e50fc4628a950b2604c40f48116805b2cb4a1f8a92804f2a341608b26804333e4339860300020b3a00dc003002a0254018807100b201e200ac02b0042005400180410062021437580830a56136400d858f014e009c3958047033e1f843f495110fea17cc27f83ff0c42017c31e803f0166019a013c065012a0344746808900be01b4023401b80d6020a00ac00300560084016804d009600e40208bc70a56010401080390096163c0168095178e136400a8bd101a2006c0a78049179a089c01f8190802b1bac483868300e62f342c980e7002a014c0aa859508be1cc48018027111901ce31e804f01662f3a016c07500720084020802b155a1bac55283ab0059006e33a80b9016602b436280731c36006a03ac09500b6012a016c02d033d01ae04a805b8b1e03aa025c03900420104015804a809b3fc41a4404b97fa1bac05e8bc50bd2067c14087e10fc64424403873311b24aa41a4867f180e3014acf8aaa804300e402080210056302a010c04b0082000c04a802b0042163c05380b515720bbc1e88bd480430104001804d0a5600ac0ee8921012a02dc0278c330cf2164c00080210b1e30e48df80150dde137a026c04100563052025c0410056012a020c2f90082020c01c808502621bcc26c852b055101068bd87e10fc61f94403804100b645ec3f08041009a14ac0d4800309de00c405c80450bea1b143198d8a80bb27ec638405b92f20ebc07b4041808201368bd87e10fca000c018804d026227ec4bc8c70809b000c2e1917b0fc6201c3f087e52212352c4bd8979047e1bb494292e7075e4584954804d025e16842b882d704120bd2020d17b0fc6201c3f487f50fc21f9417c832d0b1e029c0018591012a00c402084ff0d5a1364aa7804d016a2c1417780c1079501368bd87e3100e1f843f2910912f208fc94292e7075e04bc25482d7079601d41e64041800600c48bd87e122121fac17c83ff09e60104007809f007e016c026823f0dda4b9c12986b70cfe1a1c2f9863b063501360018031012a362c026958705de31ec110924e80b71f8441a81310de61422020c003012a45ec3f088350082025c04586c50dbe411c001803106363c3c2fa8d8a80ab165400a8592809b362c2388b0480930ad4935403d800a12b406f403ba4d6298a01cc0310005009617c888d111e22543f187f10ffa0c4ca8a8978801300f40044011818e0022007c0910011002e064808b0006) (q (ReplayFast.packedGroup 3 0x493c12b400b8006170c0048001000a0504005802b001a088400b89d705de066c12b400d800a00ac00080070012000c018800b001a050493580310b86095c05782fb001e00444ef88971136163c10086790b260534086862300a6042a008c2ef287e047c72088b90ae60152007c9d703da283a006c14113c200340158a06801b1d14a1f82210075002e09f80068013001c09f8001010e01ec041800700ae163c12b802b00c6164c05280e700a604f403f40078006000400281410016001c52c8a7f0012095c4f682fb05de004c11381ff150a0974544858f024d002e040863d00d202cc0274009812a0e8c33e80f309ce) (ReplayFast.packedGroup 1 0x52001400080070012000c04a800b08e205044f682ef0056284c006822124d62a24af88256801b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38921 : (runProg 6 (evenMask 217) (s38921,get4 s38921 0) p38921).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3981 := (m.poolC true [11, 21] [2] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4001 := (m.poolC true [11, 35] [2] 0 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 35] [2] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4493 := (m.poolC true [35, 50] [2] 0 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4553 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4601 := (m.poolC true [42, 50] [2] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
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
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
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
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 30] [57] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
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
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h52 h56 h64 h78 h79 h84 h88 h93 h99 h102 h106 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u35 := (R u99 Z1765 99)
  have u38 := (R u102 Z1924 102)
  have u110 := (R u46 Z2348 46)
  have u120 := (R u56 Z2878 56)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have good : Claims4 f s38921 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3610,(R Z6988 u88 88),(R u1 Z4 1)⟩,⟨Z811,Z4800,Z811,Z811⟩,⟨Z1726,(R Z5466 u106 106),Z1726,Z1726⟩,⟨(R u121 Z2535 121),Z6008,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3864,Z7535,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1023,Z4894,Z1023,Z1023⟩,⟨(R u102 Z1953 102),(R Z5562 u93 93),(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R u56 Z2826 56),Z6216,(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨(R u65 Z424 65),Z4308,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1254 57),Z5280,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2189,(R Z5666 u106 106),Z2189,Z2189⟩,⟨(R Z3069 u127 127),(R Z6450 u88 88),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z584,(R Z4560 u106 106),Z584,Z584⟩,⟨(R u84 Z1438 84),(R Z5377 u106 106),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2336,Z5797,Z2336,Z2336⟩,⟨Z3397,Z6698,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3668,(R Z7119 u88 88),(R u65 Z29 65)⟩,⟨Z864,(R Z4821 u93 93),Z864,Z864⟩,⟨(R u99 Z1797 99),(R Z5487 u127 127),(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨(R Z2607 u116 116),Z6056,(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨(R u102 Z292 102),Z3999,(R Z7642 u88 88),(R u102 Z292 102)⟩,⟨(R Z1075 u93 93),Z5206,(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R u7 Z1986 7),(R (R Z5583 u93 93) u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u56 (R u52 Z2884 52) 56),Z6280,(R u56 (R u52 Z2884 52) 56),(R u56 (R u52 Z2884 52) 56)⟩⟩,⟨⟨(R u78 Z477 78),(R Z4368 u127 127),(R u78 Z477 78),(R u78 Z477 78)⟩,⟨Z1326,Z5308,Z1326,Z1326⟩,⟨Z2238,Z5687,Z2238,Z2238⟩,⟨(R u126 Z3200 126),(R Z6498 u88 88),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R Z620 u14 14),Z4631,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R u126 (R u78 Z1545 78) 126),(R Z5396 u127 127),(R u126 (R u78 Z1545 78) 126),(R u126 (R u78 Z1545 78) 126)⟩,⟨Z2415,Z5826,Z2415,Z2415⟩,⟨Z3446,Z6785,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3752,Z7235,(R u1 Z45 1)⟩,⟨(R u84 Z902 84),Z4842,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u52 Z1835 52),(R Z5509 u93 93),(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨(R u52 Z2669 52),Z6112,(R u52 Z2669 52),(R u52 Z2669 52)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4048 u127 127),(R Z7729 u88 88),(R u71 Z332 71)⟩,⟨Z1127,(R Z5227 u93 93),Z1127,Z1127⟩,⟨(R u56 Z2036 56),(R Z5613 u106 106),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u121 Z2953 121),Z6334,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z523,(R Z4413 u93 93),Z523,Z523⟩,⟨Z1372,(R Z5328 u93 93),Z1372,Z1372⟩,⟨Z2257,(R Z5754 u106 106),Z2257,Z2257⟩,⟨Z3317,(R Z6548 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),(R Z4692 u127 127),(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨(R (R (R Z1603 u79 79) u93 93) u127 127),(R Z5418 u93 93),(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127)⟩,⟨(R (R Z2453 u79 79) u127 127),(R Z5849 u127 127),(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,⟨Z3506,Z6855,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3823,Z7372,(R Z162 u20 20)⟩,⟨(R u84 Z947 84),Z4871,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1883,(R (R Z5531 u93 93) u127 127),Z1883,Z1883⟩,⟨Z2757,Z6154,Z2757,Z2757⟩⟩,⟨⟨(R u71 Z364 71),Z4248,Z7772,(R u71 Z364 71)⟩,⟨(R u71 Z1172 71),Z5250,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2099 57),Z5633,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z3019 57),Z6398,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z559,Z4456,Z559,Z559⟩,⟨(R u84 Z1422 84),Z5348,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2288,(R (R Z5773 u106 106) u127 127),Z2288,Z2288⟩,⟨Z3352,Z6610,Z3352,Z3352⟩⟩,⟨⟨Z775,Z4775,Z775,Z775⟩,⟨(R Z1656 u88 88),Z5437,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2497,Z5964,Z2497,Z2497⟩,⟨Z3563,Z6892,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3616,Z7001,(R u1 Z9 1)⟩,⟨(R u1 Z825 1),Z4805,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u102 Z1739 102),(R Z5471 u106 106),(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨(R u121 Z2544 121),Z6016,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3880,(R Z7579 u88 88),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1044,(R Z4900 u127 127),Z1044,Z1044⟩,⟨(R u102 Z1960 102),(R Z5567 u93 93),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u56 Z2833 56),Z6232,(R u56 Z2833 56),(R u56 Z2833 56)⟩⟩,⟨⟨(R u65 Z431 65),Z4319,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1276 121),Z5286,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2213 u35 35),(R (R Z5671 u106 106) u127 127),(R Z2213 u35 35),(R Z2213 u35 35)⟩,⟨Z3107,Z6458,Z3107,Z3107⟩⟩,⟨⟨Z589,(R Z4568 u106 106),Z589,Z589⟩,⟨Z1458,Z5382,Z1458,Z1458⟩,⟨(R Z2345 u110 110),Z5805,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3417,Z6717,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3696,(R Z7136 u28 28),(R u65 Z33 65)⟩,⟨Z884,Z4826,Z884,Z884⟩,⟨(R u99 (R Z1813 u67 67) 99),Z5492,(R u99 (R Z1813 u67 67) 99),(R u99 (R Z1813 u67 67) 99)⟩,⟨(R Z2612 u116 116),(R Z6064 u28 28),(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4011 u106 106),(R Z7651 u28 28),(R u7 Z306 7)⟩,⟨Z1082,Z5210,Z1082,Z1082⟩,⟨(R u7 Z1997 7),Z5590,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R u56 (R Z2902 u54 54) 56) u64 64),Z6300,(R (R u56 (R Z2902 u54 54) 56) u64 64),(R (R u56 (R Z2902 u54 54) 56) u64 64)⟩⟩,⟨⟨(R Z490 u106 106),(R Z4373 u93 93),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1339,Z5314,Z1339,Z1339⟩,⟨Z2245,(R Z5692 u127 127),Z2245,Z2245⟩,⟨(R u126 Z3206 126),(R Z6512 u88 88),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u78 Z632 78),(R Z4648 u127 127),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1556,Z5401,Z1556,Z1556⟩,⟨Z2423,(R Z5831 u127 127),Z2423,Z2423⟩,⟨Z3470,(R Z6818 u88 88),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3756,(R Z7252 u28 28),(R u65 Z65 65)⟩,⟨(R u84 Z906 84),Z4847,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u99 Z1845 99),(R Z5514 u93 93),(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R u56 (R u52 Z2678 52) 56),Z6122,(R u56 (R u52 Z2678 52) 56),(R u56 (R u52 Z2678 52) 56)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4197 u93 93),(R Z7740 u28 28),(R u7 Z336 7)⟩,⟨(R u7 Z1135 7),(R Z5233 u93 93),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u102 Z2058 102),Z5619,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u121 Z2957 121),Z6354,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R (R Z541 u67 67) u79 79),(R (R Z4420 u93 93) u127 127),(R (R Z541 u67 67) u79 79),(R (R Z541 u67 67) u79 79)⟩,⟨Z1377,(R Z5334 u93 93),Z1377,Z1377⟩,⟨Z2261,(R Z5759 u106 106),Z2261,Z2261⟩,⟨Z3321,(R Z6560 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u7 Z707 7),(R Z4707 u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1614,(R Z5423 u93 93),Z1614,Z1614⟩,⟨(R u46 Z2458 46),(R Z5856 u127 127),(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3522,Z6860,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3829,(R Z7449 u28 28),(R Z166 u20 20)⟩,⟨Z958,Z4877,Z958,Z958⟩,⟨(R Z1894 u38 38),(R (R Z5545 u93 93) u106 106),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2766,Z6172,Z2766,Z2766⟩⟩,⟨⟨(R Z386 u88 88),(R Z4259 u93 93),Z7790,(R Z386 u88 88)⟩,⟨(R u56 Z1186 56),Z5254,(R u56 Z1186 56),(R u56 Z1186 56)⟩,⟨(R u121 Z2125 121),Z5638,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3029 57),(R Z6408 u88 88),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R Z572 u28 28),(R Z4468 u127 127),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1426,Z5354,Z1426,Z1426⟩,⟨(R Z2292 u106 106),(R (R Z5778 u106 106) u127 127),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3359,Z6628,Z3359,Z3359⟩⟩,⟨⟨(R Z782 u14 14),Z4779,(R Z782 u14 14),(R Z782 u14 14)⟩,⟨(R u1 Z1666 1),(R Z5442 u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2501 u110 110),Z5974,(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨Z3569,Z6897,Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3620,Z7044,(R u1 Z16 1)⟩,⟨(R u65 Z845 65),Z4811,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u102 Z1751 102),Z5476,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u121 Z2551 121),Z6030,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R (R Z269 u14 14) u38 38),Z3884,(R Z7592 u28 28),(R (R Z269 u14 14) u38 38)⟩,⟨Z1050,Z5196,Z1050,Z1050⟩,⟨(R u102 Z1969 102),(R Z5572 u93 93),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2863,Z6248,Z2863,Z2863⟩⟩,⟨⟨Z450,Z4336,Z450,Z450⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5292,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2222,Z5675,Z2222,Z2222⟩,⟨Z3120,Z6474,Z3120,Z3120⟩⟩,⟨⟨Z593,(R Z4584 u106 106),Z593,Z593⟩,⟨(R (R Z1470 u30 30) u61 61),Z5386,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u62 (R u46 Z2360 46) 62),Z5812,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3425,(R Z6738 u28 28),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3713,Z7144,(R u1 Z37 1)⟩,⟨(R Z888 u20 20),Z4832,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u99 (R Z1817 u67 67) 99),Z5497,(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,⟨(R u99 Z2651 99),Z6082,(R u99 Z2651 99),(R u99 Z2651 99)⟩⟩,⟨⟨(R u7 Z315 7),Z4028,Z7659,(R u7 Z315 7)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5215,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u71 Z2013 71),Z5594,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2945 57),(R Z6310 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z503,(R Z4391 u93 93),Z503,Z503⟩,⟨Z1358,Z5319,Z1358,Z1358⟩,⟨Z2249,(R Z5697 u127 127),Z2249,Z2249⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z6520 u88 88),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u78 Z681 78),Z4655,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1562,Z5406,Z1562,Z1562⟩,⟨Z2428,Z5838,Z2428,Z2428⟩,⟨Z3488,(R Z6839 u28 28),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3776,Z7264,(R u65 Z69 65)⟩,⟨Z915,(R Z4862 u106 106),Z915,Z915⟩,⟨(R u99 Z1851 99),(R Z5519 u93 93),(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨Z2735,(R Z6130 u28 28),Z2735,Z2735⟩⟩,⟨⟨(R u7 Z340 7),Z4221,(R Z7747 u28 28),(R u7 Z340 7)⟩,⟨(R u7 Z1143 7),Z5238,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u102 Z2071 102),(R Z5624 u127 127),(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u121 Z2961 121),(R Z6364 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z546,Z4436,Z546,Z546⟩,⟨Z1386,(R (R Z5339 u93 93) u127 127),Z1386,Z1386⟩,⟨Z2274,(R Z5763 u106 106),Z2274,Z2274⟩,⟨Z3325,Z6572,Z3325,Z3325⟩⟩,⟨⟨(R u7 Z716 7),(R Z4720 u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5427 u93 93),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u46 Z2467 46),Z5864,(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3530,Z6884,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3837,Z7503,(R u84 Z184 84)⟩,⟨(R u84 Z1004 84),(R Z4882 u127 127),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u102 Z1900 102),(R (R (R Z5550 u93 93) u106 106) u127 127),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2771,Z6188,Z2771,Z2771⟩⟩,⟨⟨(R u1 Z396 1),(R Z4275 u106 106),Z7803,(R u1 Z396 1)⟩,⟨(R u56 Z1198 56),(R Z5269 u106 106),(R u56 Z1198 56),(R u56 Z1198 56)⟩,⟨Z2140,Z5643,Z2140,Z2140⟩,⟨(R u57 Z3033 57),Z6418,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z576,Z4479,Z576,Z576⟩,⟨Z1430,Z5358,Z1430,Z1430⟩,⟨(R u46 Z2296 46),(R Z5784 u106 106),(R u46 Z2296 46),(R u46 Z2296 46)⟩,⟨Z3376,Z6664,Z3376,Z3376⟩⟩,⟨⟨(R u78 Z797 78),(R Z4789 u106 106),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u65 Z1694 65),Z5447,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2506 u110 110),Z5984,(R Z2506 u110 110),(R Z2506 u110 110)⟩,⟨Z3575,Z6905,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3641,Z7083,(R u65 Z21 65)⟩,⟨(R u65 Z853 65),(R (R Z4816 u93 93) u106 106),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u99 Z1792 99),Z5482,(R u99 Z1792 99),(R u99 Z1792 99)⟩,⟨(R u52 Z2576 52),Z6046,(R u52 Z2576 52),(R u52 Z2576 52)⟩⟩,⟨⟨(R u102 (R u78 Z288 78) 102),Z3983,Z7601,(R u102 (R u78 Z288 78) 102)⟩,⟨(R Z1070 u93 93),Z5201,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R (R u102 Z1975 102) u110 110),(R Z5577 u93 93),(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R Z2874 u120 120),Z6260,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R Z462 u14 14),Z4355,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1316,(R Z5297 u127 127),Z1316,Z1316⟩,⟨(R u99 Z2230 99),Z5681,(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6484,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z597,Z4603,Z597,Z597⟩,⟨(R u126 Z1539 126),Z5391,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2404,Z5819,Z2404,Z2404⟩,⟨Z3439,(R Z6769 u28 28),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3719,(R Z7204 u88 88),(R u1 Z41 1)⟩,⟨(R u84 Z894 84),(R Z4837 u127 127),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1831,(R Z5502 u127 127),Z1831,Z1831⟩,⟨(R u99 Z2659 99),Z6100,(R u99 Z2659 99),(R u99 Z2659 99)⟩⟩,⟨⟨(R u71 Z321 71),Z4036,(R (R Z7696 u28 28) u88 88),(R u71 Z321 71)⟩,⟨(R Z1123 u88 88),(R Z5221 u127 127),(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨(R u99 (R u71 Z2021 71) 99),(R Z5609 u106 106),(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨(R u121 Z2949 121),Z6320,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z517,(R Z4403 u93 93),Z517,Z517⟩,⟨(R Z1365 u28 28),Z5323,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2253,Z5703,Z2253,Z2253⟩,⟨(R u126 Z3302 126),(R Z6532 u88 88),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u78 Z689 78),Z4685,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1574,(R Z5411 u127 127),Z1574,Z1574⟩,⟨(R Z2449 u79 79),Z5843,(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3500,(R Z6845 u28 28),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3803,(R Z7357 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z940 u20 20),(R (R Z4867 u106 106) u127 127),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1859,(R Z5525 u93 93),Z1859,Z1859⟩,⟨(R (R Z2743 u54 54) u61 61),Z6138,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z344 7),Z4235,(R Z7762 u28 28),(R u7 Z344 7)⟩,⟨(R u7 Z1149 7),Z5245,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2086 57),Z5628,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6380,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z551,Z4448,Z551,Z551⟩,⟨Z1391,Z5344,Z1391,Z1391⟩,⟨Z2278,(R Z5768 u106 106),Z2278,Z2278⟩,⟨Z3337,Z6586,Z3337,Z3337⟩⟩,⟨⟨(R u7 Z723 7),(R Z4770 u93 93),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1651,(R Z5433 u106 106),Z1651,Z1651⟩,⟨Z2487,Z5956,Z2487,Z2487⟩,⟨Z3546,Z6888,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3859,(R Z7522 u28 28),(R Z189 u67 67)⟩,⟨(R (R (R u84 Z1019 84) u88 88) u116 116),Z4889,(R (R (R u84 Z1019 84) u88 88) u116 116),(R (R (R u84 Z1019 84) u88 88) u116 116)⟩,⟨Z1911,(R Z5557 u93 93),Z1911,Z1911⟩,⟨(R u126 (R u102 Z2815 102) 126),(R Z6196 u28 28),(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩⟩,⟨⟨(R u65 Z415 65),Z4295,Z7850,(R u65 Z415 65)⟩,⟨(R u57 Z1239 57),(R Z5273 u106 106),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u46 Z2149 46),(R Z5649 u127 127),(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R u121 Z3048 121),Z6434,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z580,Z4495,Z580,Z580⟩,⟨(R u84 Z1434 84),(R Z5373 u106 106),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u46 Z2304 46),Z5791,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3385,Z6680,Z3385,Z3385⟩⟩,⟨⟨Z802,Z4794,Z802,Z802⟩,⟨(R u99 (R u65 Z1701 65) 99),Z5452,(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R u57 Z2518 57),(R Z5992 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3593,(R Z6961 u28 28),Z3593,Z3593⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3613,(R Z6992 u28 28),(R u1 Z5 1)⟩,⟨(R u1 Z814 1),Z4801,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1734 u38 38),(R Z5467 u106 106),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u121 Z2538 121),Z6010,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3866,Z7538,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1025,Z4896,Z1025,Z1025⟩,⟨(R u102 Z1954 102),(R Z5564 u93 93),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u56 Z2827 56),Z6218,(R u56 Z2827 56),(R u56 Z2827 56)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4311 u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1265 121),Z5283,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2196,(R Z5667 u106 106),Z2196,Z2196⟩,⟨Z3071,(R Z6452 u88 88),Z3071,Z3071⟩⟩,⟨⟨Z586,(R Z4564 u106 106),Z586,Z586⟩,⟨Z1439,(R Z5378 u106 106),Z1439,Z1439⟩,⟨Z2339,Z5800,Z2339,Z2339⟩,⟨Z3412,Z6700,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3670,(R Z7128 u28 28),(R u65 Z30 65)⟩,⟨Z873,(R Z4822 u93 93),Z873,Z873⟩,⟨(R u99 Z1799 99),Z5488,(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨(R Z2608 u116 116),(R Z6058 u88 88),(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨(R u102 (R u78 Z293 78) 102),Z4000,(R Z7643 u28 28),(R u102 (R u78 Z293 78) 102)⟩,⟨Z1076,(R Z5207 u127 127),Z1076,Z1076⟩,⟨(R u7 Z1987 7),(R (R Z5586 u93 93) u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u56 (R u52 Z2885 52) 56),Z6284,(R u56 (R u52 Z2885 52) 56),(R u56 (R u52 Z2885 52) 56)⟩⟩,⟨⟨(R u78 Z478 78),(R Z4369 u93 93),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1328,(R Z5309 u127 127),Z1328,Z1328⟩,⟨Z2242,Z5688,Z2242,Z2242⟩,⟨(R u126 Z3201 126),(R Z6500 u88 88),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R Z621 u14 14),Z4632,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u126 (R u78 Z1546 78) 126),Z5397,(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨Z2417,(R Z5827 u127 127),Z2417,Z2417⟩,⟨Z3447,Z6794,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3753,(R Z7239 u88 88),(R u65 Z62 65)⟩,⟨(R u84 Z903 84),Z4843,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1836,(R (R Z5511 u93 93) u106 106),Z1836,Z1836⟩,⟨(R u56 (R u52 Z2671 52) 56),Z6114,(R u56 (R u52 Z2671 52) 56),(R u56 (R u52 Z2671 52) 56)⟩⟩,⟨⟨(R (R u71 (R Z333 u67 67) 71) u79 79),Z4191,(R Z7736 u28 28),(R (R u71 (R Z333 u67 67) 71) u79 79)⟩,⟨(R Z1128 u88 88),(R Z5228 u93 93),(R Z1128 u88 88),(R Z1128 u88 88)⟩,⟨(R u56 Z2047 56),(R Z5615 u106 106),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u121 Z2954 121),Z6336,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z529,(R Z4415 u93 93),Z529,Z529⟩,⟨Z1373,(R (R Z5330 u93 93) u106 106),Z1373,Z1373⟩,⟨Z2258,(R Z5755 u106 106),Z2258,Z2258⟩,⟨Z3318,(R Z6550 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),Z4695,(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨(R (R Z1604 u79 79) u127 127),(R Z5419 u93 93),(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨Z2454,(R Z5852 u127 127),Z2454,Z2454⟩,⟨Z3517,Z6857,Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z163,Z3824,(R Z7413 u28 28),Z163⟩,⟨(R u84 Z948 84),Z4872,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1885,(R (R Z5542 u93 93) u106 106),Z1885,Z1885⟩,⟨Z2758,Z6160,Z2758,Z2758⟩⟩,⟨⟨(R u71 Z365 71),(R Z4249 u127 127),Z7775,(R u71 Z365 71)⟩,⟨(R u71 Z1174 71),Z5251,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2105,Z5634,Z2105,Z2105⟩,⟨(R u57 Z3020 57),Z6400,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z561,Z4461,Z561,Z561⟩,⟨Z1423,Z5350,Z1423,Z1423⟩,⟨(R Z2289 u106 106),(R Z5774 u106 106),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3353,Z6614,Z3353,Z3353⟩⟩,⟨⟨Z777,Z4776,Z777,Z777⟩,⟨(R Z1657 u88 88),Z5438,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2498,Z5968,Z2498,Z2498⟩,⟨Z3564,Z6893,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3617,Z7003,(R u1 Z12 1)⟩,⟨(R u1 Z827 1),Z4807,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1741,(R (R Z5472 u106 106) u127 127),Z1741,Z1741⟩,⟨(R u121 Z2547 121),Z6020,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3881,(R Z7588 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1046,(R Z4903 u127 127),Z1046,Z1046⟩,⟨(R u102 Z1962 102),(R Z5568 u93 93),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨Z2836,Z6236,Z2836,Z2836⟩⟩,⟨⟨Z436,Z4324,Z436,Z436⟩,⟨(R u121 Z1277 121),Z5288,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2215 u35 35),Z5672,(R Z2215 u35 35),(R Z2215 u35 35)⟩,⟨Z3116,Z6460,Z3116,Z3116⟩⟩,⟨⟨Z590,(R Z4571 u106 106),Z590,Z590⟩,⟨Z1461,Z5383,Z1461,Z1461⟩,⟨(R Z2346 u110 110),(R Z5806 u127 127),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3420,Z6719,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3701,Z7137,(R (R u65 Z34 65) u67 67)⟩,⟨(R Z885 u20 20),(R Z4828 u106 106),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u99 (R Z1814 u67 67) 99),(R Z5493 u127 127),(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨Z2613,Z6068,Z2613,Z2613⟩⟩,⟨⟨(R u7 Z308 7),(R Z4012 u106 106),Z7652,(R u7 Z308 7)⟩,⟨Z1088,(R Z5212 u106 106),Z1088,Z1088⟩,⟨(R u71 Z2007 71),Z5591,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2939 57),Z6304,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z493,(R Z4375 u93 93),Z493,Z493⟩,⟨Z1340,Z5315,Z1340,Z1340⟩,⟨Z2246,Z5693,Z2246,Z2246⟩,⟨(R u126 Z3208 126),(R Z6514 u88 88),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R (R Z651 u79 79) u93 93),Z4649,(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨Z1557,(R Z5402 u127 127),Z1557,Z1557⟩,⟨Z2425,Z5833,Z2425,Z2425⟩,⟨Z3471,Z6820,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3763,(R Z7253 u28 28),(R u65 Z66 65)⟩,⟨Z908,(R Z4848 u127 127),Z908,Z908⟩,⟨(R u99 Z1846 99),(R Z5515 u93 93),(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨(R u56 (R u52 Z2683 52) 56),Z6124,(R u56 (R u52 Z2683 52) 56),(R u56 (R u52 Z2683 52) 56)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4199 u93 93),(R Z7742 u28 28),(R u7 Z337 7)⟩,⟨(R u7 Z1137 7),(R (R Z5234 u93 93) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2061,Z5620,Z2061,Z2061⟩,⟨(R u121 Z2958 121),Z6356,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R Z543 u67 67),Z4424,(R Z543 u67 67),(R Z543 u67 67)⟩,⟨Z1378,(R Z5335 u93 93),Z1378,Z1378⟩,⟨Z2262,(R (R Z5760 u106 106) u127 127),Z2262,Z2262⟩,⟨Z3322,(R Z6566 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R u7 Z710 7),Z4715,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5424 u93 93),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2459,Z5858,Z2459,Z2459⟩,⟨Z3524,Z6869,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3830,Z7456,(R u84 Z181 84)⟩,⟨(R Z969 u67 67),Z4878,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R Z1895 u38 38),(R (R Z5546 u93 93) u106 106),(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨Z2767,Z6176,Z2767,Z2767⟩⟩,⟨⟨Z387,(R Z4260 u93 93),Z7791,Z387⟩,⟨(R u56 Z1191 56),Z5256,(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u121 Z2126 121),Z5639,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3030 57),(R Z6410 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z573,(R Z4473 u106 106),Z573,Z573⟩,⟨Z1427,Z5355,Z1427,Z1427⟩,⟨Z2293,(R Z5779 u106 106),Z2293,Z2293⟩,⟨Z3372,Z6656,Z3372,Z3372⟩⟩,⟨⟨Z783,Z4782,Z783,Z783⟩,⟨(R u1 Z1677 1),(R Z5444 u106 106),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R Z2502 u110 110),Z5976,(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨Z3570,Z6898,Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3633,Z7048,(R u1 Z17 1)⟩,⟨(R u65 Z847 65),(R Z4812 u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1754,Z5479,Z1754,Z1754⟩,⟨Z2556,Z6032,Z2556,Z2556⟩⟩,⟨⟨(R Z270 u38 38),Z3885,(R Z7593 u28 28),(R Z270 u38 38)⟩,⟨Z1053,(R Z5198 u106 106),Z1053,Z1053⟩,⟨(R (R u102 Z1971 102) u110 110),(R Z5573 u93 93),(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,⟨Z2864,(R Z6250 u88 88),Z2864,Z2864⟩⟩,⟨⟨Z456,Z4344,Z456,Z456⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5293,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u99 Z2223 99),Z5676,(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨(R Z3121 u116 116),Z6476,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨Z594,Z4596,Z594,Z594⟩,⟨(R (R Z1471 u30 30) u61 61),Z5388,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u46 (R (R Z2370 u14 14) u38 38) 46),(R Z5816 u127 127),(R u46 (R (R Z2370 u14 14) u38 38) 46),(R u46 (R (R Z2370 u14 14) u38 38) 46)⟩,⟨Z3427,Z6739,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3715,(R Z7191 u88 88),(R u1 Z38 1)⟩,⟨(R Z890 u20 20),Z4833,(R Z890 u20 20),(R Z890 u20 20)⟩,⟨Z1818,(R Z5498 u127 127),Z1818,Z1818⟩,⟨(R u99 Z2655 99),Z6084,(R u99 Z2655 99),(R u99 Z2655 99)⟩⟩,⟨⟨(R u7 Z316 7),Z4031,Z7677,(R u7 Z316 7)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5216,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u99 (R u71 Z2016 71) 99),Z5596,(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R u57 Z2946 57),(R Z6312 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z512,(R Z4396 u93 93),Z512,Z512⟩,⟨Z1361,Z5320,Z1361,Z1361⟩,⟨Z2250,Z5698,Z2250,Z2250⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z6522 u88 88),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u78 Z683 78),Z4668,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1563,(R Z5407 u127 127),Z1563,Z1563⟩,⟨Z2429,Z5839,Z2429,Z2429⟩,⟨Z3489,(R Z6842 u28 28),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3780,Z7289,(R u65 Z70 65)⟩,⟨Z917,(R Z4863 u106 106),Z917,Z917⟩,⟨(R u99 Z1853 99),(R (R Z5520 u93 93) u127 127),(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨Z2738,(R Z6132 u28 28),Z2738,Z2738⟩⟩,⟨⟨(R u7 Z341 7),Z4224,(R Z7754 u28 28),(R u7 Z341 7)⟩,⟨(R u7 Z1145 7),Z5240,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2074,Z5625,Z2074,Z2074⟩,⟨(R u121 Z2962 121),Z6366,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z547,Z4437,Z547,Z547⟩,⟨Z1388,Z5340,Z1388,Z1388⟩,⟨Z2275,(R Z5764 u106 106),Z2275,Z2275⟩,⟨Z3326,Z6580,Z3326,Z3326⟩⟩,⟨⟨(R u7 Z719 7),(R Z4731 u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1635,(R Z5429 u93 93),Z1635,Z1635⟩,⟨Z2472,(R Z5865 u127 127),Z2472,Z2472⟩,⟨Z3531,Z6885,Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z185,Z3841,Z7508,Z185⟩,⟨(R u84 Z1010 84),Z4883,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u102 Z1902 102),(R Z5552 u93 93),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u126 Z2803 126),(R Z6190 u88 88),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u1 Z398 1),Z4283,Z7808,(R u1 Z398 1)⟩,⟨(R u56 Z1202 56),(R Z5270 u106 106),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R u46 Z2141 46),Z5645,(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨(R u57 Z3034 57),Z6428,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z577,Z4480,Z577,Z577⟩,⟨(R u84 Z1431 84),Z5359,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u46 Z2299 46),(R (R Z5785 u106 106) u127 127),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3378,Z6672,Z3378,Z3378⟩⟩,⟨⟨(R u78 Z798 78),Z4791,(R u78 Z798 78),(R u78 Z798 78)⟩,⟨(R u65 Z1695 65),Z5448,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2507,(R Z5986 u88 88),Z2507,Z2507⟩,⟨Z3579,(R Z6906 u88 88),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3661,(R Z7084 u88 88),(R u65 Z22 65)⟩,⟨(R u65 Z854 65),(R Z4817 u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u99 Z1793 99),Z5483,(R u99 Z1793 99),(R u99 Z1793 99)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6048,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u102 Z289 102),Z3984,(R (R Z7633 u28 28) u88 88),(R u102 Z289 102)⟩,⟨Z1072,Z5202,Z1072,Z1072⟩,⟨(R (R u102 Z1976 102) u110 110),(R Z5579 u93 93),(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,⟨(R (R Z2875 u120 120) u127 127),Z6264,(R (R Z2875 u120 120) u127 127),(R (R Z2875 u120 120) u127 127)⟩⟩,⟨⟨(R u78 Z467 78),Z4356,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1317,Z5301,Z1317,Z1317⟩,⟨(R u99 Z2232 99),Z5682,(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨(R u126 Z3195 126),Z6492,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z598,(R Z4620 u127 127),Z598,Z598⟩,⟨(R u126 Z1541 126),Z5392,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2407,Z5821,Z2407,Z2407⟩,⟨Z3441,Z6771,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3722,(R Z7217 u28 28),(R u1 Z42 1)⟩,⟨Z897,(R Z4839 u106 106),Z897,Z897⟩,⟨(R u52 Z1832 52),Z5504,(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨(R Z2661 u116 116),Z6104,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u71 Z322 71),Z4041,(R Z7701 u88 88),(R u71 Z322 71)⟩,⟨(R Z1124 u88 88),(R Z5222 u93 93),(R Z1124 u88 88),(R Z1124 u88 88)⟩,⟨(R u99 (R u71 Z2022 71) 99),(R Z5610 u106 106),(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R u121 Z2950 121),Z6328,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z518,(R Z4405 u93 93),Z518,Z518⟩,⟨Z1368,Z5325,Z1368,Z1368⟩,⟨Z2254,(R Z5704 u127 127),Z2254,Z2254⟩,⟨(R u126 Z3303 126),(R Z6534 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u78 Z692 78),Z4687,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1584,Z5413,Z1584,Z1584⟩,⟨(R (R Z2450 u79 79) u127 127),Z5845,(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,⟨Z3501,(R Z6847 u28 28),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3805,(R Z7358 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z942 u20 20),Z4868,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1862,(R Z5526 u93 93),Z1862,Z1862⟩,⟨(R (R Z2744 u54 54) u61 61),Z6148,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z360,Z4240,(R Z7763 u28 28),Z360⟩,⟨(R u71 Z1167 71),(R Z5246 u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2089 57),Z5630,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6382,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z553,Z4451,Z553,Z553⟩,⟨Z1392,Z5345,Z1392,Z1392⟩,⟨Z2285,(R Z5769 u106 106),Z2285,Z2285⟩,⟨Z3339,Z6588,Z3339,Z3339⟩⟩,⟨⟨(R u7 Z725 7),Z4771,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1653 u88 88),Z5434,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2488,Z5958,Z2488,Z2488⟩,⟨Z3547,Z6889,Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z194,Z3860,(R Z7527 u28 28),Z194⟩,⟨(R (R u84 Z1020 84) u116 116),Z4890,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1914,(R (R Z5558 u93 93) u127 127),Z1914,Z1914⟩,⟨(R u126 Z2816 126),Z6200,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u65 Z418 65),Z4299,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 Z1242 57),(R Z5275 u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2151,(R Z5652 u127 127),Z2151,Z2151⟩,⟨(R u121 Z3058 121),Z6436,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z581,(R Z4553 u106 106),Z581,Z581⟩,⟨(R u84 Z1435 84),(R Z5374 u106 106),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2310,Z5794,Z2310,Z2310⟩,⟨Z3386,Z6686,Z3386,Z3386⟩⟩,⟨⟨Z803,Z4795,Z803,Z803⟩,⟨(R u65 Z1703 65),(R Z5453 u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2524 57),Z5994,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3594,Z6973,Z3594,Z3594⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3614,(R Z6996 u28 28),(R u1 Z6 1)⟩,⟨(R u1 Z817 1),(R Z4803 u106 106),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1735 u38 38),(R Z5468 u106 106),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u121 Z2541 121),Z6012,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3868,(R Z7568 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1032,(R Z4897 u127 127),Z1032,Z1032⟩,⟨(R u102 Z1956 102),(R (R Z5565 u93 93) u127 127),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u56 Z2828 56),Z6220,(R u56 Z2828 56),(R u56 Z2828 56)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4315 u93 93),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1270 121),(R Z5284 u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2210 u35 35),(R Z5668 u106 106),(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨(R u52 Z3079 52),(R Z6454 u28 28),(R u52 Z3079 52),(R u52 Z3079 52)⟩⟩,⟨⟨Z587,(R Z4565 u106 106),Z587,Z587⟩,⟨(R u84 Z1440 84),(R Z5380 u106 106),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R Z2342 u110 110),Z5802,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3413,Z6708,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3689,(R Z7132 u28 28),(R u65 Z31 65)⟩,⟨Z881,(R Z4824 u93 93),Z881,Z881⟩,⟨(R u99 Z1805 99),Z5489,(R u99 Z1805 99),(R u99 Z1805 99)⟩,⟨(R Z2610 u116 116),(R Z6060 u88 88),(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨(R u7 Z304 7),Z4001,(R Z7647 u28 28),(R u7 Z304 7)⟩,⟨Z1077,(R Z5208 u93 93),Z1077,Z1077⟩,⟨(R u7 Z1992 7),(R Z5588 u106 106),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u56 Z2888 56),Z6292,(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨Z480,(R Z4371 u93 93),Z480,Z480⟩,⟨Z1336,(R Z5312 u127 127),Z1336,Z1336⟩,⟨Z2243,Z5689,Z2243,Z2243⟩,⟨(R u126 Z3203 126),(R Z6502 u88 88),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R Z623 u14 14),Z4643,(R Z623 u14 14),(R Z623 u14 14)⟩,⟨Z1553,Z5398,Z1553,Z1553⟩,⟨Z2418,Z5828,Z2418,Z2418⟩,⟨Z3449,(R Z6795 u88 88),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3754,(R Z7244 u88 88),(R u65 Z63 65)⟩,⟨(R u84 Z904 84),Z4844,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u52 Z1837 52),(R Z5512 u93 93),(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R u56 (R u52 Z2672 52) 56),Z6116,(R u56 (R u52 Z2672 52) 56),(R u56 (R u52 Z2672 52) 56)⟩⟩,⟨⟨Z334,Z4192,(R Z7737 u28 28),Z334⟩,⟨Z1129,(R Z5229 u93 93),Z1129,Z1129⟩,⟨(R Z2052 u38 38),(R (R Z5616 u106 106) u127 127),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u121 Z2955 121),Z6340,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z535,(R Z4416 u93 93),Z535,Z535⟩,⟨Z1375,(R Z5332 u93 93),Z1375,Z1375⟩,⟨Z2259,(R Z5756 u106 106),Z2259,Z2259⟩,⟨Z3319,(R Z6552 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z4703,(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R Z5421 u93 93) u106 106),(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127)⟩,⟨(R u46 Z2455 46),Z5853,(R u46 Z2455 46),(R u46 Z2455 46)⟩,⟨Z3519,Z6858,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3826,(R Z7435 u88 88),(R Z164 u20 20)⟩,⟨(R u84 Z950 84),Z4874,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1888,(R (R Z5543 u93 93) u106 106),Z1888,Z1888⟩,⟨Z2761,Z6166,Z2761,Z2761⟩⟩,⟨⟨(R u71 Z367 71),(R Z4252 u127 127),Z7786,(R u71 Z367 71)⟩,⟨(R u71 Z1175 71),Z5252,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2121 121),Z5636,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3021 57),Z6404,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z564,Z4463,Z564,Z564⟩,⟨Z1424,(R Z5351 u127 127),Z1424,Z1424⟩,⟨(R Z2290 u106 106),(R Z5775 u106 106),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3355,Z6620,Z3355,Z3355⟩⟩,⟨⟨(R Z779 u14 14),Z4777,(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R Z1658 u88 88),Z5439,(R Z1658 u88 88),(R Z1658 u88 88)⟩,⟨Z2499,Z5970,Z2499,Z2499⟩,⟨Z3566,Z6895,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3618,(R Z7042 u88 88),(R u1 Z13 1)⟩,⟨(R u65 Z840 65),Z4808,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u102 Z1744 102),Z5474,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u121 Z2548 121),Z6026,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z247,Z3882,(R Z7589 u28 28),Z247⟩,⟨Z1047,Z5193,Z1047,Z1047⟩,⟨(R u102 Z1963 102),(R Z5570 u93 93),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨Z2839,Z6240,Z2839,Z2839⟩⟩,⟨⟨Z440,(R Z4331 u106 106),Z440,Z440⟩,⟨(R Z1282 u93 93),Z5290,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u99 Z2217 99),Z5673,(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨(R Z3118 u116 116),Z6462,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨Z591,(R Z4575 u106 106),Z591,Z591⟩,⟨Z1464,Z5384,Z1464,Z1464⟩,⟨(R u62 (R u46 Z2351 46) 62),Z5809,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3422,(R Z6720 u88 88),Z3422,Z3422⟩⟩⟩,⟨⟨⟨Z35,Z3708,Z7140,Z35⟩,⟨(R Z886 u20 20),Z4829,(R Z886 u20 20),(R Z886 u20 20)⟩,⟨(R u99 (R Z1815 u67 67) 99),Z5494,(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,⟨(R u52 Z2617 52),Z6072,(R u52 Z2617 52),(R u52 Z2617 52)⟩⟩,⟨⟨(R u7 Z311 7),Z4020,Z7655,(R u7 Z311 7)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5213,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u99 (R u71 Z2010 71) 99),Z5592,(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,⟨(R u57 Z2940 57),(R Z6306 u88 88),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z496,(R (R Z4383 u93 93) u106 106),Z496,Z496⟩,⟨Z1341,(R Z5317 u106 106),Z1341,Z1341⟩,⟨Z2247,Z5694,Z2247,Z2247⟩,⟨(R u126 (R Z3210 u110 110) 126),(R Z6516 u88 88),(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨(R u78 Z679 78),Z4651,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1559,Z5403,Z1559,Z1559⟩,⟨Z2426,(R Z5834 u127 127),Z2426,Z2426⟩,⟨Z3472,(R Z6830 u88 88),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3767,Z7260,(R u65 Z67 65)⟩,⟨Z909,(R Z4859 u106 106),Z909,Z909⟩,⟨(R u99 Z1848 99),(R Z5516 u93 93),(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨Z2719,(R Z6126 u88 88),Z2719,Z2719⟩⟩,⟨⟨(R u7 Z338 7),Z4205,(R Z7743 u28 28),(R u7 Z338 7)⟩,⟨(R u7 Z1139 7),Z5235,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u102 Z2067 102),Z5621,(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R u121 Z2959 121),(R Z6358 u88 88),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R (R Z544 u67 67) u79 79),(R Z4431 u106 106),(R (R Z544 u67 67) u79 79),(R (R Z544 u67 67) u79 79)⟩,⟨Z1379,(R Z5336 u93 93),Z1379,Z1379⟩,⟨Z2264,(R Z5761 u106 106),Z2264,Z2264⟩,⟨Z3323,(R Z6568 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R u7 Z713 7),Z4716,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5425 u93 93),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2461,(R Z5859 u127 127),Z2461,Z2461⟩,⟨Z3527,Z6874,Z3527,Z3527⟩⟩⟩,⟨⟨⟨Z182,Z3833,Z7460,Z182⟩,⟨(R u84 Z998 84),Z4879,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1897,(R (R Z5547 u93 93) u106 106),Z1897,Z1897⟩,⟨Z2769,Z6180,Z2769,Z2769⟩⟩,⟨⟨(R u1 Z389 1),Z4263,Z7793,(R u1 Z389 1)⟩,⟨Z1196,(R Z5257 u127 127),Z1196,Z1196⟩,⟨(R u121 Z2128 121),Z5641,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3031 57),(R Z6412 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z574,(R Z4476 u106 106),Z574,Z574⟩,⟨(R u84 Z1428 84),Z5356,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R Z2294 u106 106),(R Z5781 u106 106),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z3373,Z6658,Z3373,Z3373⟩⟩,⟨⟨(R u78 Z795 78),(R Z4783 u127 127),(R u78 Z795 78),(R u78 Z795 78)⟩,⟨(R u99 (R u65 Z1689 65) 99),Z5445,(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨(R Z2503 u110 110),Z5978,(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨Z3572,Z6900,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3635,(R Z7071 u88 88),(R u1 Z18 1)⟩,⟨(R u65 Z849 65),(R Z4813 u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u102 Z1757 102),(R Z5480 u127 127),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2560,Z6036,Z2560,Z2560⟩⟩,⟨⟨(R (R Z272 u14 14) u38 38),Z3886,(R Z7594 u28 28),(R (R Z272 u14 14) u38 38)⟩,⟨Z1056,Z5199,Z1056,Z1056⟩,⟨(R (R u102 Z1972 102) u110 110),(R Z5575 u93 93),(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨(R (R Z2872 u120 120) u127 127),(R Z6252 u88 88),(R (R Z2872 u120 120) u127 127),(R (R Z2872 u120 120) u127 127)⟩⟩,⟨⟨Z460,Z4347,Z460,Z460⟩,⟨(R (R Z1312 u28 28) u58 58),Z5294,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u99 Z2224 99),Z5678,(R u99 Z2224 99),(R u99 Z2224 99)⟩,⟨(R Z3123 u116 116),Z6478,(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨Z595,Z4599,Z595,Z595⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5389 u127 127),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2401,Z5817,Z2401,Z2401⟩,⟨Z3428,(R Z6753 u88 88),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3716,Z7194,(R u1 Z39 1)⟩,⟨(R u84 Z891 84),Z4834,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1829,Z5499,Z1829,Z1829⟩,⟨(R u99 Z2656 99),Z6086,(R u99 Z2656 99),(R u99 Z2656 99)⟩⟩,⟨⟨(R u7 Z317 7),Z4032,(R (R Z7692 u28 28) u88 88),(R u7 Z317 7)⟩,⟨Z1107,Z5218,Z1107,Z1107⟩,⟨(R u71 Z2018 71),(R Z5597 u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2947 57),Z6316,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z514,(R Z4399 u93 93),Z514,Z514⟩,⟨(R Z1363 u28 28),Z5321,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2251,Z5700,Z2251,Z2251⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z6524 u88 88),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u78 Z684 78),(R Z4672 u127 127),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1566,Z5408,Z1566,Z1566⟩,⟨Z2432,Z5841,Z2432,Z2432⟩,⟨Z3491,(R Z6843 u28 28),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3783,(R Z7322 u28 28),(R u65 Z71 65)⟩,⟨Z935,(R Z4864 u106 106),Z935,Z935⟩,⟨Z1855,(R (R Z5522 u93 93) u106 106),Z1855,Z1855⟩,⟨(R (R Z2740 u54 54) u61 61),Z6134,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z342 7),Z4231,(R Z7759 u28 28),(R u7 Z342 7)⟩,⟨(R u7 Z1146 7),Z5241,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2081 u120 120),Z5626,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u121 Z2963 121),Z6368,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z548,Z4444,Z548,Z548⟩,⟨Z1389,(R Z5342 u106 106),Z1389,Z1389⟩,⟨Z2276,(R Z5766 u106 106),Z2276,Z2276⟩,⟨Z3333,Z6582,Z3333,Z3333⟩⟩,⟨⟨(R u7 Z720 7),(R Z4732 u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1638,(R (R Z5430 u93 93) u127 127),Z1638,Z1638⟩,⟨Z2485,(R Z5868 u127 127),Z2485,Z2485⟩,⟨Z3534,Z6886,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3854,(R Z7513 u88 88),(R u84 Z186 84)⟩,⟨(R (R u84 Z1017 84) u88 88),Z4884,(R (R u84 Z1017 84) u88 88),(R (R u84 Z1017 84) u88 88)⟩,⟨(R u102 Z1903 102),(R Z5553 u93 93),(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R u126 (R u102 Z2806 102) 126),(R Z6192 u88 88),(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩⟩,⟨⟨(R u1 Z402 1),Z4287,Z7809,(R u1 Z402 1)⟩,⟨(R Z1203 u20 20),(R Z5271 u106 106),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u46 Z2143 46),(R Z5646 u127 127),(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨(R u121 Z3046 121),Z6430,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z578,Z4484,Z578,Z578⟩,⟨Z1432,Z5361,Z1432,Z1432⟩,⟨(R u46 Z2300 46),(R (R Z5788 u106 106) u127 127),(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨Z3382,Z6674,Z3382,Z3382⟩⟩,⟨⟨(R u78 Z799 78),Z4792,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u99 (R u65 Z1698 65) 99),Z5449,(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨(R u57 Z2509 57),(R Z5988 u88 88),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3589,Z6950,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3663,(R Z7097 u28 28),(R u65 Z23 65)⟩,⟨(R u65 Z856 65),(R Z4818 u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u99 Z1794 99),Z5484,(R u99 Z1794 99),(R u99 Z1794 99)⟩,⟨Z2596,Z6052,Z2596,Z2596⟩⟩,⟨⟨(R u78 Z290 78),Z3992,(R Z7634 u88 88),(R u78 Z290 78)⟩,⟨(R Z1073 u93 93),Z5203,(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨Z1977,(R (R Z5580 u93 93) u127 127),Z1977,Z1977⟩,⟨(R (R Z2876 u120 120) u127 127),Z6272,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨Z469,Z4363,Z469,Z469⟩,⟨Z1322,(R Z5302 u127 127),Z1322,Z1322⟩,⟨(R u99 Z2233 99),Z5685,(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨(R u126 Z3197 126),(R (R Z6494 u28 28) u88 88),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z599,Z4624,Z599,Z599⟩,⟨(R u126 (R u78 Z1542 78) 126),Z5393,(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨Z2409,(R Z5822 u127 127),Z2409,Z2409⟩,⟨Z3443,Z6774,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3732,(R Z7227 u88 88),(R u1 Z43 1)⟩,⟨Z899,Z4840,Z899,Z899⟩,⟨Z1833,(R Z5505 u127 127),Z1833,Z1833⟩,⟨(R u56 (R u52 Z2667 52) 56),Z6108,(R u56 (R u52 Z2667 52) 56),(R u56 (R u52 Z2667 52) 56)⟩⟩,⟨⟨(R u71 Z325 71),Z4043,(R Z7723 u88 88),(R u71 Z325 71)⟩,⟨(R Z1125 u88 88),(R Z5223 u93 93),(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨(R u71 Z2023 71),(R Z5611 u106 106),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2951 121),Z6330,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z519,(R Z4407 u93 93),Z519,Z519⟩,⟨Z1369,(R Z5326 u127 127),Z1369,Z1369⟩,⟨Z2255,(R Z5707 u127 127),Z2255,Z2255⟩,⟨(R u126 Z3306 126),(R Z6536 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u78 Z695 78),Z4688,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R (R Z1600 u79 79) u93 93),(R Z5414 u127 127),(R (R Z1600 u79 79) u93 93),(R (R Z1600 u79 79) u93 93)⟩,⟨(R (R Z2451 u79 79) u127 127),(R Z5846 u127 127),(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,⟨Z3503,Z6851,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3806,(R Z7359 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨Z943,Z4869,Z943,Z943⟩,⟨(R Z1870 u116 116),(R Z5527 u93 93),(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨Z2746,Z6150,Z2746,Z2746⟩⟩,⟨⟨(R u71 Z361 71),Z4245,(R Z7765 u28 28),(R u71 Z361 71)⟩,⟨(R u71 Z1169 71),(R Z5248 u106 106),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2095 57),(R Z5631 u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6386,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z555,Z4453,Z555,Z555⟩,⟨Z1393,Z5346,Z1393,Z1393⟩,⟨Z2286,(R Z5770 u106 106),Z2286,Z2286⟩,⟨Z3341,Z6592,Z3341,Z3341⟩⟩,⟨⟨Z758,Z4772,Z758,Z758⟩,⟨(R Z1654 u88 88),Z5435,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2489,Z5960,Z2489,Z2489⟩,⟨Z3548,(R Z6890 u88 88),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3861,(R Z7530 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R (R u84 Z1021 84) u88 88) u116 116),Z4892,(R (R (R u84 Z1021 84) u88 88) u116 116),(R (R (R u84 Z1021 84) u88 88) u116 116)⟩,⟨Z1923,(R Z5559 u93 93),Z1923,Z1923⟩,⟨(R u126 (R u102 Z2818 102) 126),Z6202,(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩⟩,⟨⟨(R u65 Z421 65),Z4300,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 Z1248 57),(R (R Z5276 u106 106) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u46 Z2154 46),(R Z5663 u106 106),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u121 Z3059 121),Z6440,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z582,(R Z4555 u106 106),Z582,Z582⟩,⟨Z1436,(R Z5375 u106 106),Z1436,Z1436⟩,⟨Z2332,(R Z5795 u127 127),Z2332,Z2332⟩,⟨Z3388,Z6688,Z3388,Z3388⟩⟩,⟨⟨Z804,Z4797,Z804,Z804⟩,⟨(R u65 Z1704 65),(R Z5464 u106 106),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2525 57),Z5996,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3596,Z6978,Z3596,Z3596⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3615,(R Z6997 u28 28),(R u1 Z7 1)⟩,⟨(R u1 Z823 1),Z4804,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1736,(R Z5469 u106 106),Z1736,Z1736⟩,⟨(R u121 Z2542 121),Z6014,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3875,(R (R Z7578 u28 28) u88 88),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1038,Z4899,Z1038,Z1038⟩,⟨(R u102 Z1957 102),(R Z5566 u93 93),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u56 Z2830 56),Z6224,(R u56 Z2830 56),(R u56 Z2830 56)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4316 u93 93),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1271 121),Z5285,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2212,(R Z5670 u106 106),Z2212,Z2212⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6456 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z588,(R Z4567 u106 106),Z588,Z588⟩,⟨Z1443,(R (R Z5381 u106 106) u127 127),Z1443,Z1443⟩,⟨(R Z2344 u110 110),Z5803,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3415,Z6713,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3691,(R Z7133 u28 28),(R u65 Z32 65)⟩,⟨Z882,(R (R Z4825 u93 93) u127 127),Z882,Z882⟩,⟨(R u99 Z1808 99),Z5490,(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨Z2611,(R Z6062 u28 28),Z2611,Z2611⟩⟩,⟨⟨(R u7 Z305 7),Z4003,(R Z7648 u28 28),(R u7 Z305 7)⟩,⟨Z1079,Z5209,Z1079,Z1079⟩,⟨(R u7 Z1993 7),Z5589,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u56 (R u52 Z2897 52) 56),Z6296,(R u56 (R u52 Z2897 52) 56),(R u56 (R u52 Z2897 52) 56)⟩⟩,⟨⟨(R u78 Z483 78),(R Z4372 u93 93),(R u78 Z483 78),(R u78 Z483 78)⟩,⟨Z1337,(R Z5313 u93 93),Z1337,Z1337⟩,⟨Z2244,Z5691,Z2244,Z2244⟩,⟨(R u126 Z3204 126),(R Z6504 u88 88),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z625,Z4644,Z625,Z625⟩,⟨Z1554,Z5399,Z1554,Z1554⟩,⟨Z2420,Z5830,Z2420,Z2420⟩,⟨Z3469,(R Z6808 u28 28),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3755,(R Z7248 u28 28),(R u65 Z64 65)⟩,⟨(R u84 Z905 84),Z4845,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u52 Z1838 52),(R Z5513 u93 93),(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R u56 (R u52 Z2677 52) 56),Z6120,(R u56 (R u52 Z2677 52) 56),(R u56 (R u52 Z2677 52) 56)⟩⟩,⟨⟨(R u7 Z335 7),Z4195,(R Z7738 u28 28),(R u7 Z335 7)⟩,⟨(R u7 Z1132 7),(R Z5231 u93 93),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u102 Z2057 102),Z5617,(R u102 Z2057 102),(R u102 Z2057 102)⟩,⟨(R u121 Z2956 121),Z6348,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R (R Z540 u67 67) u79 79),(R (R Z4419 u93 93) u127 127),(R (R Z540 u67 67) u79 79),(R (R Z540 u67 67) u79 79)⟩,⟨Z1376,(R Z5333 u93 93),Z1376,Z1376⟩,⟨Z2260,(R Z5757 u106 106),Z2260,Z2260⟩,⟨Z3320,(R Z6554 u28 28),Z3320,Z3320⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),Z4704,(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨Z1606,(R Z5422 u93 93),Z1606,Z1606⟩,⟨(R u46 Z2456 46),Z5855,(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3521,Z6859,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3827,(R Z7448 u28 28),(R Z165 u20 20)⟩,⟨(R u84 Z952 84),Z4876,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z1893 u38 38),(R (R Z5544 u93 93) u106 106),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2764,Z6168,Z2764,Z2764⟩⟩,⟨⟨(R u71 Z369 71),Z4255,Z7787,(R u71 Z369 71)⟩,⟨(R Z1177 u88 88),Z5253,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u121 Z2123 121),(R Z5637 u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3022 57),(R Z6406 u88 88),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z570 u28 28),Z4464,(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R u84 Z1425 84),(R Z5353 u106 106),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R Z2291 u106 106),(R Z5777 u106 106),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z3357,Z6626,Z3357,Z3357⟩⟩,⟨⟨(R Z780 u14 14),Z4778,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1659,Z5441,Z1659,Z1659⟩,⟨Z2500,Z5972,Z2500,Z2500⟩,⟨Z3568,Z6896,Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3619,(R Z7043 u28 28),(R u1 Z15 1)⟩,⟨(R u65 Z843 65),Z4809,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u102 Z1750 102),Z5475,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u121 Z2550 121),Z6028,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R Z268 u14 14),Z3883,(R Z7591 u28 28),(R Z268 u14 14)⟩,⟨Z1049,Z5195,Z1049,Z1049⟩,⟨(R u102 Z1966 102),(R (R Z5571 u93 93) u127 127),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨Z2851,Z6244,Z2851,Z2851⟩⟩,⟨⟨Z443,(R Z4332 u106 106),Z443,Z443⟩,⟨Z1288,(R Z5291 u127 127),Z1288,Z1288⟩,⟨(R u99 Z2220 99),Z5674,(R u99 Z2220 99),(R u99 Z2220 99)⟩,⟨(R Z3119 u116 116),Z6472,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z592,(R Z4583 u106 106),Z592,Z592⟩,⟨(R (R Z1469 u30 30) u61 61),Z5385,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u62 (R u46 Z2354 46) 62),(R Z5810 u127 127),(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3424,(R Z6737 u88 88),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3712,Z7141,(R u1 Z36 1)⟩,⟨(R Z887 u20 20),Z4830,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u99 (R Z1816 u67 67) 99),Z5495,(R u99 (R Z1816 u67 67) 99),(R u99 (R Z1816 u67 67) 99)⟩,⟨(R u52 Z2620 52),Z6080,(R u52 Z2620 52),(R u52 Z2620 52)⟩⟩,⟨⟨(R u7 Z314 7),Z4027,Z7656,(R u7 Z314 7)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5214,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u71 Z2012 71),Z5593,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2941 57),(R Z6308 u88 88),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z499,(R (R Z4384 u93 93) u106 106),Z499,Z499⟩,⟨Z1355,Z5318,Z1355,Z1355⟩,⟨Z2248,Z5696,Z2248,Z2248⟩,⟨Z3231,(R Z6518 u88 88),Z3231,Z3231⟩⟩,⟨⟨(R u78 Z680 78),Z4652,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1560,Z5404,Z1560,Z1560⟩,⟨Z2427,(R Z5837 u127 127),Z2427,Z2427⟩,⟨Z3475,(R Z6834 u88 88),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3774,Z7261,(R u65 Z68 65)⟩,⟨Z910,(R Z4861 u106 106),Z910,Z910⟩,⟨(R u99 Z1849 99),(R Z5517 u93 93),(R u99 Z1849 99),(R u99 Z1849 99)⟩,⟨Z2732,(R Z6128 u88 88),Z2732,Z2732⟩⟩,⟨⟨(R u7 Z339 7),(R Z4215 u106 106),(R Z7745 u28 28),(R u7 Z339 7)⟩,⟨(R u7 Z1141 7),(R Z5237 u106 106),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u102 Z2069 102),Z5623,(R u102 Z2069 102),(R u102 Z2069 102)⟩,⟨(R u121 Z2960 121),(R Z6360 u88 88),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R (R Z545 u67 67) u79 79),(R Z4432 u106 106),(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,⟨Z1384,(R Z5338 u93 93),Z1384,Z1384⟩,⟨Z2273,(R Z5762 u106 106),Z2273,Z2273⟩,⟨Z3324,Z6570,Z3324,Z3324⟩⟩,⟨⟨(R u7 Z714 7),(R Z4719 u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5426 u93 93),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2463,(R Z5862 u127 127),Z2463,Z2463⟩,⟨Z3528,Z6875,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3835,(R Z7491 u28 28),(R u84 Z183 84)⟩,⟨(R u84 Z999 84),Z4881,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u102 Z1899 102),(R (R Z5549 u93 93) u106 106),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2770,Z6184,Z2770,Z2770⟩⟩,⟨⟨(R u1 Z392 1),Z4267,Z7795,(R u1 Z392 1)⟩,⟨(R u56 Z1197 56),(R Z5268 u106 106),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u46 Z2137 46),(R Z5642 u127 127),(R u46 Z2137 46),(R u46 Z2137 46)⟩,⟨(R u57 Z3032 57),Z6416,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z575,Z4477,Z575,Z575⟩,⟨(R u84 Z1429 84),Z5357,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2295,(R (R Z5782 u106 106) u127 127),Z2295,Z2295⟩,⟨Z3375,Z6660,Z3375,Z3375⟩⟩,⟨⟨(R u78 Z796 78),Z4787,(R u78 Z796 78),(R u78 Z796 78)⟩,⟨(R u65 Z1692 65),Z5446,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2504 u110 110),Z5980,(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3574,Z6903,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3637,Z7074,(R u65 Z20 65)⟩,⟨(R u65 Z851 65),(R Z4814 u93 93),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1762 u106 106),Z5481,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u52 Z2564 52),Z6040,(R u52 Z2564 52),(R u52 Z2564 52)⟩⟩,⟨⟨(R u78 Z287 78),Z3981,(R Z7596 u28 28),(R u78 Z287 78)⟩,⟨Z1062,Z5200,Z1062,Z1062⟩,⟨(R (R u102 Z1974 102) u110 110),(R (R Z5576 u93 93) u127 127),(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,⟨(R (R Z2873 u120 120) u127 127),(R Z6256 u28 28),(R (R Z2873 u120 120) u127 127),(R (R Z2873 u120 120) u127 127)⟩⟩,⟨⟨(R Z461 u14 14),Z4351,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5296,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u99 Z2226 99),(R Z5679 u127 127),(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6480,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z596,Z4601,Z596,Z596⟩,⟨(R Z1473 u61 61),Z5390,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2402,Z5818,Z2402,Z2402⟩,⟨Z3437,(R Z6754 u28 28),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3718,Z7203,(R u1 Z40 1)⟩,⟨(R u84 Z892 84),Z4836,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u52 Z1830 52),Z5501,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R u99 Z2658 99),Z6092,(R u99 Z2658 99),(R u99 Z2658 99)⟩⟩,⟨⟨(R u71 Z318 71),Z4035,(R (R Z7693 u28 28) u88 88),(R u71 Z318 71)⟩,⟨Z1108,Z5220,Z1108,Z1108⟩,⟨(R u71 Z2019 71),(R Z5608 u106 106),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6318,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z515,(R Z4400 u93 93),Z515,Z515⟩,⟨(R Z1364 u28 28),Z5322,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2252,(R Z5701 u127 127),Z2252,Z2252⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z6530 u88 88),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u78 Z686 78),Z4675,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1569,Z5410,Z1569,Z1569⟩,⟨Z2438,(R Z5842 u127 127),Z2438,Z2438⟩,⟨Z3498,(R Z6844 u28 28),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z87,Z3801,(R Z7354 u28 28),Z87⟩,⟨(R Z938 u20 20),(R Z4866 u106 106),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1857,(R Z5523 u93 93),Z1857,Z1857⟩,⟨(R (R Z2741 u54 54) u61 61),Z6136,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z343 7),Z4232,(R Z7760 u28 28),(R u7 Z343 7)⟩,⟨(R u7 Z1148 7),Z5243,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2083,Z5627,Z2083,Z2083⟩,⟨(R u121 Z2964 121),Z6370,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z550,Z4447,Z550,Z550⟩,⟨Z1390,Z5343,Z1390,Z1390⟩,⟨Z2277,(R (R Z5767 u106 106) u127 127),Z2277,Z2277⟩,⟨Z3335,Z6584,Z3335,Z3335⟩⟩,⟨⟨(R u7 Z722 7),Z4769,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1642,Z5431,Z1642,Z1642⟩,⟨Z2486,(R Z5871 u127 127),Z2486,Z2486⟩,⟨Z3545,Z6887,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3858,(R Z7518 u88 88),(R u84 Z187 84)⟩,⟨(R (R (R u84 Z1018 84) u88 88) u116 116),Z4887,(R (R (R u84 Z1018 84) u88 88) u116 116),(R (R (R u84 Z1018 84) u88 88) u116 116)⟩,⟨(R u102 Z1905 102),(R Z5554 u93 93),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u126 Z2807 126),(R Z6194 u28 28),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u1 Z405 1),Z4291,Z7845,(R u1 Z405 1)⟩,⟨Z1235,(R Z5272 u106 106),Z1235,Z1235⟩,⟨(R u46 Z2147 46),Z5648,(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R u121 Z3047 121),Z6432,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z579,Z4493,Z579,Z579⟩,⟨Z1433,(R Z5362 u127 127),Z1433,Z1433⟩,⟨(R u46 Z2302 46),Z5790,(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨Z3384,Z6676,Z3384,Z3384⟩⟩,⟨⟨(R u78 Z800 78),Z4793,(R u78 Z800 78),(R u78 Z800 78)⟩,⟨(R u99 (R u65 Z1700 65) 99),Z5450,(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨(R u57 Z2512 57),(R Z5990 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3591,Z6955,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3665,(R Z7107 u88 88),(R u65 Z28 65)⟩,⟨Z859,(R Z4820 u93 93),Z859,Z859⟩,⟨(R u99 Z1796 99),Z5486,(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨Z2605,Z6054,Z2605,Z2605⟩⟩,⟨⟨(R u102 (R u78 Z291 78) 102),(R Z3995 u93 93),(R Z7639 u88 88),(R u102 (R u78 Z291 78) 102)⟩,⟨(R Z1074 u93 93),Z5204,(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R u7 Z1981 7),(R Z5582 u93 93),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z2877 u127 127),Z6276,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u78 Z472 78),Z4364,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1325,Z5305,Z1325,Z1325⟩,⟨(R u99 Z2235 99),(R Z5686 u127 127),(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨(R u126 Z3199 126),(R (R Z6496 u28 28) u88 88),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z615,Z4628,Z615,Z615⟩,⟨(R u126 Z1544 126),Z5395,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2413,Z5823,Z2413,Z2413⟩,⟨Z3445,(R Z6782 u88 88),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3742,Z7229,(R u1 Z44 1)⟩,⟨(R u84 Z901 84),Z4841,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u52 Z1834 52),(R Z5508 u127 127),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u52 Z2668 52),Z6110,(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨(R u71 Z326 71),Z4044,(R Z7724 u88 88),(R u71 Z326 71)⟩,⟨(R Z1126 u88 88),(R (R Z5225 u93 93) u106 106),(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨Z2030,(R Z5612 u106 106),Z2030,Z2030⟩,⟨(R u121 Z2952 121),Z6332,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z522,(R Z4408 u93 93),Z522,Z522⟩,⟨Z1370,(R Z5327 u93 93),Z1370,Z1370⟩,⟨Z2256,(R Z5753 u106 106),Z2256,Z2256⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z6538 u28 28),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),(R Z4691 u127 127),(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),(R Z5417 u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,⟨(R (R Z2452 u79 79) u127 127),Z5848,(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3505,Z6852,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z141,Z3809,Z7369,Z141⟩,⟨(R u84 Z945 84),Z4870,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1871,(R Z5530 u93 93),Z1871,Z1871⟩,⟨Z2749,Z6152,Z2749,Z2749⟩⟩,⟨⟨(R u71 Z362 71),Z4247,(R Z7767 u28 28),(R u71 Z362 71)⟩,⟨(R u71 Z1171 71),Z5249,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2097 57),Z5632,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3018,Z6392,Z3018,Z3018⟩⟩,⟨⟨Z557,Z4455,Z557,Z557⟩,⟨Z1421,Z5347,Z1421,Z1421⟩,⟨Z2287,(R Z5772 u106 106),Z2287,Z2287⟩,⟨Z3351,Z6600,Z3351,Z3351⟩⟩,⟨⟨Z764,(R Z4774 u106 106),Z764,Z764⟩,⟨Z1655,Z5436,Z1655,Z1655⟩,⟨Z2490,Z5962,Z2490,Z2490⟩,⟨Z3550,(R Z6891 u28 28),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3863,Z7531,(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R (R u84 Z1022 84) u88 88) u116 116),(R Z4893 u127 127),(R (R (R u84 Z1022 84) u88 88) u116 116),(R (R (R u84 Z1022 84) u88 88) u116 116)⟩,⟨(R u102 Z1951 102),(R Z5560 u93 93),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨Z2825,Z6212,Z2825,Z2825⟩⟩,⟨⟨(R u65 Z422 65),Z4307,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1253 57),Z5277,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2160 u58 58),(R Z5665 u106 106),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u121 Z3060 121),Z6448,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z583,(R Z4556 u106 106),Z583,Z583⟩,⟨(R u84 Z1437 84),(R Z5376 u106 106),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2334,Z5796,Z2334,Z2334⟩,⟨Z3390,Z6692,Z3390,Z3390⟩⟩,⟨⟨(R Z809 u79 79),(R Z4799 u93 93),(R Z809 u79 79),(R Z809 u79 79)⟩,⟨Z1712,(R Z5465 u106 106),Z1712,Z1712⟩,⟨Z2530,Z5998,Z2530,Z2530⟩,⟨Z3608,(R Z6983 u88 88),Z3608,Z3608⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38921 ok38921)
