import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s21779 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 128654404042796) (lf 90117) (lf 90117)) (node (lf 127555161342088) (lf 1130525565817438282) (lf 127555161342088) (lf 127555161342088)) (lf 1108007568553951382) (lf 3277113)) (node (node (lf 1663115) (lf 119859653066810) (lf 1663115) (lf 1663115)) (node (lf 31339638579221) (lf 8191237149027105013768) (lf 31339638579221) (lf 31339638579221)) (lf 1876069) (lf 9328607256)) (node (node (lf 117108525670533) (lf 119860995244116) (lf 117108525670533) (lf 117108525670533)) (node (lf 614467) (lf 7231889370199221420052) (lf 614467) (lf 614467)) (lf 1076488969238724782) (lf 16644137018)) (node (node (lf 6375858207) (lf 1130507970007253012) (lf 6375858207) (lf 6375858207)) (node (lf 129207314800843) (lf 747687701855387684) (lf 129207314800843) (lf 129207314800843)) (lf 3178765) (lf 109964048269336))) (node (node (node (lf 1597575) (lf 8412616116499787612212) (lf 1597575) (lf 1597575)) (node (lf 1351104630041640972) (lf 792714907404632072) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 52232909840411) (lf 3260743)) (node (node (lf 1187979) (lf 14362001466) (lf 1187979) (lf 1187979)) (node (lf 34638307581975) (lf 8191020978444014092300) (lf 34638307581975) (lf 34638307581975)) (lf 6913024039) (lf 85765799510027)) (node (node (lf 117657878806662) (lf 15034171482) (lf 117657878806662) (lf 117657878806662)) (node (lf 112713432342723) (lf 693636809745448982) (lf 112713432342723) (lf 112713432342723)) (lf 2056403) (lf 963882479772155980)) (node (node (lf 15235063971) (lf 1130496975293464602) (lf 15235063971) (lf 15235063971)) (node (lf 130305886822541) (lf 999890383050047526) (lf 130305886822541) (lf 130305886822541)) (lf 3162391) (lf 14227767320))) (node (node (node (lf 2483200005) (lf 981884780365168694) (lf 2483200005) (lf 2483200005)) (node (lf 8707709976289488486540) (lf 1071939183813246984) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 14832804045) (lf 3359063)) (node (node (lf 11879456909) (lf 15302393956) (lf 11879456909) (lf 11879456909)) (node (lf 31339772813337) (lf 7231889365801174908940) (lf 31339772813337) (lf 31339772813337)) (lf 15638257865) (lf 981879286095626284)) (node (node (lf 50031738740763) (lf 16644882534) (lf 50031738740763) (lf 50031738740763)) (node (lf 8412634141899923931268) (lf 765694403783507990) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 16712130743) (lf 136354743804004)) (node (node (lf 125905692565667) (lf 137999849816102) (lf 125905692565667) (lf 125905692565667)) (node (lf 5704933443) (lf 15973351480) (lf 5704933443) (lf 5704933443)) (lf 3440925) (lf 98966515908636))) (node (node (node (lf 40133852209157) (lf 8412634131997808754742) (lf 40133852209157) (lf 40133852209157)) (node (lf 12953460909) (lf 7231889363602151653384) (lf 12953460909) (lf 12953460909)) (lf 1843421) (lf 3359091)) (node (node (lf 12013756563) (lf 119860189937736) (lf 12013756563) (lf 12013756563)) (node (lf 1564735) (lf 7453160227091591118868) (lf 1564735) (lf 1564735)) (lf 9224444023324234498250) (lf 981884783653765174)) (node (node (lf 10537361557) (lf 138004682309640) (lf 10537361557) (lf 10537361557)) (node (lf 128106595131529) (lf 738675005042491418) (lf 128106595131529) (lf 128106595131529)) (lf 3162371) (lf 10469212184)) (node (node (lf 15503581351) (lf 138002266718282) (lf 15503581351) (lf 15503581351)) (node (lf 186922681532436) (lf 7453367415764194721854) (lf 186922681532436) (lf 186922681532436)) (lf 3309867) (lf 16644276252)))) (node (node (node (node (lf 548875) (lf 7822239241346715402292) (lf 548875) (lf 548875)) (node (lf 10994520700901422022666) (lf 5460866824533992112136) (lf 10994520700901422022666) (lf 10994520700901422022666)) (lf 16711950551) (lf 3506491)) (node (node (lf 81000833945388945089052676) (lf 123158724673594) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1387137825643986964) (lf 1044957168468213768) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 195719848296484) (lf 116553869885451)) (node (node (lf 954848892909928580) (lf 126458065109076) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 15235375299) (lf 909823891684802580) (lf 15235375299) (lf 15235375299)) (lf 811091) (lf 918844284475113544)) (node (node (lf 12886179984) (lf 138004682407956) (lf 12886179984) (lf 12886179984)) (node (lf 8634058124478226456714) (lf 909823892758544420) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 3293453) (lf 954873077803057176))) (node (node (node (lf 1335443) (lf 8412670159695316156468) (lf 1335443) (lf 1335443)) (node (lf 97318390292621) (lf 7453151213295266594824) (lf 97318390292621) (lf 97318390292621)) (lf 9224371956933029675210) (lf 3195211)) (node (node (lf 1433739) (lf 15704342586) (lf 1433739) (lf 1433739)) (node (lf 105015642841255) (lf 792716007184711692) (lf 105015642841255) (lf 105015642841255)) (lf 131407143526567) (lf 954848888546885643)) (node (node (lf 31337759301653) (lf 16644784218) (lf 31337759301653) (lf 31337759301653)) (node (lf 125907840311491) (lf 8191048005539336503318) (lf 125907840311491) (lf 125907840311491)) (lf 1728691) (lf 14228185172)) (node (node (lf 12013887651) (lf 1130514567479771162) (lf 12013887651) (lf 12013887651)) (node (lf 1062970472097464460) (lf 8191264187117543702566) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 3293463) (lf 1835032))) (node (node (node (lf 11074084997) (lf 900825490804768822) (lf 11074084997) (lf 11074084997)) (node (lf 11879702695) (lf 7453178234893030866952) (lf 11879702695) (lf 11879702695)) (lf 1826911) (lf 3318163)) (node (node (lf 1204243) (lf 15705047146) (lf 1204243) (lf 1204243)) (node (lf 171527639564312) (lf 882782497342423052) (lf 171527639564312) (lf 171527639564312)) (lf 1117020816129425608) (lf 954862086377865268)) (node (node (lf 85232590957988797898440714) (lf 1130485978969063432) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 5839069251) (lf 909823891819020310) (lf 5839069251) (lf 5839069251)) (lf 1117028512710705334) (lf 136355146457194)) (node (node (lf 15369347237) (lf 138004682555430) (lf 15369347237) (lf 15369347237)) (node (lf 14295916739) (lf 127556906254410) (lf 14295916739) (lf 14295916739)) (lf 3260709) (lf 1053947876390813724))) (node (node (node (lf 1188989885118226436) (lf 8486466144289054965814) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 3691421747) (lf 882802293115224072) (lf 3691421747) (lf 3691421747)) (lf 7181492323) (lf 3252619)) (node (node (lf 29139004497941) (lf 8634112164368642523208) (lf 29139004497941) (lf 29139004497941)) (node (lf 105565935550638) (lf 693635710233821204) (lf 105565935550638) (lf 105565935550638)) (lf 9224444022773874507946) (lf 1053942377691824182)) (node (node (lf 10537312397) (lf 1130488178260787212) (lf 10537312397) (lf 10537312397)) (node (lf 58829979623499) (lf 8191102050933888303130) (lf 58829979623499) (lf 58829979623499)) (lf 3252619) (lf 900818886352863256)) (node (node (lf 11208532105) (lf 138001460478008) (lf 11208532105) (lf 11208532105)) (lf 14832803989) (lf 3375413) (lf 136350985044012)))) (node (node (node (node (lf 9518817198302440800260) (lf 8633895980591412068404) (lf 9518817198302440800260) (lf 9518817198302440800260)) (node (lf 783720904639398026) (lf 6272523563778688778248) (lf 783720904639398026) (lf 783720904639398026)) (lf 16711852233) (lf 3350935)) (node (node (lf 112710479093893) (lf 981896874993221690) (lf 112710479093893) (lf 112710479093893)) (node (lf 1098981675319574676) (lf 6051198665889813790732) (lf 1098981675319574676) (lf 1098981675319574676)) (lf 128108474179749) (lf 15033491480)) (node (node (lf 954862087519248516) (lf 119861129461846) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 55531042021443) (lf 909808493555810324) (lf 55531042021443) (lf 55531042021443)) (lf 2056437) (lf 981894679258415176)) (node (node (lf 15033958544) (lf 138000521674774) (lf 15033958544) (lf 15033958544)) (node (lf 5167996997) (lf 7453340379872779288612) (lf 5167996997) (lf 5167996997)) (lf 3244303) (lf 136352864206872))) (node (node (node (lf 1089541) (lf 117659824472116) (lf 1089541) (lf 1089541)) (node (lf 130304007577765) (lf 6124994647185017716744) (lf 130304007577765) (lf 130304007577765)) (lf 9224371956382669815962) (lf 3244369)) (node (node (lf 1695919) (lf 1053958873923010644) (lf 1695919) (lf 1695919)) (node (lf 135802505322647) (lf 1044917586317459468) (lf 135802505322647) (lf 135802505322647)) (lf 1071984270166999206) (lf 1026906486276390940)) (node (node (lf 10330428896601853558792) (lf 15436873830) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 117111478853765) (lf 738672806019235862) (lf 117111478853765) (lf 117111478853765)) (lf 2007253) (lf 14362435670)) (node (node (lf 55528894275619) (lf 137999715598372) (lf 55528894275619) (lf 55528894275619)) (node (lf 16040714443) (lf 127554757787690) (lf 16040714443) (lf 16040714443)) (lf 3522841) (lf 1053968763756265496))) (node (node (node (lf 13221601413) (lf 7822320307239519846454) (lf 13221601413) (lf 13221601413)) (node (lf 12819226795) (lf 7231862342004387381256) (lf 12819226795) (lf 12819226795)) (lf 123710025162959) (lf 3457381)) (node (node (lf 82814444134824463330082835) (lf 7896161336625625464904) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1414164371814629402) (lf 7453340366678639755276) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 1630361895557480490) (lf 136351522545716)) (node (node (lf 119857237680266) (lf 1130496974085505032) (lf 119857237680266) (lf 119857237680266)) (node (lf 179227241136194) (lf 999881586957025302) (lf 179227241136194) (lf 179227241136194)) (lf 2056411) (lf 2031627)) (node (node (lf 125905692565637) (lf 1103492970789290026) (lf 125905692565637) (lf 125905692565637)) (node (lf 14430134419) (lf 130854634897464) (lf 14430134419) (lf 14430134419)) (lf 3211559) (lf 8634031075386093895708))) (node (node (node (lf 900799099506311300) (lf 15033876534) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 12282405043) (lf 882780298319167496) (lf 12282405043) (lf 12282405043)) (lf 15369789635) (lf 3416479)) (node (node (lf 46732801122309) (lf 8043744298613848326220) (lf 46732801122309) (lf 46732801122309)) (node (lf 106115691421873) (lf 792723704303091732) (lf 106115691421873) (lf 106115691421873)) (lf 15906676941) (lf 109960491499578)) (node (node (lf 14832345229) (lf 1130514566540247052) (lf 14832345229) (lf 14832345229)) (node (lf 12175328519691862294538) (lf 909823892087455770) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 3514795) (lf 136351521865752)) (node (node (lf 15637733513) (lf 16846274616) (lf 15637733513) (lf 15637733513)) (lf 1761367) (lf 3506485) (lf 1117009267363840044)))) (node (node (node (node (lf 1335429) (lf 900825490670551092) (lf 1335429) (lf 1335429)) (node (lf 1053937981793255562) (lf 7231754255613330292744) (lf 1053937981793255562) (lf 1053937981793255562)) (lf 136353804878024) (lf 3342661)) (node (node (lf 7527046286980976582794) (lf 963886874261880890) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 34638441930791) (lf 666609714423037964) (lf 34638441930791) (lf 34638441930791)) (lf 9003056068993060733092) (lf 1138712)) (node (node (lf 10256777031044749778962) (lf 8634103164865969160278) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 55531042086981) (lf 7453340371076686266388) (lf 55531042086981) (lf 55531042086981)) (lf 2023651) (lf 1053952273296474184)) (node (node (lf 2886000675) (lf 1130525562327777302) (lf 2886000675) (lf 2886000675)) (node (lf 130305886871749) (lf 909823892892762150) (lf 130305886871749) (lf 130305886871749)) (lf 3522835) (lf 1026937269984591896))) (node (node (node (lf 4630585349) (lf 128654940913716) (lf 4630585349) (lf 4630585349)) (node (lf 130303739076749) (lf 7231799291609604079624) (lf 130303739076749) (lf 130303739076749)) (lf 14832853149) (lf 3424597)) (node (node (lf 139277) (lf 125359359524964) (lf 139277) (lf 139277)) (node (lf 1107989974220161174) (lf 7231817308207136849932) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 136904835916005) (lf 900814492802809900)) (node (node (lf 32437673631771) (lf 126459138850916) (lf 32437673631771) (lf 32437673631771)) (node (lf 125907840311429) (lf 7231871356900223533078) (lf 125907840311429) (lf 125907840311429)) (lf 7986798647) (lf 16644833415)) (node (node (lf 10773348927598900822020) (lf 138004682539044) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 184723054329872) (lf 1044946175633473578) (lf 184723054329872) (lf 184723054329872)) (lf 3277083) (lf 7895981168451274506268))) (node (node (node (lf 7231862348606289805445) (lf 1117002670965063734) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 16040583343) (lf 7453232278088559411208) (lf 16040583343) (lf 16040583343)) (lf 123160269373646) (lf 3441003)) (node (node (lf 14161191059) (lf 1008923977697640520) (lf 14161191059) (lf 14161191059)) (node (lf 12953559197) (lf 6124994653782087483412) (lf 12953559197) (lf 12953559197)) (lf 130307900137643) (lf 100064886734902)) (node (node (lf 15944730714125) (lf 1130507969201946632) (lf 15944730714125) (lf 15944730714125)) (node (lf 598025) (lf 1071961174985654294) (lf 598025) (lf 598025)) (lf 1941725) (lf 1026906483658555416)) (node (node (lf 161635054706722) (lf 16443113528) (lf 161635054706722) (lf 161635054706722)) (node (lf 46734814781461) (lf 127556905418808) (lf 46734814781461) (lf 46734814781461)) (lf 3162411) (lf 8634040082585348653084))) (node (node (node (lf 614411) (lf 8634112154473037873206) (lf 614411) (lf 614411)) (node (lf 12282388627) (lf 130851010969608) (lf 12282388627) (lf 12282388627)) (lf 15504007331) (lf 85771235328024)) (node (node (lf 99516339626131) (lf 126457528238156) (lf 99516339626131) (lf 99516339626131)) (node (lf 106115624304816) (lf 747678905762365460) (lf 106115624304816) (lf 106115624304816)) (lf 131407411994831) (lf 117657073008698)) (node (node (lf 4228112411) (lf 1130494775867523092) (lf 4228112411) (lf 4228112411)) (node (lf 120410282221763) (lf 7453340374375221149722) (lf 120410282221763) (lf 120410282221763)) (lf 3227913) (lf 981884780365135896)) (node (node (lf 15637815433) (lf 1130525565012131902) (lf 15637815433) (lf 15637815433)) (lf 14430134423) (lf 3522871) (lf 1026943871886327852))))) (node (node (node (node (node (lf 155653) (lf 16644407340) (lf 155653) (lf 155653)) (node (lf 127555161325704) (lf 138004682850378) (lf 127555161325704) (lf 127555161325704)) (lf 15101255893) (lf 3359035)) (node (node (lf 1155085) (lf 918844280247222330) (lf 1155085) (lf 1155085)) (node (lf 31339638464533) (lf 1044942874816839688) (lf 31339638464533) (lf 31339638464533)) (lf 195719848542276) (lf 109960223064088)) (node (node (lf 117110136348821) (lf 1026943874570682452) (lf 117110136348821) (lf 117110136348821)) (node (lf 13624713411) (lf 7453250299084138692628) (lf 13624713411) (lf 13624713411)) (lf 131407344681134) (lf 16644571275)) (node (node (lf 12953297041) (lf 1103492969312894996) (lf 12953297041) (lf 12953297041)) (node (lf 129207314768067) (lf 7010510435711887654948) (lf 129207314768067) (lf 129207314768067)) (lf 3195149) (lf 128655746220056))) (node (node (node (lf 1204363) (lf 109963242962996) (lf 1204363) (lf 1204363)) (node (lf 164929764360204) (lf 666607515399782408) (lf 164929764360204) (lf 164929764360204)) (lf 1558297154224275530) (lf 3293511)) (node (node (lf 1187975) (lf 14630469690) (lf 1187975) (lf 1187975)) (node (lf 93696104730989123407855654) (lf 1044916486805815308) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 7986798631) (lf 85771235573788)) (node (node (lf 963870385950048390) (lf 125358956118106) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 117111478853827) (lf 7010456384819777716246) (lf 117111478853827) (lf 117111478853827)) (lf 2056371) (lf 981896878281670732)) (node (node (lf 11476983971) (lf 138000521707546) (lf 11476983971) (lf 11476983971)) (node (lf 1062970472097464516) (lf 127554489352230) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 3211543) (lf 1053959967663112216))) (node (node (node (lf 4630683653) (lf 1053942375476838454) (lf 4630683653) (lf 4630683653)) (node (lf 8707709974640019669132) (lf 6272586614173472079880) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 14832803997) (lf 3359067)) (node (node (lf 1187977) (lf 1053968769527660646) (lf 1187977) (lf 1187977)) (node (lf 1405154423445291032) (lf 7453250294686092181516) (lf 1405154423445291032) (lf 1405154423445291032)) (lf 16712016101) (lf 136350985707564)) (node (node (lf 50031738707987) (lf 16644915306) (lf 50031738707987) (lf 50031738707987)) (node (lf 8412670170696942895236) (lf 7453250300183650320406) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 16577781975) (lf 15301927012)) (node (node (lf 125906229436579) (lf 1130507971215212582) (lf 125906229436579) (lf 125906229436579)) (node (lf 6107619411) (lf 909831590145245246) (lf 6107619411) (lf 6107619411)) (lf 3490077) (lf 7379517370382741323804))) (node (node (node (lf 40133852274697) (lf 8486457137089800208438) (lf 40133852274697) (lf 40133852274697)) (node (lf 12953460881) (lf 7453250292487068925960) (lf 12953460881) (lf 12953460881)) (lf 1859683) (lf 3424627)) (node (node (lf 14161240211) (lf 1026943873765376072) (lf 14161240211) (lf 14161240211)) (node (lf 1432179320012849182) (lf 1044917586854330388) (lf 1432179320012849182) (lf 1432179320012849182)) (lf 9224444023324234498218) (lf 123157517230134)) (node (node (lf 10537361549) (lf 1103463281961631756) (lf 10537361549) (lf 10537361549)) (node (lf 15638012041) (lf 7453223280784909303834) (lf 15638012041) (lf 15638012041)) (lf 3187075) (lf 1053936877918584856)) (node (node (lf 15503646887) (lf 138003608895582) (lf 15503646887) (lf 15503646887)) (node (lf 14295916741) (lf 8191264200311683235902) (lf 14295916741) (lf 14295916741)) (lf 3375405) (lf 6715425585324827770924)))) (node (node (node (node (lf 286739) (lf 7896026217641687826484) (lf 286739) (lf 286739)) (node (lf 10994736873683535806474) (lf 5682227753418909384712) (lf 10994736873683535806474) (lf 10994736873683535806474)) (lf 16711868617) (lf 3244351)) (node (node (lf 81000834017446539126980612) (lf 1026930672914726970) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1387139475112755220) (lf 130857454075912) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 128108474425541) (lf 116557561364504)) (node (node (lf 954862087519248530) (lf 128657088397396) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1017928978064244931) (lf 130853696077844) (lf 1017928978064244931) (lf 1017928978064244931)) (lf 811059) (lf 954873081225707592)) (node (node (lf 15033663632) (lf 1130488178931875862) (lf 15033663632) (lf 15033663632)) (node (lf 8634058123378647646346) (lf 855774093315080228) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 3326221) (lf 123158724673560))) (node (node (node (lf 1597587) (lf 8486457135990288580660) (lf 1597587) (lf 1597587)) (node (lf 130304007577771) (lf 8191020976244990836744) (lf 130304007577771) (lf 130304007577771)) (lf 9224371956933029675162) (lf 3342667)) (node (node (lf 1695883) (lf 2031674) (lf 1695883) (lf 1695883)) (node (lf 105015642841239) (lf 675616913677795340) (lf 105015642841239) (lf 105015642841239)) (lf 135805726941351) (lf 954848892238331932)) (node (node (lf 31337759301641) (lf 1035953273654001764) (lf 31337759301641) (lf 31337759301641)) (node (lf 125908377182403) (lf 1071941383776059414) (lf 125908377182403) (lf 125908377182403)) (lf 9224480056518695862450) (lf 14228217940)) (node (node (lf 15235113123) (lf 1130525562596212762) (lf 15235113123) (lf 15235113123)) (node (lf 8707854107422429315212) (lf 909823893161197610) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 3326231) (lf 1035953265466703896))) (node (node (node (lf 13221568645) (lf 918839889314283574) (lf 13221568645) (lf 13221568645)) (node (lf 12819243183) (lf 1044919785072312328) (lf 12819243183) (lf 12819243183)) (lf 1576312102422495262) (lf 3514795)) (node (node (lf 1543675923) (lf 2031808) (lf 1543675923) (lf 1543675923)) (node (lf 34638576050203) (lf 909804095509299212) (lf 34638576050203) (lf 34638576050203)) (lf 1925227) (lf 963869285364187188)) (node (node (lf 85232590957989897410068490) (lf 1130488177992351752) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 6912925769) (lf 130853696094230) (lf 6912925769) (lf 6912925769)) (lf 16712130793) (lf 15704580202)) (node (node (lf 12148056197) (lf 138000521838634) (lf 12148056197) (lf 12148056197)) (node (lf 14295916691) (lf 130855441137738) (lf 14295916691) (lf 14295916691)) (lf 3309861) (lf 109961632350236))) (node (node (node (lf 1188989885655097348) (lf 117659958689846) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 3959857203) (lf 909823890879496200) (lf 3959857203) (lf 3959857203)) (lf 6913024067) (lf 3449251)) (node (node (lf 46731190542357) (lf 126457259802696) (lf 46731190542357) (lf 46731190542357)) (node (lf 12886466734) (lf 7453178241490100633620) (lf 12886466734) (lf 12886466734)) (lf 15906726117) (lf 136351656763446)) (node (node (lf 12684861589) (lf 138000521592844) (lf 12684861589) (lf 12684861589)) (node (lf 58829979607107) (lf 765696602806763546) (lf 58829979607107) (lf 58829979607107)) (lf 3293443) (lf 1026919677798285336)) (node (node (lf 15637733541) (lf 138002265882680) (lf 15637733541) (lf 15637733541)) (lf 14295802005) (lf 3391797) (lf 109962706092076)))) (node (node (node (node (lf 1106053) (lf 954862082686664756) (lf 1106053) (lf 1106053)) (node (lf 8633859947400709554314) (lf 792710509358055432) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 16711950537) (lf 3547567)) (node (node (lf 6346382602072256233604) (lf 1035940071326974010) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 9002857884217955877012) (lf 6124985642184786214924) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 130307497435301) (lf 16644104216)) (node (node (lf 1237015) (lf 1026943874704900182) (lf 1237015) (lf 1237015)) (node (lf 46734412161093) (lf 999880487445397524) (lf 46734412161093) (lf 46734412161093)) (lf 2007267) (lf 123158725189704)) (node (node (lf 1335331) (lf 137998776074262) (lf 1335331) (lf 1335331)) (node (lf 5167996941) (lf 765703199876530214) (lf 5167996941) (lf 5167996941)) (lf 3260687) (lf 13422362648))) (node (node (node (lf 872488965) (lf 119858847760436) (lf 872488965) (lf 872488965)) (node (lf 103915728511117) (lf 6272568599774962565128) (lf 103915728511117) (lf 103915728511117)) (lf 15101305051) (lf 3342673)) (node (node (lf 927837190414745734) (lf 14228652116) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 135801968320663) (lf 6125012663782550487052) (lf 135801968320663) (lf 135801968320663)) (lf 1108013067185963174) (lf 1053928084040663068)) (node (node (lf 1261038683667202056) (lf 15705309290) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 125907571875973) (lf 7010501420816051503126) (lf 125907571875973) (lf 125907571875973)) (lf 2007221) (lf 14630871130)) (node (node (lf 55528894341157) (lf 1130507971080994852) (lf 55528894341157) (lf 55528894341157)) (node (lf 16040845519) (lf 7453340383171314171946) (lf 16040845519) (lf 16040845519)) (lf 3162395) (lf 15435874328))) (node (node (node (lf 11074183301) (lf 8412616117599299239990) (lf 11074183301) (lf 11074183301)) (node (lf 16040452267) (lf 7453223270889304653832) (lf 16040452267) (lf 16040452267)) (lf 122610245099727) (lf 3506533)) (node (node (lf 10134659219) (lf 8412670170690432434248) (lf 10134659219) (lf 10134659219)) (node (lf 1414162721943142426) (lf 1071964472849498124) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 131407546245347) (lf 136351522578484)) (node (node (lf 981870491076804746) (lf 138000521560072) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 1646665) (lf 130851950493718) (lf 1646665) (lf 1646665)) (lf 2056429) (lf 2031755)) (node (node (lf 125906229436549) (lf 1130514568553513002) (lf 125906229436549) (lf 125906229436549)) (node (lf 14698569923) (lf 909834881834975288) (lf 14698569923) (lf 14698569923)) (lf 3227943) (lf 1117009266290098204))) (node (node (node (lf 106507) (lf 8486529194683838267446) (lf 106507) (lf 106507)) (node (lf 12148170915) (lf 909801896486043656) (lf 12148170915) (lf 12148170915)) (lf 15369789603) (lf 3383707)) (node (node (lf 83417800140907063963435012) (lf 1117010369022967884) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12953575613) (lf 738671706507608084) (lf 12953575613) (lf 12953575613)) (lf 15906676909) (lf 112159514787898)) (node (node (lf 103914386137229) (lf 1130525561656688652) (lf 103914386137229) (lf 103914386137229)) (node (lf 113813212455107) (lf 909811792090693658) (lf 113813212455107) (lf 113813212455107)) (lf 3547567) (lf 12080021528)) (node (node (lf 11879620745) (lf 1130511271360757822) (lf 11879620745) (lf 11879620745)) (lf 6376054867) (lf 3522869) (lf 116559775957036)))) (node (node (node (node (lf 1597573) (lf 963875885453852724) (lf 1597573) (lf 1597573)) (node (lf 1417261) (lf 7453115184498247565320) (lf 1417261) (lf 1417261)) (lf 136354475983048) (lf 3162439)) (node (node (lf 7527046286980775231620) (lf 123159530078266) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 34638441930775) (lf 7010429357724455305228) (lf 34638441930775) (lf 34638441930775)) (lf 9003074083391570215076) (lf 774704907143184412)) (node (node (lf 10256777044239291965458) (lf 125358687682646) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 97926090784102505085681668) (lf 1071964473386369044) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 2023635) (lf 136352864723016)) (node (node (lf 11208532131) (lf 138004682424342) (lf 11208532131) (lf 11208532131)) (node (lf 112713566560397) (lf 855775192826708006) (lf 112713566560397) (lf 112713566560397)) (lf 3178773) (lf 1035944469373550616))) (node (node (node (lf 1409392645) (lf 16644472884) (lf 1409392645) (lf 1409392645)) (node (lf 6936768500368374268044) (lf 7453160220494521352200) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 15101305045) (lf 3473749)) (node (node (lf 139273) (lf 128657894408298) (lf 139273) (lf 139273)) (node (lf 1107986125593821334) (lf 7453178237092054122508) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 15638257893) (lf 954857688331354156)) (node (node (lf 50031738724379) (lf 128658162139236) (lf 50031738724379) (lf 50031738724379)) (node (lf 125908377182341) (lf 7453232285785140805654) (lf 125908377182341) (lf 125908377182341)) (lf 7986667575) (lf 1835143)) (node (node (lf 11611185315) (lf 1130496976098770982) (lf 11611185315) (lf 11611185315)) (node (lf 1728595) (lf 107763951239224) (lf 1728595) (lf 1728595)) (lf 3293467) (lf 8412526031313100505116))) (node (node (node (lf 1122439) (lf 109963377180726) (lf 1122439) (lf 1122439)) (node (lf 11879702701) (lf 1071947979906400264) (lf 11879702701) (lf 11879702701)) (lf 123160269340878) (lf 3457387)) (node (node (lf 10403111059) (lf 8634040106774604464200) (lf 10403111059) (lf 10403111059)) (node (lf 12685058221) (lf 6272568606372032331796) (lf 12685058221) (lf 12685058221)) (lf 131407411962027) (lf 900819990092513334)) (node (node (lf 156132597514260) (lf 1103492968507588616) (lf 156132597514260) (lf 156132597514260)) (node (lf 4899512329) (lf 7453367393773962166294) (lf 4899512329) (lf 4899512329)) (lf 1941693) (lf 1035913683047514136)) (node (node (lf 161635054829607) (lf 16845766712) (lf 161635054829607) (lf 161635054829607)) (node (lf 186922681647172) (lf 127558247759928) (lf 186922681647172) (lf 186922681647172)) (lf 3195179) (lf 1117010365801742364))) (node (node (node (lf 1155211) (lf 126456051843126) (lf 1155211) (lf 1155211)) (node (lf 819754100241744018) (lf 7231979435594699227144) (lf 819754100241744018) (lf 819754100241744018)) (lf 15772442819) (lf 94567328481304)) (node (node (lf 117108525670547) (lf 16644669516) (lf 117108525670547) (lf 117108525670547)) (node (lf 1597507) (lf 7453232284685629177876) (lf 1597507) (lf 1597507)) (lf 131407411994799) (lf 119856096297018)) (node (node (lf 6375596059) (lf 1130496974890811412) (lf 6375596059) (lf 6375596059)) (node (lf 129206375243971) (lf 8191210137324945391642) (lf 129206375243971) (lf 129206375243971)) (lf 3260681) (lf 12214255640)) (node (node (lf 96768164659336) (lf 138004682752062) (lf 96768164659336) (lf 96768164659336)) (lf 14967038103) (lf 3178809) (lf 1035951071141085228))))) (node (node (node (node (node (lf 286725) (lf 819754092120686644) (lf 286725) (lf 286725)) (node (lf 1400875) (lf 138004683014238) (lf 1400875) (lf 1400875)) (lf 16711868629) (lf 3440955)) (node (node (lf 42334217805837) (lf 954873077803057210) (lf 42334217805837) (lf 42334217805837)) (node (lf 1387139475112869924) (lf 8191264170624869285896) (lf 1387139475112869924) (lf 1387139475112869924)) (lf 195719848542244) (lf 109960491499544)) (node (node (lf 117110136283269) (lf 15034122324) (lf 117110136283269) (lf 117110136283269)) (node (lf 14161584323) (lf 96766955814932) (lf 14161584323) (lf 14161584323)) (lf 131407076245678) (lf 1572999)) (node (node (lf 15101075613) (lf 1130514567077117972) (lf 15101075613) (lf 15101075613)) (node (lf 8043708269824413548682) (lf 7453232293481722200100) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 3244301) (lf 1572888))) (node (node (node (lf 1335435) (lf 1117004869854134324) (lf 1335435) (lf 1335435)) (node (lf 97318390292645) (lf 7010429355525432049672) (lf 97318390292645) (lf 97318390292645)) (lf 1558295504352788506) (lf 3342663)) (node (node (lf 1433745) (lf 125359358771258) (lf 1433745) (lf 1433745)) (node (lf 93696104730989123407855638) (lf 1071938084570038284) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 128108608643239) (lf 900805696441352220)) (node (node (lf 117659959222406) (lf 126458467762266) (lf 117659959222406) (lf 117659959222406)) (node (lf 125907571876035) (lf 7231817313704694988822) (lf 125907571876035) (lf 125907571876035)) (lf 1859795) (lf 1053954472319729740)) (node (node (lf 12013854883) (lf 137999044509722) (lf 12013854883) (lf 12013854883)) (node (lf 990904631520952460) (lf 130853024235558) (lf 990904631520952460) (lf 990904631520952460)) (lf 3227927) (lf 14362001432))) (node (node (node (lf 9463472261) (lf 136351656132662) (lf 9463472261) (lf 9463472261)) (node (lf 8707709976289488437388) (lf 693629113164054536) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 14832738461) (lf 3473755)) (node (node (lf 11879456905) (lf 15436611686) (lf 11879456905) (lf 11879456905)) (node (lf 171527639580724) (lf 96766418944012) (lf 171527639580724) (lf 171527639580724)) (lf 15638241481) (lf 900818890580885556)) (node (node (lf 85231410240267290920763402) (lf 1130480481410842632) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 8412670172895966150788) (lf 1071950179869212694) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 16577781943) (lf 15301959780)) (node (node (lf 12148121765) (lf 1130514568285077542) (lf 12148121765) (lf 12148121765)) (node (lf 14430150867) (lf 909834888680128580) (lf 14430150867) (lf 14430150867)) (lf 3195173) (lf 954848888547131420))) (node (node (node (lf 1188963496839159812) (lf 116560447045686) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 864788446912544912) (lf 1071950178929688584) (lf 864788446912544912) (lf 864788446912544912)) (lf 6913040483) (lf 3473779)) (node (node (lf 7748434236364146507923) (lf 15034024008) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1432179320012849182) (lf 1071939184618553364) (lf 1432179320012849182) (lf 1432179320012849182)) (lf 9224444023324234301610) (lf 123157517262902)) (node (node (lf 12684861595) (lf 1130484879725854732) (lf 12684861595) (lf 12684861595)) (node (lf 127556839309448) (lf 747682204297248794) (lf 127556839309448) (lf 127556839309448)) (lf 3195139) (lf 11543085080)) (node (node (lf 8486322024707295297670) (lf 16846225584) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14295916693) (lf 1044946176975650878) (lf 14295916693) (lf 14295916693)) (lf 3457325) (lf 1116991675177533484)))) (node (node (node (node (lf 548883) (lf 8412535051706494795828) (lf 548883) (lf 548883)) (node (lf 10994736881380184383498) (lf 6051162634893771505672) (lf 10994736881380184383498) (lf 10994736881380184383498)) (lf 15101239497) (lf 3277119)) (node (node (lf 112711552868493) (lf 13422362682) (lf 112711552868493) (lf 112711552868493)) (node (lf 99517816152213) (lf 5534689831825006821388) (lf 99517816152213) (lf 99517816152213)) (lf 125909316706469) (lf 117656804573208)) (node (node (lf 954862087049461892) (lf 16644735060) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1613893) (lf 855765297222058004) (lf 1613893) (lf 1613893)) (lf 679987) (lf 954873081494143048)) (node (node (lf 15033958556) (lf 1130494776001740822) (lf 15033958556) (lf 15033958556)) (node (lf 8634058124478159274122) (lf 909817289648832548) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 3162383) (lf 1026930672914726936))) (node (node (node (lf 1597603) (lf 1117009267900710964) (lf 1597603) (lf 1597603)) (node (lf 95119232770189) (lf 1071938084301602824) (lf 95119232770189) (lf 95119232770189)) (lf 9224371956933029609626) (lf 3178833)) (node (node (lf 1433735) (lf 1053952276853243976) (lf 1433735) (lf 1433735)) (node (lf 105015642742935) (lf 7231799293808627335180) (lf 105015642742935) (lf 105015642742935)) (lf 1108016365787996386) (lf 963856091224653852)) (node (node (lf 31337759285257) (lf 1053967672163516516) (lf 31337759285257) (lf 31337759285257)) (node (lf 117111747322053) (lf 6125057705276382412822) (lf 117111747322053) (lf 117111747322053)) (lf 2040053) (lf 123159664713814)) (node (node (lf 8338730055520019054755) (lf 138004682457114) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1062970472097415308) (lf 909820588183715882) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 3408153) (lf 1053967664244621336))) (node (node (node (lf 10000375941) (lf 963875885588070454) (lf 10000375941) (lf 10000375941)) (node (lf 16040468655) (lf 792723703497785352) (lf 16040468655) (lf 16040468655)) (lf 123710025195735) (lf 3375461)) (node (node (lf 1812111379) (lf 1008918480139419720) (lf 1812111379) (lf 1812111379)) (node (lf 32439015923739) (lf 127552744521740) (lf 32439015923739) (lf 32439015923739)) (lf 199018786078794) (lf 963869282075574283)) (node (node (lf 120407060603027) (lf 1130493675550572552) (lf 120407060603027) (lf 120407060603027)) (node (lf 179226167279682) (lf 882787994900561942) (lf 179226167279682) (lf 179226167279682)) (lf 136905708437736) (lf 15704612970)) (node (node (lf 15369412773) (lf 138000118251562) (lf 15369412773) (lf 15369412773)) (node (lf 14698602707) (lf 909831583300042808) (lf 14698602707) (lf 14698602707)) (lf 3326245) (lf 8412670146501176623132))) (node (node (node (lf 1188989885655154697) (lf 119858981978166) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 3557187619) (lf 130853695979528) (lf 3557187619) (lf 3557187619)) (lf 15504023779) (lf 3187075)) (node (node (lf 46732801155093) (lf 128656283091016) (lf 46732801155093) (lf 46732801155093)) (node (lf 105565935550638) (lf 1071941383641841684) (lf 105565935550638) (lf 105565935550638)) (lf 15906726093) (lf 136351656796214)) (node (node (lf 14832345237) (lf 137998104985612) (lf 14832345237) (lf 14832345237)) (node (lf 12175256454401242972170) (lf 7453250302382673575962) (lf 12175256454401242972170) (lf 12175256454401242972170)) (lf 3318163) (lf 1035926877187244056)) (node (node (lf 11879637129) (lf 138003608223800) (lf 11879637129) (lf 11879637129)) (lf 121510330671253) (lf 3424565) (lf 112161729380396)))) (node (node (node (node (lf 1138821) (lf 981883680853540916) (lf 1138821) (lf 1138821)) (node (lf 1053937981860438154) (lf 630578718380752904) (lf 1053937981860438154) (lf 1053937981860438154)) (lf 123159665344712) (lf 3195205)) (node (node (lf 7526974222789667537028) (lf 136353132675130) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1098981675319459988) (lf 6272559594774731063308) (lf 1098981675319459988) (lf 1098981675319459988)) (lf 9003074085041039229124) (lf 16644136984)) (node (node (lf 47832447000599) (lf 136354475982934) (lf 47832447000599) (lf 47832447000599)) (node (lf 55530505183301) (lf 127553281392660) (lf 55530505183301) (lf 55530505183301)) (lf 2007219) (lf 1026930675532202056)) (node (node (lf 2617548835) (lf 1130507970141470742) (lf 2617548835) (lf 2617548835)) (node (lf 5167947789) (lf 7453250308979743342630) (lf 5167947789) (lf 5167947789)) (lf 3293455) (lf 954875276826345496))) (node (node (node (lf 1409359877) (lf 15033860148) (lf 1409359877) (lf 1409359877)) (node (lf 130304007577741) (lf 792716006916276232) (lf 130304007577741) (lf 130304007577741)) (lf 14832853205) (lf 3375445)) (node (node (lf 1187857) (lf 14362869846) (lf 1187857) (lf 1187857)) (node (lf 855784546461073558) (lf 6272586616372495335436) (lf 855784546461073558) (lf 855784546461073558)) (lf 1108016365787996326) (lf 136349911965724)) (node (node (lf 1269787) (lf 2031840) (lf 1269787) (lf 1269787)) (node (lf 125908377247941) (lf 7453223278585886048278) (lf 125908377247941) (lf 125908377247941)) (lf 2023543) (lf 125359359058020)) (node (node (lf 10773132750418740527108) (lf 1130514568150859812) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 130856783569098) (lf 7453367404769078444074) (lf 130856783569098) (lf 130856783569098)) (lf 3195163) (lf 15704342552))) (node (node (node (lf 13221666949) (lf 8486403093894271664182) (lf 13221666949) (lf 13221666949)) (node (lf 12819226791) (lf 747672308692598792) (lf 12819226791) (lf 12819226791)) (lf 1008928926708973774) (lf 3539301)) (node (node (lf 10403094675) (lf 8634031099575349706824) (lf 10403094675) (lf 10403094675)) (node (lf 12953559221) (lf 1044946173620207628) (lf 12953559221) (lf 12953559221)) (lf 131407546245323) (lf 12080701492)) (node (node (lf 119857170497674) (lf 134699301666824) (lf 119857170497674) (lf 119857170497674)) (node (lf 598085) (lf 7453340372176197894166) (lf 598085) (lf 598085)) (lf 2056413) (lf 85765799510040)) (node (node (lf 8412526040113556504708) (lf 1130525563669954602) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14698569875) (lf 127556502716472) (lf 14698569875) (lf 14698569875)) (lf 3260711) (lf 116558702215196))) (node (node (node (lf 221195) (lf 8634103147273783115830) (lf 221195) (lf 221195)) (node (lf 12148170899) (lf 999873890375630856) (lf 12148170899) (lf 12148170899)) (lf 15772475619) (lf 112159246352395)) (node (node (lf 83418980732527781374738436) (lf 119860458373196) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12953575601) (lf 7010501419716539875348) (lf 12953575601) (lf 12953575601)) (lf 15906480301) (lf 116553870163979)) (node (node (lf 8117414155484147122316) (lf 138004682342412) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 120410416455883) (lf 999883785980280858) (lf 120410416455883) (lf 120410416455883)) (lf 3178761) (lf 100059450884120)) (node (node (lf 15637815461) (lf 1103492972131467326) (lf 15637815461) (lf 15637815461)) (lf 6376054807) (lf 3359031) (lf 1117010366875484204)))) (node (node (node (node (lf 1204359) (lf 1035933479491911732) (lf 1204359) (lf 1204359)) (node (lf 24741897609229) (lf 5682263782215928414216) (lf 24741897609229) (lf 24741897609229)) (lf 136354475966664) (lf 3211591)) (node (node (lf 253969) (lf 1035944469373550650) (lf 253969) (lf 253969)) (node (lf 31339772698647) (lf 7231790286609372577804) (lf 31339772698647) (lf 31339772698647)) (lf 9003074085041038983332) (lf 810733704162213916)) (node (node (lf 118209782145171) (lf 128657222615126) (lf 118209782145171) (lf 118209782145171)) (node (lf 97926681079912863791333380) (lf 130857454174228) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 2023603) (lf 13422878792)) (node (node (lf 11476967587) (lf 1130493676758532122) (lf 11476967587) (lf 11476967587)) (node (lf 130305886871693) (lf 882796790993584166) (lf 130305886871693) (lf 130305886871693)) (lf 3195157) (lf 1053958868151468056))) (node (node (node (lf 2483134469) (lf 918834384642457654) (lf 2483134469) (lf 2483134469)) (node (lf 8707709976289488486564) (lf 8191029983444245594120) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 15101305037) (lf 3490133)) (node (node (lf 9731940489) (lf 1835200) (lf 9731940489) (lf 9731940489)) (node (lf 1107989974220062870) (lf 747674507715854348) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 136904835915977) (lf 963864887317676076)) (node (node (lf 32437673615379) (lf 16644866148) (lf 32437673615379) (lf 32437673615379)) (node (lf 8412670172896167502018) (lf 1071947980845924374) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 16712130791) (lf 1835019)) (node (node (lf 12148056227) (lf 138000521805862) (lf 12148056227) (lf 12148056227)) (node (lf 5839167571) (lf 111062486171704) (lf 5839167571) (lf 5839167571)) (lf 3326235) (lf 8486313007608072929308))) (node (node (node (lf 1237127) (lf 7822338321638029361206) (lf 1237127) (lf 1237127)) (node (lf 106114751783085) (lf 792727002032717832) (lf 106114751783085) (lf 106114751783085)) (lf 122610177982670) (lf 3285391)) (node (node (lf 12013723795) (lf 117661166649416) (lf 12013723795) (lf 12013723795)) (node (lf 12685058205) (lf 675621311724306452) (lf 12685058205) (lf 12685058205)) (lf 131407411765419) (lf 918834388870463542)) (node (node (lf 1279038238836817932) (lf 1130514566271811592) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 15638012101) (lf 1044942875756363798) (lf 15638012101) (lf 15638012101)) (lf 1810621) (lf 1053928081825431576)) (node (node (lf 12282290339) (lf 138001461411902) (lf 12282290339) (lf 12282290339)) (node (lf 186922681647124) (lf 130856782643256) (lf 186922681647124) (lf 186922681647124)) (lf 3244331) (lf 15033663516))) (node (node (node (lf 1269899) (lf 128655075131446) (lf 1269899) (lf 1269899)) (node (lf 1482805) (lf 7453340364479616499720) (lf 1482805) (lf 1482805)) (lf 15772442787) (lf 98965375057944)) (node (node (lf 117110136283283) (lf 8634040113371674230868) (lf 117110136283283) (lf 117110136283283)) (node (lf 565315) (lf 792727002838024212) (lf 565315) (lf 565315)) (lf 131407344877774) (lf 15033524282)) (node (node (lf 4228112407) (lf 138000521658388) (lf 4228112407) (lf 4228112407)) (node (lf 129207314784459) (lf 8191264180520473935898) (lf 129207314784459) (lf 129207314784459)) (lf 3293449) (lf 116553870163992)) (node (node (lf 127555161342116) (lf 1130525565414785092) (lf 127555161342116) (lf 127555161342116)) (lf 122609976631447) (lf 3211577) (lf 15033794604))))) (node (node (node (node (node (lf 548869) (lf 7379517383576880857140) (lf 548869) (lf 548869)) (node (lf 58827831877675) (lf 16846274792) (lf 58827831877675) (lf 58827831877675)) (lf 15101255881) (lf 3473723)) (node (node (lf 80999653353768227677749252) (lf 981894675969933370) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1387139475112869908) (lf 1044946173351772168) (lf 1387139475112869908) (lf 1387139475112869908)) (lf 1603336999258325028) (lf 112159514787864)) (node (node (lf 810733704834072708) (lf 8634112170965712289876) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 15235326147) (lf 882802293920530452) (lf 15235326147) (lf 15235326147)) (lf 1076488969238724782) (lf 1572875)) (node (node (lf 15101075601) (lf 1130525562193559572) (lf 15101075601) (lf 15101075601)) (node (lf 8634004080183119200394) (lf 7453250307880231714852) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 3260685) (lf 918844280247222296))) (node (node (node (lf 1597579) (lf 112162266251316) (lf 1597579) (lf 1597579)) (node (lf 103915728511147) (lf 7231790284410349322248) (lf 103915728511147) (lf 103915728511147)) (lf 122610245001371) (lf 3162443)) (node (node (lf 1695889) (lf 1835066) (lf 1695889) (lf 1695889)) (node (lf 93696104703966975552176150) (lf 5682272791614206427148) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 131407277777063) (lf 900805696709787676)) (node (node (lf 13745439023113) (lf 128657491050586) (lf 13745439023113) (lf 13745439023113)) (node (lf 117111747289283) (lf 7453178242589612261398) (lf 117111747289283) (lf 117111747289283)) (lf 1859763) (lf 123159530496084)) (node (node (lf 15235080355) (lf 1130507970409906202) (lf 15235080355) (lf 15235080355)) (node (lf 1062962225558880396) (lf 7453340380972290916390) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 3277079) (lf 14630469656))) (node (node (node (lf 10000343173) (lf 12214288438) (lf 10000343173) (lf 10000343173)) (node (lf 11879702699) (lf 7231817306008113594376) (lf 11879702699) (lf 11879702699)) (lf 8265136760400524181660) (lf 3211615)) (node (node (lf 1450129) (lf 136355146891370) (lf 1450129) (lf 1450129)) (node (lf 171527639580696) (lf 909823891147931660) (lf 171527639580696) (lf 171527639580696)) (lf 16712016073) (lf 954862082686615563)) (node (node (lf 85232590831888008332066826) (lf 1130484879457419272) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 8412670172896167501956) (lf 96767090032662) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 16577650871) (lf 15436144742)) (node (node (lf 11611185285) (lf 1130525563401519142) (lf 11611185285) (lf 11611185285)) (node (lf 14698586323) (lf 999910179762585674) (lf 14698586323) (lf 14698586323)) (lf 3227941) (lf 963856087936090140))) (node (node (node (lf 9740205143287027277828) (lf 8043744286519220420662) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 1466419) (lf 96766150508552) (lf 1466419) (lf 1466419)) (lf 7181475939) (lf 3539315)) (node (node (lf 1220629) (lf 125357748158536) (lf 1220629) (lf 1220629)) (node (lf 106115691372719) (lf 6051225691885624573972) (lf 106115691372719) (lf 106115691372719)) (lf 9224435015574619766954) (lf 1026920779927552054)) (node (node (lf 86322065875085) (lf 1130485979237498892) (lf 86322065875085) (lf 86322065875085)) (node (lf 1663051) (lf 7453232287984164061210) (lf 1663051) (lf 1663051)) (lf 3227907) (lf 98959939239960)) (node (node (lf 11879637157) (lf 16846274736) (lf 11879637157) (lf 11879637157)) (node (lf 14832804037) (lf 1071967774739873854) (lf 14832804037) (lf 14832804037)) (lf 3522861) (lf 8486322023603420708908)))) (node (node (node (node (lf 548899) (lf 8486322028001467220020) (lf 548899) (lf 548899)) (node (lf 10994736881380117200906) (lf 6124949611188743929864) (lf 10994736881380117200906) (lf 10994736881380117200906)) (lf 16711950549) (lf 3309887)) (node (node (lf 95118293049477) (lf 963882476215304250) (lf 95118293049477) (lf 95118293049477)) (node (lf 1098981675319574692) (lf 5682263784414951669772) (lf 1098981675319574692) (lf 1098981675319574692)) (lf 130307766132933) (lf 117653515730955)) (node (node (lf 7822230220957683957892) (lf 1117012568717344854) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 46734412128323) (lf 882786895388934164) (lf 46734412128323) (lf 46734412128323)) (lf 1666396739890462770) (lf 963880280480464968)) (node (node (lf 123158188490896) (lf 1130496975025029142) (lf 123158188490896) (lf 123158188490896)) (node (lf 1679437) (lf 127554355134500) (lf 1679437) (lf 1679437)) (lf 3211535) (lf 1053952271081603096))) (node (node (node (lf 7158066364012550996100) (lf 116560312827956) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 97318390243469) (lf 5682272789415183171592) (lf 97318390243469) (lf 97318390243469)) (lf 9224362949183415074970) (lf 3211601)) (node (node (lf 1695879) (lf 13423345736) (lf 1695879) (lf 1695879)) (node (lf 135802505322663) (lf 7453160222693544607756) (lf 135802505322663) (lf 135802505322663)) (lf 9076870068535266394278) (lf 963856091493089308)) (node (node (lf 1261038683667218452) (lf 15302656100) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 125907840344261) (lf 792723704437309462) (lf 125907840344261) (lf 125907840344261)) (lf 2007269) (lf 14362402902)) (node (node (lf 1351717) (lf 134701180715044) (lf 1351717) (lf 1351717)) (node (lf 14966972619) (lf 999892582073303082) (lf 14966972619) (lf 14966972619)) (lf 3490073) (lf 15301640216))) (node (node (node (lf 11074117765) (lf 1035933479626129462) (lf 11074117765) (lf 11074117765)) (node (lf 11745452199) (lf 738665109437841416) (lf 11745452199) (lf 11745452199)) (lf 123710025195727) (lf 3424613)) (node (node (lf 1812127763) (lf 112163608428616) (lf 1812127763) (lf 1812127763)) (node (lf 1414164371814629418) (lf 130851279405068) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 199018786078762) (lf 1035926879402246196)) (node (node (lf 85772310036618) (lf 1130494775062216712) (lf 85772310036618) (lf 85772310036618)) (node (lf 179227241021506) (lf 909809593067438102) (lf 179227241021506) (lf 179227241021506)) (lf 2056427) (lf 2031751)) (node (node (lf 15369281669) (lf 1130507971483648042) (lf 15369281669) (lf 15369281669)) (node (lf 14430134467) (lf 127556100014136) (lf 14430134467) (lf 14430134467)) (lf 3162407) (lf 8486457122796149047324))) (node (node (node (lf 13490004101) (lf 1035951071812173878) (lf 13490004101) (lf 13490004101)) (node (lf 3959873587) (lf 855758700152291336) (lf 3959873587) (lf 3959873587)) (lf 15772459235) (lf 3219847)) (node (node (lf 46732801187861) (lf 16644636744) (lf 46732801187861) (lf 46732801187861)) (node (lf 12819284142) (lf 6272631656766815633428) (lf 12819284142) (lf 12819284142)) (lf 15906726061) (lf 12214919222)) (node (node (lf 12684861581) (lf 1130507969470382092) (lf 12684861581) (lf 12684861581)) (node (lf 12175328511995280900106) (lf 1071950180137648154) (lf 12175328511995280900106) (lf 12175328511995280900106)) (lf 3350935) (lf 1053941275965161496)) (node (node (lf 15637815463) (lf 16443572280) (lf 15637815463) (lf 15637815463)) (lf 9003002017000365523092) (lf 3473717) (lf 1008922876306948140)))) (node (node (node (node (lf 1204357) (lf 1053941275965210676) (lf 1204357) (lf 1204357)) (node (lf 1053936882281627786) (lf 7010393326728413020168) (lf 1053936882281627786) (lf 1053936882281627786)) (lf 136354475983060) (lf 3227973)) (node (node (lf 7527046280383705464964) (lf 13690830906) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1499191) (lf 792714907673067532) (lf 1499191) (lf 1499191)) (lf 9003074085041039229092) (lf 1105944)) (node (node (lf 10256632915856673923090) (lf 15034138710) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 55531042054213) (lf 130851816275988) (lf 55531042054213) (lf 55531042054213)) (lf 2056439) (lf 1035937874786959432)) (node (node (lf 2885984291) (lf 1130514567211335702) (lf 2885984291) (lf 2885984291)) (node (lf 121509793849541) (lf 96768163774502) (lf 121509793849541) (lf 121509793849541)) (lf 3326223) (lf 123158993141784))) (node (node (node (lf 2483101701) (lf 126455917625396) (lf 2483101701) (lf 2483101701)) (node (lf 103915460010125) (lf 675614714654539784) (lf 103915460010125) (lf 103915460010125)) (lf 14832853197) (lf 3391829)) (node (node (lf 1140957193) (lf 14631305306) (lf 1140957193) (lf 1140957193)) (node (lf 1107989974220161190) (lf 693631312187310092) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 1108016365720846502) (lf 819749699509993516)) (node (node (lf 17044376608787) (lf 1117019166726733924) (lf 17044376608787) (lf 17044376608787)) (node (lf 117111747289221) (lf 747680005273993238) (lf 117111747289221) (lf 117111747289221)) (lf 7986798679) (lf 126458870685798)) (node (node (lf 10773348923200854310916) (lf 1130525563267301412) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 630857) (lf 8191264189316566958122) (lf 630857) (lf 630857)) (lf 3244315) (lf 2031640))) (node (node (node (lf 13221798021) (lf 8633977046484216512566) (lf 13221798021) (lf 13221798021)) (node (lf 16040452263) (lf 7231871349203642138632) (lf 16040452263) (lf 16040452263)) (lf 123160269373654) (lf 3359083)) (node (node (lf 12013707411) (lf 116561655005256) (lf 12013707411) (lf 12013707411)) (node (lf 12953559213) (lf 5682272796012252938260) (lf 12953559213) (lf 12953559213)) (lf 130307900334283) (lf 12080021515)) (node (node (lf 1286173) (lf 137997836550152) (lf 1286173) (lf 1286173)) (node (lf 4899512329) (lf 8191210135125922136086) (lf 4899512329) (lf 4899512329)) (lf 2056381) (lf 900805692213133336)) (node (node (lf 161631833481250) (lf 138004682588202) (lf 161631833481250) (lf 161631833481250)) (node (lf 1744981) (lf 130855037599800) (lf 1744981) (lf 1744981)) (lf 3309863) (lf 8486466129995403804700))) (node (node (node (lf 352267) (lf 125356540198966) (lf 352267) (lf 352267)) (node (lf 12282388643) (lf 127552476086280) (lf 12282388643) (lf 12282388643)) (lf 15504007363) (lf 85763786211339)) (node (node (lf 83418980840614172431630340) (lf 15034056780) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12953559217) (lf 7231862348601457147924) (lf 12953559217) (lf 12953559217)) (lf 1067481769849749676) (lf 116557561364538)) (node (node (lf 2080595991) (lf 1130485979774369812) (lf 2080595991) (lf 2080595991)) (node (lf 129206509478091) (lf 127553684045850) (lf 129206509478091) (lf 129206509478091)) (lf 3211529) (lf 918834384642424856)) (node (node (lf 15637717129) (lf 1130514569895690302) (lf 15637717129) (lf 15637717129)) (lf 12618104422856248672278) (lf 3424567) (lf 117659287601196)))) (node (node (node (node (lf 1335431) (lf 1053947878001426484) (lf 1335431) (lf 1335431)) (node (lf 164929764409380) (lf 6124985639985762959368) (lf 164929764409380) (lf 164929764409380)) (lf 1794139) (lf 3227975)) (node (node (lf 148436083146762) (lf 981902372551442490) (lf 148436083146762) (lf 148436083146762)) (node (lf 65424767508503) (lf 7453151215494289850380) (lf 65424767508503) (lf 65424767508503)) (lf 1892455) (lf 819740903416971292)) (node (node (lf 100065692762246) (lf 16644751446) (lf 100065692762246) (lf 100065692762246)) (node (lf 97926681115943859833552900) (lf 6272586621870053474326) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 2056419) (lf 963882479503720524)) (node (node (lf 12013838499) (lf 1130494776270176282) (lf 12013838499) (lf 12013838499)) (node (lf 121509793800333) (lf 909818389160460326) (lf 121509793800333) (lf 121509793800333)) (lf 3227925) (lf 136353669611544))) (node (node (node (lf 4630618117) (lf 963870381587251254) (lf 4630618117) (lf 4630618117)) (node (lf 8707655931444491223180) (lf 1044917586049024008) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 15101304989) (lf 3539285)) (node (node (lf 1187981) (lf 1053967670016032868) (lf 1187981) (lf 1187981)) (node (lf 9076653868811560468630) (lf 7453232280287582666764) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 16712016103) (lf 963864887586111532)) (node (node (lf 50029859659795) (lf 128658296356966) (lf 50029859659795) (lf 50029859659795)) (node (lf 7822338331541218279556) (lf 792727002972241942) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 16712130775) (lf 1835147)) (node (node (lf 15369281699) (lf 134701314932774) (lf 15369281699) (lf 15369281699)) (node (lf 6107603027) (lf 15570698296) (lf 6107603027) (lf 6107603027)) (lf 3375389) (lf 1116991674103791644))) (node (node (node (lf 1368199) (lf 7896125297933001785398) (lf 1368199) (lf 1368199)) (node (lf 12953460911) (lf 765686707202113544) (lf 12953460911) (lf 12953460911)) (lf 1843423) (lf 3482023)) (node (node (lf 14161207443) (lf 8412697192288196706376) (lf 14161207443) (lf 14161207443)) (node (lf 12684992669) (lf 7231799298206673846292) (lf 12684992669) (lf 12684992669)) (lf 129207851638955) (lf 954863185889493046)) (node (node (lf 156132597465100) (lf 1130525561388253192) (lf 156132597465100) (lf 156132597465100)) (node (lf 13490495625) (lf 1044957169407737878) (lf 13490495625) (lf 13490495625)) (lf 1126034063100707004) (lf 136349911056408)) (node (node (lf 12282355879) (lf 134703731834954) (lf 12282355879) (lf 12282355879)) (node (lf 1531270608053633044) (lf 15973810232) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3260715) (lf 128653330300956))) (node (node (node (lf 1400971) (lf 16644489270) (lf 1400971) (lf 1400971)) (node (lf 31339638579237) (lf 7453367386077380771848) (lf 31339638579237) (lf 31339638579237)) (lf 8634112179769926238370) (lf 100064886702104)) (node (node (lf 99516339626117) (lf 117661971955796) (lf 99516339626117) (lf 99516339626117)) (node (lf 5033730115) (lf 765693304271880212) (lf 5033730115) (lf 5033730115)) (lf 131407344877742) (lf 128652189450298)) (node (node (lf 6375596055) (lf 137998641856532) (lf 6375596055) (lf 6375596055)) (node (lf 129206509461699) (lf 1044946174559731738) (lf 129206509461699) (lf 129206509461699)) (lf 3326217) (lf 119852807700504)) (node (node (lf 127554490237064) (lf 138004682801220) (lf 127554490237064) (lf 127554490237064)) (lf 135804653068439) (lf 3227961) (lf 126455380754476))))))
set_option maxRecDepth 524288 in
private def p21779 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d466946178cd2185a312c6110c4908a603d854f0452085266ac24d0a05334e17181450c1e19242dd4c85990a027a630c2cb013e31840a24cd180fe1e72667c54f00fe089410b4cc7816e331a666c12712fd331e0438067187b15e42c24bfb819e045a4e6c5570aa6153c12282431363091c10c479d8a9e1e724d2c65d0bbd268631986110b1516262f086490b111f4603d80c1045e32723cec1a3049e08623aec75d01d203b43e8475d8f3a03bc3ae499d8c9215aa4bec09f187a019a2cac595013d25b64d38c3f132924ee4c58cb912ed19c64c98c3f134918de3388636919309ac143476384d60b4214fc29f1276155c17c88c8853f24ec14f89a3198a155c2a9854f00fa30fc65c8c2d0052086463b82410ec626444be812913b524ee14f854f1192098440048c98a9e232214fc29f17f521f614b88118cd2174c621474d83ce0ada3a5cc950bef127c27e429f8a46145c2a7829f198a1d2c61f85f68e97331c14f45f785de0aec0f184ff18d90a8e1358284853f0a7c3a58cd1134d0a7e3a588110c0a19ac2fb829704de21f461f874d132a25b44f4829f12760a8a4b6c2970e9a30fc4ca881f853a27a2151c2970e9a270c151881f1366079c4ee481f985a148c2ab8511035e0a3c14b874d0a9e03544c08283103d24ee14b874d00fa086c2ab854f13d20a7417c89c304be079c63b8215136625bc10e89ce90fb0a5c3a589a70e9b3314177474b8436153c43e893b052e1d343a5896d1342085c01481a3133e0a8408f898a92db153c3a6821b187e25b410b8029185925b64c7829b139924ee43e82e1199e30fc49d4811999a0b8443e82d304de09ac49d8c3f00fa155c28885510a46145c2a782b910220a4406a81549277086c2a789a100fe085412389a290fb25b44d882e10a9e21f4669899d1346155c28885230a3e145c2a9854f056e0a3c0f78839092e06cc49d4cd385c2148c28b82b703ce268a4d8c96d0a9e23244d882e10aae0be44d281e70532267a4d8c5110a46147c2a9854f133a305c41c81b31276125c261894292db0b84291854f19a6232466a8c171072153c63b87b5058225b410e89b099ab153c2ab85110a2e0be40fa854d1285334e1708cd1987e333e29185170a9e0ae443e4ccd8aae1444291854f05a209ac41c82911972269c663ccc5198d332e10e89b303e62772664c07d0aa200cc01a896f130203540b38152998f0bac17a89a2998b09646364c39817e30e24afc95f1295330e1d985029983153c2814cbf850606d265ec49f09fd32ee18080108b9f02f42e74cb981aa30b265bc54f09fd32a61358ca8996b164c04f4c5f813e317c2ed45d98cda1762659c09f1912310a658c6690ba532be09381168af319a42bc4cad813e322c08d4cab8aa20fc41fa845d138d32a614281a705a1180e3398602994f011c6074ca5806a0192651c5230a2e0aec1774ca18cde160a64fc2971885313e242850f189e193264ec04f0125326e33785da991332242e94c99813e0224642c58d0cda16022e7c07b008a024a2b7c045008e05d22b6c625013e15bc2cb45638b9e175c2b1856d0aea188c6424c698ba605ec6344569813e16342c885630ad215d430f8c85990a01a264bc6690c3d08b61168214992b06640ec4c9382d20622648c0290431272e2a781d71886064c4e58251043130fe03e8c3e991f01940018116991b19a42d24c8b8b4a32263348590990f05dc0bd8998990b001c1a74c8380ea01dc4d04c3980f605a461c4c81850604a416181170bf6168633685a098ff019463ec09f187b30f42ba4c7b8cba16e2628cc510b9d31e60bb811698ef058c62b4c75806a04b40324c738cda173a638c66f0b6931be120824500fe09440ce821898db316c4f34c6b8b4a31a62b48c678b22027a5fcc38f0aa20e6c4ff82fd06aa319450283af08ba0fc45fc461b8cda186a632c17b18c7027c2c685630c5a0ee2630c5b518bf19bc2c74c5d8b1e027a62dc24b18b30bd41754c578aa2054603e8150986f148c28b805d00be0aec61b45a78b4e19742ea4c55822e0194629c5a118a319b42ba459d8cde1672627c6730cc131362a78c4780fe311a625c56d0bad31262eb809f0ada165261fc551187d311e1288214988b01f461f4c438332075a620c45f08b130fe06d8154987b19b42c64c3b8ac6163404f4c39809a024a61bc0ad05dd30d605282ee985b15442fcc07d02a915ce2b985f8834f30b430141a5834a069c2954c338276056a2f5c6710bd530c62998271052130be0cf802e8beb19cc2fa4c2d8ce617a2615c3bf07b9198e331850e8c7317042d7c66b0c7115c62b885ae8c6b18d4321c6730c85190631a86730c8130a62f885710c7a0f72613cc230a5530962e085ed8cd617b2611c029005611fa610c2d90abd307e1288210983b0ef41ed4c1b802e00ac19f421380fe06741288212983310f40c54c178a660b541474c1581a6041a609c2d70abd3046053818a981f016c0618070981b1884605c65d0b4d068605580af005d067e0cf81a10a5530260618188980f0ecc0594c05887a0ea2601c0c303153006061805b06be01c25ffc0d302112ff621e83ac97f7153c4544bf9869a2fde1dc861b0cda18b25fac24d0a09257e4ae842112bd2fce222855e97e3068c1084bef887a157a5f6c36908492fae1e483cb005d2fa60d1824f03c9) (ReplayFast.packedGroup 6 0x26d61ac89b498cb164c1ac83b3015e01d40bc809f0b2219a430f858f0cde16d409f8ced0596052c064800d019e0d34632899a99db01d40bc879d013d33ae06380b299af052c001806893ff027c2c6866d0aea01a40028c48910f031c0c545938b2608244fd8593041204fc03a81350aa2153c0bc809f018e221c040838d004202cc1238cd6910f04fc675858f0cde18a41ac80750aa2280c3ce836d05960e44503888706ba27fa675c301140526d61a682fb06022fe450145938b2627e40bd89fb016201d42a783b113ee15b465e896a8c5b25bc11489ce8b2701d40bc89b5076a027c2c983f119d633fa2c9c5910cd2187c2c6866d0c5a02ac1ac85510a9e164c1a649b582f201d44da809e99d702bc645c5230a2e0adc09249b5876202c42a7858f0b2219bc33485b50c3e18bc65e88968c5f05e409f8075001a0c040a582cb136908b604f8c8b023104fe317822d027e095c4fd413f8aa204fc317845d07e208b44fd862386b2330412c8253139e270c0cc8623069a0bec1808bf913ed188e2a786230c92175c2fb81d899ab0ab41774bf98aa2153c502c081071927f610489fa8c5f08b409f860d876627ea2c1c033072602242c1866f0c5e18324dcc05f049202ca3a5c9d7045225d2116c0bb0aa204fc11683af0102153c1c4838f02f201d404f858d0cda18b430645db86b60ee212bc54f04ad08b609f854f045a176c50183b304ad08b6116807502f2027c2c886690ba604fc2a789b9140627141d9874a8bb708b403a8179013e1644334861f0b1e19bc2ed85b50b1a19b43168575059604fc2a8854f19da0d64306834d071e0da41c983f119e21bfc106845d0436029c1d9809712e926e6116807502f2027c2c886690c3e163c33785db0b6a1634336862d059604fc676855106b218341a6836907e2083c22e819907662722306c359077108b60bc813f00ea08b42a883af0102153c1c682fb0ada154422e83f10c1908b609f89fd1406275c0bc8075013e16342c8866d0cd215d430f830106b201fc2a8854f069a01a41f88033006e11744ba89b9016208b23cec5910cd2174c4eb807f0f3a27242a78c55048e065410c81d7003e00a414b82a1023e266a12bc2570a0527f60bc8075013e1644334861f0aa20ecc22e83f1136a0c04306c359069915a61d982098a9e335209fc13f04122812114c2470451082609f820913fa27ec0bd8075059615a412489e68ad302ec2b4459385f633d41c54569813e164c32e860d0b1a19b42ba805f06b20b9414b8569093e07940cd89b9006e01a22b4c3590ad127f609f89fb027e08240bd8075059602ec4e4809f0b26197430682e5053227c24fdcc6d13f5082610480810aa2153c4fe80b119f127f605d813f041205ec03a809f0b1a19b42c0808100ea15442a789d7042a086410d802d033a0e2c4dc838f17f200dc0458974895b07bc2564209884204fc5014141993e0bba09fc5510a9e050409f808107620e3418189fd00720d5c1044cbb8af21772104c0750176330412c89f902f233ea09fc14100ea153c05d813f0162095c12c8253138e27e44ea819902f2082209fc54f027e140a4b5c301112f0d641a7413f8282280405d854f01560c041ac896b13f20bbc14b813f13aa225c64382ad138e310c65e8562912f0d640a08a010602153c44b80bb00ea15b209fc2ef052e0bac05d80750a9e1e7410c89c7032606744db803700d215d43368561002204fc686496b86b20c0405d80750a9e05e404f85910cd2187c44bccbd069d050e05b896a8283050412b80b1015210840bd80750aa2153c0a18cf90a9e271405d8199041317dc62441419a1e050c65d842102f6050403a854f19fa033c05d809f0b1a163c336866f0aea16d42ed81450a0602ec05580a706b233ac44b8208997705040a18d0f0a9e140c03a8421017605ec04f85910cd2187c2c7866f0bb616d42c6866d0aea017405580a706b233ac1048897028a0324006834d18cb0fc4090489782ae15542a9821b112e024c04c80510745225e2aa8553075225c40428896828705ec68041418282050c6328cbb13f2316c4f14d03990a021a632c0750aa2153c681808107620e241c78c649a1f0ec46604d039a0610844fb8c5b13c1343603a8d0d19662752686c54f00fe085413089e2997701d42a782cb13aa01fc1298d05043228040c9819d136e00dc05d809f0b1e19bc2b28cba9a170ec42814d0984b2140a683c0bf0165341603f854f04a60864016855107620e32681c2cb0282340621080750aa2153c4da8081076233e61c4838f19f126d62a789d300fe094c05d89b499f301d4632c0bb06b231924dac21906b206744da809f006e33e267fca0507ea266a2cbc597013d33f64cc8421132d159e334856699af154466b88a299f7027c67cc58d0cda33de2ba806899eb0e3c1dc4cf3824e0462678c03100d133be2bc863099db0b2c006800f02960dac1074ceb800a01a2674c199189331240ec4ce599ca027a45bc551116d339e16582e2991f00dc0324c89893e141a62ac9d7199e26e22d4c5a90c92175c0eb800b000a31522d4c57d0b52323a0edcc8903b533962c98ce38cba1832670c9dd0542264266fc24b05dd3376067817700ee0b2c150814517f632342db4cdb8c92178266bccd71359333e0ce8cce99b301741fd812099af0b2c4eb4cd382f2)) (q (ReplayFast.packedGroup 6 0x10044d583f510d50e360a1838d0a46145c15f85510a4215a4200856d095a27dc4e189f9132a0fd4210881f10cd12b629085170ad21004165858d19fa12b44e28a0105420fd441f458d8aa2210444f877f022a160e4c68299132512b62aa85530a9e33f421089c70542210c1b4883d075212b41d1456d8a46145c15f813f0aa2253c4a4895912be164a1c6c5230a2e0afc4e789d31376263c150898f0aa2145c2908569080227541fa842110cd0dae12f80b28287050c12bc25704110bae15b811e84af07e45034209827e25820a1c209049a04fc28f85170a9e050c12b894a82870ecc175805d0aae1444291851702860dac4fc89c705960adc4f6811f05320324069877519a6261c14880e91009050e4fb89c5071a050c225c8110c150e360a18ce686d70bac641842106d619bc323838d07e2112a1c6c05d19150dae2108629071a0dac180836d07260e444b789f3095b0114600438d884204fc2a8860d12b10dae21085510c190bae4eb824d027e254428f85170a9e095e0fc8249896613fa0a1c9c5053227aa09fc38d0492095c636836b00fa095402f8c5705d60bbc0c180b307660ab409f899102fe278a09fc13f04ae09242568c6c827f092409f836b18b6050a09fc249071a09542a8836b00fa055465c80c9027e027c03b80790c4504fe124825505de0a5c2c685910cda19a42ba85a5027e045c0958ccc827f092412a82ef055a04fc49d8c750ce10e36124836b198a30fc651824886d715b412bcc5b049309244ee824906d60e344f383b104ad0e36124836b095a153c2a880810b06055401589990719160e31784ad827e0ec45fc802b185a268a1b5c36b049212b4668862f187e050c4e5862f0aa201f40aa80d5187e160c4e98997130a01dc01a812718fd160e03c8c5702ae160c4ba44ad86d618bc25689990ba512b6124836b0c5e154403e815501aa03240148c3f028612b4620836b049218bc03e8c3f028615440aa802901920354256879d013e164433485a512ee0dac124862f187e154403e81550192050c2fb479d80f2280a2fbc9e119c226444de8079195912b62a780b1043226221b5c36b04ae0dac2fb8c3f0ba609240a1855100fa055406a8cc104a612b44e28997130a0a8409385a88ba704fc2a88c410c3d050e63b8142895b0c0403c855100fa055406a80c9187e027c2c6858f0b2219b433786690aea15942d285d3095a1e744bbc98d12f232ac679479d8aa201f40aa80d5019230fc0cc8011006a25dc1508c42895b154403e815501aa30fc25645f7849215b609f89a286d702c4055855106d6055406a8c3f027e0ecc30f8cb7093e15b2256c97b131e049c652436b827e0ecc30f80bb016217dc4d4424986d627ec1b584ad12fa09243ce862e92fb12b42a88c4106d604fc30f84ad0aa202ec317807d187e05543ce80c901aa091c4c4479d8aa226d22b6c359017602c4055856d0c46265c4c28077006a049c4be44ad8a2e0dac3178c3f133202bc2a880ab02aa00a428f80b1095a1e724ccc0b10a9e02ac2a881550052086406a80c9187e26644e5c17d1335266605d898993ae01dc04f85910cd216944e4899b13120a84657497598ee25d2317c13f13590dae09f8551049a02ec1b589a700fa055400e8ceb027e25b44d3855100fa055406a8981024e33241d883b313ee27e4180899886d7153c1268503027e0ecc1d8836b0aa2145c290862f1352280461f899708020fd4488479d8a46145c15c81e48c5f04fc1d9861f017618ba1b5c0bb049a04fc2a8879d134e01f40aa801d19d604fc4b689a70aa201f40aa80d51302049c664829f07620ecc4fb836b13f126d603e8155003a33aa3cec54f049a02ec281813f0766187c1d880ab0f3a01dc126809f0b2219a42d2813f0aa217dc4d48a01187e05544cb80c901aa0fd4679898486d70dac4ccc35907ea019c4b5c34d112f186c2ba479d841202ec126813f01560ec41d986230c3e18be12685f68c4704fc2a8854f1352274c64881548c3f05f40c08999187e26aa2fbc54f197a15b603c856d12d504fe05d813e8b6b055c0c4459385960a84420413f8b26279c3ce854f1a121e7412b8551027e05e44fe845d07e2188a09fc79d06b201d42a785f7013e16342c785910cda19bc33485750b6a187c2e9813f0596270c4ff8c4300d201b424f8297000e141c1a680ad07e2045409289948bef1e741ac80750a9e027c2fb8d0504a6322431745f780ea153c4dd85f713fd1e762c9879d13cd04fe09f807519ad1e7644b80b107661e744fe8cd5190d1e761d883b3112e02c43ce82ef052e0ab41ac859300ea027c2c886690c3e16944da89bd93c60fd44c848978b26279c2c983b3112e05ec4f148978f3a164c03a809f0b2219a42e980b105de0a5c05589cb13791e761d880b100ea153c44b809e8b271e742c9824900be04fc2a880c70e6602ca3cecc5b0f3926d61a6800d0602046c4cb479d936a1e74678c17913f51e764da89fb00ea027c09f85510c1a1e724dac3b3136a27f60bc817b13f126d603a809f0762164c124854f112f32f4317c5910cd2187c2c7866f0b6a25ac44b862f13ed164e62d859283b7076c04f460d8596228a2c9c9b50b2618344fe4c658cde18a24dac59318ca26d2676c07f048e02ca4dac55108ba0fc4104807502f2027c2c886690c3e26d21c4c0810711) (q (ReplayFast.packedGroup 6 0x75a15ac2b50a3a0af232ec36303f9196e2ef8ce305c5176e05d85da8caf01cc663464f888a30620a2c0750289022e039808a841701dc105414780ea051a0a5c0750295021e039808686df01e41b7436d80f20db2044c0730111083e03b820e86e301e41b8414980ea0522325c66b0cc5189e335864e8bff19a42ff45c78cd2171a2cfc6690b3d158633685608c2719b431340d18c2603422f9c6130be5179e30985e68b63184c2d8463d8c9618f22e1c64b0b85194632f865a8c93197c328456b8ce615aa319c6730cad184630886328c33184430c45cb8c92172a300c65d0c01159633785648c2b19bc30a45c58cde1712287c6670a1d1666332850e8ad7198428740d18b320342008c56b002115962b280108ac31584008474b859605e417146f3819e31e2338c07f183d0e160408384813701ec04d409780f6025a24bc52f092d0a4e2998292870f02041c3438b81020e2a271c54f09c5079602f81e4843301fc10c421180fe084210ac07f0429191e03f8bf0842f01fc10b442b8aa210aa273c54f09cd10b62a8842c885f154421744298aa210a2092c05d024901c602d8070812b01ec04a409380f6024a04cc07b0131048e02e81228243017409044958a5e125224ec52f093912662978498893714bc24d43ef8a620fba272c54f09c913a62a784e889c3153c27042918a660a4214ac53305290a3e299828e8a9b14b42a6414f80fa053a0a9c07d02a510c62a884308c5f012c600462d80be2fa2315c13f12b918a609f89568c4704fc4a7461f827e25322f0c0450b7705a42dc45b3846e157a08fc11f1785160e2e981d4823f160c08f8b7117322eac563807502f20b2c0cc820f0bc219242dd85b28c1f31f4652460d9452056450d411f8b062dc45cc8bab0332017408f80170192034c289460b88f600ba2fbc0d30b251796276855e8baf17bc32f85e48b7302fc03d8095012606242dc84f505ae08f2289c0bf00f60b2c2ab8157012a024c0c5818909ea10f416b855f0a6614c4289898309ce1d7440b45d389e2157a2dcc0bf00f60254049818b09ea08dc5f745b38b2601d406480d3028a056458445a585b613d411e459380ba047a2c8c18107f62df22abc07702f20b2c2ab81448b1f0e34621458d82f20a845fd45839786160c5cc420d80ee01ec107820d032e086c64e8b8485cb33941724583871a15a65b880750ad22eaa2b6c45f031515a61658199041e159e40885dc8aaf083c4d285b88aab1924307444b82f2112c67345218aba0be228fc1770a230a742d4438d857e2cec14d8b9e857f0a8414c8b4e853f184431542578cda16ca08bc11713c2045c4ee8257187e045c2ab82f918ee04d4291851705720a7c4c885550aa6276c14d83a90a3d0556008899d0bad045e12b8c3f00fa04fc2a8811703ce07b44ac894912ae25340be829b18ae05540b080c91902251a124c02b0689045e12b8c3f026a01f409f85570a2215442918517057e31dc62b815502c200a42b6811712da25644e1896f1302273c0f98ccb13d20a444d989cd053a160a08bc07d0aa20554014856d0192315c0b080c718ee04d414f8c3f071a09242b4838d0aaa154c1d481170a4227ac4cb81291309092661f8135053e31dc62b81610ace07e412f8249140d160e14187e28adb153c4d841178aaa154c1d4852113a6265c4b8807702fa045c05c8c6a8ad3154403e81550192007409a829f187e15542a9824d01660ea41d9861f0a3e274c4cb8971140201dc2b6451f8a3e22da1c6c38d0b05159e09f85550aa2154c4a7895d1292251c4ab82a102521de41b483a90eed148645b899b06d2212c15089c88a3f0da4425438d85360a844e04257871a268c1c68257027e07b44a5438d84ae0e344ee813f0a3d0e3612b838d0a4207c44f2452183260e3612b838d03da08221c6c257027e0e3412b852103da0b2c063813f0ad201ec2c685670aa222022c6c5230aae14440f3828f027e255c4a6807b018e154413089b918720ecc4a3895f050620522b4c13f018e15542a88553128a0ea41c986f31122159e4af83b31371148612b8cd1027e07b44a8451f83da25621c6c1ed12b90bae62f820e84af050c4d182570286279a124c51f0a2e153c12442578286095c4f0422980b608a212bc1430aa2095c1d98c4084af278c210855705f222da114c40700e1064e09f89528287050c11489ac813f163c05c809e828708a40a18257140601fc123854f042a086c10c8193040a01d44cd874b18aa033c2b342578286153c03f824705d60862114c1430a9e01fc12382190452155429185170aa614841d4838d0766095c4d589a71352267c4b482eb07260afc4c5840105420fd442f425782860e341d985530aaa08a41d4854f00fe091c10c82050aa2145c290825713ee18b44fc82eb072610844ca840107ea23c21c6c54f048e140a12bc07504ae153c0a1807f048e0864114856905d60e344e2899712e2280415080cf0adb0fd405c8cac871b15a403a82290a9e01fc12382190326085410d8ccf071a033c2b6842104c222da2b6c9b712e6159e180803d072602e404584ad8022159c2c2438d8aa615541d4855119fa259c1c988f485d700a400f85230a2e0baa0a1c14304ae33c44d6425784ae269c2b4861e84af15a44fe414384ae148c28b8143057e0e344d3899f13160a8428b85210ad2) (ReplayFast.packedGroup 6 0x55c41e8abb0ef207cc5b1483d82d22bac5b9829903e62d8c62182831079159e0cc887d157607cc5b18b73043a159a43ec1990b9e086c5b9856784160a642b3425d841a004412e81990c1a25dc53e82cb0cce33741078a291476177443e85f692ef1de44c181990596155c10780c90bba32c42c78c9f0b251836041819902ae05642db8a7d0c1a254e165820f12f2177a2dbc5b71632011c5e6881712a62d522dbc199059605e410785df19c616dc1718299162109764bb820d0332097453e82cb0aae083c06685df145225e667185b684bb25dc106819904ba2b44165855719ba083c0648aaf0bba21f42c9425d80b625dc106819900ee004403d804504ba25e40b4816f13022f3458c89850bba082c10d8097016607cc14a8b9118ce0a0c0bd876f17c613b41d984e484bb00444bb820d049a09740b4898117cd26160668bcd0b3e25a44c1c1f3172126060cc82cb0aae083c06685dd162232c414c8c4292fb09842e7497782ae08340cc807712f225dc53e497b80ba02ca4bcc20d033201dc008811f15a225de165817905d5047e08f85ce92eb05e40bb8b548b1b32342c6425d802206240cc825d12ea2b44565865b859605e414c865b041d25d62e78a7d14e6257614c844a841b0044036820d157e257452c82f5018e25bc12580b7006625cc2bb8ca1013e021a4b9c0b7006601924b7c157018e25c24aecb6700da29641068abf016e00cc0328ba702f202dc4ae45b78e960a5c2fb838c8017002c2ba8065000600142ab400b8596095c2ec89750016083a106c011018201b452c8b9516ce25cc5cf820d174e0bd44b38b85006e02ec2db496785ea092c060822f04c916de03285770b3a06240b48afb019a259a106ca59041a05a457d80cd006a25d44b785b692eb0b2c0bc814492e70044060806d172a2d9c0ab820d174e25c617a8188841b29643e88b85006e0304165820d0bba25be2bc896d817601923bbc8670bc3042408880d7051d171e28285030b7311d4273458385fa0d32036c01118b601b21fec03b07f9065e1f88120826f15a404fc21b04c901b65ca8b6700222e9c0368abf013e07cc5c2409f82f20b2c03a8197041e326c04f406d972a2d9c5d38b9f002207cc5c2806d15f630e40b4811f84c23022036c197019a01042ab87770ad100465cc8b71175627844ef8bbd00ea01b40088a6b025604b45a48b090b7617dc0698ac7052e336405b8c4318d22f1a008c011023e160a008cbab023e2b1c4b780c300e22e6403a80110332165466d820b179208740fb8b88823f02f4022807106c62f22036cb7117322ef408f813700da29aa155c0d3024501b65d58817169201b405d819900ea0aac563803300ca15d42bb8c730bb232842ce8c4304160a5c10e85f717122c2406681590ac203d404482fb07ae0e3c1878bc500ae0cfa155c05d033201ec05f82ab178e255c5e542ab80ea05ec62e8c3b193615d41058065043600d461c8b0880db02ec1a98817169201740cc807500da15d42bb8c731942167462182970bee2c2406680350ac20bec1558ac702b21de407a808917120f5c1c7830f178a015c1a2849117910aae03a807b017e30ec5e5817b12ae2f1a09bc1370556160e05c8ac687fb08742b442ab97562ef45cc8b71102e2d244ef89e1008a17842dc85c71612055c14b80cd188617442ce89690b0504de5d58bbd17322dc440b8b4901860aac563896f00e225b4008c3fd1732066403a8b8903fa00f410e877906c2082c09b8bc519b60bf4008496f808e01245848b8902b21de24b6c07512da0a5c659496d8bee2c240ac87790b072e241fec1f717910aae5d58bbd17322dc440b8b49023e066403a89df13c201142f085b91612055c0b78171019a171c14b82b10556310c14885d11896167464d820b043616540bd8bc712d22e242c18029033e0ff409049698082259e14180f28b8f01144f089df0b7205c40b785e10186171c03849618cda0d0a379c29d0de5257e1d988f492bb15d403a8c3a92b30ac4155852a92af0964603431188de139a07bc07500620134027805100ca2c0c5c38bb50aee03340ca82830b3a17142b280f7062206e22e3c5c70cb9254e0698593020e0a5c13e8951907a310a2eac6010ba91de610e87788b1300cc05b8588929f09ac167494d872a02224a5c34309e230124a4c02d0681251e296855e928b0fd408d493b81f206f401748f584b21412478c4e708de11f40ea48b786b201b244fc199112331cc440c75d03ad219e220855e90bf067c0ea484b8af201a2421c0290241210617e834e907f02c4177483d8baa1804161423f9596205c557423b847e156c11d4237809e02fc11b816f0125207e01480dd0522075240bc29d0b4f310c2d386f2902b0964059481189220d0a402c5a10de51f8e2bc806c8f3b15e4032477f832e00dc1058cbb00c9090627782408ef300f40cb8589810e162410547778436055c2e74775825a2e7a3aec29705d919ce0b781710abd19be11c855e8cdb0c1c182852a8473013c11c83a1012d16ce11c85b28cd7019462986f28cd305dc61d45c7808a164c01480dd0522160c11c855e8b0702fc2c180968ad3065c141820b036a171c2ee411f822e047c14b85691731199e0ac865e8b7701342dd46658242198e2a382b68cc304b45b9465f819a155a2b4c56917850af610785dd1962)))) (q (q (ReplayFast.packedGroup 6 0x47c10582f5032206240b4813701a604842038ca70172286a08fc011023e0af4524414385ea064208fc11300da0044140801100da08fc0f98149002201b411f811f02ae097209bc137022602d403681990022082c12582f5031205a411882bf053a050a09bc06d0016004462d823f026e2d541068b4e826f07e409b812917b10afe05c8aae846302e4565420b847e07e41058be4828b11f43054113828a01b400580110226198457580c7033208c41718b79049606240ab8169057e2aea171c231018e01dc0c88b730532310c625845f16fa06042ca423180ee0bd45bc8b7302560a645938c4301a6312c09085910b29044e008800b00da05140898c5b04610b3e23f852a857f027c2c44231833201dc4a98bcd02562d5406985f719b20a5c5f18c691885083e17b80c7187205a40268235045e02542f084410a6208ca089cc5b0462044c09f823103320b2c10785df19c605e4171829705320afc5888593019a005c2894231979a04b458c42298886157a106c1990cb5051600880c700da06640a2820d0c5629244ad82290312055c0b4816d02d6286c3bc8a53047e092c118422985ea254c53e420d802207e45bf801103f2011c0f980c700da08340ab816904162f9412582f503222b543bc82cf04522cd2167c1770acd08360fc80c701ee08344b88be4841b16a41c6844a828b0044063806d0332083452482cf02ae051412582f50322117c542817b0acd0b3e063856d03122a1417a817b05d629f2106c011041a0af60fc8b7e841b0044036820d02ae316c12ec01103f201b40cc8137019a155c5f2420d83e6031c08f8971029101b60368a59017601b452c8359001601b452c8b9f02562cec008877515f6034c66c8ba902422d9c0bd83f1041a316c5d3420d80ee0bac2cb800f0c4a0d320c6c07718c105ce16e828e81ef0314023807103e605cc61c8169046a09842f0818d012a0cb421e83a28017002c07b820d0176298a106c0f70016083405c8ac2841b03dc4e989d1001602d40088045041a05cc61c8169046a08bc3bb8094841b0044106800b016a03dc5d68b6d16060af412581f305ea2e1c0ca8c0902ae0974448859a857b2eb45d9829916060af4604815703e62e1c0ca825d03ae31cc2cd42bd96062eb402289d313a20bdc4be8171046607cc11a8b87052a025c14184ed0edd03de00580bb01ed08ce17b855e826f066458c865b162103de005820d002203dc52482cd057a2de405a8233057a2de405a8aeb03e62d8c020824b05ea04dc5b942bd857a0b3605c8aba857b20f443e40f780160834008828101ed08a6069822884670bd46494173846605cc2e74281816a0bd43ae41439102310a07bc0f7041a002c0a1820b01722b42105c1990596083c2ee8cb10b1e310c14b85f68287039c0b485b7047d03de10681990022002c05a80f7028a050c10581f30293044c58c8ad1179a0ff45c8411383320b2c0a4811284170664022898113ea2c645e689850bba082c10d85cf012e05c40b781f317220a5414185e50edd051653e865f145103de11f81f3047e055c30680f7028a30244be85a915a108fe0cc8a7d0cb629ca0a4c299057905160cc8817028a08fc02085cf0436082c2b485dd179a16345a7414594fa28ec15085a681ef16dc514400b8016004410682cd078203dc561803300ca25bc2bb8ca1010e086c12580c705ea099207bc145160605a40a28b03175a2db44e989d1018203dc3e88093012a2e1c10d82350466065401b8c8f0aea15dc2d085c50de606d45a1827d01a6219c0874145975a0b845b680cd006a01942ba857704ae32842ce846b04ba03cc07a82810a3e2b0c043821f0bc6180c32182cf028a05240bd83bf0845147e5b68bad006a01942bb859d08d609744b38b8688d700d403285770b8a055c0ac8ac3018203dc3e88093170e086c0ca8cbe87830b34005820d00222ecc5d6829907822e1c0fa8bb8878306546478c5103ad0b3600582cd00210c3e138828e859b298c152c1f917710976066896880170834008825d0016092c17a889f0aea22da111c0230b25002e12e800b041a088c5bc8abb006601942ba8c7318860a645b9422396f206645b98299188617446258c9b0afa082c032821b006a30e4575413d80660d6c1ca8067027330f404441138a3e2b2a005c25d041a066403b80110016044c307817904462b4401980650aea15dc63985d919421674621820f04160a5c09c813d043a17dc044856117222c641c782fb01ea0f5c1878be100ae0d142488be4844705e40cc807701061dfc61c8b19019a00d403285750aee31cc2ec85610b3a310c64a820f041611ac29c82cd027203d41e0856b0a1e178c2b982a512d2088a307c20d04ba066403b860f12ee083c1658ad1006631fa4bbc07718bd199e12682648c1f0044106825d0cce1dfc307497589da139a307c0771872183c58c466783320bae03b82cb05d516a60cc844b05320a5c56585f70a3f199c588400b8332147c5aa82cb0016083c0ab85dd0af2323c0328b35006625da28fc51f12ea16a41508bcc92ef1f44557477f843608bc3bf8b9084bb004462d825c8ebb092c0cc89770eba310a4bbc24b1103174464d88808463157c11882649103027c1054817966a205c5c64229845204822b3c19900ee319c658888084bb0044063820d002209745bc8a490ace) (q (ReplayFast.packedGroup 6 0x45451b84bf0eb919f631184050f761cb41a584bf0e6d188e3dd805d00b600840098623098619f426383430dc61c4c39387230e691d76056805d00b60a7451e875d14811c8e18b8a71053a28e233ec7bb0cfa102c1ac871c8c471eec296805f00ba016c010801d0026188c44883f1081622dc4a58723025a04ac56c8b39021a042419f88970ed51c8e02f802100261c8c5ce494b80720d6c05d806905fa25aa478c61b069922de02f805b0c46017400e801314aa28c40948a1f021a04240b4815702da283c3ba80b9112e295c1aa82fd007e0e541a6825d84ba022244bc0210026123c1a148918cfa1eea440c61107711eee02e854d0f7622045af812b17b5220602d8a8890fb0d64544484b89e6157a414c53f0a991f3607683e08e57150439545918b2217423ddc0af0a7e116a3ccc0a303220b640c5477f8a8215323b5c2dd17e51d6621c855e8e6703b439087318efe2322395c05f00ba09c415d472588da12ca391c4c306851c8607685be8ac715ec3108359069a001c0334511825614420ecc56303b11bf60ca81d88df70ee44258630808b011405e80708df30e6c37bc3030709052e210814a8ddb0f3c184852a8dc301541f583448db310dc1ba820a8c8b194432246c18c6617a235fc6bf0d821d6407687cc8d8303a407787988d7f1dac3dd80eb10511aee02e8121004602ca343c0850d0d0f161e286b78a8e14aa359c3170d63119c24146af879a1002355c54f0d4731b412c84fe868f119c1a384cc8d3f09d407e82928d37119c326863309990cce1928333005d1a1e0af863907bd092600b82488d03014404d45b9810201fc2dc467b97ae0d5c53c467988ce12142c8c5910ca912f629e84bd0a9915a603d807f04c211260e2823a844715a4380856904461bf21fbc29b1705088e36c82230102008c00a807d030a102435186f9081e1bdc0848681077a03ac08a83f715ae2b84224842108c210b437d4569844615a439f81850ea6102433c86bf0d360204011801500fa103c08486bb0cf60ef4075811507ee2b5c57084490842118421686c08cf310240c282230d0e1abc34f86b3040e0284011801500fe103c20981090cf201c408a8adb168204b4519469f88121abc0508081004e008c00a807f00da1ac420784130d56042433c86a700e20d0c08a831715be28e434cc12d16991a1e34f840904461a6420f813b00fa01ec440808500fe103c209846108be1adc37086ed0e4a1c843438207022a2c7a376c08100f6009c00a894b07491b86050801500e20204013807f00fa132c036889100160d0c3908687022a1b82374c0ab0152020403f85190a7a1de234cc40f0e6610cc204808100fa10b421787310d321caa373c0eb0b7d1b9621e88908dc301ec03e86df0e461c242108a2f06b62c9236fc39307222ab234fc0a9004a079434f86dd8a7a153235bcb7516520a745b4469f8152009425f81e48cff131c2a645698ad21b9233ec4c7082915a6376867d04461b8420781850d3e04ec35b808100f6009c00a807f00fa1b7c2b4843d0dba021455a82070dd201b4373834510f915a636f81850d3e04ec29686b70142008c00a807d0ad2104c33f810900e203ac50e812b15ad1b86055808100fa1b84219811f0de610b22b4c08100f6005403f807d16d62adc1038085043a1ba436e8b6109da15a4478469988920eec1fb86989123020403d84ed0751220655b8aa7053a2aca43ec319157120f631e83da902f11141d447798a0a13a2364c6490bdd1a7613482868d17119c242467d8152020417781168c83020403e84350ef114ee29d86410cfa03bc345464181d603a4364453b8cf21a7407686aa87ef14ec08a80eb07ee19041ee479d850e1dfe2f9863e8ef30f1c2174607840e0b4c26786510c0d1dde32484828eeb14cc2b4476f80a2025a0d4c1a9035614aa3aec3b30a091bce22f845a8cc306542b041b5832a06d2112c247044a197e0ce821080930124038448788ce121a32dc03307260222043c581010d190e3ce85848c5701fc12880b28c3b13b4271460f80ae00ba306c4770a8a14aa305c27105ba0a422f1c403080e0cfa2efc0c1012d17760b6855e8bb30ecc5fa45d188ca12122dfc3bd07b916de2328c4e8b530f34215411181aa053a085c111002e042a1a3c4830c4e196219ec33d00360d1a2d3c05107360c0c19f459b8a32125a2c8c5f30509163e1e383ee8b1b151c20045898a8e0ae22b9c2d5039a0a522b4c2d50abd159e16a82908aaf0cd424d451f834e2322289c5af0c0911ae23784e088a710dc1be8428884b04041f7442388e611c401743fd878e10a21e0c10305250e36077815c869f180c2df432d88de125a188c26b05a50b8e13082f8859b0efc21242bf80f6341a15ec437085d0a96028809485030a940bb8280854b0a94591817f16f50a960be817903022ca2140c17b02f22d5a12ecca10c3908fe1a7889700d108c623a84e0841f011404a420d81b6164a105c453079a10a20a4c0db029d04de070814e823f0f34219844d0851044e06a8161029d01b627583108023053c0a880e30851002e008800b00da0a945318b6d00ea274c5d6812b025a2d0c58180d319b22edc0bd80f7158600cc1ac80b719f503de06380f680db044c05d806c81ef05a4107818880db044c008811f00da292407b82cc80db044c05a801100da) (ReplayFast.packedGroup 6 0x1304259460d879e18324d0c9a10771189e31389a6935724043d389a984d20b0439044878d92121a466c319062e2332365c6cb090d269e23384ce934b06cc33c49a38bd616b24cfc66d0681267618c804313371b2c24449998766115224cc1cd0931265e1e7852a932b153429f8414932714742a6472181da1c824c8c3af070d025e0ba80bf012d263e00c802d067d26360e7849c931723dc18988e49313131424a4987875e116a4c2c07b01020ea2341c0010d051b1600086c49307048415a471b88d2133a375c07d00f605d2349c71b0dd61a4c1608000895f15140f1846d097612ba4c0c4bf0db925f62e7836487170c0c1c5493788d224da4bcc16707dd25de23981bf092d25c621a83c712df015c4b5c05307dd25a61de883d862e1acc41e865292cf0efc1de890e859b0c64166495581da0f724a9c0570685253605f8092929703ac3b9493b81de1d8424348f981da1d763ae86528ad709a429c856a8e170004385428b8d920a2a45bc1df05691e762a282ba8d7b1af414447218f3a1c822d8c63f0b6204ca44bc04f0135207e143875d0be11d8632986550be618f43b082889023072411e47618a1a0f7a3aec63d07c10c26184847e8e6f0c6460e471f85ae1c7a311c081005e041c311442588820cdc212473585ae251a313c6590c4e1ac2396c02b0036043238fc26104891bee1e7802e834f069c4a746cf87be1b2e31e86528d7b14341ee46ad83921272325c2610392091225cc4b90db918d607780ed0ec10f6e1e8852a859b0efc166863507b516361e8811d0b191346325865909a11a6618b8c1c83a30ce40e8849a8347068c12782188d2302ec37d468d839624ea0c6c17903190bae0bc82ea8caf034c40f45638176158a0a1c0c70285052e0bd814a878b14c41e241b5806e06d2125c0b9129904f61258cea815f02e409e40ad8066195a010c54f015a01740108551015e281402f8ca3022d11ae275846a8c8f093c3234675809e0752337c389070e0f1c311c30307dd16ee03a8077062108860d982208b6b149c25945658a520aea07bc0f70b7507661d8825309ba1402002c00503b113fe029810e841f23ac18a88f8817b02f410744fd878e10aa23cc479005d12d61d78734895b13b423d837b09c10e7e27e80b109fd0d860288092847f012c1b08070846f304c0c4416588820fba04fc1630129010e1df83da803f1b2c1a586ce8003016c02e800106b228da000c73700020d4c051805b024e204400f83f107ea29d422f81910c46106a00fc04300b6000439b812712aa18a41a980a300be08fc11b8a4f013e1a640c4875d08be29d40bf801f071e19d40b2855f12a607ea0b2c15700b605bc44b8a14803f117c3ae805b12aa18a405780ad0042004c00f833f0682178c1f1848f0e3e157c0b7816505be285421586bd04220e4c1c2821d14c5027e02f805b00021cdc0938a5506a608dc5278195047e010c0108013095a0e7c19f834107ce123c04f44ad80b6000439b812706a618a44aa82370eba0614256823314cd12b6073855b0e720a5420186ad01d21b2a1cfc0010e6e049c1c786750196028c02d818b02ae111404f83a10732285453980b901120c04256423780021cdc093823f00b607d4533409f80b6000439b812712aa18a425a404380b6000439b812712aa18a41a980a30076010c0208a1514e2293c1cf82370cdd000639b805b06b208fc53388b70b6a0e3c000805b06b20d4c39b805d146e032c1aa8a710d220fd453389670b461674650823f00be29544aa8629015a028c34687390e5a293c0ca8565060229cc1cb839b0466285405c809f01151a3602d805d146e032c05183d701ea055c0c584030d1916d602d835906a61cdc02e8a3701960d545388a6712ce168c2ce823f12aa18a4051802100260cfc1a083d707ce123c2488233149e01042da80f48003259c2d1859d06b2016c1aa8a710e6e017451b80cb06a601cc0008675142a0e3c4a5469186b2016c348496786b2016c39b805d146e032c4ad869194ea117c34848b7808207d4527439f8042004c1cf88b692b705fc1fa81189297028c0108013012a0cfc0ab894a92a702b405180210026099427a84f30681252e1eb80f4916f0f9c19f475d8042004c21d875c912f02e464c48918a4a0fba39bc3590e6e204602d87bb86aa29c20ebc19503ad1cde02d873707d60d64511473786a6016c1ac8a2300b618a439b479983660a2c3b5c6c909111d7621e833e8e730084009834309e20cfa39bc02100260d0c19f84f10e6d1a4634887388e6f0074009810d021214cc3b54735884e116225ac7990abd12c625a851909611cb6010801310211c9e180836c8dc706cc244467580b601cc03c8675142a0e6c539423f80b629da002c00f000a08fa348c6910d33028c0c846918c461a4233ec4650905188e29680af0146017c02e801d00261eec2a586230e560ad415d8c370a5219f408686e30816100422c871d03161e6421c855f112e1c8c34c835500ba016c538812914711a661ad81270d311c8e1ac805b0e270d5451346e3912219f605784050822116c38e805d00b60d641aa8a75147a2a0409483eb1455188e33e83590c461044389467d8c461044051805f00ba016c33e8a55146204a450f83eb0316295c08183550d8a0b0436d467d8c46104420287bb00ba016c33e86db0e1e))) (q (ReplayFast.packedGroup 6 0x1d41d883b30b2e2a7c550862506020fd454e834c81b70bac54b400f800a2d845464005800a2a941268a96800b2a940078505093e008c00e800f016602d41568a9316ae2a740028a08801f0ab45498b6702962a540078a9b01b62a3c03a8aa507662a840bd8595189605020a5c0db151e052c0bd8aa107662a920a5c0db151e01d42cb829f154a00a41d983b115422a7c21083010cd5003e06d8a8f00ea03240148179154a2d9c2aa8c7b001e0ecc1d8859715422a7c14f842102960c0416582b306e1003e5528b6701b62a3c0bc82ad152601d406f80dd005225944b18ae1093e117454a821907fe132c26e8aa1153e1084007445d82f22d0a1ffc21909b613742958543166a0ffc22e4ae18a0a2a923a5ca05070e10dc215455581b62a3c0bc807516ce32d2252c4dd04310ace265821915290ab65b380db151e12941568a9b02f2037406f896512c60acc295829700ea2a942ca855500521d2c54a84db15c1129606f80dd005212940f2466b96aa0dc2252c96312ca04942a1852b094a2a8a255c12b0cd5046e08d8c0d148112a625484aa85d707bc55141ed83f207b42584199833207bc549419983f2282424f8b67154a0ecc126850112be132c54d8b6b19da02cc54a807d03320bac5474b6b80ba2a340be85118a222a625b3c0bb16cd160e1aa858296d306a410c4b6796ae28225b1c43b07dd2d8614d8a9896bf02ec67d42ff85fe0dba5abcaa303f22a5a4efc0dd13bd2d261f883f516912d562658218969f016c06280b2969b01dc633460f8cda183a5a4c123151901a605d8068953b0d641aa8a9d1411003e2cb8c49053e003c1b84b4380ee33a254ec62f15392cee28f8762965f117c2004afd851e30c4029810895532cbc10e8aa895e318d43d047cf95fa1f065788a96821f015408747bd801a0d323adc75b0f9e03b43de46358c6a252c3e04a8386b20d545414ac382062b0a59ccc2905112b0e16e84430dd50eae27883aa956b0efc07583dc8dff081c040807b00fe01f40428ac3156a0da409d86fe8757110419a83aa8c9713cc3254a4d81522932594c07b00fe0902578c21d15e116e627785b88ad315a41114a5d878615aa526c2ef1651175e2eb821e94272974509821d149916d628e85b4966b116c596c433085d1de605580a9010201fc3bc4b2985c6088a24ac4f10929224622083351122155a227c02b07a6053c15e437586ea113c2144b2780fe02040364b2581860122591c1e309912c7e2968531083111560ab825c884f109c22a425d817229041c9825c963305f44f34a2b817628aa3e9c7d301da1efa169c26b040e0b4a16fc44114d508a629882df04512c4606b802e961314c415d89e1078a04824a4c01912910f6e1ed802e94070ecc5014b038a5e19cc1d084f30edd1276278849c95f7035406c842a95d7110c1f7498989d626224e6c51b13992b86129821895bf078c0fe47418e821b0c0d986d295b7009c1a04119819e046256cc1a904212b5e20f815295ab12444c94ad1835219c2563c03300cd2afe0a78ab7802e2ada55dc02b002e13b4275834085a309bc1684ab980ee01d455a4ab780560d02559c02d005609ec336429996620a64596458b8c32162a553c4c700892a1606d812093230c0c4c84a3d89d628f2171c2d705c529f602281fa9327015c0ea459b839a264c147855b0b35182e081860a8b6316c41f04a71875e0e12535c54f09da251a2eac299145e1754162459b8b361532531c2d5061d296616a81cd061d294e1c184288c5b2604261877f0c5a07f2524c05713d127ee0a389fb00cd2906180834c8357085410881ab09c128fe179855e928b05fc4a2432d89d61314196449789de131423781c9092d28f623784e289fb10d427e4a3b898e1dfa51cc443184128c629385190575198601b866119ed075e04a824482ab06540aa81d68c970b5c32541d189ea07422abc4f10aad1b0621986c0838313cc0e045dd81a604821d3c2d90bb90e961d38559074928be14c81d694570d6c01c80669453011c0384a2785b607141474a1f892a25dc1994a1d80aa0cfa503cc33184a232231cc3bf01d60f7431c8c32940709346754a0189c6191c25b43ab80f602041d549ff823a0aea1edc9d707b5082e21c820a93fb149c28c82b893f731c42bb44ab895614aa105c20b01651a7e19d869e93f30f1c1e585f8838311cc0e0849693ef148c15b49f580aa04324f9c3cf0615265e2a38996843f081c10f46c1889a16a2267c6c1099d27b61a5891e93d302044f449eb848e0842125c03f049506760ce821693d30c0c01749e7819604624f2c2510431066e1f784030a3614a41e58beb0336278e09082ba930f261c2174479859611e235bc2710d6d199633282b493c30aec4efc0df0a550f6e2a383da93bb03e401749db84e609d4017469f85ba0cac34f49d784ee09e401749d587ea28fa34fc1030d3e0a4c139802e93a723dc1b4892093a3040c14a49cf8a8e0f4413c852a939b14a415b49cb8a821daa06bc0d701b214aa4e4c4ef0a9e157a3b5c279056d0a163b58284938f0d6451c49c5881e20ea4e1c467099926f6100804903f926ee4d6828e937313dc3ba46cb8d96010a4dbc185119526d60f582ba936726a441146458c8a2fb2243c487050911e60668cd288ef150c295847708f126c619383ee935b06f40e5802e8967) (q (ReplayFast.packedGroup 6 0x103c08686d50e5203b423082f3128e1ce4391400180021d3c38e84090e5e26042cd87470e86007c2078728803f0c5c232875a80030a5c38e80010146007c1608696803f2604204801e81471a4c36840018e9e0004051840b0e39028e2f386830d5e1c2c000870f0e0a007400980a30e561b6c08a84150d4a061408446a580021c1402e8add030a03ac35240a38e16000438787050146017400e8013021a1b1439d80ed030a15b44f046af8822000438e458f886a163a114c4f30451113622686ae813b0274033477788ca1dda4f0cadd07ea2c4a4eac10305ba2bac4d8c5290521269e3ae8488934711941d145e788261cea110c64d0caa180c2f385f304411dc627084e704a62b62007c23b0ee2003c0d146df80fa02ca315c0b91589087e2f3821e87b72fac1f743d5932e0f6a1e9c3d507a600ba27fc6df0c560e54557449b89ea2ff2087c4ff021e126a126c46f0499219e4ea8a8887ff0ffc537812914490ffe093812b16190fde298886687870a741fb405b80b6011c58843a9852209d42c942db85b6071414a43a386321d741ff436187520d841d14369878604ec1b4424d83920932416c3b10ded204e23e81ac85d715742ad82ea8fab005456d47d380f608ea31ac63515e21f54074882e8f3f008c08347678376071c01747558f3e1d543b3479f81d203ac40947318e6230aa3b8c2d71346232a3afc75f0fa603ac074882c8ebf1e7c3af80ef0ee1268e20482d711791f1620488bc8efb04dc613814e8eab1df43e280ed0ea91df607780e90ef926360f781a3047526260a786c08b530fec0a485a892ef147428a85230a522da24b2c14f085d054e0708152889f0de422742ff87220bfa356c4f50d5914462a785108b0f016c2c340e38102038a4b1c44113610dd62198374928b11bc4c4489f816e2b1a1fec43507f9137e0b484de909701cc55c459b8986166a0cdc43b0335210613c89e08caf005c32b46b78a661ada415c0bf0549027e05f809e9023014c617411982ee04623cdc05106060e6c1a045658a3615923adc75b0d31109e26284268d5b0cbc26286ac893b131424e476d83c60ad239bc3190e6e1d6e3bb863a8d0f0c641de80eb0d0d1d3627982d704c22042364c4850d921742396c4e709c2094c28245cb87d6172a0c8c0c703211c6e02a83eb183604322e8c26b05110a2e14585d08dfb130c3bf46fb83f6191612a81e486d30da432284cc80ef13ac03b458b807e0c6c2c580888cd72e045c582a11661199e2058934850b09ac142449d865e1272330c39314fd18ae36f8b5a8b97015439683428b8b2aa459f403d806600f401f8a508b7b006401481088b5702940c44599897e1dfa2cbc75b0b2e03ac077876c8b2f1e6c074882a8b2b02fc04c4587818618aa2bec2070e35155606c86fa8a2313bc39a450f81aa054a26fc0bf09bb013404a44a981d20b0409789a30d39129647283b711ed128e260820288bb00b4108821704a612b2213ca1f12ee108c199898c87ff0c642414165866e05921f9c2d514c6014c61843c1979e2ec41658b7686e30b6c0e2830e86db0b541388a630e9a0be2175c3ad07520c0c50242e98056006c08342d381020ebc05942b38ab60be2156cc1108b50a7e28d8529057109fe297884a84cb11d423784c8849f07bc17c422184d606cc169820704420564144424d89e6126a121c2dd0781089e1be897483b3149c28c82b6836f060461d415581960a840aa41b581720e4c21081470b7a31ec14f858706da001c044419985aa30c20a5c39f0a0a0ec4273414186ee13b4118411b80c201a2068c45f0011001600280c7152d000e1fa811b1482000c312857f00d1001654b800515462d5c50481f503de2a4454980370dfa31cc2ba806986b201a2002caa316ae282400282eb152607d454c8a91006e052c25184a103b22a94333821b16ce0d640cc814100d22a842ba85770c3631cc30985c5145e06d454d827f044e0ec454f80790602290433083f307ea2d242cc850f052e19440688c43036d089e552824d093e25944b1850109de227c2af82271529052e0a581d985d62a4c5ab8a09154607d4548803715320d64034857518e628bc17a8a9a829715742ac8b5714122a8c0fa8a91006e2a641758a93029602c45b382650436090c10284a309420d640cc8aa500d2050455083b10aea15dc54f861b0c26171403c8301148206d433083f307ea09fc2cc850f0ca203440dbc9a708420dc20a5c55d0ab22d5c5048aa303ea2a4401b849f06b2066455280691542199c2ba82430c3633b40ec805d153e2a341fa8a408283065401b8069036e172c2be40e3876209345a740db86aa210203bc46f0935003e2778244800b008c00e8aa5000a2a845018a9680130ebc213400581b62a3c07180e1005225944b1814b1526003c12a8005052e07942548aa4800b052c549800f04aa0014546817f07ea036c54780e301c20324014896512c625142d5862516ce32b403b807900122a5454f8351093e068c0f284df055e14aa007cb67153603240028a8d001e2514646814b152605fc1fa8cad169a2a5412781411549052e5528a97000a2a340bf83f5019209345b38141195a0a5c1508a9b05ea0ba20a0c02900ee01e454a84a5153d036e54b8aa501b62a4c0028a8d02ee008c1268b6702822d3c2888a0882832a940028a8d02ee) (ReplayFast.packedGroup 6 0x212c4288875941a283c2ea8a1690cf0b544c086b30b7a166c2a5883d07e6014c37d885d84be0bba428c0b918cd1bee37d82f8907b0b5429981090bc209d406c8c2303ea064c29546b381d60d6416a829503ea07dc618812302521aca3f7c359025328840948a348fb3105407582d50fb21f7e02a805705291f6616a859b030e08fc4c08343005611240848123052a07d41ac839f0d6628840948b4a8d67166c35987a08faf1cac17c47c9950e219c5258421121d1f1e0248071020a0a523ddc43b00f6074c61c83ee8f730fac0b2c32702c919ee207867b081e26041cf875b11b2048c5a982ad07ea2f723d8c35914ed19ee4c0839f0eb60b5439582f90f62153428e828f05222c9433d47b185aa07d40fc82950cf70fac33d47ad8a4e0c2a306c0fd052103ae20c898101d61834091839f16a61e4c42d811511b91eae3c48851022a23423d1c4610ee91ace3d283bd107a1eba075c98101d612561cf8bde81d726041cf859b0c1a048c2d286b3092a1e8c075891a8f47166c1de8783107a21da24ac4950f491ace4c0860d02461e8435988ff022a1e8a359c39f16a503ae359864d0c6603ac3eb87b90afa1f1a075c0eb0eb912561de883d09291e8e1a588628ebb0c5c3ae86b28f2b13d411b469986b21eea22dc83f08b5004e3f789030026226a211c8390d32108a3c3c28f0522014c5ff46999286104c49945b1862e266c34c4423884616c44a14783822a2d4a3adc77f0a8209c453182d503d61d0a2d8c5b112650aae15582948eb31d7433e45a585aa098416d81c50b4a17822d8c9810812103c2d888d511fa0d2c48345b193020e7c2cd8409081e183409187590fb2236c3d1891901d60c5c1ac85b08eb32d4c3ac81150f1e1eb400f87b08eb3215c43a801f10f11a5e3da87df115218e4493460d85aa298c0cc82710a8211243bf80d31369108e46388bb0826108a2efc0eb1345108e3e488bb0b361e0c45688bf081e22c418b80eb07c218ec324867d1302230a1e2c4230d260f1224ac34b0f5505360a6802e88db11b425d84948acf15443ac45578176019a0b2c165052100760e6801c87ab155c1d583d511210596294816486671314199432395860c8a00ec60d15860072010c54f00410f261e4896280070d64001444984e22bf20dac17b036902fe05f8b02870f3134568433589760cd2155c0550bc1048e155812304ea159a052c2db020a09841c380a50892068c2ef460d95861a5a2d2c04d008e26340fd444984c20b6c0e282dd020a02944c680bf01290e1e0e285a50346029651381c503f601140388449014a25da12dc75b070e04443c341fd84b607f2303c317062a1e522efc1c513ae112224cc31710b90b7616e89d0878709c42a281e3057614cc08e860d0d19059613980fd02ca1a7a0e9c2d50a520f2c1e483c283870984101401d8206007457581d303850cce293827304ea0ccc24c422f845e177a0ebc0190376075a198c4690c0d0c8e08182dd13aa0a4419883230d3d277e4f081cb037a277a4f0c2dd02e60a5407f869e93bf0b7414c869f05211346052818a852709cc149426f84de13424eec0ef103d070e0e1866a87ef13d41fb433588da0cd24edc32b04e603f24ebc0450405273e08580048e5f09ac39749bb886625924d6c0a503c226f240ac52f091a20524cfc1d9048525c6185869292bf035c0844335866a1252392c43f184111c6103813b16dd073e0f18724837f073c0df802e87ab11c423980fc86530ca41ea49578a5e153c23789ce902b0f8c29548119846273a3c3c4fd075e1d6a0d5c1ab09c91d9e2c78abf09f91d6e1e3843512ca035421747438e860aea3a7c5310aa20f1c2954747808e0fba3a1c2710242034c14840fd820a03f239dc3c70e7503f607e802e8e7714c42a8897110bd1ce642089e28e5f0ef40778b3887ab1a4c1ea4477879e11da395cc35031513861c184e08e53098453e871e8e4713e427d80b289a3081c268471d8a6228e2387c0e502ca00ba385c0a7031113fe5558b31043a2d02086c4ff021a04ac385839307222b22385cbd3072a2b2a086c10d07220e5450d45f98bf205d2382cab3068103160ff81fd018a01c2377cb2304051b7e4cf8000852716f414943db84c60daa060c0c10131000600083da8db7000436f43d380020f4a1eac00107a91b5600088108da300043b342d380020b4a2aac0010aa911de00084768c1f000430746c580022922357c0011029108e000842286d700041b544278002109a105c00104151a9600089e8833700040cd469f8002276a34bc0010d3d1a4e00089d68d1b00044d646238002188a199c001066504f6000813c857f000415f468380021a32340c00112ad02ce00080b2805f0004017466b80022faa216c3190f0d0046008842c8cc311d4500451385b2111453542d182762ad428982d0843f087c345462784c20714313421f843e1952313c2db194e080a027c09b0d02013c03b422789da0df411384e508ea257a2c8c1b30b21179e00083d314a600ba0a2c00102890f0e00089ba863705840c44299800203fc4ee424393be0482086c6611431028e33583c305322cca02fc2fd0635017617a82b4804313b421e8774803b040c121852915d5000600085e70e9d0006000873a8027081c31340018e3a1c14010805f00ba007400980010e9e1a5c377872b056a))))) (q (q (q (ReplayFast.packedGroup 6 0x135425b412d830e07bc0f04129814a0b0c13281cd04a6132416a8047037a072c2b482510056074c24f812303d60714052854f04fa106c21d8775030e1eec096856d0bce143c18584d9109623bc34c829b0d660a7412c81290e3205fc05c81da8587029402382d50426298c60b82950ad214a42938273020a0944430821784be098c1bf830a8427011c16a81f50eb60be4207872a83730b542a6851d032b0fac14840a5808e0b5405281b90876084c5318c17052a088c2918273020a1dd41288195064e276c27b419584260b0c0fd825f0592342c0dc80a50426298c11182d5008e0a540828c1704e6094416181ff1872103c17d82170a4e147409183d704fa12dc264848107aa065434c88cf17ae0e545674195832a23ba164c213008e305c16a80a5052a04142948a63044609cc3d682508587011c0dc8213081e0b5453182c305f2095417742c383de21d2155c35914a90a6e1aa89c684b3219c1614213808e084c05281b900ae0962140c1e30e85096621d82d507d6066414882230a461a7c3dc8775065613da109c1b9008e103c43a804703720b54052843b025a30e420782d504b2048c13e81eb03ea0be410988ef0d320a041aa8a6884b30734129c4c903d61d0a0dcc2d5008e096460b8273052a04140528a630446094429181b913b60fb419389b883730b5412c8c1704e60a540528a63042e048c13e841b0de2094c61c886103de2394359828110ba175417a835514f50656359828110ba04a40ca803d037217242e686010c320b1414e89c7072a0c7a140c6b310ce0a0212cc04705aa106c12c81f50a9a147414888e507d62a0a12cc41b05aa0be43ad872a814b029402342538cf6011a128c69f0c1903f61f68327130a03f2096c9b107dd012621d8c12808f0b5429980490a9e04b41288c17052a1474293804712bd0946592812c83cb19c435784e8825b079402482d50fa204b453182930556080c4308077099104b60e68049039606f40e2825304a2079444d854f05aa14cc20c84150eb61ed401082f90a96026c31382ef04b21e4c45684d712be29b40968b05024e2d1a096c12b025a2b92129c33d06860c0c27684ad08f6094c27342518fa2079420c81c503960b5417c8049082a008404d81bd0eb6191444d86990d660bbc12c825110ce29b2128c69904fa094412c8a6d05030b24300857b058622444b98710846313bc38f41e59136012416a827d04c6098412f823114c60a4c1558c17052a01dc293827513d61784018804d0fa2079420a802105de15b40a7814b05020a6c3f588cf0f26043426a849909fe1eac2118bd10542214c42a85df0f8512664258b5f10a10a6e3598699100a219c42e88510536175424c8a7a900b1acc448829b10091f464c08418846310640fa81e70fa206f40e581cd04c2226c02482d50a9a265428e802105220cf408480d505ea2a0c4f58793119e08c4458885190a20e545238a6114ae257453d4231950608c4458c8cf17aa0e545664231950604ac11848ad821a233a118c8cf16ba0e5455841e183c208c4059883f056521864c086fa8fdf0cf4352897484631c8c0f0823106ff0dfc05947b58efe26043ec414b8296138a38cc3551501126624c88608e2300e414e8aac84a7094c10844e589c6139404081448dff329c14a46f18a9a147460b46b980aa257a353c05506851a5e60b82730df5169638c87090de21ae435386ff0e210b0e4a882c30c0215ec4b9835b1581108e5c08abd043a2e4a075cbbb06ae299a024c0eb0846106416a854d132a14740c38049051d108e07582d50b4903ae20c8423082a03ac16a854d0a36147414782910396042406a86968d670d64359442385aa108c20a8c1701d60a5429481130d2f118422f842b0d2e242a211c1f5039a072c075889b04fa10644c0854b107a108c3da87ef11d9201616189510bf628cc4028a4281d703ac20c489b85aa048c138878690eb2a0c477474385aa09c42a2874290bb0d54528469b8d361a2a359c35514ad189e20a8461032628fa2dec03500660012094c355143103ae16a81290a9a14741488ca7130216f42cd82d501d604a4313854d0a3a0a3c0e58291187206f43bf839f132a1e4c0918109033a03543ec81e70d6604ac5958b45167a0bd44ae8b588d670b542a6851d051e067428b884b0a660bd4230845f050208cc27b838f0d6621465078a171416257450847d98402191417c412985aa04a42d2c1f7052a011c2f041299302166c2de839f01d60b5409485a50f261d6c096812b0fb20a5414984150bc21bec018813f0a66118411984f7071e1a423ecc75b0246166c4c081cb15ca152c41e41299302166c2de80eb05aa152c20a85a50f2604a418782950526048c41e86fb042e01340f78c170a460b5414a853304fa118422f82f5022608cc1408875109613dc1c786b38172318a094c54b0b3626040fa81cb107a1d6c09281288b7b166c16a8415030e16f42a6851d051e0a440e58049021200ac1a18a828b7b10540c386b3145203ac35985bd0fb2152c16a859b130209f441e83f300a6048c37d88510bfe0b24162885d0536219e0958357138d0a6e1aa89c7053629ea428c2d501d6260420a86b30b7a166c2a5883d07e6014c37d81ef0246013401885a5042e09f4433845f02260a0442588511122018c6334891859218042bd896c90a3) (ReplayFast.packedGroup 6 0xe7c10480d6824700740e58013020604240058569020607340fa841303ce097c0d7818708be11840598afb06ca12c418684f9021b250c48689290d9624f2081c40d00150076009800b0a66305c291851d0a4e10340c2895f00de007416a830f0016128c0e9404d921a24a443f87e105a222aa00ec2d5061e004c526800b0a66305c2938529081a1474291818512be01bc00e804d0d720ccc33f80e70226117c230842b04662934009818704be02cc00583650982040c1cf83b506ce250c08686590b5e24344b383dc821b270c49b84cc8207048c0108103076a0d9c49488fb127a24343f088ab02760b32081c4d511f604343db401d880e002a009c00b05aa0074009829081f324a447d893d133a243207bc47b09ca0684282401d80160074052ca3b1269025e1bd897480c3044c07f401d812e03e4081801d038a088c0de8299014a018407381cd05aa002c20b84c70cfe1f6417c851b0a3214d41af883f061623d41b380f7095a24bc48b88a71266241443887fd077a119c137411b86be0d7410040ff930e10aa07cc06105aa1f5a052c00b097a24d2030c01d03ea002c0308323012e105c2a68517097a15a434181f301ce07340e28533074e002c07c80a509ed03e628980f7920a24bc49889a311ed0296190836480c3025c156801d03ea0b540de81cb0ad201841288097082e153428c800b097a1a3406a80d9039a07cc1128c1117ea0d94370861d0e9610c43d4890512421f7431c88a6812f199c0054061803a072c01581090016011e2088934803b305c00580138a3a19fc49a400b80162c9400582d50dfd002e0b28185002605943058a630016107400e877e8017004c1b8801314b2004c0cc80e7008e151c0b2860b04e20fcc53182970a6609f44b0806100fa01fc03d8081074a10743bf898106da07ac0b68a3f09ee132c00580970e121c5c38a89a30e19025e34c86b3058a17f42fd860118ca31cc2bd8c4302520bfc08d8a6080c713b40a5406180260fcc13880470a8e0594305853312c20664531829702ae0fc413e89df07860bec4cb847b033a0e7c20e877f06da07d40f580f702da28fc27b838f00c22f0416288f10bf501861cf827d00c20b1407540618bfa17ec3008ca118e615ec030806312e6025a030c06100c7296c6218a6480c301840318089012f0d5c569401382ca061402381650026148c16a829102061074414828f003b07d40c9401b810201ec342810d0e11004e2b4801302ca0b544ef81c504c200b416e81e08027004c2cd81650026007420e401382ca0b5400982910206011c0b9816505aa004c14880ff020603e41478223008e14cc00d853f12c205b40b489470d060f3c376852b074a11ec27b401b8a66132423b89de802706e413982750a4e147413385290026088c0b2804705aa14cc4ef801b03c206bc146841d13020be40968387012e0c34052833d0fde251c1d08175026a082c49587f9125a0cc4452420b8912193431987fd1266229c2be8930812f0be441f801b0a4e147429489f3080212d422c843906f2025a0f0c861083906e602380fd880a24d2009c223002603f402381f502e720a420e40fd82ca011c16a84430206275414887df01fa0d04181825f04c609d4117820b0bf1004e0b281730a3a0b54023822305ba278414a826304be09cc4f585270a52039c2fb80b308020ebc1d984e906160c34472892f12661d74009416582ca011c2a381b903c20b54201844907a22cba0f0c2d5008e09c4201878682cb07840e281b9008e0b540968165052214a428e8b2e82cb06e4109822303c2014c16a812d008e10240e681bd0aaa05942a18b2e8427084c02381b905aa0a4428e852905aa04b4597421383c207d40dc81cd00a6011c2048403021200ac1a1887483c30b5414a8c170372147429480470bee2cba0edc9811269074e16a869683870d6454541b9808e0b540dc8a6304e2151c49a84050efe1e1c4da41b9837224d4023853f0a9a0b540fa87d6837324d4023840505aa0a542f08015052621840cac25f04c63044059416589921f62096c5f7075104160158342808f011c08282d5025a061420a412d95861ee44ea4105808e0614023810505aa10543058443020627540dc82dd003a0a4455b89490a46074c3ba8183047217e41fe81f508b60be2082c047030a106a07ecac302060592052c443088a0cf2023c04705aa029406187c6814b011c16a81e1025a07840528047039a06f408285690faa066427680fc820b041416a804703c206f40e9819504021f7c0e180a504a211ec0ed87d9135a197c27382ef0565076e015854f05aa14cc13882130c1d074e3ef8081060609420cac1db008e029408281e103ce085c091856905aa06f43ef8251032a11ec01581d311de089427384e90ab225940a785d910fa0d643e4419585aa16d40ca421783c2011c1f5819884270abc17c41e1820a2a0c0ed88ee838707140e141db820a029402382d50de215340dc81cb037a146c28c86e90f6a085c1284105814a011c08281db03c1079625381fa83c309942a782d508360fac1f380210eea061c14a819905b615cc3ea8abb037a07d436282f9107e07920edc105008e0b54109812d87d60a52094c3b70f2d0416052804705860994094807709920b5460b8273052a0414531856904a21474294854f08360fa43ba812d0616)) (q (ReplayFast.packedGroup 6 0x59c01884ef05c60b9c60882bf11ea08c40e381eb02ca09e44ff403189020b2414e801913020f342a3852d02ce018c1788a3b067a004c0858031079a151c296816713020b6c268801d13fa06542d44063879a10dc229810d0a2216a44fe8671044d01661ac87128033006449a402d906a241418b8889057a1b2200cc2c9147626041788013021612042688c110032111c19e8511005a0b6c018c2f5006218d45834031919a241200cc2c91302134460885050a5a0a742a782f109da12b400c82f5147e11640c582bf0b1a030c01886d1046100c627684d118221414009810b03560e5c018846308fa03dc02c81af090a20d448286530caa18f42f986350d7900c627680630342197c0fd4019859228ec4c08c1105e2004c14b82e3032a0f6c2688c110a0a12b4276838f021612040c582bf016a0eb4186834312a600640188211003a118c31a80050f9e022c2c285ff058e0b1424188f912090a7617881cb082d09be137829c84cb004c16e839f05ce14c460882bf18da28141d28243066e0f8c2e5869304c9090e0908c2304850bae202824f0a820a544c0801305ba11fc09b824f09a230441ed82bf05d60be2178c935080a28ec4c088e512620d2c48b4221886a088409b42ef956e1dbc38d85f885db120c3268603106a1d8c453424f85b21dfc12782cc85bb0ba41e4402d8a0a06ac1c2802d08f600720cac1950a410b6e0ca82b285ab11d4168c263059f1c8c25b42cd9396260a110c525146203fe54280fe829b200c4a187e110760884455400187960f8c1f280008257284c09585c481f70f1c21280fb01fe0c9c0a64001800202442fc427d80e209f2053c4ed014e0ddc1b0419f8242061c0cf80b2851f097c17881ef03b200720cfc2e7116d017602e81fa82cf153c13b81dd033e06a440941458f0a22bc46288b3003e0b3441841038a8214b429285290e7103ee2c783c7086a109407d802f06f2059c217828f074904062c7810101f6051408142c991961f144658013059222f420985990f0a23141668823003e20c2166c0ed115e22d418b83bd0d9e19f2164c8cb117a103c459422183660882161c4650d910af63f581b310450a7621a829a837b06f44a0429b878e03fa13ec1df03f507f62d8888d0e5e1f2a0fbc1df03f9064e4f281e30a8a09f2024c4f503c61ca40fb82610a62106c0c9804883c316e439181e084b305a412c429980fe1f4a14ac02904ee07744f1429388ce1b22148c6d907b50436276810c851f11141d08978851b0a34590817f16e90a360bb817b16a10886110868a85030c641ef400f84c2003c0fd404d8c0e013213ec76d0ed6048213ac40d04e109ce2608ade84e30984171818704e21bbc0fd427184c202f40388231047600644f242518a9e0942137cc570ef909961e4870e84b7153c3b841558026217a020c04102a9000e0bf800284b307ac4c6425582ae1d52111c6b10cfa24fa0f4c1870ad905ce1e3840d03d205cc111425386320c5446b4251964e01dc4ab825080c30f1c030858e84a30cec19583c484730e2c1da4137878e10d409b874e845f110c00b81010bf1073e2a284bb039d088e0f4858e842f1dac4c142138a8e262408e844c8417068c4f282b684130b642b341e985d2096a09bc13701fd079645a88af069623120e9c433085502c651e846b042202c437b414f8cda074a04dc09b002e053a0f0c475096d074e0cf82ce839b1fd404288f2839728ec20a41c5881e0d0a0b3c3d306f20af40b38816837b27b447741b9814201c20b9c173156e26ea0d0c1dd03be0072081c103005d0676292847b06820fba094c1290f15040e1e9810282cb139403f814509c200ba086c6d906fa1cb206cc91f0f6e045443f404d8f1210b43c64021809601c2009c0d9002622bc010804d0b360434009840f0812059207bc14501ee01fc2724173871626443b34165916a2304459801f11890436009810c825b1024465412381620bb204bc47b08ba025a07bc39f028a136c26980a901ed04364c088ca82070e0c18540f983ca080a06cc02108260132049c54f0bc9013600988ca8043004c45e401d8422052a009c2d50026061c0058533003a15cc16d8199052a0a442b481cb0a461474081869f030a19fc049802101f20c8422783a506e60364170804d0f6d03e627b84610abd008600e82d500260a540e5819905220614005851d0cfe15cc2b481030d3e09d4294802101f20e0c4dd40f9835e03e206cc18706d60be200ec013030a0b5409181730892008c0098187003a0a343c3812d05ce02cc06c819d06ea002c51d81cd02ca071461c81af03420e94186810c83430d9c4a1869b12790676009801d024605940e681c509ee0b5414681730f0e04b4005840705020e7c63687a282e7040c009412d85f2079c15a41238026061416a8013003a048c0f982f905de331408181cd0016104c0e581090a6605cc0b28c2302590596009801d038a040c0e6800b0826008440187b7080e05920b9c2d50026007409181f305f2061c2b4883f0d5e07dc0f484b082cb247c47d893d121a1a1c3f0412d880e152406b41238026007408181cd0016048c16a82f90396042406a82ef04aa080426384c101b206bc203845f08c21524215883d004203e2091c01d03ea072c0098103039a048c005840708261524084802b0a660d941a280211846) (q (ReplayFast.packedGroup 6 0x24c07b803c8093072424e84f30e521d340ee81df043214bc2a7846f049a0744194403d812e024c01e80e70092232a073c0e70392024426281c103ee0512073c4f303921ca40ef81dd04c21d34316841d039209440a240c391c60d2c4954093812e03ec04984130186072424b84c5038207dc0a288ca818703ec049841301cd024e07d809701261bf4061843f02ca232a061c0970126030c07d86fd1196059e27982d704c21d3432582e3030e075c152824d13c9030e07d8093012e10f4061816589e60724297874d0e523344609414584321d3207dc14501f6030a0a6c4570471051607d800f117103ee052809704c200f40e4874d0c5a106a053c4fb0cc101de090829f16c50076237801d00ed025e04b80a701871bf446540a7812e003c46040978116030c07d804f830a10240e784030ebe042c05387e104260434002804f01360e7c494809715d90436401808511f5029e0c281cf0806042c204875f042600bc1cf815115da24a43f08097827622aa017c43d09e206142378957014e068404b802f037e09dc0d683db03f6161c33240fb8116030c07bc40901cd030e04580c301ee0306206818514761d7c08584c501f6200c3f088fb010a00142e780c1112e080a07dc4f1065e25f45fe40f7818628ec07340f18a9e13ac39240e7801e24f2061c093016b1bf40e781bc8127003c49e800f1302239c48d834b127102464a2832d12ae0c940df408b809224d2017c097005e06fc19c807680d715042028295020607544c9896a80b71504202873b052a075433a822e80b311142e9401d931e0072024c00f0dfa24ba01ec00f125d009e3b084888037110c10480fb09ed003e2408013001e0054011801b0d2a1b4c38187010092061435a810701d2009c16b826105322ca40d782930e91009e03d801500fe009403e87410d8607545778ae70f820b2c17a8af480370124209801b0026166420784090289006e00780ab015202840138023002a004c2408297130228ec0388049030a102420781070d760d0c29d80590a0200f4046801a807b02a40558501090201ec0028015004e0d0c012807d03aa00f451680b715da2b942558a2c80b3028400a80710dca006e02c801a80931cfc007404388c21442007c2c9001e061402182c9001e012402d406382761d8a024c01310761f8402480e90f6d01263f082e31156004c41d82e104c20b5c04589430092243403185d1127617c418683190b86057c041849b11f5018e16b826105c60b84009883b11561f840458049121a042c24081af00c613d411e806b0346101c394406384c209c413980628093250c23388ab002620ec2408049035e1b22024c40305c609840488adf04e60124138409185ae1aac1fb8274811713bc04585d1035e091411e8083040a057c1a7894e811717a42f886030b86253c0af820501060902035c245047a020c102894f0c0a18242d785c302be16fc3ed405b8086004c0a68043002620ec02d87b701d21f8202dc0130592003c021883b1006016c486806b0a8a078c23a84b3036623bc18b87610dc5016e009883b100606cc2a7806b0a8a078c23a8b0904ce0a242f786490a9e15140f18475161214a4298884108060a540098489061a2d8c17486d500b60b440fd406b802620ec40181b311560b0c4a04043801e0b240c2800f0592103c4c0852d0026010c16b826108c22724085863500c70e7c5854043801e0b242078013006318d4016c40f081228ec4c08013006200b402188390eba208a021c02d0086018c0fe88dd0eba2472031c1b310721d7415e40438fd620044b487f68033150420482950efe2604296806b003100c620780130216150420482950efe28ec4c0852d090200b402181f513d601ac19e803101820014045806315ee0c64413408b836608744138319160101ae21e84ed051e024a021c013130228ec204840f005a042c2408019067a010c03188270632269a031c0630a12142c59c40638d920e8c44188930696223a021c9810062004c0d9882706322c1a018c7ed074611943ff40198a5a10f400c8092805b1fcc41781b3005a1b242328908805b221444e834b11310066204855d0a820a5451d8013014e067c0c380170166075413e400f926a003c164801905e2260451d839f011a018c48288cd07c218ec32486b11265003e49a82f1130228ec01882f100320b2400782d9130228ec3bf8445005a039c0e585410a5a004c2408297106a241414180ed01e20b1c300857b00860a440f781f503f2187c2af88110bf202441ce83a105ea076415b89cd12e1010e0098835088a1dfc0c18981073e28ec296848105b20be41738c4718da1d9405988110db217e45538043062e22243c7806b040e2992021c6e30ca618f402187a6805b004c016400f85920bc400c80f7016a24d40098a3b03960b8c1738c1101660afc061800f035e18d404540b583b624d40098a3b016903de00c82f1059224d4009898114760e7c04680b58c6a00b6482802d07c218ec3248222811b0b5c13082e318da13d439a8c6f011a193a016c02d062e119c23288e880330b2400c82f1126a153c29689811476144c01884ef0ce608c40d780630117241446689a68063004c0188063802620d448280ed025100c641a8905119a0f8431d86490dc619f43fd4019926a0a7400c83cd0592151c29689810efe) (ReplayFast.packedGroup 6 0x1e42047c08f0f26003c160885a811f023c0058822811f004c40c800f10920b043c0408d834e232203bc5eb0c6e01da03dc4c30a9901de143850d12a901be10384cf119101ae1ac806080d300540dc40618b7a019a02dca7314ea1084522401b8a5e006a029c3910bb500de2d0861b07ea1ef44ad402d802e041200dc4f117dd00463c987b306961e92000c0010022025c06081850d5a059a008c0b500030044016805d005a0044000805b0036014c0168011000228ec0c282e3006e1d7c15a8a8500d2210c4f5403780de0b8c15a81210052075432e401b80a600b40088001006e0bd4008802d001e061400d40379476061415a8a85006e01843af8069801e0a5c57c8b0d15d2112c57f406185c627ac01482770cc900de17180370569014e01680110002014c02ec1850215016e51d800f05ea06143af8b0480a7061451d800f0ebe014c0f78b1480a7003c582402d802210340004011814a0002001c00f052e2f3c5d88b1508f22dda000c05b03c600b40088001030e0bd44de8003194e01c411f8060800700b417a805b0a8a0a540f18011030e000424f81fb00a607840c981c705e6061400782970832118422f8b1f07ee19ac2d9862b02e6054402e879d051a09e43118069175e297c5d68003168101a65a18b9680bb17740908ab70335014e17a8187137a075456a801700a60172030c01700bb04842b28b630831016e008802d030e000417a805b099226f202dc02d00b607c417a800f177d016e000800f09921ec4477403783f60484014801703a900c65bb844b176100b600084190a6200440c3845f006200b42a281e3133e1db2018cca700e218bc00b8076805b0b8c000800f005a0bdc2648bcf17b6060401882b503fe195c090403194ee02ec32381e717622e3c5a680370af201a2016c001001e00662648bbe8023106c000c98100220004130839f001e2f02000c01113020e7c3bf800f000207e45e040018022150429689810032090c000818505ce26041cf840f021614b40078461030e117c51f80b3076a13dc1cc8699005a2d4c53c8127162d00662a08001030a103c3bf82170216016a008c001030a0174173840f0086006419e810b001e004401886bf161e0d540304031881e00c2016c40f0eae1da43c6878901de00b2008c433030e117c05983810021018646986bf11be2084398888a80bb0614166840f02161dfc02dc00f03de006e31a8b04800315044c0877f0a5a003c20a807b05c20b9c000810300361c7422181830166022c035839f04860aec133805b04c202340fd81af00ba0a6c0308135061a023c0d7892f001e121c41a408f907232a4454405d873e0534050405b8efe1054221818301160b6402d805c80d70b6420a84ef00b60bd40fd401b800201ec20a85411302003c110801b073e01ac0468c03012501ae03d82f500f6000400d8c0300d5022e038823f0e8d01ae2a08981082a088400781fb00d61104049401b882a003c00d851118060f9c050401b882a15041738295130219c400d82f5180607ea00dc541052a01ac0ea8559002e052c29389e2800301ec20a877f0a820a544c0852d055207c40f581ef01161c7422180a9073e082c000808d0476096404786de80031c7416c8443001e006c27b80010a5611fc33680eb11c902a616c8183082a150414a800f0a2613bc054874f0202118c186892f082a110c14d813505c20bb2054c41508860bbc050c69911c9022e2a0852d130201ec20a808b01420f1c13740a180f61dfc0f885411302022c14a8415001e054413280928117105417982df094901ee3bf807b03e20b3203dc08b00f60b32049c92f01260c34107869908ca237447088cf111a1f2c1b488ec80f7093c20a800f00f60bac15683fd11ca1a641868093925e24cc4e9834681170b3412784150a820a544c08c1100f60c241758137071101ee0ef8981049e1dfc0f78c110a0a0acc1718647001e138c4fe85dd160a1ea401ec83501d21f72007c03d0152003c04081170a9e02ac045850718d9003e03d803d001e1bf4381407b80f6022e01e800f095e2c9c05580a90a0501ee009803d00fa003c03f874d0dfa01ec04586c1030a2c9c03f807d0125025e37e893480f700f400786fd0046005407d803d001e01fc3a686fd01ce003c37e8419007a02ac04b852900fa020400786fd08362cb40c28015014201c459380a90d7601fc3a6852f075610ec5b185a500f60aa407b407b801e00f40558b270152141c05086bb0dfa01ec15a4097807a003c37e8023002a025c07dc107030a24d204bc00f0dfa00f403f874d012e039e0608934812f003c37e8419007a02ac04b851b00fa020400786fd08362cb40c28015014201c459380a90d7601fc3a6852f075610ec5b185a501ce0abc07bca3f09260172073c00f007a02ac59380a90a0e028435d86fd0046199403dc1c300fe1d3424881ef00f5025e007803d01562c9c05485070dfa025c2628935081a061429d8b1c812f00f405480a101561aec15c802313c6003c37e841b0832061400a80a100e202a405586bb00fe1d3459383ab0c82169417a807b03d62054541407b80f601fc34a812b0d85003e01e800f0e8900f6009803c81270e7c40187e11156250c238892880b314bc02c403d812600f420489b7012e024c096803c812f024c01e809701ce0126024816681cf)))) (q (q (ReplayFast.packedGroup 6 0x244003803300aa295404382ab017600b45ce83eb01420e3c1dc80390c6102860168b9d017600cc00e8091054a287455e8303113e2e7c2bf83931101021e003840d006602ca016c033003a00b45158cef0bb50156514840d016500ce0198169157900ce0508a550066021c5ce805502ae001c00e816116ca029c59b85f70bba034c155805f071e178a053ca55016e01cc3348a55003a15d4155889e8143021c5ce80898122012a043c0b902ae02440438a2906a6029a043c157003a02bc52a405f913e02dc09c403994aa00743f1402d81220e3c1ca84dd1579001e0038087000e02a4048818b003a055c0b4802c800f00e400e8091000e2e745148a55082a0fc45158575008b186c2c1402d815e2af2003c039082a0244025805f14aa00741f88563181602ec1ac802d00aa00e400381090c4a05a42bf889f1579001e1c7802d00aa00e400e809114820d345cf82fb000e169c1cc86a50d4e019c55e84730aee01146508b65011204640ab8bff166d00b60508039005a107404889bf138214fc51480d7091612340ff40a180721052022c0d502c2063c005810e80730f5c1f58b9d008a02841c780390153031c52a403986aa007401c4045808a0e3c02f404587d62e741aa83d7003a02445148a55007300e40228a2a814300743cb83eb173a0e5426f8abc80bf00740944057803a1ea2022c5770c2a017a01fc0130002049200ec01d007e0244230818a803b00fc00e8091137e27040228a55055602ec02b8c390b2a253457c838f002e014409383b9173a2cdc31882fd0242325c1f8834c80af27044df8091003a00fc11b8235172d011605e87950b9d00fe00e816902c605c457c8b65007e29541558127006a2cdc02b804502f62e8466c83fb01be03fc22b4045808a295202bc01d02c62d940b48af9007e295422f8ba102f600d4155804580ea2d7a01fc01d0057031c022401d807e2e74050801d00562cdc55e80b9012226fc4e0804b14aa049c57c8cdf1736015c0c481910636055c0b5816d08be2d942af8ba1019e02a202bc091007e2e7400e8b37009629540938af907d6015c0c280b280af028400e8b37137e024401f8b9d0056012c52a812715f2337c5cd817d157a02e44e0818b02ae05841d38b65019e015c5d080a9836a06345cf8b9309b2091c115821480af02e40398091031a2e4c12382d3173e321432d402b98b60ad200ec0a1007e2e7455e80b9137e270400e85dd024a04845428af9052e00a45b2803b02b202ac5d1802b0836117c5d0817b01ce0ac45cd80570151039e62d876a805704840158017024a152c16688410286122c0e240ab807e021e5ce803186ba2e8a00ecabd003a028405c85f715f200ec1068b6502b2164c064802900622e6c0bc818d1726015e12380aa8063164c01182f5024604f200ecba3157a00fc5ce80a1003a039c0ab8af900760fc405c8073012226fc4e0823f14aa0fe41fd835d05562e8412e8b9f01020c0c07880eb173600c40c080571876108c04340eb82862564201848b01d60e3c19e40f182ae2af457c803b0a8e26fc4e08247035231645cd81810155039e57c8091110e0624204840303321d7a069ca55006601541f889c1060a0c1c18186b7173e0aac22a8c14803b00fc5ce801301a60072050c03f173a18bc01f8b9d040207ec248805714aa039c55e811b01d60e3c1c980a1068103ae019869081cf02441a989bd047e0aaa01fc355157a02d452a8395007e1a4205ac0b51745039603880c786c62e8a062c5ad026503061ca858a816b07e45cb404b847e0d7c02580c503e626f2059c013021502a60548b92815701cc108821b1a0502a6165807505c9029e1ca89a1049502861818b9e812f0fc42c14091818e2e5a03fc5d7054501b60d9821e80d3260435182e2809f14f42a1841880931c2c2d586db12f60392018c6930cc500be29780f0804b14e443f401d87d627d200cc41f08ad000e009854f0032000400182e7030a100c012846f09d602440e78049029600bc32f801c804b004c2a780190002151c0c3802508ea078c16740258032004c2a78001030a100c204810b001e18d420380968033000c62d801905ae2ca200cc003030a2c9c00a801318b60094173800f03aa00642ac84ed0062013c2098752809f020403f84e9002a008c0838b27033a14ec582403181561414139806901f10066055808100fe171c0d540038006004c2a78001004604844fe876d0ef1000e2a38003053e2cba001c0310032004c0c284030216151c204800f0292013c27584d909aa0acc203800305aa13245ef404f823a0b8c018801900260614201810b0a8e1024007806d05f2097c1ed83b10cc202843af804f15e6109c41d8803014b06cc49e40a183ce08940ec814a809f004c0c2840302161024171800f009e1d7c04bc4c9162901b60c382e30062006417b806d03be151c20389bd014e004c17180310812013c264406d801e25ec1d88bc08063004c01282e3164e00540ea80230812061400784030a76041c3a08af28033047c2a3840905c6061c0c28013001e0a5c201810b003214a428a852704ee054c12d84eb056627ac27484070e46000c2648ba300622f3a00cc013030a100c08582e3023e151c204800f0b120adc62281e30c8e01b400184070031000e009800f03de2c541e082550005024e00788590582) (q (ReplayFast.packedGroup 6 0x2394204800080a7014c476405591de150402a807b11cd01560058053104623b4446806d0fd5014e477800f0016156c2ac8a6b09de13ac4738823111a233c15e828504a6103c47240418bea09a452e811509420a9a00ec01d0081014600e8cac809f00343db404b802620cc027886d1252012c470840b082226ac488404f802620cc494804b11c2003c208840b1146240448887330f4d012e494804b122226041a5892480971e9c202804b1246004c4198901062e1f344c0863b0eee2492025c53f00f5011e0768076804720943df80850fc9007600e8706803f03b4482401d8e7a1d44209800b081e007c3638689001a061435480e9003a1bd200fc41300161b5c20484130016007c01181850ced008e20484130016007c00680ed003a0614350401f803e17042f685af004603bc1ee850d077a0a1c006868e80471dcc37386cc803f01d4039838d1296057200ec51f0b75005600a879e801b0034160802b106a00a400e84c7011e10241a58830803b00a400682c1005612fc41b400d8046007425f800d001e21bc006801d003e013c0238023001e1024207804b098612fc434887312d216c443c81b300861f9a027c023001e12fc427404b897e218a023c00d003e008c02389410982024a023c023098e023a006c01d001a008c00784c310ee008c263808f0812003c207804710d5007e011800f0096203c00f8807098e00aa025c9810055007e0078023106a00ac2618409101a103c405801f1011012620180fc808f007c43240458986244a01fc013000100ee39a80398a9e01a201bc0e104f500d627c8140806714fc33f4031839a1f6a016c40d008d00ae009883a8053008c01482c100121ea2014c009002620d2011c009001b003c4384009804600242a6853d082610243d2800d0f65008e3db80098026002401184091075008e00484090582007200bc75f139d00260098009002e0b0441d401d801e21fa00bc00f10fe0026004800f10d6003c36e800910f6104c006c34b011d0026209808f05820034209800b10620454004840f001a104c005810b0dba003c1a58597024a2b8a006c8cb0826153429e8013001e0034424800f109a0d2c427400d8582206440d834b103900260c288cb0812104c207854d009e061404788c5069622d2003c01700122e7c0038af9003a003452086250afe02d452a80350aad00360118157001a2af40b7817102c60d4c155856f181d008e05a8a55055600245cf800715f2007401a80bb0066019c5ce857f0c220ee41c7839310562af200bc01707e200a400380911382048401180df01ba00fc024401787e200a40048b9f000e2be400e8157002e295401a802d150a2d9402b845f17420aac0bd8421017627ea00bc3f100520244090801701c900a60488b37006200a41fa8ba10ada055c015800d157900a60048b9f06022cdc014803906a200dc2d18c6506de132c5d2849f073d00de59b800715f2032c00e895b02322c645d08b651736024401b4039800e2be4065801d01221884605895b02322c645d08b65173600de03e805480632cdc0048b9f000e2be400e8a55006a00dc1558031148100de52a8029166e0fc41fa8ba10556117c0038af9006a00245cf801d0176019c2ba86130e4e107c4cc8ba4805300a459b40318c421894605857f013a279a014c38f00122e7c1c98391157a2e74028809f16ca00a405d862f14a900a60038af900122e7c03c801d0c5e2954155803500ce19a42ba4009803a00a45ce803114aa28ac2bc80bb006e002459b8a8516ca01d4633817b012d002601b802d003a00a45ce803114aa28ac2ba85a10af202ec4ad8ba108be00245b2807502ee319a016c007005a2be201bc029173a007401b8575145600c452a403787e200a40228b9c806300c40158abc806300a45ce803107e202e41ca858306aa2fda018c00715f200c45b28159001900c6039800715f200745428b37019603445d0817f07ea08b405b80b514a900a60038af9003a00a455e804b001a02e40ac8b650c5e295415580610aea2a1459b803701a22e82016c0cb019a2cdc5428b64805300c40288091073602543b7830313820cfc114879a801b022452a800715f200a40658b37001a032405c803b003a01942ba861b0556065c1a640298172001c57c803b003a022452a8029173e190c32d40298112295402980b9000e2be401d8083003a012c155806b00be02b42ba8577071e086c2d0859d01ea0f5c0168ba112b62cdc0908a850052092406f805703a6021c1c5402d800e007405c8083009601ac2bf86110606020422f802d001200e204bcba1075e1bca044c08900a72e741aa8b9d049616142cf8c97003a001c57c803b00a60f6404b80f30496161430b8c970b020e5403982fd0b06036c18e85610a6e06c413685b6812f001c57c80cb019a2cdc5b280971509014e12585850b3e02e401d80c1001a03d201cc41f00722d92025c0310096014c52a4087905a02c2025c3f1009602e400e800715f200ec03385750c360d340068087166e0fec5d08073010202445d283b10d5e06dc5cd4087803a158c6058081000e2be40488b1912b62e6c5d080558d022e92029c0910041012e048804b055500e60038af902b203342ba8257028e05ec0bc8ba117360ebc09e8b96806728ac6778052805b0ebc53886f9071e2af405c83b8800f) (ReplayFast.packedGroup 6 0x288c05c8001004a01540dd8511006e01aa000c0090196002c006854b035e005c17a81ef07fe001c00e817d054200040284017802e1bea018c00907d60f8c009800d0c52110c208804902ea02fc00c402f8026003451b802d80121044029402b81da011c062402780ee022a002c2d9000900965278b31024e2bca00cc79b02c6024c00c802380a6016a00dc05314ed005e03381fa802b060c5144009926a000c4654005811e0182001c0090f6e006c0178035030a017400180150056001417080171286004c00681870a420264012839f021a2b3a00bc02b001200540c2805d002600d43db800d004e21fa002c02b0012061402e80130f6e0034016802b002a000c0c2805d002600d4004802f013e02240188023002e026c0888004802f01cc2ca80168063250c00987b7001a09ac59d808d026a081c039804b0fe2021c390891e805b010c2f4860300c622aa00ac009002620ec017843d0012000c0c2805d002600d43db800d002a21fc134802d00ae0cd4236890d061a2772016c09f0d3a17a44a1894108d215ac1dd85ef0ca213341b3807514ba0efc026891e802b10f400480031286061402e8013006a00bc3db800d013e00941cf8b1713e200540858403007d00960f1809f1006010c45585e9040e180c046831105c204d409d89cd0095000e009800910760194001843d030a01740098035001200bc3db800d013e00c403d85ef0bd217c4324857110fe01040128941123e1c8408a890d005a0cd449e8131100602543714025804a247a020c09f087a100c02f809101410096012807b0e42243402080910139009e04f80270d39019600480131076019400184030012061402e887f0f6e03642544065806a0614004805d0b2a004c086801680bf0034018890d0be218f455a405d80121f8201ac035001206143f04035802600243db800d006a002402e802f013e22ac2f885c3186601cc09a815a80bb004c004883b030a1edc006809f0216017402f88c9013e22544bf806880bf17c42e1809f11f601a402f808280bb00243db802f030a004c08582d7001a027c4bf80350be201942e1808902b609fc09a893d00960eec02e4035802600d2032c5f10b86017e61988aa80bb17c431e828112190136201890c806301ec143402f830a07a2013c5f10b8604340af4023805e1fa200dc013001220ec004801b04c2009c12f80130f6e003401182970036004c00487b7001a1d4c1ed84510766049406c8b528047200c43f80031156250c661807f095e029200dc02308060024486801b001223ec04f80090f6e008c0098407006218fc2f9800d006b010c41d403180da0f82011c01b004e098c13080130012061417a8753006a00c420680228063002417a80270ea600c401ac1e30a8a27dc01f40318062004c00487b7001a061404f8125006a044c039883b0fc2281c45540358f6e003406c8adc8063002420c402381321edc00b890d004601e4018401b830a009c130801b0b9e18bc0f680e30749006e00980090f6e00343a982f704c2009c1ed80350c52006c02b402f810a2252013c027005e10ec02680090f6e0174009800d17be13140fc848f14f202545eb405d801210ec00987b7001a27c4032404d873e153c2758064805f009c00480130f6e003404f804d005e042c58a84c503f2014c511404d8012250c4a084690056098400980090f6e003404f880300de22aa021c09f119222aa015c0090055009e0048941002624f441d8261002600243db800d013e017c40140098026025c0068773081e00242618413013e010c3d787a1009e009a021c05d0026025c0068773081e002426184131302027c0538043007201a41cf833d0f5e013458d40a78f5e06cc3b2405d8026103c02e4097830a104c2078013013e042c0538097161d029e20780130216027c20980530c5e288a04fc09f0026061431a40a1810e01d204fc40f030a1edc04f80e9081e1f8204fc0131389022e0458074813b01dc03a40018692000204bc355000102561ad8000809710ac0254093885e012a048c37d0095023e21c804a811710d402540898866012a043c3cd0095020e2a8804a808b011448a40818d32000203ec36301150136240804c80f709ac134884480f326a443f4077878e012a03ac429009501ce27e804a80db0c4c000406989ea10f4034403b80761c12035c03b029d01a601d8c1280cf00ec0d24065807608ca030c03b0abd015e455883b127a200c02b894280bf06cc145405784d6269202ac03b12de0552027c317000100ee027803a80a70d64000403b80762762027c52d1196013c0fa82610a5e14b429987b7001a26bc49e852d00a606cc40140538a5a00aa027c9ef007714b4299804e800323bc4c088eb11ca23bc00086fd11de102446e8793081e004c02a4001802622bc02988ef000200ec23088e480a7239c477808f11ca208c15e840f05161e4c07688d6800322bc000805309de23b2000c00b104623bc4c088eb0002216c02b88e7011e09a42c887ea80af000404788ef1302014c275807b10ae14fc1cf88dd00021e4c092878280ab235c4d9885a80a7023c265800111de002c02988e71046216c2338269134a1fac27a88cf11ca102420788dd0e6e235a029c8ef1302023c261849480032234005882300a60154477855309e60984473800f001609ac33c81af0532))) (q (ReplayFast.packedGroup 4 0x5e0c287a8802300a45ef40078016004c00080070e622412005c013000620d2003c01f1069000600480490822001c1f383eb0002002c207801105ae144400b83f704fe2adc608862f055a19bc0138ad70032008a00bc039001100564c0800880230044004840f0ff90046004800707d60004208800b081e004400680170986005200bc0090022005c208800b0092001c4c0830d0002103c3ee800d106a03a43cc80c30089005e00484110016003400383eb0002103c00ac03d162900460088008800f00240038001081e300a003c0090822002c20780068003002400b800108861044005840f0a9a146c1f78015000f001c0404019801a04a200bc00908860b642088183002e01f403889f90add005e004841100020204004841100160034008c40f0f510006004844305b21044005840f0002251c0c180210c52001e00687a88003002400084110dba060c010801b00121044005800d00920042000c009091e12fc024854b0aa6110c16c83eb0dd60f8c208800b030600fc010812500021dcc003801704c207bc17a80a701461dea003c0090092154c22182d907d61bac01f848f0a960f8c208800b00aa071c1fb803a8003002402482d90aa6110c1f586eb007e049420881830042103c24784bf0a960f8c005800d005e00b400c8031142a) (q (ReplayFast.packedGroup 3 0x3c00180ed000e131c00280130002042c0068b148007000c3d440078012003c0018001132a130c00280130c6a0044003892e8023000c00a8930801f00040018904800f013c3ac4005801200140078001030a0b640058905114e09ac3d480ed00561c8440f813f122e00cc4c5804f00b224ba002c013003200040c28905000a005c0c2801c800b06144538009002e00440c2892f000e12e4041800509d60e7a008c1850f52006c00081850022241400ec00b003e03b4023881f0b5a013c00e812e803f09ac1348846803b00240058033003a1ccc48b401d908e04544504011801200440c284c3125d006e0098019801a) (ReplayFast.packedGroup 1 0x9000a000c0008007000600143e8400180020792004c0011179001e2078008800b104c004400388120022000c0090016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21779 : (runProg 6 (evenMask 217) (s21779,get4 s21779 0) p21779).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H2 := by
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  intro h23 h35 h40 h56 h64 h76 h79 h80 h84 h92 h93 h99 h108 h120 h127
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u39 := (R u40 (R u35 (R u7 Z1984 7) 35) 40)
  have u104 := (R u40 Z2030 40)
  have u44 := (R u108 Z2242 108)
  have u55 := (R u64 (R u56 (R u40 Z2886 40) 56) 64)
  have u52 := (R u64 (R u56 (R u40 Z2895 40) 56) 64)
  have u24 := (R u64 (R u56 (R u40 Z2898 40) 56) 64)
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
  have u63 := (R u64 (R u62 (R u56 Z3266 56) 62) 64)
  have u60 := (R u64 (R u62 (R u56 Z3275 56) 62) 64)
  have u48 := (R u64 (R u62 (R u56 Z3278 56) 62) 64)
  have u32 := (R u64 (R u62 (R u56 Z3279 56) 62) 64)
  have u3 := (R u35 (R u7 (R u1 Z101 1) 7) 35)
  have good : Claims4 f s21779 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5309 u63 63) u127 127),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R u84 Z1021 84) u92 92),Z6664,(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,(R Z2241 u99 99),Z3585⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5513 u32 32) u93 93),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1291,Z6860,Z1291,Z1291⟩,Z2560,(R (R Z3996 u76 76) u93 93)⟩,⟨⟨Z484,(R (R Z5767 u63 63) u127 127),Z484,Z484⟩,⟨(R u35 (R u1 Z1672 1) 35),Z7110,(R u35 (R u1 Z1672 1) 35),(R u35 (R u1 Z1672 1) 35)⟩,(R Z2874 u120 120),(R (R Z4416 u60 60) u93 93)⟩,⟨⟨(R u7 Z725 7),Z6136,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1911,(R Z7491 u92 92),Z1911,Z1911⟩,Z3372,(R (R Z4826 u32 32) u76 76)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z5357,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z6737 u24 24),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,Z2310,Z3647⟩,⟨⟨(R u71 Z318 71),(R (R (R Z5558 u63 63) u93 93) u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1358,Z6898,Z1358,Z1358⟩,(R u35 Z2629 35),(R Z4067 u93 93)⟩,⟨⟨(R (R Z541 u76 76) u79 79),(R (R (R Z5822 u48 48) u63 63) u127 127),(R (R Z541 u76 76) u79 79),(R (R Z541 u76 76) u79 79)⟩,⟨Z1739,(R Z7178 u92 92),Z1739,Z1739⟩,(R u121 Z2959 121),Z4520⟩,⟨⟨(R u65 Z847 65),Z6248,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1969,(R Z7594 u92 92),Z1969,Z1969⟩,Z3422,(R (R (R Z4867 u63 63) u76 76) u127 127)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5423 u93 93),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1126,(R Z6763 u55 55),Z1126,Z1126⟩,(R u126 Z2391 126),Z3716⟩,⟨⟨(R u71 Z363 71),(R (R (R Z5642 u32 32) u63 63) u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1397,Z6974,Z1397,Z1397⟩,(R u84 Z2702 84),Z4224⟩,⟨⟨Z615,(R (R (R Z5868 u60 60) u63 63) u127 127),Z615,Z615⟩,⟨Z1761,(R Z7228 u92 92),Z1761,Z1761⟩,(R u121 Z3048 121),(R Z4688 u60 60)⟩,⟨⟨Z897,(R Z6412 u92 92),Z897,Z897⟩,⟨(R u57 Z2091 57),(R (R (R Z7696 u24 24) u55 55) u92 92),(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3454,(R (R Z4951 u63 63) u127 127)⟩⟩,⟨⟨⟨Z156,Z5458,Z156,Z156⟩,⟨(R u84 Z1219 84),Z6821,(R u84 Z1219 84),(R u84 Z1219 84)⟩,(R u108 (R u80 Z2493 80) 108),Z3833⟩,⟨⟨(R u65 Z430 65),(R (R Z5686 u63 63) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1553,Z7047,Z1553,Z1553⟩,Z2766,Z4340⟩,⟨⟨(R u80 Z679 80),(R Z6028 u55 55),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z1860,(R Z7310 u92 92),Z1860,Z1860⟩,Z3317,(R (R (R Z4750 u63 63) u76 76) u127 127)⟩,⟨⟨(R u84 Z950 84),(R Z6512 u24 24),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z7770,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,Z3524,(R (R (R Z5056 u60 60) u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z5317,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z1044 u23 23),Z6713,(R Z1044 u23 23),(R Z1044 u23 23)⟩,(R u108 Z2274 108),Z3595⟩,⟨⟨Z269,(R (R Z5525 u48 48) u93 93),Z269,Z269⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z6881 u52 52),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z4011 u76 76)⟩,⟨⟨(R Z488 u76 76),(R (R Z5782 u63 63) u127 127),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u65 Z1704 65),(R Z7122 u24 24),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u57 Z2945 57),Z4472⟩,⟨⟨(R u80 (R (R Z805 u76 76) u79 79) 80),(R Z6168 u55 55),(R u80 (R (R Z805 u76 76) u79 79) 80),(R u80 (R (R Z805 u76 76) u79 79) 80)⟩,⟨Z1921,(R Z7516 u24 24),Z1921,Z1921⟩,Z3378,(R Z4839 u76 76)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z5376,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1105,Z6742,Z1105,Z1105⟩,Z2342,Z3663⟩,⟨⟨(R u71 Z325 71),(R (R (R Z5583 u63 63) u93 93) u127 127),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1378,(R Z6906 u24 24),Z1378,Z1378⟩,Z2652,Z4083⟩,⟨⟨Z549,(R (R (R Z5837 u60 60) u63 63) u127 127),Z549,Z549⟩,⟨Z1744,Z7185,Z1744,Z1744⟩,(R u121 Z2963 121),(R (R Z4586 u63 63) u127 127)⟩,⟨⟨(R u65 Z854 65),Z6272,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1974 u104 104),Z7620,(R Z1974 u104 104),(R Z1974 u104 104)⟩,Z3428,(R (R (R (R Z4888 u48 48) u63 63) u76 76) u127 127)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5431 u32 32),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u71 Z1161 71),Z6773,(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2401,Z3756⟩,⟨⟨Z387,(R (R (R Z5649 u32 32) u63 63) u127 127),Z387,Z387⟩,⟨(R (R (R Z1420 u20 20) u32 32) u60 60),(R Z6993 u92 92),(R (R (R Z1420 u20 20) u32 32) u60 60),(R (R (R Z1420 u20 20) u32 32) u60 60)⟩,(R Z2713 u120 120),Z4276⟩,⟨⟨Z624,Z5964,Z624,Z624⟩,⟨(R u35 Z1767 35),(R Z7242 u24 24),(R u35 Z1767 35),(R u35 Z1767 35)⟩,(R Z3069 u127 127),(R Z4716 u60 60)⟩,⟨⟨(R u84 Z903 84),(R Z6448 u55 55),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u121 Z2117 121),(R (R Z7721 u24 24) u52 52),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3493,(R Z4987 u32 32)⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),Z5476,(R (R Z164 u3 3) u20 20),(R (R Z164 u3 3) u20 20)⟩,⟨(R u57 Z1239 57),(R Z6831 u24 24),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u57 Z2518 57),Z3854⟩,⟨⟨Z452,Z5698,Z452,Z452⟩,⟨(R (R Z1600 u79 79) u93 93),(R Z7058 u92 92),(R (R Z1600 u79 79) u93 93),(R (R Z1600 u79 79) u93 93)⟩,Z2771,Z4356⟩,⟨⟨(R u80 Z689 80),Z6040,(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1879,Z7329,Z1879,Z1879⟩,Z3322,(R Z4787 u76 76)⟩,⟨⟨(R u84 Z999 84),(R Z6536 u92 92),(R u84 Z999 84),(R u84 Z999 84)⟩,(R u108 Z2175 108),Z3563,(R (R Z5233 u60 60) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z5323,(R (R u1 Z18 1) u3 3),(R (R u1 Z18 1) u3 3)⟩,⟨(R Z1070 u93 93),Z6719,(R Z1070 u93 93),(R Z1070 u93 93)⟩,(R u108 Z2282 108),Z3613⟩,⟨⟨Z291,(R Z5534 u93 93),Z291,Z291⟩,⟨(R Z1337 u92 92),Z6887,(R Z1337 u92 92),(R Z1337 u92 92)⟩,Z2602,(R (R Z4022 u48 48) u76 76)⟩,⟨⟨(R Z492 u76 76),(R (R Z5795 u63 63) u127 127),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1720,(R Z7131 u92 92),Z1720,Z1720⟩,(R u121 Z2950 121),Z4484⟩,⟨⟨(R u80 (R (R Z809 u76 76) u79 79) 80),(R Z6192 u24 24),(R u80 (R (R Z809 u76 76) u79 79) 80),(R u80 (R (R Z809 u76 76) u79 79) 80)⟩,⟨(R u40 Z1925 40),Z7533,(R u40 Z1925 40),(R u40 Z1925 40)⟩,Z3385,(R (R Z4847 u60 60) u76 76)⟩⟩,⟨⟨⟨Z35,(R (R Z5389 u63 63) u127 127),Z35,Z35⟩,⟨Z1115,Z6751,Z1115,Z1115⟩,Z2347,Z3691⟩,⟨⟨(R u71 Z332 71),(R Z5613 u32 32),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1386,(R Z6915 u52 52),Z1386,Z1386⟩,(R Z2662 u99 99),Z4100⟩,⟨⟨(R Z570 u44 44),(R (R (R Z5846 u48 48) u63 63) u127 127),(R Z570 u44 44),(R Z570 u44 44)⟩,⟨Z1753,(R Z7205 u92 92),Z1753,Z1753⟩,(R u126 (R u121 Z2997 121) 126),(R (R Z4620 u63 63) u127 127)⟩,⟨⟨Z873,(R Z6364 u92 92),Z873,Z873⟩,⟨(R u71 Z2019 71),(R (R Z7650 u52 52) u92 92),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3439,(R Z4894 u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5444,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u71 Z1169 71),Z6798,(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2432,Z3780⟩,⟨⟨Z410,Z5663,Z410,Z410⟩,⟨(R (R Z1470 u30 30) u61 61),Z7003,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R (R Z2744 u54 54) u61 61),(R Z4306 u60 60)⟩,⟨⟨(R (R Z649 u79 79) u93 93),Z5984,(R (R Z649 u79 79) u93 93),(R (R Z649 u79 79) u93 93)⟩,⟨(R (R u35 (R Z1791 u3 3) 35) u39 39),(R Z7254 u92 92),(R (R u35 (R Z1791 u3 3) 35) u39 39),(R (R u35 (R Z1791 u3 3) 35) u39 39)⟩,(R u126 (R u121 Z3156 121) 126),(R (R (R Z4731 u60 60) u63 63) u127 127)⟩,⟨⟨Z909,Z6470,Z909,Z909⟩,⟨(R u121 Z2125 121),(R (R Z7740 u55 55) u92 92),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3500,Z5017⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R (R Z5493 u48 48) u63 63) u127 127),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u121 Z1265 121),(R Z6840 u92 92),(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R u121 Z2541 121),Z3875⟩,⟨⟨Z460,Z5717,Z460,Z460⟩,⟨Z1634,(R Z7084 u24 24),Z1634,Z1634⟩,(R u126 Z2815 126),(R Z4376 u93 93)⟩,⟨⟨(R u80 Z693 80),Z6080,(R u80 Z693 80),(R u80 Z693 80)⟩,⟨(R Z1897 u39 39),(R Z7347 u24 24),(R Z1897 u39 39),(R Z1897 u39 39)⟩,Z3337,(R (R Z4797 u60 60) u76 76)⟩,⟨⟨(R u84 Z1006 84),(R (R Z6568 u55 55) u92 92),(R u84 Z1006 84),(R u84 Z1006 84)⟩,Z2189,Z3569,(R Z5275 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5340 u32 32),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1075 u93 93),Z6723,(R Z1075 u93 93),(R Z1075 u93 93)⟩,(R u108 (R Z2292 u76 76) 108),Z3641⟩,⟨⟨Z297,(R Z5542 u93 93),Z297,Z297⟩,⟨Z1346,(R Z6891 u92 92),Z1346,Z1346⟩,Z2610,(R (R (R Z4048 u63 63) u76 76) u127 127)⟩,⟨⟨(R Z515 u3 3),Z5803,(R Z515 u3 3),(R Z515 u3 3)⟩,⟨Z1729,Z7139,Z1729,Z1729⟩,(R u121 Z2955 121),Z4500⟩,⟨⟨(R u1 Z823 1),Z6224,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1956,(R Z7582 u24 24),Z1956,Z1956⟩,Z3410,(R Z4862 u76 76)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5414 u63 63) u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1121,Z6756,Z1121,Z1121⟩,(R u126 Z2384 126),Z3710⟩,⟨⟨(R u40 (R u7 Z338 7) 40),(R (R Z5632 u32 32) u48 48),(R u40 (R u7 Z338 7) 40),(R u40 (R u7 Z338 7) 40)⟩,⟨(R Z1390 u92 92),Z6924,(R Z1390 u92 92),(R Z1390 u92 92)⟩,Z2694,Z4208⟩,⟨⟨Z602,(R (R Z5856 u63 63) u127 127),Z602,Z602⟩,⟨Z1757,Z7219,Z1757,Z1757⟩,(R u57 Z3033 57),(R (R Z4666 u48 48) u60 60)⟩,⟨⟨(R Z888 u20 20),(R Z6400 u55 55),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R (R u40 (R Z2052 u39 39) 40) u48 48),(R Z7676 u52 52),(R (R u40 (R Z2052 u39 39) 40) u48 48),(R (R u40 (R Z2052 u39 39) 40) u48 48)⟩,Z3446,Z4928⟩⟩,⟨⟨⟨Z87,(R Z5452 u60 60),Z87,Z87⟩,⟨(R u71 Z1175 71),Z6812,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R (R Z2451 u79 79) u127 127),Z3805⟩,⟨⟨(R u65 Z422 65),(R Z5673 u48 48),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u126 Z1542 126),Z7040,(R u126 Z1542 126),(R u126 Z1542 126)⟩,Z2755,(R Z4316 u93 93)⟩,⟨⟨Z657,Z5996,Z657,Z657⟩,⟨(R u40 (R u35 Z1825 35) 40),(R Z7264 u55 55),(R u40 (R u35 Z1825 35) 40),(R u40 (R u35 Z1825 35) 40)⟩,(R u126 Z3207 126),(R Z4745 u76 76)⟩,⟨⟨(R (R (R Z940 u3 3) u20 20) u23 23),(R (R Z6494 u24 24) u92 92),(R (R (R Z940 u3 3) u20 20) u23 23),(R (R (R Z940 u3 3) u20 20) u23 23)⟩,⟨Z2145,(R (R Z7757 u52 52) u92 92),Z2145,Z2145⟩,Z3517,Z5025⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5499,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u121 Z1277 121),(R (R Z6847 u55 55) u92 92),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u121 Z2548 121),(R Z3976 u76 76)⟩,⟨⟨Z472,(R (R Z5746 u63 63) u127 127),Z472,Z472⟩,⟨(R (R Z1654 u92 92) u128 128),(R Z7097 u92 92),(R (R Z1654 u92 92) u128 128),(R (R Z1654 u92 92) u128 128)⟩,Z2863,(R Z4388 u93 93)⟩,⟨⟨(R u7 Z719 7),Z6120,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1902,Z7364,Z1902,Z1902⟩,Z3353,(R Z4805 u76 76)⟩,⟨⟨(R u84 Z1015 84),Z6592,(R u84 Z1015 84),(R u84 Z1015 84)⟩,(R u108 Z2219 108),Z3579,(R Z5292 u48 48)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z5312 u60 60) u63 63) u127 127),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R u84 Z1022 84) u92 92),(R Z6672 u55 55),(R (R u84 Z1022 84) u92 92),(R (R u84 Z1022 84) u92 92)⟩,(R u108 Z2269 108),Z3589⟩,⟨⟨Z247,(R Z5521 u93 93),Z247,Z247⟩,⟨Z1302,(R Z6861 u52 52),Z1302,Z1302⟩,(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z4002 u76 76)⟩,⟨⟨Z485,(R Z5768 u48 48),Z485,Z485⟩,⟨(R u65 Z1692 65),Z7112,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R (R Z2875 u120 120) u127 127),(R (R Z4464 u32 32) u60 60)⟩,⟨⟨(R u80 Z798 80),Z6146,(R u80 Z798 80),(R u80 Z798 80)⟩,⟨Z1914,Z7492,Z1914,Z1914⟩,Z3373,(R (R Z4834 u32 32) u76 76)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z5362 u63 63) u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R (R Z1102 u24 24) u30 30) u54 54),(R Z6738 u92 92),(R (R (R Z1102 u24 24) u30 30) u54 54),(R (R (R Z1102 u24 24) u30 30) u54 54)⟩,(R (R Z2316 u46 46) u61 61),Z3649⟩,⟨⟨(R u71 Z319 71),(R (R (R Z5565 u63 63) u93 93) u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1363,(R Z6899 u52 52),Z1363,Z1363⟩,(R u35 Z2633 35),(R Z4068 u93 93)⟩,⟨⟨(R Z543 u76 76),(R (R Z5827 u63 63) u127 127),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1740,Z7179,Z1740,Z1740⟩,(R u121 Z2960 121),Z4524⟩,⟨⟨(R u65 Z849 65),(R Z6252 u24 24),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1971 u104 104),(R (R Z7595 u52 52) u92 92),(R Z1971 u104 104),(R Z1971 u104 104)⟩,Z3424,(R Z4872 u76 76)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5427 u93 93),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1127,Z6767,Z1127,Z1127⟩,(R u126 Z2393 126),Z3733⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z5643 u32 32),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R (R Z1415 u20 20) u32 32),Z6976,(R (R Z1415 u20 20) u32 32),(R (R Z1415 u20 20) u32 32)⟩,(R u84 Z2707 84),(R Z4248 u60 60)⟩,⟨⟨Z618,(R (R (R Z5871 u60 60) u63 63) u127 127),Z618,Z618⟩,⟨Z1762,Z7232,Z1762,Z1762⟩,(R u121 Z3058 121),(R (R Z4690 u63 63) u127 127)⟩,⟨⟨Z899,Z6416,Z899,Z899⟩,⟨(R u57 Z2095 57),(R Z7699 u24 24),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3456,Z4954⟩⟩,⟨⟨⟨Z159,Z5468,Z159,Z159⟩,⟨(R u84 Z1225 84),Z6823,(R u84 Z1225 84),(R u84 Z1225 84)⟩,Z2507,Z3837⟩,⟨⟨(R u65 Z431 65),(R Z5687 u48 48),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1574 u23 23) u32 32),(R Z7051 u52 52),(R (R Z1574 u23 23) u32 32),(R (R Z1574 u23 23) u32 32)⟩,Z2767,(R Z4342 u48 48)⟩,⟨⟨(R u80 Z680 80),Z6030,(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R u108 Z1864 108),Z7314,(R u108 Z1864 108),(R u108 Z1864 108)⟩,Z3318,(R Z4780 u76 76)⟩,⟨⟨(R u84 Z952 84),(R Z6524 u24 24),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u108 Z2164 108),Z7784,(R u108 Z2164 108),(R u108 Z2164 108)⟩,Z3527,Z5193⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5318,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1046 u23 23),Z6715,(R Z1046 u23 23),(R Z1046 u23 23)⟩,(R u108 Z2276 108),Z3609⟩,⟨⟨Z270,(R Z5526 u93 93),Z270,Z270⟩,⟨(R (R Z1314 u30 30) u58 58),(R (R Z6883 u52 52) u55 55),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,Z2589,(R Z4012 u76 76)⟩,⟨⟨(R Z489 u76 76),(R (R Z5785 u63 63) u127 127),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R Z1706 u99 99),(R (R Z7127 u24 24) u55 55),(R Z1706 u99 99),(R Z1706 u99 99)⟩,(R u57 Z2946 57),Z4474⟩,⟨⟨(R u80 (R (R Z806 u76 76) u79 79) 80),Z6172,(R u80 (R (R Z806 u76 76) u79 79) 80),(R u80 (R (R Z806 u76 76) u79 79) 80)⟩,⟨Z1922,(R Z7522 u92 92),Z1922,Z1922⟩,Z3380,(R (R Z4842 u48 48) u76 76)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5377,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1106,Z6745,Z1106,Z1106⟩,Z2344,Z3670⟩,⟨⟨(R u71 Z326 71),(R (R (R (R Z5586 u60 60) u63 63) u93 93) u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1379,(R Z6907 u92 92),Z1379,Z1379⟩,Z2657,Z4084⟩,⟨⟨Z554,(R Z5838 u48 48),Z554,Z554⟩,⟨Z1746,(R Z7187 u55 55),Z1746,Z1746⟩,(R u121 Z2964 121),(R (R Z4588 u63 63) u127 127)⟩,⟨⟨(R u65 Z856 65),Z6284,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1975,(R Z7637 u24 24),Z1975,Z1975⟩,Z3430,(R Z4889 u76 76)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5432 u32 32),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u71 Z1163 71),(R Z6777 u52 52),(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R (R Z2423 u39 39) u48 48),Z3763⟩,⟨⟨(R u1 Z389 1),(R (R (R (R Z5652 u32 32) u60 60) u63 63) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1461,(R Z6995 u92 92),Z1461,Z1461⟩,Z2719,Z4278⟩,⟨⟨Z625,Z5968,Z625,Z625⟩,⟨(R u35 Z1773 35),(R (R Z7247 u24 24) u55 55),(R u35 Z1773 35),(R u35 Z1773 35)⟩,(R u108 Z3105 108),(R (R Z4718 u63 63) u127 127)⟩,⟨⟨(R u84 Z904 84),(R Z6452 u24 24),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u121 Z2119 121),(R (R Z7722 u24 24) u55 55),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3495,(R (R Z5001 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R Z165 u3 3) u20 20),(R (R Z5480 u63 63) u127 127),(R (R Z165 u3 3) u20 20),(R (R Z165 u3 3) u20 20)⟩,⟨(R u57 Z1242 57),(R Z6833 u24 24),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u57 Z2521 57),Z3861⟩,⟨⟨Z453,(R (R Z5701 u63 63) u127 127),Z453,Z453⟩,⟨(R (R (R Z1603 u79 79) u93 93) u127 127),Z7062,(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127)⟩,(R u126 Z2803 126),(R Z4362 u60 60)⟩,⟨⟨(R u80 Z690 80),(R Z6060 u24 24),(R u80 Z690 80),(R u80 Z690 80)⟩,⟨Z1888,(R Z7333 u92 92),Z1888,Z1888⟩,Z3325,(R Z4793 u76 76)⟩,⟨⟨(R u84 Z1000 84),(R Z6548 u92 92),(R u84 Z1000 84),(R u84 Z1000 84)⟩,(R u108 Z2177 108),Z3564,(R (R Z5257 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5330 u93 93),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1072,(R Z6720 u24 24),Z1072,Z1072⟩,(R u108 Z2285 108),Z3620⟩,⟨⟨Z294,(R Z5537 u93 93),Z294,Z294⟩,⟨Z1339,Z6888,Z1339,Z1339⟩,Z2605,(R (R Z4042 u60 60) u76 76)⟩,⟨⟨Z493,(R Z5796 u48 48),Z493,Z493⟩,⟨Z1723,(R Z7134 u92 92),Z1723,Z1723⟩,(R u121 Z2951 121),(R Z4486 u48 48)⟩,⟨⟨Z811,(R Z6196 u92 92),Z811,Z811⟩,⟨(R u40 Z1928 40),(R Z7568 u92 92),(R u40 Z1928 40),(R u40 Z1928 40)⟩,Z3386,(R (R (R Z4848 u63 63) u76 76) u127 127)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5396 u63 63) u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1116,Z6752,Z1116,Z1116⟩,(R u126 Z2377 126),Z3696⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R (R (R Z5616 u32 32) u63 63) u127 127),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨Z1387,Z6919,Z1387,Z1387⟩,(R Z2663 u99 99),Z4108⟩,⟨⟨(R (R Z572 u16 16) u44 44),(R (R (R Z5849 u48 48) u63 63) u127 127),(R (R Z572 u16 16) u44 44),(R (R Z572 u16 16) u44 44)⟩,⟨Z1754,Z7206,Z1754,Z1754⟩,(R u126 (R u121 Z2998 121) 126),(R (R Z4648 u63 63) u127 127)⟩,⟨⟨Z882,Z6368,Z882,Z882⟩,⟨(R u71 Z2023 71),Z7654,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3441,(R (R (R Z4897 u63 63) u76 76) u127 127)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5448,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u71 Z1171 71),Z6800,(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2438,Z3782⟩,⟨⟨(R u65 Z415 65),Z5666,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z7015 u55 55),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,Z2746,(R Z4308 u60 60)⟩,⟨⟨(R Z650 u93 93),(R Z5988 u24 24),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1818,(R (R Z7256 u55 55) u92 92),Z1818,Z1818⟩,(R u126 Z3197 126),(R (R (R Z4732 u60 60) u63 63) u127 127)⟩,⟨⟨Z910,Z6472,Z910,Z910⟩,⟨(R u121 Z2126 121),(R Z7742 u92 92),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3501,(R Z5019 u60 60)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5494,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u121 Z1270 121),(R Z6842 u92 92),(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R u121 Z2542 121),Z3881⟩,⟨⟨Z461,(R Z5723 u60 60),Z461,Z461⟩,⟨(R u80 Z1635 80),(R Z7085 u92 92),(R u80 Z1635 80),(R u80 Z1635 80)⟩,(R u126 Z2816 126),(R Z4380 u93 93)⟩,⟨⟨Z695,Z6092,Z695,Z695⟩,⟨Z1898,(R Z7356 u92 92),Z1898,Z1898⟩,Z3339,(R (R (R Z4798 u63 63) u76 76) u127 127)⟩,⟨⟨(R u84 Z1008 84),Z6572,(R u84 Z1008 84),(R u84 Z1008 84)⟩,(R u35 Z2200 35),Z3570,(R (R Z5276 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5343 u32 32),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1076,Z6725,Z1076,Z1076⟩,(R u108 (R Z2293 u76 76) 108),Z3642⟩,⟨⟨Z298,(R (R Z5544 u48 48) u93 93),Z298,Z298⟩,⟨Z1347,Z6892,Z1347,Z1347⟩,Z2611,Z4056⟩,⟨⟨(R Z519 u3 3),(R (R Z5806 u63 63) u127 127),(R Z519 u3 3),(R Z519 u3 3)⟩,⟨Z1734,(R Z7151 u55 55),Z1734,Z1734⟩,(R u121 Z2956 121),(R Z4506 u60 60)⟩,⟨⟨(R u65 Z840 65),(R Z6232 u55 55),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1957,(R Z7588 u92 92),Z1957,Z1957⟩,Z3412,(R Z4863 u76 76)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z5417 u60 60) u63 63) u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1123,Z6758,Z1123,Z1123⟩,(R u126 Z2386 126),Z3712⟩,⟨⟨(R u40 (R u7 Z341 7) 40),(R (R Z5634 u32 32) u48 48),(R u40 (R u7 Z341 7) 40),(R u40 (R u7 Z341 7) 40)⟩,⟨(R Z1391 u92 92),Z6926,(R Z1391 u92 92),(R Z1391 u92 92)⟩,(R u84 Z2696 84),Z4216⟩,⟨⟨Z609,(R (R Z5859 u63 63) u127 127),Z609,Z609⟩,⟨Z1758,Z7221,Z1758,Z1758⟩,(R u57 Z3034 57),(R (R (R Z4670 u48 48) u63 63) u127 127)⟩,⟨⟨(R u84 Z891 84),Z6404,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z2083,(R (R Z7689 u24 24) u92 92),Z2083,Z2083⟩,Z3447,Z4946⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5453 u63 63) u127 127),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1209 84),(R Z6817 u55 55),(R u84 Z1209 84),(R u84 Z1209 84)⟩,(R (R Z2452 u79 79) u127 127),Z3806⟩,⟨⟨(R u65 Z424 65),Z5676,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u126 Z1544 126),Z7041,(R u126 Z1544 126),(R u126 Z1544 126)⟩,Z2758,Z4322⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),Z6006,(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨(R u40 Z1831 40),Z7266,(R u40 Z1831 40),(R u40 Z1831 40)⟩,(R u126 Z3208 126),(R Z4746 u76 76)⟩,⟨⟨(R (R (R Z942 u3 3) u20 20) u23 23),(R (R Z6496 u24 24) u92 92),(R (R (R Z942 u3 3) u20 20) u23 23),(R (R (R Z942 u3 3) u20 20) u23 23)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R Z7766 u52 52) u92 92),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,Z3519,(R Z5027 u60 60)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5502 u63 63) u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1282 u93 93),Z6848,(R Z1282 u93 93),(R Z1282 u93 93)⟩,(R u121 Z2550 121),(R Z3984 u76 76)⟩,⟨⟨Z473,(R (R (R Z5752 u60 60) u63 63) u127 127),Z473,Z473⟩,⟨Z1659,Z7101,Z1659,Z1659⟩,Z2864,(R Z4392 u93 93)⟩,⟨⟨(R u7 Z720 7),Z6124,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1903,Z7367,Z1903,Z1903⟩,Z3355,(R (R (R Z4812 u63 63) u76 76) u127 127)⟩,⟨⟨(R (R u84 Z1017 84) u92 92),(R Z6600 u55 55),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,(R u108 Z2222 108),Z3581,(R Z5293 u48 48)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5313 u93 93),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1023,(R Z6708 u55 55),Z1023,Z1023⟩,(R u108 Z2271 108),Z3593⟩,⟨⟨Z267,(R Z5522 u93 93),Z267,Z267⟩,⟨(R (R Z1310 u30 30) u58 58),Z6871,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z4004 u76 76)⟩,⟨⟨Z486,(R (R (R Z5773 u48 48) u63 63) u127 127),Z486,Z486⟩,⟨(R u65 Z1694 65),(R (R Z7118 u24 24) u92 92),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R (R Z2876 u120 120) u127 127),(R (R (R Z4466 u32 32) u63 63) u127 127)⟩,⟨⟨(R u80 Z800 80),Z6148,(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1919,Z7495,Z1919,Z1919⟩,Z3375,(R (R (R (R Z4837 u32 32) u63 63) u76 76) u127 127)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z5371 u60 60),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1103,Z6739,Z1103,Z1103⟩,(R (R Z2320 u46 46) u61 61),Z3651⟩,⟨⟨(R u71 Z321 71),(R (R Z5566 u48 48) u93 93),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1364,(R Z6900 u55 55),Z1364,Z1364⟩,Z2643,Z4074⟩,⟨⟨(R (R Z544 u76 76) u79 79),(R (R Z5831 u63 63) u127 127),(R (R Z544 u76 76) u79 79),(R (R Z544 u76 76) u79 79)⟩,⟨Z1741,Z7180,Z1741,Z1741⟩,(R u121 Z2961 121),Z4540⟩,⟨⟨(R u65 Z851 65),(R Z6256 u92 92),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1972 u104 104),(R (R Z7596 u55 55) u92 92),(R Z1972 u104 104),(R Z1972 u104 104)⟩,Z3425,(R (R (R Z4875 u63 63) u76 76) u127 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5429 u60 60) u93 93),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1128,(R Z6769 u92 92),Z1128,Z1128⟩,(R u126 Z2394 126),Z3738⟩,⟨⟨(R u71 Z366 71),(R (R (R Z5646 u32 32) u63 63) u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R (R Z1416 u20 20) u32 32) u60 60),(R (R Z6982 u24 24) u92 92),(R (R (R Z1416 u20 20) u32 32) u60 60),(R (R (R Z1416 u20 20) u32 32) u60 60)⟩,(R u84 Z2708 84),Z4266⟩,⟨⟨Z620,Z5956,Z620,Z620⟩,⟨Z1763,(R Z7237 u55 55),Z1763,Z1763⟩,(R u121 Z3059 121),(R (R Z4692 u63 63) u127 127)⟩,⟨⟨(R u84 Z901 84),Z6428,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u121 Z2112 121),(R Z7706 u24 24),(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3489,(R Z4969 u93 93)⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u20 20),(R (R Z5472 u63 63) u127 127),(R (R Z162 u3 3) u20 20),(R (R Z162 u3 3) u20 20)⟩,⟨(R Z1232 u120 120),(R Z6828 u55 55),(R Z1232 u120 120),(R Z1232 u120 120)⟩,(R u57 Z2509 57),Z3839⟩,⟨⟨Z436,(R (R (R Z5692 u48 48) u63 63) u127 127),Z436,Z436⟩,⟨(R (R Z1579 u23 23) u63 63),(R Z7052 u55 55),(R (R Z1579 u23 23) u63 63),(R (R Z1579 u23 23) u63 63)⟩,Z2769,(R Z4344 u48 48)⟩,⟨⟨(R u80 Z681 80),Z6032,(R u80 Z681 80),(R u80 Z681 80)⟩,⟨(R (R Z1867 u99 99) u104 104),(R Z7322 u92 92),(R (R Z1867 u99 99) u104 104),(R (R Z1867 u99 99) u104 104)⟩,Z3319,(R (R (R Z4783 u63 63) u76 76) u127 127)⟩,⟨⟨Z969,(R (R Z6528 u24 24) u52 52),Z969,Z969⟩,⟨(R u108 Z2166 108),(R Z7785 u52 52),(R u108 Z2166 108),(R u108 Z2166 108)⟩,Z3531,(R Z5206 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5321,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1047 u23 23),Z6717,(R Z1047 u23 23),(R Z1047 u23 23)⟩,(R u108 Z2279 108),Z3610⟩,⟨⟨Z289,(R (R (R Z5531 u63 63) u93 93) u127 127),Z289,Z289⟩,⟨Z1322,Z6884,Z1322,Z1322⟩,Z2596,(R Z4014 u76 76)⟩,⟨⟨(R Z490 u76 76),(R (R (R Z5788 u60 60) u63 63) u127 127),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1712,(R Z7128 u92 92),Z1712,Z1712⟩,(R u57 Z2947 57),Z4476⟩,⟨⟨(R u80 (R (R Z807 u76 76) u79 79) 80),Z6184,(R u80 (R (R Z807 u76 76) u79 79) 80),(R u80 (R (R Z807 u76 76) u79 79) 80)⟩,⟨Z1923,(R Z7525 u92 92),Z1923,Z1923⟩,Z3382,(R Z4843 u76 76)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5380 u60 60),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1108,(R Z6747 u55 55),Z1108,Z1108⟩,Z2345,Z3689⟩,⟨⟨(R u71 Z328 71),(R Z5594 u32 32),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1384,Z6909,Z1384,Z1384⟩,(R Z2660 u99 99),Z4086⟩,⟨⟨Z560,(R Z5839 u48 48),Z560,Z560⟩,⟨Z1749,Z7202,Z1749,Z1749⟩,(R u126 (R u121 Z2992 121) 126),(R Z4594 u48 48)⟩,⟨⟨Z859,(R Z6292 u55 55),Z859,Z859⟩,⟨(R Z1976 u104 104),(R Z7646 u92 92),(R Z1976 u104 104),(R Z1976 u104 104)⟩,Z3433,(R Z4890 u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5434 u32 32),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u71 Z1165 71),(R Z6795 u24 24),(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2428,Z3775⟩,⟨⟨(R u1 Z392 1),(R Z5656 u48 48),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1464,(R (R Z6999 u52 52) u92 92),Z1464,Z1464⟩,(R (R (R Z2740 u54 54) u55 55) u61 61),Z4279⟩,⟨⟨Z632,Z5976,Z632,Z632⟩,⟨(R (R u35 (R Z1787 u3 3) 35) u39 39),(R Z7249 u92 92),(R (R u35 (R Z1787 u3 3) 35) u39 39),(R (R u35 (R Z1787 u3 3) 35) u39 39)⟩,(R (R Z3119 u92 92) u128 128),(R (R Z4720 u63 63) u127 127)⟩,⟨⟨(R u84 Z905 84),(R Z6456 u92 92),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u121 Z2121 121),(R Z7735 u92 92),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3496,Z5015⟩⟩,⟨⟨⟨(R (R Z166 u3 3) u20 20),(R (R Z5487 u63 63) u127 127),(R (R Z166 u3 3) u20 20),(R (R Z166 u3 3) u20 20)⟩,⟨(R u57 Z1244 57),(R (R Z6838 u24 24) u55 55),(R u57 Z1244 57),(R u57 Z1244 57)⟩,(R u121 Z2535 121),Z3866⟩,⟨⟨Z456,(R (R Z5704 u63 63) u127 127),Z456,Z456⟩,⟨(R (R Z1604 u79 79) u127 127),(R Z7067 u55 55),(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,(R u126 Z2806 126),(R Z4364 u60 60)⟩,⟨⟨(R u80 Z691 80),(R Z6064 u92 92),(R u80 Z691 80),(R u80 Z691 80)⟩,⟨(R Z1893 u39 39),Z7337,(R Z1893 u39 39),(R Z1893 u39 39)⟩,Z3326,(R Z4794 u76 76)⟩,⟨⟨(R u84 Z1002 84),(R Z6560 u92 92),(R u84 Z1002 84),(R u84 Z1002 84)⟩,Z2180,Z3566,(R (R Z5267 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5332 u93 93),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1073 u93 93),(R Z6721 u92 92),(R Z1073 u93 93),(R Z1073 u93 93)⟩,(R u108 (R Z2290 u76 76) 108),Z3633⟩,⟨⟨Z295,(R (R Z5540 u60 60) u93 93),Z295,Z295⟩,⟨(R Z1340 u92 92),Z6889,(R Z1340 u92 92),(R Z1340 u92 92)⟩,Z2607,(R (R Z4044 u60 60) u76 76)⟩,⟨⟨Z503,(R (R Z5800 u48 48) u60 60),Z503,Z503⟩,⟨Z1724,(R (R Z7135 u52 52) u92 92),Z1724,Z1724⟩,(R u121 Z2953 121),Z4492⟩,⟨⟨(R u1 Z814 1),Z6200,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u40 Z1937 40),Z7572,(R u40 Z1937 40),(R u40 Z1937 40)⟩,Z3388,(R Z4849 u76 76)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z5402 u48 48) u63 63) u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1118,(R Z6753 u24 24),Z1118,Z1118⟩,(R u126 Z2380 126),Z3707⟩,⟨⟨Z334,(R (R (R Z5624 u32 32) u63 63) u127 127),Z334,Z334⟩,⟨(R Z1388 u92 92),Z6920,(R Z1388 u92 92),(R Z1388 u92 92)⟩,(R Z2664 u99 99),(R Z4116 u60 60)⟩,⟨⟨Z599,(R (R (R (R Z5852 u48 48) u60 60) u63 63) u127 127),Z599,Z599⟩,⟨Z1755,Z7209,Z1755,Z1755⟩,Z3018,(R Z4650 u48 48)⟩,⟨⟨(R Z885 u20 20),Z6380,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R (R Z2024 u99 99) u104 104),Z7661,(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,Z3443,(R (R (R Z4900 u63 63) u76 76) u127 127)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5449,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u71 Z1172 71),(R Z6808 u92 92),(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R Z2449 u79 79),Z3783⟩,⟨⟨(R u65 Z418 65),Z5668,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u126 Z1539 126),(R Z7025 u52 52),(R u126 Z1539 126),(R u126 Z1539 126)⟩,Z2748,(R (R Z4310 u63 63) u127 127)⟩,⟨⟨(R (R Z651 u79 79) u93 93),(R Z5990 u92 92),(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨(R u40 (R u35 Z1819 35) 40),Z7259,(R u40 (R u35 Z1819 35) 40),(R u40 (R u35 Z1819 35) 40)⟩,(R u126 Z3198 126),(R (R Z4737 u76 76) u93 93)⟩,⟨⟨Z915,Z6484,Z915,Z915⟩,⟨(R u121 Z2128 121),(R (R Z7746 u52 52) u92 92),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3503,(R (R Z5020 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5495,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u121 Z1271 121),(R Z6845 u92 92),(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u121 Z2544 121),Z3931⟩,⟨⟨Z462,(R (R Z5731 u63 63) u127 127),Z462,Z462⟩,⟨(R u80 Z1640 80),Z7086,(R u80 Z1640 80),(R u80 Z1640 80)⟩,(R u126 Z2818 126),(R Z4383 u93 93)⟩,⟨⟨Z703,(R Z6100 u55 55),Z703,Z703⟩,⟨Z1899,(R Z7359 u92 92),Z1899,Z1899⟩,Z3351,(R (R Z4799 u76 76) u93 93)⟩,⟨⟨(R u84 Z1009 84),Z6578,(R u84 Z1009 84),(R u84 Z1009 84)⟩,(R u35 Z2207 35),Z3572,(R Z5283 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5347 u32 32),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1082,Z6732,Z1082,Z1082⟩,(R u108 (R Z2294 u76 76) 108),Z3644⟩,⟨⟨(R u7 Z304 7),(R Z5546 u93 93),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1349,Z6893,Z1349,Z1349⟩,Z2612,Z4060⟩,⟨⟨Z535,(R (R Z5813 u63 63) u127 127),Z535,Z535⟩,⟨Z1735,(R (R Z7172 u52 52) u55 55),Z1735,Z1735⟩,(R u121 Z2957 121),(R (R Z4510 u63 63) u127 127)⟩,⟨⟨(R u65 Z843 65),Z6240,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1960,(R Z7589 u92 92),Z1960,Z1960⟩,Z3413,(R Z4864 u76 76)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5420 u93 93),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1124,Z6761,Z1124,Z1124⟩,(R u126 Z2388 126),Z3713⟩,⟨⟨(R u71 Z361 71),(R (R (R (R Z5637 u32 32) u48 48) u63 63) u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1392 u92 92),(R Z6961 u92 92),(R Z1392 u92 92),(R Z1392 u92 92)⟩,Z2700,Z4218⟩,⟨⟨Z611,(R (R (R Z5862 u60 60) u63 63) u127 127),Z611,Z611⟩,⟨Z1759,(R Z7226 u55 55),Z1759,Z1759⟩,(R u121 Z3046 121),(R (R (R Z4671 u48 48) u63 63) u127 127)⟩,⟨⟨(R u84 Z892 84),(R Z6408 u24 24),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u57 Z2086 57),(R (R Z7691 u24 24) u92 92),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3449,Z4947⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5454,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1210,(R Z6818 u24 24),Z1210,Z1210⟩,(R (R Z2453 u79 79) u127 127),Z3823⟩,⟨⟨(R u65 Z427 65),(R (R Z5679 u63 63) u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u126 Z1545 126),(R Z7043 u92 92),(R u126 Z1545 126),(R u126 Z1545 126)⟩,Z2761,Z4328⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z6008,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u108 Z1858 108),(R Z7270 u52 52),(R u108 Z1858 108),(R u108 Z1858 108)⟩,(R u126 Z3209 126),(R Z4747 u76 76)⟩,⟨⟨(R u84 Z945 84),(R Z6500 u24 24),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R Z7767 u55 55) u92 92),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,Z3521,(R (R (R Z5041 u48 48) u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5505 u63 63) u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1288,Z6850,Z1288,Z1288⟩,(R u121 Z2551 121),(R Z3988 u76 76)⟩,⟨⟨Z476,Z5757,Z476,Z476⟩,⟨(R u35 (R u1 Z1663 1) 35),(R Z7107 u24 24),(R u35 (R u1 Z1663 1) 35),(R u35 (R u1 Z1663 1) 35)⟩,(R (R Z2872 u120 120) u127 127),(R (R Z4396 u48 48) u93 93)⟩,⟨⟨(R u7 Z722 7),(R Z6128 u24 24),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1905,Z7385,Z1905,Z1905⟩,Z3357,(R (R Z4816 u76 76) u93 93)⟩,⟨⟨(R (R u84 Z1018 84) u92 92),Z6620,(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,Z2228,Z3582,(R (R (R Z5297 u48 48) u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5315,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1032,(R (R Z6712 u52 52) u55 55),Z1032,Z1032⟩,(R u108 Z2273 108),Z3594⟩,⟨⟨Z268,(R Z5524 u93 93),Z268,Z268⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z6872 u52 52),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,(R (R Z2585 u54 54) u58 58),(R Z4008 u76 76)⟩,⟨⟨(R Z487 u76 76),Z5779,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u65 Z1695 65),(R Z7120 u24 24),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R Z2877 u127 127),(R (R (R Z4467 u32 32) u63 63) u127 127)⟩,⟨⟨(R u80 Z804 80),Z6160,(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1920,Z7506,Z1920,Z1920⟩,Z3376,(R Z4838 u76 76)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z5372 u63 63) u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1104,Z6740,Z1104,Z1104⟩,Z2336,Z3661⟩,⟨⟨(R u71 Z322 71),(R (R (R (R Z5571 u48 48) u63 63) u93 93) u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1365,Z6901,Z1365,Z1365⟩,Z2646,Z4076⟩,⟨⟨Z548,(R (R Z5834 u63 63) u127 127),Z548,Z548⟩,⟨Z1743,Z7182,Z1743,Z1743⟩,(R u121 Z2962 121),(R Z4562 u48 48)⟩,⟨⟨(R u65 Z853 65),Z6260,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1973 u104 104),Z7599,(R Z1973 u104 104),(R Z1973 u104 104)⟩,Z3427,(R (R (R Z4882 u63 63) u76 76) u127 127)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z5430 u63 63) u93 93) u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u71 Z1158 71),Z6771,(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2396,Z3752⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R (R Z5648 u32 32) u60 60),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R (R (R Z1419 u20 20) u32 32) u60 60),(R Z6986 u24 24),(R (R (R Z1419 u20 20) u32 32) u60 60),(R (R (R Z1419 u20 20) u32 32) u60 60)⟩,(R u84 Z2712 84),Z4275⟩,⟨⟨Z621,Z5960,Z621,Z621⟩,⟨Z1764,(R (R Z7238 u24 24) u92 92),Z1764,Z1764⟩,(R u121 Z3060 121),(R (R Z4706 u63 63) u127 127)⟩,⟨⟨(R u84 Z902 84),Z6440,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u121 Z2115 121),(R Z7720 u24 24),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3491,(R Z4970 u93 93)⟩⟩,⟨⟨⟨(R Z163 u3 3),Z5473,(R Z163 u3 3),(R Z163 u3 3)⟩,⟨Z1235,(R (R Z6829 u24 24) u92 92),Z1235,Z1235⟩,(R u57 Z2512 57),Z3841⟩,⟨⟨Z440,(R (R Z5697 u63 63) u127 127),Z440,Z440⟩,⟨Z1584,Z7054,Z1584,Z1584⟩,Z2770,Z4348⟩,⟨⟨Z683,Z6036,Z683,Z683⟩,⟨Z1871,Z7326,Z1871,Z1871⟩,Z3321,(R (R Z4785 u76 76) u93 93)⟩,⟨⟨(R u84 Z997 84),(R (R Z6532 u24 24) u55 55),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u108 Z2173 108),(R Z7786 u55 55),(R u108 Z2173 108),(R u108 Z2173 108)⟩,Z3534,Z5217⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5322,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1049 u23 23),Z6718,(R Z1049 u23 23),(R Z1049 u23 23)⟩,(R u108 Z2280 108),Z3611⟩,⟨⟨Z290,(R Z5533 u93 93),Z290,Z290⟩,⟨(R Z1336 u92 92),Z6885,(R Z1336 u92 92),(R Z1336 u92 92)⟩,Z2598,(R Z4015 u76 76)⟩,⟨⟨Z491,(R Z5794 u60 60),Z491,Z491⟩,⟨Z1717,(R Z7129 u92 92),Z1717,Z1717⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),Z4478⟩,⟨⟨(R u80 (R Z808 u79 79) 80),Z6188,(R u80 (R Z808 u79 79) 80),(R u80 (R Z808 u79 79) 80)⟩,⟨Z1924,(R (R Z7529 u52 52) u92 92),Z1924,Z1924⟩,Z3384,(R Z4845 u76 76)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5381 u63 63) u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1114,Z6748,Z1114,Z1114⟩,Z2346,Z3690⟩,⟨⟨(R u71 Z329 71),(R (R (R Z5597 u32 32) u63 63) u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1385,Z6911,Z1385,Z1385⟩,Z2661,Z4088⟩,⟨⟨(R (R Z569 u16 16) u44 44),(R (R (R Z5842 u48 48) u63 63) u127 127),(R (R Z569 u16 16) u44 44),(R (R Z569 u16 16) u44 44)⟩,⟨Z1750,(R Z7204 u24 24),Z1750,Z1750⟩,(R u126 (R u121 Z2996 121) 126),(R (R Z4618 u63 63) u127 127)⟩,⟨⟨Z864,(R Z6362 u92 92),Z864,Z864⟩,⟨(R u71 Z2018 71),(R Z7649 u92 92),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3437,(R (R (R Z4893 u63 63) u76 76) u127 127)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5438 u32 32),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u71 Z1167 71),(R Z6796 u92 92),(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2429,Z3778⟩,⟨⟨(R u1 Z398 1),(R (R Z5662 u63 63) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z7000 u55 55) u92 92),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,(R (R (R Z2741 u54 54) u55 55) u61 61),Z4294⟩,⟨⟨(R (R Z646 u79 79) u93 93),Z5980,(R (R Z646 u79 79) u93 93),(R (R Z646 u79 79) u93 93)⟩,⟨(R (R u35 (R Z1788 u3 3) 35) u39 39),(R Z7251 u92 92),(R (R u35 (R Z1788 u3 3) 35) u39 39),(R (R u35 (R Z1788 u3 3) 35) u39 39)⟩,(R u126 (R u121 Z3155 121) 126),(R (R (R Z4730 u60 60) u63 63) u127 127)⟩,⟨⟨(R u84 Z906 84),Z6460,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u121 Z2123 121),(R (R Z7739 u52 52) u92 92),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3498,Z5016⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z5489 u48 48),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u57 Z1248 57),(R Z6839 u92 92),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u121 Z2538 121),Z3868⟩,⟨⟨Z459,(R (R (R Z5707 u60 60) u63 63) u127 127),Z459,Z459⟩,⟨(R (R (R Z1605 u79 79) u93 93) u127 127),Z7083,(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127)⟩,(R u126 Z2807 126),(R (R Z4366 u63 63) u127 127)⟩,⟨⟨(R u80 Z692 80),Z6068,(R u80 Z692 80),(R u80 Z692 80)⟩,⟨(R Z1894 u39 39),(R Z7342 u55 55),(R Z1894 u39 39),(R Z1894 u39 39)⟩,Z3328,(R Z4795 u76 76)⟩,⟨⟨(R u84 Z1003 84),(R (R Z6562 u52 52) u92 92),(R u84 Z1003 84),(R u84 Z1003 84)⟩,Z2187,Z3568,(R Z5270 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5336 u93 93),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1074 u93 93),Z6722,(R Z1074 u93 93),(R Z1074 u93 93)⟩,(R u108 (R Z2291 u76 76) 108),Z3635⟩,⟨⟨Z296,(R (R (R Z5541 u63 63) u93 93) u127 127),Z296,Z296⟩,⟨Z1341,(R Z6890 u24 24),Z1341,Z1341⟩,Z2608,(R (R (R Z4046 u63 63) u76 76) u127 127)⟩,⟨⟨(R Z514 u3 3),(R (R (R Z5801 u48 48) u63 63) u127 127),(R Z514 u3 3),(R Z514 u3 3)⟩,⟨Z1726,(R (R Z7136 u55 55) u92 92),Z1726,Z1726⟩,(R u121 Z2954 121),Z4496⟩,⟨⟨(R u1 Z817 1),Z6212,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1955,(R (R Z7578 u24 24) u92 92),Z1955,Z1955⟩,Z3390,(R (R Z4852 u48 48) u76 76)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5411 u63 63) u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1119,(R Z6754 u92 92),Z1119,Z1119⟩,(R u126 Z2382 126),Z3708⟩,⟨⟨(R u7 Z335 7),(R (R (R Z5631 u32 32) u63 63) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1389 u92 92),(R Z6922 u92 92),(R Z1389 u92 92),(R Z1389 u92 92)⟩,(R Z2665 u99 99),Z4196⟩,⟨⟨Z600,(R Z5855 u60 60),Z600,Z600⟩,⟨Z1756,(R Z7217 u92 92),Z1756,Z1756⟩,(R u57 Z3032 57),(R Z4654 u48 48)⟩,⟨⟨(R Z887 u20 20),Z6392,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u56 (R u40 Z2042 40) 56),Z7675,(R u56 (R u40 Z2042 40) 56),(R u56 (R u40 Z2042 40) 56)⟩,Z3445,(R (R (R (R Z4903 u60 60) u63 63) u76 76) u127 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5450,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z1174 71),Z6810,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R (R Z2450 u79 79) u127 127),Z3801⟩,⟨⟨(R u65 Z421 65),(R (R Z5671 u63 63) u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u126 Z1541 126),Z7037,(R u126 Z1541 126),(R u126 Z1541 126)⟩,Z2751,(R (R Z4311 u63 63) u127 127)⟩,⟨⟨Z652,(R Z5992 u92 92),Z652,Z652⟩,⟨(R u35 Z1822 35),Z7262,(R u35 Z1822 35),(R u35 Z1822 35)⟩,(R u126 Z3199 126),(R Z4739 u76 76)⟩,⟨⟨(R (R (R Z938 u3 3) u20 20) u23 23),(R Z6492 u55 55),(R (R (R Z938 u3 3) u20 20) u23 23),(R (R (R Z938 u3 3) u20 20) u23 23)⟩,⟨Z2136,(R (R Z7747 u55 55) u92 92),Z2136,Z2136⟩,Z3505,Z5024⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5498 u63 63) u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u121 Z1276 121),(R (R Z6846 u52 52) u92 92),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u121 Z2547 121),(R Z3975 u76 76)⟩,⟨⟨Z464,(R (R (R Z5737 u48 48) u63 63) u127 127),Z464,Z464⟩,⟨(R u80 Z1646 80),Z7087,(R u80 Z1646 80),(R u80 Z1646 80)⟩,(R Z2821 u120 120),(R Z4384 u93 93)⟩,⟨⟨(R u7 Z716 7),Z6104,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1900,(R (R Z7360 u52 52) u92 92),Z1900,Z1900⟩,Z3352,(R Z4802 u76 76)⟩,⟨⟨(R u84 Z1012 84),Z6580,(R u84 Z1012 84),(R u84 Z1012 84)⟩,(R Z2212 u44 44),Z3575,(R (R Z5284 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5348 u32 32),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R (R Z1098 u24 24) u30 30) u54 54),Z6735,(R (R (R Z1098 u24 24) u30 30) u54 54),(R (R (R Z1098 u24 24) u30 30) u54 54)⟩,Z2295,Z3645⟩,⟨⟨(R (R (R u7 (R Z317 u3 3) 7) u23 23) u39 39),(R Z5551 u93 93),(R (R (R u7 (R Z317 u3 3) 7) u23 23) u39 39),(R (R (R u7 (R Z317 u3 3) 7) u23 23) u39 39)⟩,⟨Z1351,Z6895,Z1351,Z1351⟩,Z2613,Z4064⟩,⟨⟨(R (R Z540 u76 76) u79 79),(R (R (R Z5816 u60 60) u63 63) u127 127),(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,⟨Z1737,Z7176,Z1737,Z1737⟩,(R u121 Z2958 121),Z4518⟩,⟨⟨(R u65 Z845 65),Z6244,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1968,(R Z7591 u92 92),Z1968,Z1968⟩,Z3415,(R (R Z4866 u60 60) u76 76)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5422 u93 93),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1125,(R Z6762 u52 52),Z1125,Z1125⟩,(R u126 Z2390 126),Z3715⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z5639 u32 32),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1393,Z6965,Z1393,Z1393⟩,(R u84 Z2701 84),Z4220⟩,⟨⟨Z612,(R (R Z5865 u63 63) u127 127),Z612,Z612⟩,⟨Z1760,(R Z7227 u24 24),Z1760,Z1760⟩,(R u121 Z3047 121),(R (R (R Z4672 u48 48) u63 63) u127 127)⟩,⟨⟨(R u84 Z894 84),(R Z6410 u92 92),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u57 Z2089 57),(R (R (R Z7695 u24 24) u52 52) u92 92),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3451,(R Z4950 u60 60)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5455,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1213 84),(R Z6819 u92 92),(R u84 Z1213 84),(R u84 Z1213 84)⟩,(R u108 (R u80 Z2487 80) 108),Z3830⟩,⟨⟨(R u65 Z428 65),Z5681,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u126 Z1546 126),Z7045,(R u126 Z1546 126),(R u126 Z1546 126)⟩,Z2764,Z4332⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),Z6020,(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨(R u108 Z1859 108),(R Z7290 u52 52),(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R (R u126 Z3210 126) u128 128),(R (R Z4749 u60 60) u76 76)⟩,⟨⟨(R u84 Z948 84),(R Z6510 u24 24),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R (R Z7768 u52 52) u55 55) u92 92),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3522,(R (R Z5053 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z5508 u60 60) u63 63) u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1290,Z6857,Z1290,Z1290⟩,Z2556,(R Z3992 u76 76)⟩,⟨⟨Z483,(R (R Z5760 u63 63) u127 127),Z483,Z483⟩,⟨(R u1 Z1666 1),(R Z7108 u92 92),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R (R Z2873 u120 120) u127 127),(R Z4408 u93 93)⟩,⟨⟨(R u7 Z723 7),(R Z6132 u92 92),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1909,(R Z7386 u52 52),Z1909,Z1909⟩,Z3359,(R (R Z4818 u76 76) u93 93)⟩,⟨⟨(R (R u84 Z1020 84) u92 92),(R Z6628 u55 55),(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,Z2234,Z3583,(R (R Z5306 u63 63) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21779 ok21779)
