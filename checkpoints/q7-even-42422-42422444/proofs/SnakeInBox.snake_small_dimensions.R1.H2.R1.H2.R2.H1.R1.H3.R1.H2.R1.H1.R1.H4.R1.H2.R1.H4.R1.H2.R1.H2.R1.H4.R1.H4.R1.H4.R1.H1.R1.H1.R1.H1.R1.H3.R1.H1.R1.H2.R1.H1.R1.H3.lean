import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s36269 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 954848888546885656) (lf 1103500669115629636) (lf 57349)) (node (lf 58827831877675) (lf 9372026939125384740892) (lf 720660607472500762) (lf 58827831877675)) (node (lf 1761367) (lf 1144026463994478644) (lf 1761367) (lf 1761367)) (node (lf 3162371) (lf 9371909871923351961676) (lf 3162371) (lf 3162371))) (node (node (lf 112161729912964) (lf 125351036928024) (lf 87965896540168) (lf 112161729912964)) (node (lf 3959857203) (lf 112155286896680) (lf 7969786164642314584102) (lf 3959857203)) (node (lf 15101305037) (lf 1008906378532159542) (lf 15101305037) (lf 15101305037)) (node (lf 3211569) (lf 1035947768177016922) (lf 3211569) (lf 3211569))) (node (node (lf 10330573015638421454868) (lf 1144040757645852696) (lf 7231790286609372577804) (lf 10330573015638421454868)) (node (lf 69823216672799) (lf 94565113954348) (lf 107759119450180) (lf 69823216672799)) (node (lf 135255434215590) (lf 1008923970718318650) (lf 135255434215590) (lf 135255434215590)) (node (lf 3375461) (lf 138001058463756) (lf 3375461) (lf 3375461))) (node (node (lf 87046201075363972919820304) (lf 85766739279900) (lf 828753600833699860) (lf 87046201075363972919820304)) (node (lf 57729259970569) (lf 9150620983040286703660) (lf 57729259970569) (lf 57729259970569)) (node (lf 2007219) (lf 8855464081656258527296) (lf 2007219) (lf 2007219)) (node (lf 94560953106439) (lf 1130500274499485732) (lf 94560953106439) (lf 94560953106439)))) (node (node (node (lf 1597603) (lf 123151745089560) (lf 16845176926) (lf 1597603)) (node (lf 3020251149) (lf 1116987273641295912) (lf 747685506053357600) (lf 3020251149)) (node (lf 135254360342678) (lf 1117010363385823284) (lf 135254360342678) (lf 135254360342678)) (node (lf 3260681) (lf 8043744303011894837332) (lf 3260681) (lf 3260681))) (node (node (lf 1812111379) (lf 116553870278680) (lf 91264163037192) (lf 1812111379)) (node (lf 101717107957927) (lf 1117004865827602472) (lf 972868785957175334) (lf 101717107957927)) (node (lf 1843297) (lf 8412697182392592056374) (lf 1843297) (lf 1843297)) (node (lf 3350935) (lf 9371981942711529554020) (lf 3350935) (lf 3350935))) (node (node (lf 14631010459) (lf 85769020833820) (lf 738667309400621068) (lf 14631010459)) (node (lf 106115691389105) (lf 981879282807029804) (lf 106115691389105) (lf 106115691389105)) (node (lf 66527500738633) (lf 123152416636986) (lf 66527500738633) (lf 66527500738633)) (node (lf 3539307) (lf 137998642003988) (lf 3539307) (lf 3539307))) (node (node (lf 11476983971) (lf 8265006121918684200988) (lf 855765300040679444) (lf 11476983971)) (node (lf 15906480325) (lf 1080963973643681844) (lf 15906480325) (lf 15906480325)) (node (lf 8523817079) (lf 1080980466318344264) (lf 8523817079) (lf 8523817079)) (node (lf 1080958476085461003) (lf 138001058676774) (lf 1080958476085461003) (lf 1080958476085461003)))) (node (node (node (lf 13221798021) (lf 1080958476085461016) (lf 720657306387382280) (lf 13221798021)) (node (lf 1062946280693907620) (lf 139646432870440) (lf 6494001601647080685604) (lf 1062946280693907620)) (node (lf 48933972287513) (lf 125351439925300) (lf 48933972287513) (lf 48933972287513)) (node (lf 3211543) (lf 8855473099850629562452) (lf 3211543) (lf 3211543))) (node (node (lf 46732801122309) (lf 981901273039798296) (lf 12348637192) (lf 46732801122309)) (node (lf 9076653869361651826838) (lf 1080983764853276712) (lf 96764003139632) (lf 9076653869361651826838)) (node (lf 15504023779) (lf 1026926274868150330) (lf 15504023779) (lf 15504023779)) (node (lf 3260747) (lf 137998775795720) (lf 3260747) (lf 3260747))) (node (node (lf 121506572230797) (lf 774704904928591900) (lf 882782499758440460) (lf 121506572230797)) (node (lf 1613893) (lf 963864884029227052) (lf 1613893) (lf 1613893)) (node (lf 16175177901) (lf 1144046255204073530) (lf 16175177901) (lf 16175177901)) (node (lf 3252619) (lf 137998776385558) (lf 3252619) (lf 3252619))) (node (node (lf 125905692565637) (lf 9150503880653881835548) (lf 6493992586751244533782) (lf 125905692565637)) (node (lf 6107619411) (lf 105557948629044) (lf 6107619411) (lf 6107619411)) (node (lf 17114783927) (lf 1117012562409111624) (lf 17114783927) (lf 17114783927)) (node (lf 136347495333899) (lf 138000118399018) (lf 136347495333899) (lf 136347495333899)))) (node (node (node (lf 106507) (lf 136347495333912) (lf 855766396733407240) (lf 106507)) (node (lf 35737416605737) (lf 119852807700520) (lf 972878685588357156) (lf 35737416605737)) (node (lf 136354476007636) (lf 918834384642457654) (lf 136354476007636) (lf 136354476007636)) (node (lf 3195173) (lf 9371954913417183887446) (lf 3195173) (lf 3195173))) (node (node (lf 118209782145171) (lf 1008926169741606936) (lf 6979895304) (lf 118209782145171)) (node (lf 483381) (lf 131948912394280) (lf 12348801094) (lf 483381)) (node (lf 1099008066820260036) (lf 139646433034298) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3178841) (lf 16844931080) (lf 3178841) (lf 3178841))) (node (node (lf 6375596059) (lf 1080949679992504348) (lf 6493974571253223391252) (lf 6375596059)) (node (lf 1026932878448541828) (lf 9150539918246993887276) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 202317723713640) (lf 918839884214009920) (lf 202317723713640) (lf 202317723713640)) (node (lf 3506559) (lf 1103472079396962336) (lf 3506559) (lf 3506559))) (node (node (lf 15436529831) (lf 8265123215508996046876) (lf 972878684648833046) (lf 15436529831)) (node (lf 1531270608053633044) (lf 123151745351732) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2056429) (lf 1144040757645852744) (lf 2056429) (lf 2056429)) (node (lf 1026932871938015243) (lf 16845832262) (lf 1026932871938015243) (lf 1026932871938015243))))) (node (node (node (node (lf 286727) (lf 1026906483658555416) (lf 134704670638150) (lf 286727)) (node (lf 90068884532267570048622602) (lf 94561892663336) (lf 101165405093914) (lf 90068884532267570048622602)) (node (lf 52232641470535) (lf 1026937269984591924) (lf 52232641470535) (lf 52232641470535)) (node (lf 3252619) (lf 8855419052257054507084) (lf 3252619) (lf 3252619))) (node (node (lf 385041) (lf 136347495383064) (lf 747687700647411720) (lf 385041)) (node (lf 100067571941522) (lf 125351037042728) (lf 882806693175001126) (lf 100067571941522)) (node (lf 14832738461) (lf 1080963973643829302) (lf 14832738461) (lf 14832738461)) (node (lf 3473717) (lf 1144034160576118874) (lf 3473717) (lf 3473717))) (node (node (lf 1269787) (lf 774704900767809564) (lf 666609716973174796) (lf 1269787)) (node (lf 96114251522628260181950494) (lf 819749694074175532) (lf 118753564753990) (lf 96114251522628260181950494)) (node (lf 66527500755045) (lf 1080981565829988410) (lf 66527500755045) (lf 66527500755045)) (node (lf 3506533) (lf 137998105296908) (lf 3506533) (lf 3506533))) (node (node (lf 15033958561) (lf 981870486714007580) (lf 7969759133148945661972) (lf 15033958561)) (node (lf 12101532535098123517960) (lf 9372026947921477763116) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 2023603) (lf 1144019866924957760) (lf 2023603) (lf 2023603)) (node (lf 100059182333963) (lf 1103489671851704356) (lf 100059182333963) (lf 100059182333963)))) (node (node (node (lf 1409359877) (lf 136347495235608) (lf 666609712007053320) (lf 1409359877)) (node (lf 3020201997) (lf 105557411659816) (lf 972878685319921696) (lf 3020201997)) (node (lf 66526426882133) (lf 1035947767908483124) (lf 66526426882133) (lf 66526426882133)) (node (lf 3244301) (lf 8412697198885266473044) (lf 3244301) (lf 3244301))) (node (node (lf 12013707411) (lf 125351037042712) (lf 91266847391752) (lf 12013707411)) (node (lf 135802505339063) (lf 1035944469373550632) (lf 792726997603581994) (lf 135802505339063)) (node (lf 193520556818464) (lf 8486529194683838267446) (lf 193520556818464) (lf 193520556818464)) (node (lf 3162439) (lf 9150666049822886068324) (lf 3162439) (lf 3162439))) (node (node (lf 18143888236565) (lf 774704901304713244) (lf 747674510937079820) (lf 18143888236565)) (node (lf 106115624272048) (lf 94565114003500) (lf 106115624272048) (lf 106115624272048)) (node (lf 66528037642281) (lf 1035953265466703930) (lf 66528037642281) (lf 66528037642281)) (node (lf 3309935) (lf 1130488178931875862) (lf 3309935) (lf 3309935))) (node (node (lf 15235113123) (lf 8855301932278463594524) (lf 972858889681436692) (lf 15235113123)) (node (lf 130305886822541) (lf 4832313396) (lf 130305886822541) (lf 130305886822541)) (node (lf 8523800679) (lf 1008923970718318664) (lf 8523800679) (lf 8523800679)) (node (lf 105557411659783) (lf 137999849930790) (lf 105557411659783) (lf 105557411659783)))) (node (node (node (lf 581639) (lf 3892740120) (lf 101165002031112) (lf 581639)) (node (lf 3288719403) (lf 918834384642424872) (lf 747687704405524516) (lf 3288719403)) (node (lf 66526963769369) (lf 126450951569460) (lf 66526963769369) (lf 66526963769369)) (node (lf 3408153) (lf 9372026969911710318676) (lf 3408153) (lf 3408153))) (node (node (lf 117108525670533) (lf 116555346771992) (lf 12348932104) (lf 117108525670533)) (node (lf 136352328261814) (lf 1035951066443415592) (lf 104465953243198) (lf 136352328261814)) (node (lf 15504007331) (lf 1116998268757737530) (lf 15504007331) (lf 15504007331)) (node (lf 3457357) (lf 134701180551176) (lf 3457357) (lf 3457357))) (node (node (lf 121506572181645) (lf 819740897712701468) (lf 6124994653782087483412) (lf 121506572181645)) (node (lf 42336097181701) (lf 94565114118188) (lf 42336097181701) (lf 42336097181701)) (node (lf 1080994217999302828) (lf 981890277923422272) (lf 1080994217999302828) (lf 1080994217999302828)) (node (lf 3449251) (lf 1130493676758532122) (lf 3449251) (lf 3449251))) (node (node (lf 125355399856260) (lf 8412670146501176623132) (lf 738672808569372694) (lf 125355399856260)) (node (lf 14295916691) (lf 981890277923356724) (lf 14295916691) (lf 14295916691)) (node (lf 2039929) (lf 123152416637000) (lf 2039929) (lf 2039929)) (node (lf 105557411708939) (lf 138001058758704) (lf 105557411708939) (lf 105557411708939)))) (node (node (node (lf 1155085) (lf 918834384642424856) (lf 82469680496648) (lf 1155085)) (node (lf 62125695639569) (lf 7114014760) (lf 7969876235535350530084) (lf 62125695639569)) (node (lf 1558297154224275530) (lf 1008906378532044854) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3260711) (lf 9371981935014948159574) (lf 3260711) (lf 3260711))) (node (node (lf 14362787991) (lf 1144034160575987736) (lf 118754235842568) (lf 14362787991)) (node (lf 532525) (lf 1144050653250650152) (lf 12348883018) (lf 532525)) (node (lf 1099008066820014244) (lf 112157300195386) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3473755) (lf 16845176840) (lf 3473755) (lf 3473755))) (node (node (lf 1318945) (lf 819740898920677404) (lf 7969714097152671875092) (lf 1318945)) (node (lf 56630687899719) (lf 8486466138791496826924) (lf 56630687899719) (lf 56630687899719)) (node (lf 16175169712) (lf 8265096213702441074752) (lf 16175169712) (lf 16175169712)) (node (lf 3892510731) (lf 134702523744288) (lf 3892510731) (lf 3892510731))) (node (node (lf 57727112241189) (lf 8486511165991677591580) (lf 7969849206241004863510) (lf 57727112241189)) (node (lf 119311307530389) (lf 131948912115764) (lf 119311307530389) (lf 119311307530389)) (node (lf 1941725) (lf 1117024657037197384) (lf 1941725) (lf 1941725)) (node (lf 1144037459110920203) (lf 138003206307928) (lf 1144037459110920203) (lf 1144037459110920203))))) (node (node (node (node (lf 548883) (lf 1116978477548142616) (lf 16442572870) (lf 548883)) (node (lf 11544125602) (lf 954857684640038952) (lf 6125057710773940551712) (lf 11544125602)) (node (lf 103367511432038939215151126) (lf 1117009263874179124) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3449251) (lf 9150611993433217990732) (lf 3449251) (lf 3449251))) (node (node (lf 1140957193) (lf 1008911876090232856) (lf 882795691481792520) (lf 1140957193)) (node (lf 3557072917) (lf 136347495497768) (lf 101166210596902) (lf 3557072917)) (node (lf 53332690034719) (lf 8412634131997808754742) (lf 53332690034719) (lf 53332690034719)) (node (lf 3408183) (lf 9150612004428334268512) (lf 3408183) (lf 3408183))) (node (node (lf 50031738724379) (lf 864776894657396764) (lf 6272568601973985820684) (lf 50031738724379)) (node (lf 17047224511) (lf 8412535047308448284716) (lf 118753564753994) (lf 17047224511)) (node (lf 62129454243913) (lf 1026940568519524410) (lf 62129454243913) (lf 62129454243913)) (node (lf 3424615) (lf 1130491477332590612) (lf 3424615) (lf 3424615))) (node (node (lf 2885984291) (lf 85769020981276) (lf 792714905257377812) (lf 2885984291)) (node (lf 12175328519691862294538) (lf 918834384642424884) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1859795) (lf 112157300195400) (lf 1859795) (lf 1859795)) (node (lf 123151745089547) (lf 1103500666968145956) (lf 123151745089547) (lf 123151745089547)))) (node (node (node (lf 2483134469) (lf 864785690750451736) (lf 747674506507681800) (lf 2483134469)) (node (lf 130304007577771) (lf 117653515960360) (lf 855771897110446112) (lf 130304007577771)) (node (lf 53332287348761) (lf 1144034160575987764) (lf 53332287348761) (lf 53332287348761)) (node (lf 3211535) (lf 8412724220483030745172) (lf 3211535) (lf 3211535))) (node (node (lf 14161207443) (lf 139646433034264) (lf 101166881308680) (lf 14161207443)) (node (lf 105015642841239) (lf 981902372551442472) (lf 101166478835754) (lf 105015642841239)) (node (lf 123709890961569) (lf 9371981917422762115126) (lf 123709890961569) (lf 123709890961569)) (node (lf 3293511) (lf 1144040757645885542) (lf 3293511) (lf 3293511))) (node (node (lf 1946378253) (lf 774704902646890524) (lf 792710504929165324) (lf 1946378253)) (node (lf 1597507) (lf 864785691287486508) (lf 1597507) (lf 1597507)) (node (lf 61030076604459) (lf 1144039658134208570) (lf 61030076604459) (lf 61030076604459)) (node (lf 3441009) (lf 1130494776001740822) (lf 3441009) (lf 3441009))) (node (node (lf 29140078370853) (lf 1008892084880998428) (lf 6051252714582900473878) (lf 29140078370853)) (node (lf 1974497) (lf 119852807700532) (lf 1974497) (lf 1974497)) (node (lf 7986798647) (lf 1080981565829988424) (lf 7986798647) (lf 7986798647)) (node (lf 116553870114827) (lf 134701315325990) (lf 116553870114827) (lf 116553870114827)))) (node (node (node (lf 22541666230281) (lf 116553870114840) (lf 972858889278226440) (lf 22541666230281)) (node (lf 3154468903) (lf 100062672109608) (lf 7969759141945038684196) (lf 3154468903)) (node (lf 136903762043093) (lf 131948912394292) (lf 136903762043093) (lf 136903762043093)) (node (lf 3195163) (lf 981902373625217110) (lf 3195163) (lf 3195163))) (node (node (lf 116558232961156) (lf 981902372551442456) (lf 104459913379848) (lf 116558232961156)) (node (lf 16644571321) (lf 125351439925288) (lf 104465953570878) (lf 16644571321)) (node (lf 57731139018789) (lf 117653516124218) (lf 57731139018789) (lf 57731139018789)) (node (lf 3424597) (lf 138000520839176) (lf 3424597) (lf 3424597))) (node (node (lf 990878240020267148) (lf 918820090991247388) (lf 7231799298206673846292) (lf 990878240020267148)) (node (lf 125907840311491) (lf 7822338316140471222316) (lf 125907840311491) (lf 125907840311491)) (node (lf 69826572574767) (lf 105560230395968) (lf 69826572574767) (lf 69826572574767)) (node (lf 3187075) (lf 134702523695130) (lf 3187075) (lf 3187075))) (node (node (lf 88858040197222780681601030) (lf 9150539909450900865052) (lf 7969741119849947774998) (lf 88858040197222780681601030)) (node (lf 14698569923) (lf 105560230330420) (lf 14698569923) (lf 14698569923)) (node (lf 206716307046488) (lf 1035953265466703944) (lf 206716307046488) (lf 206716307046488)) (node (lf 119852807700491) (lf 138000521052208) (lf 119852807700491) (lf 119852807700491)))) (node (node (node (lf 81000833945388945089052676) (lf 1144014369366392856) (lf 84669374873608) (lf 81000833945388945089052676)) (node (lf 91882494649641645491159056) (lf 105557948629032) (lf 90166933372964) (lf 91882494649641645491159056)) (node (lf 137453719216338) (lf 1080963973643714614) (lf 137453719216338) (lf 137453719216338)) (node (lf 3162411) (lf 9372062999808240975958) (lf 3162411) (lf 3162411))) (node (node (lf 48929945346069) (lf 1080987063388209176) (lf 5682263784414951669772) (lf 48929945346069)) (node (lf 368669) (lf 94562832252972) (lf 12348932200) (lf 368669)) (node (lf 61029942616103) (lf 963886874261880890) (lf 61029942616103) (lf 61029942616103)) (node (lf 3342687) (lf 1130488178260787212) (lf 3342687) (lf 3342687))) (node (node (lf 53328528777241) (lf 8043600157037493141532) (lf 6493992585651732906004) (lf 53328528777241)) (node (lf 48933166964805) (lf 9150566939844758159404) (lf 48933166964805) (lf 48933166964805)) (node (lf 811091) (lf 9371927879724791709760) (lf 811091) (lf 811091)) (node (lf 774704900767711243) (lf 137999447310368) (lf 774704900767711243) (lf 774704900767711243))) (node (node (lf 26940786647049) (lf 9371954881531346681884) (lf 972859988790263830) (lf 26940786647049)) (node (lf 121510599237781) (lf 963882476215304244) (lf 121510599237781) (lf 121510599237781)) (node (lf 1720444884563640414) (lf 8265096220299510841420) (lf 1720444884563640414) (lf 1720444884563640414)) (node (lf 85764591550488) (lf 16443179118) (lf 85764591550488) (lf 85764591550488))))) (node (node (node (node (lf 1335429) (lf 3892641816) (lf 16845226058) (lf 1335429)) (node (lf 3288703019) (lf 1026915279751708712) (lf 738678306798600224) (lf 3288703019)) (node (lf 118761685926038) (lf 1026938369496236084) (lf 118761685926038) (lf 118761685926038)) (node (lf 3383707) (lf 1080976068272013388) (lf 3383707) (lf 3383707))) (node (node (lf 3288473609) (lf 1080969471201902616) (lf 90166933094408) (lf 3288473609)) (node (lf 11437512784544503578662) (lf 1026932871938015272) (lf 855775195645329446) (lf 11437512784544503578662)) (node (lf 69825364451359) (lf 9150539923744552026166) (lf 69825364451359) (lf 69825364451359)) (node (lf 3309885) (lf 9372063005305799114848) (lf 3309885) (lf 3309885))) (node (node (lf 85232590957989897477251082) (lf 981870486713860124) (lf 693631313126834188) (lf 85232590957989897477251082)) (node (lf 4362592289) (lf 94562832302124) (lf 4362592289) (lf 4362592289)) (node (lf 57731273269289) (lf 1117012562409111610) (lf 57731273269289) (lf 57731273269289)) (node (lf 3391851) (lf 1130496974890811412) (lf 3391851) (lf 3391851))) (node (node (lf 11208532131) (lf 864776895194464284) (lf 972878684514615316) (lf 11208532131)) (node (lf 182524098199564) (lf 1008906378532012084) (lf 182524098199564) (lf 182524098199564)) (node (lf 2040053) (lf 1008922871206674504) (lf 2040053) (lf 2040053)) (node (lf 94561892663307) (lf 137999716040740) (lf 94561892663307) (lf 94561892663307)))) (node (node (node (lf 11074117765) (lf 981879282806915096) (lf 882782497342062600) (lf 11074117765)) (node (lf 130304007577765) (lf 126450682724392) (lf 87967910117408) (lf 130304007577765)) (node (lf 53332287332425) (lf 1080987063388209204) (lf 53332287332425) (lf 53332287332425)) (node (lf 3326223) (lf 9371954912317672259668) (lf 3326223) (lf 3326223))) (node (node (lf 29139004497941) (lf 1026932871938015256) (lf 96764002959368) (lf 29139004497941)) (node (lf 7010591510958326464662) (lf 1144031961552699432) (lf 101166881488944) (lf 7010591510958326464662)) (node (lf 1859683) (lf 954868679756480570) (lf 1859683) (lf 1859683)) (node (lf 3457353) (lf 1144050653250650218) (lf 3457353) (lf 3457353))) (node (node (lf 88521223397525) (lf 8043555121041219354652) (lf 101164465569804) (lf 88521223397525)) (node (lf 5570617411) (lf 8855301941074556616748) (lf 5570617411) (lf 5570617411)) (node (lf 1630361895557480490) (lf 131948912394298) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3359091) (lf 1130507970141470742) (lf 3359091) (lf 3359091))) (node (node (lf 88253503491431971867082756) (lf 1116978477548503068) (lf 7969714098252183502870) (lf 88253503491431971867082756)) (node (lf 5839167571) (lf 7114014772) (lf 5839167571) (lf 5839167571)) (node (lf 16712130775) (lf 1026940568519524424) (lf 16712130775) (lf 16712130775)) (node (lf 126450682724363) (lf 134702523826218) (lf 126450682724363) (lf 126450682724363)))) (node (node (node (lf 79790579942186610048679940) (lf 125351036878872) (lf 738672804676943880) (lf 79790579942186610048679940)) (node (lf 7449468967) (lf 4832313384) (lf 7969786163542802956324) (lf 7449468967)) (node (lf 123159866687700) (lf 1144046255204073524) (lf 123159866687700) (lf 123159866687700)) (node (lf 3178785) (lf 8486511197877514797142) (lf 3178785) (lf 3178785))) (node (node (lf 47832447000599) (lf 117654858416152) (lf 107758448312328) (lf 47832447000599)) (node (lf 34638576115755) (lf 126450951569448) (lf 107764488405060) (lf 34638576115755)) (node (lf 1603338648727093284) (lf 126450682888250) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3359063) (lf 134703328296968) (lf 3359063) (lf 3359063))) (node (node (lf 4228128799) (lf 1008892084880834588) (lf 828747003763834900) (lf 4228128799)) (node (lf 125907840311429) (lf 9371864818334892130348) (lf 125907840311429) (lf 125907840311429)) (node (lf 13503521126143666995246) (lf 7896125303430559924288) (lf 13503521126143666995246) (lf 13503521126143666995246)) (node (lf 3383707) (lf 137999044657178) (lf 3383707) (lf 3383707))) (node (node (lf 127005875298467) (lf 8486466129995403804700) (lf 7969786155846221561878) (lf 127005875298467)) (node (lf 46734814781461) (lf 112155286896692) (lf 46734814781461) (lf 46734814781461)) (node (lf 1121531563521802424) (lf 1144039658134208584) (lf 1121531563521802424) (lf 1121531563521802424)) (node (lf 131948912001035) (lf 134702926594110) (lf 131948912001035) (lf 131948912001035)))) (node (node (node (lf 112711552835717) (lf 116553870163992) (lf 101165807435784) (lf 112711552835717)) (node (lf 16107700401) (lf 1035933474257109032) (lf 90167336304676) (lf 16107700401)) (node (lf 14832853205) (lf 7896071254737473241142) (lf 14832853205) (lf 14832853205)) (node (lf 3326251) (lf 8855446081551400173658) (lf 3326251) (lf 3326251))) (node (node (lf 18143619751945) (lf 1117018059967332376) (lf 6272559594774731063308) (lf 18143619751945)) (node (lf 69823350956091) (lf 981879282806980652) (lf 972881980096708670) (lf 69823350956091)) (node (lf 108203214782563847118798886) (lf 1080980466318344250) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3473761) (lf 1130494775330652172) (lf 3473761) (lf 3473761))) (node (node (lf 53328528744465) (lf 819740901202378780) (lf 738671709057744916) (lf 53328528744465)) (node (lf 48933166964745) (lf 8855464070661142249516) (lf 48933166964745) (lf 48933166964745)) (node (lf 2023669) (lf 8855446067257749012544) (lf 2023669) (lf 2023669)) (node (lf 954848888546885643) (lf 137999447605280) (lf 954848888546885643) (lf 954848888546885643))) (node (node (lf 10920940888539839889416) (lf 1080949679992946716) (lf 972859989193064470) (lf 10920940888539839889416)) (node (lf 9003002018649834406036) (lf 1035940071326974004) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 17114808566) (lf 8043744298613848326220) (lf 17114808566) (lf 17114808566)) (node (lf 85765799510040) (lf 138001460740158) (lf 85765799510040) (lf 85765799510040)))))) (node (node (node (node (node (lf 155653) (lf 963856087935844376) (lf 134703328591940) (lf 155653)) (node (lf 58827831894059) (lf 9372062967922403770396) (lf 7969732114849716273178) (lf 58827831894059)) (node (lf 52232775721031) (lf 963886874261880884) (lf 52232775721031) (lf 52232775721031)) (node (lf 3187075) (lf 8265123241897275113548) (lf 3187075) (lf 3187075))) (node (node (lf 112161730035853) (lf 126450682773528) (lf 972865486348091400) (lf 112161730035853)) (node (lf 3959873587) (lf 116553870278696) (lf 792724800190939174) (lf 3959873587)) (node (lf 15101304989) (lf 1026920777310076982) (lf 15101304989) (lf 15101304989)) (node (lf 3244337) (lf 8855473103149164445786) (lf 3244337) (lf 3244337))) (node (node (lf 10330573011789929414664) (lf 139646433312792) (lf 666609715362562060) (lf 10330573011789929414664)) (node (lf 96111964126363120197550110) (lf 1080958476085526572) (lf 972885277960503364) (lf 96111964126363120197550110)) (node (lf 16510673062) (lf 1026938369496236090) (lf 16510673062) (lf 16510673062)) (node (lf 3391845) (lf 1130507969470382092) (lf 3391845) (lf 3391845))) (node (node (lf 123708011454621) (lf 918820090991296540) (lf 7969741118750436147220) (lf 123708011454621)) (node (lf 57730333745161) (lf 9371981911925203976236) (lf 57730333745161) (lf 57730333745161)) (node (lf 2056439) (lf 9371972915721065496640) (lf 2056439) (lf 2056439)) (node (lf 94560953106443) (lf 134702523777060) (lf 94560953106443) (lf 94560953106443)))) (node (node (node (lf 106663500726404) (lf 125351036780568) (lf 16845226078) (lf 106663500726404)) (node (lf 3288703013) (lf 1144008871808172072) (lf 855785095008075808) (lf 3288703013)) (node (lf 1777753) (lf 1144031961552699444) (lf 1777753) (lf 1777753)) (node (lf 3326217) (lf 8265105231896812109908) (lf 3326217) (lf 3326217))) (node (node (lf 1812127763) (lf 117653516124184) (lf 972868784883023880) (lf 1812127763)) (node (lf 101717107957911) (lf 981901273039798312) (lf 91266445197350) (lf 101717107957911)) (node (lf 53332690018337) (lf 8855419040162426601526) (lf 53332690018337) (lf 53332690018337)) (node (lf 3506497) (lf 1080989262411546724) (lf 3506497) (lf 3506497))) (node (node (lf 119857237680274) (lf 1080949679992406044) (lf 7969732107153134878732) (lf 119857237680274)) (node (lf 106115691389089) (lf 1008900880973905964) (lf 106115691389089) (lf 106115691389089)) (node (lf 66527500738601) (lf 1080987063388209210) (lf 66527500738601) (lf 66527500738601)) (node (lf 3211631) (lf 134700107366420) (lf 3211631) (lf 3211631))) (node (node (lf 12013854883) (lf 8412580074508629049372) (lf 882786897804951572) (lf 12013854883)) (node (lf 13758931085) (lf 1116992771199516724) (lf 13758931085) (lf 13758931085)) (node (lf 8121147495) (lf 1117009263874179144) (lf 8121147495) (lf 8121147495)) (node (lf 1144008871808172043) (lf 1130507971215212582) (lf 1144008871808172043) (lf 1144008871808172043)))) (node (node (node (lf 73735) (lf 1116987273641295896) (lf 738671705165299720) (lf 73735)) (node (lf 1062946280693907596) (lf 100059450884136) (lf 828753601907441700) (lf 1062946280693907596)) (node (lf 66526426865689) (lf 1080989262411497524) (lf 66526426865689) (lf 66526426865689)) (node (lf 3227927) (lf 9371981933915436531796) (lf 3227927) (lf 3227927))) (node (node (lf 83417800140907063963435012) (lf 1008922871206674456) (lf 118759604551688) (lf 83417800140907063963435012)) (node (lf 9076653868811560468630) (lf 1117012562409111592) (lf 972874282844225584) (lf 9076653868811560468630)) (node (lf 15369789635) (lf 1035933474257109050) (lf 15369789635) (lf 15369789635)) (node (lf 3375437) (lf 137999044263944) (lf 3375437) (lf 3375437))) (node (node (lf 88521223348365) (lf 8855211860285916020764) (lf 972854491634925580) (lf 88521223348365)) (node (lf 42336097181763) (lf 981879282807144492) (lf 42336097181763) (lf 42336097181763)) (node (lf 15906676941) (lf 1144050653250650170) (lf 15906676941) (lf 15906676941)) (node (lf 3375481) (lf 134700241584150) (lf 3375481) (lf 3375481))) (node (node (lf 94569074278532) (lf 9371864809538799108124) (lf 828752501456273430) (lf 94569074278532)) (node (lf 14430150867) (lf 918839882200645684) (lf 14430150867) (lf 14430150867)) (node (lf 16577781975) (lf 1144034160575987784) (lf 16577781975) (lf 16577781975)) (node (lf 139646432870411) (lf 138000118562858) (lf 139646432870411) (lf 139646432870411)))) (node (node (node (lf 221195) (lf 139646432870424) (lf 882787994900283400) (lf 221195)) (node (lf 62125695672361) (lf 123151745237032) (lf 101166076461092) (lf 62125695672361)) (node (lf 1794139) (lf 954863182198292534) (lf 1794139) (lf 1794139)) (node (lf 3227941) (lf 8855464093750886432854) (lf 3227941) (lf 3227941))) (node (node (lf 12215050386) (lf 1026940568519524376) (lf 7382548488) (lf 12215050386)) (node (lf 483373) (lf 139646433312808) (lf 12348883014) (lf 483373)) (node (lf 1099008066820260004) (lf 954875276826345530) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3359067) (lf 138003205521416) (lf 3359067) (lf 3359067))) (node (node (lf 4228112407) (lf 1116978477548339228) (lf 828750302298767380) (lf 4228112407)) (node (lf 1026937276495052932) (lf 8043744281021662281772) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1657386792662138928) (lf 8855355995265201438784) (lf 1657386792662138928) (lf 1657386792662138928)) (node (lf 3539327) (lf 1130494776672829472) (lf 3539327) (lf 3539327))) (node (node (lf 126456052375714) (lf 8855419025868775440412) (lf 101165136855062) (lf 126456052375714)) (node (lf 1531272257522401300) (lf 125351037042740) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 2056413) (lf 131948912394312) (lf 2056413) (lf 2056413)) (node (lf 112157300195339) (lf 16443179082) (lf 112157300195339) (lf 112157300195339))))) (node (node (node (node (lf 286731) (lf 1035913683047514136) (lf 16845094982) (lf 286731)) (node (lf 90068884532267569981440010) (lf 864785690750451752) (lf 972878684917268506) (lf 90068884532267569981440010)) (node (lf 52232641470487) (lf 1035944469373550644) (lf 52232641470487) (lf 52232641470487)) (node (lf 3260675) (lf 9371927886321861476428) (lf 3260675) (lf 3260675))) (node (node (lf 253963) (lf 139646432919576) (lf 765702099425329160) (lf 253963)) (node (lf 3557187621) (lf 126450682888232) (lf 101166210400294) (lf 3557187621)) (node (lf 8265136760400524181660) (lf 1116992771199664182) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3506485) (lf 9372026973210245202010) (lf 3506485) (lf 3506485))) (node (node (lf 50029859676187) (lf 85765396955164) (lf 666609717644263436) (lf 50029859676187)) (node (lf 140200686117047) (lf 819749695013699628) (lf 118754235842630) (lf 140200686117047)) (node (lf 57731273498697) (lf 1117010363385823290) (lf 57731273498697) (lf 57731273498697)) (node (lf 3539301) (lf 134699570495500) (lf 3539301) (lf 3539301))) (node (node (lf 123158188531868) (lf 1008892084880883740) (lf 765693307493105684) (lf 123158188531868)) (node (lf 50032947060803) (lf 100059450884148) (lf 50032947060803) (lf 50032947060803)) (node (lf 2056419) (lf 9372062987713613070400) (lf 2056419) (lf 2056419)) (node (lf 3892641799) (lf 134701180829732) (lf 3892641799) (lf 3892641799)))) (node (node (node (lf 2483101701) (lf 139646432772120) (lf 693631310173929480) (lf 2483101701)) (node (lf 11068262641749675245580) (lf 4832264232) (lf 101165807943712) (lf 11068262641749675245580)) (node (lf 48934106603545) (lf 119853881704500) (lf 48934106603545) (lf 48934106603545)) (node (lf 3260685) (lf 981901274113589332) (lf 3260685) (lf 3260685))) (node (node (lf 14161191059) (lf 7114129432) (lf 792726996127137800) (lf 14161191059)) (node (lf 101717107859607) (lf 1080980466318344232) (lf 7969786166841337839658) (lf 101717107859607)) (node (lf 1585320401457315872) (lf 8855464076158700388406) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3211591) (lf 9372026978707803340900) (lf 3211591) (lf 3211591))) (node (node (lf 18143888236557) (lf 6715389547731715719196) (lf 765688907164893196) (lf 18143888236557)) (node (lf 106115624272032) (lf 1080958476085575724) (lf 106115624272032) (lf 106115624272032)) (node (lf 62129453998121) (lf 125351439925306) (lf 62129453998121) (lf 62129453998121)) (node (lf 3342703) (lf 1130491477466808342) (lf 3342703) (lf 3342703))) (node (node (lf 8338730055520019054755) (lf 9150449837458353291292) (lf 972858890352525332) (lf 8338730055520019054755)) (node (lf 1062970472097415308) (lf 112155286782004) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 8523800663) (lf 1026938369496236104) (lf 8523800663) (lf 8523800663)) (node (lf 105557411659787) (lf 137999849963558) (lf 105557411659787) (lf 105557411659787)))) (node (node (node (lf 22541666164741) (lf 105557411659800) (lf 855765297221763080) (lf 22541666164741)) (node (lf 3288719399) (lf 981884780365135912) (lf 747687705076613156) (lf 3288719399)) (node (lf 66526426767385) (lf 1080990361923141684) (lf 66526426767385) (lf 66526426767385)) (node (lf 3424537) (lf 9372062998708729348180) (lf 3424537) (lf 3424537))) (node (node (lf 85771907383428) (lf 1080980466318344216) (lf 882809985133166600) (lf 85771907383428)) (node (lf 136352328261814) (lf 1117015860944044072) (lf 972881985465417790) (lf 136352328261814)) (node (lf 1035953273856082082) (lf 1144019866924613690) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3490125) (lf 137999715434504) (lf 3490125) (lf 3490125))) (node (node (lf 720662262378037388) (lf 85765799706652) (lf 6493929535256949604372) (lf 720662262378037388)) (node (lf 55531042054213) (lf 1080958476085690412) (lf 55531042054213) (lf 55531042054213)) (node (lf 62129856929895) (lf 1008911876090298432) (lf 62129856929895) (lf 62129856929895)) (node (lf 3473785) (lf 1130494776270176282) (lf 3473785) (lf 3473785))) (node (node (lf 125355869642884) (lf 8486457122796149047324) (lf 738672809240461334) (lf 125355869642884)) (node (lf 14698602707) (lf 1008911876090232884) (lf 14698602707) (lf 14698602707)) (node (lf 1693419988264484952) (lf 1080987063388209224) (lf 1693419988264484952) (lf 1693419988264484952)) (node (lf 112155286781963) (lf 1130507971886301232) (lf 112155286781963) (lf 112155286781963)))) (node (node (node (lf 42333143965709) (lf 954863182198259736) (lf 82470351585288) (lf 42333143965709)) (node (lf 91880723694654925561987088) (lf 131948912001064) (lf 882795693226885156) (lf 91880723694654925561987088)) (node (lf 1558297154224275482) (lf 1026920777309962294) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3309863) (lf 1117010363385987158) (lf 3309863) (lf 3309863))) (node (node (lf 117659959222418) (lf 1026943867054456856) (lf 6980091912) (lf 117659959222418)) (node (lf 532509) (lf 819749693805723692) (lf 118759604600920) (lf 532509)) (node (lf 1892455) (lf 1080976068271767610) (lf 1892455) (lf 1892455)) (node (lf 3490139) (lf 16845225992) (lf 3490139) (lf 3490139))) (node (node (lf 53328528793629) (lf 7527091322972686172188) (lf 720657310548230164) (lf 53328528793629)) (node (lf 12027664485213765386246) (lf 9150548925446248644652) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 974947) (lf 9150539929242110165056) (lf 974947) (lf 974947)) (node (lf 105557411430407) (lf 138001058627616) (lf 105557411430407) (lf 105557411430407))) (node (node (lf 26940786663433) (lf 1008892085552283676) (lf 855766399552307222) (lf 26940786663433)) (node (lf 121510330785989) (lf 136347495497780) (lf 121510330785989) (lf 121510330785989)) (node (lf 137455329968348) (lf 1144046255204073544) (lf 137455329968348) (lf 137455329968348)) (node (lf 125351439925259) (lf 16845832286) (lf 125351439925259) (lf 125351439925259))))) (node (node (node (node (lf 548899) (lf 1144000075715018776) (lf 16845226054) (lf 548899)) (node (lf 1400994) (lf 963864884028997672) (lf 6493992592248802672672) (lf 1400994)) (node (lf 119311441748119) (lf 1144030862041055284) (lf 119311441748119) (lf 119311441748119)) (node (lf 3482023) (lf 9371972922318135263308) (lf 3482023) (lf 3482023))) (node (node (lf 2214731789) (lf 1026926274868150296) (lf 90164651393032) (lf 2214731789)) (node (lf 1387137825643986964) (lf 139646433034280) (lf 101166210678822) (lf 1387137825643986964)) (node (lf 69825498701911) (lf 9371864823832450269238) (lf 69825498701911) (lf 69825498701911)) (node (lf 3424567) (lf 9371972933313251541088) (lf 3424567) (lf 3424567))) (node (node (lf 50031738740763) (lf 85766739132444) (lf 6493929530858903093260) (lf 50031738740763)) (node (lf 17047216310) (lf 9150404810258172526636) (lf 118754235891800) (lf 17047216310)) (node (lf 62129454243881) (lf 1035947767908483130) (lf 62129454243881) (lf 62129454243881)) (node (lf 3457383) (lf 1103472078591655956) (lf 3457383) (lf 3457383))) (node (node (lf 6644080675) (lf 1080949679992553500) (lf 855785094202769428) (lf 6644080675)) (node (lf 1679437) (lf 954863182198259764) (lf 1679437) (lf 1679437)) (node (lf 1859763) (lf 1117004865827602504) (lf 1859763) (lf 1859763)) (node (lf 125351036780555) (lf 137999715909668) (lf 125351036780555) (lf 125351036780555)))) (node (node (node (lf 4630618117) (lf 94562832187416) (lf 765688905285599240) (lf 4630618117)) (node (lf 95119232770189) (lf 119852807651368) (lf 882793492593016864) (lf 95119232770189)) (node (lf 66526426882121) (lf 1026943867054456884) (lf 66526426882121) (lf 66526426882121)) (node (lf 3244303) (lf 1008922871877861460) (lf 3244303) (lf 3244303))) (node (node (lf 14161240211) (lf 954875276826345496) (lf 96761721257992) (lf 14161240211)) (node (lf 100617327796375) (lf 1026938369496236072) (lf 972878685991010346) (lf 100617327796375)) (node (lf 15101304993) (lf 1144014369366818870) (lf 15101304993) (lf 15101304993)) (node (lf 3342663) (lf 9150666050922397696102) (lf 3342663) (lf 3342663))) (node (node (lf 18143888187405) (lf 7527046286976412385308) (lf 7969786150348663422988) (lf 18143888187405)) (node (lf 4765294659) (lf 7822284272944942678060) (lf 4765294659) (lf 4765294659)) (node (lf 1630363545429098570) (lf 126450951569466) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3457393) (lf 1130496975025029142) (lf 3457393) (lf 3457393))) (node (node (lf 55528357437477) (lf 1035913683047874588) (lf 6493974572352735019030) (lf 55528357437477)) (node (lf 16175079629) (lf 123151745237044) (lf 16175079629) (lf 16175079629)) (node (lf 7986667575) (lf 1117010363385823304) (lf 7986667575) (lf 7986667575)) (node (lf 117653515960331) (lf 134701315375142) (lf 117653515960331) (lf 117653515960331)))) (node (node (node (lf 40133852274697) (lf 117653515960344) (lf 81370168852488) (lf 40133852274697)) (node (lf 4228243499) (lf 1080963973643681832) (lf 765702103586127908) (lf 4228243499)) (node (lf 136904298930391) (lf 136347495776308) (lf 136904298930391) (lf 136904298930391)) (node (lf 3244315) (lf 9150566962934502342742) (lf 3244315) (lf 3244315))) (node (node (lf 954848892909928580) (lf 1008923970718318616) (lf 104460584468488) (lf 954848892909928580)) (node (lf 4228341803) (lf 1080989262411497512) (lf 107764488159300) (lf 4228341803)) (node (lf 1603338648727339076) (lf 119852807815226) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3473749) (lf 16443179016) (lf 3473749) (lf 3473749))) (node (node (lf 990879889489035404) (lf 954848888547082268) (lf 7969669061156398088212) (lf 990879889489035404)) (node (lf 125908377182403) (lf 8412634126500250615852) (lf 125908377182403) (lf 125908377182403)) (node (lf 69826438324327) (lf 1080969471201968192) (lf 69826438324327) (lf 69826438324327)) (node (lf 3219847) (lf 138001058578458) (lf 3219847) (lf 3219847))) (node (node (lf 88859811084653856798556166) (lf 9371900838335818137628) (lf 747680008495218710) (lf 88859811084653856798556166)) (node (lf 14698569875) (lf 1080969471201902644) (lf 14698569875) (lf 14698569875)) (node (lf 136905775325369) (lf 125351439925320) (lf 136905775325369) (lf 136905775325369)) (node (lf 125351036928011) (lf 138000521216048) (lf 125351036928011) (lf 125351036928011)))) (node (node (node (lf 81000834017446539126980612) (lf 105557411708952) (lf 738678302235164680) (lf 81000834017446539126980612)) (node (lf 132504104607917) (lf 918839882200645672) (lf 972867685774458916) (lf 132504104607917)) (node (lf 1126020867820241050) (lf 1116992771199549494) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 3195179) (lf 8412724223781565628506) (lf 3195179) (lf 3195179))) (node (node (lf 18143619768329) (lf 1117015860944044056) (lf 5903624713299868942348) (lf 18143619768329)) (node (lf 11658630516849915559964) (lf 918828887084269612) (lf 882809985267433534) (lf 11658630516849915559964)) (node (lf 57731273252903) (lf 981901273039798330) (lf 57731273252903) (lf 57731273252903)) (node (lf 3375457) (lf 1103469879031496716) (lf 3375457) (lf 3375457))) (node (node (lf 53328528777233) (lf 8264961085922410414108) (lf 828752501322055700) (lf 53328528777233)) (node (lf 57729259987013) (lf 8412724198492798189612) (lf 57729259987013) (lf 57729259987013)) (node (lf 811059) (lf 8412724209487914467392) (lf 811059) (lf 811059)) (node (lf 85765396856843) (lf 1130522264463933472) (lf 85765396856843) (lf 85765396856843))) (node (node (lf 57727649128485) (lf 9371972895929856196636) (lf 82469680889878) (lf 57727649128485)) (node (lf 119311307415701) (lf 981896874993221684) (lf 119311307415701) (lf 119311307415701)) (node (lf 1720444884563640382) (lf 8855392030659290234956) (lf 1720444884563640382) (lf 1720444884563640382)) (node (lf 774704900767711256) (lf 16845832302) (lf 774704900767711256) (lf 774704900767711256))))) (node (node (node (node (lf 1597573) (lf 105557411561496) (lf 138003205570648) (lf 1597573)) (node (lf 26941055131661) (lf 1035922479140667432) (lf 6494001599448057430048) (lf 26941055131661)) (node (lf 1108004270019068054) (lf 1035945568885194804) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3178761) (lf 1144026463994724428) (lf 3178761) (lf 3178761))) (node (node (lf 3288604689) (lf 1116998268757737496) (lf 90167335747592) (lf 3288604689)) (node (lf 11437512784544503578646) (lf 1035940071326973992) (lf 91265773912102) (lf 11437512784544503578646)) (node (lf 12913288357932669026334) (lf 8486466144289054965814) (lf 12913288357932669026334) (lf 12913288357932669026334)) (node (lf 3244351) (lf 1035953265735155812) (lf 3244351) (lf 3244351))) (node (node (lf 85232590957989897410068490) (lf 1008892084880736284) (lf 828750301761896460) (lf 85232590957989897410068490)) (node (lf 35738356162593) (lf 918828887084318764) (lf 35738356162593) (lf 35738356162593)) (node (lf 66528037642341) (lf 1144034160575987770) (lf 66528037642341) (lf 66528037642341)) (node (lf 3441003) (lf 134702523645972) (lf 3441003) (lf 3441003))) (node (node (lf 11476967587) (lf 7527136358968959959068) (lf 101165002637332) (lf 11476967587)) (node (lf 1495237412451287052) (lf 1026920777309929524) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2007269) (lf 1026937269984591944) (lf 2007269) (lf 2007269)) (node (lf 918828887084204043) (lf 1130496976098770982) (lf 918828887084204043) (lf 918828887084204043)))) (node (node (node (lf 13221601413) (lf 1008900880973791256) (lf 76972793364488) (lf 13221601413)) (node (lf 130304007577741) (lf 7113965608) (lf 972865486751203360) (lf 130304007577741)) (node (lf 66526963769429) (lf 1117015860944044084) (lf 66526963769429) (lf 66526963769429)) (node (lf 3195157) (lf 9150611997831264501844) (lf 3195157) (lf 3195157))) (node (node (lf 46731190542357) (lf 1117004865827602456) (lf 104465953177608) (lf 46731190542357)) (node (lf 9076653869361651925158) (lf 1026940568519524392) (lf 972878686393663536) (lf 9076653869361651925158)) (node (lf 6913040483) (lf 963875879145439290) (lf 6913040483) (lf 6913040483)) (node (lf 3490121) (lf 9372063014101892137072) (lf 3490121) (lf 3490121))) (node (node (lf 88521223397517) (lf 8264916049926136627228) (lf 972878683977744396) (lf 88521223397517)) (node (lf 14161584323) (lf 9371810775139363586092) (lf 14161584323) (lf 14161584323)) (node (lf 13355938164155175485482) (lf 136347495776314) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3391859) (lf 137998776188950) (lf 3391859) (lf 3391859))) (node (node (lf 88255274378863047984037892) (lf 1144000075715379228) (lf 720658410730946582) (lf 88255274378863047984037892)) (node (lf 6107603027) (lf 131948912001076) (lf 6107603027) (lf 6107603027)) (node (lf 16712130743) (lf 1035947767908483144) (lf 16712130743) (lf 16712130743)) (node (lf 7113965579) (lf 138001058709546) (lf 7113965579) (lf 7113965579)))) (node (node (node (lf 79791760533807327459983364) (lf 126450682724376) (lf 747680004065902600) (lf 79791760533807327459983364)) (node (lf 7449600047) (lf 112155286781992) (lf 792723701350400036) (lf 7449600047)) (node (lf 1117015867454570708) (lf 1144050653250650164) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3211553) (lf 1008923971389489238) (lf 3211553) (lf 3211553))) (node (node (lf 84022336846697872777953286) (lf 1080981565829988376) (lf 107759119400968) (lf 84022336846697872777953286)) (node (lf 34638576050203) (lf 1080990361923141672) (lf 107764488454212) (lf 34638576050203)) (node (lf 130307497681093) (lf 7114129466) (lf 130307497681093) (lf 130307497681093)) (node (lf 3408215) (lf 138001863180296) (lf 3408215) (lf 3408215))) (node (node (lf 6375612447) (lf 1026906483658752028) (lf 693635711173345300) (lf 6375612447)) (node (lf 125908377182341) (lf 7896161321232462676012) (lf 125908377182341) (lf 125908377182341)) (node (lf 13503584177088541573166) (lf 8265060184905422045248) (lf 13503584177088541573166) (lf 13503584177088541573166)) (node (lf 3408255) (lf 137999044821018) (lf 3408255) (lf 3408255))) (node (node (lf 12215181474) (lf 8855401011470265925660) (lf 855785094336987158) (lf 12215181474)) (node (lf 48933972254741) (lf 116553870278708) (lf 48933972254741) (lf 48933972254741)) (node (lf 136905573990584) (lf 126450951569480) (lf 136905573990584) (lf 136905573990584)) (node (lf 136347495383051) (lf 138001461477438) (lf 136347495383051) (lf 136347495383051)))) (node (node (node (lf 112711552966797) (lf 117653516009496) (lf 855771894291628040) (lf 112711552966797)) (node (lf 131954281685164) (lf 105560230330408) (lf 828755801064947750) (lf 131954281685164)) (node (lf 14832853197) (lf 918834384642572342) (lf 14832853197) (lf 14832853197)) (node (lf 3391789) (lf 9371954915616207143002) (lf 3391789) (lf 3391789))) (node (node (lf 48930482233365) (lf 1144039658134208536) (lf 6493920523659648335884) (lf 48930482233365)) (node (lf 69823350956087) (lf 1008900880973856812) (lf 104460584730686) (lf 69823350956087)) (node (lf 16510673122) (lf 1117009263874179130) (lf 16510673122) (lf 16510673122)) (node (lf 3490145) (lf 1130496974353940492) (lf 3490145) (lf 3490145))) (node (node (lf 53330676293657) (lf 8855256896282189807644) (lf 738671709728833556) (lf 53330676293657)) (node (lf 57729259986953) (lf 9150611975841031946284) (lf 57729259986953) (lf 57729259986953)) (node (lf 2056437) (lf 9150593972437638709312) (lf 2056437) (lf 2056437)) (node (lf 981870486713761803) (lf 1103473179177041956) (lf 981870486713761803) (lf 981870486713761803))) (node (node (lf 10920940892388331929608) (lf 1116978477548781596) (lf 972859989864153110) (lf 10920940892388331929608)) (node (lf 9002984002601856041108) (lf 112157300195380) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 140204511772862) (lf 8412679180088710447180) (lf 140204511772862) (lf 140204511772862)) (node (lf 864776894657298456) (lf 138001460822078) (lf 864776894657298456) (lf 864776894657298456)))))) (node (node (node (node (node (lf 286725) (lf 981870486713761816) (lf 138001863524420) (lf 286725)) (node (lf 90067113590792198824411146) (lf 94561490010152) (lf 828753601236353050) (lf 90067113590792198824411146)) (node (lf 52232775720983) (lf 981901273039798324) (lf 52232775720983) (lf 52232775720983)) (node (lf 3195139) (lf 8412697194487219961932) (lf 3195139) (lf 3195139))) (node (node (lf 918828892453707908) (lf 7114014744) (lf 87967238717448) (lf 918828892453707908)) (node (lf 12282388643) (lf 119852807815208) (lf 792724800862027814) (lf 12282388643)) (node (lf 14832804045) (lf 1035927976699035702) (lf 14832804045) (lf 14832804045)) (node (lf 3309873) (lf 9371981937213971415130) (lf 3309873) (lf 3309873))) (node (node (lf 10330573015638421454856) (lf 1117024657037197336) (lf 666609715630997516) (lf 10330573015638421454856)) (node (lf 96114251527134608856825886) (lf 1116987273641361452) (lf 972885278631592004) (lf 96114251527134608856825886)) (node (lf 135255434215590) (lf 1035945568885194810) (lf 135255434215590) (lf 135255434215590)) (node (lf 3424613) (lf 134699570216972) (lf 3424613) (lf 3424613))) (node (node (lf 12886220956) (lf 954848888547131420) (lf 747678908312502292) (lf 12886220956)) (node (lf 12101532535098123534404) (lf 1116987273641803820) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 2023651) (lf 8855473088855513284672) (lf 2023651) (lf 2023651)) (node (lf 3489988615) (lf 138001058660388) (lf 3489988615) (lf 3489988615)))) (node (node (node (lf 1089541) (lf 7113867288) (lf 16442572904) (lf 1089541)) (node (lf 26941055082509) (lf 100059182432296) (lf 882806692772347936) (lf 26941055082509)) (node (lf 53332287348821) (lf 1008926169741606964) (lf 53332287348821) (lf 53332287348821)) (node (lf 3178765) (lf 8486466160781729382484) (lf 3178765) (lf 3178765))) (node (node (lf 10134659219) (lf 119852807815192) (lf 91265773649928) (lf 10134659219)) (node (lf 105015777091751) (lf 1008922871206674472) (lf 91266847850534) (lf 105015777091751)) (node (lf 193520556818520) (lf 9371927874227233570870) (lf 193520556818520) (lf 193520556818520)) (node (lf 3522881) (lf 1117018059967381604) (lf 3522881) (lf 3522881))) (node (node (lf 14631002258) (lf 1116978477548240924) (lf 738667311682322444) (lf 14631002258)) (node (lf 106115691323553) (lf 1026915279751823404) (lf 106115691323553) (lf 106115691323553)) (node (lf 57731139051561) (lf 1117015860944044090) (lf 57731139051561) (lf 57731139051561)) (node (lf 3244399) (lf 137998642249748) (lf 3244399) (lf 3244399))) (node (node (lf 15235080355) (lf 8486367050803601473564) (lf 972858889278636052) (lf 15235080355)) (node (lf 14832738445) (lf 1144014369366392884) (lf 14832738445) (lf 14832738445)) (node (lf 8121147479) (lf 1144030862041055304) (lf 8121147479) (lf 8121147479)) (node (lf 100059182432267) (lf 1130511269750145062) (lf 100059182432267) (lf 100059182432267)))) (node (node (node (lf 188423) (lf 1144008871808172056) (lf 747678904554258440) (lf 188423)) (node (lf 1062944631225090188) (lf 864791188308672552) (lf 747687702794911780) (lf 1062944631225090188)) (node (lf 66526963769417) (lf 1117018059967332404) (lf 66526963769417) (lf 66526963769417)) (node (lf 3277079) (lf 1080980466318524500) (lf 3277079) (lf 3277079))) (node (node (lf 83418980732527781374738436) (lf 1026937269984591896) (lf 12348801032) (lf 83418980732527781374738436)) (node (lf 136902151184567) (lf 1144034160575987752) (lf 972874283515314224) (lf 136902151184567)) (node (lf 15369789603) (lf 105560230330426) (lf 15369789603) (lf 15369789603)) (node (lf 3391821) (lf 134700912082952) (lf 3391821) (lf 3391821))) (node (node (lf 121506840682645) (lf 9150359765465805717532) (lf 972854492306014220) (lf 121506840682645)) (node (lf 46734412161093) (lf 1008900880974020652) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906676909) (lf 918839882200711232) (lf 15906676909) (lf 15906676909)) (node (lf 3408249) (lf 137998776516630) (lf 3408249) (lf 3408249))) (node (node (lf 125355869642914) (lf 7896161312436369653788) (lf 7231862349700968775702) (lf 125355869642914)) (node (lf 14698586323) (lf 954868679756480564) (lf 14698586323) (lf 14698586323)) (node (lf 16577781943) (lf 1026943867054456904) (lf 16577781943) (lf 16577781943)) (node (lf 100059450884107) (lf 134701583761450) (lf 100059450884107) (lf 100059450884107)))) (node (node (node (lf 352267) (lf 100059450884120) (lf 82468069883912) (lf 352267)) (node (lf 62126769446957) (lf 125351036928040) (lf 7969849213937586257956) (lf 62126769446957)) (node (lf 52232909905995) (lf 963870381587251254) (lf 52232909905995) (lf 52232909905995)) (node (lf 3162407) (lf 9150611998930776129622) (lf 3162407) (lf 3162407))) (node (node (lf 14362534034) (lf 119853881704472) (lf 6979928072) (lf 14362534034)) (node (lf 483357) (lf 1117024657037197352) (lf 12348932166) (lf 483357)) (node (lf 1099004218327990436) (lf 981896874993221690) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3391835) (lf 16845094920) (lf 3391835) (lf 3391835))) (node (node (lf 6375596055) (lf 1144000075715215388) (lf 7231844334202947633172) (lf 6375596055)) (node (lf 8412670172895966150788) (lf 8265105209906579554348) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 202317723664432) (lf 9371864829330008408128) (lf 202317723664432) (lf 202317723664432)) (node (lf 85763786211339) (lf 1130496975696117792) (lf 85763786211339) (lf 85763786211339))) (node (node (lf 26940786663461) (lf 9371927859933582409756) (lf 101165136936982) (lf 26940786663461)) (node (lf 121510599237843) (lf 126450682888244) (lf 121510599237843) (lf 121510599237843)) (node (lf 2007277) (lf 136347495776328) (lf 2007277) (lf 2007277)) (node (lf 1080976068271767563) (lf 16845832266) (lf 1080976068271767563) (lf 1080976068271767563))))) (node (node (node (node (lf 548875) (lf 85769020735512) (lf 16442523718) (lf 548875)) (node (lf 11544125602) (lf 94562832187432) (lf 101165405372442) (lf 11544125602)) (node (lf 52232641372183) (lf 116555346772020) (lf 52232641372183) (lf 52232641372183)) (node (lf 3318163) (lf 8412724216084984234060) (lf 3318163) (lf 3318163))) (node (node (lf 385055) (lf 918839882200645656) (lf 792723697592205320) (lf 385055)) (node (lf 3557187605) (lf 7114129448) (lf 101166210433062) (lf 3557187605)) (node (lf 53332690034775) (lf 1144014369366540342) (lf 53332690034775) (lf 53332690034775)) (node (lf 3522869) (lf 9372063002007264231514) (lf 3522869) (lf 3522869))) (node (node (lf 32437539397651) (lf 819740897712603164) (lf 666609718046916620) (lf 32437539397651)) (node (lf 12886466742) (lf 7822239236948668891180) (lf 6980091974) (lf 12886466742)) (node (lf 57731273498665) (lf 1144031961552699450) (lf 57731273498665) (lf 57731273498665)) (node (lf 3359079) (lf 137998105427980) (lf 3359079) (lf 3359079))) (node (node (lf 1335331) (lf 1026906483658801180) (lf 7231916391796985692180) (lf 1335331)) (node (lf 58829979623499) (lf 864791188308672564) (lf 58829979623499) (lf 58829979623499)) (node (lf 2056403) (lf 963882476215304264) (lf 2056403) (lf 2056403)) (node (lf 3892641803) (lf 137999715713060) (lf 3892641803) (lf 3892641803)))) (node (node (node (lf 4630585349) (lf 94561490010136) (lf 720652908340805640) (lf 4630585349)) (node (lf 97318390292645) (lf 112155286732840) (lf 101165808025632) (lf 97318390292645)) (node (lf 53332287348809) (lf 1080983764853276724) (lf 53332287348809) (lf 53332287348809)) (node (lf 3293453) (lf 8855419056655101018196) (lf 3293453) (lf 3293453))) (node (node (lf 10403111059) (lf 131948912115736) (lf 101166478606344) (lf 10403111059)) (node (lf 135802102669479) (lf 1117009263874179112) (lf 792726999885283370) (lf 135802102669479)) (node (lf 193520556769312) (lf 9150611981338590085174) (lf 193520556769312) (lf 193520556769312)) (node (lf 3227975) (lf 1080990361923174502) (lf 3227975) (lf 3227975))) (node (node (lf 2214830107) (lf 774704901707366428) (lf 7969759128750899150860) (lf 2214830107)) (node (lf 106115624206496) (lf 1116987273641410604) (lf 106115624206496) (lf 106115624206496)) (node (lf 66527500509225) (lf 1080989262411497530) (lf 66527500509225) (lf 66527500509225)) (node (lf 3375473) (lf 1103472078725873686) (lf 3375473) (lf 3375473))) (node (node (lf 1351717) (lf 954848888547246108) (lf 81370840547348) (lf 1351717)) (node (lf 1843405) (lf 116553870164020) (lf 1843405) (lf 1843405)) (node (lf 8523800631) (lf 1035945568885194824) (lf 8523800631) (lf 8523800631)) (node (lf 4832264203) (lf 1130522264866586662) (lf 4832264203) (lf 4832264203)))) (node (node (node (lf 40133852209157) (lf 4832264216) (lf 882786895388639240) (lf 40133852209157)) (node (lf 4228259887) (lf 1026920777309929512) (lf 747687705479266340) (lf 4228259887)) (node (lf 103971162662587912732344344) (lf 1117019159478976564) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3490073) (lf 8412697199984778100822) (lf 3490073) (lf 3490073))) (node (node (lf 954848892909928580) (lf 1117009263874179096) (lf 104458302767112) (lf 954848892909928580)) (node (lf 16644513974) (lf 1144037459110920232) (lf 104465953439806) (lf 16644513974)) (node (lf 1876069) (lf 112155286896698) (lf 1876069) (lf 1876069)) (node (lf 3375445) (lf 137999849668616) (lf 3375445) (lf 3375445))) (node (node (lf 990879889489084564) (lf 864776894657495068) (lf 828744804740546580) (lf 990879889489084564)) (node (lf 55531042086981) (lf 1116987273641525292) (lf 55531042086981) (lf 55531042086981)) (node (lf 69826572574827) (lf 1026926274868215872) (lf 69826572574827) (lf 69826572574827)) (node (lf 3506553) (lf 1130496975293464602) (lf 3506553) (lf 3506553))) (node (node (lf 1368103) (lf 954848890023739420) (lf 6494001593950499291158) (lf 1368103)) (node (lf 14430134467) (lf 1026926274868150324) (lf 14430134467) (lf 14430134467)) (node (lf 206716307161192) (lf 1117015860944044104) (lf 206716307161192) (lf 206716307161192)) (node (lf 116553870163979) (lf 134701986136112) (lf 116553870163979) (lf 116553870163979)))) (node (node (node (lf 42334217805837) (lf 981884780365135896) (lf 720660604922314760) (lf 42334217805837)) (node (lf 91882494582086001678942224) (lf 136347495383080) (lf 882795693897973796) (lf 91882494582086001678942224)) (node (lf 1558297154224209946) (lf 1035927976698921014) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3408169) (lf 1144031961552863318) (lf 3408169) (lf 3408169))) (node (node (lf 18143619768341) (lf 1035951066443415576) (lf 7382827016) (lf 18143619768341)) (node (lf 434221) (lf 94561892728876) (lf 118759604682840) (lf 434221)) (node (lf 65428391796839) (lf 1117004865827602490) (lf 65428391796839) (lf 65428391796839)) (node (lf 3277151) (lf 1103463281961631756) (lf 3277151) (lf 3277151))) (node (node (lf 53328528793625) (lf 7822239228152575868956) (lf 720657311219318804) (lf 53328528793625)) (node (lf 12027736542807803314182) (lf 8412697176895033917484) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 974931) (lf 9371900858127027437632) (lf 974931) (lf 974931)) (node (lf 105557411430411) (lf 1130507970812559392) (lf 105557411430411) (lf 105557411430411))) (node (node (lf 57727649128487) (lf 8855446047466539712540) (lf 7969876227838769135638) (lf 57727649128487)) (node (lf 117112149942421) (lf 139646433034292) (lf 117112149942421) (lf 117112149942421)) (node (lf 2089087) (lf 1144050653250650184) (lf 2089087) (lf 2089087)) (node (lf 1144039658134208523) (lf 16443179112) (lf 1144039658134208523) (lf 1144039658134208523))))) (node (node (node (node (lf 77978150488493595035746308) (lf 94560953106456) (lf 16845094986) (lf 77978150488493595035746308)) (node (lf 1417261) (lf 981879282806915112) (lf 7231862355198526914592) (lf 1417261)) (node (lf 135804250415255) (lf 981902372551442484) (lf 135804250415255) (lf 135804250415255)) (node (lf 3514795) (lf 8855473095452583051340) (lf 3514795) (lf 3514795))) (node (node (lf 3288473613) (lf 1035933474257109016) (lf 972867685371379720) (lf 3288473613)) (node (lf 1499191) (lf 954875276826345512) (lf 101166210727974) (lf 1499191)) (node (lf 69825498701855) (lf 8043735279319965663286) (lf 69825498701855) (lf 69825498701855)) (node (lf 3522871) (lf 9371981940512506298464) (lf 3522871) (lf 3522871))) (node (node (lf 85231410240267290920763402) (lf 918820090991149084) (lf 7969669056758351577100) (lf 85231410240267290920763402)) (node (lf 1581121) (lf 9371765739143089799212) (lf 118754638626904) (lf 1581121)) (node (lf 66527500755017) (lf 119853881704506) (lf 66527500755017) (lf 66527500755017)) (node (lf 3228009) (lf 1130493676355878932) (lf 3228009) (lf 3228009))) (node (node (lf 2886000675) (lf 1116978477548388380) (lf 882806691967041556) (lf 2886000675)) (node (lf 42336231399437) (lf 963870381587218484) (lf 42336231399437) (lf 42336231399437)) (node (lf 1728691) (lf 963886874261880904) (lf 1728691) (lf 1728691)) (node (lf 139646432772107) (lf 134701181108260) (lf 139646432772107) (lf 139646432772107)))) (node (node (node (lf 4630683653) (lf 954857684640038936) (lf 792710503452475400) (lf 4630683653)) (node (lf 130303739125901) (lf 123151745187880) (lf 882793494874718240) (lf 130303739125901)) (node (lf 48934106505241) (lf 1035951066443415604) (lf 48934106505241) (lf 48934106505241)) (node (lf 3260687) (lf 8855446078252865290324) (lf 3260687) (lf 3260687))) (node (node (lf 7748434236364146507923) (lf 963882476215304216) (lf 972874282441244680) (lf 7748434236364146507923)) (node (lf 105015642742935) (lf 1035945568885194792) (lf 101166479114282) (lf 105015642742935)) (node (lf 15101272225) (lf 105557948629050) (lf 15101272225) (lf 15101272225)) (node (lf 3408201) (lf 9372063008604333998182) (lf 3408201) (lf 3408201))) (node (node (lf 2214830101) (lf 7822194192156302082076) (lf 792710507210866700) (lf 2214830101)) (node (lf 5033730115) (lf 8412580083304722071596) (lf 5033730115) (lf 5033730115)) (node (lf 1630363545429098538) (lf 1117019159478976570) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3482023) (lf 134702523662358) (lf 3482023) (lf 3482023))) (node (node (lf 55528894308389) (lf 85769021095964) (lf 828750302432985110) (lf 55528894308389)) (node (lf 16107962572) (lf 125351036928052) (lf 16107962572) (lf 16107962572)) (node (lf 17114800375) (lf 1144031961552699464) (lf 17114800375) (lf 17114800375)) (node (lf 119852807651339) (lf 137999850258470) (lf 119852807651339) (lf 119852807651339)))) (node (node (node (lf 40134926016521) (lf 119852807651352) (lf 81370839941128) (lf 40134926016521)) (node (lf 7449468971) (lf 1144014369366392872) (lf 828759099465662500) (lf 7449468971)) (node (lf 136904298930389) (lf 139646433312820) (lf 136904298930389) (lf 136904298930389)) (node (lf 3277083) (lf 9371927891819419615318) (lf 3277083) (lf 3277083))) (node (node (lf 116558702747780) (lf 1026938369496236056) (lf 107756837699592) (lf 116558702747780)) (node (lf 4228341787) (lf 1117018059967332392) (lf 972885284000301124) (lf 4228341787)) (node (lf 1603338648727339044) (lf 123151745351738) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3490133) (lf 16845832200) (lf 3490133) (lf 3490133))) (node (node (lf 2214846491) (lf 963856087936040988) (lf 675621314274443284) (lf 2214846491)) (node (lf 125908377247941) (lf 8855355984270085161004) (lf 125908377247941) (lf 125908377247941)) (node (lf 61030076833839) (lf 1116998268757803072) (lf 61030076833839) (lf 61030076833839)) (node (lf 3416479) (lf 1130507970409906202) (lf 3416479) (lf 3416479))) (node (node (lf 88859811120685952419553286) (lf 8043744272225569259548) (lf 6494019608349008805910) (lf 88859811120685952419553286)) (node (lf 1744981) (lf 1116998268757737524) (lf 1744981) (lf 1744981)) (node (lf 136905708437720) (lf 1080989262411497544) (lf 136905708437720) (lf 136905708437720)) (node (lf 126450682773515) (lf 134701986414640) (lf 126450682773515) (lf 126450682773515)))) (node (node (node (lf 95118293049477) (lf 4832313368) (lf 747685501624123400) (lf 95118293049477)) (node (lf 12886352044) (lf 1008911876090232872) (lf 972867686445547556) (lf 12886352044)) (node (lf 137453652033690) (lf 864791188845625398) (lf 137453652033690) (lf 137453652033690)) (node (lf 3260715) (lf 8486511200076538052698) (lf 3260715) (lf 3260715))) (node (node (lf 48930482233367) (lf 1144037459110920216) (lf 6051198665889813790732) (lf 48930482233367)) (node (lf 1564735) (lf 954857684640104492) (lf 882809987549134910) (lf 1564735)) (node (lf 61029808136231) (lf 1008922871206674490) (lf 61029808136231) (lf 61029808136231)) (node (lf 3408225) (lf 1103472078054785036) (lf 3408225) (lf 3408225))) (node (node (lf 53330676293661) (lf 8412535038512355262492) (lf 7231862348601457147924) (lf 53330676293661)) (node (lf 40136939708425) (lf 9150593961442522431532) (lf 40136939708425) (lf 40136939708425)) (node (lf 679987) (lf 8486511185782886891584) (lf 679987) (lf 679987)) (node (lf 85765799510027) (lf 137999447474208) (lf 85765799510027) (lf 85765799510027))) (node (node (lf 57727112224777) (lf 8855473069064303984668) (lf 82470351978518) (lf 57727112224777)) (node (lf 121510330671253) (lf 1008918473160097844) (lf 121510330671253) (lf 121510330671253)) (node (lf 1720444884563509310) (lf 9150539935839179931724) (lf 1720444884563509310) (lf 1720444884563509310)) (node (lf 85765396856856) (lf 138001460543550) (lf 85765396856856) (lf 85765396856856))))) (node (node (node (node (lf 1335443) (lf 4832165912) (lf 134704670769240) (lf 1335443)) (node (lf 3020251173) (lf 94565113888808) (lf 828753601639006240) (lf 3020251173)) (node (lf 1108004270019068054) (lf 117654858416180) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3211529) (lf 9372026965513663807564) (lf 3211529) (lf 3211529))) (node (node (lf 1204243) (lf 1144019866924613656) (lf 792724797103849480) (lf 1204243)) (node (lf 11437512780695877238806) (lf 112157300195368) (lf 91266445000742) (lf 11437512780695877238806)) (node (lf 12913288357932668993566) (lf 9150548930943806783542) (lf 12913288357932668993566) (lf 12913288357932668993566)) (node (lf 3277119) (lf 8855473108646722584676) (lf 3277119) (lf 3277119))) (node (node (lf 10470252690) (lf 1026906483658653724) (lf 720652910891106316) (lf 10470252690)) (node (lf 4362477601) (lf 954857684640153644) (lf 4362477601) (lf 4362477601)) (node (lf 62129454227529) (lf 1026943867054456890) (lf 62129454227529) (lf 62129454227529)) (node (lf 3457387) (lf 138001058529300) (lf 3457387) (lf 3457387))) (node (node (lf 12013838499) (lf 7822284264148849655836) (lf 101165002719252) (lf 12013838499)) (node (lf 182524098150412) (lf 1035927976698888244) (lf 182524098150412) (lf 182524098150412)) (node (lf 2007253) (lf 1035944469373550664) (lf 2007253) (lf 2007253)) (node (lf 1026915279751708683) (lf 1130500274633703462) (lf 1026915279751708683) (lf 1026915279751708683)))) (node (node (node (lf 11074183301) (lf 1026915279751708696) (lf 675621309442588680) (lf 11074183301)) (node (lf 130303739076749) (lf 131948911951912) (lf 87967910314016) (lf 130303739076749)) (node (lf 53332287332377) (lf 1144037459110920244) (lf 53332287332377) (lf 53332287332377)) (node (lf 3227925) (lf 9371972926716181774420) (lf 3227925) (lf 3227925))) (node (node (lf 46732801155093) (lf 1144026463994478616) (lf 107764488110088) (lf 46732801155093)) (node (lf 9076653869361651925142) (lf 1035947767908483112) (lf 101166881767472) (lf 9076653869361651925142)) (node (lf 7181475939) (lf 981890277923356730) (lf 7181475939) (lf 7181475939)) (node (lf 3162443) (lf 137998104625160) (lf 3162443) (lf 3162443))) (node (node (lf 121506840682651) (lf 8412490002516081475612) (lf 101164465848332) (lf 121506840682651)) (node (lf 15235326147) (lf 918828887084433452) (lf 15235326147) (lf 15235326147)) (node (lf 16175177957) (lf 139646433312826) (lf 16175177957) (lf 16175177957)) (node (lf 3424627) (lf 137998776221718) (lf 3424627) (lf 3424627))) (node (node (lf 88255274414894044026257412) (lf 7822338307344378200092) (lf 6125057705276382412822) (lf 88255274414894044026257412)) (node (lf 5704933443) (lf 136347495383092) (lf 5704933443) (lf 5704933443)) (node (lf 17114783975) (lf 119853881704520) (lf 17114783975) (lf 17114783975)) (node (lf 131948911951879) (lf 1130507971483648042) (lf 131948911951879) (lf 131948911951879)))) (node (node (node (lf 79791760605864921497911300) (lf 7113965592) (lf 792716001010696200) (lf 79791760605864921497911300)) (node (lf 1450033) (lf 116553870164008) (lf 882806693040783396) (lf 1450033)) (node (lf 136354006221012) (lf 864791188308705334) (lf 136354006221012) (lf 136354006221012)) (node (lf 3244321) (lf 8855446079352376918102) (lf 3244321) (lf 3244321))) (node (node (lf 84023517438318590189256710) (lf 1117010363385823256) (lf 118753161953288) (lf 84023517438318590189256710)) (node (lf 11584834533905444192282) (lf 1117019159478976552) (lf 12348637254) (lf 11584834533905444192282)) (node (lf 125909316706469) (lf 131948912115770) (lf 125909316706469) (lf 125909316706469)) (node (lf 3424599) (lf 16442245128) (lf 3424599) (lf 3424599))) (node (node (lf 2080595991) (lf 1035913683047710748) (lf 693635713455046676) (lf 2080595991)) (node (lf 1026937276964839618) (lf 8412670155297269645356) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 13503584177088541540398) (lf 8412634137495366893632) (lf 13503584177088541540398) (lf 13503584177088541540398)) (node (lf 3441023) (lf 137999044902938) (lf 3441023) (lf 3441023))) (node (node (lf 15436406946) (lf 9150548916650155622428) (lf 882806692101259286) (lf 15436406946)) (node (lf 1531272257522516036) (lf 117653516124212) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 2089211) (lf 1080990361923141704) (lf 2089211) (lf 2089211)) (node (lf 139646432919563) (lf 134703329247300) (lf 139646432919563) (lf 139646432919563)))) (node (node (node (lf 94568470126724) (lf 119852807700504) (lf 882793492458504200) (lf 94568470126724)) (node (lf 1466419) (lf 1116998268757737512) (lf 828759099599880230) (lf 1466419)) (node (lf 14832853149) (lf 963870381587365942) (lf 14832853149) (lf 14832853149)) (node (lf 3522861) (lf 8486529214475047567450) (lf 3522861) (lf 3522861))) (node (node (lf 48929945329673) (lf 126450951569432) (lf 828743704692031500) (lf 48929945329673)) (node (lf 69823216705591) (lf 1026915279751774252) (lf 972885277557702724) (lf 69823216705591)) (node (lf 135255434215590) (lf 1144030862041055290) (lf 135255434215590) (lf 135255434215590)) (node (lf 3514795) (lf 1130500272888872972) (lf 3514795) (lf 3514795))) (node (node (lf 87045020344130017658339344) (lf 9150404801462079504412) (lf 6272640663966070390804) (lf 87045020344130017658339344)) (node (lf 57730333745221) (lf 9371972904725949218860) (lf 57730333745221) (lf 57730333745221)) (node (lf 2007267) (lf 8486529200181396406336) (lf 2007267) (lf 2007267)) (node (lf 1144000075715018759) (lf 1130494776941264932) (lf 1144000075715018759) (lf 1144000075715018759))) (node (node (lf 10920940892388331913224) (lf 1144000075715657756) (lf 82470352175126) (lf 10920940892388331913224)) (node (lf 9003002017000365523092) (lf 1080976068271767604) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 140204511772862) (lf 8486466156383682871372) (lf 140204511772862) (lf 140204511772862)) (node (lf 85766739034136) (lf 138001460871230) (lf 85766739034136) (lf 85766739034136)))))) (node (node (node (node (node (lf 548869) (lf 1008892084880637976) (lf 16844931142) (lf 548869)) (node (lf 90068884478223274941366282) (lf 819749693805658152) (lf 882806692369694746) (lf 90068884478223274941366282)) (node (lf 48934106488855) (lf 1008922871206674484) (lf 48934106488855) (lf 48934106488855)) (node (lf 3219847) (lf 981896876067078220) (lf 3219847) (lf 3219847))) (node (node (lf 253969) (lf 131948912001048) (lf 87967909806088) (lf 253969)) (node (lf 12282388627) (lf 123151745351720) (lf 855785095410728998) (lf 12282388627)) (node (lf 14832803997) (lf 100062672257078) (lf 14832803997) (lf 14832803997)) (node (lf 3391797) (lf 1080983764853407834) (lf 3391797) (lf 3391797))) (node (node (lf 10330573015638421438472) (lf 1144050653250650136) (lf 7969660049559096819724) (lf 10330573015638421438472)) (node (lf 96114251527134608588390430) (lf 1144008871808237612) (lf 107759119614020) (lf 96114251527134608588390430)) (node (lf 62129454243941) (lf 117654858416186) (lf 62129454243941) (lf 62129454243941)) (node (lf 3457381) (lf 137998105133068) (lf 3457381) (lf 3457381))) (node (node (lf 15033704604) (lf 963856087936090140) (lf 747678908983590932) (lf 15033704604)) (node (lf 12101532535098123534344) (lf 9150666019036560490540) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 2023635) (lf 9371981922920320254016) (lf 2023635) (lf 2023635)) (node (lf 3489988619) (lf 1130507971080994852) (lf 3489988619) (lf 3489988619)))) (node (node (node (lf 872488965) (lf 131948911853592) (lf 16845226088) (lf 872488965)) (node (lf 3288702989) (lf 3892740136) (lf 101165807747104) (lf 3288702989)) (node (lf 48934106603593) (lf 1026940568519524404) (lf 48934106603593) (lf 48934106603593)) (node (lf 3195149) (lf 9150548947436481200212) (lf 3195149) (lf 3195149))) (node (node (lf 10403094675) (lf 123151745351704) (lf 91266444738568) (lf 10403094675)) (node (lf 105015777091735) (lf 1026937269984591912) (lf 91266847932454) (lf 105015777091735)) (node (lf 1585320401457315872) (lf 9371954895824997842998) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3547567) (lf 1144039658134257764) (lf 3547567) (lf 3547567))) (node (node (lf 1286173) (lf 1144000075715117084) (lf 828753600296828940) (lf 1286173)) (node (lf 106115288670369) (lf 1035922479140782124) (lf 106115288670369) (lf 106115288670369)) (node (lf 66528037642313) (lf 1144037459110920250) (lf 66528037642313) (lf 66528037642313)) (node (lf 3285391) (lf 137998642298900) (lf 3285391) (lf 3285391))) (node (node (lf 12013887651) (lf 864776897476165660) (lf 81370840383508) (lf 12013887651)) (node (lf 15906480269) (lf 105557411708980) (lf 15906480269) (lf 15906480269)) (node (lf 8121147447) (lf 981902372551442504) (lf 8121147447) (lf 8121147447)) (node (lf 3892740107) (lf 134701315047462) (lf 3892740107) (lf 3892740107)))) (node (node (node (lf 319495) (lf 100059182432280) (lf 792714901499052040) (lf 319495)) (node (lf 1062946280693858444) (lf 100060390408232) (lf 7969741127546529169444) (lf 1062946280693858444)) (node (lf 53332287234073) (lf 1144039658134208564) (lf 53332287234073) (lf 53332287234073)) (node (lf 3326231) (lf 1144030862041235540) (lf 3326231) (lf 3326231))) (node (node (lf 117108525670547) (lf 1035944469373550616) (lf 12348882952) (lf 117108525670547)) (node (lf 12886417590) (lf 1026943867054456872) (lf 882809992917844030) (lf 12886417590)) (node (lf 15504007363) (lf 1080969471201902650) (lf 15504007363) (lf 15504007363)) (node (lf 3440973) (lf 137999446966280) (lf 3440973) (lf 3440973))) (node (node (lf 121506840682637) (lf 9371720694350722990108) (lf 5903633724897170210836) (lf 121506840682637)) (node (lf 55530505183301) (lf 1026915279751938092) (lf 55530505183301) (lf 55530505183301)) (node (lf 15906480301) (lf 954868679756546112) (lf 15906480301) (lf 15906480301)) (node (lf 3424633) (lf 1130491477735243802) (lf 3424633) (lf 3424633))) (node (node (lf 1026915284114751620) (lf 8043735265026314502172) (lf 7969732112650693017622) (lf 1026915284114751620)) (node (lf 14295916739) (lf 963875879145439284) (lf 14295916739) (lf 14295916739)) (node (lf 16577650871) (lf 1035951066443415624) (lf 16577650871) (lf 16577650871)) (node (lf 1026920777309929483) (lf 138000118693930) (lf 1026920777309929483) (lf 1026920777309929483)))) (node (node (node (lf 614411) (lf 864791188308672536) (lf 972859988789870600) (lf 614411)) (node (lf 62126769446953) (lf 126450682773544) (lf 855774096133701668) (lf 62126769446953)) (node (lf 52232909840411) (lf 981884780365168694) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227943) (lf 9371972927815693402198) (lf 3227943) (lf 3227943))) (node (node (lf 117659959222418) (lf 1080983764853276696) (lf 118753564753928) (lf 117659959222418)) (node (lf 532533) (lf 1144046255204073512) (lf 118759604551754) (lf 532533)) (node (lf 9003074083391570215076) (lf 1008918473160097850) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3440987) (lf 16442523656) (lf 3440987) (lf 3440987))) (node (node (lf 6375858207) (lf 819740897981153308) (lf 720657308937617428) (lf 6375858207)) (node (lf 1026937276964839556) (lf 8412679162496524402732) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 16175177905) (lf 7896161332227578953792) (lf 16175177905) (lf 16175177905)) (node (lf 2684551179) (lf 1130500274231050272) (lf 2684551179) (lf 2684551179))) (node (node (lf 22542605918217) (lf 8412724189696705167388) (lf 101165136986134) (lf 22542605918217)) (node (lf 119311307530437) (lf 7114129460) (lf 119311307530437) (lf 119311307530437)) (node (lf 2007261) (lf 139646433312840) (lf 2007261) (lf 2007261)) (node (lf 119853881704455) (lf 134704671424600) (lf 119853881704455) (lf 119853881704455))))) (node (node (node (node (lf 286739) (lf 1080949679992307736) (lf 16845176902) (lf 286739)) (node (lf 1409195) (lf 918828887084204072) (lf 882790196339834906) (lf 1409195)) (node (lf 103367511432038939215151174) (lf 1080980466318344244) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3350935) (lf 9371954907919625748556) (lf 3350935) (lf 3350935))) (node (node (lf 9961448981879765155846) (lf 963875879145439256) (lf 101166075904008) (lf 9961448981879765155846)) (node (lf 29140480991253) (lf 131948912115752) (lf 972878685722574886) (lf 29140480991253)) (node (lf 69825498701915) (lf 8043699250522946633782) (lf 69825498701915) (lf 69825498701915)) (node (lf 3359031) (lf 8486529217773582450784) (lf 3359031) (lf 3359031))) (node (node (lf 50029725442067) (lf 85765799608348) (lf 6051207673089068548108) (lf 50029725442067)) (node (lf 139650863194294) (lf 7896026213243641315372) (lf 7382745158) (lf 139650863194294)) (node (lf 66528037642343) (lf 1008926169741606970) (lf 66528037642343) (lf 66528037642343)) (node (lf 3408231) (lf 1130485979774369812) (lf 3408231) (lf 3408231))) (node (node (lf 2617548835) (lf 1035913683047759900) (lf 7969786154746709934100) (lf 2617548835)) (node (lf 12175256454401242972170) (lf 100060390408244) (lf 12175256454401242972170) (lf 12175256454401242972170)) (node (lf 2056371) (lf 981896874993221704) (lf 2056371) (lf 2056371)) (node (lf 112155286634507) (lf 137999715745828) (lf 112155286634507) (lf 112155286634507)))) (node (node (node (lf 1409392645) (lf 94561892663320) (lf 738667307118723080) (lf 1409392645)) (node (lf 97318390292621) (lf 116553870114856) (lf 101165808074784) (lf 97318390292621)) (node (lf 66526963769431) (lf 1117012562409111604) (lf 66526963769431) (lf 66526963769431)) (node (lf 3162383) (lf 9150566961834990714964) (lf 3162383) (lf 3162383))) (node (node (lf 12013723795) (lf 136347495497752) (lf 972870983906312200) (lf 12013723795)) (node (lf 135802102669463) (lf 1144030862041055272) (lf 882806693443436586) (lf 135802102669463)) (node (lf 15101305049) (lf 8855473083357955145782) (lf 15101305049) (lf 15101305049)) (node (lf 3260743) (lf 1117019159479009382) (lf 3260743) (lf 3260743))) (node (node (lf 15944730714125) (lf 7084324429206577840156) (lf 765688909446594572) (lf 15944730714125)) (node (lf 106115221553312) (lf 1144008871808286764) (lf 106115221553312) (lf 106115221553312)) (node (lf 108807751456828358694338600) (lf 1117018059967332410) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3408241) (lf 1130493676490096662) (lf 3408241) (lf 3408241))) (node (node (lf 29139809902627) (lf 963856087936204828) (lf 7969687076654419230742) (lf 29139809902627)) (node (lf 1974477) (lf 117653516009524) (lf 1974477) (lf 1974477)) (node (lf 7986798679) (lf 117654858416200) (lf 7986798679) (lf 7986798679)) (node (lf 112155286732811) (lf 137999850127398) (lf 112155286732811) (lf 112155286732811)))) (node (node (node (lf 40134925950981) (lf 112155286732824) (lf 81368558239752) (lf 40134925950981)) (node (lf 7449485359) (lf 1035927976698888232) (lf 765702101304426532) (lf 7449485359)) (node (lf 123709622509781) (lf 1144040757645852724) (lf 123709622509781) (lf 123709622509781)) (node (lf 3522841) (lf 8486484176279750525014) (lf 3522841) (lf 3522841))) (node (node (lf 116558702747794) (lf 1144030862041055256) (lf 972881979022753800) (lf 116558702747794)) (node (lf 136352328261814) (lf 1035953265466703912) (lf 104465953521726) (lf 136352328261814)) (node (lf 57731139264581) (lf 116553870278714) (lf 57731139264581) (lf 57731139264581)) (node (lf 3391829) (lf 138000118136840) (lf 3391829) (lf 3391829))) (node (node (lf 990879889489084556) (lf 85766739230748) (lf 7010438369321756573716) (lf 990879889489084556)) (node (lf 117111747289283) (lf 1144008871808401452) (lf 117111747289283) (lf 117111747289283)) (node (lf 69826572574823) (lf 1035933474257174592) (lf 69826572574823) (lf 69826572574823)) (node (lf 3539321) (lf 1130500273828397082) (lf 3539321) (lf 3539321))) (node (node (lf 56628540153895) (lf 8855392004271011168284) (lf 828753600967917590) (lf 56628540153895)) (node (lf 14430134419) (lf 1035933474257109044) (lf 14430134419) (lf 14430134419)) (node (lf 206716307161176) (lf 1144037459110920264) (lf 206716307161176) (lf 206716307161176)) (node (lf 117653516009483) (lf 138000521019440) (lf 117653516009483) (lf 117653516009483)))) (node (node (node (lf 80999653353768227677749252) (lf 1008906378532012056) (lf 101165404733448) (lf 80999653353768227677749252)) (node (lf 91882494649641645491191824) (lf 139646432919592) (lf 972867685371658276) (lf 91882494649641645491191824)) (node (lf 1558295504352788506) (lf 100062672142390) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3457321) (lf 9150666042126304673878) (lf 3457321) (lf 3457321))) (node (node (lf 13745439023113) (lf 123152416636952) (lf 5534689831825006821388) (lf 13745439023113)) (node (lf 434205) (lf 864785690750517292) (lf 12348932190) (lf 434205)) (node (lf 61029942616135) (lf 1144026463994478650) (lf 61029942616135) (lf 61029942616135)) (node (lf 3318163) (lf 1130484879725854732) (lf 3318163) (lf 3318163))) (node (node (lf 35736342732825) (lf 7896026204447548293148) (lf 6125057704176870785044) (lf 35736342732825)) (node (lf 12027736550504384708614) (lf 981879283881033772) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 974899) (lf 9371909865326282195008) (lf 974899) (lf 974899)) (node (lf 119852807421963) (lf 137999447277600) (lf 119852807421963) (lf 119852807421963))) (node (node (lf 57727112241161) (lf 9150593952646429409308) (lf 882787997316579350) (lf 57727112241161)) (node (lf 121510599237829) (lf 954875276826345524) (lf 121510599237829) (lf 121510599237829)) (node (lf 69826438225983) (lf 8043735291414593568844) (lf 69826438225983) (lf 69826438225983)) (node (lf 139646433312779) (lf 16845832296) (lf 139646433312779) (lf 139646433312779))))) (node (node (node (node (lf 1204357) (lf 3489988632) (lf 16845176906) (lf 1204357)) (node (lf 26941055131685) (lf 1008900880973791272) (lf 7969732118148251156512) (lf 26941055131685)) (node (lf 135254427492562) (lf 1008923970718318644) (lf 135254427492562) (lf 135254427492562)) (node (lf 3547567) (lf 9371981929517390020684) (lf 3547567) (lf 3547567))) (node (node (lf 2214731785) (lf 105560230330392) (lf 90166262005768) (lf 2214731785)) (node (lf 34638307581975) (lf 981896874993221672) (lf 855775194974240806) (lf 34638307581975)) (node (lf 69825364451415) (lf 8855392018564662329398) (lf 69825364451415) (lf 69825364451415)) (node (lf 3391803) (lf 1144037459111002208) (lf 3391803) (lf 3391803))) (node (node (lf 85232590831888008332066826) (lf 954848888546983964) (lf 828747003226963980) (lf 85232590831888008332066826)) (node (lf 4362592305) (lf 864785690750566444) (lf 7382827102) (lf 4362592305)) (node (lf 66527500754985) (lf 1080983764853276730) (lf 66527500754985) (lf 66527500754985)) (node (lf 3359083) (lf 1130494775867523092) (lf 3359083) (lf 3359083))) (node (node (lf 3422904355) (lf 1144000075715264540) (lf 101165002440724) (lf 3422904355)) (node (lf 182524098199620) (lf 981884780365135924) (lf 182524098199620) (lf 182524098199620)) (node (lf 9224480056518695862450) (lf 981901273039798344) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 94561490010123) (lf 134701181157412) (lf 94561490010123) (lf 94561490010123)))) (node (node (node (lf 10000375941) (lf 963864884028997656) (lf 101164465094664) (lf 10000375941)) (node (lf 97318390243469) (lf 125351036878888) (lf 87967239028768) (lf 97318390243469)) (node (lf 66526426882073) (lf 123152416636980) (lf 66526426882073) (lf 66526426882073)) (node (lf 3293455) (lf 9150593983432754987092) (lf 3293455) (lf 3293455))) (node (node (lf 1220629) (lf 981896874993221656) (lf 96763331870728) (lf 1220629)) (node (lf 135802505322647) (lf 1117010363385823272) (lf 855785096081817648) (lf 135802505322647)) (node (lf 123709823844512) (lf 918839882200645690) (lf 123709823844512) (lf 123709823844512)) (node (lf 3424585) (lf 1117024657037197418) (lf 3424585) (lf 3424585))) (node (node (lf 2214830093) (lf 7895981168451274506268) (lf 882806691430170636) (lf 2214830093)) (node (lf 5033746499) (lf 8486367059599694495788) (lf 5033746499) (lf 5033746499)) (node (lf 1630363545428901930) (lf 1144040757645852730) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3506545) (lf 138001058545686) (lf 3506545) (lf 3506545))) (node (node (lf 55528894341157) (lf 1080949679992668188) (lf 7231844335302459260950) (lf 55528894341157)) (node (lf 1728595) (lf 126450682773556) (lf 1728595) (lf 1728595)) (node (lf 16712130791) (lf 1008926169741606984) (lf 16712130791) (lf 16712130791)) (node (lf 125351036878859) (lf 1130500274902138922) (lf 125351036878859) (lf 125351036878859)))) (node (node (node (lf 40134926082057) (lf 123151745187864) (lf 720658405899026440) (lf 40134926082057)) (node (lf 4228243495) (lf 105557411708968) (lf 792723699068698660) (lf 4228243495)) (node (lf 1117015867454570708) (lf 1117024657037197364) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3293467) (lf 8412724221582542372950) (lf 3293467) (lf 3293467))) (node (node (lf 1237015) (lf 1035945568885194776) (lf 972885277557686280) (lf 1237015)) (node (lf 3959840795) (lf 1144039658134208552) (lf 107764488323140) (lf 3959840795)) (node (lf 1603336999258325028) (lf 125351037042746) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3539285) (lf 138001460477960) (lf 3539285) (lf 3539285))) (node (node (lf 2214846487) (lf 981870486713958428) (lf 675621314945531924) (lf 2214846487)) (node (lf 117111747289221) (lf 9150503889449974857772) (lf 117111747289221) (lf 117111747289221)) (node (lf 69826438324271) (lf 1144019866924679232) (lf 69826438324271) (lf 69826438324271)) (node (lf 3359103) (lf 137999044624410) (lf 3359103) (lf 3359103))) (node (node (lf 88859811120685952352403462) (lf 8265105201110486532124) (lf 7969759134248457289750) (lf 88859811120685952352403462)) (node (lf 48933972369429) (lf 1144019866924613684) (lf 48933972369429) (lf 48933972369429)) (node (lf 136905708437688) (lf 1117018059967332424) (lf 136905708437688) (lf 136905708437688)) (node (lf 7114014731) (lf 138000521347120) (lf 7114014731) (lf 7114014731)))) (node (node (node (lf 112710479093893) (lf 112155286781976) (lf 792721498568917000) (lf 112710479093893)) (node (lf 16107577516) (lf 1026926274868150312) (lf 90166933569572) (lf 16107577516)) (node (lf 15101305051) (lf 7822284278442500816950) (lf 15101305051) (lf 15101305051)) (node (lf 3309867) (lf 1008926170412744794) (lf 3309867) (lf 3309867))) (node (node (lf 48929945346057) (lf 1035953265466703896) (lf 6124985642184786214924) (lf 48929945346057)) (node (lf 35738356244535) (lf 963864884029063212) (lf 104460584534078) (lf 35738356244535)) (node (lf 108203214782563847118798918) (lf 116555346772026) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3440993) (lf 1130493675819008012) (lf 3440993) (lf 3440993))) (node (node (lf 35736342700049) (lf 8486322014807327686684) (lf 7969732111551181389844) (lf 35736342700049)) (node (lf 57730333745223) (lf 8486529189186280128556) (lf 57730333745223) (lf 57730333745223)) (node (lf 1666396739890462770) (lf 1008911876761583680) (lf 1666396739890462770) (lf 1666396739890462770)) (node (lf 864776894657298443) (lf 134700912672800) (lf 864776894657298443) (lf 864776894657298443))) (node (node (lf 57727649128457) (lf 9371981903129110954012) (lf 972859988790296598) (lf 57727649128457)) (node (lf 9003002018649834406084) (lf 1026932871938015284) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1720444884026638398) (lf 9371900864724097204300) (lf 1720444884026638398) (lf 1720444884026638398)) (node (lf 819740897712504856) (lf 138001460576318) (lf 819740897712504856) (lf 819740897712504856))))) (node (node (node (node (lf 1597587) (lf 116553870016536) (lf 138003205701720) (lf 1597587)) (node (lf 24741897609229) (lf 1080958476085461032) (lf 7969741125347505913888) (lf 24741897609229)) (node (lf 135254427492502) (lf 1080981565829988404) (lf 135254427492502) (lf 135254427492502)) (node (lf 3227913) (lf 9372062994310682837068) (lf 3227913) (lf 3227913))) (node (node (lf 1543675923) (lf 112155286896664) (lf 101166210138120) (lf 1543675923)) (node (lf 105015777091763) (lf 1080976068271767592) (lf 972868785286086694) (lf 105015777091763)) (node (lf 12913288357382577635358) (lf 9371909859828724056118) (lf 12913288357382577635358) (lf 12913288357382577635358)) (node (lf 3309887) (lf 9150621013826612281444) (lf 3309887) (lf 3309887))) (node (node (lf 119857237680274) (lf 1035913683047612444) (lf 6125057699778824273932) (lf 119857237680274)) (node (lf 1441187619047604256) (lf 963864884029112364) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 62129454227497) (lf 1035951066443415610) (lf 62129454227497) (lf 62129454227497)) (node (lf 3506539) (lf 1130507970007253012) (lf 3506539) (lf 3506539))) (node (node (lf 15235063971) (lf 7896071240443822080028) (lf 7969849205141493235732) (lf 15235063971)) (node (lf 14832738501) (lf 100062672109620) (lf 14832738501) (lf 14832738501)) (node (lf 2023543) (lf 116555346772040) (lf 2023543) (lf 2023543)) (node (lf 94565113888779) (lf 134702523793446) (lf 94565113888779) (lf 94565113888779)))) (node (node (node (lf 13221666949) (lf 94565113888792) (lf 693635708220506120) (lf 13221666949)) (node (lf 792728653582860428) (lf 136347495333928) (lf 87968313049120) (lf 792728653582860428)) (node (lf 66526426865737) (lf 1035953265466703924) (lf 66526426865737) (lf 66526426865737)) (node (lf 3162391) (lf 1035944469642133588) (lf 3162391) (lf 3162391))) (node (node (lf 46732801187861) (lf 963886874261880856) (lf 12348604424) (lf 46732801187861)) (node (lf 9076626847213796245654) (lf 119853881704488) (lf 101166881816624) (lf 9076626847213796245654)) (node (lf 7181492323) (lf 1008911876090232890) (lf 7181492323) (lf 7181492323)) (node (lf 3195211) (lf 137998641561608) (lf 3195211) (lf 3195211))) (node (node (lf 86322065875085) (lf 8486276978811053899804) (lf 101164465897484) (lf 86322065875085)) (node (lf 124258908405955) (lf 954857684640268332) (lf 124258908405955) (lf 124258908405955)) (node (lf 16175177933) (lf 1117024657037197370) (lf 16175177933) (lf 16175177933)) (node (lf 3506547) (lf 1130522263792844822) (lf 3506547) (lf 3506547))) (node (node (lf 125905692565667) (lf 8855355975473992138780) (lf 6272631657866327261206) (lf 125905692565667)) (node (lf 5704933395) (lf 139646432919604) (lf 5704933395) (lf 5704933395)) (node (lf 17114783959) (lf 1080983764853276744) (lf 17114783959) (lf 17114783959)) (node (lf 131948911951883) (lf 138000118366250) (lf 131948911951883) (lf 131948911951883)))) (node (node (node (lf 79791760605869319544422404) (lf 131948911951896) (lf 101165136265224) (lf 79791760605869319544422404)) (node (lf 62125695688745) (lf 117653516009512) (lf 101166076182564) (lf 62125695688745)) (node (lf 136354476007638) (lf 100060390441014) (lf 136354476007638) (lf 136354476007638)) (node (lf 3277089) (lf 9150593984532266614870) (lf 3277089) (lf 3277089))) (node (node (lf 84023517546408279781031942) (lf 1144031961552699416) (lf 6308806664) (lf 84023517546408279781031942)) (node (lf 532539) (lf 1144040757645852712) (lf 118759604551750) (lf 532539)) (node (lf 130307497435301) (lf 136347495497786) (lf 130307497435301) (lf 130307497435301)) (node (lf 3490135) (lf 16844898312) (lf 3490135) (lf 3490135))) (node (node (lf 4228112411) (lf 85769020932124) (lf 693635713857699860) (lf 4228112411)) (node (lf 954875284410613892) (lf 8855392013067104190508) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1974385) (lf 8486421113790339317824) (lf 1974385) (lf 1974385)) (node (lf 3473791) (lf 137999044952090) (lf 3473791) (lf 3473791))) (node (node (lf 126456052375714) (lf 9371909845535072895004) (lf 101165136691222) (lf 126456052375714)) (node (lf 1531272257522515988) (lf 119852807815220) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 2056411) (lf 1117019159478976584) (lf 2056411) (lf 2056411)) (node (lf 139646433034251) (lf 16443179078) (lf 139646433034251) (lf 139646433034251)))) (node (node (node (lf 112160656171140) (lf 123151745237016) (lf 87965628104712) (lf 112160656171140)) (node (lf 3691421747) (lf 1144019866924613672) (lf 792724798580326438) (lf 3691421747)) (node (lf 15101305045) (lf 981884780365283382) (lf 15101305045) (lf 15101305045)) (node (lf 3178801) (lf 9371972930014716657754) (lf 3178801) (lf 3178801))) (node (node (lf 48930482233353) (lf 1080990361923141656) (lf 7010429357724455305228) (lf 48930482233353)) (node (lf 69823216672815) (lf 1035922479140732972) (lf 107759119417412) (lf 69823216672815)) (node (lf 15503999142) (lf 981902372551442490) (lf 15503999142) (lf 15503999142)) (node (lf 3539297) (lf 134702523580428) (lf 3539297) (lf 3539297))) (node (node (lf 87046200935750735069642768) (lf 864776894657544220) (lf 6494001592850987663380) (lf 87046200935750735069642768)) (node (lf 48933166948361) (lf 8855473077860397006892) (lf 48933166948361) (lf 48933166948361)) (node (lf 2007251) (lf 1026926275271098432) (lf 2007251) (lf 2007251)) (node (lf 1144000075715018763) (lf 1130496975964553252) (lf 1144000075715018763) (lf 1144000075715018763))) (node (node (lf 1400875) (lf 9150666010240467468316) (lf 828750302701420570) (lf 1400875)) (node (lf 9003002018649834291348) (lf 1117004865827602484) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 17114808510) (lf 9150548943038434689100) (lf 17114808510) (lf 17114808510)) (node (lf 918820090991050776) (lf 134703328313412) (lf 918820090991050776) (lf 918820090991050776)))))))
set_option maxRecDepth 524288 in
private def p36269 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7749f4c58b0b0613ea342c63704de18343424007800e0db29f0d3c1011617741888313062a0a9415a832f274e4f849f48fbb1e6e3f247a9825502ba4faa9f6c55315fd4fae0318045276a026476a53e99f924fa47c253b182864ec29f4c2171f7518fe3a8863ea7cf103406f53e5854a076a32ac7270ca94f862ee8313054a3e149e4cfc903e23b529dec5dd040229bc2a98a66821b177450e8a230aa6286a045c5e10116043432293bd04824f060d08212a777177419082a5061d19160868f991f6a19140f38eea8c8b04347cc8fb5031e011c04582150bba1914043808d27763de49ea8fd706260c447f9c295062a4d42322c10d1f323ed40c7804727c2022c2ee86451fae08bc7e3806504a23fcc1898295039607429d4c633011d3fce3228fd727aa3de404b8eea8c8b04347cc8fb5031e022c10a85e104ba0904109801d27563d7c031860101363de49e68ff28c03092c02385dd011e4ed431983150c120c3c333829503a104369f0808b046e3f5c1198fc70492019410a85dd2782049c9e88f5f275204341898311056a0c547a2804502ba3bac04c93b4821b4f040938ff3021a3de41918184821b4f8404582371fae3bac04c82331f8e3ed40ca804727524f0409393d11ebe00e403f824900ca08542ee8645061e0c54135867f0c060e8c3008671200a4064102802d066a043400a53a9a7c2022c11b8fd727523ed40f58eeaa75306649d481daa783177418893c927814e9e09d93d08c8b4f8404582371fae07ac1198fc7032a092414a8645274d4d46135935103a14f260b493e1011608dc7eb82331f8e1774188832f27923baa9dec5dd277a0c429f1c7530ca14f862ee831101164ef49efc5e127bb090c9edc24727b3066c10946a98ea21aa29ebc7530c614f562ee83250621022e0458ff2a7a7026c9e353d18bbe0482045c5dd279a022c7eb93cf86420c429e6c5dd06460c42045c20f1f8e022c10b8f9904363c3401c8f791dd64f24093807ca793092403285dd06260c4415382a5062a3d147da80f327914f2e05280e2a793026c9dd8047278f05f432c86698c0618bc0474645808e074433286030c3602649dd864501e6000c02c4645808e03cc0f580db03a218ee32287270cd118663a9863a81174f0c7f983211fae022c30c85dd038a3e640f28fb5278b0a9418953c38bba0c429e0cf7906463fca9dfc7590e714ef61908ff28f031834335408b8bba022c18847198eb6080e3aa871881173fcc18a8a1d1412083c7e382030f021e0c045832306423de47eb809b276918f615380e2839719ac047860d0c6d071e2ef93b681174eec7bc808b1ebe05747a281c71fe507160e280190395071e2ee82a706460c3a045d3bb1ef2022c0438619272a177c09081250272049c09d8017003a02740568f271e1a3d14017806f0c4e18a430386090d0218f49de81c71f3206d406180ef1dd54ef69dd8f79011a021c2ee8311062a0c941358fd6a777177c0aa81571ebe4edc7a253b9832a07429d3d3a71e894ede0568124a76b09ac9d9c08f0cfe1d4431753b1806e01f230cc61926c717741894a138332076a30cceeb0c32284c2f0858b0b0615ec27184e1204e175c02082a7054a3d147da81c303de007440a80ef1e4e407e1f980d0970306640ee47338ebe158c309c6130e652d0e2d085f32656172a30cca130846177c2ee82f51702407c9b18b4b16862d3c5a490190b420e342f98b3d0eae0ecc30c8b450de64ebe24784a4a6c74d8c813501f9dd6409c1bd90129703162c8138583169a288428c8b81275213f2509c5830af6407c50985d5204e2d341c18eeaa75b006c01081c294274e9c50953ab8bbe0492509d3a9203e16342c585831e8a409c27e841b142610148114a1396d2145c509532d8b424cb29d4c2a51fe54e9e1538ff2a74b1114293936a8c2f185c34a41a3834606942cb53a387be4e8636a85cf0c2b18543a6539f82e2129a9cec5a30a2a172a9cdc5a10be94e663a286878eaa1a1a207c5af06d2103a9cbc5bb0b320b142ec5395964a0b8457e53938b3217529c8c5a10b9d4e3e9a48022a71b1b441ef538b84ce2de29c4c5ad0be94e1e3ac868ea70b12949c1c6cf0eaa1bd29c0c3bb07bd4dfe23d85eaa6fb036414d473d8e7a15da368c7490da117ee2ee85b50bf5193630a864ca6f7015c21a9066a6f31b34371c7590dc51846308869305354dde36686d98eb21b629bac01d003e132a9b9c5b308624dc606c8410a6df162c2be9338a6db17c42b087570eb21cb29b5c5cb26d312949b3c7470e921bda9b2c59b09c217a41fb53638a4e4d862948a0ca6bf109c9aec3b907b94d6e00b801f06bd4d6605480caa6af02940655355819600740e4535384da4d4633287510cfd4d3e2ee85eaa69b1abc9a5c7270c894d260ce819f0b2d4d1e2c28591083512a624784a8a68b151c2f545db8b32176a9a1c5990b6a17629a0c5dd1a79107e20f858708314cfe25985eaa67b3b842338ee4a67716342bf9339891217aa99bc38d0a6d4cd62e684d526671d14381c7550e054cc624085eaa65f0e3423740b3815602cc0a6532d8b9a17cc995c74326531d643ab53278166047a992c5910b0e13ea991c52d088a1742990c5a70b9d4c7e98f82df05d6264a98fc9a905ca331a98ec3c70792008a0f1c1a103c54c6e24683c108d14c6621683690709) (ReplayFast.packedGroup 6 0x51461098244a89f0b7c5e8544d85c20b9c662544b85be36229e6c57b1e1e232234bc7550d2d4d06021809702ae05f406d8f5da7ea1972788c88505be225a787c1c70bbe3c4407c80f31e523c3a788c1c70bbe3cac0778f111e53029c092457b9d8615ec7a7943503ee3d722bdcec30af650b42bd868f0b1e160c9a08f29057a0c9c7a380f311914d069a094348af750d42bd9341a79a1a3c1558f528af715ec9e193411e5203cca0d8f46a6833d542ee93408c5b19dc377862c8bab08dc13a457b8af6160c2ea82d11ea5510e1708990a8634f547a753cd9e9607bc7ae53419206221417c889691932214170885c901b203442e8c0d0176257a406c80d017202f44e6480d919202fc406466f8e6a19ba7c3cf871e5603fc7604f8781ee03d47634f739e7e3dcc0798ee28d1f3e1c7c28f870d1e177417e94429f0f3e1c7ad8f8726821a3c2f78f5e9f0f4ef47c381c70bc615ec2c6943107f24f341669438a79b177c68a934108a24f34683543199ee071c7c38f0f177202f444253a38776110c9d146158c2a1b527c3cc6f0d1e0a5ca1893bd1f0e3c5ca23c5df024a3f6e00e81da9f0f2ee4637888501b2341c2f1857b0b1a02dc07780bd19ee0fe422882cd1da91a3ea1a868f26c63ce47aa8fdb277a3c7c44282c701da3e1c1938f6c9f0f2ee42f08fcb065a511c9d38f87048e06c459454498bba0c84187468f8d1e3e161708b9e8ec716842e6468f85be1d8c34793631fb51a3e2ee83130d1e3d54a238fcb064e177c09281210bc6007400b80a71f0a070aa23c5df0bc209741968125274e007400b81c3288b084c1214f85846e054a7b1cf631f391a3e16f868f0ec70b845e846e58eb61a563aa86e48d1f0b84a22868f18a616b414194350d2a0a643b181ed03d23e147c383211f011d8e9b18ffa8d2b177c61585ad0bc61a5435387630bea0b9424b848f12be307461b818308a612da347c5ad050650d42c5858305c2511c2e687430eb21a3c14c81cd039e141462454478af6162c2f0852309c63102a22c5dd28870b8462a5441894e50fe9b385ce8e8f1d243a3543d8c6e023a79ccf55038e3ce2a1dd3d527bd50e679b9437838e3d4a36fc6df0dfa1d82367c7550d9d50d653482e1147550ce1708a68a8633d7c9a085ef1eb550b61908f52a82b060c19653e78b56124c2fa533d8a124cd27bfc5df014e04fc09147578eb21d5c9cd410d821a3dfa7a6cf4d0a623d62086c25d1e0204347d081eb1da9126699e8ec28227044c24c8f5aa7af09241258f9a9f9301147e18fbf1f9205949f3410d84ba04347b153cd892e3d029dec0a727553dfe50482e114093bee170892c9def3dc40ab8f3c904b2ca41708b00821b156404581cd0b16160c9e694190ece4eac00e8017038650840864767a82a3ca40aa8f2a8ce33d940aa81571e9a071c799410d8a0a04322acc25d0ab118361038609811e4f5c33946078ea219c2301c2e1160d18067bf8ef71df515660458f63283250b4301809b008e093c3008ecf00ca023c13886310c6e181c30686730e52093c30482631dc214c42ac84f51dbd18260ca8065040e14c47704601841e084c10a93df046600740c69421275618040318ec28c07026c0f58603042600749d5942f00c61d9c0798f288c0707ac30180650ece03cc799460383d6026c023824f0bba023c31786330c06182430d866704e23ccc079805910562094002855303a509c6023824f011e18cc30486670c5e180c33f85dd032a4fec9dc860109d60a549de830f15c60c542a78270a85b3d8c04593cd282e3b1c0f58f71008e093c033808f0c5e18cc30186090cfe199ca168f65285f083c1098215031a1802a16c047049e177429893b927f62b8c14a854f061e0c54138542b832a13d40eb54298e82199aa13cf331e323b3ca12c0ef01b5508e04c80951d7950860f281eb1d953dfe112821b1efd50662ee9418a83f197430fc7410c3d504e02381eb28253d8e2ee8f6328330a9c1894f639e02507ca0c8f311ec605947d7541f80c601947a593c91f35506604c8ecc9ec73c0479880450116093c04786330c12190ca0c93cd1ec55066a0f9419008a03747d7840d1f51507e0798ecca83b011404793f301bd506604e80a32831506e25a8188a8334eac7a5541781360264763541582ae05747a34ef7842e3bdaa09c02900b14ece2ee858f0b064f3415f83128c4f1d4c313426da76609b2a08d3290e014efe2bb93bf0e01503e3a98672a7e34fc4333540d83060cba9a9cfab1dc24fec04c9352a8170554095808f00e2502631787510c49501e2a689f6a80b2e0c2a68b7e8c1f1acc047860f0c71001e332866b0c06183430d86b1000d500e047862f0c66180c304861b0d5a001e003805ca8031d0435653ff8cd61bbc35853fd831a084a9fdc19503a54f8619b840d06dd4f269d593c5803a084a7b3d3a71ecd3c069f093df041e4f147808fba9f93027405193ab1e993c067e4808b27c24f149ef85dd06220c4c14a82b527923c02342c685011d4f2679b821b04aa01949e4815d0146011404a825500ca023c31986090c86037c7f5840d1fc14f2618a8f5327564f4400b801d024e070c7c2809500624f249fcc06f04d6189c9fbc7530d013f267e493c58bba4f129f7d3ef011d4fd63a08642a7e7190c9f8c7410c654fbe31a934b01b54f869f0819927d7)) (q (ReplayFast.packedGroup 6 0x1afc1388fbd0ccb3eec7be8ff684e3018c021808f0c621d4c3398651021e09c416d866484e3043c2ef85dd1e1209c27b7c10f00c6408c7e18f7d20293cee79d949d1edd3df619b94a28227044c7e146ad9d1239dc2498e508ccb046408d800f0cc9127e0af81611ff1075e0eb93d5093e075c2ee831106423f840eb85dd06220c847d081d70d5a022a104c2091f853dd62ee831106424f547b546ad8bba075c189829506220c84031804304b213d435681ef1fdd1ab69f8808e893f05840aa8f7483af075c7fc816103ae3e8c03180431fee3fd4a4c8fbb066e13d404786330e821ab41b6837b1ff5075ea4c8f0302be018c021808f0c6a1c9c376810f0bbe162c2c185dd0a0a075c7d78fb50bde127c74283691b85075e0af80630086023c31987410cce043c2ef85dd1efa13d46898e8505b60bf42f78fc327fa075a7bec15f00c6010c04786310ea619cc328810f04e20b6c0ca866502313db63558f178ea61afa784c5ef292d127e2f7849e9e07043c2ef85dd20163ea480985ef1a360b6c7df94751f1a079c5624ef99f3651fc77c4d339e0651fc7de4ae7811e4fcc06e4767821217740aa87671eda0ad41894ae195b62b842a98ae68cff093c12c8f9c8cd73f1ca3f8f0c8ccb0bc4102438b8c621d4c302862f0ea2186c03180430426006400e818d03363df401581f1002a0174050837906ea3c5c7d6901f1f490c1602184f503ce072a138c6330e82199c7e393c11f6a0bd4a4c8043291e079c0c7821303a2007414a829701c63d12089d02304e209540318043032a0e2c27a81cb03d63f4a087c3052046162c2c19015021e025c04c80911eea3f4c78493d51ff251fc7e1853105b6402c27d902109de34ca087c305204640540878ff904123f0c298811304e33ebc9dd8f0082270c1481182091f86018c08485dd07163f4c0f58ae304e2044c534438b8bba3fac188420980c6010c2ee93c1041e3ebc10983130622085412c818d03360a5418a8f9303ce074433586650dde1d4431b867f011e09ac0aa8fd327aa3dd2087c3052046018c021815f04b6023c31887530ca219cc08793c11f8614c416d82090416003c08a410f860a408c031815f0086096c04786310ea619cc7d7810f1f8614c416d81950415043e1828faf2046018c0af804304b6023c0878fd303d6010c109818d039613d4805410f8c621d4c302862f0ea218941828063008651fc10782131e1208540c6802700e601bc1c5810f00293d8e7b18fa09f77022c7fe4f8f8c86177418982951f923ccca0c8fba9a6f010c7da90131fae40140f5802d06ea0172039c02700e50c2604b809929763dc2182c46720323e3c7e0825502c2018c0218305011e025c04c8f711fa24f547fb82db0bde401c2ee93e9202e13bc69b430588ce40647c78fc104aa058402185dd0c661d043218667060a3fdc1898311052a3f947d593b91e010c1631b86ef0e5218d4393869d200e406412a81610b06163416d85ef06120c14a558295062a52d47e8831b1ee203a40c484b5082d52d6803901904f2157c2ae84ef202d3e3e2338f8f013202447e8947f1e0d4ee615a93d5296a52747b84fe580864ee40f58fe506423f427c7c4672032058403180430bba4f041098fab003a06340cd82591f1e023c0f386330e82199c0e8829501c60c4ca5a82971fed527e04c949e9fd70c847f54efd8132024477e54bba7aa3f42a04d40900dd52e610b810ca96f408c2068f44a957406480a85ef295518e631c808e84130b6c29882f1041152d67a084671e7952cea448fbd04aa3ff2a58c3f308c152be07780dca95b010c07980dca95716342c184210bbe177468d8d0d08ce103479e54a99192529e7a68f5ea94b3c1c7868467294714c41c8548984a65222a50c29503b54eee9dd8feaa93f07dc1bd94038086500a9a0c0f3268152760799468a93752341268fbca933526412c825b1f4552667da82571ff9525e16a8d1aa92b177c2ee8fbd1f8217bc2338e848397072c0e9473b8eaa1cec2bb549385f2290a652c5df0bba329417b82fb1a35524601e80caa91f3f1ca3a8f98a91b094c1248fcaa917010c016838100b5522612d8fc6a7e34fc40ea4ca58bbe177465282f918cd521e2f78306a7eb1c9c34e46538146057403282db052e0454a3493f50ca519de37786769f033e049ec8fb6a8eb066ca3a469f82be018c34f54858392520e0cd8242a903029431e46b38d421acaa3fc22f041d51f60a193568d3f0c0c08a869f0dde195aa3dc2e113015026a04808ea8f300e4119819b038551de318808ea8eb08b41085473854a0cb29f2c19927c93dce7c38f72a8e30b84696546d80860244a36546f81de3c72a36c06f00b651ae30f8628a8d3028c06d546785b60812a32cbed05c23382a31cc2305c23432a30c3c1091a11aaa2fc48d1d253cbe9d5801d038e163c2c193d51e5d516e1dd83dca877019410253cd85ce2ea2464c68f0af62324a2e943b2799514e17382df177134e662882e11a7150ee0e3858f0b064e9ca1d8f2fa7d60b0a464c8c927993c569d580a702a523262bd81c728a6516c79785df024204e478a80ef1191516e2bd945b0386517600e93aaa8b7177c00b8124a8b30b8469e5453a8a64f32a27d44f1771514ea1a94530362515e1718bb8a8a715ec0d693a727560074a298824a8ab0b8459454538bc2) (q (ReplayFast.packedGroup 6 0x1f402894311e8d046e03e85df0b1e160c2ee811b06220c4c18a829504e2071c9e8812527660afc093801d013a0c8410981d704d909c603e85dd062201447a5824b285a3d3a08dc11b0bbe049404e801d27a2049c0e3807d0086177418883132766084c18a82951e1e09b4032808f0c5e18cc3a887410cb2190c0be80db1e55046e08780511e9e3d2c0f580511eb2019c03e942f0411043e03e80510b1e160c2ee831106260c84a1b82be80fb01f47fb805100fa23240878fa327823ef42988fba821f014403e8f39021e05947fc410f821e01f47e580511e723d542ef8125014e3c7c07785572826186c3a8862f0496019c021808e80fb0144464807d278208240e3849f0236401c03e93c10412177c09280a7021e155c0e3805111921914a44811b0086019c047805111924f041c582710a623efa138c62f0ea2186c0218f27005203bc02c81f7204d01f6028807d2932043c08d827100a23d5a08dc10f00a2232431893c10412071c2ab849f291208242ef8125014e02740e380511192010c3288067011e18cc3a086430716046c29894b7295e3c9a08dc0431e32046c7e1438b87163d12328c0431f823cf4790901500ca03bc2068ae68c8b3f447db85311fad18c6028807d021e526431882718bbe0494053809d003a071c2ab821304e118c62c1858b0a0a01447af8f4b09ea01447a781eb0bba3d6c2f78ade8aaf025c04c8f671df90816a46949b1f6d043e02888c9040a3eec08785311fed043e0878205840a0c169e082090bbe049400e93ea84db3ccc9a08f6484130144a54420580a223242ef820520263d5c092801d04263efc2989006840b014403e94991192177c2c78583060a071c09282c3003a0274053821304e2025c048820504da14c47b893a71e0d08162c1858b0a0a3f0c1048204860b01444648f5f1e963d647a6806728ea51fc1098f491de20634048830484e3014446480430aae019404786330e82190c31885311f563cf41388f208c63010c7a28f2704e23ed22abc04302263e6c7998067052e023c9f99426893f058c7a28f3d071714c47994271852e5092136cf79274e3c32104cfc709ea3e6a102c5dd1f8e3e6c79985ef052e32c208dc40d295d0466354861a821f01442ef8f55021e3ef2089c0510bbe3d647e0810fa78a049203ec16302ce3d040e38f5a80a3043c03e809900a23cec028807d012e3dd2028c051021e177c0898fbb1fee14c455f80511f76043c03e8ff70a62177c02a8dbc8227177c087811300a3043c03e80990bbe17740288fcb1fae046c7e94051821e01f404885df0bba19ac699811927823f0c2f788e900a22b1208cc07d01223be408c866a823717bc562807d021e177c2ee80551b85046608785df0b16160c2ee85051e0613d474281190bde0dec81041198bbe36ea089c2db14c201f408785df00a221f203ec113021e09c403e808b1e02191408c8f630086177c2ee8a61158a2afc2a982010a6215349a9411980fa044c78086450116018c0218119011e058410441198bba01f4189829506220c5413881131e02191431987411f1e04641c58fa88233010c0f5876680fb043c13693c11ca2155c24f8063008609c4089826d2782526c04786310ea61afc08786650aae127c031804304e2044c13693c12936023c31887530d7e19cc328810f05b6046c08c8011001e02840938205042a086c10b85df021e0b6c2ee8d1b00c63dbca5285ef00fa3c9c01e8f988aaf09b49e0810f1ca209b49e08fbd1f8e127c031804304e2044ca4d808f0c621d4c35f810f0bbe17747848f6e84db09b4333810f0aad199e1368ff504da3ea424f94990cce09b47df4667994a09c2136c49f00c6010ca4c808f0c661d0433386310ea619cc328862f0ea2186c138826d1a260b6c7d18fbb03d613d49fd4d138b06162c2828113021e018c2ef85dd1a2a346c08d81191a26003c05081270aa608147938d37042a086c01f807d1e1909b62c1858b0a0a526424f8271021e018c02185df0bba3e047d18fbd1f7607ac27a8e8103963a140c6854d042208541364f81893e018c0219499011e09c47c08f9b07170e2c19b8faa9f03160c2c58505093e018c0219499011e18c43a986bf04e23e04652c213194a083a7c0cfc71ede13d4a4a4ca5831a085465242718226043c1388f3b9f9e3c047ce8fd70bbe162c2c184f50a0a3a0455e81e71f0214c47e8427182263f3c0898fcb02be018c0218fd704b6023c31887530d7e043c79d93c11f6e09c47b74f6383d63d8a652c0630086023c31987410cce043c0f593b503a20a546524f8d8e761c3a79dc5830b1614142ef85dd1f963e747eb8fd30cff17bc27a8e8484e33f2c1388fd68c8b526433f86448ecf084c107818d042a4d420ebd3d704a23e72089c1d70226057c3b393d5093d044e0eb93c10bba044c7c693d506260a5415a806300863efc8098255011e18cc3a086431e753e3608981d72782043c728cfbf0aaf404c7fa900b04e3177c2ee82db0bde346a089c27103ae177418982b5052a4f04087808b1ca2044c2c1858d0842155a728c27103ae177418982b52782043c03180431e66095479e808f1efa3c5c318455780c6177c2ee80a3081a394472a8557283909c60eb93c100c6010c13894b3011e18c43a986bf03ae4f047b7427183ae4f040878063008652cc04786310ea6) (ReplayFast.packedGroup 6 0x2dc0a9816909593cbe1e284708fab09cc19647b98f720b843ea4f2b8cfe1ba2793c06700c20e62790c06700ca3c3a78fc7470e353c6637387470b9d3c3e25e853885bb0a0c17e82dc9e1b0eec237400b808e1ac4a0087812752002c0e94f09802e070a783cf8d09f123260be88c900dd3c0e01d807e9e03189c3554efd83ee3be619b837b1def0db408c805c81bf011420693e1269a037a778c59b03913bae24181529dd300b41ba836d0232016a772c3cb08e13b8e056811c9dc3151c1d54edf80de23240bf4edb87963b5e23b84709dab029c768c13902393b3e25785ea9d9b132c2cb4ecb890a18ee2ce85ea83a3121c2f54177852e05dc31d81d09d8f1cd41af4ec387860fda760c23b0e813afe1dd84689d7b16fc2fe4e51a8d601c269bc03d26ad34ce190830c9a270c84153830c9963159c2f54ca58a7e17aa5b1c33306d52afe020835e9193189c32d41d5852a075215bc2b70562165a062c61901891d9e24283f88eb34d240e44015a69600523aac02106c11d4e2cc85ea8ea308f42f54749890a17aa3a0c3a701011cfe37184688e7b0e8c0404739828e17aa39ac33d0676165a395c5bf0bf11ca636484a48e4f092c0f28725812a00c411287128e3b0b04072471787760d141ee42c18b8e0aea15cc2b90b120b0238ad3ff06d919d633a93f506051c4e03093f88397011c0e547118126502a386c067293d001e02480068e0f0194a33470580ce3df237ec04928551bee030946c8de300f49aa408f82ae023a377c157295901ce03080728933014424c46ed807a070a02ec04300b90166021805880bf010c02f405b8086016a08ac0630229074602381d0822f018c08b436d80920db2037c06100dd0dae024836a86df01241b741d3808e074a0eac04703a9037e02280de81bb011406e438f80ce0e3a038c06100e1082e032820a8723019c1c846eb8e921cf236ec7490e211b563a486dc8d6f1d2435b46938e921a4a325c7490c951b2e3a487048d8b1d54362467b8eaa19ea35ec7410e29198e3a086628d4f1d4435e46a58d4e1a92346c6a70d1919f6353867c8c9f1a9c32746c98dfa1bea35fc6fd0dd51aee37e86d48d731bf436546a18dfa1aea34ec7350e391a6639a87128cff1cd436446798e6a1ae2339c7350e0d182e3ac860a8ce31d6438b466b8eb21c32333c6a10e55199635086f085e71bbc17946618dde1ca232fc7270dd91966393865e8c0b1d4c30246538ea619822bbc73f0aed182e39c857685e71a6417940158c160052302c6050029194601e935889c7166c27145ff8bba17fa2fcc5dd0bf117f62ee85fc87f316741fc44738bbe11ca238c5df08e113862cd84e089d3166c27444e58b361392273c59b09cd0ffe2ce83fe87f716741fd43f78b3a0fda1fec59d07f9175e2cc85d68bb316642ec44758bbe11d2322c5b72725190e0288ee48c6f0144771463580a23b7a319c0511db518c60288ecc8c5f0144765460180a23b1a2adc0511d81155e0288ebe8a0b014475e431b80a23ba2183c0ff02fd081e2a185ea840b4fdc339417782be011c14b946881b7124c5b1408d893e022c2ee93ce8117127c046808b00a2036c7708ed700ce4f4409c8127274e071c0288ed11d82508c75e8ebf049a01140b1802f2812014410a821b041e3b3a06dc0511dae0144770808d01b64f04102832d0116071c0288ed1282e3b047638163063605dc75f80ed00a2071c760804500ce4f4409393c682ef01447678ed10bc23dfc75e824304360b4c58b40db8116071c2c785830586023419682c6811f027c07680da811b023404585df011e049400e8f2f03b5023e087808d0116511c14a808d2782022c0e380510bba3b847638ec11d9e019c0ac804504a63bac2988ee50bde0c1c13a82791b1208542af855b0e4a1ca439587410dde1a8432186370cf2023c1038177001e036a183c53104a601440e38ec1008a3b1c0ac80670bba0c1c481808f01da024c75f8f7f1d790c1e31a87270d3a094c0288ec702b20a5418a83070bde3b9224fc0511da9023604581c70b1e160c161808c871706d499a4311808a011c798408d82121a3c0288ee11dd614c49e48ece811702349e0808a86130aac071430580a23b82138c0511d8509b60288eea841317849ed820e83af14449b6418d80a23b4208dc635011d044e0238652811b0234087c0511dad02362c1858b0a0a01442ef85dd1d9a3bac76f84990cfe3b92045c07d0116529c2bd408b80a2177c76b8ee11dd60b6c29884991a2901f67678051860a177c0468125003a084c2ef808d024a005c00e81c7021e01f402888c90116191408993a727be04340e186008227044c02888c90ce214c477b408d821e044c043808d00fa014402185dd1e963d3c0f58209041e084c10a8311062606347f9411380fa014446485df0bba046c9e0831106260c5414a82b502260c240eb93d1024a155c093809d27aa09b4298808a822701f408d85dd06260ad49e081131e02177c1048125013a4f44093807d0bba0c4c14a8311062a4f5413682550115044e08d80430bbe09c409293bd013a0e2c047806500ce044a1c5c07d0bba0c4c1528295008618cc3a08643071651bc06d438b80fa177418982a500a250e2138c07d0236177418982a500a23d4a08dc07d0b1e160c08d81d7038e155c9e1936306420afa0ebc099012e)))) (q (q (ReplayFast.packedGroup 6 0x150c2cd8481269d545e1db842095cf055c04d8ae69193024c464461587761852a8ac6c90959031606286408d471b24351551382ca103406e551187023ffaa87c1e724ad543603281950c09542e25a8186aa131204652550789c254162c883fcaa0712141e183fcaa033fd42b054ff8a7a53f626084e0a9f71d2c2e854f981e647ba388c711070953de24f85eaa9eb16942e746158c2a0f7286ac6370bd50df61bb837d21a94c2e7fa8762a5ff4c2c97e838325fd4c2e1bf930aa60b0dd41bd8379260953ce0ca81caa9e30e842f554ef8eae1d8aa76c6530d0153ae870837121b553a62a085eaa9cb539486e54e78b6a4e4aa5cd4b900f9539686b837321d14c2e1c0930aa9c716e42299392a9c3182c3a154df8d1219bc0fc54c3a8020dba9cdc4c109c54806a6190a68e231a843a6450380c61c4227fc5030b0a13fa88ed1dd01e6489288cd119240204bc88e5119826604a488c506d8b4217c2307c60f06dd40fe17c939a871f0cdc1c7502d88f217aa815d02b208240a4095903ea05740ac816812f20d940ae099812920553bde00980051ded537602b851906d24382a6dc53d09c1536625d84d2a9af09cc1974f019e0201c2a6ac545269d534e2dd82c50bad534605e83e2a62f09fc98b51bd880e46f2774c3331dd1533e92281f124fd53360f281e72169532e8e3909501e6485aa64c1eb01fa45c2a63d05d01e2411a90fd1d101e6487a98bc4bb1f5e16c49df530f81da417a8dad1b501e603e48a651b5a2c603bc8da522b81e648aa952d0c523c603bc8cd52a3a61e4a8c94d84ef25494c3e98b930d09e24c3a98bc4f309ea4c5a7dfcfbf0de553162fa87298e521d82a61c1e521711c1e3839372a9831b2425554bf88fa17aaa5ed191208e07bc8bf54bb80ae41e2a5bc5b50bad49560f581e724a952d62a284e8a6ff130428052b983d64ae23a4c3b9081e1294383c6d90de519de29f87488caf151c9bf4007800e074a315c0d10196045624383f6801f068c0ed400385b6086c31581150006003c316462b8cae195433b862b0e0e0014037462d849218b2a59c03f06c1035609f80d4a95f11ec77254ad85ce2eeaa55c14f1e523baaa53c5a5294d52a634e86e8a94f34241708c1e9393529ca548809017a2722a54c0b9017e2312a53c85912b602ec60454a58e8a1c0c26954a38b7a17e2a4fc5a30b9552761e1949b8b8e165aa4cc5bb2725525e1a583e30da61b5c339868d09ae52562b98292a91f0d2ca46c4bd09a552262e0830b0bf951fe1a3852109a54e6628d947f0ce613542b585730b9a4e64149547f8d121d2c149856f0b9951be1e284b508e63b547b35469891e51a42b8856d28db14cc38c85f0a8d3123c35f9426a8cf06d414986890d1619cc35d84d50ae20f7aa23c5a10b9550e621c851d286f0d2c7b254318bd2053c0a68037010150be1cb942d8d721c22a15c5c7082d3df625e8f7d0a65509e2478468a84b152c25f8532a847151c03d8242810b00ec04252dba5b643241ba92e4a833427c94483752515504e3658730a81702ec9d353ff836613629fec0b707bd3c1e0e78f06a7f716dc2eb53f988a6409a9fbd3290be54fce2bb93f18d760f729f5c53d0bd545668b19159025643f29f0c6730d114f6e23f844f1ea519862ae866128794f5e0d993cf897a13529e4c5290b994f0e2a281c8a777147c26a53b9871a11a29d9c43d27014df62d9937ca74f0ee421583dea71b12f4100838d0a714d8e34686d6a6b317a40a7535781ae0a6a9aac02700b14d4e77882448e9f169c3a746118c221d729a8c61705351d3e14d85cf0c2f185c3a7534d891e11aa9a0c02700b651ac03950278b72176280fc6eb0eb940660d081dc89a30e040fa84d11511405e01d8080a02b2a9c54a83471505069e0d381a90b2d404e34a86f5094d3db619b836f1eda0e42805c32704e919a60338668a00f16a42f95005864a0c323abc7570e853ff628d84d91ff74ccc2e64ff9897a135a7f7cfef059d3fde2b18ff58c261d2a7f7c5b91fdd3fce88380f721dd3fbe0c48453058e17627f5c467071d18b610d862c9fcb00f4068462d80de18b4a1d4fe1a8d601ba573c04515cd3f5e02080229fa7131c7e8c5c50b2d0816124826b040a50ea7e7c4ef06d93f2e05680ea8d7f1afc3b086e90d3a1534299856b0be13f2611d80809f8f122403d81529f873f0c7e38a3f0a3e31127e3c5290a3628da7e1cc57147a148c6214fc19f5a124c3668fbfa65217c27decbbf05da2cba7ddcbb31f6f0bb45914fb5930a0bac65c4faf897613527d6c3b9084a0f7a7d5c66b0e013ea62538fa58d921d827d1c6d10eb93e7623f85ea9f3711fc1fb4f998b76175a7c9c3cb08e50356053811c819f035400b80ce9f1f15342f94f8d8b324e4c7c0c5830bd53dfe1e283f69efb134c7bcc6cb0e353d362ef85ea86cf3d341cd435d86ba006c1b34f758b1617aa7b8d3930b0a138a7b7c48f094d3d9e23c83c507f13d96367870309a615c41ee4f638b3617aa7afc3c507f93d6e22285ce9eaf171c2104f5587860fea19dc59109c61384020833b06bd3d4e1e183f89e9f0d5427345378a9a14da7a6c6710d853d2e37a84a49e9313140114f47891e11b27a2c06300ce3c341dd938d0dcd3d063a285ce9e7b11ec2cd82069e7705ec2564f3981920ff2799c4c50986008a798c43b07be) (ReplayFast.packedGroup 6 0x3152b20c3bb29c158feb1f82ef05c21dd2b1fc77305ca1e9a3bcc2ef0ef158f605f8f44ac7710cc2e547218e42107ab1cc5dd0b7e165ab1bc7450d2a4c6aa3dc52d0a2a2b3a9ddd3bb05de51eab1ac2e5129d578e28d852117d15786af195e0ac6758cc6e2844b11d558ce2228449115158c69b385caac5f124c726562bac56527279cc48506ae3ce2b16c5df0ea558ae17382e1196958a61708cda99e70b84679562785c2331ab12c183274d588e34a8f4aac4310ec79885d0ac3f0b7c5db561d97660b7c5e5561b85c233ea664c2e1199158661708ccaac2f0b9cb0ac2e11979584e1708d1aac232ec416f8bc8ac1f0b8468a560d85ce2272b05c71b0e8e4f22b04c43b087e373ab03c52b0ac1581605e960384fe0a4ab00c0bd274557fe1738d6cabfb0b447c155fb89121d4aafcc5ad05f617caafbc5a70b9957d600f801b01a13cc624487450e9a1b3c3648f30abe712043a955f185ca255aa70c4bf0b465382ae7c6bb0e1106a60d4819b09c5567e60295cf181955462d1955128493c662d0843b1e32509a3aed59f0eb957be21d843f1b91527e287949e9b9710ec21f8dcaabdb16442c28416abd7149c2e555e985f62e7aaf3c48f274a2f9aaf2c57507bd578e17782e7135557864b182eb17a9577e17789ceabbb0bbc4ff49fb85de27eaaedc7450b99573eae78c12abb31d142e855d789825622aeac2032ba71cbc2b055d18b52153c2f855cf981e1fac6034e45897a0e6a71fce3f1c8956262db84faaacf559cac44e3f8a9e38faae6c54d0aa637729bdc0d926f539062a685531c81572e17789d2ab9302fc05e8812aafb10f4abe55c78a9a154c62554278776509aae2c3cf0b2d570e2da85f8a6f30eec786937907b9396624b8e58ab830f3c0708f56ab7f0d2c7b28744ab7b02fc05e87faa9df123ca7755bb85de268aadcc4bd0717148c1c555b78dc61bcaadac0bb274556ce00d81c8a7434e841f155b185be2ed2ad7c2e11a7556b6ad682e105ce32e2ad6cbad05be2f12ad5c4ad26ce1742ad4c2df177d390e2a58e428eaf1d5c2e755a786d213da29dc4bf0aa614eaad2c6eb0e3614e2ad1c19b09cd55ae1a5935ea95755aca55553f8d761d34a234de3aa7e378a5a1c54d168556860e084e6ab3f1d1c3b1559d8dd61c6aacdc54f200d5666177898aab2f02f405f8806ab2b1d14a2349cd85de2732ac9cf7909a9564621c843b1bad563e2d09334ab1b1d142e55561aad2558278fcf1f0a6d562e28e948eab13257c1758bd0ab0f05ec3fa558585c2342aac1cbbb05ca2582ac0c0a701a555fe21c843b084a36caabec439084a228aabdc2e10ff155e6aba957785de0b844c55575976655ce1728958aae355b4ab7c2e105de2612ab6c95305ca2eb2ab5c2ef288555a617382ef05c225faab3c2e705de269aab2c5a10b4e2e92ab1cbb505ca256aab0d4a52a1b0bac16f894aa9572ee4172895ea94b25341728ba6a93b2f04a37c2df175151a621d843d10c14eee4a782e517514e9e24194aa800709340014edf81263b7a389c0950e254d4e28494a4a60b17949a9462d812a18b2183c097060d3f062d58fc081bf059406f417784ae05da97fc0472a193d6698292fe8fd71534a3447e588fe51ba3f1c59d29391bf612a86fc8df7009c37d47e18a0e3eba3ddc0ad01c5023e022808e80e7024403947a180c6019c7ac479b85ce0b843e4471f86ce1c7c17087d68f1f097419647838f3e15143f5471f85c20bb438f85450f311c7e170878300ce0184032878f0a721c7c35c83988f1f12f43e947838f0615142a1879a8f071e0c3f0854705da1e723c1c7830f1e1eec29f82ed0f411eee3c7879b85da1e6a3c7c5410a8e1f923c1c2ed0f06151c3f18f21097a1c6c365839b0f1d1e0e3cf8f21097a1c6c365839b0f0519f605e93a6873706d49dd436787361efc33e95610f5a019c03085450a8e1edc3dd87af068e0d9c79055618f2e098c3c355598b4a172a390d42b27950e6e03380610a7e14f43dd87af0f6e3c8438f86b92ac20e6a33ec06100ca55643df85410a7a1e5c3dd87b71e421c8433e822b03661e1aaafc587272555663dd955f0e361b2c3c395590f2e15142a387b70f5e12f428f84d32ac30d1c3d6555f9e421edc2a295590f2d5576a4487c2aab31e1c033806100ca5564390871f0cfa1ae411581b30f6e150caadc3990f5d55660338065284a14dc3dc94a30f85555e381866caaab007400b81c8aaa706640ef55519e3e173aaa7c5930a0155362b28ff50ba13fbe1918fee9def0c9ca9340079dee001aaa5c2e105be212a7dacfb505be0b944ce5549869a3fe2aa3c2ef05e22c12aa2c47f07f1550e2d785a50b563ad2a9bc51d2a6d5506a9f8de10a96379aa9fc54f0a9a376aa9ec5c5098213eaa9dd53b0a1e14a4545553b9522144c6ef5539aa6e375c2948a88aa6f14ac2938ad4aa6b0d341a58a809fc3009c7f05533920e015c5745531878a11caa97c4c9004554b6622952b85c234baa87c1a104193f860488fe100b1533ea6781eb2a1d54a6056863c923b2474a948929036a24f2a94c1b10366256a48ec909123a06dc4855527830a062413a82792a4b120ca7455238a9e17cc3ae86930dba0a642b984f8aa4310ac21884371c6d52962d184bb294a1732a70d4e10b99547e2448152aa3b12d42ce859908c1546e24283fcaa33)) (q (ReplayFast.packedGroup 6 0x87633994fa84330864397870304064f3c10e9786a6674ccc2e857a78a465e927a0c5a71e815e962e59333a6664f3abbac5b301b25dd423557a3ab9e3fe239fc73f0e015e865b982ed18654fde9fb872caf3f015c0fe579d8c161c049e7579b86964fcab58c1b52d615e66084814ca8cf147ca3357698a4a015cbb493feaf2f1a8438457958366147c9e7941304315e4e2288f52ad235a4461356ad96fa0bb46234fa99f5217d2b43d68705da5ab2b43d687160d5e462129642af1f1224b6055938862404e809931a8447121cb684219897a158c10c82232b265e1abc6c0ef23b15be617396f896732ce45e94fbf8b5615347df84a6af17360c1738c4681b7123c06d5789891e124c4685787897a14d2bc2d5c72f07152c62757818366205abbfc2e71b012ce61768b38aefb193c37f577ba872574abbcc4bf0b62152cbbbc1cf09f15dd6b4d8410a95352a4299566387c2573ca464b31acc62cc2bb9c38d072d5dc62288644accb59945e6576f87725a72598cb311781598e1739662aedb0d2c5ec576b9eca1ad41c457698e121a841c456c387821234b619460aecf573c26c5765869a5a72bb1c14d029e5d8601b80d0aebf138402081c2ae935d246ca843111415d2eba58da90856229abaec4471b455d6e2208be0ac17168cb059424aeb314a4133954caeaf02c407347078e0e1292b1cc3cd2c715d56b4d931aac47588c234575384c6158aba8c3cd0b2d5d3e29482632a995d362a696d2ab3f2fbc6028c0d071a567aba5c4270882234aba4c42d088e22faba3c5d70bb616e422c5745803200740685743868a10e4ba0d38528b55cfe37386d128b55cf622c94e6ae775c64b9cc03b02a15cde1e0848d26e55cd6335872cae670d149af5731ad9e3fd4a4f572f817a4ecab96c4c109c95cae13f829aae5314f49cd57278a7a13a2b92c3bb071a10e41a29720ae47056c464572187ba0e5c33f86d2ae3f12544645369a6d2173ab8ecf2b072d5c6e05e88aeae3302040a8571787764cbab8ac54d0ac15c4e00c802106bd5c461a28de09fa3166c2608fd09e330e3478c534d87764d326cecd9d0a2a145c541570bae2255fab50c43b087e110c4534d9d9b3a14b45544b3396665c2a1acd6a1182101de244854300ee0d641d55711887a11046e64e399c721124467570f84c65b4aa91c5ad2a455c2613f85a7053135a6b848d68ae1b168c627570b95ea0ba45e25469a8d22fac61d8439182151a6b859469088a2f6ab85cbe1087e301ab84c4451a8d55fe47988af08722332a90d7092afe5bac46695211c4d5c26b86970b2e115c367118e3708663662b85c429087e36a2b84cdcd084e397ab83d1e1251e430c8cc92cb052e03bc4375705888a2132b81d461091a588ab80c4bf0a9614d2236c4a52b6e11b2b7fd6ff109a10c45ee56ff888e10b442956fdadfa30c42468c22adfb124c2478c148d7f0e3435f56fb94520ba450256f7adee215c21b8c16adf32c0c1748bd2adef11242178852adeb5bd4293852914555bd651e852d17d15bce294851718955bc662896ef8a4e2f9ab76c84308622daa8fbc0d923ed5bae224842f088a228ab74c3c32c715b9eb738437089636a2b73c8a70866234ab72c8d9071a22d2b71c18902995b861c696dca7d7166c9f556df8a9a41b25c3c2ed170d1fae1c687eaadbb1234b11931aadb75404a2356d98a7a1d4ab6bc58707ce4e4ab6ac3b707ed5b4e7fb8762ada30f0c22883f6ad9f153c28785608d7f0f0424b86bf08d15b3624b85f0ad974d240e156c98a8653f2b63c3bb2c415b162a19338ad871b9c36a937296df0bb45b7569b8daa1b9a659c5a10b4e32cab2bd69b2cad5b0629f8752acaf595c4af562f891e58bab5fc2fb27cd5af60db81b5142d5aee0db81b514415ae624b848f1cbd5ade02b8106ad6b0ba458356b38a4229c2598c2ed16615ac60db8a14ad5f125c72b56ad83662902b55d3330b955aa62d085a31c2d5a9e2e18596ad4b06c456356a388f20f14ad1c041007a0ff2106d5a304195a861768b60ad3f06dcb45565ba6d2511a7fdcffb29191c66b2d87192d295a769f8948ca91f0d2ca4793f1a7e21c22b2ac3bb1ca70ee4729492f925e5952b2ec1b7036a282ab2ad6552cb924be17382ef125d24f6177893cac6f58dc2e5569b85da25061778940ad3302f41ef55a3898a568ab4bc04106c55a562a985a90be13d0613f873b1e815a4e1a68f64ad230bb45b6568f83664cd259dd68f05ce0bb459d568f960e0ba45eb568d8176218ab45c1b1154d254e57a82f112a55a260718420ac9b59343845687836a288ab42c2f112915a0e24985f0ad030bc44ad567f8cd61d0a99ec4bb0b464cf2b3ec27f0b62182ab3dc4bf0aa6569a7a4c4e909c60d647a45679836a2842b3bc1b3145d59d6364967389261292b38c4b9035a138ab37c459272559b62dc9392acd72e141768c52acd302f43fe566785ce256ab32c2ed1669598e1748af0acc31b5c3278106ac9f593c5eb565f8a42523a9f6d3ed160d24be176892eacbb24a4174894cacb712fc2a98532acab0bacb2a565985da24d2599c2e705da2cca49ec2ed1279595e1788b00acab0bc4577565386be139ab28c03900fd593e2a98bceac9b1aec1f155959eca5652b25cc1105de2742b24c95105d62f0ab23c1b51f5d59160da8910ac870d349ae55e9abd2) (q (ReplayFast.packedGroup 6 0x3bc841469f9d7237b470f97251d19043e38e859b0a7a043c24385eb093e1a7c19093e58a7a15a234fc59b0a7a121cc1a465b8d3e123c1719802821f1c7429e810f0cb61224b9392ff80765c2a8cfc27316e3084c1204b57a8d20bb4c18469f96ae2dc45b098212e85196e29e8315024e166c2f5858b093e18bc273808b06420c8c0c68601282e1a7c0a68271290205542ad80a3233e12840c0865b27c6126408b5255841e52e28cfc5830b1a52c492a86368d3f022c9d5945d26b601ec10894b8821f1c7429e859b00721a7c24181832fca467c300849f021e04fc13881551fca00740e18273031a1564196469fa33e14f42cd869f029217ac2c6858308c23f9431b80a524ab1074a90469f8e3a14f4087848930561a06139856884df1b3c12882e124aa304c5f683451801094667e8d1b19c21c5c677410fa8f200e418a853d0abe166c2f58633093e01f42ab8035021e070c10a8273031a022c182824927ca0c8c19a8631029a505c9d5826f013a4bfc340410f8aae0c5409381990c620944a2e814d04e20c8c166810f052a1a7ac15c03901015866189832c857f039415f55a9ac320b9cad452b18786117a957c58d0bd542b695790ad06ea4ac2ba1d74316995fd61a2839caf7b094c34fc2db0d3d5d762cd8e52a97f0b9c5d9471da97e00e4bde975d0a7a070c26284e085731c7415c57bd8a7a60aca5fd75d2e4d394e2ef94be9c5f0f4cbfe4cbdaf7a394c7174cb9afea0b8465c8cb5197e32f46629725196d4d462d093512721467e39e853d3055433e867919eb09b1714c178596b0970be462f58499a4a124c685582d8052016ab75c2e314d9524e52a8a6f05ee29fa92acc1328b630c2522d82d29262912858d0b1211e495492156e7add65b9ac23cbc505c232e2c22c445199d610e60382e119e9610615f983f8162165ac1ec48927d560ee2e395c4aebb5d7439e582f850a60ba39ec03b0e790a8e1518596b07310542098596b06f0b845915835811617aac19c3cb2ff960c6bef8e36b0432dd42478b70a1636084858582f850e008a941d06b081a438285bd0b7250607dc85250b783da07bc85b582d85f60bf452b575d8a7a5d74c15c2370ad160a6c1488a108923662c14c4430876229ac13c2d1093d5d76bae9825890e14f42cd982385a253dabaec03b00f614f4b85c35f0986138a71bd70b2afe5d7471b4e7b9c1e0e3473d564fac9e2f42c10c1f103ca427ac0fc5db303b16ec16353a395d22abc56f8ac5148220ac05e85a32745606e86392bd03d64a4ac0cc487263a008c06383f8afd35fa4c0bc2df05ce289ac0ac2e114dd5fa6bf48a28b00b602453f560999be50ae1708beaa73b145451546158c2a2ba46f685191d69185630a8d9d273a516c56285171d094e7635d874d05ce30f45f69323148138e651f82e714f935c66b896091c71362e6b482e728d1361eb0d8c109ad7601467e42bba856171c2ca82ba98cb0be417d8c6498c710ec6314d699ad235546b584391af535a66b4843f0876352a6b8cded1c9610e474c46159b16361c6ab8d6d1ae218549ce5813887e3342c08c855092e214a867d0cf23d15e2617b888aa19f03bc8675749af12238424b88d2aafb55f4ba4580f91d2603624688dea16349f492a90b0b0170a2439a580985be29bac03c03f01a1332666482e705be2ef2664ccc917a931de65c82fd18ed60161708c12b00733ec68c8ced1a4a5d0c66f5619ac322f5ac00c4830ea502a605480ab0b2d5f9ebf3927d03de42c2770c4891dc15ffe092814aaffb11f423857fb850209fc63457f9814e053abfbc2e119d55fd65e58bc117922f0c5e297f3891e5d0abf8c2f9144d5fbe2d18e68ae1b17343b1970cafdb0b8469f57eb85c229b2bf4c2e114ad5f9e0f681f7213d1d763ae906cac1b583443157e5890617aa6b3cd670852359c221888eafc715349b657d7892e5b7a713ce272fae11042158db2afc321442258bdaafbf5f7c21f844310655f7e59f844b10695f7621f844b117d2d06bee8b41089620dabeec433086e20ca6b3cd470866359abedd7db087e10a46d357db9c4210cc6cb57d9884e11044294e279c4e233421a8da2afaf22bc21388dcafab2f04a3fc4bd28fd18b60c8862caf675ecc62b57d3897a14cabe8c5210a46146c5475371892e4dc2be7c2ed14655be606c91e096735be459c57cd8b8a13f2be5c54d1fee511abe4c54d0ac54dc61e093709b270d346c957b7816e5edabe3c2c70bad5f1602b9094acf306dcb3c55a78a96569aa4bc0bd292d574e38195d2af475e8ca2d57758906114c9fc8fef096d59deb3b8af4a7fb16ac36f85f088230ee42d980d92eea104408486db029a1b3c9fe4ac18a4a2b02bcec4bd036e09fcbce57c385da287a3f0d3bf0fc1364e1a58d92af830d1c29293fe9b1f0d346c757bf8d764d726c7c34b1b1d5ef61dd83c11c4d5eee24383f89caf23ac21b8e56af7310bc22488d4af6f01a40a9469f81421a7abdac44910995ece28e8beaaf63170c2cb952f898e54bab6ac3412da95ebe21b88f4af5b0d3c1fe46df8dbe1042b6fc51b0eba5b7abd5c449085e20da505c2e705da282a10cc54d04315e9e0d997a6ad1f12f4b4747578b421d5a10ec21d09a9288e52082ed14455a3e291968eaf2b1534bca46e5891e4d343729388af530eec7a042198a360862a7dc6a70c49) (ReplayFast.packedGroup 6 0x28fc0db8a20b13706c40d98c449feb3fd42b25899b132626c569850f159d6276c4e8b9b03622c42c4ec1b503662baac4dc5090a362b6ac4cc5170a4614a474e4ea9b1323aa42898e9eb133143428f8eb2b12f1494754405980560162c4ac02b00b5624e32d80cab0bf624c07f985e830319640c05893a12a03d482c41a383c2077415681a2b123007406540dd8146037231dc47f0c75623e051811682fb055c079817ca2af03cc8ab588d88c6047a8bec38306f247d212bc25704a645f202cc1f100b1622e9e88270889b101c226436d866e0db2c44c02700b5621e00b9886a9ef0b84595514ba29653dc82342058322085c1025887803e0d82c05c021003e602a4f4c54509c126964f4880b02f626920e5c85710a6124c43141a18342076a009c0ad01c900360068013039562160fa9044ab37153cacd851304ce1cca447c88f02f605d4401488f911e05c44cf5883808a011c14e41638a82090200ac29d02c6011400a588188ee11cac3fc0a501cd61f6367867cb0f709742b25879891a129ac3bc5b930eb11449c9587389825ca4a7f80410a0207640e1587181760f8a263c4c70a0154fe1dc84292a7e0f7a2f8c5a30aa617c20b1c299053a058c06e501fa03e17d2c37c5df08fa1d4ab30d66107c561b62a695d3279d504e1a385612826134ac35cf8f309f0bd4c275853a63a0fda388c6990ebd19d638885ca883b0f3c20e42d98ec61d2c30996ce832f0b640cb867528755b4e25e86730d3a614c26a520b8a9a482c196825d2da55756aea8532b0d313d427892e2a7131c0c36784d905220f82308c5ad0c224e22c33d38307b961960d181deb0c7059420294b089470cdc1b543078946056c183514b81f203cc8a5553188f254c2c30c6cf0d69617e07991c6b0bb16ac30893e6a457478c91590c4a5a34b4427a92c8a83f0a0c14c417d812e05f4a0f805aa5df153c9775441887651027facff50b99616e945840d2521616607780ed210d615e84f84f5217d61560d693349f5f1c0c1018faf30a75e1c0d681ff048161462a08680b09f097419455058a8a5414273570f8a525c3ac22c1a704253b8603d8ee0b07b17749f54f4f8a863d3aa86c2e72a1909be2a2826e9eff11e47bf54c9814a03929f7c04527dd074e0f394c8800b016400281d29f0b3e14637583b807e4d6c0665837a6b6601ac1ac70309b160c61e0811108d560967f385eaabdf00fc1af4e33abde367c2228e32a3c3466486180ef23c160862479388b00700ec01f814aa9cb3d64a7257ff81c21072989d31326120dec873438f88ce0e3abf7d82f30750256261835309c1000e04a8002ae175c2c27457bd85f22ea2a7bc0f901da4172973c443087e228a965c1831dd544ee1dd83e090cb0be44324d718312054a65cc2e11485043e1e283c9024904360869825021d09be26281bf09c5043e1d7853d04de53fc086810f0b360b4424f85eb05a2127cbf2935b300e11f4bde426f821a0b44137849f307909be08682d10a7a166c13794f69503054c0a780a71fc909be08682d12596043c23e848308c235c4bf78b81150238dca34826f05ce32e2540d2e7251e44ec86192ed25aa0e540f7838115015fbe9ad98072f7935c629e8d70af7b0624bff5711850e0492b54ccd325570b845ef41a9848a06a4a284d71a8a2185626292aa867f0f3419f426f9ae209bc3a285cf0ba25aa42d186152e223672bafd74328d15d462e39750aa87550cbf7573fa4ea43a40f392a0a84f5cfca13574385c233d2b93ca33071a28b2b76c2df15d94c3e515844514692dd6b768b74a36b46d483c930f209101f60c6807d0a095c1e5178a2b068a28b2b29c2e119dd57160d88a62a937170cae252ab8a7a594a899d12d255644cc10f9258a25b526c10b82252259526e891821b24a149560c6808b24aa18baa22c2e119754e8e1e5949aa5974f940868274a4170bd49964f1580821382128cd9d087610fc6e38517150d044e13081fc821b043c29e810d0906060c128410d821e14f42cd8113090e17ac78a859b0a7a121c2f582510a0a1a7c0c6808b00fb083c086821b00f909462cd813d857217aa089c10f0a7a166c12881130bd604f478ac27327bd04f609e84610d3e18dc0c685053062086c03e819b04211a7e9ea808a827b053c0a9945d0dd9044e128810f0a7a3c5429e85690d3e094409e8145024e0c9c1928b57062a196ca3a846102260a5490552b38b260674baf520ba4164acc8cc97bd2595044e50980e32186482c94792b323324b2c8f080ef02251a7e128810f0a7a1a7c78ac273037e511234fc2510cb63f94128865b08fa043cbff465b803a3c22128c10f0a7a166ca3c82510bd6118431b85050c5e60c410f820f00f90ae678a814e84a35c9c0a2848908fa14f4087947916ae14f4a3c974308c24e6c15c869f24c2430c9d181f504a10ae629e94792e8611840b4853d2736138c274833b0ad2164c2c284c526b60c9420b81dd0572039cb83865b095a1684a1f57438a7a0c9c2b44cf5ae86335421f8cf4ae8710ecc224e4b85da60da128c5d10e8a1b3c128860385c6180a34fce4b0d3e3a62b93c10f2e4d594e00c80212ca55c9e244847d0a7a138c27484c326b60d7c01f97fe8cb7196ca5ccc2f05c234628b4d08322d241440799152a963027c06e547984e6091a841c71d20ce03e48dc471d81da))))) (q (q (q (ReplayFast.packedGroup 6 0x1ce1eb830d045a15041228fdf07ae0c34039857d1e1615e427d8b81150d01ce139817700e60c3438a8215012217549a047158b3216741688fe51e3603f4a0d8fe68bab0f5c13985d50dfb16641688efe8bab166413985d5072a0b447ee45d58b320b447f140d3806e034a039c27300e6025c0488f610baa3bca186c27306190f5e1398237061b1664afe40738afa15e427d8fdf0b3616640398b811f2a3e5c7c584ef07ad01ce0398fdf04e60c341168a87200652f48128fb11f8a403414a83330dfa13d438a4a878b3616647d383d79bbe2a2c2918dd0861b3e547cb8f7b09e207bc54540738b3616741ae8fdf04e6150410a8393074609141168f951dea009c03986290c3e4c120bbc59904e60b440bb42bd950610ec543417787ae22ec00b8177012e02447b48eff075e050c03f417787ae029479a80a71ea2057403188bb0b3655547c1809d003a179c2ce8273057a3da40798177019e053c1178fb9061a0a547f8825527dd0af61d8818882ef3cd42bc8581057a3f640ed8f9f03ce063c0bb43d7917609cc2cc82d11e36166caaa8f8307ae3f9c748c2730b320b447ef8fed03ea207407c941b1ed10f5e1398e9108020f5c78dc59905a23c6a748c5990b3a0ec4a9043db87ae16642ce8e9107b610942178c1087b73a442cc95c907b53a462cd85991f660f6c2148e91036a2b2a7d9c59b0b321674212842f28593e9e7d384f109e640427d3cfb309de3e9ab46c2e717c557262148c3aa60b166402e81f52bf93b661bd8ed89fbf09cc2cc82d11fbd09162cd859d048a4c14b4b4fdf9fbe3fb41bd8ed2917709cc2cc88baa97b16641648feca60b008400d9304a6730ecc230401180220daa900d20124c64a4c0f390c6a40348040f781e9211d480692181f5213d272e40589cb017a25728c3d7e7303521964328866a1375724b468964a11b07a40f7909a8fe31fc4846817b02e22442846ca7502de246a3f8c821103605d43f85089a97a422482a81eb230d422699c81ed208907ce90081f321c6422490081f321c642326b7c2fb3095327e6868c9f05ee35ba84eca292cba29da0f9d20103e607d40f4909ca11307b484458d385d60b7c4c04fa39f46516ac63c019318d63461e196a6b19f0ee421483deaa9f0eec05d83dea953120c9a74469871a52a4234533983de07dc8bf52418a8e4ce288dc5890b2613ea88cd22301e6476a389c0270e25438e0f781f703ea4902855c4f321c540d688c911aa06740cc855902f042e40d2855c21b043e4232845c5892a9d40ce819908b044a42aa7a4c5431e91537ea6f8292ae1f1534b8758cd8a861382c65c5410ea562ae243983c935325344d4839b12215aaeb55948cae371484c5556bd8bbe3452b52c5451ec556862a2835b2b415a7e03f8244a8271474a095591869a5232a35d46b00e555fe423886b017e1fdaa16ce3b036a2ab2762ca35186606cc57d4b73ad7a5a945b94aa5873a50b426c49d1954a166c2ce89d114212a962cd859d2d3d27460da8b5c91f306cc57a43db8b3616747188aa5036a301a1ebc3d711f2110c225844901fa03ec2cc859d1da60b444e883db1b3127461eb88f90886112c2ce89d101722f6a4e8c59d135923e607e80fb0b3216744e888f91c6d2746ac889d091f316641ed88bb85a23b4a1edc1831d890f5eb8d83d70b3221842ce88cd017e20441ed80b72afe1664430859b11f220a40da85990b3623e443084d905ce0bb4384889b10861ae40c192cb1f8e01a41ce88bab19301040e498c780420d8a1ebc59d07ae631642892e7887e21321ebc59d07ae0b8443c43d7a5ce10fc1eb83db31925c6cc6298c6b193166c2ce88c5087e22a2c63c72b116163162d093892bb5046608c84a2b1870b9c44d58c1830612da9dfd3bf09a556462cc8443017a02ec4b14dc587463c0a6cdcdc52b22366a4e8c5990b3a304446680b913a1603e4e880bd12c55c6ec07971b318210fc221881cb1835c6cc078599147e02f4414571bb01e630429185250b325c6c5f558c1b01e166c2cc98c1088210fc47c58c1b01e166c2cc98c1188a02f447c58c1b01e110c2cd88a8b01f166c2cc859d301e630471d852d1b3563062cc859d0a4614946d1580f8b3616642ce8aa7155a148454148bf90a6200c05f88beae935d24c0788f4aeef16c4bbb58bfa526479414b92ceb17b152c2b056d384ba5b4a0e8c59d03a162ee7b2958c8eab00643aa58b98a8a138ac5bc48506aa0fdabf7d7ef0045185e17e85a70a2e507c30b8762ab2b0d142909594b16b11ec238541f839e507aad3c5112b4d4806942920121314a1694281eb03ce496a942d24b03e24a12832c04320c962ce2f0824124a953b657f8bb704023122832c04500924192124c09904920644015821703e209aca7681b8b163010c04c8249023540b62ce85df205941b6247906ca6d71694246936a8dbf16ac36f85f4b0a7121cc2958af964a2bb40da8a08b15b16847fd473f877612f41a684d3071a1cfac55d65f087e5aaac54d3db08fe113cc53c03f07ed4ee61e093b8b143153429a44a9a7664e0c25451ff8b4e4f2288bd8a123fe445ac52c54309d102ae05380ab08e5628e24383fcb14304cc88b5899812201728b3c34709a5456e22a9392a237440c8b3812b22b5445e88d8129222d47fe09791fe9d5362647548ad515ca141c56e589f95aa) (ReplayFast.packedGroup 6 0x4b623f82ef187901ae1f785e9084604b4296806b0a4212e42708ad680d704b428a852700d60e64361867f0ce21be42998539095a0bc4172825500ca05ac0b9822680d701b40358061026e0b9409884ad08da1bd424882030a6614e412a82278aba1c8c333940f0c720024a1d412d825a0e64113856d0b961d3409b9514844f04dc09884ad2b6e4cba096c6c70d8619fc3a386e30df2172c256812d0ada4cba110c479090a270c4fe89e5071a3c6c501822113e612f44dd8521068e3bfa110c9bb1e36280c23f8485138611e44f2838d0efa1dfc4f883ef0bd2108cb6e89270a5a1c14409849100ae17443a2874b0e9a1b14101866f0cf21b241cb8399070e12b41a18349012605ec11089f706de130435584e70c4e089c0374221aaa212fc29985390aaa13d4110868503f53c6e24289c308f227941c6847f13e2108c22896dd13bd3bfea179166844f12144e1847f08f227941c683ef0bd2249c0d689e513e2089c50194fd08a227dc40989df0a32015c24690ea844f27c4991852d0e8a1d2c362866f0732204c113979e98f3319463c4ef79dee141c2888a889def2a2c28e8ace9de7142c28c8ad29ddf15e42c193449ddb3bb4777907703ce486a777c1f103ca41d2776d21320e607ac9084e758a823bca3b0c5ab2d064ff47e0876101da5302727cf3309c913563818687292a1352699cd33254e49e40f390ec9a67423485481f52499344e92481ef212d2e061a684d2939f0d5ca8d4957a59e4ad416d920c917715b41ef486580ae431a3c0c547048d1c361858ebc8e0b588c252856d2c611b0600f801b01951ac635880bb017a2582358c9cf0172303a334c669138e02e46024669817602f44ab40ad815a44d48928217225d197e4ff80b918ad195672784931ce918268f08609229a03f482f460981ee03c4824449b85c221da20ac27306510c261c6971d27710ad61e198b6855b151427342a386823b82105c2fd0506036421b935083ab15e47c0419985c62eca0cac0cf2369045e04d82a281bf219445d82fb05fa21ca056c0ad255a087c92d40ad844a086c929400b9c6e4662003d10522064424885800720524434277824f0e1a43f477f816521dd001e87d910b000e440c277910c800f40a40058eef1dda001c0f781f521ee43d487e8a1303320ab415582a101be3e9c88091031dd2065477b90f2800f001c27f910d2052002c8818f69220a442408b8a1321ea02b407180de822f40a419b809d0d5e4fd4033837b1dde3bb414a820b2806025c06f90f3056a045ca934007800e43dc5c090f503aa02b488141d5a052002c18480de815b40a40158ef92209001e8868259205202b4881837b000d02b6814800b01be02b4358878103aa038a151c24f2751082e0b281671fad06560798f9682c303940718413082a0a8a08bd0ff062a521a06fc0df21de440c1bd809721e6045ca0d9109083e103445141179fbe43ec04b8f8b21e5037e04b90f31fbe43ec7f98f8b283502b68869103013a0cdc882409d86f63f3a006c15b0cd1002e884800b21ee0074006809d09d60772006c00b02c243da005c0ad21de003414b800b21fd0036881910d09ea0272005c00b21f60a54699400ba0523f7c05690ef02ca440c2068f5103d6045c005800d06dd027688180ad21de027488480df2209058600e94a0822f13cc88540ad822e43fc7bd90f7015a3c6c87e8d1321f502b60ca93c521f23dec87b80ad21e23d44881910d221213d40b08f34832b045c87f8f7b21ee02b487880b1221a440c8848475220a13d423390290132025c87d90f3064a506c883837909fe36ea08bc0ad21e2057c04e801d221a06548819109220a17bc23381170d821c1410990f8822f442488284670caa197c08b849b024e12840b9818721e5065688680ad21e2057c7bd90f7008e3d4400e821321f2065416d8609041614c4882460980c63d443044f7b9ef63f6a7a8cfe3003a076c7f1910d04b63d427f1d0f704b2443277fc1671dfe0a9c87f4309861243f27efc0992051016604c80589ea33d4487f4fdd88fe0ff27ecc22d04ed3da67ee90ff1fb23da487c4fdd84b644327ecc25522193f5e87782b521fd3ee6057983e9a6734cc87e4fb3824e04727d3c7351fad3e5e87e82ab21dd3e2e19390fc9ef70aac87e4f6983423d4615290fc9e6b0194a794f1b83d640a277fceff21e6038c05680e921e2057c7f790fe9dff05543dd90f09deb08dc39e4ef38a7e50c271bce371d2360a45d3d6a1089611144614b17888611247184a8787b60b8c1748ba6926b445c8ac48bb90ca5e2444e486590ca21c238ac0f701fa03fc8a346fd85c22c6a37dc6fb043e085c88946fba21e086c8e045d5a136233a268c4d10baa24d405e89288bab02e405d8af489a320d43f980bf10590f6e17382ed05c22c5a122d54b10e60b9c42441b9a23a42f2039c8bb0b3209cc168807282ef50ec17081b880e701cc13981770312166c2ce83b31fda0d742688fdc82ef0f6c2f384b70b3a05dc122976104e63c6c748807287b7091403981770b32167413997611e360f6c2308fe6848b3f7c039802b0b3216741398215048a0b4437e80911fda07d4c4c861d0c4e01bc09380cf1e363a4407e8fe6848b3f7c2cc859d04e6085416886fd0df6049c12280cf1e350f5e53b830d85ce28da122ceff0df6049c09981851ed1)) (q (ReplayFast.packedGroup 6 0x39542bd8c370a8e01ec0e896c718193106a57902885e70bcca1e4a3b9d721664809895f205212247f18c510af630dc5f38a3b181a3c6c1a090111882150c2f594fd0bba177c6248c551856153c24790229e373f8c628859909123c6c35a838900a23f0278dc57b186e1b3ca1c945b188230ac2a18f4c94772f9c42e901312be40a4244822308a20d041aa8c41147618dcbb48f1b0ea541d62d8941ea05315ec7f183b4a02b16742428fc0a027049ca554eb99fc63ae2808c3410696088c606500f81b23cd27fbd48905993fce2ee81d09fe3123ca62477f8a8209cc3bf94789fc7614472a4fdf80ae14941a5976a9fb70c2c1944fd78af630dc223885c9f9f153c6cc4fc1a68a39527d3ceb326b907ee28b81cf03f53e2e2d2843b26d13e06218885c9ed314fc8164f3585fa0a0cc2e4ebb83b206aa75ccf6918a12ee617e8bb89d5f0a0c9be4bfb88aa0fe2580c54703a11e3e7fb85cc8d6f02dcbcc457b947615ec62083b118a23ae462a8ebb1d5e108c35b8c53288e1d2c30985650cf22174ba78b011e6a2fec2a3878f1f013cd62118be71d2f0d1c5e8c05707111e3e35b8c530af6310475c8c551d763abc21194470e8a16746069693075a2fea2bdceb918aa1adc629885d0f1e257c2bd8f8a8f1f3ae462a83b118a21adc6298eaf08463cd42a28e9717a2166c75d94470e96184c2b2825d0906060c2f5878f065e1804321815b0ab13e0612e84810bd615ec03d93de9e6b0ec462886b718a63abc2118b012e9e28ea75dc3b118a21adc7c04e978762314435b8c531d5e108c79a46b79d5e2f9c2298c1d08aa3034211885d1d760ec46288eff1d2e1cbc367973317f61cc435b8389070e0d041a5836918825b246244ebb876231447578be71dfe114c60e8455181a108c42e8eb918aa3e9c2b286b50d9e5ccc5fd8a3b0902098c58085471d761d4a7d3c5610a9e312451d805707120d2caeb8c409d5f3abc5e88f7b29553e5e36083609f1716841d88c510b360bc45808545147617ac9e4847f08ee1d146068c2b0d9e110caa74f81adde314a7bdc48331813abe1d883151d5e5bc462985db303a4e4a757c3b118a23ae462a8f7b18a616842e6874b0c2615941d88eaf18a13dee3228eb918aa0ec46288c490b52153c7bd8c531b325264af44f7b87620b646284f699dfe2f9a7a8d87b065d3cd6bac8a3a8e2f10fc38b4f1b8a8e2c0275dc5df0c86125c6154eb99d723aea77fc52b14753ae675c8b9f2912513a75cc3b118a23ae421185ff0e56528c624949f0e864e1c42e8c1d05ea4df41418bb89d733ae45e8874fa9121cac42e8b9f183a03642ff82f51772570c5f3828318a6112c3a74eb99d723aeeae18c529d73172418a85f90e56170460e8b9f10ba0b2c75bc0e9086e5be275ac34d2c863aceae784d29d5f099c51d457b92be177c9e8857b177204446154e9780ae28ea746c519039e4a7273dc599201e17aa736c43f2b293956a2b8b009c47388c75985531d6d388e2a6854f1d5d387e75a8ebb0a963ae2707d1192175382e91791e701e6432227cc4bf0aa613e2700c54d2ba652326ccd3f70ac136566ca84332fb936566cc8437088636526ccc8a10852228a461d57d2e96366446184351c4537b624283f68df70fcc338460d80ca1832333c6670df644426ecc4c12d4d350657882e1163134f6289977896ab00fc1f9935b01a12cb629e84e2959b48748e780f3213d2b1622a85da953312ec5c04a938786105a4fbc2e7105927ce1708b2c8cdb19b40fc49cb85061cea4e1c7310dba5dda483c68d0525240e05e8b5c918f10bca7a477f838a07242a094828e67110c45445f78e6617da3bec2e114d51c8e1708a648e0b5fb462b46f998b20b846a046cb99ba1b1e1708be88d870bb45aa44ab82ae05fa248c49109562a62338c03f2bea0d8a333c0690df646fc11291d48c73007401097131e920d8a2aecbe30a732f64299c34d17b512ae80a8491068a2a22248d535202911be4e5846f017602fc42d446f918e02e4605446da8225232207c54d2f0d0e66355836a86930bdc17e8d5685b70b6c1024227829e00dc0a64221869a598a098c541205904b601b807e80d711e4242806b025a04c41138221071a3a342288e54844301ac110847f0692061c74c890702e237b4a999080869304c4110845105de308a113ce1f08a23802098c06b04420fc4242847908fe108c0988e0b1c3e383c1e0848d117a05c41138c9326e61b5437b9878844f383c45e8171180202e48b5818b058a466a098c47f08f204b411081311b860e346e788b1091a05c4ac94131825a088423c847f0846089c1a48131071a0f041cc848d1d2a103c23781111a4d103e1b486e70d6e2b3402b8519070d0e661e093b90dce1a5436a86f5081e4e7c74a434988461004474974912020f049dc969b081d089e200812d04420fbc242847908fe17a411394fd11d25d2447d83470611089e21194fd044e39ec7498347072e12f436386cb22ce1494566422782e2089c73f84bd068e2b1402b852507125e5c2694227871a1234809412d80d6088423c847f08463a5c7448eb908a2240c7368171091a12ac37a869528c2044469e406b844201ac1728d3c80d70884035812d071a089a035c22100d60bbc5f643439526148c6ec406b80d604b624282ef180101ae096806b044f11e4098c2ef1861) (q (ReplayFast.packedGroup 6 0x19966a6849c8c8f17042fc449d99ae11ae6678cdf08d6528c66c446b869a3074a1e42d785c215ea0b2d5c3283e50bc1ae94a31d521274323834d02ca37a46ee8c1d0e5636c20b2c34d02ca37049a98dba82cb0d3423583bb02ca376c6ef97650876108c1728dc71ef626ca0b2c3bb069a17b49a082d7241e05949db91ee88d750ec16f8d4905be35441c6846a8c8f36e46e98dd71baa37441c687332aa1127666d8cd719a6337466c838d069a11ae2a58f7c82cb1c2435d87010dc60eeca2d846b07c210140b28f810c8e199424e945789420ed2a27d6932bb150f63958cd085af12eca6c82d70e0150ee16f8d4e85af0b5c16a860b25ea168c2d8830b191550e666b8cdf18be33542d38c0ca85f333ca16c2e117b54cae9958cd69a8f0b7c6a34d4d85be3532a0fcccd05c22f62980ccd71b9b0b845f14da3a60e4c04233920e9b27368c6c98dd69b6737346d947e58716296220dc477084612dc20d87e519a210a46675411869e37b2a07c3252a4d500e0ec97cca7fb57ac29395009f733ee40725363a6c6580a9fbc4bf2b4d4dae23b93eaa53f10bc9b5517fa4e6439c0f3929ea2e3073c2899522a08f45fc82381e722e14fbe2ce847f269d4f9e12e8ff4a7bf0c4c19453c58a1a53627afc4791ebd4e8ebc6918ea73f416c0f29058a39b079c8e64667a06644cc07b8666a73b456c22a85872a894e3e2a281d0a6e303648dc533f8b36151499f478180f61e029aac54530011a8e351831e810f021c02d535187e6601a9a2c1f121454d0625d850709a54c9e01f9738927b24f4b408afc9d3f0f14993494392860bbc5814add95ba4d0474f85251bbd4d0628c850d1bad2b765488ad50a162b72995c2e3168d4c662a18355090a541a982c1cf0a32429a977c48707fd3b1634c977696e7073cb8449f196e63b124f0c9e113ae125c4f852cf8aba30241a28bf6a55b5bf48f38c24a54f0b8458e4ae595ca5f44a9c8dd50a5a2b4a572d2a71bd2625c57252a7aa6e54e428f8a90a50b17e4189525b85c22f72929c47f07fd493698e83fc95c75d44bf743d38a962b8a1e8c3d307a122ee241814c87a30f44011478f8d9e22ea29ac5cd0e8a080c3c782170a69492601c81c8a1eb592417390f4a4370b941708962a427112c21988daa4230fcc067520da50643aa06ec40501b9479e61e8497182d4786b578e92a3ab123c2468db4a37f14242d196aaa3774c8499595f8808b011402391d29df70bbc1768efaa33f06cc0da8b06a2db3aa4976516ba5e261a494951598d62203c05f885ea29f551c4ca82e31289388e0a5815308fa04926e6c4012dce373421888ae9c3f388c70f5147869a59345c04db3adce23746d984471cbd44d6213935f30c20e12897c50b0976459a7a7d8b70b223d3a88cd12f22325d6c603512f909a215c21c8850a233111c21e8bdaa227093c9da51118a3a5dea887c4472d6d44366b78ce0a137426c5f2852d1471442e2d185170b9944264d985171225441e4c080b910e9426e28b939ca097412c07b914e93a703d481e49bb93a610fc4dd45d5a13617544e980b9182544160678eff0195440e2c985912203038405a50ffa1fe148c2968d4ca1ff5acc53b42db81320b6a87ec09126a919a633488c1017e21527c9d0fd1f26212287ec0b901762eb2482c3c31f352336466980f017602e460848cd919a204405f88608cbf197c48250fbabc65eca87cc54f0ac143de8b69859237517de2a685f6a03308fc80c81f2a1eb0bbc4cd4f939f26261405e87f89f2702fc05c887888370f2c7c985bf1dc6106a879cd8105ce310a878c5890b02163c2ca9844a1df560c871c2e105de264a27ed3c109f9423608e8472a1030bf49f35029a0522ebc1728954a0530bbc1708986a0470b8467646778b3a19da80ac48d061119d6293867489f316a427c5013884e59d2779c5111de501ae243806aa02316acb414fe38b3a63427ebd0e32509057e03298b08007057c0014bfb88fe2fea777c4811ddd3f2e1178276950f08545434fc1890a5eb203ed3df00f93e9e048988882c709cc0b144c78b86131a7c0c0f130c531562e48c549e9b1504a3c4f2f88f23cba78dc14302593bfe1e198a8882310ac2084efd8a82467a75cc287308139562a09450958314745604e278b564dc26e1c0991df91c76078871c9b6f177c9d14c558b42550a629cd951c4d3146290947a9893369c6e184931b6d310601e938e986f032c067803f1efd03760ae80dc8cc3059c2f7866098570324063952e983b12ec28484291f4d30361a6843b31750c7618e95aa8af715eca274be7af2e4c625dcc4bb2f22141cae78b80973f124ca62485d8a8207423a7c2f71d5d15ee2bd8c3712be30747c08be71fc631443a78c5510ba314c2bd8c3712be307424985ab274921762bd8fe3076a21744af8c1d181a30ac1e08c41058a2ee45cf4c4192be30742bd8c370e9e31542d58493188216dc2ec8459298a0bd404590149883257c60e857b186e1d3c62a84931fc631449778c48981b3034a698b9e981b11ec4af8c1d0e9e31542bd8c3709263f8c628829501b22ee41db84731f962f9c77f91fc9773257c60e80d90af630dc3a78c5509262ee436f4a3b85ea4df24afc95f1fae2f9a4afcfe318a215ec61b8a3b18a65bc44af85dd0bbe315461585a12bcd257e51d8c532052404c4af8c411856) (ReplayFast.packedGroup 6 0x2e3a3f2c5e907ed0f361e697b08dc702dcc514665859a4bb214dc44f1209082e105943b05ca1b8c105c66504160a6c3f288a3089221d42249340914736e466a47e59efa4e443a1932911461f9417e8db930424aac0988c8a8fcb3df466b8cdb097a16843f248a398be228c09882e31615228e64085a118fe102e24793688537082cbaf820b287a3df414d93910e864ca417e8db930424aacc198db92102496a14dc6652c56082ca1e8f7d0b4e059414d83131ff90a6e66a8ccf27221d34364816928823dbc2498cd330663342105d62b0cca3234a1e8f7d05364434105429b8b4e060c17a82fd0faa335c6ef8cda84174e443a193870b4e1d5c7bd844f285a0a0c14d8dab041622ac451884d097a102c7a0420b8416496a6d5c8a9041636aaa16c87519a24df487dc27f17513236b1586651efa323487d910d88463dea87dcf7b07661174a1693910e8a1b3c170855d28b63b6c5ef4c8d991a335a7fec7d50e6532366678c8d0306120c9c887450d8a1b3c1d98ccd069a0e74bdb83e29efb0594a324da99892123c24b8da89bbf2c64b478a589b2f01ec244814e8ccb1994b044d6f81b2617265ac0d9092e1842332d3bb287a0594b15866505c22fb45f18be921f632d42118f7b2f6a2f8265ac2fd1bbd1996645943d196a059466b8cdd175233843328d6f084644347be807b236135be3b1874d0d921d0c36c8cdd0b4e35bc669910d078a3374c5183411b2e3ff26b7ccdd1ade443605b8d97273135be9d78cd527b633447138874996b58240b2962b196a2d1c1708bed17c62fa45c790fb05fa35bc6efcb430af535be2118f7b28d132d6645962b02ca335c6678c5f1752338433285ad05de1d8c4c08745191a359c7b282a3199912762a6849c991b108c7bd8cf48693377c4d642f785ee31d417b834919690bde88682f71ade3232a30c91305de28aa926c1a70421337ec43924c82cb518460e8cdf28c205942ee885d168d1f963f28ba8a8c31b8c66f81650bba2174399544f840256926e8c5171ba150f65c782e118bd2d365a682ed17d550ee5a38980986f02ac61b5439816a273c011542b81d247927e4c03b1f9146c62438f6707f20f249585073b0be41cc90b80f72361507e0d881b317c541cec2f907299bf570c66f53f1878a0f241d392b0a7b30c8c2fd538d9ef60ed29a9c87526830b844265327815a350298bc3a70bd54ac609281509f033e045154f7d890e3d9c1fc83ff07920f1c0928f7ca41f3cbc09251ef87fa4ac49774f3185c2351a66fc6cb0e564c0466f8f30a37f0b34a064cdf8e560b8466f8cd119b6169425e87e49e6346fc87d857b1e621d2c30998bd29462f9218ec31d0ac946fe5f5884d086e2f726ebcdd7115210dc6d54d8d886e3632800d80b06c13e060db8a0c9efb4c9c1b04f3197d655645ee4c7d98fa2962772c0132dc537a63dd96e28ccb199466f49b185de26c26f2cdbb2cd1377e4dc8429135d376e6ed82ef05e22bc26edc94f05da24c26eac45d2039374e4dc82ef17d5373638797769b83080c3874dbb817e02ec4264d4d869a227a363d8d313320bbc5e0416582ca373220dcbe505de26ca0b2c6c7083605941d898332e79106e20d8b471b821b1c6a68dba9b8337046e6cb47083537060b2847d1dca106c60e81650d8e106c1d8952108ae11f41ae8541269e4004170855c9b77307420d4db985c22f823f0c4bb0b5e1f826d7c2a701d11b1eae1841b0d8e50aa6d3c547269d1b1e20d86c71b5e369c20d81651b7658ac6dc948905c250b46e085a7171d37061708be10a36172c5a38c1d00f611ec79883b708e136ee1d68daf9b5e0ed26dcc2e128d136be0b28dad8bf2161c76b4da79b9a106a6cbc1b514b12e062b88b808837570c20d4d4785da2c62235c5470ea5106e20d846b1a8e2ea26c7c74505161cea6a3c2ed16323534177898088d7335c2358ccc8aff0d34606856b0ada4fc4269441b99be335c0b28cdd0cca351c20d857f2912317a2bfc47b199e17742d38ba90b9a0bb43a28b190e06151c17785eb130201ec2bf8cd52c4215c41cd8a588aff15fc76b441b9a8e337c3328ccf02ca3334a448cdf19ae50e462f85a71ace108c7bd841a9acf5a4cac64d4f8886513a276c1b50a1a4c5a0b2cc8b02ca13b46a68b4702ca13b43718d4d8bba4904039878127b2508a6a3d3cd196913b62768c8b983a1cca63ec2e11455307617182e115e11cce58c82ed175113b6276859902ca17749208733168f0b84b1a47338bba166492086e393020bbc5d444eda85e2b94276466599ae146c66e44edac560594276942b02ca58ac27682e117be0b9417082e302ca0eec578894f00f65894b108be089db337c66983bb17520bb41778b19130201ecb10962519a9127630996d30ac50596ae1941f02ca127433294a30dc613b46cb8dc11b1e36ec60e872b1b4d13b637184ed05c6614459f44ed87761ccc6f28ddf097a2d1c63e84ed291261446458b4d050656749c64c7d897a0e34be9871b2912322c14185b10dd52d1e25e83bb069a52342fc87010b3e1704305828319151cce28483bb168e5d942fc84290b8216fc3998dac968f0d346ed84bb0b4630749df8daf05061c3464345098a4614245454733869a12ec2d18c1d277e0a0c3958c7c8dc70b8cc288b468ccb12743328d4729460d3416f8d551aa2353c8df872b1acd)))) (q (q (ReplayFast.packedGroup 6 0x1a02642c24304811df628a820b0ef914561058a8f0416172428a92b30906291c7a04515a932082c64285151b3932263c0824700ea5c2a28ac20b0b923d042cd810d0bba60f4920847d0a2a14b48a18ad915365c9455e4c8584164aca48fc20b0a5a145448f4b4b8b0a17e2523d83d02192076a7b8bb68efb426c340c2ef22110b2615e8a470a2e3212105c2c92c5620745a582c9057a172410586810a8a3222340c81d1b42121c5a582c90b3a0af42e4820b0efa1514137925b012a4d3c34080232dea38bc1708cd519b633746668ce10fd6334a6d0c2c9277532262ce85c908fe320e2f58c71859a127a555c38d17bd2a0e2a38eca94a753cc205482797420b84638477d89825452164c2c909f7149c296877d2de9102e58182e317750b2640e82bd0b92209c2a082c906870b34a5042c98686172415e840b0592528c086852d09f61fc422f818b2dce48a227dc4c10b8613ea205d851104d0d0e413881d0262528c290852d19062b1c1a18abb0b4e111420548278a5a50e240ecf41098242045a596f5104e2a0c7a084c121022d2cb7a8827317206b415e8a530a52291c2d395011039294e26098b9035a32242d395011159209e2968527155662e40d682bd14a6169ca808826950736842948a82aa730bec7c7536180764b2a5a5d0812a722d2c17696f496974d845a55539a10214b429397c32de9541ea2d8c2c9287250ca8382f112c1362e2e48d8aa10354e47a085c929460434840852d0d8d4206840953b94520bbc4885539b0a25262995ca6905ca248287fc5c904153d0699585c92a6e2b94c288f4121fd320e15e8a4d0a5a320aa9bc5c9057a148410554d985c20bb4592532baa6e5364291932aa9b3536451555378a5a1484a9aca1905da28da7a0cf41061954ce1a99818aa4f5c44161435186a26332a91c039007a054a15ec6470579143eb79850eaa3f0bbc4fa4e4f818e03247274f498a863d22a16c353285954561aa98ccaa0f0bb44a14e5d890e150c98c98a5018e3972a80c0bd088652f25dbcaff05c62edaa7bc2ed05c22c9a6e5cdcb1c6a112446554f597fa15ec1c68c2ca9e70bb4a7b54d985da28325afc2ed16bd53061768840a97b173c3a286cf0d0e5794149508d85c22972287ca390a1e28f215ec2bd211a2a3a3f2c4e509d216443f24ddd8efa28f2547d4bd0b9254ec54785171bb952f629685270a2a2b6aa16c4c106b650b2a50c49f0c75496e00b835b24b6397604a859b09c216442c585851cb9527e98880caa93350e42968c8a80fb01f4045549594ea0b9c51a4b8397060bb4627548783e650e2a3dcbc705be2ebaa3cd445178d4c462e397fe98a326940b7817511d90af684693110b92314415e491f85de247a121d65104854c4615e908d0b920434c288c8b256714b428a8a6705ca247a92dc4e909c60d6c79951e18b264782924d85103853d2627483511e91478695984e298a30434363852d0a2a314448f51438a5a1454564508daa7a0af26efc2df05ce2ed26e8c8eb08762312646c4770bd531461758a789573005c04042bd857a1422544d1e11ce51426628850918a2374454442bd991a0ec464683af0579257e1e28479211a029c23942bd991a377ca4482bd0686614455c9143019e60cc4af5143857a17141ab8c8d1bbe6144a3d4ab9991a377cc2885c908be5b9c55c835d29ca322a55cc5c5057a51ec1abcc2b09f50af664683af191a0ec41ab8ab91bbe3234a44834330a2257c15e925a92bf0af44af8c8b0a424c4255cd14306ae377c64694890b925484c28834324b6071455c924924e64da44f8495f8b424e449b487451c9627c4381895f180e30ccaa48bf4a8733be4170940385da2822988d691091e5e8292dd3910e8a1b3c645947b24b60edcbfe514386ae17242304ef9944e0b8c50243ebad6228ca1abcc8d0762377c646985106ae0fac977947a87d70d5c2e4845f0786628ca3d43579bbe32342e483eb0a7e12141d98357069e0e8c3bf81c50992084498e931107f2117c77c9142a6230744a8f869f316513262649402a28760bc01180e128713be69e8867687d732346ef83eb30a21cf4965947a87d71d541a08ddf191a52242e284eb1e5e521cc2881c50e7a3be424383eb28f2105cb734ef99ea60fe492496e7263a4c248a192732622439c0128ef8a90f3234c4383411bbe108c1f798510e7a4ac4a3ccddf291251e41a1547b9916148449e5479a72224f4a5587450a461c0c7fc891d28830b941788a08924f29bc172892680fb023403e543b9b36008aa16c59d263a61329a0d44d0af52ae62d085a51cce148c55c52e7890e164461583f89df302440fa8ef8a55702e40b791629bbf377c87f5249868636a429685212c5e2b1a81fc2412492090a6efc2df1bbd0d0e1a1852d207d377e1738ddea4b714b4290849107ba2a9a840c2eb05ce1b1c296890aa07f148456b4ffd8b2210827a0c5230a5a5a326cdd8a707f10af62e48f411b36148c15e4f418a5a148421f8aa69d73110c9734e618b42102a72ecc4107f9377e5d48521176936d62258db49b7336e44288437180536e6214844310a536ae6d58e610892237a6d5c42f2f5d335e24b903e91e3124c7c548db91b6397421b88f091b7112421788da991b17245724c75988e2c2e1708d30920b0b8462148ab85d60bbc5e642bf9d720afa451cc7505ce) (q (ReplayFast.packedGroup 6 0x11847f4924107690bfe02b90c285e70bcc1c59759302d0bce2ae830d2a86121c093820b0b4e172c3a586130e9e224c1ed87a90f56166c10a8545269e2f5c5a197cb05fe0c0417e826905e5224e1ed82e10aba0c34aa1820b0b4e172c3a58613090e166c2a2934f2e2a332a3a7c59b14161514b8a934f14fd0e2e2ae9542861b082c186855d0716569c2d385cb0e8a1c0c449438b84160c342ae838b0b4e172c3a782e70e961a64a3d8d3d05d62574a5195b68e9f17241678a732a750e2e186855d263d0c363a7838b13525d6418649a98e9e1574879474f8e9e082c2d395e507b51d3e3a7820b0b4e172c3a586990aba0e2c3a28703279e06cc17389a91a7a43fca3f95ab17f126a62d385cb0e8a1c0c58195e517fa51fc87f474f871626a41058d790e9e2f2c6b983da9797169c1738d668e9f169c2e587450e0652341a08743270e0b9c14d8a310e9e289a539c86521fd224e449881a9353172410582cf0aba2f2c53985a70b961d1438189a92b4e224a4d4c20b0aba2f2c4d485c9059e062c1739587245929ce0c587f1245926a60c585c90b4e172c3a28703059e56eca9d84bd135229cc0b8922c979715742e482cf04160e2c6f490ff10ca082c5e58de99af25d64aa34d7985ce205a5e5c5a70b961d343648bca9ae7169c17395e5146d2f2e79d94949127224c44c8e45109529ce6bc8d731c8a2f2a2aeca730aba082c6f44eb7889e430a6f4ceb70b920b3c78e82e71bd20b9ca3d82eb10ca253a78ec5a70b961d143679569129a212ca5080cf178a02ecaa78f1d26d62f22a50c53d29413ed6ade8fb4a21f062c4a68bcb10962f040b894ba9d6f169c2e5874d0d92443c17382eb0fea0bac79d8958911f062c2e4845f1d6e223c914547b85d6242a887d569294929ce2ae85c91ed629ca87ac0e723693dae2418a469e6f03240638f3294e717242ae877d04160b3c23092ec94e30bbc48e455d8aba29c4ad882e714e11576538820b0b920b3c539855d1e6e169c2e587450e060b9c1758fb52cbe253a79bc20b0b4e172c3a28703291a0d0414d82e70316561c7b5867721e915761ed820b14e23cdc17385a70ab9359e5178d6714593cde539820b0b4e172c3a28703291a0d0453883c305360b9cc5183db016e579416f8f3728f6443c427947f1099443e3a6864d02f6443c5d4547b97c251fc5fa4f37945a51fc5154a7394e229cca864de985d61fd2539ca710416169c2e58743270e29cc173947b1e6e15762e587450e065234af295d30ab929ce2e482cf14e637a41ed4f37ab921d3c57697a7144d37a62a094a094e729c417384870416169c2e587432652172416782df07b637a4aec8baf14e6215cb5f886294e7036479b885c94e30e2c10585a70b961d1438195bb279e529417796448717082c6ef85a70b961d1438195eb291a0d0477085a7097a29c41c597d5178529c6539947f14e157aeb3293cf213b597484e81b315dd4566c3d87808d63456435888caa1eb1c0cc69947f21e957a62e184178786113c20b55e786ea431aaddd5bb179937966dd8de5129d579615196aaabc72f1c177899eabb3177442e488f911e275a7fec955129a1fd43a7894a95bb16147fe457f887615fa284c50915b90ae62f182b886a3130c1a84fc1878e3f0231cc14507e2033a28bc0190c71065e129819685b3145c16c53f78b5e4fdaae9d48d28fe5c6c1a08ee117dd37a6c3f8de8ab930b7c42455aba94656aaac3c2eb2b0e2562adbc94d12c246ec4b255ab97fa2f0c5c891bb180121ce43995a785d60b7c3fc48738ff60b944394cf199e210a4c094cf190f210dc67855a5889610cc46c530780f200fc1d552f7a60e4c341ba90eaa5eb4bdc869837525e9567601f8364ab2b1d8c24e874a91670d2c1a388b287db165c39a83ed2bdd564e21f844b119d56361a5834719c5560e0d697a4aafb03bc8fd5559981e0b8467c554b85c60bb45dd4a0b94165bea953c18309065fe49654bada54e2bd41718baca54f0bb4953554985fa2ebaaa3c89905ce217aaa1d4ad2a03589c5e954ad85be52b26efcddf19820b845e64e57af72395aa4cc54d202146ee2a691baa89f01a41ce5441846e020292dc0e730fe0f24aa24c899912496c49452b3946a10ec517525b85c6252a8a1c2ef2cb1442621d8429182d1a061778681125525ee177897aa13717247e1508182e212b27decc390876303a4d1c54d1d4122ae455966713452a26b178a889e8330cc72ec43b18113966b0f8bce9a070b841738cc28c1b34442468d028a6314c430642438a82090c0b142518b46094232ac655091e39626e8c2ed05c62ed26d0cda1127e0b945934da185e20b8c4c74909a8822424176890a9b3b242c1788a04962f2c5c6e84b2f85e22cba66cd2ef202e46c2301c6031f792c2658482e305c22baa584cb0905da2e2a64dd4d9176a0b8c57e43db87b62a1cb768aee99130bc4546c2e515d9247e1a68d648d030bb4b4242c98506513a128c5a50b4e326a105c20b151e082c84d825104161724340848705911a06340820b2136082c48f8a8e950b0d5472e491f84a2247c2e48f410efb62ac08642518416094454745158a8a3222128c51504161df4542909b04a23672542c20b0b92120c164ca470a11094610585c91e82291c23e8ccd04a2145c10582c9151a2a1425f97a8999b0b8466c46818416) (ReplayFast.packedGroup 6 0x3c768ff967f1a7937365358a69317a299a4ebc50d097a3ebc6e64301860211244eb4ec3871a554274ac3bb077227525b2c48d1f15275e21b89d690775eac41d843716c9396e90c91cb01e64262477ce5b086e23ba742d65507c1364e97195e725b135ee6bd8d929c8f40d41bd902a9c87038c6014e418eaa1cd42654df3a8b637ca6ebd14b22c241dc07791b298c703b483149ef8b92227c6eb48f398c631a244dc8f3113605ec4f749abad2a154c7d7875a9137226c47989aa9ae703cc8f54811868e36620bac1751021300e6018d7320a938fe869923101f24682708d2f51c22432c1bd92f29c230e041b990cc9a9b22846a688a89beb108c76188dc9977118471b92f8993f41e4742922498f337d47208e3e98cb327c63c82fd18ca32ea6face491c86391a32ac6551d2935ee6bd8e3b068a0d2c7084d7b868e0d2c6fa48f382e205bc6bd417591e605d444d4c8d8bbe3232742c375244d21be216886e912b314444a4e7fa8be39fa56ec5a91f9d268e2a589a2879b2b741e64e69a18e48b407991e48cab1954742848d1cd13a5632a8e949e230ee4bb24e31916e015c54b48a795ca229a706ce31068a38325a8c34706962d426f8c347069637c2762c3bb291d229e2308e3725d9229645288b1091e229a75bc1830c02071ca0a85598ab206320e3c15502ae09c40e3855a9cfb2b9418d4e5fa35655f48744deb87e660ea6f4ccb10769379ea6581e7243d378e23390e4980743dc07c915686fb53947ac837d1805373e0e7880a879b526c1e680229b67410c0f290449b53170c2104b61afbe2d84220884295970c8c0454829803e0d8a410cacb105211144104d99a46a53e486d4acb8896111c5654d79890e12241ae4d73b0b241aa6b3d4210c610a5e8358297214d355e020836091bb23746d94bc5a63a37b24d4cbc513512376b7388dc9aa74a3c07b91ce89e7354c27884f325c9354e94584ef25291a0e34190a109de42a265bccb7299a42540f59258996f4a049a2924698ef00fc1b14c5da4e64b0c0f890e6989331240f593a29893460c07791d08d0713c4855426ba59a478c14b9290800b0264125826b0d06187ca148004980f36a462491d51b9d2f16aa08bc498073d64a754bcb8a9a366246ecbcb088e10b446e4bcb91e610d472f4bc986aa0ed2561caa1071a2b0a5e2d5cd1bd52e0625e979a94ff152ca034a7385ea17fa505c137073927de1a597672ad5270e256977d020d26a66f18de6933f0c4c195499d868a44d24ccc9c30ac124be28384bb228d22d61a283692269228e799982f0fc5227e225843311a9183e7e9952f309910260b28bec8673012419c84090c1d227622284ad26ce4c8a449c57107c1224621d84ac911f2e049c448738ac212b42528565049e056c9e948678546516a418c2a31ff520ae25f85532eed206e21f8be8900f442c25f85531d8a1d2a3fecabb039e39f23bbc54520591db61708cb68ed758545e446c78a8a5d72326d109180610bc603455d897a134cb6a860a885312f49df42f386826292134c291279d05b617e8b42822f045c1798f10822f045c134816c822f045c134844b11450e2e1a080b725dd0e1e16f93cc84d309a41ed430d900210a44014301900e10bc40142f7916a10cc44f42cb900610cc3fe4269859609a443942cb822e112c3638269822e1724165826905e60bdcc6282e704d10bde2d3820b0b9a1d0c99485c90b3a0bdc173830110b215143be94a910be54e44314301841617343a2869508463fec1a092ef05363dfc770987f10a6215442793b9071a10148ef42f785ce5c1442b42f3822e112cb154269848a045c2219847022e112422585c90b4e082c2ce82690a8a352ca54877d0b9a169c3a193291aa60bdc7c78d5684d3045c22590fe84bf0bb42bd4117822e4d020b6c86705ce211a08bc11702da0b9c16f8b8a82db045c5c682e118b904a623e8a46822f045c12f8872822f082c2ae825f022e169c2e58743270e0bac17395b70e563ff208bc25f125e0e2c12f830d0416169c2e5874d0c9a172408b81290a8a169c2e587450d0e1724167953b019e05b41778bc5178202ec02b904882db26744d4894c82530b3ca9d816d05de2f0402b8eb72bc60364081810520be04a43dd906e82db266402b8eb7133e0364074905e822f062c2d385cb0e864e1c3a586130d3219e42e482cf2a7634f4887827f05de620c3bb888f1342266420080572c0e41e42b28389070e05b408b83332985097e186820b05e60c0412f8269063b0ba44fb4269aeb215148dd859b0b4e172c3a58613105652a418e882084bf0bcc12f883105da212a12fc2f30602082c186859b0a8a097c241934f113a037c5a1425f85e61db43b5881b0602049c10585a70b961d34364874b0c2622442b2825f04d212b49b4815b278d0c06179855d2a8d0bce2ae85c9059e0bcc4498a73060209ec505826725760b9c8dd85c908ba1cacb5a4a0b94160c064498a7323760c04241830d0b3615149a79759301129ce449855d2959224e1ed8301061a166c10585452952224c53985a70b961d2c309971517ad29ce449855d17a5224e2ae830d0b36151418082f30416169c2e587450d0e540444989a98b4e02f49d09603068206b42744893a95235b463b8b428f5301ec540878086030bcc186855d07b61724180474f84f21e02180c59b059e))) (q (ReplayFast.packedGroup 6 0x3234a5482990116173417a8743060a4ca4a7a838d1f1e300248dc57b03f6169c105891b08163c74a518bb6923715ec2e6874b14a6244e30186132e29201e57982e317551ade57c82e317611a0613b91be86935c5c35b9380853330b49058c3083f704dc2e4877d022e185477e85c9026e3daca34820b2e5204dc29e859b03f6394c1a485a70b961d0c9c387450d9e1b140fd857b068243dc5db97731eb22ec20fdc57b2e1a1d2c3018bb70d3220aa0ccc19915f504de0fd81370532185440386812e52558448989168d030bbc340491384e6244a403c1370532254a340c1fb026e0a6430a9561145e246c4a94299900e04dc14c81fb2e5218540ef95610b921a0413982ef12522432340c80705321a02403c29903f6289409b86152ac2246c6d842998416169cab0813703f6185414c88071036172c3a286c519123d34034891b145a5fd4515491b84e65ca4489c1df0b9224a240dc5c928d1201e1d881fa86932d2c2734299826e0a642d381fb2e5218540ef9561062a082c1a485cb0e8a1d3436286cf0d920bbc40389151236244c1a294d107c612b4252839d05da0304b914807862a082c40382ed05de24c449d8933068a460a403c27303e50d2621f843b13610a660fd81370532558409b81fb0416169c2e5874505de1b3cb94861503be14f42cd85c9191a0d241398929122a244c1a2904486930bb44988939068a24ca14cd7290416172421f82ef1366244c4da83490e56201c4dd41fb83f625ec09b81fb0532577c60742998b4e04dc0fd820b05322ff440d8be90b960d143a286cf0d620f8a14cc1fb05320bbc4b0827f0b4e082c2cd85cd0e8a250c3678545191a278c1dd873b09720ab44db8341087e0f7214cc5a705320bbc0fd894318722ff451e895d17d10a662d381fb2ac20c5410589f913da258449185cd087609fc3a5874305da250c34c9387125a27d40e7882b29c20a6450083b905ea3af44ed492d92c226fc4f6820b09820ab44db8341151907ee09b892d03f624dc4b482ef144a2e442bd82ef228e166c2a28c8d172e0eec1c6896b2c162e724b5c4c1055a25cc5c7496992f225244b5890d0d02166c2a28c8d12e20eec1c689692c1625da4b4c4c1055a25a44b9c341087e5c820fdc92d026e07ec49bd14b172507ee0fd892d05de2e647d7843b126e28920fdc92d041625cc486843b1f5e55342a281fa925b4584177892b22c2169c17082ed05de455c496518385da2a346ed51578416455a8b0d1610af6082c2d385cd0e96184c3a286cf230646cc4a8894f068a46828d9c2f105ca13a42a28aeca30745842bd820b0b4e17343a586130e8a1b3c1a091132306253c8d0d35f2e2a25543958964a307082c17882e522ae2bb28b0c1370416169c517895322af15144a3497b92f62e828a5c2ef12d9451e1788aea99c70b84671493992a60bbc1768c8d1271450e42482e50fe9259e17782e112cd44d64a482e51715444e485910f85ca289a49cd45b127143de5f7945b17e53a565d08b91173a15ec74a8b96a16328f42bd98bd14713ebe3408db1ad0a2baa5b9c2f526ad2a362e8874d0d921d2c33c87450d8a22742528389073a056c027805705de23224a3d3e7128d24de2a2820b174255340fdc25d128d04de0fd9561026e172449b913492bb15142748341041617343a286c5141622724a3c241034207ca49bc16304e60684494c2cd216107ee0fd892912570b84487492985de07ee87b8137042a558418a820b0b364c3c51a87850f0e28ac4858a250ba2169c3a686c9095a05ac0b981fb147a058c0988a331cc24a7c5208a31078616fc7d741fbaa9a444c9fe4137a1ee42a40fd813721ee44d4887853d04160bbc816893712721cac730894683f70bb409bc08321ee082c48481fb15e22bec4948aeb113a0ed4b948aff03c2073c09b912883f75a1410590f7125624242e8874b0cde09746ed83b52e520bc44ae81fb00ae1fca495d0f7215224ac6ed493f9b6224ca495d135228655844848a8d221e082c2e88743270e5ca444e816905de0cb4495893f05ea2dca546ca8d1251450e1768c88a26b43dc1da510fa1ee0bbc49d5109896a48b287ed261218607c495d50cba196376a87bc59b1df615147ce858b055a3c0c04682469df73bec6444b43acae0bbc1768329128e0bd45a150f38fe6110c4a9d14312a5206e40d8c0ea19b30e42228be8a197112c3f9d0cb05de0bb43f950cb905a0bc43fa50ab97ea11145ec50a99bb61114854893b05da2562854c2f105de2bea852cc4b185a307c5d084bf0782272c5dd4db185e20bbc57948ada42636c421b88aca0ef51ac87e50459232516c48b5035854e022a1f6c31b07d93696ac98da5088622c252cca5d14b22984815c43f28b52cbe8158b2f132d40ae17182e5128d344e68981f503d2429268ccced071a34620d5c1ab0b2d3ff61319258835706ac98e4b7590762dd214bc29721a53f4ea6790a103ca42ca652c5dd194908ae131822a926f24ec49c929f126d3b369a48ecc9f9f349467d84251a153b0e0d091d098df347c78e8d2098c300e4a2048f398ce31844798ec318dd3a5625f8e94981b29745318c0d14b53ebe2ee98449e0f0a0c7834f8b9a4633ac696857f19f13a562a5838d2ba934be1c68dc0938f29b469f851f1a5d271674a89c50782271a6e0d4251b8234f27acca7320e9) (q (ReplayFast.packedGroup 6 0x60c7bd821316aa51740a640db8b8a13f2059c517026e021405981ab0982166c2e482f7044e13a42f08329041e036c14f845f07860adc6d44227826e021411380b285ef145c09b8085016606ac2e485c50982089c27485e1041e036c14f845f1fc60a84280429f99b20324c29422789824954a16820f01b506ae24385c50982166ca068183282a0a7c152820f05ee17840d58fd1021e089a059c5170b9204dc04288f32e5213a41da85e90bc213042cd940d0306505414f8fd101665d8c0928db7104d23ce0428517026e17142cd85c911e624b423090fd287124b628b859b026e02142e288f30b924d6c093831504161184c0390171c460c8c65d90e924ea4b148a2824d03e21c92479d35b090650340c194152ec60a7cc0393ab1c4600ec7634517810a130477d8545048e3c0c15642f78b3649542f540db850a3aea042c08501b60bdc1a4c545090e227217bc0db0b9202143be820b04921742154c487281a505414f82a9054a083c44e82f709ca164472798a285ef17842cd835b09b606aa06dc211026e036c7ed82f701b6061c19742f78a2e036c10582f681b704dca4480db069122762cd8f7509c5036e09b948901b51d5e1e18f531b36527a06dc517030e0cb409b85170a7a083c042902d0106172417a889d08be44ccabc8b2f01b61d5a44ec2a70c5b0f0c7ab4517810a14f492a863a84931d2c309893b14a502161248085026e17241da94890219145697f84e8810b0214108c545048209bc10940858492082c2e48461019e021429e92c523561ac426882631211021606785c90492118410584e90a2e4b148d58085042244b4268424984921454316482788ba3dea316c137281a5054152948685ef250c5a18c888493172417b8827019e15142f0820b0b3613942c88585249a092422e91ab010644cc2684249826e0bdc41380cf049213942c2859b0bc215142c8924d113a3ccc0128083019e082c05684d12316001c8bd919119120b84177862c84930bdc27285850b36209c06785e10a8a164492680831db6092244ec1212205209e27482f7826e166c9ad82f7090650340c194152ec60a7c154980727564d8476342f7ae260bdc2a28b7085ef0bdc10585c92e260844042983b015a117426891aa85ef0bdc09b870d069324244a18b2f05b2368217bc5c91ed614f4b898b71010a60ec17b97130422092618a85c908ba092217bc1370b921c340868f031e9a172409b870d021a14f42cd83410416180ca2387450d9e24e46444249a26613448c7905122ee462404c81f1040b0924170820485970b2c2258437135d050617b844b1b1904de09b85c90282209c1a44833a6165c52413c545090e166c6414141828204dc1058833113a0d24363882712263a5417088f318d9244e2a2939a913b045c30a8efd069120ce09b859b090622741a4cb09028304dc2cd85c90282244c1a485451066121c3be934f125925762bd839d05c233a2496c95d1bb920ce4198349028215142d384e9041617343a286cf0d8a0d0452c82e1125a28b24aec20b0b4e17343a5861312b925a66e5839d12d525764ae82e10af62904987816c92bb29a4b8a8a6e927724ec17082ed29ee62f4594493b8af662f45db491bab4254ca489c1370906166c1a4889d8a8a17ac2c598b8906724ec1a4c141287107ee1a4857a8283169c09b820b03f6050444e8913106617343a1938712b920ce1768e4b089211144194913826e050448d81fb0b4e082c2e58743270e244c4aec971271d251e24382ad1e6e5412489c2ed1226294a44ec137022e050448d85c9059a503424f938f04ed1a061708d22828307ec2d381370b361a042a28141113a4f243a1938712e25f94ba1489d923605042118137022e3dec6e5414182821a042d39156828304dc08b86810a8a166c0fd89470416169c2e58743270e25c4bf287450d9e0c5448d827f024e22749a7896906820ab42c885930b0a1314a2881410292257405a8b730bf9227610585a70b961d1410a827f113a0d0415684b9098225cc39d489d8416169c2e587450d9e22744b549738416169c2e5874b0d3225dc1dd89731c9125de7458e8710563a0a4b5cdf31c11227610585a70b961d14367896b0e9a1b24362897329a20f8ca2d80c11cf236fc252889d2e3e0e724b9ce351cc238b24b8c08b05ea5c2424f9421289206324b4c2e112d125ae745945b1c9125a668b945b19f125762a284c51e6601d4a2849478d0224ee36381368d0307ec105868112760b841768e4b163a10ec489493b9236294a49bc2e11641244ea2a8f1d1226528ca7b49138b4e172c489874a8d03172409b891b0d02045a48dc1370b921df430a891b1dfa045a48dc59b026e14f4729972903f6082c48d827f05da0b84a7b8b212c822c7248dc1fb10370bb4a2a42998b923daa0fdc5a7026e082c2cd857b03f6206c243891b0a8a4d3c2e6874b0c260a645fe8c0112631534b038bd88533169c0fd81371036121c2cd8117123615149a782990af60c5409391570416169c2e6874d0d921d2c34c86790e8a1b1410a8c3918b224c426082ad219a2fa41a084a5071222741ce849500ae013c464481b83f604dc08b85a712360a64363881b0416172c3a286cf0a8a13a41a089471267541c607493198b220ac625492d8a8a13a4b898341289e514214cc5450af6082c2cd81832fca) (ReplayFast.packedGroup 6 0x1d2c3098a9f2e2a2a72491c7630e96184c3a282ef124624ecb8a892092771c0c0da8e4509b20d1c4da49238b42248cadc89f88eaf1c0c3ab491985c20bbc4c14915836a60d224dc6fd0a2e150449f8919093618ec098893b3116296c54b81111229126e2d0849b19c6110c05e82e1297a06d452d4919927e145c37e854112ba18ec098893b26560c14177838d12312576ab78d4f128f0bbcabd493f8dfa01b4477c2e105de263237ec6fd00da311c5208c010a4623bc61e8863089217443a287030af651fc5f648ef927e1bf40368c471482148c600857b10c6353c60988ef0b4a308c2278f7a91df148c477493f8dfa236646c89649277150413981630c764f046b3818c91df3fec1a38bec91b30b945df481b91de10bc22488d88dfb082c37e87630e96184c40d857b127e1d8c3a287030e96184c49d493fae2a2ff240dc5170dfa1d8c3a287030b420ec42bd881b127e2fbcb8d8bd8927f51fcac88bda927751fcb8a8be890371d8c3a282030e06058c09881ff1e1e206c5fa8bf32156398240dd47f15551f564a882e517551bf6105851700da1d8c3a5861310362fdc3ea86fd0af65c54621813110ba309c1c683048fab01b45fb87630e9619e460487d51e8228dc42c8be312730d145e847d58dfa01b43b187450d9e060c3ea8c43241615ea3eac18300da2fdc6048a3704e61f54a6b835d17c63ae415382a510b20d1402b8eed18c60f8a496d7151a55206e3b1874b0c26145c036881b1886237eb8a857a9037172413985058626141237ec06d2ac5145e30185330a2e206c17686fd057a0bb43b187450e06237c506947f1439237e17687630e8a1c0c17081b509b20d1c58c481b8a2e14cc40d9439057a1d8c3a2870327ae15ea451d12f1145206e5798a05057a1d8c3a58679105a2bc42258e968a6701b464d4517841614cc28b84eb00da326c40d8a230ec61d143a5874d0e061b1433c86c911be0bb45168a35114628aa46fc7630e9a1b243a586790e8a1b1438184eb142e283c4518a0c903701b464d881b233e237c479c2ed05c62efa46fcb1516b2169c2e68745306a0d1c5a7481b80da326c2d0881b05da5a3c2bd481b90361bf4579481b80da145c2998c9b0ec61d143a686c90e9619e4362870309d6206c87f88a3888a12941a3947f091e124c1cb8f6d0709223e0da8b0290371d8c3a2870313e213641a38b448a6714cc036888f0b920b3440d8908911f288c3b187450e0654d444782ed145e28b4ac8857a911f1c0c5078a0514221d5e1a6888e8a6701b429985c92d5a467c46f45338a2e14cc2e488a30eae01b42e4893d0366237e16692629163423c1ba925e8eaf17243ab88a3859a206ea06849f03a2159c13b47578ec601b43ab874b0cf224fc3f9881b08463a5c6ed481b8fe617241668ddb2bd22d0417f47578ec61d0c9c385c915fa2c4413f893d030657a4166883d16ce28ec195453380da1d8c3a287030eae374417693ff0a665db45f74533af8214ca3abc7630e8a4e54381881b0eae2cf421f943690372bd459f81b516a213623abc34d1cda13640da8af08a2f082ca1c806d0eae1d8c3a5869900da172416685171146206c0d99262914706d4931481b95fe206c57545178ec61d2c34c88a305da145c5bb48a3987e2e6c40dc82b0af51d5eb56919f267a2e0a30bc4450949145e5888617164914562e48b568a0b0b3419444fd859a229a1f6cdf11c190d267ca8fb103ce3b9a165c4d105e22472107c57b036a2b62059c1b7143501b603684c131720fb2036c20f00da0fb405982998bba4e3a059c3ed0a8a13a41f697130a8a1454a28406d80da083c059834907b504de2a2889c816701b42e480b3041e043410583db0d8e362c2e887450e961b3c30995432b5204dc2b08c790a9e1534a2d8e80826f0d04a5a40b3841e120c05985dd2d4a0fb2059c137041e0a64165806d04160fb44a380b32b5201b4aa1820b18aa17343a5861300da5c549a040b386b60f0c9ed844f262202ca1f6c06d07b502ce1a985c70b3602ca165c20f00da0f6c2a284e90a8a1b1c241935b300e145495842998532083a154c2df17850906b7b82ef0601089e1138437086622c2113cdb511bd08463348804841f01b4ab04085a76e549a036c13729120214211806d0b923dec09b820b0b363a4424396e71bea171c7a9835b06a6031c059d82f1e660fb2036c0b300d906ae1ad8353114501b604290a9041e06ac13b813708fe020c04284230b3614f43ab82cb1682050403685050bd506ae2e482270422043415483b50a8a09044a3859b03550aa62438085084604dc2e482a92dce37d47a9835b06a6031c92a88a2842308448658084844f02142e4822709fa15141238f0309d113f604285c9041e089e8868e36841f43cc042c1372912021206dc487002e03249584085810a036c11384870b36083c2a285eb01160c8424f42f785c20a7e176882e844f172406d810d010a0974105859b041e151427483412e264d6c113945100d2394c14f82b705ee0b8467e8d1b1a4e33bcb928ce085ef567c6008c3d18625c945f642b7a8b215ea14fd4470e8a1b1436789692f962572113c5450b36120c0c197e527565d8a107c5c901b60434042825d0416294c30197cb0353206c2bd40db9df602ce2a284e91e0606a2042c137010a1304059854501b609020d5c4871f3a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13f6266909c8893571c2bd43cf879e440220ac0db022d06a603d84891f8e10540a7419d9a06396206dc7d501b5066e2308e371fcd05b69c08c1481b712742e484cd033a05b42ce81a90a8e036c33b844881b701ec1398f4d0262508c0cd80db0391112624e819d091205b42ce81a91b4e11243a284fd06821c0ca46849d033a12240b6859d0352151c03d88a702a2042434785ea914f02dc2bd853589aa06d4a1944fd893a067477081a9893a14d40c184fd08921d1438188a7068252340d448a78b92133487f8871859a364a390c3a107460ae4bf246779cfa5f9229ac16d033a172433b84fd0e4206a227ec19d075a17fc39584fd0b7a4a1227ec16d0b3a12740ce8489194a13f441d83230b92133422f916c89fb067424e816d0b3a122465285c9059a0e2e13b832e82db05b424e819d09120e2c0ea85f8871713340ce838b0a7e13f220ac0a7300d05b6189816d07161724266841488931d8c2e885cd0b4e112220ac2cd082a229a28ac9e3188105b61c581a90a2a21c43018a530a6a260c0b68b0890e30e2c28a819d0a7e12741c584890b920b342308fe930491c86301920b14a515ae054976287170eb40ce419f859a3fb20cec49d099a26d401889b3035a55541c585dd0ad621c42ce84870ea225ec21191b1016e03240e4819f033a1c84b7b939911b525ee24385d126661d142bd870309aa136405b83411ebe4ac2438c9db0ad70e2c26689b3006212742e489d51fe608e48df438b806206b424e89bf084625ec4f38f7b10e215ac2e6874509aa0e2cc1a4871a66a16842d38871194d279e4bd89bf2e8626fc2118f7b093925ee01881ad2aca25ea4f1c0212b6526fe4da89bf0769276e4da84cd09fb172427e49bf937e1334018849d0306120ca9181c9035a26cc2e8874509aa02dc965814d047a51740e889d58b92127401884cd1366060c24182cd150208dca0649bf806206b4ab297a50af526ee3a88a80936f5204a94814c936b1334c2889b3838a00c2224c449194d259ea238743265216847c7984f2f95127624e87d58a42133487f449d8faa259c242859d093a3bec2a3934f13031a0446c4967930252ac24e84cd12ce55bc34085a713692606a5584cd130255b42d389b3136b5c6c0b249b3893a23624d8c2ed16291276a558efb0ec61d2c3ea8547093a43bc1d787d4935f0b844c9467798e219da4c1c7630e96184cb8a8b2a8a6b1d8c3a2870305da15ec25e93cf081616842a685349303259c89a47d5899a1f52438d335043a169c224c44910e125ce24989d492330d2c81547d58faa25cc48c497785c2260a3eac7d512e7082c4b982ef12e60b944b481ad12ee25ee99a84bd0af525de2d38b8a92e7082c4b481ad12ee259c2d3897292ef082c4a485a712d206b44b9c5cd0e8a1c0c26c834721fd25c6096945092d70d341f04969806255824aec947228520ee41d82ed2ded202642c82ef101124fe4f382ef186522e675c97e0915322e44628345115122ce4598d4c92770fe46cd8f9707ed0666725819892530d545e248efa7aa503a390c59d2dd10f1e1e394108cc3096c330424384e6090a334c31518a114ce2d58b9e8937049c7c942b7824e19a20abc479186e3d9a075c3c30e4100c615b9489056e528c15b85dd00da082c477849b127600c44949005127e0c842998fed02ae1cac075493f890e074411d8045808a053a075c251041617343a2874b01d6184c7a84157ac4a08ecbf240eb9f1634e417090a4808b3ca40a94031856e24ec24d820b11de1cac71780eb1252528c8028321042a049c0f08045245a3fb4931929325e24794729825902ae08c411d92b5227a01940188093281124a615b94a3056e082c2e485330e56078412889290b9a1d2c3098dcd05c242c249dc5ff056d14ce15b948930a2126e15b94a3056e14cc49d849b287124ee10594390e5609442bd8b09176e1734b47874315da4e1c7ac48ef856e522437e893f12ce23bc49f81b50b4e24ea49fd1350b4e0adc03688ef0b9a1d143ea857b0e0651fc0b2493b8b9a1d14496c703279e52aa477c06d114723bcab146fd8ade444a37cc2e5121515be177892a8a2f04445dd449b836a4cf4a7b428184fe0a0452142b784161bf4036849b0a2e2c2cc0a81b505c20adc69384bd043a1124445451789361bf4c0a856f0dfa145c24d81b507620b8415b86f9111612f49cc821d016e4f6c21b8d0c8adf126c37e98151146145c24d86fd2ca606d41708cfd069a1d5c26c87450e161734346856f05262a9405b80692595228e24d86fd0d030bbc17089968a2f126c37e806d1615126e37e806d0ec61d14381849b0a2e24fc4968681114624ec3b1874b0c261d14381895d2e2a50d417081b509b213541a080b725de3d7c2118e611a29228e45186818ec61d14381868105c2298c7228d20925b51c43b1874b0c260b8449648a3afee1d8c3a686c90e9619e43a286c50e06228c1708cdc927f145c24d87630e8a1c0c37e806d03060b844b48971036a25ac49f497194d2482c535496b8e064f3c26c834719b525a6696920b1a55145ec28851692bb1d8c3a285a10eae0b8460695b919ed248e1708ce48937126c37e806d11de1d8c3a686c90e9619e43a286c50e060bbc17095791306228c4c0449b8ec61d1438186fd00da126c4778923127724ec49fc2e1036a4f3c674493b8ec6) (ReplayFast.packedGroup 6 0x13bc1da839325164a3494a8071066e18a4a00809d252513be84f929309de0dec94544efa52a4a4c2af8331224e427c048804300c2035490e8f9f09fe13cc545918711de4a1c330929086d7118424391ee86630dac1d380d5243a0cc40a38cdc86d70dac06a921d0662050c8c081471f3e3e8484f802925160ed4658928d252a4a4c93e84ef1b850dae06a921d0662050c8c084b5251e03f484f433181aa487484f8187096a4a3c6a980fd230200dca3e42b1814a4d4206ad09f01aa05a407f928f25160ac407c9181159a029404b8f9f1f4232ec07285c70802104cc1c8331224e00dc7999351251250640168b630d66188c02e851524010cc69029291012e04ac01380a526a20b06160928881ab05a407f928f01f2460456680a5012e03548938fb30026100494580a5004e4a349a883352512128c1ca8f00856305a407f928f01f2460456680a50562449c1989205276e3b8cc1980128663025c095810906610cd6052935128310cc666d9205004e4a44160c33525190ac60b480ff251e4a440ad80f92302025c02180370b26162456680a51f3e3e8465d8fb905620b04200928701aa0344198928b240a0fcc031941906d650049d4825b252933767cf8fa10bd5336e9a8928899a3427c666d28b06f64a4a65dd21d213e2b3407c93cb2301329e7928f230bd532962cd96c49913151c7294c838bde49da638c5bb2cdd318e2db85c308b9207e48b8a2f0172207a44ac52b0a262692334c66911290b06c1782c098a31c7434fc58b0a8a13841d1807c845b071c30042098912151444e8351155608247e380a71b2d0826244859b0a8a0824a11869f0bd5082603d84890a8a08b42cd82090bd52b465688d34989b05c4254489389ae1aec4494c499f466082569c18309063d34a91877e95a30b8462646f3958e2acc6248ad3158e2acc62886f3265252645684c51958e59cc5594c498862208a506c5ab0a9a5b32273c59b09ce17842cb49bbaaaa548c4dd8a0d039126ee4dd81c4935b1b3c89d48a19142253c6dd8bda914337944d680b91141074e0e98cb68e53124c3949010866b0cd41ca8feb29f601c2620c29501b203a48fa44258856109442b4469878211a261fc0193121002e230800a95ab2b54c4f4c37aa46070a56acad531365aec5824b7b84164cb256acad531362dea606c31301152fbeb14857a97cf166c2ee96c497c713042db8a130a012f760d6803097a30bf483a439b8ae60e6a5e3c20b2b1d2cd65ee82e119a12bce105974c94ef2bcc6c08a7704c62cd25e2c4352f892efe0868efa976f5ef45e04b9f838206fc0114b91858e16ec1684b8b85e220b240cc81905c2205a0f6cb8b172243840f690a0972307dc0f5929c97174b0485981ef24fd26966668be48cd3269433481711ae92d765ae968b18112dc6266953706af10542e283569037010401d945086af2e2c2a0835716e2121c2ce881b0ba21d143818b9106824abc1fe4b9189b252340d6857b00620b9c0da8a7a903757642a084870b3a108cbdd92ef1ea616341a097e51b5662b440d4b8b96e213340e2803107b52e0e61598a296e30c6c29f81d0967b27b47c04a89a1824314233906e83cb07945448e66965f2dc41b9838120fd274e217963692fb0bbc4be4761884a124c1dc87608e3b166c59e471598e60b845d1463f84161732054c0a91fc914be1bd852e802318fc354840d0022544a0f2ca891cfd074e59781d30e2a07947e9840720b51c56849840720b1074ea6781f103d646f207bc0fd03a603dc8a440fba2d21c544e9871d01f6415a4e9c71513a64102597cb2f080e47048e6905c948b2914a494b7781ce5d5c00b801f0ecd2dce8c490af01de475a5b8d23306f641f25accdcf0fed2d5e867904b01fa03c48304b51a1122d2c5a880f101fa41740f6905a96a3312485181ed21692d2e72f80f101fa41aa414c01710512b6e56d852b1de6149474e4adb9de63bdc56d4b45a52e43440f792fa9687557c1fd4b3f823a11d259ec54326612cbe7e992568bb316ec2ec4b21a27240dc1ba9136915f35544dc88af25562faa458c8b124b92c761aa98a4962b11f423942bf8b0e0afa588c2bd26592bfe35885d50a9e11ba57ec56d30cd2bee2d2963a95e72bcc130938a95e728641328ad295c760bc0118ae327a20f3a4b9c48f12e52aae137802303823d2254fc48f270a4e0254ec5df08f611aa51dc49314752a362cc8a8c88d312342344a8d8bba49021e7c287079d29ae28890f894b31714c394a3b8b565a54388967a94574ddc9c04a23878a177c2ce96a32d95229e28888a6843f087c9544a1d891e287250fc493143b12947d295d083af153c0eb4a1789c2138c0208ae2941b5174bb14a018a9e3a9a4fac35d24d927ce46e9274937f26fc2bd49ed836a06cc57848f9836a23e2151c2a31c01251613382611605223e4a2888f143d25160d981b714790fae1f596b103662be2421c3ab0769205606381528fab1f5440a81b5105916564a280b910850afe2c88595057d279e1a58bee93b71104a6849d58a1626fa236c54d0be61474236497b868e2f9c89747678ece0d841fd4427884e25ea4dfc3b9084e523a4cad21b177a0bbc4ca49b593062c141718bbc93070bb44f948a7914e62f24bdc3b90b5e4fca453d73527ed069e0d3969e8fab06dcbc0468f892e60c233bc437178d)) (q (ReplayFast.packedGroup 6 0x2ec05c8b9282ab5e3cb6c835c82230b3406640eb830a04440af8c2d02aa166caa590ef16062f9c2a294f5295230e47de80eb0e8a1a5498d872b183d06162058c5904161d8c3a286cf02aa0444607815f17d210fc499834517fa0824877415f82aa166c0af8c392a9632342a28b0282ff0d1450584ac82bf0444607815514a615142cd90ef08fa4d3c62c88f13066307a0aec47b0a86177c7b141559886426c3658111181e10fc2e887450e06597c2bd411985f22eea088c11102320ed209fc57b0257082c7fd411982322fa4225885e823304647978c2c823304440958c590b420464621813f057a550c01895830af504fe06d954282330444036812b18b24e443a5866f21de04fc5e98b39037e046460f829b089e137448d413f822201b43de87bf0816082c0c1847f062a06b410a96a5147a01440fc81fd0c0208b4125809b0d0904ae088812b12c21cac60f83c1027e1b9c3a3820b0ba104fe5fe857b0a2e4cba095d5430256310c096d48901b504ae23f954303063fcc3958c1f078217740888bfd2d4a15ec10585d10e8a1a54997810928610446877812b02223162095d0ef0b3a1774920840a82331d0c9948cd71775044610587630e8a1c0c2d0857b0222310c9e78831111d04461048a5281d7174499082bd174103762a696da81ab073c069c1e1001903360e7800c8187522412240ab8bae176c2c285b92a2a1162054c2f91091028641682e3109102768bc918503ce414a01cc03915c1026686481eb257d0246c2b90c881130784925401180224152043d0d31ae648c2038c7bb2eae11ca02fca3103662bda02dc83d10b206c441140598902120c4b440498b46082c12485cc8073153c2a68ad8806725dc4a840118b321374054400da13e33340089181005200cc0938059251a4a2c19b8049001a487403380711f3e3e8406a84a30732449c35986190276188c902805f305a028404c8605018649f40d78739248600e476040338066003490e805b096a12cc9488087251a00448c0807101d21eec7a98edb240a119c1084087801a487402d84b500663e7c7d08087001a487402d81852912004425a85d909664604af68f530576171c2ea88cd05ea0ec4588850115fd016e006818724390166006921d00b2061c02d8059080200cc7cf8fa101d2021e15f80112a8a4a3c006921d230201c40c280e900264e5c9029881119a0c34bed811119e1016e02c800d2a16487202cc401001a4874019805b01ca004c05880e9096a003490e80590311016e9478401006600447cf8fa101d20afc2ec97bb18a50166a448b1509dd00ce8e7928b251a00448c08071213e00a402c8cd10066128a02cd85b239d00ce35786b32696188c04394b0801b01640069289251a4a440ad806700e200cc84f80430b124ea202cd09f001a4a24945807101123ba42799292801b334402c909f251a4a440ad8011230201c40218029012e016c30d86210d521a9c006865902fe4a54945833709460db42468555072101660089181024e04cc6e291268067025c84f4011a51602ac9448059251e03ac250807106e200cc1ea8091239e1134370801125210246075803301560a6ca64403380660244893809d01a6473a04ec059251e02ac9448371080e2cd402c80d7083d024604e80eb015601a41d9848100b24a3c944837100e2427c1d580910a863ba40b284eb0661027602c928f006601c4096809c81570164947803300e24a2c6e2809da24e4a3484f809d0231016602c92890066371489383f3007e03ac94884b5243a12bc0389581019a4814055928d0256119c402405981d612d490e9291213e025c945807106ea00b402d861b0d5200445b191cf08025322019c059251200cc8938143243a04fc902815501d6049c2508071213e025c1ca817e80b300cc8938143243a04fc9028155006e049c075909f251612840388f9f1f42025c0bf865d0cb2187c06e9243312a01641bc927d251e3b0476740dd8e7a3bd4119927d02be49ea019c0dd243a427c0488033251203ac09384a100e23e7c7d0815d251e0fcc76792910742056c1ae817f2516133426f865d2526082c90086bd09e614ba0aec12700e24a2c1bc8fa70c424a4432c830681bb427c09380eb0272481406e91cf2992100403884b5251e4a3408c928a81bb01c40ae84b525224a3c06e864127c6623c233928c806700cc048909e806703ac019928f066a473c09384a100e2427c25a921d09560e562c4865c866b00cc94780eb024e12840389291213e12d490e815b02fe197430f83351f4d00ce093928b06e200cc1ca928c806700cc038909f1f4e024472840d3814a034a075c0eb2e8e100a330ce750ea5162630f948b2525100e20180eb08c1100e94780eb1c6e409c94780eb11850cc64d4929481d701c4198928925223cbc07594190806301cae1845e88071cac45240eba5224a2c9478371080603ac59a4515adca2342277c0712e924a42198c3f32526176c27f84f304162b42160c22520ed04661bc80d481fb0e8476540d582323e9a04ec403252101c606a921d213e01c49478d5301fa4604a6493cb0b8e02740c49397152638da04ec0d5243a01c484f8d53251e03f48c094c92796171c05291051526049c7689291240a0cc489380270122601c160407181aa487425a818701aa487425a8331224e427c0138091024e) (q (ReplayFast.packedGroup 6 0x349466a8a630a5a1ae42e895790e96184c24386af1a4a188c66a8a630a5a166c0cc8a4729aa348c3a48d268d5f1b84311853d0d5e1acc38846e18c46348ca5f8cbf0dc24e5c5d98a6310fe0ab43228d1e8dc352fc65f887f19aa298c02b84511a021b8468f871106d20b1485f46e18c461304a8a83b48d731ae4692842319aa21fc21a966d1a011ae666a844b10fd188e43f8bb30c461ae46928cd50896347437085211766298c0da94891a4e1684bd28d208d731d1c5d98d1d19aa1af4691887f1f6e2ecc35c8bb30a3a16643de87090d761efc2428da71a42349c3eac2a32af11efec21834b13b51ef69e78d208e8f298c5d987471a4e335468e8ce7068e14940da983505ce06643978cbf0e9261446914749ae2a34823a3cbb30e8e52243114747aaf2335468e8ce7068e2ecc6348a630a4a06d426c81990e161a34b01887f017a610caec83b48e5321fc156cc6909d60ab46378d24855b0ab463481cf0b6213acbfd8d0101b20a74348987d0e22610a156cc6905da2c8c28981cf0b625fec66a805730ee610c05e844129be06b41568729097e3482156c2ed164615141a08345055a339c9b795788e53534435d95770aee1b1c1dd8d0e8e23347c634987719aa34041b48a6303c23a32370cbb301b6188a35ecbb30c4661440cc46b9836a298a359cbe327351abe5d994d30c451aa668f887f14c63404a6e8cd48d4f16e42eb86a7058a1902353ccd514c621fc02b81ad18d21a9c68f955326091a9e634887f2cda108cc21853d29fa0d045d9865d817a4d8ca684659ab322eca320cbb30c470b9c65f4621af0a158a30fcee7006b40341ba9002805f00bc01a90388c373ed44a6460583063bea2ffd239246a0dd484345d9aeaa5cda2c4c517100514be17680a08a2f0bbc050429f853e0282255c2e1014110ce47588d52ce623ea18ecbdd279d08a694285fe83af0bdc05041cba7b24d0a050c17f10b20284088417f8a2e02a2088c24502fe02a4a51885b291204420bfd5c3015305fc42f80a909562182054c1cb0b7261d405441cb90c6214c054817f10be08a442c81d72bae215c0e5885a845315ec0bf885f102e147c43188530b5602a4bf18f2f3021072eb7f8a1e81532134054885910c621440e5884f069a05fc42f851d1c0215ea054c1cb02fe0ed421982290152575c42d40a98396213c0bf885f109a218c0548add063a1fcc17a884b094709dca0a443382fe217c426852b102d08a6430884d02fe10cc42f41cb90c608a425188611b7212cc42c845d0a86166c0e5848121a9128e114885310a22134bec84a310b20d2c29797bf0e1114be0bf885f109a128c42c88512b1615ea251c22910c6072c429884d2bae216c1b4817f10be14442a184811cf508a611484a329c64462251c22910a2218c0bf885f0142216442684a310ae120422988170af618dcbca846b1059128e0bf885f10c6444415ac54d0af502868a18209014108a643084b310b205fc42f82b5102e128c8a1417f845214bc1d8817e8a5f14bc8a14229875e08a4427452f90c204342598858845316241c9884d10c614bc42c85d904520434c3b8853109214cc17c82fd0c0a212a2ecc5d92dfd08a642683930a5e2164114886130ee214caeb872910b6154c2bd42298b4250fc3fa8b8b094a123c114417f90a215ec42b85992b86218c0e5884d075e213c0bf97250a7a215472991428c33123cba04605a9a6211a114c13110a905fe42c884d109e08a4297817f10b5176642684230bb259b443045d9888a16261d888568397214442984250bda072c42b884d08b2404c3a68589272221822c4c6450e92216a297c84f09662184266822910b6142c4bd987710a508a62f68859109e12cc430864508461624428977108aa214c0e58857109a0d1c252852f0dea0bd438186c50af60e7480a8ff910aa08a40458479319620b22c4c85909662184322884f0b12114c429884d102e14944df458990b221348a188570b125fcc42a4589896621842ef847d319602820bfc859109a21441a6912f0e121ae435d86c90b12215c88c817f28b61fd4c1988548b1321642598861109a44bc380938708a6205cae4884b272e211c5e888488aab157c1da41d788aa538c0eb864510b5075e42985ab109a075cc0883c51dad14be21184510a66214a28bc4b32b862182259c245082a15ec25e84b310be52244318bc7035a0ebc01844b3882a12cc27cc57b09e7082c41944ef81b60912259d48910c5044642384eb10c2036c42c806d2aa6044440b40a98b3214442d490f903ae2b7439787370e061b14364912f10b21514054884b09663234c0884531ef6450a259c54510ae123c42a86c7205a1fd4428911902fd12ae42684338a4e12ac3a5861308661582255c52715f6214c395876310c510ce293857b0a965c5442d94a310c50ad64268423086622e415a88528947082441682632a9a149c426444d878a0cea213d5af0af5101e2a9882b0e2257e2201c8a108de0da445f43c7807a624a1ccc27f084d0e5678a84e2872307a48184371a24a44a40f3903a86db3d7425543379a3234ea19ad20d22fa0de4202930c866313cc8b5430d95a22adc1b48a90860f166c6ec42bfad2a1c4427c42bbb13a289450381b714990926b438ad716fa06c4623423395aa3e0a02dc7d500b508461e3943a83fb10c42498fbe830b) (ReplayFast.packedGroup 6 0x8546ca96e708fe04ac25e8415052a0d4c211820b048216843b1854d2e9a5b7c3a2874316f61c0c101855d02ce0c5c0cb98a08483518c21b85a5096623a42e693350782363a0a0c1410256090410c822684830d4c095814104822bdc21b88392fae21120a0c14104830bb45a04141899a05fc2258164825712f46ca8423041604ac46d8141090e2dc412095d91b5631543b18bc70e8a1d0c381855d05165bda120c12b10750506120812b897a17246ca8423041611fc09594a70b9a4cd43a287430e061574145864c825710543238141025616841134141876620041a3814086a7365440184230b923d9c7bf83412a62029c46e88011b5a112c11385a10256227c3a48353173e14bc5a04803ab4a20069a9843716691fe61d888ac8feb12344f2472d89625a920f5cbeb017226e207bc1eb01ee1cb4078939e8e7f476407790b483d7411c6d981f103d645ba396c0f7298d1c660f98c0310311c1e06c90628a2f46dc83e80ef22c913ce1ae8819092206e214fc4310e0d088e2bd820b279d075e122895d053e22140eb9851110d075e14f81d711021c64008872d1116145c151822283af1c6400881d709e6221c396888b12ba088c44244f383ae21dc38c80110e5a13ca0ebc1d704120a7a38cc2450186145c39f842308aa114c43c935310f60ee4050895d05da20bc442948f11020ec4104888710ee0d1438c473f9ef62572396d5c3018513ce44584f311091c669ae86cd0e324ca42ee85df1116283443e44f389e6257228bc0c30a2e220443a88190a32575c4414517903214949a944efa79e0ecc5ee41d78a2e1fe2061c8851112030c0eb888a81871cac05085dd01862204277871985da251c388882e89df222400880c3110221ec05088c709de21e417787f90e8a1b3c5f388772e664d4a277c0c3110202842ee82ed128e4e3c41740c39112030c27744f38e3213cc43e471983ae2224247838d0e32220c32294ff08460d04a13887930ee405443d44f38a7a075cc378888844721dc11187eb10fa13cc44086c7053d13ce28f88188447075c44480a109e6221c2a697150fd61cbc396887d0e064ca414f90110d8e21ec44084bd09a61d5c1a0822310f113ce0eb8889014213cc440853d0e7e21d4c3b88792fe61fd239fc0a109e61cfc44047f5b0de21f239fc87b03ae22249a98a3b11061acc52c9851048913ce0eb888905da20bc2a0986f10fa123c39f8879204221720ebc7f50e06168410584f3279e06b40eb895d106200c412244f3900225742e484f30bda0432400c0a105c22202279c0a109e60b8444347f58b42082caed47bf8f7e12049a9851d0a8e1fce18d87528fab0b1424f47bf85c220ba3dec2ef10011d267a7806c8e8f099c5794729903e02ec05e890a8e23120cb5246e1904231f236dc5a50b9659d43a646bd945228dc51c82c50a160da46208a248bff2cbc2ff43c7963a4c64c2883c68d53169cb9546a781763132017c5a513a500a6014802e8c9b03ac62b46419d6e5032223c4471271188e2898998800b07ac00245b1857a1d8a212c30903c70b840084163aaa6078c0b1430983325874184985118710c262bd961d0612522461e854d084a30cc25e85b10c822fd22d8d61d03320c24a448c3d084a30cc31187d4884b157c3538198861328d41848c3b04162e648ff87450e961b3c3098be10c9a610c2128bf52e2a0d1461e872b0b6110960cc84250d5230ca326c425186606641848c3b173247fc3a5861304161514b8a8c3d1fe655e22d8d843182e19349ae43098aaa0c24c218199153a30941dd8425186628d42a28b990d7a53f42708c350972152c2d885130db51af60cc84250d7a30ca36dcf0700211af634f846d873e11aa184c199084a30cc2a2830917ea1a7c7654309833210946198545205a30941c6846d068261dc184446d833210946198545173253f461a8dc114690c260cc8545205a309460b83092b86479a212cb990abe587406d8c3b0b3211b460b85b30c4610941da8199090a369c61e801105fa2f2a212c623182e1af45fa8c173086066454e8c250142109437086db1c4e30f454695748dc3610c0cc86cf0d72502c4ac46bdb08612f42128eb488db587406d8c3b1732157c1da8be10a3a16640cc8a9d184a1af42428da72da230f4008834105fa16b423646bd97c2610c88c8ec48d731b3c43346b397c65ca2357c5b726fd1aa610495748d4f0044ab9865984120ed2320d41317c1188e28f8a348c2b166ca6a43d38ba2322cadf8bac86d7300c1538e3e86a30dac0c5403995c200e41e942ad86a22aaa044c51f036a13649f0829280231abcc21862319aa00446928cf50d7a348c29385d10e8a1b3c5d982ef131606641048ce7068a276c43f40118c82188c00886150d5e3354a698c692bae298c68f8519039e022435386a880233eec6918a630cb21abcc21862319aa151415685b7273653f45d9887f00ae02f418d8010855b52fc65f8bb31a3e348c531862310fe534c15646598cb2335230accd50c2a348c35c86598a56298a30acbb30cb206b435986230a7a1abc104861509d25c2c01d8e548d732ecc0d686231a461ae468f84c114c606c4c5c8b228d732ecc32c8a630d5e610c311859b19aa06c459185450412339c1a282e7197e394c68786b91a4e43e414889ad0e5d1ae6a4487288d67571459146af8d5e)))) (q (q (ReplayFast.packedGroup 6 0x4e5cc3f91c7024e009c18a9095005a05f490b8323064e050c09c9265196e496489192030342000c928402b81b2379c833402781e22064015805d103203c4200939701660644013987f00a604041778a2502fe47da029c6371505009e04b805d1ece064410a80b3004e176c40c80f1062a1bcc06c80fb22a60c8c19380b923d247643c287871466093463e906700a6064c08593b4832703648d796c306123a7c5fd4191804e2422080c02712be0172059c0271256242a02ec819004e1ca406780f108024e5c02e80b3144a036407491528167009c2b7409781e210049cb80e880bb206401380f108560d4c48b4027903203c4013802b886a31f2013c81901e210049cb852f004e1914015848701d231f431b938f27d6377466c80b700ba036452788a714a1017683391f106f60172015c6450a5e20640789397016600ac5128a39145e03642008c7d068a0da497e91f126b6039a015c02b211901768fd987f235500ae078881901664e5c013864500ba0a04015405d8b5e16cc527402b817a19f436b868d05261aec17083b9099a049c2bb819300560364521402b85da02f433e86d70d1a0a4c32786d30cfe04040818097005606ec33186530c52187403797f500b902ce322852f103203c42009397145a292454d8a95017a1fe463e4027804e14bc0c8835d10924e5c2ed80f1080214bc0748f3f0c8a1bcc40c831510ba071466c91c7016e31f420087f90d7a02cc567419190924e5c07884010a5e03a48f6849102ef557c08a402781e210049cb80e910920b6c09385db272e0c548dc80270642476404d8177047a471c0c89067108e08d410291d6847b0c549cb85db10920c848ec8215024e284c8e89067108e092c11e8712832344548ec81ad0e4e3b0c11f4177909207148e3802705ea2064078817713e20a64ae1824882ef212479f852f0b321524bf2402785b60cb413b884910320b6c79f832d1096471c0138215237247a40939067012e211c11d8231222a475c0378253032218a431286630c0e05da423c2db103203ec4248f3f0a5e0744afa959d108d212eaaa823901f607447f24027a0ce00ac01391c7046e4452424c0f110320364379472581b2035c15d94ca8de74e5c39242db8bb614bc40c80f108024e5c2cc831506460c9c07486f305b60364392ccb914490b6e10a81271e7e47a48ec824d05b6471c83387250e271c4c88a4725847a1ce216dc24d1e7e049c40c8725222a050c09d8739046a419c8d782db16e51bce20080e9024e20640e286f3238e47a48ec824d0e4a44540a38143202e0ffc423c49123d91bce06c86f3144920ee0e2915322ee036415d482f8c6e3292416cca50b1a62da078c0f12cda28c41708a5e903f0d144ed452f8c6e1664297480395060ed2353c6cb04c62bc2345c94f08122f6c3538bde81e3191407846779dfe0ed22c4d3db0769145617684d081ef03ec19380f6886f06d40d88b5281e359b40784185aafe06144b680bd129103d65758aed05fa2c1a078c0f50b122cd421b851901ea4e5c02b85150cee073c05b939701e2077c00e80e7169503c685180f101d2416a33bcb95017225ba28acb3500ae10dc28c80f5272e145461f81df214e073c33b8b948a2b015c28c9054886f306c21b80f581ea207c322966d1836235c4018b350a2a015c1768b6910ba20b2344c1b5069a0a4c344868b0ce6224a416cb351bfa235c60d8e25017a11041a29051306e435a07bc0f7196d20ae0da9496903f59b440f482387260ed2410c2e11a09207e07a93930b6e306c40f82ed16d1017e0a0805f183105060da8140900b205c05040f5900a03d440fc5992726160c920938c81eb557cb3680f5103e208417697bb166a14645ad8441017a46aa410d66d166a4e5c07a8805103e015c28c80b705da2c3c13f81cf29be06d45b3938d194a62dc31b844116b5207e1768836900b59b4402481785c2075a405c7bb2796038c55c814a900b13ac40293970042077c4018515166a166440593eb13c632c40f9480b890e0df41ae833d30a24eb4596480590062cd428a8805090e17a44058f71157e0df2405c803166a14544028d7906f920169f598cb06fa0d74a598cd88a2b176c9cb85df011618dc0748323060a3e1c28a4803af1e160c9c940f5acda13ac9cb81e10bb6200c60f94e727264e5c5ca81cf0142201419183211b5e202c95091d301ea4882405c5830a1a30641d896d9061211f4b7e90b6900b539c6119397172a073c5d782fd2532146459a4803a9ce308c9cb8b952a9245c23fcc0d90ff1200617e8ba88ff30da421a91f130fe46923a4d5551fc91bce1768a068cef0bbc4b7455d87420ed2299c6f315ad14be920943888db11b41da450781420bbc405443785de27621a9c2ef145d0c5e05d80a086032bdc1718bae82c74e5c322827302c632da14cc4310a650906283850b0d95089e5c8915a82ff5c9c2bd414183622d9a095d6e70256200c105822710661fe2095c12b1b2a108c0a089ef27de11fc2ee87492d4a137c7cd9253079200f40658f7b07b505062e48e572dee0bb41778b7505320c02095c80302560b9c16f817f086e2eba095cd9502560504b73820b04821694814820b1b2a5b9c0a0812b048216942118f7b28f109062ee8a8308fe12f421185cd266a1d143a181ad0e0615744b4828b1ef619dc0bf412b8282) (q (ReplayFast.packedGroup 6 0x539c04b80f72e9204043f280a1036a2022080d09724e649ac1bf935281ef025c2ed802701e210049cb810b07f65d5c08080f68217025c3f2812301e210049cb987f004e055ca73810b20e604bc0da807103ca45fc218893e825f30fc9cb81da824701c40c3410b80e203c4200939706124ab421891f901b225240b8810b247502ce20089e109261fd204bc645272e0404a73815701e2100404b80b32eae2ddc1fc85e91ee1025e00185db012e0c8404580710b321b041fa94b30bd6136c596855c816701c401380f10802176c9cb80f7025e5d249a980b3085a23b41b481cf2535025e04b939702034e4c2db81e0812f025c01381d301e103d64f8805b02e2247204ec725238d01c67bd85db00e211fc0788401272e496c0018027020212dc19380f50802496c322933f013903d6aaf893a813b07840e9865b29224e72038cf7b01e210049cb80e90c8a033c01380f100e211bc283841b00ae10d482840718006009c0789397013a4d4c04483690a325c4c03881df1d19027607885db019e009c200939701f60c9c04e955302fd02762ed80cf004e4e5c0f080f681130df49a9407190d22674435405d86e2017481781ef223d01760fa8390805b07a4c424003a72e03c4200807101d200b407a85db000602849cb80f1080201c407480fb064e009c044805d0b320274317950902462f145c740f5811201c402e85db01ea033c7a7939701e2100407480030142009c2cc809d20e618bc193950902462e3c575843502f9048e06c937b0d4e470207ad39701e2100403880e90112017400180a1004e060c7b990730e3a0276c4e937b283e2bc2038c0f100060284184843108024e5c09185df08f601c404e882f2f1e15ec07a94e70112000c05080f1272e06445768aeb201e2c1a0c8c089038a03c400180a10862009c9cb817d20e6627412481b301b23cd45da417d8112176c00180a1004e4e5c19393b1196e068433340f58bb602240e280030142009c078939701f620ec07b8323064e072c39f81a116ae2dcc07a820104c62eea091c08901e2000c05083090862027441781c5272e10040748027021641ccc4e80d926f647e40b292ac821703c42ed80a1061210c40138401064e072c9568c5c813b03c42ed800301420c242188089004e10049cb809d30fe033c61f86ed1e9e042c19381db196d042e2189073123a62740b89370813b03c400180a108024e5c074818701f5022604e8489090a022454e8003019e02840788401272e042c07481cb01f5042e06780a1061210c420092ad23520614091829e813b03c400180a101120c242188a9d080216646d3846b255a406a044c54701e210049cb95f301d20402001c0f108024e5c001848101d20224080846a81133bec9cb80f10802000c074805d013a060c013808920e60bda04ed39701e210040748003005a03c202ec0f108024e5c0e2865b01ce00b6080871c8007027402e802d0006009c07884011186042c0be8645032245dc23788a106d249ba0c8c1b109a2463c0f8905082fb00b404e80f10802000c461805d0216176c193802701e210049cb93930b0a16dc0f0973f02fa03a407d417da6a6149428c8277165a23da085c0f10802176c46193970b32071432d854301ce18dc08583270bd603ec9a9839f06f9042e07884010c8a4e5caa9865b01ce05fc013409d80ba00b4001802701e210049cb810b013a4e4c2db955302fa03a40bfc1ed21122d44201417da72616142ed80f108024e5c193839f319a0df4aaa935301ce03ea04ec547153a017401680031ee20272097c02701e210048bf97490caa301c1b4805721b9048e20083c1056e271204ec02701e24e5c9c985b7013a2724091850d08dd02762db85b5004e03c42009397025e06d40f081e5013904be078840122f245dcba4842b0862610a091c4011392061440681b50b6609fc25e93cf05de1c044e2860a821701740168003004e03c49cb846b0d3e042c2ab862f036a2722085c4012aaa039c080c6430c6e10142ad405d805a000c2ed8489020201747e38a9d00f60c9c95895550f01017640b85db004e000c080939701e200b420080e900ba042c0e280bd308610c431b91c721065e3c06c8327161a3ff464b410b836206d4481805a80bb0714200805d118645da016c003019e04042cc8053091203c4200939730fe009c46186710c6e11ac044909524d200b41ba926e8113022402d410181e21004461882e80a7033c7f2865b2aaa1a7c92040038006040461f8053125200f47a74053800604040788401272e61fc24280270de2061c0298f7308d641cc044c1b1313a4dec6a040538006040437880f126a6042c02d808900a5042eaaf84850c5e1664a788dec82033d9c001848507f20f2409183ff06aa163423581c501e210049cb9757004e1d4c1d48101016662748bb91c7212a480c89180ef025e1fda080c10126f6205a080c1c508024d4c9808165180e2cf406c91c88007000cbdd92ef23620ea499d4003890a4e5c078840101d20404001808926a603642ad846b1e61022621a88168007040413f939701e21004074882d004e18dc029978f038a000c044937b00b502268e380d9102d000e0e280b7004e1b2c9808b3d00060222080c0f1272e02cc0298b08816702cc21a886e81674d4c2188c8080bb06d464d402da4d2000e2ed80f10802) (ReplayFast.packedGroup 6 0xc211806700c64de41a287ac82ef019c0318f0d0dce1b44b97816385c21da20afc7b505c21f4207bc0f7024504b6729812c82a3073c0a3c729103103de07b963e82770b843e1412d85ca1dca091c7c105c21f6a07bc5990e3e394a03fc0f700fe23ca07bca8701ee00c410a84cd038903de07b82151df503de54380db0b621d0c99482ed01ee08540cc812305c62ec4836857b0432154c5dd8b711039048e17680f71ed2057c10c857a8203148c2908c7c81ef03dc10a82bd03322eb421d83d281ef172403f80db042a0ba46b48b3b16662cc42d085212b7e172a03fc12d150d01362ce819a809701340258c7c807f61dc01b82cd090e01fc01f815100f64f6c24f817c80ff00dc9e583c300fe1062065c5ad179501fe227807f10ba028c0e8807f8e5600dc6064079822e332201fc07f053601e401f80c7076a4eac541407f807e00dc3dd83f3083d01e601f80c70262049201fc037007e01e403f84872f261cac282407fa7b6048a03cc03f090e5e4c2ce8547041201e4139816280f30f0c79c807b0412151ca428780807f00dc2439793022e0b3c9ed87bb1ae204ec8da80f6807b520c12340378b3a0f0c2e3803700fa01e401e803f02ea278c766403d80f206b403e803f006e171c1e1859d00fe1f8c9a480cb1dfe010401e95a31eaa273cc5185e902020ed41398213207d040621184b92bc20af410e88aa81970f0c2ce807f00fa171c3ac807880ff162c2e3849f0196140203cc07927b6040403f9503028d01fe080807927b601fc0a3d851076901fe03f814703b200dc03c83c30b3a273c7e0802301c205dc152808b079905de24f8a82828f01fc080807d007e01e49ed83c30b3a131c0a38485139e151c1d1877f02c739f42f5414786c200ec7a683b4820301e49ed83c3020217a42a0855d07f9040601f807907860404c519503028d040603c93db007e058c242848707de062c4b4810105a248a4457922d070641e20b1c03f0b3a608a065c2a5011501fe03f8a8300fa00fc0ba407f806e01e403e85c707861674065854102c6628c1fe85e30fc601fc00d98452d3d058e03e803f006e058c0bac5090635058e2e3859d1c821f8a065c58900f301e42e385470a822a4c22783b48147151c1da40798c5a01f401f80790b16127c18d82ab2f9a142203cc16301c2171c1e1859d00f2028c065407980f225c20b1c0e103a2055e24f863d0115051e4b495e081471214983407d80fa028c2a2814701c206ac2744147806e01f43f19347028e0fbcb524147a96a028e01b807d0fc61374261938f01463d7c5cf8121079d028e01b807d0fc634dc9a383f12d4901f624f803f0802022c15282a70d3e0a5418281470ab601f4318808d00ce4ef478d818d04e208b4a0b824b014650720a3c49f01160a943188305011a063412582a70ab6019c14a8557013e0b44191822d282e507203fc4cb1d9a01e600c81a6807f11442e39392806f00dc01f859313d100de01b8079007e0a1c14283c308a205d43158f54806f01e401b803f0b1e0a6c0be4037850a01fc0d681c902ea108c0bb83c300fe0a140e495a3007e0a6c01b407f807e0a6c14283c300fe0ff44b88541076901fe01f829b12d200de6e9803700fe051c09182d0828f327c08094d7076901fe2f4816280f300fc14382850b2601e419f8022807f00fc1428287028e008c2c78157069e0ed442e807e82fb21741da41578b8e105a0a3c03f006e0a1c0a393db1db64e9c0654147828e0a14143817d02ae0ed20bec2870b1e06ac1428e55007e07220abc3c3090a08420a3c59d0b1e0fbc01f8451006e0fcc0a98285028e055c2f54177857a228c99994aa82af0a149e14147a8a2151c0a3403f806e0a1403c803f008200ec40d81750bd211440a98146806f05dc142815700f205d42288eff0b2656842a0881b006e395401e835104e6058a01bc03700ea0d44878824282ef0a140ab817700f30f0c2a38079139e00f4a2841778cee055a0bac3c31b3617a4243881b1eaa19444b841578b8e105c2c78a83050a055c0ba81d121e20724b4f41758a82163c4014163850a163c2e383c30b3a611481f41578a8a0a1c14280950045051e4b48994825f248c5f9412384e60ed208ac309048a561c0b8894c821712ac06140fb81f6007c00b801d0b3613745714101913605d207dc0e10b8e484420e40f7b1860282078c2e105262eb405e80c2813b0824ab0409781b62c5a044d473065d01c60a3832e8057165458240038c8a000a013c1b530d9000e013807100060ed2013c0970006009c29e93931ee216141ca94db2e264922013c09700060d7404b80f108024e5c07481e1004e55547f280fb0111009e9cb85db01e2100403880e903c2025c461802702c6074c193802b06fa02749a94097812e03dc0bb402bb13a27c402d8431005503de9cb8027000601c404b80f7272616142db81010b06121c2cc875503be37a40f94101965a0ed207bc097090e03dcaaf83f709be3e3207bc1c501ee000c04b81150b1a217403883b481ef278c0018d56812f03dc04b93930b0604049cb85b72aa6539c0ab8071004e03c4200810b0cb6039c07d974926a64c4c21683350a3223b2085d3930b0601c4c28846c81f7009c2ed80fb064e2d42080c6f107ea137c3a940f7812e4e4c5a185870b0a4d94378409782ae01c401380f10802))) (q (ReplayFast.packedGroup 6 0xb6c39586470762548422b866504162d3216dc72b2946191c15483b12e7a548422b82cd25da4b7c105830d0416146456842cf98c2405c27442b786f60dcc86c42a98a7a3fcc77d42a799fa5c5467b429f86820a6eab893bb26be40a2078c2e119e2057c3a28687035a0b8436785c901e2030c2ba969917590a1eb8a8b06813b02741ed4285895a0c22140c2a9175509c62ef871c83d70b9ca22415f83d60af40af41eb83d61cac01b82bd0ec6180a0f5c72b057a1d8c0f585d104e2110cb064271857a1d8c60982bd0ec657fc0f5c2bd0ec61c346d285d081c3060cbf2814d28ba30da058d35b2e260a22052c80117d9007e98080e1093a4d4c05880a5003e005c450876708a207aa030c06110e5094e0308338802b018400a424d80c22b9a08dc06102350916030947684870184342423d80c24ed211cd1b5021501c676787510e81013613994d700e2127c39c98cb009908d61a681b50d1215cc2ba84d72b9e25aa115cd83123e35b210ec53904330d1c4f34211af9e2852103c5250a162af2102c5ed0403570c0cd41f588aa000a0f6c0570a4a0e2448a86b483d3583c2bd41d3834e1ada0e5cc2d05c2345a0ddd6172c2106ae05e94bc834f0bb449b41a185c2334a0cdd6131861065620997568323086c112924e82ef170c9bf400583220cbc9fd94d303c2175c2c185b900061664074800508aa05dc0ca920104723b3a0cac81909e64d540ca4005a9a6175c2dc80e903220cac17a80050006108c9fd94b7033606840d38818834361449fd94d30bae064419781e10b06480411c81a08337078400684f1033607bc864419b9c1620620c8c0050006108c2eb85830b72534c9fd94b730a207840cd91870652377417a81911032069c2888c7c834f293c56f8ab5159203646b784930aea1b7a0cdc0030bae160c2cc8005033608e42f584b130a20686ba38ecb0769066e9fd94d303c2175c2c29851240262e40c9cef71bb90646001872d1ded00169fd94d303c20cc400290c727f6534c0f085d70b72614407491e5032203bc734919d064a62fc52792011fb23b544ab8c6c832352dc48088ff11fa15349784005a18e4feca6981e1001a175c2dc8215062a461c95e8a4f156a001406c942a82ff429c87084f521d905f62da95dc82d7152cb35416388f6081a09dc5b5132904b603d92ca82471434b2340f79b5a38da053c51f0545019e1d4935902a6029c9a8406382d61254253406180c6058c030406385ce018607b806100ce082c031813b2bee1f1a031c0f70416018c030812301b605f42d894890fdd018e03380f70246018c030812301ee16c409d812d2ab904ee07b80610b62019c09194890fd904b60da80f700c216c409194890f29019e03383b100c203dc2e4817f0f72528c086812d02761f7c99187e8827703dc2d0813a825b03dc3ca85b1025905fe2e485a322161b842e7406780ce03dc030817f01ee048c2d385a1032255743d2419181ee169c17087c505c2048c07b85a129121f720bfd3c90b9a149c63e415f8256174209dc63f01ed04b607b94610f121e442d38f5a80c7036c03093010f8e169c031852d0f25018e2e680f680c3048c03080630e8a05fc0af406781ee17243ec806585c21932031c59b0e8a1a54031806700ca04b43ec853d076200443d3948903261f72096c74505c201942cd80f70b9219341d894890e8a0b8418483670d2a018c03387c31e8e04b43da40658d2e04ec0c8819b05c21e9403287c2833761443ec41939e8e1f4472981a6832304ec2cd869500c6019c0c987d90fba14f41d880111e8e1f44729963e827704ec0c8819385c206ea0c8c79905da1e9a09dd63f0a8a1a5403180671fe61b1c09d82e10f9a3c343e8413b80c6019c0e540618e8a1a54362812301ee018c033819301b6018410a813b0f0606440af963f03423fcc36382e1039506463a280f701b61a5c0c887c70fda1f4c032c06300ca0b720c8c0610e8a1a5c0c8806300ca1e943e182dd0f4d06460d587448277080c03380650a6e5c043dc94a30275018607b80db0e8a074c030879d05c61f4a030c20300ca019c29b806103361e8c3cb8be70321066e17882ed0ee62f9c3e1406183361b14033806105da556a0e9c25f0f3d072e3d88f0d0f69064e0918745032605fe1018f2102fd066e3cc82e10f2d064e0cd819283770b8c3cb4193832615ea0cdc74502be0b8433d878d03561e640d8819a83570b8436281a1034f0bbc3ba41a184123c9c3e541938326522409d419b80c20194115419381ee019c0328f1f0b6105f69e78f791e4103de07b817c82ff0b5c3eb417d8f361eac0b1c2df0f4d057e3e982e10f6d04ee09d87dc82471f2417087aa81ef03dc091816300ce0c140af416381ee048c001842302c605fc0be836701421dcc3a980bb08ee3d143da417d8006108c0be419185de1dc20bfd3d10f4105f62cc871f191a05f43b2963d0edd05f605e8f4505de1dea0bbc48108d5058e07b8123000611543bc87b082bf1c7cc0040f7884a03dc091815f02ee05f40b1817702fa1c7c17782e1000605fc3e784510f9905fe00180670802176422c87c50eea1f540e8417d8006108c03387b108a25b743d941778e3e000c211806300ce019478693791e8a1ba41a0869d02ee028405d877302fa1ebc24487530af6177479087c30f6e14eca7e87b882fb) (q (ReplayFast.packedGroup 6 0x25e04b802f2b59025e02c85dd012e1c442da964a812f01646d685b50b8216f42df809715a232f46088c991c7613b455640978b820256017811680b3170402c80f7022d01c625d84bf1d4901662da85c100e2016432680790b6a26d202cc5b50b8216f45688071147e2e8c2898059160a098c04a873102d6158a04aca3f15a21b7469e857a80b316d40388a3f0b7a2b442898309182216fc61085c1174601642cf8bbd012a311409d86c7185e1234b8184a505aa1bdc3499074812b2ef414183b909762ee43f089cb17fe06b44ca872f22b101c60f185b5136a04ec03880b1012a025c02c86c70b6a5fac2da90230b6a16f456885130b7e561408e88b52d5104762da96dd05c20cda088c27f0dd61cec38d870f284a34f456140b18b6a26d403882090275025e2da961a812b02542da8704812b16d42e08079130501c603885b52a5501c604a80710b6a16f456884ed012e0ee4b0d40978b6a16fcac240958b6a170438a40718b6a5faa02cc5bf0b6a5482017d4a30e5601c401780f7012a614430a8c510bba1c4423f805903822a3c088830b016227a425c81ad04a204ac2e5811d0e8a1d2c367869921de55c404b83d90e7640a4a5593bb051a4fdc0fd40b18b3617741a084dd06be02c4c0596390b3e047609585cb0e8a1b3c14d411180e200bc07b861508fe177438898511d7a2a3c09585fd0ba216143a289e90d9e0a7a07bc0f7291208a207bc071005e16144f48071005e61442de85bf291218542e48a8f01ee0fbc22b40f7825602d2017c5f91df6044403880f700da00bc04a84832a46020402241118c0a00ba07bc0712a3200be77d820b0b7e01c407b82a90b8216f404a8be7161220740cc8bad022215ec403802f05c62ebc5b28bb0805f2be457b838d005d044610581a705c209fc17683bb29c22ca207bc5bd0092207204bd8cf297a05b2038d48901b6326ca44822901ee522403880970416167c2df811d01b602542e587430db210949b4860d05c22e6c6138c192e6e044208ed48901b601c407b85dd09122c0403d820b012a025c2e887450e9a1b2408e84ad02d2011208ece730d72610a04bc12b007e025a03ac237006101c6a44822901ee04747bd809503064e9c03a807b090617742bc8071006104761d689b281ef5224078c0db1145025604a948901b617e42c397fd114502ae17082ed163502567978dad0b9202540558be70d8e03dc1058e2f1fca60cc22d80e5023a03c472f8110823b02ac1058f2f0b9203dc6d6983308b602d62e4866481573cbc6d685c908c23cbc06785c9016a02ac7fb919881573cbc05586b130a23bea07dc2ef026a0a12055c55f015636b41da40b59b5a3a42055c59b0bba058a04ac59b0bba058c036406b8cb60474a984007875e14f413794d3000602541d893e5000e114405a900b0ba6166c025833b01f617aa003c26f27ca14f41d880ab000e31f4a69809505b650f49a980030b361acc22c8b3503c240b406c804b180e17ac0e88b4507e201ac17e80e91752441c8aa40b58a7a0ec49f2826f0156534c04a82db000e50f463e85d727f6078406685b901d20bdc6f08dc7092609aa055c0030642175cba3858503aa0fbc2704007800e2064137853d29a6000c9f28095076202d42eb93fb2e8e02ac24f81e1240216140e882cf001a196c2708deb1e5e2d6408f8187126902d61d7826f27ca166c29e94d3000e206402585eb012a402c00185d305b60ec4aeb81e1016a114419d80fb88421eec23a880b091502d622c902d07de5d240b092f6800f02d429e826f000e4f94a6983b10006012c0e88451012a175c2c28b2d09c2061c32d80fa816b001c13783b1000602d479780950a7a4f94a69804b03a20b3c22882db0b36402c2f583f107de03a460181211c8e02cc15b81568097127ca24808a800f575c137800307625d1c2e98459012a14f48f094d30b360784156817f00a2001c19d859708420b7426280e31e1213a2003c26f29a614f40f08095055a4f941d897470b3605fc02885eb0096015c021900b00060c8422c82db072652bcbc783a5073e033c394820d1c2217fc00382570a060484493932b0aa6457a16ec33b26b65a22156c095103909be04a827527c905fe341817e82c30adc1864157a1be47cc079923681f74d4487a40b3816627844b989de816b2a141e34095812a16149c998510bae0b1c1d883292b82116404a858b271e092a04ac0b50bbe166c0b1809502c215144f4844d26b62cfa05ac09502c227a41d880b5073e122a05ac54530a202d4c1e8753061e022a05ac095076231c40b080950a8a138c4f480fb055a055a04ac1610a8a138c4f49851012a5b5c13781d50ea64e4c2eb858f27a20fcc1638b9f206a02d2137c9e907de4e4cc28981e82c31514c378209072a27a413798510762058404a9877315660649c7848716aa190c2ab8ee52e92156c07681890c0105861d8985105ba08240ab83b118e1055e2a289e90762166c2dc966d06764d6cba3842102ae0582194c4c304de15145cf8023103613a203cd85100f10c961708110861b4a6c0f790de84976144ab042438496090a182d4bd017a075a0fdcc4b0b3615146288c8d1472143c9e48745060a302c75c8c0b0d2a1b3c6148bf9270211bc0c1848303f50c162a2831b0c750bde4108c1a85bb0b1cba342db85520ec4395973d0552) (ReplayFast.packedGroup 6 0x1cc01080a30b36167412480a502122744b3b4109857a01cc2cd805b088626cc2cc859d26724072052c0730b36016c2ce8b5d0b420af40e280210692166c03989b3146e5804a578aba814716642cd81c5059a3b4c7c1800d15aa079c06d95348043077400c80210b3616642ce801f0a120d8c30f404dabb2043200fc04d05c24eec084813b2c56000c2298b3526a611540b6801f0b32120cbf281831ca6333c66987d5092e104462f404d809a2f9405194a317d9028e084813b01462cd422980032939028e09d810901462f6c22a80032c55028e0b08b8f0bda04ec00f8599014a2ea49a982831d5e32d43488bdf0d9e394c05141618276042400f838717822ea45a387d530010426084813b02c21f54b15416182c2007c0e893ba82c310940b0816b1ef90586a17816302ee06840bb8161027619149a9842302fb02f454f4177a8de042409d94d3178105ae02689a502764fec09d8645003e04ec08485bb0b3211640b582a102ed05ae260937f03b20a940458a1682c7007c09d85991ca64eea084c13b02c20424aeb930082134eec09d962b0212007c0b1808b0ea612241da856904e63cc20b1c163062504269a9962b0276000c0b18bed06122e3c0848451166a403c5d4410982c204ec0b1962b06122e3c0848bed0b5a000c211801f0b3202940b58e531fe22f7a0b5c30926a6253c45080cf02e2061c8b1410997da13349a9813b18fa16dc00f80a517520a0c084868b02fa58b2084cbdb0b5a4d4c09d80030846007c2cc8e5317be123c62486e502d63ea4308821d099e042425c816901ae122418d856b180505f609d800317b613349a98423129e2284067868b02e211ec1ae821d2cc245948d181f7064e46320b5c48f02d5058602689a48147502c4a7404da77605840518c8b003e05f4b1594d704e6060c02693dc82fb04ec162962a82c3028c275816302da04ec36589a918fa144c97882c502c20b9c051813b09d605b40b189a90d9631f428992f1058a007c13698010b3235440be8e5303f5028e0b184eb032a26a4136801f027657ec09d801f3002069c0ca86cb02da075405181fb0276000c211816309d626a4365816d041a36f450e8dc8841b1b2c25f862318f907ee6a88d491a961fac6a240a3814605b20eac01f30de04ea0d3c16309d606544d486cb02da007c09d8599190e05f463d826d300232043f58e5318fd06560b6801f02761664c3781a718fe0654247849719022cd4bf297750115065609d801f191661bc0d38c7f02da06542a98c7d000e4c0428684bb0b5251b44d5838d011a5e3c63d41a782da06542a9813b09d6322c63e80072602143400f81e130de073c4eb84070c620afc1398d493002123c6a54195827613ac6458c7d000e4c0400f81e130de321c6de81cf0c6221746cf83bb09da15ea0bec6cb02da322c104930104820a8a0b6c16328c905ae1dd901e82cb18bc0e84163ab8604ea0b0cbc1176e566a051c2fb22e231f2013c2271589007eb15813b0006007c01385450a8e15ec6c8930118fa028c22a8d9f02c24d4a051c13b0bc217a401398cb0145009e00f80271691058605e8234804f0bb460e8ba8803f17a42f0813b003e009c36598cb1839009e00f85e9004e059430a8c1c804f007c0b08c7d02c60b8c28f82e117da2bc45c785470506009a0b1c01f0bd2178498096a51839007e63e801f0bd217840b186cb0a3e4c04b528c8a82c704ec2f485e13196322a00fc161027617a42f081630d96001cb6098cb260205ac63e81c5167a05b42db93fb26a605f4193909903e6543c0ca917b01de472c07480e30f76005cb8c801e832b3c6c993417d8bd21784c658007038a000c2cc817d1cb607cc0ca800e82db04ec0b081630d9631f42f485e13196001c0e29301167a498c0b5816d02fb0c849338c8324f105b60f081f282d704ec003816502d610220b1c5e90bc2058cb52873282d70bb45a7416382c6059467041639752058c98085e10bd25a946a3416382c2317c63e81630a9a151c4f693cf0e061cbcba98b1882c731f487d80278b5a17a40138163097a1534aea416397b20e345ef84711e5e0edc10e842882c3534c09dcbef2c12322c105962b005e6144365883328c904d621786da82431ef4050411f8c8e025208ec0bd00c104460178dde81ef5dfc07540b1884a377c15e95ad0afe025e14082e70ed901c6414835d300e01ec95840598bf217042de85b5012a02c40888ea9012e01646d680f70b6a170404a85bd15a202c403885bf197a167c085811f017a39ac732811d04423bbc6ff411f812a042c33e82e10d9a59f4639411d993a39ac732979d16d5044602c83b30b820254058816501ee16d42de8ad100e201646d685bf197a025c2cf8d7b023a044428593bf04fe0a3c4fb8c9c823b32b41cc8e6481ef16d42e080950b7a2b4405885bf01ee025a088cdad012a0d2c2858e852cc61b34b3e8f8481ef3084622857b13aa2faa058c0b10b6a01641d8864d170e16d41d8864d0bba1c440be40b18162546402c40b1816201642da85dd01ee15ec5c2871113f503de2da80591b5a02c42df8cbd0b7a2b442e0859f01ee2e8c6178bff1a5e28fa07bc4bf1b5a04442ee8b130e2225f2058c0591b5a16d42df8cbd0b7a2b442e0859f05da2e8c617857b097e54645ff838d05922ef204bc5b5012e0d6404b802f1665))))) (q (q (q (ReplayFast.packedGroup 6 0x7c03b8c951546388402b80d920d614ac2928e2d000e38a203bc071003e0d1403b82e114c201c400f834500ee047405e80030846534436b82e10c9e075402b8103025e0364633412f823a000c2298cfe80ef0474051848303aa000c22980e908aa007c5cb8a33182a015c06c855b20c60554835852b185901c608e80030846075403b845308aa01c46478bf31bde37e445b80bd01b261f432481cb020501c60ec811d0146075410085ed025e060c038899f02ca128a038c00308aa120c2a3807b00e20eaa0b2c0210306120c19080450c824c5a097cca5041209dc3204077814605940e9812f091205dc65282090a8601dc24f889d0cb6070ca2e8acb2ec505de0f48177023a000c211801f032a28cc7ef8c04832b047400f8003084633cc415819483d305dc08e801f04022b040ea886d03ae239c47282fd0195074e0b281d903a637ba0ecc11d01465e3c18d93e9023a001c0ea801f03c2081c31887fd1941074e08e80071c0a2fcc0018423003e22dc4158a9682cb0764051811d150a074cbc7853f0b1a059479c807b0efd074e08e80a3090e2a140018451003e074c546846b033607a4560831a83d339cc0ea8d111942238c8078e4c82cb0714051811d090e000c22887531fe605940cd83eb13e258bc32141d9823a000c22881d5191e339470188b71bf2403c10041d5823a534c0dd41cb9c62007a0d3c525003d0686288801e823b05d408e876a82eb0b7c1738bb0823b0084a5c811d034e13ac0d084cd0146072c0ba9240839704740d384bb2972036c15e802f03361684c2a8030834f07540d394b9023a036c0af87450e060af405181cb006206b49e78e871d02381c5b887571c55072e0e594b9023a036c15e802f03361684051883103d107560e581a72972047406d82bd005e066c2d080a3185230b45b88c050966353c5f988310af5072ea5c81a10239069ea5c811d005e066c05181a103d2036c0af87450e060af49e782a317b9068606d815f0e8a1c0c15e83eb279e2dbc11141798b424f243a1874d0d924e1c3a586130e8a1a1c22285292c06581c7fa93a5095a15442f784930d52027c076824c823b05dc0e9817903420b8408e41a1a97200bc27c819a823b52e4017819b04161d8c3a5861302f2151405181a1023a237a0d0c02103065f9490596bc823b52e4017819b04161d8c3a5861302f20474b8a8e76823b52e4017819b04161d8c3a5861302f25c5408e86ad0256596a08ec179297200bc0cd820b0ec61d2c30997150fce1d3436480a3041201b40d685a1062a049c01f8e2b1c660474a5e419f8c4e09120cac2e114c105e6c2881ca82ef34441708c2682db026c11e416b8a56007a0b1c34b003d05866508007194504ee68880071a2d044e96b90c506ea4b82084c527003d03fe2a28342814b06cc08940a381460b84af840a393120bbc5d8404182f212b201ad8432b2e0c22010c035004217942b4403d83622de201cc37b003d00d6052803d006a3b9c7ca8041203900d600f803d084654747738f95006a00847ea81f10b3616741ae83a300720e4c1608f0a8083007c010859b0b3216742f2837f06f23ffc7e6835d0746091c782822516c100f601e804080e703bc40c40418212007a01ec0410042166c2ce85e5038a278c7788365074600f2010c0210b3616647738ae5041601cc0e28ad51d91008600f80210b321674051900d06f23752051c59d003e00842cc838306f6028a01ac0ff0069042630f80ff81fe544476e40ff86e63b62051c45d201100e62f385e51dce3ddc80e80f901e6329c1588f42804300e4010857d0af2140201cc0a30072166407f8327055604247bb8f43021603cc7734109814603fc1558039064e166c2cc82bd0216029403981c515aa3d8479680f31d9103fe051859b0b323fb415e80ff00e62b9207fc59b0b32071411940a38146166c2cc8ae5033d02962cd859915c9028e2cd8073038a16640518fed1f06082c56a40a38b320b3201cc0a30b32166c57280fe804300842cd85991d52042401c8fed064200842bc85fd01490426010859b0b323aa407fc2d11fd902962cc8e1f204900e62ce80590042166c105902518f20294a3a8f9501fe042420a815f0e8a1c0c54c813b0af606d401c413b8bce17942a9854b291a316470e8341036e0eac1178b88821304242a9854b1d5503fe105859d00b240942cd80ff02c23a6a07fc20b28ea3e542ce8059204a31e412e85e70bca10540af87450e06083ca469591068204ec7e583aa814b00842ce80590416409463c825d1f8a029407f8eb11d5a16847fa40ff8b3a01642cd80ff02c3268c74e40ff8b3a016463c820b0b3210540af87450e961c0c30995910276058407f86210c990586105841502be1d14381948d06823b84a0282ed29d904ee70b8af31c2903fea8f82ef14fd02962ce80590b3602942a9854b1d56316420a815f0e8a1c0c0918ddc814b082c2ce80590b3615ec084841502be1d143ab80ff295e029207fce190a9e386a052c59b0b3a016408480a5077603fa084ca011d4503fe2bd85a30416105425d815f0e86182c1459334814b3a242a78e8680430084051c07304e9008639585990b3601cc0e280210af216042ce80a3014a042c56a8ec91f06402c1908f61058603e407f8f131f220ac47c483af1af5029603980210146166c0e282bd1f2a) (ReplayFast.packedGroup 6 0x854093831503720b140ed81610bfe0c541908e1109fe056456d91411b3223220dcd22516424b5c0dc9722810b04b4241818303d200c41ae8ad3029e4a9c0858ae51af6366496c87bb055e26dc07282ab1db60212107c53f0129083600e8cde840f326c0af874b0c26082c10397151a61081e01b82e11cba0b8410580dd188d0446732820b0256044406e8e6682230444732420584161d72100c547090202520fdd87713e907de96b92d308ce481a0f6c83d0f7e21020bec1ed00e101062b08565049e0102070c43d02f9008601080e083e3008480040538042014a0f6c021191107a601089ba83cb0084a7441e3804232320ecc0211ca50756010860e83a7008492641cd804254920e5c0211b4d068e01081a283870084c0541bb804249020d7c02130c904f6010813c83570084bf2419b80423b3a007c021001d05e60108cb082ef00843a8417580421cd20b2c0210b2d05564cb9695131d048624d8985017a252a066c2a1211502d661080b913b9028ea6480e507920ff2026d67916b9005601085df0cad002e03c8015009a01d42e4801f022e002c29682cd093e059409080a302ea02d423080cd09be364a066c0210a5a0bbc2e482cd2fca05543fb84eb2aa603320aac02105de0164bf2880f102617442d087450d8a1b3c38e896702aa1ffa0bac865003d028e051800a8243002c05185c900f2013400f800b0a5a0054166849f035a01d443280591196233c435817905da0484c2187111069059600f811700f2108c225843f174e3dec090400b803e002c22588188017013400f84fb00f200540d6804d00ea172400f816502ea002c0bb8bac832b0bb441a400b841231441668819019e1ca4005417780b205dc2d085a7136105de170830482eb377402c81ad0ba21d14343817502ee168440c81ab152905de6498df72c0a22f20bac1ad0ba21d1434382e10e96184c36786c500b220640ba8a552c0a2aba0bac5a12e2a29ac52e8155868a1c5cb9981551eda19d20b2c04d00f2045c2e4864d0ba21d0c9948059059a289452085a70af661acba64155868a0e5a07fc0bd0f1e52f2060cd93003d01e603c8efb0b9203fc02680c100e903fe03a85c9003e0d541058870812b00842f5407980f2013403a85c9012a030607f83b4812b007c1058095018205542bd80a1089617443a58613050e0374ba78a4082ab030410580951612169c17085cd05da1d2c30986032e2a2ca2060c04d14a501e65428074802b01d40368b1d00ea01b400a82090416013400f807905e6030207dc60314a65b3c40e40c1974e02542e88745175a1d34364874b0c2619e436783dd0ada180c0cc8a53274a22442b08565070a5cc424a85510136094a03cc021022e01b42a197e5030616342c1858b0b1e1c84273401580ea01b458e807500da007c03c843f009a150c27483410416025400a85d10e8a1b3ca2d80710e9a1b2406083e321de03ec2e8874b0c2615842a6868112c90306138806c80f3007c03a806d00f22e9c628895280f301342e480792bbe193203cc075003e013404a806d0a8613a41a0801500f2572c60940798416037200ac57b139a082c04a8cb30b9a1d0c9c3874b0cf21d14367806d087e0bbc4fc897913fa2484176827f128231444f589db26ba0f741f18179077e0ef40608389035e079c00a404d80ea17240268059021a01e477d412f88f601c2026c075009a0aa408ec5c9177d013603a85c930a20134ab04075822e036c03a94d9023903c601097e50306019a03ac0f100ea047406d812f02ca007c0178ad71d264c8c3a686c90e8a1b3c0aa8616825f007c03a80db005e17240b282cd2c664e4424f874d0d9204bc01f885d0a66117c17f8432825f172400f835d08c24b541f6812f0769059601085c9059a127c92041559c26007c47d881f1c7a00fc79781e480831294256804102b608f203ac0f1025a060c0178155016e3bac03a8161862650520aac0f1041605543b187450d0e04b408e80db05c231ac5ee9602825b008424181830a8e04b4920807b1b2e4c1ca2e81c928a1055608e80db005e2c2a097c0210a8239847298070823b036c51b80a3803e14b42e482cd10ca028203bc819148a383a038c1bb00ee01c41c983b500e2007c08e8003025e1144051842303aa157c00381551c52058461383450cba534417681ad0da62db47a6867f289d055608e8003025e11440388393000e0d7400f834730a207141f5926d0a4a0842097c12f040a047209dc0d903624162097c1d5014601dc0cd812f172e0c2460a900f176104be03b81e3025e047417081550abe04ea0aac077104601c2097c071003e028c08e800308460d1c0f68ab100e2007c08e80030846028c1a381ed033607542d58493094a1bd437b87030d261b545258071003e028c13f937301b215c414e9167039a13fc10340a3814601dc038811d0006108c00f80a1118223842288819025e238c1028525068e06d4ba498351e9504be08e807100ee0e4c08140a3903201c403b8393023a028c081c0070769028e038801f068a01dc08e8003084605d405181270142238447182050a4a50dc11a81b5154a066c37a82ed018212b4b8f84a480ef047400184230146075400f848308a6115403b886d01422304468827f0b660ee4176883911ca2e0447196a50096190203bc11d03aa000c22980e908aa)) (q (ReplayFast.packedGroup 6 0x17443a5874d0c261b24170878b14de0bb42b08565095a129424a855105ce05b2020c127005e02242e4801f00f2111415e815f0e961d3430986c905c21e2c3be8ddd05da0b9c0208060805f036c06885c922261df46ee81092fd200bc52087630e96184cb8a943481b700c451b40d1806228dc8878059011212849598a411216034403694391cc206fc0e0807107a25ff2068d10f12160824a1c4089afd202241849439144e009437c4089afd20b84a1c856f00f700940084037841610ec06e8602806310540af87450e060af401b80d1006202240d683c5082a0af403880370b9204b49a0838d05a24ba2018c4cd00ea01ec018815f0e8a1c0c01b80db0af651fc00f40db836a5fa203dc2bd02be1d1438184d9068202249e78031044613543719566806301ec0188037057a057c3a28703035a034626c80b1868e007a01bc13701b6057c3a28703006e146c03d8031035a4f3c068407f9ebe01c2032cb8302c900de08980b1011201ec03f8037007e01942a08b71013604046b28d591abe1d8c3a19329026218ec09a8d5a8263177c6b08071092e17c204dc04b10b9019603d809b19d500de03d85c9006e01946754037893a0af403d8969035a057c3a28703279e022403f8113026233a4038849d02be1d1434a808900fe00dc03d82e118022fc43478950822702c403d802f0eda2f0a058c07b062a025a044c415057a044c05880891a9e075a044c089026f01ec04b412d80f600c2058c1130162057c3a193290e8a080c03d812d026e168409e813f05be358c7c782d3081d04fe16f8d60827b057c3a282bd069a1d5c09f4137825a0164a25812d00f6016415e815f0e8a1c0c266948d05be08aa096c2d702be1d1438182bd00f60c72058c2bd02be1d1438180b1035a4f3c044934082270224ad640b180fe01ec4b480890b9202c4c1381cc816301ec04484cd0161034616b8ce88113007c0af8745057a01ec01881ad306a0864170958c80f7007c044841502be1d1415e807f00f6044c09682e11a0e00fc0688cf7069660d2096c12d0226510c044411381120bbc20a815f0e8a01fc15e8703291a0d04770801f2cbe01ec0898985006e261a089c2e1011101ee044841502be1d1438182bd00fe04b409b807b291a0b9c1a08ee105c2265c017897e80f7022420a815f0e8a0af429a841502be1d14367801f2ad601ec04482bd016e044a09bc41502be1d14367801f2ad601ec0448703057a04dc05b826902270b8467b80d102263d7a09bc12d082a057c3a286cf003e55ac2d2807b01121d2c30982bd00fe135417080d110625c544c981312add04b6177808880f702241708089082a057c3a282bd00f602dc26a81b500fe04b401b8a5f026e01ec05b841501120af40af8745097a135403887430b4a0f0409e4137811210540af8745057a01ec05b80d109a901ee20a82bd02be1d14044870300f606d409b808900f606d4096951b14d212f404481b5082a01fc01b8a5f076e022420a815f0e86169409ec28b0c1501ee03f8415057a057c3a28089025a24b4242854700f604f495883ab003a0d04a2881ad306904f603d84850e06151c05b84d507560d04a4680d0826f0d04a468a68825b10540af87450d9e007c038891901120af403f805919ee33f42d088312add044e1a0983481a306d4534408980fe0224c288089082a15ec03f82bd0a8e03acaca802f02be15ec03f82bd0e8a1c0ca4683411dc22362044c41502be1d14381857b00fe0af4a4683411dc2558203fc11307b6036c0af87450e060af401784cd279e09241ed80db057a057c3a28703279e06b4044803101a20ecc03f40d181a201c41ed80db057a057c3a28703279e02243a193290d2a00bc26698af05ca2474096842505c241b4a778a0527da0b541ab934d11f104b604483db01b60af40af87450e0613ba068c08907b6036c15e815f0e8a1c0c9e781ad006214fc0ec8efa81130f6c06d815f0e864ca43a282030e060af414a802f062a02240688113097a4f3c0d680312d0e16842a696df081e3e3cbe98167032e182c1db8465316a01c2089c089104903460448b2b01370b84075409388e201c2044c3db01b6057c3a282ed0e06088c0d99438810b54c4038406f8efe071202ec345003d012e24f808b06460c841168558808b0ed4012c483004a5a943639625008a08dc3204045890604dc012c483004a011402e82c500de08ec025875280df505402e8025008a0b14ae1831280bb120c0128045003e04b40c18215062a0b3402e9415011226dc25b806f03ca05dc572803103e61c64085952d15421bec408406f9cfa18040e3818d0c620c442af809b048501760128273047639f40d540458906503424f823b0129009601281830906053c022810f1dad0096096818325964a9c00f84a1024e0c541ae80d100320214001845301ca419401281db04260b148568b21193e044c96d82550126056c0c0811a804b04b40b0849109060214001845303064a9c0729065003e0d740f4813d042a0094a0688b11642327c08992db001a08c4049815b03ce09640c790ad0a624302012c12d02c2124424192cb010a000c2298183254e0394832801f06ba034401281e9042a049c2ff81f300ba0c840498d331c2201bc12d8159033d05860968ad303064a9c042800308a60394965801f06ba570c06880250032) (q (ReplayFast.packedGroup 6 0x6c07385c500750076562844f096a0fcc08591b5093e042409b801d03fe057c0f183e708fe03741d98361041a0cf407381d505665f3206ec10b236a004c06e820d01c907fea1680e88213113c25a83f3158a042c8da801308fe06841d88109029a07a408991968077113c25a83f3158a042c8da8013093e0f9c00e81ff06b600ecc01815f126a069c07b41ff896a008c05781650982057c1b081e3076603761d189350296037200ec01d0992039a088c11103fe430c01c92de83ff04440ff8211217d0446863811125da085c9714111a18e442456283f3021603e48ce407988ba318c2eb4075822201d42468078803f0e2400f421986ea007a10bc379003d013e027801e80ab015400f421186ee007a02bc057003d082e28c801e840f0dcc00f42058702007a101c441003d07fe1c1801e83f310d400f41e986d2007a0f3c439003d078e28e801e824b118c092407188e601c20ecc47500e1071e23e8070838311e403841bf88ee01c20dec3cb00e106462ef807082ef001c3aa413d82ee04f20b0c3af0e9d036e26688b2802b00540bb864c802b018400a8071025604c401281610611005606d801501f5036e06d815f0322007a0dcd081270661c206dc0db02ee04ac022813081b7314406d864d00c20c240b080710d3e3cf206dd85101b60b7c068410d831a04320aec15d0081058601887eb01f606e41048161006d06e60af87eb01f6157c06882e5006e3f0c15141918a3a01841a38e01006105b60b681912256085c89841918322087a0d9c5ff003d06c6008810108d201b20cfc00702ed066600381c4832f0a242658164831f410c0f7916e831b570c0bb418185c203ea0bbc13102e76144096416da49e448410d925682cf4f4424c416185ca0342000c0011b0d057e000952c82bb0004b75415980025faa05ac001016905560008e38827f0004c24402b800200aa09ec0010e0904de0008ad0826b000456a413180023322096c001136904ae0008994825300044e3411f80023f3a08ec001229d046e000921a822f000446641138002197a088c0012d7104260008e6e8203000468540ff8002308207dc00117fd03de000892481d700044e040dd800227fa06dc00117a903460008bbc818700045d140b380023042044c00115d101f60008d4280f30004738407580023a62036c00119d901ae0008d3e80c7000467d40618002316a02cc00114d901260008a02808f000455b404380022c12020c001144100de00089628067000453e40318002109a017c50b003d002e1e28070801300245bf8267166d002613082631b09000600480012a7a002a000c037001200043bb8037000200c40204001801200dc00085c90efa01c40058009006e00cc212811f041600bc94f807905c20bb4021807d00922c9a021c2f71a120b646864001800200dc004877700020024021815d00d9010e03580368003016403880470016057c3a686c90e864ca414a803700860c540198009041600bc77d821500fa04ac21294ef20da3dbc031825b0001011e77d800b02be1d0c9948037008600cc004811f30a201f4059820508920b840aa8990806f002c08f80371302011c01b815f0e96184c10590ef2e2a52aa01bc11f0066011c004802f00c201d45d68089006e0c22044c009005e047c019804700c201d40af8bad011206b403686030e9a1b2410581b103320a4417093af2a7e2c7ca5780708113057c3a28425006e0b8407f81d6806f172432680370af501d62e4815f0e96184c3a2820b041201b40d6842500ea0224326857b01860344b8a8c0081a319e4223801e81875c546b5408984160b8407f82a72ab101e60af874b0c26082c2e4864d0af61584b8a978280eb172419280c280c300cc748404780860024c28811f0239010e02185c9023e00cc004804707b60824ad48097084a4d043be95ad1e3204a403840478086092c1ed4043823e550c08b815f0e96184c10580430af65c54ad44043822e057c3a58613041656a4b8a944c8067010c019804700b3047c4c040478066047c01295a8808700cc020c11f0c0500ce0208efb00820ec402180332955010e87180ea806700241d880410a8a3144019854d04da18ecab8403384161d8c3a281e300e2080c2d090ef29562bcc2a6825d190a25740ff95b5266e00ca020c3b100820094aa18025041620cc9a040418082082c3b1874b0c2600bc02197151049010eb87825e80830ec4a7980ea806300c40ae8008806311e42ef80092d4a0024036820b0ec61d2c309811f0b9200c43be8a2300f2171407d4031801201ac0364009808200c4451400182e61d8c3a5866f00620bbc17283030d364fd4331811b008e010c0008009037a07e2020c031008215ec1708d2a808300bc0208059011201d4030820b0ec61d0c994811f0062172406d82e11a5a034400840db8ec61d0c99480310b92193418480d1a932081c0884061841600c40c1802500c20b5c90589048113047c0188c7480c300c46958d2d2e1e2c9202cc11f00625e2c017804100b200c407b874728a50166020811702be1d2c3098031041635fcb8a8d80808300c46ef80310082009464d404180b2047c02085410062026c0ec842500e22c5c7308c7480b300c464d40418062377a017c031005e1c8c017856f0082016404484a10b92007c0868ba71bba13ec02c8089005e) (ReplayFast.packedGroup 6 0x18c09a81c508be27ca031c00102e639f45414015890a072c0964001825a000400a8059039612240954001825600042ee8059037604b2020c4a515fa5312018c05d26b9000600082e10106018a000c159026204b401282e10002004403e8031023e04fc08093851f5900c6096813d0abe0b8403e8001008202d40af8129046a01b41518030816b04c40128011009604f4104806d016a04dc2a785130b524db4061c48f0047071c01140b583ce017454f83e3016a1b5c13e8906808304b409e855f0262009432c8040816710ac5158e2680d701d4984405980b2046c096806b01a2100406184a100b21774a9082e101f602cc06d80892dc200c206dc18d0a8a057c7e18f110061034602c872b01a1030e02c803f0186034617080fe818701640c080d10d22042c02c82e102620164a4480c3050629cc9be40d181ba1a54035848d277200c2035c131025a01ac01b830880d70b8402c404380861b4a02cc12d026200dc068806d031a01ac01880110256528c09b8059097e152c369810b01b6018c01f81b101bb002c06e40db817a10f4b97892f038e18540af40598c2604dcc5e851300b1033602e81e728b5032e84791c301de45ca05cd2e12412119c96e40b5837a0c1a030c38d00c1028e9638219259100fec3b812b30ee00fc0964093a42a424407991c48113071c04a4083817a042a040c1bd00e1018602e8ebf1e565dca023d1a7235a119c8ae4037804a04aa010c0db1151006e8ce91970072412200bc0170036008408b84b5000500ce17080288057058c10e80db016202e44de40218762005c00d81470d6205ac08b95c30baa00840c2802905fa032c40640298242075a010c01b002e045c162832b0036005c08b82c50d6200ac00182f5006612bc0108201042a097400b801b028e1ac40b581172b86175425080612d4a20341ae854d0bee00a489f922f2192056c09980571dbd00ce00b8efa80570cbc00b801b028e05ac08b800308a602dc1968daf18062572010c01700360ec4358814702d60c6a00bc0b709064b2c0c18025029a00849d58017075a0202010c0b707620084012818309064b2c00d81ab00c20e9c040982b0032005c01582c501ca09dc0ed871903e613fc0138819155202f451c402b816e0ec4010801b104d0086012818309060534965873d1ef6114c01081ab074e020400b8125004706f40494021804a120c2f08e7d004213a200dc0b708fe006cc2880232596060c0a6873d021e3f72011c01b03ea614408e401b875a022405b801b008e07d49ed810b016a044c05180cd004600cc041802b016e08e4009911705da00da066c089016e006c0fa93db291203a411c4089816e022425a9252811307d408580b700364f6c044948901d212d4304408983ea042c05b801b008e4f6c05a81f908fe022425a83f88147028c07d408980160f9c04492ea814702e40754061865e025411d838a808f07d49ed847f0306053400982388037006c0fa81830255006e05b81f502160b3402380610036300a030d48908fe07d405b93db1fba002c0308089021e0532044c0b5092e008a030c15700c241a4076908480c302dc10c80f90a2d011e0fa82cd016e4f6c009948908fe07d408580a3010a006c024805701f2011c0448497247901268758de320e100ce0fa803108fe1afc0c8800b2d4a0ff40af834103c63802011c0610172012200ec01d003616dc8ad8023000e2f22011c01b003a16dc8ad803301ee121c0aa94d300464fec06680fd0e7a0ebc1b08189057205d207ed3e93195008e00e801b02aa534c07b80330b6e456c243810901fa132401181c9018e058410640fd803a00cc07e8155003616dc8ad8109305e534c07b873d038a09ec92a816503a630ac9739877283604340a581110026375c53b81e3034e37720aac01b01fa00742db958909fe162c00741119082078c41e410da06600e40b64109869e0ed207ed6d7003503de07b80850932006c019801d0b6e03f41b0911b02e903de9e8801b003a16dc8ad80f7076a157476540f780365b5c06e80f7311a0ebcc4340f7803600742db849927f600cc1d7836103e203340ba4033803600742db915b2dae037407b94d30312558400b803281ef007400c81db09fd00ce0929802803700cc08480f7059a006a084d53d003900ce0198ae481ef00cc5e48ae481bb070404940438cfe5dca020c15f036a005409a40338066057c0d3804102a9006e00d8110808300cc0af81a730a20572019c01d2e5213fc00e953d142500760848137003a03740c6820b011100760848137003a010c284820b17920104c2880328083142408681370416010417880f6808704242f682e7002a0ba4021410981ba042400e81a1b0ee06840ea802f05ee063456f8ac91032403c53341d5b0ee001c0c68ac715662b5c40c900f14c90686c3b820b034e0bdc0038e8f031a3a8447b900f1a51037606e801d1792009c6ee81a71d3904260d080270211068608480070342534c017820b07ad042606e8109195e0686003803a8213534c0848a7905be299a084c01d01ba534c0d38109000e35f416f8d2882130ed41aa8e9c81bb157c00e816b076a0d5477b403b807600bc1058a4c8077293c0d38ca8804f06841058ddc803b00740fa8026803b04dc0d0820b0762377200dcac5089e0fcc25a810b236a042409b801d002e)))) (q (q (ReplayFast.packedGroup 6 0x6451b80071bba00cc3dd8005145e00d420980a1084662f439786cf03b24ecca2d807f028d006601987bb0af60004002800f145e058c01a80030066104c05084232d3a52341dd870900e21aec0e398711215003e0008035000600cc20980a108a616e4200800500ae012c00794d30f7643848759071076a0e4c07193cb015e41540b280191052436c199804709d60dbc3558f17071e4392023c0010066534c00184530142012c0078057006a038c1da93cb20aa16e420980af02ca4dd400cc00129a60014260854303c24dbc853846f039e0612007c001000e06340508057006a000c019841308a60c2400294d30f7643ac0078c09188e123c038812f06ba2fdc02e90da801f0004003818d0142015c002800f2f1e0d7410e90da801f000405080570006114c1848005019e003c82a90db0032175410e848f025d00d600080030066104c22983090142108c002804b29a61eec0248057034e05ac0328007010200d44e48171008e4202040c001031a001c62380051812000c209845306125e3c1ae8bf700ba076424790d880cb009c6218061a2360c1a024c0010096000c01984130092009c6ee911b060e00aa024c001000a28bc01994d30f76012c001841308a60c240508423031a001c5208a3702c606e401a978f0af628b40ec848f00c100ce00085b90092012ca6985d700660c9c2108065264a009c0039851038a07cc51c802f146d011e00086f70c961bd436780a1000a000c211810700ae08141f18a2e80670124019800129a6011c0ed81e1034a5622023c047065a01b427f802680db0004a69818d0625011e000800308a600dc02583090142001427f8027000e09ccbc78179038a01b40e380630492123c68980468093000405085b90092015c040804b29a6175c7f7806509fe05fc14b8b9c81030004050804900ae16e4a6985d7180601ac0ed808103e60c8401b8087052e43b45d285ef21d50206000800308a6001402981030e9101ae0029744809300cc024806b000a57d4050804b00fe366463b8ca52bdd01fe0028a2f02c6017451b8ca5145901be0009359074e19841da406b809202dc0198139028a00040b48005145e000c2298309014216e4a6985d71fde17ec04084a91481012600085b90bae0004050800318060c8c02582c508a60c242dc85fb1482108403281bd264a123c023d2a3147100ce000800308a6061c00080a10006114c1848005019e300c007803502e200cc0058146806b000448581a702d6256c0038960806741041028516801f00040018453000a01b41d0839f001d00b60d38c428057078c0b58a36804f009c625816b1471006e016818e803300140058001001e012c002800308b2006435880070a82083c4e481c5059600ac0fd401980020014025855f0032098c268846b076900660008005006a000c22c94d3019e108c2b287370d9212b40b480190142015c60187bb082601240384019800a00ca007c00100961d4a005c00102d6069c35880071391001600080050006011c162800b003a0c6c2e983e7001e13fa005c0190002011c00180050ba60b141f381f5003a0ed4005831b02ee621c04240198002000c02383ef003a0e843f94005800200140008047003a00640fa806b000e000400181c5008e0fcc01f94d30036431c931805b01de50aa035c01d1792061c0e2922d01ea498a023c0010006534c00c81f5007e011c2c385850b6a16dc2e9800500d617a40e083f109c203a40f081c52402206406592a50492123c4f8406b87fa030461f86ed0076077c27292010325018e0318e5a808f00040fa8019030e0004a69800300de0f9400c8047001e06cc00081f5090a0ed400594d3003213fcc288199007603d4035909880df00040fa801929a6011c3a98187250a0cb42b3880304ed019600081e1001e1644ac44063812608141039092808f059c0c840198106006418d8633040e18d200cc00103a200dc00c94d3090e07d402383b502f25862023c019090e0e9c06e814f102a049201bd5c30001006600080370646000c2e980830032446c992808b00c9006600081f500c600dc1938083090e01bc1fe858d03a200649f883b480330004243808307fa163401f94d301d207d4003809b00765e3c0e2810f2e3201246d180470032076c7eb8219103203bc8fa406f800207d40318037064e000c2e994d3010603241f48143027201fc003809b00de00ec18d80ad035e07ca01dc001000e068401d40ad8002001c18d978f03a602b450c8a0f0162368a03fc0010286000c1f48037064e121c04181f5076a210c54285e10a8e07140d1948680c7020c031807e806f000424380830bae161c1fe94b729a6267c06e8139006e07da041c001090e020c3a9801d0635020e00080832bae00040fa855d00021784243800307e6632cb60973b310e483a041c00103ea15741d080070002000c3aa98870106174ca6985e107ce02160e1819681070004a5b848729a617840fa855d02f24f7a033c15300ce3f2203ec39b28cd01d69fd8000802b0054c0688f4802b125c00a406d8002040c1ae406ba4e20864936405984f2461a01bca89043202e200ac48f11a5002e081800182620004005801500b1002e09680370015018e09c8084801705cc1da806300020d5401f845f11ba62dc005807500d64c0c10c90e680c700040b9803f15ca) (q (ReplayFast.packedGroup 6 0x160008003002200140038942800b000c015800f000a06d449e4005802e07140028003019e00ac00d800b040a410a00dc1c5000a000c0678025001d005e0e280050006033c00780170042631c00d80258a2a45ea00dc001008a001400180cf00560b1400581db003500860028003019e00ac8ba800b24d9005e0018a71001d000e000802b008a012c162800f000a00d4a718025030603a401080570006001cbc7835d038a005c8318093057603640a040178002011401a80250006001c0e2804b2f1e00ac0108057008e0b14a7180e9001e01740b18437192200e46fd4003800200d4015802100ae011c02282c529c603a401280110096003c00b871d038a000c0b18cab16f204ec731403981b24162001c001008a00d401280030096005c38e81c5090603c4015802100ae0b14a7180e90306004400790db0126069c01e4017800200d4015802100ae011c0228483058a060c012804b0356005c008806100720174826806b186e076c0244039806a009400886c3001d008601a80250022003ca608001008a00d401280170056012c1628005000e5e3c1ae81c500b600848ba926d212201ac01c81ef03b64912023c035004a003c0028195000200d40128047000e013402281c500965e3c002835d058a538c074818300c5011e01a80250022003c0028b5e806b0004023803500965e3c0088a52808f0004038800f00be02f4023802b046a0ed4c288007193501c600283b530a22eb2023c047001e0044bfb4047b0a202ac007402b801e00446ee82e130a2500a008c04b002200ac652807080230044002956f001d00ae03880470022001403d88c500562d7401a80cf1392019203dc047001e06d417081d70057011c0b5805721320004023816b000a00ac0388045058a1d240e29555006a061c721407180561552023c011000a4234007402b8022001400b807f00560d740238025019e01c42488aa703c6468a038c005008e0094067807f00560d7400b816b234601940104047800a01fc015835d002e00440e2807b009a05ac023802124d900ae038802b0002000c025808080e30004001804b00e202062a2819a80e3005c038407f80961c7403f402b802200aa03fc0010096080400b80110abe003c0e2807b02d6013402382ed03d901360078005009901ee0e280170022003c002881914222a9c0db807a80fb02f440b4011801e004405e805e80f7078c023c001008a538c162800522f6033cc3f81831cb5004600782e105de011c02f807d00f601fc01a80250022157ca2b407f800a01b203dc07b00fe243c01a8a5a80f701ec487407f81021514025807f0112243a03fc545001e5cbc1dd86d30d9a1b5c33f868d2c0601fc0d684e912260d04bb98ad88103000402282c5148501f602380810002003c001842300be011c04296990da619cc1778045058a020c13f890d00fa25d2042c5750102020e000800f05de0b8400184230ade519c4c640818abe009401a83b480ff003cb0196712cf9011e000800f05da000c21180472b86538c0388819106e21140b583b907be1b4c3099715107d01c6a1c8001008a538c00782ed058a05ac02b80710306120c074905500d643ac61b81db250607cc5878321052d01c600280cf20a9011e02f8005008e2424036c0cf00cb05ac02b9054808f000400782ed05c2157c001804500960b142118b09141209fca3383b5194a326a022c00f05de001402280cf008e075c0148067121d017e40b800e808f0b8400740458002011c036805f008a0192036c03500cb0cbc13b805f80be01b4195405f8002011e00281832e8d00ae0028195001f0004023800f000a000c0508459002e00ac067805f058a01941ae935b000e039c038805720aa40f40b58c1f01b22e82038c001000a011c032835d0006017c02582c50056003c22c80172b8602845188a2f1482289405981bf2d4a3672032c00100be0b14002802b019e003c0018459002e02840388a3100ca289406c80e922a101c60008003000a00ac067800f08b2005c0508057209a000405080570006001401580cf001e116400b9055040e413a033c0572091019602380052e0d017e00080050056033c007800308b2005c050904927f6015c51c8a3103d2465a015c001001e00140018459004a120c015940d093e05e413b402b8002003c002800308b2120c0c180170142011c162804b01d21d4c015806100ca366402f821d000e4b3a032c001008e003c002800308b2005c0c18483058a012c3a9802b00c203a405080711bba009c0328be300cd01c60008047001e00140018459002e060c24182c500961d4c015806101d2009405080071df2019e023800f000a069c02b8bf7183230245cd805d0e0d01966ee8027034e5cb46214061800200140018b5506ba5c4c033800703b642246ee402b80020b1400280470abe00ac02f802717c65cb4357971303b5017e000800f000a000c22c82c501d2012c0c180250142011c60195f500d657bc37681db1b3201fc024c27703e500ae000800f000a000c22c82c501d2012c0c180250142011c1ae802a808f0004007800500060eb422c402b838a00ac6cc8e5b00fe017cc4e805701b241aa01ac04b037500ce0d393fe80330644097820e801f012c00094d30002003c00180330826006451b803500c228e201ac0010af6000c2298309001e) (ReplayFast.packedGroup 6 0x130483d80530a0100c600e801b0006377402b8023016e0002013c03718b2312c013805b247d008e01b8c59008e312c013805b21d9000e00a801d001e0c240018005028e02ec21e803d0259000e0018015006e003c18480231826020c008843d0079008e0078309008200c40248ff1004501261848299009100c6020800f061216ac018804981b228c401ec26700cd00c62d48041007a00c2020c01b01e201ba01ec00f01860c22018c015003a003c18480b7006205a40bd8fc7000a032402e804080630c2425386ff0d4a00c404580471f8e0ed2018c31f05be099c513400f801e294c001d43900c6015c0b5804d000642e2007c107005a003c60f80d9009e28c2016c03718b2020c0278010801f0054002857b002a16ac00e80b7001e3e3c2f985f50d622e84ae38497008e06446ee80010e2200b2007c42b0eb61d7c3678613001e00c4516893117f9003e3ad800f0d9e219c0be401d802a012400e8037022600f40378069000a020c043800700ae01cc036801500ae019402f805880e7005418489c3153e0ed40588101022a071c3d4406f884603ca034c2df003a044c513804f816201ba01ec03d003a018c026803d00c601bca1c404d809a021c131804e807b102c00ec01d0079016600a80050636436c0dd805880cb00540b5806506361c44067401d802a01d400d80f101e60b9c002810701b20074170867d0da619fc0398069022101ce00a80cf00ca1bf2034c06900e60092034c015000a025c00a848300ba0e7405884b500d22a040a9823f2e8a084a03ac113076a00ac08882e105ce0074039c00f013a01fc053804480df099c027c05702d642e201fc01500090076173803705c2036a00ac037002a006c078810908490056007801b024e00fc25080dd00e60a541ea806f002601d403b801d1806206400a90eb23fa48f48d6804f011e027c0624077821e628a03ac0c7024901be24384a101ba01cc24c806f012901ce250810080cf05ec3518f3a807b0b9c01e405b8aa6514c02d405f8ce2415202dc05b0aa601ea02dc05b000a082c2a784eb00be022404d80bd00ae438427a90a720aa5d140ee405f80be015c10590e100b6067c002855309ea038c02b820b02c615ec0da98350cd9017e2a9809280b7154c049803f01b207a4105805721c101560b18004807b0b8401e400186d60002029c2a500010126078801a8017000414a800a808f03f407b403b806e175401480bb05f204b201ac0bd0009009601a80468037002c000400380062514502400384c20262000c001000603bc02d400381d2000a006c30105d607940e389548013071c0f2400380ea000c00d8009076a0034a1c819f093e049c07a821510ba07941ae8491217a009431c8149223a3f8489b4025a3ba42f40399194801b006c0018009076a067c24f800d038a2174086400d83c24802004c0090006122405c40098006127c07d802501620c4c0f0800d037604849688009256d009600181e1093e06ec0319186800701d407a80250036000c02483f300760302001c075003600940578053236a0784001881880a703d405783f300a606cc05880910215014e61f81da8093006c05791b51009009603a801b004a012423780d50309012601280cf00ce2572012c0cf015e051c0859162803703d407c804900f203d4024801b004a0614237815101a5009607a80490036033c012805f2325009601b80f50092006c02980cf01f245348cb84b5233646d420680250151014e2ea818505f6046c09683170009006e03b80f5024e03e401b84b500a6006c08e80df00ae48ac82f840d217d006e01b801b014642ea029c0f5096a00dc00d84a100a646d406f90bb23b64b348c992c92446015404f840d06da1bba029c0f500925d145aa805300ea077c900407780be03d401b84b500ed017e01b801a8013002450d805f013309946ee40918256003404c809109ea4ae205cc49f041d01660b1805d0171000e0018058825b000c30d40098006002203bc00300ed025e00180968257000c334409d8006027208ac003022904a6001819c8243000c52240019f32000208fc00309f904760018c648237000c7da41178006377a089c0032a85044600183da821b5d1c00040df8006037a085c0030fe104268ad8000820f538c00041038002000cbe341018006062207fc0032c9d03f6001941a81f752dc00040f9a7f2000207bc645000103d62ed800081e74e4c00040f18b760002077c5b9000103b62db800081d7000c6b240e780062682072c0031ae9038e0018d7e81b7000c66540d9800651e2068c0031ab5032e001899a8193000c5e140b98006357205ac003129902ce00189108163000c13c40af8006062a056c003111902ae00187fa8137000c44c40938006225a045c003179d02260018bd2810f000c514408580062f32041c00317ad02060018d7680ff000c662407b800629ea038c003134d01ae0018b8c80c7000c13d4061800629d202fc00314f1016e2eb8000809b000c577404b80063622024c4550001011e0018a56808b000c660403d8006331a01cc003198500d600182e1145100ae00197e8804b000c0f54007800600040b58bd3034e001c5e640218406058c00f401b80060c3a00bc0032b5100460019804801f000cab0400b80060b1a002d5ad00070014c28800f05de004400189af001d))) (q (ReplayFast.packedGroup 5 0x44400780e70012010ca2d400f802a001405f823500c1003608b8037001a0054002800101d60bbc06580ad01c20024088400d822200041778015000a058c006800903ce01c405580170165003600a800503ce0334369867f2ee6186402540078002001c006800b05c20112006c2e70001001e00a8005000201f4000802b036a048c384870b0d761a34149857502c60f82000c02b00160004ad880068003000c00a818d0002069c0068c13189e058c25d80110142080c7598015031a304ca2d9871001d004600a818d001a304c0b18007160e00740d380332aae0292006c001025200442d4801b0142015c0788007034e0c6401f816304064f140098f650e12192435d810528b60f7406b81912a2e0032008c01500b612ec0d390070eb61c0c02a84d2801f00244b24001802a00442bd80f70846069c00f81070142015c0008af515ee058cbb74001802a03b40508103008e0634003831b210e07340b78965019e000482a82f9001d007e0d38047000e0c24050817b00ae421a008c2e9000f00440038085033e0224031804d0141007602b80a0800f00540438007000a058c008811f09b21c2435080a100ae0082009c4bb005e016c0f484d31f5613da008c0370016005404280130106021c002857b034e058ca4687030e5e0044be4808880230054042857b010e069c0028163291a1c2435d801d01ee022c07f8010803b0054002842328b6002405a9871014100260c88008802300540428087034e00140b18541291a1c2435d87010cd612f4bbb806b01e2004407980a1011a108cc38809528b6071c05a4013802a021c002800b010a004c04580a101ee108c2bd8017834e058c02b948d2f2e007a009c25d002300540428087000a028400a850d09d6058c02b90db31920d741d190188017067c001c805002a000c01a801c8007002c0838309003a02dc013800302d205ec04483b51f8e004a001c015000a002c0838309000600dc21e80110046005c2bd854d0052011c0b5923e805315ec2a68895262a03f491f402380463162008c0290021005e01b8016804f005400180270039002e00a8005006e000c0058309005a00c40448083056a1d82018c037000600b400b800b061205ec00182f9177607f42bd402d9846036417c8bae8017006c01680030016008c0b58029afe2021a013c03b0009002e01680030016008e08c80888017005418d801d0016001404380bb00ae04b400981bb0e220d7402c401380c60132005c0f101e612d4005400f802a00a2005c015005a000c17c801d016e300c00988bb0051000e005800f0612006c0788003011237740bd80570046009c01881a71886) (q (ReplayFast.packedGroup 2 0x340b182ef00e25e8c00c400d8222005408b802b034e001c0048047037606a40288058800f001c00082e1007100260048003002a0d7408b8001001a003c17780ca801f005408b80050002046c11a8024801b00540028163022218cc0e64009876a005408b800502c6001c000800d01ca034407b84230102) (ReplayFast.packedGroup 0 0x5800105ce00540008005022e002401581b5000e03b400180f30846)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36269 : (runProg 6 (evenMask 217) (s36269,get4 s36269 0) p36269).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4117 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4133 := (m.poolC true [19, 28] [2] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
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
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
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
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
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
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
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
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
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
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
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
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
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
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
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
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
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
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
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
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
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
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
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
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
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
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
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
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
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
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h64 h76 h84 h90 h93 h100 h103 h104 h116 h117 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u103 (R u71 Z322 71) 103)
  have u69 := (R u103 (R u71 Z326 71) 103)
  have u67 := (R u103 (R u71 Z329 71) 103)
  have u79 := (R u103 (R u71 Z331 71) 103)
  have u87 := (R u103 (R u71 Z332 71) 103)
  have u94 := (R u30 Z1500 30)
  have u39 := (R u103 Z1977 103)
  have u101 := (R u104 (R u103 (R u71 Z2007 71) 103) 104)
  have u99 := (R u104 (R u103 (R u71 Z2010 71) 103) 104)
  have u111 := (R u104 (R u103 (R u71 Z2012 71) 103) 104)
  have u119 := (R u104 (R u103 (R u71 Z2013 71) 103) 104)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u68 := (R (R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84) u100 100)
  have good : Claims4 f s36269 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4741 u76 76),Z6614,(R u1 Z3 1)⟩,⟨Z1032,Z5055,(R Z7300 u99 99),Z1032⟩,⟨Z2189,(R Z5372 u90 90),Z2189,Z2189⟩,⟨Z3317,Z5724,Z3317,Z3317⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),(R (R Z4820 u76 76) u93 93),(R (R Z6787 u68 68) u101 101),(R (R Z296 u69 69) u72 72)⟩,⟨(R u57 Z1242 57),(R (R Z5127 u84 84) u100 100),Z7584,(R u57 Z1242 57)⟩,⟨(R u126 Z2388 126),(R Z5447 u100 100),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3546,(R Z5828 u117 117),Z3546,Z3546⟩⟩,⟨⟨(R Z569 u28 28),(R Z4897 u76 76),Z6893,(R Z569 u28 28)⟩,⟨Z1572,(R (R Z5204 u90 90) u117 117),(R (R Z7806 u101 101) u116 116),Z1572⟩,⟨(R (R Z2663 u99 99) u116 116),(R Z5552 u93 93),(R (R Z2663 u99 99) u116 116),(R (R Z2663 u99 99) u116 116)⟩,⟨Z3775,(R Z6064 u28 28),Z3775,Z3775⟩⟩,⟨⟨Z782,(R (R Z4967 u93 93) u100 100),(R Z7097 u28 28),Z782⟩,⟨Z1834,Z5305,Z1834,Z1834⟩,⟨(R u121 Z2953 121),Z5640,(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨(R Z4121 u84 84),Z6360,(R Z4121 u84 84),(R Z4121 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4761 u76 76) u84 84),(R (R Z6704 u111 111) u116 116),(R u65 Z33 65)⟩,⟨(R u30 Z1084 30),(R Z5071 u84 84),(R Z7421 u116 116),(R u30 Z1084 30)⟩,⟨(R (R Z2241 u99 99) u111 111),(R Z5388 u90 90),(R (R Z2241 u99 99) u111 111),(R (R Z2241 u99 99) u111 111)⟩,⟨Z3355,Z5753,Z3355,Z3355⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4839 u76 76) u100 100),(R (R Z6811 u68 68) u99 99),(R u1 Z392 1)⟩,⟨Z1369,(R Z5146 u84 84),(R Z7628 u116 116),Z1369⟩,⟨Z2454,Z5482,Z2454,Z2454⟩,⟨Z3613,Z5856,Z3613,Z3613⟩⟩,⟨⟨(R (R (R Z649 u69 69) u79 79) u93 93),(R (R Z4917 u84 84) u117 117),(R Z6952 u99 99),(R (R (R Z649 u69 69) u79 79) u93 93)⟩,⟨Z1637,(R Z5227 u93 93),Z1637,Z1637⟩,⟨Z2680,(R (R Z5568 u93 93) u117 117),Z2680,Z2680⟩,⟨Z3809,(R Z6148 u101 101),Z3809,Z3809⟩⟩,⟨⟨(R u65 Z849 65),Z4984,(R Z7143 u116 116),(R u65 Z849 65)⟩,⟨(R u104 Z1962 104),(R Z5324 u90 90),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u57 Z3019 57),(R Z5669 u100 100),(R u57 Z3019 57),(R u57 Z3019 57)⟩,⟨Z4243,(R Z6412 u28 28),Z4243,Z4243⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4781 u76 76),(R Z6733 u68 68),(R u65 Z71 65)⟩,⟨(R Z1124 u94 94),(R (R Z5087 u84 84) u90 90),Z7490,(R Z1124 u94 94)⟩,⟨Z2257,(R (R Z5404 u90 90) u117 117),Z2257,Z2257⟩,⟨Z3424,Z5780,Z3424,Z3424⟩⟩,⟨⟨Z460,(R Z4860 u76 76),(R (R (R Z6842 u28 28) u68 68) u101 101),Z460⟩,⟨Z1392,(R Z5169 u84 84),(R (R Z7716 u99 99) u116 116),Z1392⟩,⟨(R u121 Z2535 121),(R Z5515 u93 93),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3666,(R Z5964 u68 68),Z3666,Z3666⟩⟩,⟨⟨Z687,(R Z4933 u117 117),(R Z7014 u116 116),Z687⟩,⟨Z1712,(R Z5249 u100 100),Z1712,Z1712⟩,⟨(R u126 Z2813 126),(R Z5585 u93 93),(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3854,(R Z6224 u111 111),Z3854,Z3854⟩⟩,⟨⟨Z909,Z5010,Z7204,Z909⟩,⟨(R u57 Z2095 57),(R (R Z5340 u90 90) u100 100),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3057 121),(R Z5685 u100 100),(R u121 Z3057 121),(R u121 Z3057 121)⟩,⟨(R Z4307 u90 90),(R Z6472 u101 101),(R Z4307 u90 90),(R Z4307 u90 90)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4797 u76 76) u90 90),(R Z6755 u68 68),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1193,(R (R Z5107 u84 84) u93 93),(R Z7527 u28 28),Z1193⟩,⟨(R (R Z2294 u76 76) u100 100),(R Z5420 u93 93),(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3489,Z5801,Z3489,Z3489⟩⟩,⟨⟨Z535,(R Z4876 u76 76),(R (R (R Z6867 u68 68) u99 99) u116 116),Z535⟩,⟨(R u62 (R u30 Z1507 30) 62),(R (R Z5187 u84 84) u117 117),(R (R (R Z7751 u28 28) u99 99) u111 111),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R Z2607 u116 116),(R (R Z5531 u93 93) u100 100),(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3725,(R (R Z6008 u68 68) u101 101),Z3725,Z3725⟩⟩,⟨⟨(R u7 Z720 7),(R Z4949 u90 90),Z7071,(R u7 Z720 7)⟩,⟨(R Z1761 u100 100),Z5275,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R (R (R Z2899 u40 40) u54 54) u64 64),(R Z5604 u117 117),(R (R (R Z2899 u40 40) u54 54) u64 64),(R (R (R Z2899 u40 40) u54 54) u64 64)⟩,⟨Z3885,Z6294,Z3885,Z3885⟩⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u87 87),Z5029,(R Z7253 u28 28),(R (R (R Z968 u67 67) u84 84) u87 87)⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R Z5356 u90 90) u100 100),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u126 Z3197 126),(R Z5701 u100 100),(R u126 Z3197 126),(R u126 Z3197 126)⟩,⟨Z4531,(R (R Z6544 u28 28) u99 99),Z4531,Z4531⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4745 u76 76),(R Z6638 u99 99),(R u1 Z10 1)⟩,⟨Z1047,(R (R Z5059 u84 84) u93 93),(R (R Z7355 u28 28) u99 99),Z1047⟩,⟨Z2200,(R Z5376 u90 90),Z2200,Z2200⟩,⟨Z3322,Z5729,Z3322,Z3322⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4824 u76 76) u93 93),(R Z6793 u68 68),(R u7 Z305 7)⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R Z5132 u84 84) u100 100),(R Z7589 u28 28),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u126 Z2394 126),(R Z5451 u100 100),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3568,(R Z5834 u117 117),Z3568,Z3568⟩⟩,⟨⟨Z599,(R Z4904 u84 84),(R Z6898 u111 111),Z599⟩,⟨Z1579,(R Z5208 u93 93),(R (R Z7827 u99 99) u111 111),Z1579⟩,⟨Z2668,(R Z5556 u93 93),Z2668,Z2668⟩,⟨Z3782,(R Z6092 u111 111),Z3782,Z3782⟩⟩,⟨⟨(R (R (R Z809 u72 72) u76 76) u79 79),(R Z4971 u93 93),Z7114,(R (R (R Z809 u72 72) u76 76) u79 79)⟩,⟨(R Z1844 u40 40),Z5311,(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u121 Z2957 121),(R Z5649 u117 117),(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨(R Z4131 u84 84),Z6370,(R Z4131 u84 84),(R Z4131 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4766 u76 76) u84 84),(R Z6713 u68 68),(R u1 Z37 1)⟩,⟨(R u30 Z1093 30),(R (R Z5075 u84 84) u90 90),(R Z7449 u28 28),(R u30 Z1093 30)⟩,⟨Z2245,(R Z5392 u90 90),Z2245,Z2245⟩,⟨Z3375,Z5762,Z3375,Z3375⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4843 u76 76) u100 100),(R (R Z6817 u68 68) u119 119),(R u65 Z421 65)⟩,⟨Z1374,(R Z5152 u84 84),(R Z7636 u99 99),Z1374⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),Z5494,(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩,⟨Z3642,Z5860,Z3642,Z3642⟩⟩,⟨⟨Z653,(R Z4921 u90 90),(R Z6969 u116 116),Z653⟩,⟨(R (R Z1654 u94 94) u128 128),(R (R Z5231 u93 93) u117 117),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2684,(R Z5572 u93 93),Z2684,Z2684⟩,⟨Z3824,Z6172,Z3824,Z3824⟩⟩,⟨⟨(R u65 Z856 65),Z4988,(R Z7167 u111 111),(R u65 Z856 65)⟩,⟨Z1969,(R (R (R Z5328 u90 90) u93 93) u100 100),Z1969,Z1969⟩,⟨(R u57 Z3029 57),(R Z5673 u100 100),(R u57 Z3029 57),(R u57 Z3029 57)⟩,⟨(R Z4261 u90 90),(R Z6424 u99 99),(R Z4261 u90 90),(R Z4261 u90 90)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z4785 u76 76) u90 90) u93 93),(R (R Z6738 u28 28) u68 68),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1132 7),(R Z5091 u84 84),(R Z7498 u111 111),(R u7 Z1132 7)⟩,⟨Z2261,(R (R Z5408 u90 90) u117 117),Z2261,Z2261⟩,⟨Z3433,Z5787,Z3433,Z3433⟩⟩,⟨⟨Z484,(R (R Z4864 u76 76) u117 117),(R (R (R Z6847 u28 28) u68 68) u119 119),Z484⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5173 u84 84),(R (R Z7734 u28 28) u99 99),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u121 Z2548 121),(R Z5519 u93 93),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3675,(R Z5974 u68 68),Z3675,Z3675⟩⟩,⟨⟨Z696,(R Z4937 u90 90),Z7040,Z696⟩,⟨Z1725,(R (R Z5254 u100 100) u117 117),Z1725,Z1725⟩,⟨(R Z2821 u117 117),(R Z5590 u100 100),(R Z2821 u117 117),(R Z2821 u117 117)⟩,⟨Z3861,Z6240,Z3861,Z3861⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5015,(R Z7212 u111 111),(R (R Z914 u84 84) u90 90)⟩,⟨(R u121 Z2119 121),(R Z5344 u90 90),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3071,(R (R Z5689 u100 100) u117 117),Z3071,Z3071⟩,⟨(R Z4371 u93 93),(R Z6496 u28 28),(R Z4371 u93 93),(R Z4371 u93 93)⟩⟩⟩,⟨⟨⟨Z247,(R Z4802 u76 76),(R (R Z6761 u68 68) u111 111),Z247⟩,⟨Z1201,(R (R (R Z5111 u84 84) u93 93) u117 117),Z7542,Z1201⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5424 u93 93),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3503,Z5810,Z3503,Z3503⟩⟩,⟨⟨(R (R (R Z544 u67 67) u76 76) u79 79),(R Z4882 u76 76),(R (R Z6879 u68 68) u116 116),(R (R (R Z544 u67 67) u76 76) u79 79)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z5192 u84 84),(R (R (R Z7757 u28 28) u101 101) u116 116),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R Z2612 u116 116),(R (R Z5538 u93 93) u117 117),(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3738,(R (R Z6024 u68 68) u116 116),Z3738,Z3738⟩⟩,⟨⟨Z758,(R Z4954 u100 100),Z7078,Z758⟩,⟨Z1773,Z5280,Z1773,Z1773⟩,⟨(R (R (R Z2926 u116 116) u119 119) u128 128),Z5610,(R (R (R Z2926 u116 116) u119 119) u128 128),(R (R (R Z2926 u116 116) u119 119) u128 128)⟩,⟨(R (R Z3995 u76 76) u93 93),(R Z6310 u28 28),(R (R Z3995 u76 76) u93 93),(R (R Z3995 u76 76) u93 93)⟩⟩,⟨⟨Z974,Z5037,Z7261,Z974⟩,⟨Z2166,(R (R Z5360 u90 90) u100 100),Z2166,Z2166⟩,⟨(R u126 Z3207 126),(R Z5705 u100 100),(R u126 Z3207 126),(R u126 Z3207 126)⟩,⟨Z4671,(R Z6556 u28 28),Z4671,Z4671⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4749 u76 76),(R (R Z6650 u99 99) u119 119),(R u1 Z16 1)⟩,⟨(R (R (R Z1074 u69 69) u93 93) u117 117),(R Z5063 u84 84),Z7398,(R (R (R Z1074 u69 69) u93 93) u117 117)⟩,⟨Z2212,(R Z5380 u90 90),Z2212,Z2212⟩,⟨Z3333,Z5741,Z3333,Z3333⟩⟩,⟨⟨(R u7 Z335 7),(R Z4831 u76 76),(R Z6798 u68 68),(R u7 Z335 7)⟩,⟨(R u30 Z1305 30),(R (R Z5136 u84 84) u100 100),(R (R Z7594 u28 28) u111 111),(R u30 Z1305 30)⟩,⟨Z2405,Z5458,Z2405,Z2405⟩,⟨Z3574,Z5841,Z3574,Z3574⟩⟩,⟨⟨Z609,(R Z4908 u84 84),Z6905,Z609⟩,⟨(R (R (R Z1603 u79 79) u87 87) u93 93),Z5216,(R (R Z7837 u101 101) u111 111),(R (R (R Z1603 u79 79) u87 87) u93 93)⟩,⟨Z2672,(R Z5560 u93 93),Z2672,Z2672⟩,⟨Z3787,Z6112,Z3787,Z3787⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4975 u93 93) u117 117),(R Z7126 u116 116),(R u1 Z817 1)⟩,⟨(R Z1897 u39 39),(R Z5316 u90 90),(R Z1897 u39 39),(R Z1897 u39 39)⟩,⟨(R u121 Z2961 121),(R (R Z5659 u100 100) u117 117),(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨(R Z4163 u84 84),Z6386,(R Z4163 u84 84),(R Z4163 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4771 u76 76),(R Z6718 u68 68),(R u1 Z41 1)⟩,⟨Z1106,(R (R Z5079 u84 84) u90 90),(R Z7459 u116 116),Z1106⟩,⟨Z2249,(R Z5396 u90 90),Z2249,Z2249⟩,⟨Z3384,Z5768,Z3384,Z3384⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4848 u76 76) u100 100),(R (R Z6829 u28 28) u68 68),(R u65 Z428 65)⟩,⟨Z1379,(R Z5157 u84 84),(R (R Z7645 u28 28) u99 99),Z1379⟩,⟨Z2493,Z5502,Z2493,Z2493⟩,⟨Z3649,(R Z5865 u117 117),Z3649,Z3649⟩⟩,⟨⟨(R u30 Z660 30),(R Z4925 u100 100),(R Z6985 u99 99),(R u30 Z660 30)⟩,⟨Z1659,(R Z5235 u100 100),Z1659,Z1659⟩,⟨Z2735,(R Z5576 u93 93),Z2735,Z2735⟩,⟨Z3828,Z6184,Z3828,Z3828⟩⟩,⟨⟨Z875,(R Z4995 u100 100),Z7188,Z875⟩,⟨(R u104 (R u103 Z2064 103) 104),(R (R Z5332 u90 90) u93 93),(R u104 (R u103 Z2064 103) 104),(R u104 (R u103 Z2064 103) 104)⟩,⟨(R u57 Z3033 57),(R Z5677 u100 100),(R u57 Z3033 57),(R u57 Z3033 57)⟩,⟨(R Z4275 u90 90),(R Z6442 u116 116),(R Z4275 u90 90),(R Z4275 u90 90)⟩⟩⟩,⟨⟨⟨Z158,(R (R Z4789 u76 76) u90 90),(R Z6744 u68 68),Z158⟩,⟨(R u7 Z1141 7),(R (R Z5098 u84 84) u117 117),Z7508,(R u7 Z1141 7)⟩,⟨Z2271,(R (R Z5412 u90 90) u117 117),Z2271,Z2271⟩,⟨Z3443,(R Z5792 u117 117),Z3443,Z3443⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4868 u76 76),(R (R Z6853 u68 68) u111 111),(R (R Z490 u76 76) u90 90)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5179 u84 84) u117 117),(R (R Z7740 u28 28) u119 119),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2576,(R (R Z5523 u93 93) u100 100),Z2576,Z2576⟩,⟨Z3710,(R Z5988 u68 68),Z3710,Z3710⟩⟩,⟨⟨(R Z703 u94 94),(R Z4941 u90 90),Z7045,(R Z703 u94 94)⟩,⟨Z1744,Z5258,Z1744,Z1744⟩,⟨Z2834,(R (R Z5594 u100 100) u117 117),Z2834,Z2834⟩,⟨Z3866,(R Z6254 u28 28),Z3866,Z3866⟩⟩,⟨⟨Z938,Z5019,Z7223,Z938⟩,⟨(R u121 Z2126 121),(R (R Z5348 u90 90) u117 117),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z5693 u100 100),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩,⟨(R Z4391 u93 93),(R Z6512 u101 101),(R Z4391 u93 93),(R Z4391 u93 93)⟩⟩⟩,⟨⟨⟨Z269,(R Z4812 u76 76),(R (R Z6777 u68 68) u116 116),Z269⟩,⟨Z1207,(R (R Z5115 u84 84) u100 100),(R (R Z7550 u99 99) u116 116),Z1207⟩,⟨(R (R Z2342 u101 101) u111 111),(R Z5428 u93 93),(R (R Z2342 u101 101) u111 111),(R (R Z2342 u101 101) u111 111)⟩,⟨Z3517,Z5816,Z3517,Z3517⟩⟩,⟨⟨Z550,(R Z4886 u76 76),Z6885,Z550⟩,⟨(R u62 (R u30 Z1520 30) 62),(R (R Z5196 u90 90) u100 100),(R (R (R Z7768 u28 28) u116 116) u119 119),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2620,(R Z5542 u93 93),Z2620,Z2620⟩,⟨Z3757,Z6040,Z3757,Z3757⟩⟩,⟨⟨Z771,Z4958,Z7084,Z771⟩,⟨Z1820,Z5290,Z1820,Z1820⟩,⟨(R u57 Z2945 57),Z5631,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z4055,(R Z6328 u101 101),Z4055,Z4055⟩⟩,⟨⟨Z982,Z5041,(R Z7274 u99 99),Z982⟩,⟨Z2175,(R Z5364 u90 90),Z2175,Z2175⟩,⟨(R (R Z3232 u61 61) u64 64),Z5710,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩,⟨(R (R Z4733 u76 76) u84 84),(R (R Z6566 u28 28) u119 119),(R (R Z4733 u76 76) u84 84),(R (R Z4733 u76 76) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4754 u76 76) u84 84) u93 93),(R (R Z6672 u101 101) u119 119),(R u65 Z22 65)⟩,⟨(R u30 Z1078 30),(R Z5067 u84 84),(R Z7409 u116 116),(R u30 Z1078 30)⟩,⟨(R (R Z2237 u99 99) u111 111),(R Z5384 u90 90),(R (R Z2237 u99 99) u111 111),(R (R Z2237 u99 99) u111 111)⟩,⟨Z3341,(R Z5747 u117 117),Z3341,Z3341⟩⟩,⟨⟨(R u7 Z340 7),(R Z4835 u76 76),(R (R Z6804 u68 68) u116 116),(R u7 Z340 7)⟩,⟨(R Z1363 u28 28),(R Z5142 u84 84),(R Z7603 u116 116),(R Z1363 u28 28)⟩,⟨Z2417,Z5471,Z2417,Z2417⟩,⟨Z3603,Z5852,Z3603,Z3603⟩⟩,⟨⟨Z623,(R Z4913 u84 84),(R Z6925 u99 99),Z623⟩,⟨(R u30 Z1609 30),(R (R Z5223 u93 93) u100 100),(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨Z2676,(R Z5564 u93 93),Z2676,Z2676⟩,⟨Z3803,Z6124,Z3803,Z3803⟩⟩,⟨⟨(R u65 Z840 65),(R Z4979 u100 100),(R Z7133 u28 28),(R u65 Z840 65)⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),(R Z5320 u90 90),(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z5665 u100 100),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,⟨(R Z4199 u93 93),(R Z6400 u119 119),(R Z4199 u93 93),(R Z4199 u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4776 u76 76),(R Z6723 u68 68),(R u65 Z67 65)⟩,⟨Z1115,(R (R Z5083 u84 84) u90 90),(R (R Z7472 u99 99) u116 116),Z1115⟩,⟨Z2253,(R Z5400 u90 90),Z2253,Z2253⟩,⟨Z3390,Z5773,Z3390,Z3390⟩⟩,⟨⟨Z452,(R Z4853 u76 76),(R (R Z6837 u68 68) u116 116),Z452⟩,⟨Z1388,(R Z5164 u84 84),(R (R Z7690 u28 28) u99 99),Z1388⟩,⟨Z2507,(R Z5511 u93 93),Z2507,Z2507⟩,⟨Z3656,(R Z5871 u117 117),Z3656,Z3656⟩⟩,⟨⟨Z679,Z4929,(R (R Z6994 u28 28) u99 99),Z679⟩,⟨(R u1 Z1674 1),Z5244,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R Z2744 u54 54) u61 61),(R (R Z5581 u93 93) u117 117),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3833,Z6200,Z3833,Z3833⟩⟩,⟨⟨Z885,(R Z5000 u100 100),Z7198,Z885⟩,⟨(R u57 Z2086 57),(R (R (R Z5336 u90 90) u93 93) u117 117),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z3047 121),(R Z5681 u100 100),(R u121 Z3047 121),(R u121 Z3047 121)⟩,⟨(R Z4295 u90 90),(R Z6454 u28 28),(R Z4295 u90 90),(R Z4295 u90 90)⟩⟩⟩,⟨⟨⟨Z162,(R (R Z4793 u76 76) u90 90),(R Z6750 u68 68),Z162⟩,⟨(R u7 Z1148 7),(R (R (R Z5103 u84 84) u93 93) u100 100),Z7518,(R u7 Z1148 7)⟩,⟨(R (R Z2290 u76 76) u100 100),(R Z5416 u90 90),(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨Z3469,Z5797,Z3469,Z3469⟩⟩,⟨⟨Z503,(R (R Z4872 u76 76) u117 117),(R (R Z6860 u68 68) u111 111),Z503⟩,⟨Z1458,(R (R Z5183 u84 84) u117 117),(R (R Z7746 u28 28) u116 116),Z1458⟩,⟨(R (R Z2586 u54 54) u58 58),(R (R Z5527 u93 93) u100 100),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3716,(R Z5998 u68 68),Z3716,Z3716⟩⟩,⟨⟨(R u7 Z713 7),(R Z4945 u90 90),(R Z7058 u28 28),(R u7 Z713 7)⟩,⟨Z1757,Z5267,Z1757,Z1757⟩,⟨(R Z2848 u39 39),Z5599,(R Z2848 u39 39),(R Z2848 u39 39)⟩,⟨Z3881,(R Z6272 u101 101),Z3881,Z3881⟩⟩,⟨⟨Z958,Z5024,Z7244,Z958⟩,⟨Z2145,(R (R Z5352 u90 90) u100 100),Z2145,Z2145⟩,⟨(R Z3120 u128 128),(R Z5697 u100 100),(R Z3120 u128 128),(R Z3120 u128 128)⟩,⟨(R Z4411 u93 93),(R Z6534 u28 28),(R Z4411 u93 93),(R Z4411 u93 93)⟩⟩⟩,⟨⟨⟨Z292,(R (R Z4816 u76 76) u93 93),(R (R Z6783 u28 28) u68 68),Z292⟩,⟨(R (R (R Z1233 u72 72) u84 84) u87 87),(R Z5122 u84 84),(R (R Z7566 u116 116) u119 119),(R (R (R Z1233 u72 72) u84 84) u87 87)⟩,⟨(R u126 Z2380 126),Z5434,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3525,Z5820,Z3525,Z3525⟩⟩,⟨⟨Z557,(R Z4892 u76 76),Z6889,Z557⟩,⟨Z1557,(R Z5200 u90 90),(R Z7792 u116 116),Z1557⟩,⟨Z2635,(R Z5548 u93 93),Z2635,Z2635⟩,⟨Z3761,Z6052,Z3761,Z3761⟩⟩,⟨⟨Z776,(R Z4962 u117 117),(R Z7092 u111 111),Z776⟩,⟨Z1827,Z5300,Z1827,Z1827⟩,⟨(R u121 Z2949 121),Z5635,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨Z4083,(R Z6348 u119 119),Z4083,Z4083⟩⟩,⟨⟨(R Z994 u28 28),(R Z5051 u117 117),(R Z7287 u111 111),(R Z994 u28 28)⟩,⟨Z2185,(R Z5368 u90 90),Z2185,Z2185⟩,⟨(R (R (R Z3258 u111 111) u119 119) u128 128),Z5717,(R (R (R Z3258 u111 111) u119 119) u128 128),(R (R (R Z3258 u111 111) u119 119) u128 128)⟩,⟨(R (R Z4737 u76 76) u93 93),(R Z6592 u111 111),(R (R Z4737 u76 76) u93 93),(R (R Z4737 u76 76) u93 93)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4742 u76 76),(R Z6622 u116 116),(R u1 Z5 1)⟩,⟨Z1038,Z5056,Z7316,Z1038⟩,⟨Z2194,(R Z5373 u90 90),Z2194,Z2194⟩,⟨Z3318,Z5725,Z3318,Z3318⟩⟩,⟨⟨(R (R Z297 u69 69) u72 72),(R (R Z4821 u76 76) u93 93),(R Z6789 u68 68),(R (R Z297 u69 69) u72 72)⟩,⟨(R u57 Z1248 57),(R (R Z5128 u84 84) u100 100),(R Z7585 u111 111),(R u57 Z1248 57)⟩,⟨(R u126 Z2390 126),(R Z5448 u100 100),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3547,Z5829,Z3547,Z3547⟩⟩,⟨⟨(R Z570 u28 28),(R (R Z4900 u76 76) u117 117),(R Z6894 u99 99),(R Z570 u28 28)⟩,⟨Z1574,(R Z5205 u90 90),(R Z7812 u111 111),Z1574⟩,⟨(R (R (R Z2664 u99 99) u116 116) u119 119),(R Z5553 u93 93),(R (R (R Z2664 u99 99) u116 116) u119 119),(R (R (R Z2664 u99 99) u116 116) u119 119)⟩,⟨Z3776,Z6068,Z3776,Z3776⟩⟩,⟨⟨Z800,(R Z4968 u93 93),Z7103,Z800⟩,⟨Z1838,Z5306,Z1838,Z1838⟩,⟨(R u121 Z2954 121),Z5642,(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨(R Z4123 u84 84),(R Z6362 u28 28),(R Z4123 u84 84),(R Z4123 u84 84)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z4762 u76 76) u84 84),(R (R Z6708 u111 111) u119 119),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u30 Z1087 30),(R Z5072 u84 84),(R Z7444 u28 28),(R u30 Z1087 30)⟩,⟨Z2242,(R Z5389 u90 90),Z2242,Z2242⟩,⟨Z3359,Z5754,Z3359,Z3359⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4840 u76 76) u100 100),(R Z6814 u68 68),(R u1 Z398 1)⟩,⟨Z1370,(R Z5149 u84 84),(R (R Z7630 u111 111) u116 116),Z1370⟩,⟨Z2461,Z5485,Z2461,Z2461⟩,⟨Z3618,(R Z5857 u117 117),Z3618,Z3618⟩⟩,⟨⟨(R (R Z650 u69 69) u93 93),(R Z4918 u84 84),Z6955,(R (R Z650 u69 69) u93 93)⟩,⟨Z1638,(R Z5228 u93 93),Z1638,Z1638⟩,⟨Z2681,(R Z5569 u93 93),Z2681,Z2681⟩,⟨Z3820,(R Z6162 u116 116),Z3820,Z3820⟩⟩,⟨⟨(R u65 Z851 65),Z4985,(R Z7150 u116 116),(R u65 Z851 65)⟩,⟨(R u104 Z1963 104),(R Z5325 u90 90),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u57 Z3020 57),(R Z5670 u100 100),(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨Z4251,Z6416,Z4251,Z4251⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4782 u76 76),(R Z6734 u68 68),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1126 u94 94),(R (R Z5088 u84 84) u93 93),(R Z7491 u28 28),(R Z1126 u94 94)⟩,⟨Z2258,(R Z5405 u90 90),Z2258,Z2258⟩,⟨Z3425,Z5782,Z3425,Z3425⟩⟩,⟨⟨Z461,(R Z4861 u76 76),(R (R Z6844 u28 28) u68 68),Z461⟩,⟨Z1393,(R Z5170 u84 84),(R Z7727 u111 111),Z1393⟩,⟨(R u121 Z2541 121),(R Z5516 u93 93),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3671,(R Z5968 u68 68),Z3671,Z3671⟩⟩,⟨⟨Z689,Z4934,(R Z7031 u111 111),Z689⟩,⟨Z1713,(R Z5250 u100 100),Z1713,Z1713⟩,⟨(R u126 Z2815 126),(R Z5586 u93 93),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3858,(R Z6226 u116 116),Z3858,Z3858⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5011,(R Z7205 u28 28),(R (R Z911 u84 84) u90 90)⟩,⟨(R u121 Z2112 121),(R Z5341 u90 90),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z3058 121),(R Z5686 u100 100),(R u121 Z3058 121),(R u121 Z3058 121)⟩,⟨(R Z4311 u90 90),(R Z6484 u111 111),(R Z4311 u90 90),(R Z4311 u90 90)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4798 u76 76) u90 90),(R Z6756 u68 68),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1195,(R (R Z5108 u84 84) u93 93),(R (R Z7529 u28 28) u116 116),Z1195⟩,⟨Z2295,(R Z5421 u93 93),Z2295,Z2295⟩,⟨Z3491,Z5804,Z3491,Z3491⟩⟩,⟨⟨(R (R (R Z540 u67 67) u76 76) u79 79),(R Z4877 u76 76),(R (R (R Z6868 u68 68) u99 99) u119 119),(R (R (R Z540 u67 67) u76 76) u79 79)⟩,⟨(R u62 (R u30 Z1509 30) 62),(R (R Z5189 u84 84) u117 117),(R (R (R Z7752 u28 28) u99 99) u116 116),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R Z2608 u116 116),(R Z5532 u93 93),(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3733,(R Z6016 u68 68),Z3733,Z3733⟩⟩,⟨⟨(R u7 Z722 7),(R Z4950 u90 90),(R Z7072 u28 28),(R u7 Z722 7)⟩,⟨(R Z1762 u100 100),Z5277,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R (R Z2900 u54 54) u64 64),Z5605,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩,⟨Z3886,Z6300,Z3886,Z3886⟩⟩,⟨⟨(R (R Z969 u67 67) u87 87),Z5033,(R (R Z7254 u28 28) u111 111),(R (R Z969 u67 67) u87 87)⟩,⟨(R (R Z2162 u46 46) u58 58),(R (R Z5357 u90 90) u100 100),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u126 Z3198 126),(R (R Z5702 u100 100) u117 117),(R u126 Z3198 126),(R u126 Z3198 126)⟩,⟨(R Z4539 u117 117),(R (R Z6546 u28 28) u101 101),(R Z4539 u117 117),(R Z4539 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4746 u76 76),(R (R Z6644 u99 99) u111 111),(R u1 Z13 1)⟩,⟨Z1049,(R Z5060 u84 84),(R Z7358 u28 28),Z1049⟩,⟨Z2202,(R Z5377 u90 90),Z2202,Z2202⟩,⟨Z3323,Z5731,Z3323,Z3323⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4825 u76 76) u93 93),(R Z6794 u68 68),(R u7 Z308 7)⟩,⟨(R u30 Z1293 30),(R (R Z5133 u84 84) u100 100),(R (R Z7590 u28 28) u99 99),(R u30 Z1293 30)⟩,⟨Z2396,(R Z5452 u100 100),Z2396,Z2396⟩,⟨Z3569,Z5836,Z3569,Z3569⟩⟩,⟨⟨Z603,(R (R Z4905 u84 84) u90 90),(R Z6899 u116 116),Z603⟩,⟨Z1586,(R Z5210 u100 100),(R (R Z7828 u99 99) u116 116),Z1586⟩,⟨Z2669,(R Z5557 u93 93),Z2669,Z2669⟩,⟨Z3783,(R Z6094 u116 116),Z3783,Z3783⟩⟩,⟨⟨(R (R Z810 u72 72) u76 76),(R Z4972 u93 93),(R Z7116 u116 116),(R (R Z810 u72 72) u76 76)⟩,⟨Z1876,(R (R Z5313 u90 90) u93 93),Z1876,Z1876⟩,⟨(R u121 Z2958 121),Z5652,(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨(R (R Z4133 u84 84) u93 93),(R Z6374 u99 99),(R (R Z4133 u84 84) u93 93),(R (R Z4133 u84 84) u93 93)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4767 u76 76) u84 84),(R Z6715 u68 68),(R u1 Z38 1)⟩,⟨(R Z1099 u54 54),(R (R (R Z5076 u84 84) u90 90) u100 100),(R (R Z7450 u28 28) u111 111),(R Z1099 u54 54)⟩,⟨Z2246,(R (R Z5393 u90 90) u117 117),Z2246,Z2246⟩,⟨Z3376,(R Z5764 u117 117),Z3376,Z3376⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4845 u76 76) u100 100) u117 117),(R Z6818 u68 68),(R u65 Z422 65)⟩,⟨Z1375,(R Z5154 u84 84),Z7639,Z1375⟩,⟨(R (R Z2479 u40 40) u64 64),Z5496,(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩,⟨Z3644,Z5861,Z3644,Z3644⟩⟩,⟨⟨Z654,Z4922,(R Z6975 u99 99),Z654⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z5232 u93 93),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2685,(R (R Z5573 u93 93) u117 117),Z2685,Z2685⟩,⟨Z3825,Z6176,Z3825,Z3825⟩⟩,⟨⟨Z859,Z4989,(R Z7168 u116 116),Z859⟩,⟨(R Z1975 u101 101),(R (R Z5329 u90 90) u93 93),(R Z1975 u101 101),(R Z1975 u101 101)⟩,⟨(R u57 Z3030 57),(R Z5674 u100 100),(R u57 Z3030 57),(R u57 Z3030 57)⟩,⟨(R Z4263 u90 90),(R Z6428 u101 101),(R Z4263 u90 90),(R Z4263 u90 90)⟩⟩⟩,⟨⟨⟨Z155,(R (R Z4786 u76 76) u90 90),(R Z6739 u68 68),Z155⟩,⟨(R u7 Z1135 7),(R Z5094 u84 84),(R Z7499 u116 116),(R u7 Z1135 7)⟩,⟨Z2262,(R Z5409 u90 90),Z2262,Z2262⟩,⟨Z3434,Z5788,Z3434,Z3434⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4865 u76 76),(R Z6848 u68 68),(R (R Z487 u76 76) u90 90)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5176 u84 84),(R Z7737 u28 28),(R (R Z1443 u76 76) u90 90)⟩,⟨(R Z2556 u117 117),(R Z5520 u93 93),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3677,(R Z5976 u68 68),Z3677,Z3677⟩⟩,⟨⟨(R Z699 u94 94),(R (R Z4938 u90 90) u93 93),Z7042,(R Z699 u94 94)⟩,⟨Z1726,(R Z5255 u100 100),Z1726,Z1726⟩,⟨Z2826,(R Z5591 u100 100),Z2826,Z2826⟩,⟨Z3862,Z6244,Z3862,Z3862⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z5016,(R Z7213 u116 116),(R (R Z916 u84 84) u90 90)⟩,⟨(R u121 Z2121 121),(R Z5345 u90 90),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z5690 u100 100),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩,⟨(R Z4379 u93 93),Z6500,(R Z4379 u93 93),(R Z4379 u93 93)⟩⟩⟩,⟨⟨⟨Z262,(R Z4803 u76 76),(R (R Z6762 u68 68) u116 116),Z262⟩,⟨Z1203,(R (R Z5112 u84 84) u93 93),(R Z7543 u111 111),Z1203⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5425 u93 93),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3505,(R Z5812 u117 117),Z3505,Z3505⟩⟩,⟨⟨(R (R Z545 u67 67) u79 79),(R Z4883 u76 76),(R (R (R Z6881 u68 68) u111 111) u116 116),(R (R Z545 u67 67) u79 79)⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z5193 u90 90),(R (R Z7763 u28 28) u111 111),(R u62 (R u30 Z1516 30) 62)⟩,⟨Z2613,(R Z5539 u93 93),Z2613,Z2613⟩,⟨Z3739,(R (R Z6028 u68 68) u119 119),Z3739,Z3739⟩⟩,⟨⟨Z762,Z4955,(R Z7079 u111 111),Z762⟩,⟨(R Z1787 u39 39),Z5283,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u57 Z2939 57),Z5615,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R Z3997 u76 76),(R Z6312 u28 28),(R Z3997 u76 76),(R Z3997 u76 76)⟩⟩,⟨⟨Z976,(R Z5038 u117 117),(R Z7263 u116 116),Z976⟩,⟨Z2167,(R (R Z5361 u90 90) u100 100),Z2167,Z2167⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),(R Z5706 u100 100),(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩,⟨(R Z4679 u117 117),(R (R Z6560 u28 28) u111 111),(R Z4679 u117 117),(R Z4679 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4750 u76 76),(R (R Z6652 u99 99) u119 119),(R u1 Z17 1)⟩,⟨(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117),(R Z5064 u84 84),Z7400,(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117)⟩,⟨Z2219,(R Z5381 u90 90),Z2219,Z2219⟩,⟨Z3335,Z5742,Z3335,Z3335⟩⟩,⟨⟨(R u7 Z336 7),(R Z4832 u76 76),(R (R Z6799 u68 68) u99 99),(R u7 Z336 7)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5137 u84 84) u100 100),(R (R Z7595 u28 28) u116 116),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2407,Z5463,Z2407,Z2407⟩,⟨Z3575,Z5842,Z3575,Z3575⟩⟩,⟨⟨Z615,(R (R Z4909 u84 84) u100 100),Z6906,Z615⟩,⟨(R (R (R Z1605 u79 79) u87 87) u93 93),Z5220,(R (R Z7849 u111 111) u116 116),(R (R (R Z1605 u79 79) u87 87) u93 93)⟩,⟨Z2673,(R Z5561 u93 93),Z2673,Z2673⟩,⟨Z3789,Z6114,Z3789,Z3789⟩⟩,⟨⟨(R u1 Z821 1),(R Z4976 u93 93),(R Z7128 u28 28),(R u1 Z821 1)⟩,⟨Z1924,(R Z5317 u90 90),Z1924,Z1924⟩,⟨(R u121 Z2962 121),(R Z5661 u100 100),(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨(R Z4167 u84 84),(R Z6392 u111 111),(R Z4167 u84 84),(R Z4167 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4772 u76 76) u100 100),(R Z6719 u68 68),(R u1 Z42 1)⟩,⟨Z1108,(R (R Z5080 u84 84) u90 90),(R Z7461 u99 99),Z1108⟩,⟨Z2250,(R Z5397 u90 90),Z2250,Z2250⟩,⟨Z3385,(R Z5770 u117 117),Z3385,Z3385⟩⟩,⟨⟨(R u65 Z431 65),(R Z4849 u76 76),(R (R Z6832 u68 68) u99 99),(R u65 Z431 65)⟩,⟨Z1381,(R Z5159 u84 84),(R Z7648 u28 28),Z1381⟩,⟨(R u104 Z2495 104),(R Z5505 u117 117),(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3651,Z5866,Z3651,Z3651⟩⟩,⟨⟨Z663,Z4926,Z6988,Z663⟩,⟨(R u1 Z1663 1),Z5237,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2740 u54 54) u61 61),(R (R Z5577 u93 93) u117 117),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3829,Z6188,Z3829,Z3829⟩⟩,⟨⟨Z877,(R Z4997 u100 100),Z7191,Z877⟩,⟨(R u104 Z2070 104),(R (R Z5333 u90 90) u93 93),(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R u57 Z3034 57),(R Z5678 u100 100),(R u57 Z3034 57),(R u57 Z3034 57)⟩,⟨(R Z4279 u90 90),(R Z6446 u119 119),(R Z4279 u90 90),(R Z4279 u90 90)⟩⟩⟩,⟨⟨⟨Z159,(R (R Z4790 u76 76) u90 90),(R (R Z6745 u68 68) u111 111),Z159⟩,⟨(R u7 Z1143 7),(R Z5099 u84 84),(R Z7510 u116 116),(R u7 Z1143 7)⟩,⟨Z2274,(R (R Z5413 u90 90) u117 117),Z2274,Z2274⟩,⟨Z3445,Z5794,Z3445,Z3445⟩⟩,⟨⟨(R Z491 u90 90),(R Z4869 u76 76),(R (R Z6854 u68 68) u116 116),(R Z491 u90 90)⟩,⟨(R u30 Z1449 30),(R Z5180 u84 84),(R (R Z7742 u28 28) u101 101),(R u30 Z1449 30)⟩,⟨(R (R Z2581 u54 54) u58 58),(R (R Z5524 u93 93) u100 100),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3712,(R (R Z5990 u28 28) u68 68),Z3712,Z3712⟩⟩,⟨⟨(R Z704 u94 94),(R Z4942 u90 90),Z7049,(R Z704 u94 94)⟩,⟨Z1746,Z5262,Z1746,Z1746⟩,⟨Z2836,(R Z5595 u100 100),Z2836,Z2836⟩,⟨Z3868,(R Z6256 u28 28),Z3868,Z3868⟩⟩,⟨⟨Z940,Z5020,(R Z7225 u116 116),Z940⟩,⟨(R u121 Z2128 121),(R Z5349 u90 90),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3107,(R (R Z5694 u100 100) u117 117),Z3107,Z3107⟩,⟨(R Z4399 u93 93),(R Z6524 u111 111),(R Z4399 u93 93),(R Z4399 u93 93)⟩⟩⟩,⟨⟨⟨Z270,(R (R Z4813 u76 76) u93 93),(R Z6779 u68 68),Z270⟩,⟨Z1223,(R Z5116 u84 84),(R Z7561 u111 111),Z1223⟩,⟨(R Z2346 u101 101),(R Z5429 u93 93),(R Z2346 u101 101),(R Z2346 u101 101)⟩,⟨Z3519,Z5817,Z3519,Z3519⟩⟩,⟨⟨Z551,(R Z4887 u76 76),Z6886,Z551⟩,⟨(R u30 Z1521 30),(R Z5197 u90 90),(R Z7769 u99 99),(R u30 Z1521 30)⟩,⟨Z2623,(R Z5543 u93 93),Z2623,Z2623⟩,⟨Z3758,Z6042,Z3758,Z3758⟩⟩,⟨⟨Z773,Z4959,(R Z7085 u28 28),Z773⟩,⟨Z1821,Z5292,Z1821,Z1821⟩,⟨(R u57 Z2946 57),Z5632,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R Z4059 u90 90),Z6336,(R Z4059 u90 90),(R Z4059 u90 90)⟩⟩,⟨⟨Z983,Z5046,(R (R Z7275 u99 99) u111 111),Z983⟩,⟨Z2177,(R Z5365 u90 90),Z2177,Z2177⟩,⟨(R (R Z3233 u61 61) u64 64),Z5714,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩,⟨(R Z4734 u76 76),(R (R Z6568 u28 28) u119 119),(R Z4734 u76 76),(R Z4734 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4755 u76 76) u84 84),(R Z6692 u111 111),(R u65 Z23 65)⟩,⟨Z1079,(R Z5068 u84 84),Z7412,Z1079⟩,⟨(R Z2238 u111 111),(R Z5385 u90 90),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3351,(R Z5749 u117 117),Z3351,Z3351⟩⟩,⟨⟨(R u7 Z342 7),(R Z4836 u76 76),(R (R Z6805 u68 68) u119 119),(R u7 Z342 7)⟩,⟨(R Z1364 u28 28),(R Z5143 u84 84),(R (R Z7615 u99 99) u111 111),(R Z1364 u28 28)⟩,⟨(R Z2425 u39 39),Z5476,(R Z2425 u39 39),(R Z2425 u39 39)⟩,⟨Z3609,(R Z5853 u117 117),Z3609,Z3609⟩⟩,⟨⟨Z625,(R Z4914 u84 84),(R Z6936 u28 28),Z625⟩,⟨Z1614,(R Z5224 u93 93),Z1614,Z1614⟩,⟨Z2677,(R Z5565 u93 93),Z2677,Z2677⟩,⟨Z3805,(R Z6130 u28 28),Z3805,Z3805⟩⟩,⟨⟨(R u65 Z843 65),Z4980,(R (R Z7134 u28 28) u111 111),(R u65 Z843 65)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5321 u90 90),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z5666 u100 100),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,⟨Z4211,Z6404,Z4211,Z4211⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4777 u76 76),(R (R Z6729 u68 68) u116 116),(R u65 Z68 65)⟩,⟨Z1118,(R (R (R Z5084 u84 84) u90 90) u117 117),(R Z7483 u111 111),Z1118⟩,⟨Z2254,(R Z5401 u90 90),Z2254,Z2254⟩,⟨Z3413,Z5777,Z3413,Z3413⟩⟩,⟨⟨Z453,(R Z4857 u76 76),(R (R Z6839 u28 28) u68 68),Z453⟩,⟨Z1389,(R Z5166 u84 84),(R Z7693 u28 28),Z1389⟩,⟨(R u57 Z2509 57),(R Z5512 u93 93),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3658,Z5872,Z3658,Z3658⟩⟩,⟨⟨Z680,Z4930,(R Z6997 u28 28),Z680⟩,⟨(R u65 Z1694 65),Z5246,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2745 u61 61),(R (R Z5582 u93 93) u117 117),(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3835,(R Z6208 u99 99),Z3835,Z3835⟩⟩,⟨⟨Z887,(R Z5001 u100 100),(R Z7200 u116 116),Z887⟩,⟨(R u57 Z2089 57),(R (R Z5337 u90 90) u93 93),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3048 121),(R Z5682 u100 100),(R u121 Z3048 121),(R u121 Z3048 121)⟩,⟨(R (R Z4299 u90 90) u117 117),(R Z6456 u28 28),(R (R Z4299 u90 90) u117 117),(R (R Z4299 u90 90) u117 117)⟩⟩⟩,⟨⟨⟨Z163,(R (R Z4794 u76 76) u90 90),(R Z6751 u68 68),Z163⟩,⟨(R u7 Z1149 7),(R (R Z5104 u84 84) u93 93),(R Z7520 u116 116),(R u7 Z1149 7)⟩,⟨(R Z2291 u76 76),(R Z5417 u90 90),(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3470,(R Z5798 u117 117),Z3470,Z3470⟩⟩,⟨⟨Z514,(R Z4873 u76 76),(R (R Z6861 u68 68) u116 116),Z514⟩,⟨Z1461,(R Z5184 u84 84),(R (R Z7747 u28 28) u119 119),Z1461⟩,⟨Z2592,(R (R (R Z5528 u93 93) u100 100) u117 117),Z2592,Z2592⟩,⟨Z3718,(R Z6000 u68 68),Z3718,Z3718⟩⟩,⟨⟨(R u7 Z714 7),(R Z4946 u90 90),(R Z7061 u99 99),(R u7 Z714 7)⟩,⟨Z1758,Z5268,Z1758,Z1758⟩,⟨(R Z2849 u39 39),Z5601,(R Z2849 u39 39),(R Z2849 u39 39)⟩,⟨Z3882,(R Z6284 u111 111),Z3882,Z3882⟩⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u87 87),Z5026,(R Z7248 u28 28),(R (R (R Z964 u67 67) u84 84) u87 87)⟩,⟨Z2151,(R (R Z5353 u90 90) u100 100),Z2151,Z2151⟩,⟨(R (R Z3123 u116 116) u128 128),(R (R Z5698 u100 100) u117 117),(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩,⟨(R Z4415 u93 93),(R Z6536 u28 28),(R Z4415 u93 93),(R Z4415 u93 93)⟩⟩⟩,⟨⟨⟨Z293,(R (R Z4817 u76 76) u93 93),(R Z6784 u68 68),Z293⟩,⟨(R (R Z1234 u72 72) u84 84),(R (R Z5123 u84 84) u117 117),(R Z7568 u28 28),(R (R Z1234 u72 72) u84 84)⟩,⟨(R u126 Z2382 126),(R Z5443 u100 100),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3528,Z5822,Z3528,Z3528⟩⟩,⟨⟨Z559,(R Z4893 u76 76),Z6890,Z559⟩,⟨Z1560,(R Z5201 u90 90),(R (R Z7794 u111 111) u116 116),Z1560⟩,⟨(R (R (R Z2660 u99 99) u116 116) u119 119),(R Z5549 u93 93),(R (R (R Z2660 u99 99) u116 116) u119 119),(R (R (R Z2660 u99 99) u116 116) u119 119)⟩,⟨Z3762,Z6056,Z3762,Z3762⟩⟩,⟨⟨Z777,Z4963,(R Z7093 u116 116),Z777⟩,⟨Z1828,Z5301,Z1828,Z1828⟩,⟨(R u121 Z2950 121),Z5636,(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨Z4091,Z6350,Z4091,Z4091⟩⟩,⟨⟨(R Z995 u28 28),(R Z5052 u117 117),(R Z7288 u116 116),(R Z995 u28 28)⟩,⟨Z2186,(R (R Z5369 u90 90) u117 117),Z2186,Z2186⟩,⟨(R (R Z3259 u119 119) u128 128),Z5719,(R (R Z3259 u119 119) u128 128),(R (R Z3259 u119 119) u128 128)⟩,⟨(R Z4738 u76 76),(R Z6596 u116 116),(R Z4738 u76 76),(R Z4738 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4743 u76 76),(R Z6628 u119 119),(R u1 Z6 1)⟩,⟨Z1044,(R (R Z5057 u84 84) u90 90),(R Z7322 u28 28),Z1044⟩,⟨Z2196,(R Z5374 u90 90),Z2196,Z2196⟩,⟨Z3319,Z5726,Z3319,Z3319⟩⟩,⟨⟨(R Z298 u69 69),(R (R (R Z4822 u76 76) u93 93) u117 117),(R (R Z6790 u68 68) u111 111),(R Z298 u69 69)⟩,⟨(R u121 Z1276 121),(R (R Z5130 u84 84) u100 100),(R Z7586 u116 116),(R u121 Z1276 121)⟩,⟨(R u126 Z2391 126),(R Z5449 u100 100),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3550,Z5831,Z3550,Z3550⟩⟩,⟨⟨(R Z571 u28 28),(R Z4901 u76 76),(R Z6895 u101 101),(R Z571 u28 28)⟩,⟨Z1577,(R Z5206 u90 90),(R Z7813 u116 116),Z1577⟩,⟨(R (R Z2665 u99 99) u119 119),(R Z5554 u93 93),(R (R Z2665 u99 99) u119 119),(R (R Z2665 u99 99) u119 119)⟩,⟨Z3778,(R Z6074 u99 99),Z3778,Z3778⟩⟩,⟨⟨(R (R (R Z805 u72 72) u76 76) u79 79),(R Z4969 u93 93),(R Z7104 u111 111),(R (R (R Z805 u72 72) u76 76) u79 79)⟩,⟨(R Z1839 u40 40),(R Z5308 u117 117),(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R u121 Z2955 121),Z5644,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R (R Z4125 u84 84) u90 90),(R Z6364 u28 28),(R (R Z4125 u84 84) u90 90),(R (R Z4125 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨Z35,(R (R (R Z4764 u76 76) u84 84) u117 117),(R (R Z6710 u116 116) u119 119),Z35⟩,⟨Z1088,(R (R Z5073 u84 84) u90 90),(R Z7445 u28 28),Z1088⟩,⟨Z2243,(R Z5390 u90 90),Z2243,Z2243⟩,⟨Z3372,Z5756,Z3372,Z3372⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4841 u76 76) u100 100),(R (R Z6815 u68 68) u111 111),(R u65 Z415 65)⟩,⟨Z1372,(R Z5150 u84 84),(R (R Z7631 u111 111) u119 119),Z1372⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),Z5487,(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,⟨Z3619,(R Z5858 u117 117),Z3619,Z3619⟩⟩,⟨⟨(R (R (R Z651 u69 69) u79 79) u93 93),(R Z4919 u84 84),(R Z6957 u116 116),(R (R (R Z651 u69 69) u79 79) u93 93)⟩,⟨Z1640,(R Z5229 u93 93),Z1640,Z1640⟩,⟨Z2682,(R Z5570 u93 93),Z2682,Z2682⟩,⟨Z3821,(R Z6164 u116 116),Z3821,Z3821⟩⟩,⟨⟨(R u65 Z853 65),Z4986,(R Z7154 u99 99),(R u65 Z853 65)⟩,⟨(R u104 Z1965 104),(R Z5326 u90 90),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u57 Z3021 57),(R Z5671 u100 100),(R u57 Z3021 57),(R u57 Z3021 57)⟩,⟨(R Z4255 u90 90),Z6420,(R Z4255 u90 90),(R Z4255 u90 90)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4783 u76 76),(R Z6735 u68 68),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1127 u94 94),(R Z5089 u84 84),(R Z7494 u99 99),(R Z1127 u94 94)⟩,⟨Z2259,(R Z5406 u90 90),Z2259,Z2259⟩,⟨Z3427,(R Z5783 u117 117),Z3427,Z3427⟩⟩,⟨⟨Z462,(R Z4862 u76 76),(R (R (R Z6845 u28 28) u68 68) u111 111),Z462⟩,⟨Z1427,(R Z5171 u84 84),(R Z7728 u116 116),Z1427⟩,⟨(R u121 Z2542 121),(R (R Z5517 u93 93) u117 117),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3672,(R Z5970 u68 68),Z3672,Z3672⟩⟩,⟨⟨Z691,Z4935,(R Z7032 u116 116),Z691⟩,⟨Z1723,(R Z5251 u100 100),Z1723,Z1723⟩,⟨(R u126 Z2816 126),(R Z5587 u100 100),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3859,(R Z6232 u119 119),Z3859,Z3859⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5012,Z7207,(R (R Z912 u84 84) u90 90)⟩,⟨(R u121 Z2115 121),(R Z5342 u90 90),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3059 121),(R Z5687 u100 100),(R u121 Z3059 121),(R u121 Z3059 121)⟩,⟨(R Z4315 u93 93),(R Z6486 u116 116),(R Z4315 u93 93),(R Z4315 u93 93)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4799 u76 76) u93 93),(R (R Z6757 u68 68) u99 99),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1197,(R (R Z5109 u84 84) u93 93),Z7535,Z1197⟩,⟨Z2306,(R Z5422 u93 93),Z2306,Z2306⟩,⟨Z3498,Z5805,Z3498,Z3498⟩⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u79 79),(R (R Z4879 u76 76) u117 117),(R (R (R Z6872 u68 68) u101 101) u116 116),(R (R (R Z541 u67 67) u76 76) u79 79)⟩,⟨(R u62 (R u30 Z1510 30) 62),(R Z5190 u84 84),(R (R (R Z7753 u28 28) u99 99) u119 119),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R Z2610 u116 116),(R Z5534 u93 93),(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3735,(R (R Z6020 u68 68) u111 111),Z3735,Z3735⟩⟩,⟨⟨(R u7 Z723 7),(R Z4951 u90 90),Z7074,(R u7 Z723 7)⟩,⟨Z1763,Z5278,Z1763,Z1763⟩,⟨(R (R (R Z2904 u40 40) u54 54) u64 64),Z5607,(R (R (R Z2904 u40 40) u54 54) u64 64),(R (R (R Z2904 u40 40) u54 54) u64 64)⟩,⟨(R Z3975 u76 76),Z6304,(R Z3975 u76 76),(R Z3975 u76 76)⟩⟩,⟨⟨Z971,Z5035,(R (R Z7255 u28 28) u116 116),Z971⟩,⟨Z2163,(R (R Z5358 u90 90) u100 100),Z2163,Z2163⟩,⟨(R u126 Z3204 126),(R (R Z5703 u100 100) u117 117),(R u126 Z3204 126),(R u126 Z3204 126)⟩,⟨Z4543,(R (R Z6548 u28 28) u101 101),Z4543,Z4543⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4747 u76 76) u117 117),(R (R Z6646 u99 99) u116 116),(R u1 Z14 1)⟩,⟨(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R Z5061 u84 84) u100 100),(R (R Z7360 u28 28) u116 116),(R (R (R Z1072 u69 69) u87 87) u117 117)⟩,⟨Z2207,(R (R Z5378 u90 90) u117 117),Z2207,Z2207⟩,⟨Z3326,Z5732,Z3326,Z3326⟩⟩,⟨⟨(R u7 Z314 7),(R Z4827 u76 76),(R Z6795 u68 68),(R u7 Z314 7)⟩,⟨(R u30 Z1294 30),(R (R (R Z5134 u84 84) u100 100) u117 117),(R (R Z7591 u28 28) u101 101),(R u30 Z1294 30)⟩,⟨Z2402,(R Z5453 u100 100),Z2402,Z2402⟩,⟨Z3570,Z5837,Z3570,Z3570⟩⟩,⟨⟨Z605,(R Z4906 u84 84),(R Z6900 u119 119),Z605⟩,⟨(R (R (R Z1600 u79 79) u87 87) u93 93),Z5212,(R (R (R Z7830 u99 99) u111 111) u116 116),(R (R (R Z1600 u79 79) u87 87) u93 93)⟩,⟨Z2670,(R Z5558 u93 93),Z2670,Z2670⟩,⟨Z3784,(R Z6100 u119 119),Z3784,Z3784⟩⟩,⟨⟨Z811,(R Z4973 u93 93),Z7120,Z811⟩,⟨Z1879,(R Z5314 u90 90),Z1879,Z1879⟩,⟨(R u121 Z2959 121),(R Z5654 u100 100),(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨(R (R Z4135 u84 84) u93 93),(R Z6376 u99 99),(R (R Z4135 u84 84) u93 93),(R (R Z4135 u84 84) u93 93)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4768 u76 76) u90 90),(R Z6716 u68 68),(R u1 Z39 1)⟩,⟨Z1103,(R (R Z5077 u84 84) u90 90),(R (R Z7451 u28 28) u116 116),Z1103⟩,⟨Z2247,(R Z5394 u90 90),Z2247,Z2247⟩,⟨Z3378,Z5765,Z3378,Z3378⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4846 u76 76) u100 100),(R (R Z6819 u28 28) u68 68),(R u65 Z424 65)⟩,⟨Z1376,(R Z5155 u84 84),(R Z7641 u116 116),Z1376⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),Z5497,(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,⟨Z3645,(R Z5863 u117 117),Z3645,Z3645⟩⟩,⟨⟨(R u30 Z655 30),(R Z4923 u93 93),Z6978,(R u30 Z655 30)⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5233 u93 93),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2686,(R Z5574 u93 93),Z2686,Z2686⟩,⟨Z3826,Z6178,Z3826,Z3826⟩⟩,⟨⟨Z864,(R Z4992 u100 100),(R (R Z7170 u111 111) u116 116),Z864⟩,⟨(R u104 (R u103 Z2058 103) 104),(R (R Z5330 u90 90) u93 93),(R u104 (R u103 Z2058 103) 104),(R u104 (R u103 Z2058 103) 104)⟩,⟨(R u57 Z3031 57),(R Z5675 u100 100),(R u57 Z3031 57),(R u57 Z3031 57)⟩,⟨(R (R Z4267 u90 90) u100 100),Z6436,(R (R Z4267 u90 90) u100 100),(R (R Z4267 u90 90) u100 100)⟩⟩⟩,⟨⟨⟨Z156,(R (R (R Z4787 u76 76) u90 90) u100 100),(R Z6740 u68 68),Z156⟩,⟨(R u7 Z1137 7),(R Z5096 u84 84),(R Z7500 u119 119),(R u7 Z1137 7)⟩,⟨Z2264,(R Z5410 u90 90),Z2264,Z2264⟩,⟨Z3437,Z5790,Z3437,Z3437⟩⟩,⟨⟨(R Z488 u76 76),(R Z4866 u76 76),(R (R Z6849 u68 68) u99 99),(R Z488 u76 76)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5177 u84 84),(R (R Z7738 u28 28) u111 111),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2560,(R (R Z5521 u93 93) u100 100),Z2560,Z2560⟩,⟨Z3707,(R Z5980 u68 68),Z3707,Z3707⟩⟩,⟨⟨(R Z701 u94 94),(R Z4939 u90 90),(R Z7043 u28 28),(R Z701 u94 94)⟩,⟨Z1729,(R Z5256 u100 100),Z1729,Z1729⟩,⟨Z2827,(R Z5592 u100 100),Z2827,Z2827⟩,⟨Z3863,Z6248,Z3863,Z3863⟩⟩,⟨⟨Z917,(R Z5017 u117 117),Z7216,Z917⟩,⟨(R u121 Z2123 121),(R Z5346 u90 90),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z5691 u100 100),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨(R Z4383 u93 93),(R Z6506 u99 99),(R Z4383 u93 93),(R Z4383 u93 93)⟩⟩⟩,⟨⟨⟨Z267,(R Z4805 u76 76),(R Z6764 u68 68),Z267⟩,⟨Z1205,(R (R Z5113 u84 84) u93 93),(R Z7544 u116 116),Z1205⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5426 u93 93),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3509,(R Z5813 u117 117),Z3509,Z3509⟩⟩,⟨⟨Z547,(R Z4884 u76 76),(R (R (R Z6883 u68 68) u116 116) u119 119),Z547⟩,⟨(R u62 (R u30 Z1518 30) 62),(R (R Z5194 u90 90) u93 93),(R (R Z7764 u28 28) u116 116),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2618,(R Z5540 u93 93),Z2618,Z2618⟩,⟨Z3754,Z6030,Z3754,Z3754⟩⟩,⟨⟨Z765,Z4956,(R Z7080 u116 116),Z765⟩,⟨(R Z1788 u39 39),Z5286,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u57 Z2940 57),Z5616,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R Z3999 u76 76),Z6316,(R Z3999 u76 76),(R Z3999 u76 76)⟩⟩,⟨⟨Z977,Z5039,Z7268,Z977⟩,⟨Z2171,(R (R Z5362 u90 90) u100 100),Z2171,Z2171⟩,⟨Z3211,(R Z5707 u100 100),Z3211,Z3211⟩,⟨Z4691,(R (R Z6562 u28 28) u116 116),Z4691,Z4691⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4751 u76 76) u84 84),(R (R Z6664 u101 101) u111 111),(R u1 Z18 1)⟩,⟨Z1076,(R Z5065 u84 84),Z7403,Z1076⟩,⟨Z2225,(R Z5382 u90 90),Z2225,Z2225⟩,⟨Z3337,Z5744,Z3337,Z3337⟩⟩,⟨⟨(R u7 Z337 7),(R Z4833 u76 76),(R Z6802 u68 68),(R u7 Z337 7)⟩,⟨Z1341,(R Z5138 u84 84),(R (R Z7596 u28 28) u119 119),Z1341⟩,⟨Z2411,Z5465,Z2411,Z2411⟩,⟨Z3579,Z5846,Z3579,Z3579⟩⟩,⟨⟨Z620,(R Z4910 u84 84),Z6913,Z620⟩,⟨Z1606,Z5221,(R (R Z7851 u116 116) u119 119),Z1606⟩,⟨Z2674,(R (R Z5562 u93 93) u117 117),Z2674,Z2674⟩,⟨Z3795,Z6116,Z3795,Z3795⟩⟩,⟨⟨(R u1 Z823 1),(R Z4977 u93 93),(R Z7129 u28 28),(R u1 Z823 1)⟩,⟨Z1931,(R Z5318 u90 90),Z1931,Z1931⟩,⟨(R u121 Z2963 121),(R Z5663 u100 100),(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨(R Z4187 u84 84),(R Z6394 u116 116),(R Z4187 u84 84),(R Z4187 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4774 u76 76),(R Z6720 u68 68),(R u1 Z44 1)⟩,⟨Z1112,(R (R Z5081 u84 84) u90 90),(R Z7466 u116 116),Z1112⟩,⟨Z2251,(R Z5398 u90 90),Z2251,Z2251⟩,⟨Z3386,Z5771,Z3386,Z3386⟩⟩,⟨⟨Z436,(R Z4850 u76 76),(R Z6835 u68 68),Z436⟩,⟨Z1384,(R Z5160 u84 84),(R (R Z7650 u28 28) u116 116),Z1384⟩,⟨(R u104 Z2498 104),(R (R Z5509 u93 93) u100 100),(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3653,Z5868,Z3653,Z3653⟩⟩,⟨⟨(R u30 Z664 30),Z4927,(R Z6990 u116 116),(R u30 Z664 30)⟩,⟨(R u1 Z1666 1),Z5241,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z5579 u93 93),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3830,(R Z6194 u28 28),Z3830,Z3830⟩⟩,⟨⟨Z879,(R (R Z4998 u100 100) u117 117),(R Z7192 u28 28),Z879⟩,⟨(R u104 (R (R Z2082 u72 72) u100 100) 104),(R (R Z5334 u90 90) u93 93),(R u104 (R (R Z2082 u72 72) u100 100) 104),(R u104 (R (R Z2082 u72 72) u100 100) 104)⟩,⟨(R u121 Z3045 121),(R Z5679 u100 100),(R u121 Z3045 121),(R u121 Z3045 121)⟩,⟨(R Z4283 u90 90),(R Z6448 u119 119),(R Z4283 u90 90),(R Z4283 u90 90)⟩⟩⟩,⟨⟨⟨Z160,(R (R Z4791 u76 76) u90 90),(R (R Z6746 u68 68) u116 116),Z160⟩,⟨(R u7 Z1145 7),(R Z5101 u84 84),(R Z7512 u28 28),(R u7 Z1145 7)⟩,⟨Z2280,(R (R Z5414 u90 90) u117 117),Z2280,Z2280⟩,⟨Z3446,Z5795,Z3446,Z3446⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4870 u76 76),(R (R Z6856 u68 68) u99 99),(R (R Z492 u76 76) u90 90)⟩,⟨(R u30 Z1450 30),(R Z5181 u84 84),(R Z7744 u28 28),(R u30 Z1450 30)⟩,⟨(R (R Z2582 u54 54) u58 58),(R (R Z5525 u93 93) u100 100),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3713,(R (R Z5992 u28 28) u68 68),Z3713,Z3713⟩⟩,⟨⟨(R u7 Z707 7),(R Z4943 u90 90),(R Z7050 u111 111),(R u7 Z707 7)⟩,⟨Z1755,Z5265,Z1755,Z1755⟩,⟨Z2838,(R Z5596 u100 100),Z2838,Z2838⟩,⟨Z3875,Z6260,Z3875,Z3875⟩⟩,⟨⟨Z942,Z5021,Z7227,Z942⟩,⟨Z2136,(R Z5350 u90 90),Z2136,Z2136⟩,⟨(R (R Z3118 u116 116) u128 128),(R Z5695 u100 100),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩,⟨(R Z4403 u93 93),(R Z6526 u116 116),(R Z4403 u93 93),(R Z4403 u93 93)⟩⟩⟩,⟨⟨⟨Z290,(R (R (R Z4814 u76 76) u93 93) u100 100),(R Z6780 u68 68),Z290⟩,⟨(R (R (R Z1229 u72 72) u84 84) u87 87),(R Z5120 u84 84),(R Z7562 u116 116),(R (R (R Z1229 u72 72) u84 84) u87 87)⟩,⟨(R (R Z2347 u101 101) u111 111),(R Z5431 u100 100),(R (R Z2347 u101 101) u111 111),(R (R Z2347 u101 101) u111 111)⟩,⟨Z3522,Z5818,Z3522,Z3522⟩⟩,⟨⟨Z553,(R Z4888 u76 76),Z6887,Z553⟩,⟨Z1553,(R Z5198 u90 90),(R Z7774 u116 116),Z1553⟩,⟨Z2632,(R Z5544 u93 93),Z2632,Z2632⟩,⟨Z3759,Z6046,Z3759,Z3759⟩⟩,⟨⟨Z774,Z4960,Z7087,Z774⟩,⟨Z1822,Z5296,Z1822,Z1822⟩,⟨(R u57 Z2947 57),Z5633,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R Z4067 u93 93),(R Z6340 u111 111),(R Z4067 u93 93),(R Z4067 u93 93)⟩⟩,⟨⟨Z986,Z5048,(R (R Z7276 u99 99) u116 116),Z986⟩,⟨Z2180,(R Z5366 u90 90),Z2180,Z2180⟩,⟨(R (R Z3234 u61 61) u64 64),Z5715,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩,⟨(R (R Z4735 u76 76) u90 90),(R Z6576 u99 99),(R (R Z4735 u76 76) u90 90),(R (R Z4735 u76 76) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z4756 u76 76) u84 84) u100 100),(R Z6694 u116 116),(R u65 Z31 65)⟩,⟨(R u30 Z1081 30),(R (R Z5069 u84 84) u117 117),(R Z7413 u28 28),(R u30 Z1081 30)⟩,⟨(R Z2239 u99 99),(R (R Z5386 u90 90) u117 117),(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨Z3352,Z5751,Z3352,Z3352⟩⟩,⟨⟨Z387,(R Z4837 u76 76),(R Z6807 u68 68),Z387⟩,⟨(R Z1365 u28 28),(R (R Z5144 u84 84) u117 117),(R (R Z7616 u99 99) u116 116),(R Z1365 u28 28)⟩,⟨(R Z2426 u39 39),Z5479,(R Z2426 u39 39),(R Z2426 u39 39)⟩,⟨Z3610,Z5854,Z3610,Z3610⟩⟩,⟨⟨(R (R (R Z646 u69 69) u79 79) u93 93),(R Z4915 u84 84),(R Z6939 u99 99),(R (R (R Z646 u69 69) u79 79) u93 93)⟩,⟨(R u30 Z1620 30),(R Z5225 u93 93),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨Z2678,(R Z5566 u93 93),Z2678,Z2678⟩,⟨Z3806,(R Z6132 u28 28),Z3806,Z3806⟩⟩,⟨⟨(R u65 Z845 65),Z4981,(R (R Z7135 u28 28) u116 116),(R u65 Z845 65)⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),(R Z5322 u90 90),(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z5667 u100 100),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,⟨Z4231,Z6408,Z4231,Z4231⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4778 u76 76),(R Z6731 u68 68),(R u65 Z69 65)⟩,⟨Z1121,(R (R Z5085 u84 84) u90 90),(R (R Z7486 u111 111) u116 116),Z1121⟩,⟨Z2255,(R Z5402 u90 90),Z2255,Z2255⟩,⟨Z3415,Z5778,Z3415,Z3415⟩⟩,⟨⟨Z456,(R Z4858 u76 76),(R (R Z6840 u28 28) u68 68),Z456⟩,⟨Z1390,(R Z5167 u84 84),(R (R Z7695 u28 28) u116 116),Z1390⟩,⟨(R u57 Z2512 57),(R Z5513 u93 93),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3661,(R Z5956 u68 68),Z3661,Z3661⟩⟩,⟨⟨Z682,Z4931,(R (R Z6999 u28 28) u116 116),Z682⟩,⟨(R u65 Z1695 65),(R Z5247 u100 100),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u126 Z2809 126),(R (R Z5583 u93 93) u117 117),(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3837,(R Z6212 u101 101),Z3837,Z3837⟩⟩,⟨⟨Z889,Z5002,Z7202,Z889⟩,⟨(R u57 Z2091 57),(R (R Z5338 u90 90) u93 93),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z3055 121),(R (R Z5683 u100 100) u117 117),(R u121 Z3055 121),(R u121 Z3055 121)⟩,⟨(R Z4301 u90 90),Z6460,(R Z4301 u90 90),(R Z4301 u90 90)⟩⟩⟩,⟨⟨⟨Z164,(R (R (R Z4795 u76 76) u90 90) u117 117),(R Z6753 u68 68),Z164⟩,⟨Z1182,(R (R Z5105 u84 84) u93 93),(R Z7523 u28 28),Z1182⟩,⟨(R (R Z2292 u76 76) u100 100),(R Z5418 u93 93),(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨Z3471,Z5799,Z3471,Z3471⟩⟩,⟨⟨Z515,(R Z4874 u76 76),(R (R Z6865 u68 68) u99 99),Z515⟩,⟨(R Z1473 u61 61),(R Z5185 u84 84),(R (R (R Z7748 u28 28) u99 99) u101 101),(R Z1473 u61 61)⟩,⟨Z2596,(R (R Z5529 u93 93) u100 100),Z2596,Z2596⟩,⟨Z3719,(R (R Z6002 u68 68) u99 99),Z3719,Z3719⟩⟩,⟨⟨(R u7 Z716 7),(R Z4947 u90 90),(R Z7066 u116 116),(R u7 Z716 7)⟩,⟨(R Z1759 u100 100),Z5271,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R Z2850 u39 39),Z5602,(R Z2850 u39 39),(R Z2850 u39 39)⟩,⟨Z3883,(R Z6288 u116 116),Z3883,Z3883⟩⟩,⟨⟨(R (R (R Z966 u67 67) u84 84) u87 87),Z5027,(R Z7249 u28 28),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,⟨(R (R Z2157 u46 46) u58 58),(R (R Z5354 u90 90) u100 100),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z5699 u100 100),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩,⟨(R Z4419 u93 93),(R Z6538 u28 28),(R Z4419 u93 93),(R Z4419 u93 93)⟩⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R (R Z4818 u76 76) u93 93),(R Z6785 u68 68),(R (R Z294 u69 69) u72 72)⟩,⟨Z1235,(R Z5125 u84 84),(R Z7578 u28 28),Z1235⟩,⟨(R u126 Z2384 126),(R Z5445 u100 100),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3534,Z5823,Z3534,Z3534⟩⟩,⟨⟨Z561,(R (R Z4894 u76 76) u117 117),(R Z6891 u28 28),Z561⟩,⟨Z1566,(R Z5202 u90 90),(R Z7799 u99 99),Z1566⟩,⟨(R (R Z2661 u116 116) u119 119),(R Z5550 u93 93),(R (R Z2661 u116 116) u119 119),(R (R Z2661 u116 116) u119 119)⟩,⟨Z3763,Z6060,Z3763,Z3763⟩⟩,⟨⟨Z779,Z4964,Z7095,Z779⟩,⟨Z1832,Z5302,Z1832,Z1832⟩,⟨(R u121 Z2951 121),Z5638,(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨Z4117,Z6352,Z4117,Z4117⟩⟩,⟨⟨(R Z996 u28 28),(R Z5053 u117 117),(R (R Z7290 u111 111) u116 116),(R Z996 u28 28)⟩,⟨Z2187,(R Z5370 u90 90),Z2187,Z2187⟩,⟨(R (R Z3260 u111 111) u128 128),Z5720,(R (R Z3260 u111 111) u128 128),(R (R Z3260 u111 111) u128 128)⟩,⟨(R (R Z4739 u76 76) u100 100),(R Z6600 u119 119),(R (R Z4739 u76 76) u100 100),(R (R Z4739 u76 76) u100 100)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4744 u76 76),(R (R Z6632 u99 99) u101 101),(R u1 Z7 1)⟩,⟨Z1046,(R Z5058 u84 84),(R Z7354 u28 28),Z1046⟩,⟨Z2198,(R Z5375 u90 90),Z2198,Z2198⟩,⟨Z3320,(R Z5728 u117 117),Z3320,Z3320⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4823 u76 76) u93 93),(R (R Z6791 u68 68) u116 116),(R u7 Z304 7)⟩,⟨(R u121 Z1277 121),(R (R Z5131 u84 84) u100 100),(R Z7588 u28 28),(R u121 Z1277 121)⟩,⟨(R u126 Z2393 126),(R (R Z5450 u100 100) u117 117),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3564,(R Z5832 u117 117),Z3564,Z3564⟩⟩,⟨⟨(R Z572 u28 28),(R Z4903 u76 76),Z6897,(R Z572 u28 28)⟩,⟨Z1578,(R Z5207 u90 90),(R (R Z7815 u111 111) u116 116),Z1578⟩,⟨Z2667,(R (R Z5555 u93 93) u117 117),Z2667,Z2667⟩,⟨Z3780,(R Z6080 u101 101),Z3780,Z3780⟩⟩,⟨⟨(R (R (R Z806 u72 72) u76 76) u79 79),(R Z4970 u93 93),(R Z7105 u116 116),(R (R (R Z806 u72 72) u76 76) u79 79)⟩,⟨(R Z1843 u40 40),Z5310,(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u121 Z2956 121),Z5646,(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨(R (R Z4127 u84 84) u90 90),Z6368,(R (R Z4127 u84 84) u90 90),(R (R Z4127 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4765 u76 76) u84 84),(R (R Z6712 u116 116) u119 119),(R u1 Z36 1)⟩,⟨(R u30 Z1090 30),(R (R (R Z5074 u84 84) u90 90) u93 93),(R (R Z7446 u28 28) u99 99),(R u30 Z1090 30)⟩,⟨Z2244,(R Z5391 u90 90),Z2244,Z2244⟩,⟨Z3373,Z5759,Z3373,Z3373⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4842 u76 76) u100 100),(R (R Z6816 u68 68) u116 116),(R u65 Z418 65)⟩,⟨Z1373,(R Z5151 u84 84),(R (R Z7632 u116 116) u119 119),Z1373⟩,⟨(R (R Z2477 u46 46) u64 64),Z5493,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3620,(R Z5859 u117 117),Z3620,Z3620⟩⟩,⟨⟨Z652,(R Z4920 u84 84),(R Z6961 u28 28),Z652⟩,⟨Z1649,(R Z5230 u93 93),Z1649,Z1649⟩,⟨Z2683,(R Z5571 u93 93),Z2683,Z2683⟩,⟨Z3823,(R Z6168 u119 119),Z3823,Z3823⟩⟩,⟨⟨(R u65 Z854 65),(R Z4987 u117 117),(R (R Z7161 u101 101) u116 116),(R u65 Z854 65)⟩,⟨(R u104 Z1966 104),(R (R Z5327 u90 90) u93 93),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u57 Z3022 57),(R Z5672 u100 100),(R u57 Z3022 57),(R u57 Z3022 57)⟩,⟨(R (R Z4259 u90 90) u93 93),(R Z6422 u99 99),(R (R Z4259 u90 90) u93 93),(R (R Z4259 u90 90) u93 93)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4784 u76 76) u90 90),(R Z6737 u68 68),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1128 u94 94),(R (R Z5090 u84 84) u100 100),Z7497,(R Z1128 u94 94)⟩,⟨Z2260,(R Z5407 u90 90),Z2260,Z2260⟩,⟨Z3430,(R Z5785 u117 117),Z3430,Z3430⟩⟩,⟨⟨Z473,(R Z4863 u76 76),(R (R (R Z6846 u28 28) u68 68) u116 116),Z473⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5172 u84 84),(R Z7733 u28 28),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u121 Z2547 121),(R Z5518 u93 93),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3674,(R Z5972 u68 68),Z3674,Z3674⟩⟩,⟨⟨Z693,Z4936,Z7038,Z693⟩,⟨Z1724,(R Z5252 u100 100),Z1724,Z1724⟩,⟨(R u126 Z2818 126),(R Z5588 u100 100),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3860,Z6236,Z3860,Z3860⟩⟩,⟨⟨(R Z913 u84 84),Z5013,Z7211,(R Z913 u84 84)⟩,⟨(R u121 Z2117 121),(R Z5343 u90 90),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3060 121),(R Z5688 u100 100),(R u121 Z3060 121),(R u121 Z3060 121)⟩,⟨Z4347,(R Z6492 u119 119),Z4347,Z4347⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4800 u76 76),(R Z6760 u68 68),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1200,(R (R Z5110 u84 84) u93 93),(R Z7537 u116 116),Z1200⟩,⟨Z2310,(R Z5423 u93 93),Z2310,Z2310⟩,⟨Z3501,Z5806,Z3501,Z3501⟩⟩,⟨⟨(R (R Z543 u67 67) u76 76),(R Z4880 u76 76),(R (R Z6878 u68 68) u111 111),(R (R Z543 u67 67) u76 76)⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z5191 u84 84),(R (R Z7755 u28 28) u101 101),(R u62 (R u30 Z1513 30) 62)⟩,⟨Z2611,(R Z5535 u93 93),Z2611,Z2611⟩,⟨Z3737,(R (R Z6022 u68 68) u116 116),Z3737,Z3737⟩⟩,⟨⟨(R u7 Z725 7),(R Z4952 u93 93),(R Z7075 u99 99),(R u7 Z725 7)⟩,⟨(R Z1764 u100 100),Z5279,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u104 Z2920 104),Z5608,(R u104 Z2920 104),(R u104 Z2920 104)⟩,⟨(R (R Z3979 u76 76) u84 84),Z6308,(R (R Z3979 u76 76) u84 84),(R (R Z3979 u76 76) u84 84)⟩⟩,⟨⟨Z973,Z5036,(R (R Z7256 u28 28) u119 119),Z973⟩,⟨Z2164,(R (R (R Z5359 u90 90) u100 100) u117 117),Z2164,Z2164⟩,⟨(R u126 Z3205 126),(R (R Z5704 u100 100) u117 117),(R u126 Z3205 126),(R u126 Z3205 126)⟩,⟨(R Z4633 u117 117),(R Z6554 u28 28),(R Z4633 u117 117),(R Z4633 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4748 u76 76),(R (R Z6648 u99 99) u116 116),(R u1 Z15 1)⟩,⟨(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117),(R Z5062 u84 84),(R Z7375 u116 116),(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117)⟩,⟨Z2210,(R Z5379 u90 90),Z2210,Z2210⟩,⟨Z3328,Z5737,Z3328,Z3328⟩⟩,⟨⟨(R (R u7 Z317 7) u39 39),(R Z4829 u76 76),(R (R Z6796 u28 28) u68 68),(R (R u7 Z317 7) u39 39)⟩,⟨Z1296,(R (R Z5135 u84 84) u100 100),(R Z7593 u28 28),Z1296⟩,⟨Z2404,Z5456,Z2404,Z2404⟩,⟨Z3572,Z5838,Z3572,Z3572⟩⟩,⟨⟨Z606,(R (R Z4907 u84 84) u93 93),Z6903,Z606⟩,⟨(R (R Z1602 u79 79) u93 93),Z5213,(R (R (R Z7831 u99 99) u111 111) u119 119),(R (R Z1602 u79 79) u93 93)⟩,⟨Z2671,(R Z5559 u93 93),Z2671,Z2671⟩,⟨Z3786,Z6104,Z3786,Z3786⟩⟩,⟨⟨(R u1 Z814 1),(R Z4974 u93 93),Z7124,(R u1 Z814 1)⟩,⟨(R Z1893 u39 39),(R (R Z5315 u90 90) u100 100),(R Z1893 u39 39),(R Z1893 u39 39)⟩,⟨(R u121 Z2960 121),(R Z5655 u100 100),(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨(R Z4147 u84 84),(R Z6380 u101 101),(R Z4147 u84 84),(R Z4147 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4770 u76 76) u93 93),(R Z6717 u68 68),(R u1 Z40 1)⟩,⟨Z1105,(R (R Z5078 u84 84) u90 90),(R (R Z7452 u28 28) u119 119),Z1105⟩,⟨Z2248,(R Z5395 u90 90),Z2248,Z2248⟩,⟨Z3382,Z5766,Z3382,Z3382⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4847 u76 76) u100 100),(R Z6825 u68 68),(R u65 Z427 65)⟩,⟨Z1377,(R Z5156 u84 84),(R Z7644 u28 28),Z1377⟩,⟨(R u104 Z2491 104),Z5500,(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3647,(R Z5864 u117 117),Z3647,Z3647⟩⟩,⟨⟨Z657,Z4924,(R Z6980 u116 116),Z657⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z5234 u93 93),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2690,(R Z5575 u93 93),Z2690,Z2690⟩,⟨Z3827,Z6180,Z3827,Z3827⟩⟩,⟨⟨Z866,(R Z4993 u100 100),Z7184,Z866⟩,⟨(R u104 (R u103 Z2059 103) 104),(R (R Z5331 u90 90) u93 93),(R u104 (R u103 Z2059 103) 104),(R u104 (R u103 Z2059 103) 104)⟩,⟨(R u57 Z3032 57),(R (R Z5676 u100 100) u117 117),(R u57 Z3032 57),(R u57 Z3032 57)⟩,⟨(R Z4271 u90 90),(R Z6440 u111 111),(R Z4271 u90 90),(R Z4271 u90 90)⟩⟩⟩,⟨⟨⟨Z157,(R (R Z4788 u76 76) u90 90),(R (R Z6741 u68 68) u99 99),Z157⟩,⟨(R u7 Z1139 7),(R Z5097 u84 84),(R Z7505 u99 99),(R u7 Z1139 7)⟩,⟨Z2269,(R Z5411 u90 90),Z2269,Z2269⟩,⟨Z3439,Z5791,Z3439,Z3439⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z4867 u76 76),(R Z6852 u68 68),(R (R Z489 u76 76) u90 90)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5178 u84 84),(R (R Z7739 u28 28) u116 116),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2563,(R (R Z5522 u93 93) u100 100),Z2563,Z2563⟩,⟨Z3708,(R Z5984 u68 68),Z3708,Z3708⟩⟩,⟨⟨(R Z702 u94 94),(R (R Z4940 u90 90) u100 100),Z7044,(R Z702 u94 94)⟩,⟨Z1743,(R Z5257 u100 100),Z1743,Z1743⟩,⟨Z2830,(R Z5593 u100 100),Z2830,Z2830⟩,⟨Z3864,Z6252,Z3864,Z3864⟩⟩,⟨⟨Z926,Z5018,(R Z7217 u28 28),Z926⟩,⟨(R u121 Z2125 121),(R Z5347 u90 90),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z5692 u100 100),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨(R Z4387 u93 93),(R Z6508 u99 99),(R Z4387 u93 93),(R Z4387 u93 93)⟩⟩⟩,⟨⟨⟨Z268,(R Z4806 u76 76),(R (R Z6769 u28 28) u68 68),Z268⟩,⟨Z1206,(R (R Z5114 u84 84) u93 93),(R Z7548 u99 99),Z1206⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R Z5427 u93 93) u117 117),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3512,Z5814,Z3512,Z3512⟩⟩,⟨⟨Z548,(R (R Z4885 u76 76) u117 117),Z6884,Z548⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z5195 u90 90),(R (R (R Z7767 u28 28) u111 111) u119 119),(R u62 (R u30 Z1519 30) 62)⟩,⟨Z2619,(R Z5541 u93 93),Z2619,Z2619⟩,⟨Z3756,Z6032,Z3756,Z3756⟩⟩,⟨⟨Z770,Z4957,Z7082,Z770⟩,⟨(R Z1791 u39 39),(R Z5288 u117 117),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u57 Z2941 57),Z5624,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R Z4019 u76 76),(R Z6324 u99 99),(R Z4019 u76 76),(R Z4019 u76 76)⟩⟩,⟨⟨Z980,Z5040,(R Z7270 u116 116),Z980⟩,⟨Z2173,(R Z5363 u90 90),Z2173,Z2173⟩,⟨Z3231,Z5709,Z3231,Z3231⟩,⟨(R Z4719 u117 117),(R (R Z6564 u28 28) u116 116),(R Z4719 u117 117),(R Z4719 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4752 u76 76) u84 84) u90 90),(R (R Z6668 u101 101) u116 116),(R u65 Z21 65)⟩,⟨Z1077,(R Z5066 u84 84),Z7407,Z1077⟩,⟨(R (R Z2236 u99 99) u111 111),(R Z5383 u90 90),(R (R Z2236 u99 99) u111 111),(R (R Z2236 u99 99) u111 111)⟩,⟨Z3339,Z5746,Z3339,Z3339⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4834 u76 76) u117 117),(R (R Z6803 u68 68) u111 111),(R u7 Z339 7)⟩,⟨Z1358,(R Z5140 u84 84),(R Z7602 u111 111),Z1358⟩,⟨Z2413,Z5470,Z2413,Z2413⟩,⟨Z3591,(R Z5849 u117 117),Z3591,Z3591⟩⟩,⟨⟨Z621,(R Z4911 u84 84),(R Z6922 u28 28),Z621⟩,⟨(R u30 Z1608 30),(R Z5222 u93 93),(R (R (R Z7852 u111 111) u116 116) u119 119),(R u30 Z1608 30)⟩,⟨Z2675,(R Z5563 u93 93),Z2675,Z2675⟩,⟨Z3801,Z6120,Z3801,Z3801⟩⟩,⟨⟨(R u1 Z828 1),(R Z4978 u93 93),(R (R Z7130 u28 28) u99 99),(R u1 Z828 1)⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),(R Z5319 u90 90),(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨(R u121 Z2964 121),(R Z5664 u100 100),(R u121 Z2964 121),(R u121 Z2964 121)⟩,⟨(R Z4191 u90 90),(R Z6398 u119 119),(R Z4191 u90 90),(R Z4191 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4775 u76 76),(R (R Z6721 u28 28) u68 68),(R u65 Z66 65)⟩,⟨Z1114,(R (R Z5082 u84 84) u90 90),(R (R Z7471 u99 99) u111 111),Z1114⟩,⟨Z2252,(R (R Z5399 u90 90) u117 117),Z2252,Z2252⟩,⟨Z3388,Z5772,Z3388,Z3388⟩⟩,⟨⟨Z440,(R Z4851 u76 76),(R (R Z6836 u68 68) u111 111),Z440⟩,⟨Z1386,(R Z5163 u84 84),(R Z7688 u28 28),Z1386⟩,⟨(R (R Z2503 u111 111) u128 128),(R Z5510 u93 93),(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩,⟨Z3654,(R Z5869 u117 117),Z3654,Z3654⟩⟩,⟨⟨(R u30 Z666 30),Z4928,(R Z6993 u28 28),(R u30 Z666 30)⟩,⟨(R u1 Z1672 1),Z5242,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z5580 u93 93),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3831,(R Z6196 u28 28),Z3831,Z3831⟩⟩,⟨⟨Z882,(R Z4999 u100 100),Z7194,Z882⟩,⟨Z2083,(R (R Z5335 u90 90) u93 93),Z2083,Z2083⟩,⟨(R u121 Z3046 121),(R Z5680 u100 100),(R u121 Z3046 121),(R u121 Z3046 121)⟩,⟨(R Z4291 u90 90),Z6452,(R Z4291 u90 90),(R Z4291 u90 90)⟩⟩⟩,⟨⟨⟨Z161,(R (R Z4792 u76 76) u90 90),(R Z6749 u68 68),Z161⟩,⟨(R u7 Z1146 7),(R (R Z5102 u84 84) u93 93),(R Z7515 u99 99),(R u7 Z1146 7)⟩,⟨(R Z2289 u100 100),(R Z5415 u90 90),(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3447,Z5796,Z3447,Z3447⟩⟩,⟨⟨Z493,(R Z4871 u76 76),(R Z6859 u68 68),Z493⟩,⟨(R u30 Z1453 30),(R Z5182 u84 84),(R (R Z7745 u28 28) u111 111),(R u30 Z1453 30)⟩,⟨(R (R Z2585 u54 54) u58 58),(R (R Z5526 u93 93) u100 100),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3715,(R Z5996 u68 68),Z3715,Z3715⟩⟩,⟨⟨(R u7 Z710 7),(R Z4944 u90 90),(R Z7051 u116 116),(R u7 Z710 7)⟩,⟨Z1756,Z5266,Z1756,Z1756⟩,⟨Z2840,(R Z5597 u100 100),Z2840,Z2840⟩,⟨Z3880,(R Z6268 u99 99),Z3880,Z3880⟩⟩,⟨⟨Z943,Z5022,Z7234,Z943⟩,⟨Z2140,(R Z5351 u90 90),Z2140,Z2140⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z5696 u100 100),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩,⟨(R (R Z4407 u93 93) u117 117),(R Z6532 u119 119),(R (R Z4407 u93 93) u117 117),(R (R Z4407 u93 93) u117 117)⟩⟩⟩,⟨⟨⟨Z291,(R (R Z4815 u76 76) u93 93),(R Z6782 u68 68),Z291⟩,⟨(R (R (R Z1231 u72 72) u84 84) u87 87),(R Z5121 u84 84),(R (R Z7564 u111 111) u116 116),(R (R (R Z1231 u72 72) u84 84) u87 87)⟩,⟨(R u126 Z2377 126),Z5433,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3524,(R Z5819 u117 117),Z3524,Z3524⟩⟩,⟨⟨Z555,(R Z4889 u76 76),Z6888,Z555⟩,⟨Z1554,(R Z5199 u90 90),(R (R Z7780 u99 99) u116 116),Z1554⟩,⟨Z2634,(R (R Z5547 u93 93) u117 117),Z2634,Z2634⟩,⟨Z3760,Z6048,Z3760,Z3760⟩⟩,⟨⟨Z775,Z4961,Z7091,Z775⟩,⟨Z1826,Z5298,Z1826,Z1826⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z5634 u117 117),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨Z4071,(R Z6342 u116 116),Z4071,Z4071⟩⟩,⟨⟨Z989,Z5050,(R Z7279 u101 101),Z989⟩,⟨Z2183,(R Z5367 u90 90),Z2183,Z2183⟩,⟨(R (R Z3235 u61 61) u64 64),Z5716,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩,⟨(R Z4736 u76 76),(R Z6580 u101 101),(R Z4736 u76 76),(R Z4736 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4758 u76 76) u84 84),(R Z6700 u119 119),(R u65 Z32 65)⟩,⟨Z1082,(R Z5070 u84 84),Z7419,Z1082⟩,⟨(R (R Z2240 u99 99) u111 111),(R Z5387 u90 90),(R (R Z2240 u99 99) u111 111),(R (R Z2240 u99 99) u111 111)⟩,⟨Z3353,Z5752,Z3353,Z3353⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4838 u76 76) u100 100),(R (R Z6808 u28 28) u68 68),(R u1 Z389 1)⟩,⟨Z1368,(R Z5145 u84 84),(R Z7627 u111 111),Z1368⟩,⟨(R Z2427 u39 39),Z5480,(R Z2427 u39 39),(R Z2427 u39 39)⟩,⟨Z3611,Z5855,Z3611,Z3611⟩⟩,⟨⟨(R (R Z647 u69 69) u79 79),(R Z4916 u84 84),Z6946,(R (R Z647 u69 69) u79 79)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5226 u93 93),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2679,(R Z5567 u93 93),Z2679,Z2679⟩,⟨Z3808,Z6136,Z3808,Z3808⟩⟩,⟨⟨(R u65 Z847 65),Z4982,Z7141,(R u65 Z847 65)⟩,⟨(R u104 Z1961 104),(R (R Z5323 u90 90) u117 117),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨Z3018,(R (R Z5668 u100 100) u117 117),Z3018,Z3018⟩,⟨(R Z4239 u117 117),(R Z6410 u28 28),(R Z4239 u117 117),(R Z4239 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4780 u76 76) u117 117),(R Z6732 u68 68),(R u65 Z70 65)⟩,⟨(R Z1123 u94 94),(R (R Z5086 u84 84) u90 90),(R (R Z7488 u116 116) u119 119),(R Z1123 u94 94)⟩,⟨Z2256,(R Z5403 u90 90),Z2256,Z2256⟩,⟨Z3422,(R Z5779 u117 117),Z3422,Z3422⟩⟩,⟨⟨Z459,(R Z4859 u76 76),(R (R (R Z6841 u28 28) u68 68) u99 99),Z459⟩,⟨Z1391,(R (R Z5168 u84 84) u117 117),(R (R Z7696 u28 28) u119 119),Z1391⟩,⟨(R u57 Z2518 57),(R Z5514 u93 93),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3663,(R Z5960 u68 68),Z3663,Z3663⟩⟩,⟨⟨Z683,Z4932,(R (R Z7000 u28 28) u119 119),Z683⟩,⟨(R (R Z1706 u99 99) u101 101),(R Z5248 u100 100),(R (R Z1706 u99 99) u101 101),(R (R Z1706 u99 99) u101 101)⟩,⟨(R u126 Z2812 126),(R Z5584 u93 93),(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨Z3840,Z6220,Z3840,Z3840⟩⟩,⟨⟨Z897,Z5009,Z7203,Z897⟩,⟨(R u57 Z2093 57),(R (R Z5339 u90 90) u93 93),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z3056 121),(R Z5684 u100 100),(R u121 Z3056 121),(R u121 Z3056 121)⟩,⟨(R Z4303 u90 90),(R Z6468 u99 99),(R Z4303 u90 90),(R Z4303 u90 90)⟩⟩⟩,⟨⟨⟨Z165,(R (R Z4796 u76 76) u90 90),(R (R Z6754 u28 28) u68 68),Z165⟩,⟨Z1189,(R (R Z5106 u84 84) u93 93),(R (R Z7524 u28 28) u99 99),Z1189⟩,⟨(R (R Z2293 u76 76) u100 100),(R (R Z5419 u93 93) u100 100),(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨Z3472,Z5800,Z3472,Z3472⟩⟩,⟨⟨Z519,(R Z4875 u76 76),(R (R (R Z6866 u68 68) u99 99) u111 111),Z519⟩,⟨(R u62 (R u30 Z1504 30) 62),(R Z5186 u84 84),(R (R Z7750 u28 28) u99 99),(R u62 (R u30 Z1504 30) 62)⟩,⟨Z2605,(R (R Z5530 u93 93) u100 100),Z2605,Z2605⟩,⟨Z3722,(R (R Z6004 u68 68) u99 99),Z3722,Z3722⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4948 u90 90) u117 117),(R Z7067 u119 119),(R u7 Z719 7)⟩,⟨(R Z1760 u100 100),Z5274,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2878,Z5603,Z2878,Z2878⟩,⟨Z3884,(R Z6292 u119 119),Z3884,Z3884⟩⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z5028,(R (R Z7251 u28 28) u101 101),(R (R Z967 u67 67) u84 84)⟩,⟨(R (R Z2159 u46 46) u58 58),(R (R Z5355 u90 90) u100 100),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z5700 u100 100),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,⟨(R Z4511 u100 100),(R (R Z6542 u28 28) u99 99),(R Z4511 u100 100),(R Z4511 u100 100)⟩⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),(R (R Z4819 u76 76) u93 93),(R (R Z6786 u68 68) u99 99),(R (R Z295 u69 69) u72 72)⟩,⟨(R u57 Z1239 57),(R Z5126 u84 84),(R Z7581 u99 99),(R u57 Z1239 57)⟩,⟨(R u126 Z2386 126),(R Z5446 u100 100),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3545,Z5827,Z3545,Z3545⟩⟩,⟨⟨Z564,(R Z4895 u76 76),Z6892,Z564⟩,⟨Z1571,(R Z5203 u90 90),(R (R Z7801 u99 99) u116 116),Z1571⟩,⟨(R (R (R Z2662 u99 99) u116 116) u119 119),(R Z5551 u93 93),(R (R (R Z2662 u99 99) u116 116) u119 119),(R (R (R Z2662 u99 99) u116 116) u119 119)⟩,⟨Z3764,(R Z6062 u28 28),Z3764,Z3764⟩⟩,⟨⟨Z780,(R Z4966 u93 93),Z7096,Z780⟩,⟨Z1833,Z5304,Z1833,Z1833⟩,⟨(R u121 Z2952 121),(R Z5639 u117 117),(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨Z4119,Z6356,Z4119,Z4119⟩⟩,⟨⟨Z1023,Z5054,(R Z7297 u28 28),Z1023⟩,⟨Z2188,(R Z5371 u90 90),Z2188,Z2188⟩,⟨(R (R (R Z3261 u111 111) u119 119) u128 128),Z5723,(R (R (R Z3261 u111 111) u119 119) u128 128),(R (R (R Z3261 u111 111) u119 119) u128 128)⟩,⟨(R Z4740 u76 76),(R Z6602 u99 99),(R Z4740 u76 76),(R Z4740 u76 76)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36269 ok36269)
