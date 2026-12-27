import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s34686 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3473789) (lf 90117) (lf 90117)) (node (lf 15369314467) (lf 11543756844) (lf 15369314467) (lf 15369314467)) (node (lf 113263389532354) (lf 9150621013826612281444) (lf 113263389532354) (lf 113263389532354)) (node (lf 15906676941) (lf 8191210143922015158310) (lf 15906676941) (lf 15906676941))) (node (node (lf 112711552835717) (lf 11543085080) (lf 112711552835717) (lf 112711552835717)) (node (lf 33538393350187) (lf 117659958689846) (lf 33538393350187) (lf 33538393350187)) (node (lf 52232775721031) (lf 7453367386077380771848) (lf 52232775721031) (lf 52232775721031)) (node (lf 8523800663) (lf 999917871512141912) (lf 8523800663) (lf 8523800663))) (node (node (lf 117110136283283) (lf 136347495645208) (lf 117110136283283) (lf 117110136283283)) (node (lf 3691307031) (lf 117661971955796) (lf 3691307031) (lf 3691307031)) (node (lf 6241820749) (lf 7010483405318030360596) (lf 6241820749) (lf 6241820749)) (lf 3244303)) (node (node (lf 18143888187405) (lf 8486511165991677591580) (lf 18143888187405) (lf 18143888187405)) (node (lf 5033746499) (lf 8265105231896812109908) (lf 5033746499) (lf 5033746499)) (node (lf 15906676933) (lf 8781623039076013375510) (lf 15906676933) (lf 15906676933)) (lf 3211601))) (node (node (node (lf 1597603) (lf 1080956277062172683) (lf 1597603) (lf 1597603)) (node (lf 1026919682362589316) (lf 9150548925446248644652) (lf 1026919682362589316) (lf 1026919682362589316)) (node (lf 7449747535) (lf 882782501033508876) (lf 7449747535) (lf 7449747535)) (node (lf 16040911023) (lf 7969885249331675054128) (lf 16040911023) (lf 16040911023))) (node (node (lf 1187975) (lf 98964502642712) (lf 1187975) (lf 1187975)) (node (lf 3288719403) (lf 954863185017077814) (lf 3288719403) (lf 3288719403)) (node (lf 122609976631447) (lf 7453151215494289850380) (lf 122609976631447) (lf 122609976631447)) (lf 140754200477940)) (node (node (lf 84023517546408279848181766) (lf 136347898544152) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 3557105689) (lf 15301640282) (lf 3557105689) (lf 3557105689)) (node (lf 69825364451407) (lf 891794097059708948) (lf 69825364451407) (lf 69825364451407)) (lf 3490077)) (node (node (lf 8117414155484147122316) (lf 102265856147496) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 15369543875) (lf 1008922873220038740) (lf 15369543875) (lf 15369543875)) (node (lf 131407143297191) (lf 891797395594592282) (lf 131407143297191) (lf 131407143297191)) (lf 3440987))) (node (node (node (lf 1220741) (lf 15301640199) (lf 1220741) (lf 1220741)) (node (lf 127005338427555) (lf 1080958477025542188) (lf 127005338427555) (lf 127005338427555)) (node (lf 12396716465226540220432) (lf 7231754255613330292744) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 140753663541424) (lf 8191246185913173721150) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 2214731785) (lf 14362001432) (lf 2214731785) (lf 2214731785)) (node (lf 16040452267) (lf 9150666024534118629430) (lf 16040452267) (lf 16040452267)) (node (lf 66526963769431) (lf 7969687071156861091852) (lf 66526963769431) (lf 66526963769431)) (lf 2007261)) (node (node (lf 48930482233367) (lf 102265050841116) (lf 48930482233367) (lf 48930482233367)) (node (lf 104466155389082) (lf 15436071014) (lf 104466155389082) (lf 104466155389082)) (node (lf 53332555800657) (lf 7969714098252183502870) (lf 53332555800657) (lf 53332555800657)) (lf 3457325)) (node (node (lf 14966595743) (lf 8265096200508301541416) (lf 14966595743) (lf 14966595743)) (node (lf 12027664488512300269574) (lf 8486511197877514797142) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 66527500738601) (lf 8191147090228696973344) (lf 66527500738601) (lf 66527500738601)) (lf 3408231))) (node (node (node (lf 9740061028098951421958) (lf 954848888546885656) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 7046832169) (lf 8412670159695316156468) (lf 7046832169) (lf 7046832169)) (node (lf 102762974726248130400632900) (lf 7010483398720960593928) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1859795) (lf 108858631127110) (lf 1859795) (lf 1859795))) (node (node (lf 1812127763) (lf 1008922871206674456) (lf 1812127763) (lf 1812127763)) (node (lf 1080961229026328744) (lf 9150611983537613340730) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 16711950553) (lf 1071933684510752780) (lf 16711950553) (lf 16711950553)) (lf 3252619)) (node (node (lf 85231410240267290920763402) (lf 8412634117704157593628) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 69823216705583) (lf 1035940071327088716) (lf 69823216705583) (lf 69823216705583)) (node (lf 6913040483) (lf 855766397941694486) (lf 6913040483) (lf 6913040483)) (lf 3162431)) (node (node (lf 88521290514576) (lf 7822230229749414133804) (lf 88521290514576) (lf 88521290514576)) (node (lf 14564237449) (lf 125352782102618) (lf 14564237449) (lf 14564237449)) (node (lf 129757540335786) (lf 87967910199328) (lf 129757540335786) (lf 129757540335786)) (lf 3391859)))) (node (node (node (node (lf 155659) (lf 3383707) (lf 155659) (lf 155659)) (node (lf 12148121769) (lf 8412634126500250615852) (lf 12148121769) (lf 12148121769)) (node (lf 42336231399437) (lf 1117018060370149476) (lf 42336231399437) (lf 42336231399437)) (node (lf 69826572574823) (lf 8191246172719034187814) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 918828892453732493) (lf 94564040146968) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 11068532865974057410602) (lf 126456051843126) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 103367511432038939215151174) (lf 74773770665992) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 16712130791)) (node (node (lf 117110136283269) (lf 1080987063388209176) (lf 117110136283269) (lf 117110136283269)) (node (lf 135802505322647) (lf 126458065109076) (lf 135802505322647) (lf 135802505322647)) (node (lf 15101305037) (lf 7969714097152671875092) (lf 15101305037) (lf 15101305037)) (lf 3195157)) (node (node (lf 85837127663781805736230924) (lf 9150611967044938924060) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 15235326147) (lf 9150548947436481200212) (lf 15235326147) (lf 15235326147)) (node (lf 61029942616103) (lf 6125039693076896153626) (lf 61029942616103) (lf 61029942616103)) (lf 3375445))) (node (node (node (lf 1409359877) (lf 12080021515) (lf 1409359877) (lf 1409359877)) (node (lf 56628003282983) (lf 1116987273641672748) (lf 56628003282983) (lf 56628003282983)) (node (lf 6375989319) (lf 855771897982861344) (lf 6375989319) (lf 6375989319)) (node (lf 62129856913457) (lf 972874282441506864) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1302663) (lf 963870381587218456) (lf 1302663) (lf 1302663)) (node (lf 3154468903) (lf 963870384271835190) (lf 3154468903) (lf 3154468903)) (node (lf 135804653068439) (lf 666609717644263436) (lf 135804653068439) (lf 135804653068439)) (lf 1007707)) (node (node (lf 118209782145171) (lf 6641602571436743295004) (lf 118209782145171) (lf 118209782145171)) (node (lf 1405152774043533336) (lf 1032282) (lf 1405152774043533336) (lf 1405152774043533336)) (node (lf 123710025162959) (lf 972858890352525332) (lf 123710025162959) (lf 123710025162959)) (lf 3244321)) (node (node (lf 2214846487) (lf 117659019165736) (lf 2214846487) (lf 2214846487)) (node (lf 14295867589) (lf 1026937271729553492) (lf 14295867589) (lf 14295867589)) (node (lf 1071983720075411622) (lf 999883786651680794) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3342687))) (node (node (node (lf 188423) (lf 15435874315) (lf 188423) (lf 188423)) (node (lf 8486285992611741450374) (lf 112162266251316) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5839167571) (lf 5534689829625983565832) (lf 5839167571) (lf 5839167571)) (node (lf 974947) (lf 909831585313407038) (lf 974947) (lf 974947))) (node (node (lf 5436088337) (lf 15435874328) (lf 5436088337) (lf 5436088337)) (node (lf 1450033) (lf 116560715481146) (lf 1450033) (lf 1450033)) (node (lf 53332287332377) (lf 7969714092754625363980) (lf 53332287332377) (lf 53332287332377)) (lf 1153055660864929980)) (node (node (lf 18143619751945) (lf 116558702215196) (lf 18143619751945) (lf 18143619751945)) (node (lf 4094124061) (lf 954875277229064268) (lf 4094124061) (lf 4094124061)) (node (lf 141302345490649) (lf 7010510428015306260502) (lf 141302345490649) (lf 141302345490649)) (lf 3244337)) (node (node (lf 12819095703) (lf 9150548923247225389096) (lf 12819095703) (lf 12819095703)) (node (lf 98531217821735768159698950) (lf 1026938371241181270) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13282196226605860028456) (lf 7305766425083811184672) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3309929))) (node (node (node (lf 106507) (lf 1035913683047514136) (lf 106507) (lf 106507)) (node (lf 11342766217) (lf 963869282344288308) (lf 11342766217) (lf 11342766217)) (node (lf 102762974726248130400518164) (lf 6494001586253917896712) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 958549) (lf 999907975907491910) (lf 958549) (lf 958549))) (node (node (lf 10403111059) (lf 1117009263874179096) (lf 10403111059) (lf 10403111059)) (node (lf 3691421747) (lf 9150666026733141884986) (lf 3691421747) (lf 3691421747)) (node (lf 104576584825608357357961242) (lf 1071933684510949388) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3514795)) (node (node (lf 102814874558611) (lf 918820094346887196) (lf 102814874558611) (lf 102814874558611)) (node (lf 96114251522628260181950494) (lf 8855446073854818779212) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 15369789603) (lf 7453367393773962166294) (lf 15369789603) (lf 15369789603)) (lf 3350935)) (node (node (lf 123156108132496) (lf 8412553061706957799468) (lf 123156108132496) (lf 123156108132496)) (node (lf 118760544960648) (lf 131949851967578) (lf 118760544960648) (lf 118760544960648)) (node (lf 7584194637) (lf 999887085186564128) (lf 7584194637) (lf 7584194637)) (lf 3375481)))) (node (node (node (node (lf 548883) (lf 92361661284363) (lf 548883) (lf 548883)) (node (lf 15369412777) (lf 918828890439909420) (lf 15369412777) (lf 15369412777)) (node (lf 1062970472097464516) (lf 1117024657439916144) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 13503521126143398363182) (lf 8781650069469870669862) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 647185) (lf 1116987273641295896) (lf 647185) (lf 647185)) (node (lf 130304007577771) (lf 7822338321638029361206) (lf 130304007577771) (lf 130304007577771)) (node (lf 119311441748119) (lf 5682263784414951669772) (lf 119311441748119) (lf 119311441748119)) (lf 16577781943)) (node (node (lf 954862087049461892) (lf 1080989262411497496) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 135252682399894) (lf 14362034262) (lf 135252682399894) (lf 135252682399894)) (node (lf 14832738461) (lf 7010555462912068419604) (lf 14832738461) (lf 14832738461)) (lf 3277079)) (node (node (lf 121506572230805) (lf 9150666010240467468316) (lf 121506572230805) (lf 121506572230805)) (node (lf 14161633475) (lf 1035944469373599828) (lf 14161633475) (lf 14161633475)) (node (lf 108203214782563847118798918) (lf 7969714100451206758426) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3490133))) (node (node (node (lf 4630683653) (lf 1080963973643681803) (lf 4630683653) (lf 4630683653)) (node (lf 88859811084653856798556166) (lf 9150593961442522431532) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14966972619) (lf 87969185464352) (lf 14966972619) (lf 14966972619)) (node (lf 13577312605488510992464) (lf 972874283515314224) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1695903) (lf 1035927976698888216) (lf 1695903) (lf 1695903)) (node (lf 7449468967) (lf 1008906380545622070) (lf 7449468967) (lf 7449468967)) (node (lf 9076798002144061571222) (lf 7453160222693544607756) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 892989)) (node (node (lf 963870385950048390) (lf 8855211860285916020764) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 34638576050203) (lf 136354475212896) (lf 34638576050203) (lf 34638576050203)) (node (lf 123160269340830) (lf 7969687076654419230742) (lf 123160269340830) (lf 123160269340830)) (lf 3211559)) (node (node (lf 4228112411) (lf 126455112319016) (lf 4228112411) (lf 4228112411)) (node (lf 14295801989) (lf 9150666041026793046100) (lf 14295801989) (lf 14295801989)) (node (lf 62129454243941) (lf 7453232291282698944544) (lf 62129454243941) (lf 62129454243941)) (lf 3490145))) (node (node (node (lf 1237127) (lf 1106046) (lf 1237127) (lf 1237127)) (node (lf 1384489) (lf 123157382692916) (lf 1384489) (lf 1384489)) (node (lf 14295916739) (lf 7969660047360073564168) (lf 14295916739) (lf 14295916739)) (node (lf 811091) (lf 8191327250706466537534) (lf 811091) (lf 811091))) (node (node (lf 11879456909) (lf 112156226453528) (lf 11879456909) (lf 11879456909)) (node (lf 91882494582086001678942224) (lf 126456320278586) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 12691900407449987498008) (lf 7231979437793722482700) (lf 12691900407449987498008) (lf 12691900407449987498008)) (lf 14093884496544902398014)) (node (node (lf 5972893717) (lf 125354795368476) (lf 5972893717) (lf 5972893717)) (node (lf 12685107381) (lf 8855392030659290234956) (lf 12685107381) (lf 12685107381)) (node (lf 141302345441441) (lf 747680008495218710) (lf 141302345441441) (lf 141302345441441)) (lf 3522869)) (node (node (lf 1318945) (lf 8486529186987256873000) (lf 1318945) (lf 1318945)) (node (lf 14430101703) (lf 1080981566769725526) (lf 14430101703) (lf 14430101703)) (node (lf 15906463915) (lf 855771897110446112) (lf 15906463915) (lf 15906463915)) (lf 3309935))) (node (node (node (lf 1155085) (lf 11274616856) (lf 1155085) (lf 1155085)) (node (lf 1400875) (lf 1008905279020679220) (lf 1400875) (lf 1400875)) (node (lf 121510599237781) (lf 747672311913824264) (lf 121510599237781) (lf 121510599237781)) (node (lf 2007253) (lf 8191327257303536304202) (lf 2007253) (lf 2007253))) (node (node (lf 1220629) (lf 1026938369496236056) (lf 1220629) (lf 1220629)) (node (lf 3557187605) (lf 117661435084876) (lf 3557187605) (lf 3557187605)) (node (lf 1810525) (lf 7969669061156398088212) (lf 1810525) (lf 1810525)) (lf 3260681)) (node (node (lf 102265185861787) (lf 8855392004271011168284) (lf 102265185861787) (lf 102265185861787)) (node (lf 105015844192430) (lf 8855464088253328293964) (lf 105015844192430) (lf 105015844192430)) (node (lf 1859779) (lf 891795196571336726) (lf 1859779) (lf 1859779)) (lf 3227975)) (node (node (lf 1368227) (lf 112161729380396) (lf 1368227) (lf 1368227)) (node (lf 50033081294923) (lf 1026943868799320160) (lf 50033081294923) (lf 50033081294923)) (node (lf 7315497005) (lf 7010555472807673069606) (lf 7315497005) (lf 7315497005)) (lf 3473785)))) (node (node (node (node (lf 1597573) (lf 196619) (lf 1597573) (lf 1597573)) (node (lf 15369412741) (lf 9150539918246993887276) (lf 15369412741) (lf 15369412741)) (node (lf 1695823) (lf 720652914045222924) (lf 1695823) (lf 1695823)) (node (lf 16175194319) (lf 972870984980430890) (lf 16175194319) (lf 16175194319))) (node (node (lf 385055) (lf 963869282075574296) (lf 385055) (lf 385055)) (node (lf 11879686285) (lf 8265096208204882935862) (lf 11879686285) (lf 11879686285)) (node (lf 135804250415303) (lf 6493920523659648335884) (lf 135804250415303) (lf 135804250415303)) (lf 8121032793)) (node (node (lf 47832447000599) (lf 1117019159478976536) (lf 47832447000599) (lf 47832447000599)) (node (lf 8120623157) (lf 131955757547606) (lf 8120623157) (lf 8120623157)) (node (lf 69825498701915) (lf 7969849205141493235732) (lf 69825498701915) (lf 69825498701915)) (lf 3244315)) (node (node (lf 6936696433977169445004) (lf 8855211866882985787432) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 55531042021443) (lf 8412724220483030745172) (lf 55531042021443) (lf 55531042021443)) (node (lf 131407143526567) (lf 7231979445490303877146) (lf 131407143526567) (lf 131407143526567)) (lf 3490135))) (node (node (node (lf 13221568645) (lf 14228185172) (lf 13221568645) (lf 13221568645)) (node (lf 100616656707747) (lf 9150611975841031946284) (lf 100616656707747) (lf 100616656707747)) (node (lf 16040845519) (lf 118755511042136) (lf 16040845519) (lf 16040845519)) (node (lf 140753663541484) (lf 1071953475720249392) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 1140957193) (lf 12482723864) (lf 1140957193) (lf 1140957193)) (node (lf 12819243183) (lf 1026920779055136822) (lf 12819243183) (lf 12819243183)) (node (lf 1777753) (lf 6272586616372495335436) (lf 1777753) (lf 1777753)) (lf 2105581)) (node (node (lf 1677910037) (lf 8855247889082935050268) (lf 1677910037) (lf 1677910037)) (node (lf 105015911211163) (lf 136354743648356) (lf 105015911211163) (lf 105015911211163)) (node (lf 1843297) (lf 6493974572352735019030) (lf 1843297) (lf 1843297)) (lf 3326247)) (node (node (lf 6375858207) (lf 7822338313941447966760) (lf 6375858207) (lf 6375858207)) (node (lf 125908377182341) (lf 1035945568885227606) (lf 125908377182341) (lf 125908377182341)) (node (lf 62129454243881) (lf 747685506053357600) (lf 62129454243881) (lf 62129454243881)) (lf 3424613))) (node (node (node (lf 79790579942186610048679940) (lf 1117015860944044043) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 2751782921) (lf 136351522422836) (lf 2751782921) (lf 2751782921)) (node (lf 963886882651390098) (lf 8191029983444245594120) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 2023669) (lf 1071961172301643838) (lf 2023669) (lf 2023669))) (node (node (lf 792721505079361672) (lf 1117004865827602456) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 97318390276241) (lf 918836587021303866) (lf 97318390276241) (lf 97318390276241)) (node (lf 136904298930391) (lf 855760901994168332) (lf 136904298930391) (lf 136904298930391)) (lf 17249018081)) (node (node (lf 5972893705) (lf 10470015004) (lf 5972893705) (lf 5972893705)) (node (lf 12685058205) (lf 8265105227498765598796) (lf 12685058205) (lf 12685058205)) (node (lf 1153045214564941984) (lf 7969786155846221561878) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3391803)) (node (node (lf 87046200935750735069642768) (lf 9150620980841263448104) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 8486466157489704943750) (lf 1117015860944044122) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15235375275) (lf 891800694129475616) (lf 15235375275) (lf 15235375275)) (lf 3441009))) (node (node (node (lf 81000834017446539126980612) (lf 1116985074618007576) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12550791339) (lf 102266795671606) (lf 12550791339) (lf 12550791339)) (node (lf 9002984002601856041108) (lf 792708308187611144) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 8121147495) (lf 1071975465952673872) (lf 8121147495) (lf 8121147495))) (node (node (lf 46732801187861) (lf 117656200593432) (lf 46732801187861) (lf 46732801187861)) (node (lf 134153036538004) (lf 126457528238156) (lf 134153036538004) (lf 134153036538004)) (node (lf 6241869853) (lf 7010456383720266088468) (lf 6241869853) (lf 6241869853)) (lf 3195149)) (node (node (lf 18143888236565) (lf 1026906483659063324) (lf 18143888236565) (lf 18143888236565)) (node (lf 860289795624386718) (lf 9150621000632472748108) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 13134604257418583777378) (lf 972859988790345750) (lf 13134604257418583777378) (lf 13134604257418583777378)) (lf 3195211)) (node (node (lf 15235080355) (lf 125355869110316) (lf 15235080355) (lf 15235080355)) (node (lf 12175256455500754599946) (lf 9150666047623862812768) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1941677) (lf 8781442903887011250214) (lf 1941677) (lf 1941677)) (lf 3375485))))) (node (node (node (node (node (lf 155653) (lf 3506557) (lf 155653) (lf 155653)) (node (lf 12148121763) (lf 7822338316140471222316) (lf 12148121763) (lf 12148121763)) (node (lf 1679437) (lf 1035953267077333092) (lf 1679437) (lf 1679437)) (node (lf 15906676909) (lf 855775195645329446) (lf 15906676909) (lf 15906676909))) (node (node (lf 112711552966797) (lf 918828887084204056) (lf 112711552966797) (lf 112711552966797)) (node (lf 26941055131661) (lf 12214550582) (lf 26941055131661) (lf 26941055131661)) (node (lf 52232775720983) (lf 882780299124572168) (lf 52232775720983) (lf 52232775720983)) (node (lf 8523800631) (lf 1071975465952804952) (lf 8523800631) (lf 8523800631))) (node (node (lf 99516339626117) (lf 8456454168) (lf 99516339626117) (lf 99516339626117)) (node (lf 34638307581975) (lf 14227816532) (lf 34638307581975) (lf 34638307581975)) (node (lf 6241820701) (lf 7305631310497920057364) (lf 6241820701) (lf 6241820701)) (lf 3260687)) (node (node (lf 33537319477269) (lf 8855446047466539712540) (lf 33537319477269) (lf 33537319477269)) (node (lf 13356277955) (lf 8412679184486756958292) (lf 13356277955) (lf 13356277955)) (node (lf 1099008066820260036) (lf 999881587628425238) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3244369))) (node (node (node (lf 873787397950718084) (lf 11543830572) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1026919682631024772) (lf 963864886713696300) (lf 1026919682631024772) (lf 1026919682631024772)) (node (lf 5302214727) (lf 76974069186572) (lf 5302214727) (lf 5302214727)) (node (lf 1080995317645164718) (lf 891809490222497840) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1302673) (lf 12214255640) (lf 1302673) (lf 1302673)) (node (lf 3288719399) (lf 8412679167994082541622) (lf 3288719399) (lf 3288719399)) (node (lf 118211661586583) (lf 666609716033650700) (lf 118211661586583) (lf 118211661586583)) (lf 136905708437720)) (node (node (lf 84023517546408279781031942) (lf 92369446043676) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 8120606761) (lf 15435874394) (lf 8120606761) (lf 8120606761)) (node (lf 69825364418639) (lf 909808493958610964) (lf 69825364418639) (lf 69825364418639)) (lf 3522845)) (node (node (lf 8117414157133615890572) (lf 837761898123837480) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 117111747289283) (lf 8486529211176512684116) (lf 117111747289283) (lf 117111747289283)) (node (lf 135805189808295) (lf 84669375315994) (lf 135805189808295) (lf 135805189808295)) (lf 3490139))) (node (node (node (lf 13221666949) (lf 15301927012) (lf 13221666949) (lf 13221666949)) (node (lf 127005875298467) (lf 1116987274044571692) (lf 127005875298467) (lf 127005875298467)) (node (lf 12396716473473078771728) (lf 7453115184498247565320) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 140753663525040) (lf 891817186803892286) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 3288473609) (lf 737304) (lf 3288473609) (lf 3288473609)) (node (lf 12819226791) (lf 1080963974583681078) (lf 12819226791) (lf 12819226791)) (node (lf 53332287348761) (lf 6125039685380314759180) (lf 53332287348761) (lf 53332287348761)) (lf 1941725)) (node (node (lf 1677910025) (lf 9150422815860589019164) (lf 1677910025) (lf 1677910025)) (node (lf 1548349) (lf 136355548954736) (lf 1548349) (lf 1548349)) (node (lf 53332287299617) (lf 8191075027137100775446) (lf 53332287299617) (lf 53332287299617)) (lf 3522861)) (node (node (lf 10671579287) (lf 8486457129393218813992) (lf 10671579287) (lf 10671579287)) (node (lf 12027736546106338197510) (lf 8855446079352376918102) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 66528037642281) (lf 792721502327144480) (lf 66528037642281) (lf 66528037642281)) (lf 3424615))) (node (node (node (lf 11342520453) (lf 963856087935844376) (lf 11342520453) (lf 11342520453)) (node (lf 57727649128457) (lf 8486457135990288580660) (lf 57727649128457) (lf 57727649128457)) (node (lf 102762974726248130400632852) (lf 7969714090555602108424) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 135256306630866) (lf 8191327255104513048646) (lf 135256306630866) (lf 135256306630866))) (node (node (lf 10134659219) (lf 1026937269984591896) (lf 10134659219) (lf 10134659219)) (node (lf 1080961229026328720) (lf 1026922978078392378) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1117015867454570708) (lf 8191327223218675843084) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3318163)) (node (node (lf 85232590831888008332066826) (lf 8486421093999130017820) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 69823216705567) (lf 1117004865827717196) (lf 69823216705567) (lf 69823216705567)) (node (lf 15504023779) (lf 7969849206241004863510) (lf 15504023779) (lf 15504023779)) (lf 3244351)) (node (node (lf 1008894837821505680) (lf 100067101294636) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 14497136836) (lf 1117019159478976602) (lf 14497136836) (lf 14497136836)) (node (lf 130857051963562) (lf 1071944679627030560) (lf 130857051963562) (lf 130857051963562)) (lf 3424627)))) (node (node (node (node (lf 286731) (lf 3408255) (lf 286731) (lf 286731)) (node (lf 11611218053) (lf 8486421102795223040044) (lf 11611218053) (lf 11611218053)) (node (lf 44535388872717) (lf 9150666050922397696102) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129856897071) (lf 91266445082662) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 918828892453707908) (lf 1008900880973791256) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 11068532865973856059404) (lf 131953610063926) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 103367511432038939215151126) (lf 972852293282758664) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 16712130775)) (node (node (lf 810733704834072708) (lf 1117015860944044056) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 135801968320663) (lf 131955623329876) (lf 135801968320663) (lf 135801968320663)) (node (lf 15101304989) (lf 8191075026037589147668) (lf 15101304989) (lf 15101304989)) (lf 3162391)) (node (node (lf 88521223397525) (lf 1026906485403975708) (lf 88521223397525) (lf 88521223397525)) (node (lf 13624729795) (lf 963886876946251860) (lf 13624729795) (lf 13624729795)) (node (lf 57731273252903) (lf 7010483408616565243930) (lf 57731273252903) (lf 57731273252903)) (lf 3391829))) (node (node (node (lf 4630585349) (lf 12214255623) (lf 4630585349) (lf 4630585349)) (node (lf 56628540153895) (lf 94566456442924) (lf 56628540153895) (lf 56628540153895)) (node (lf 7449731143) (lf 855771898385514528) (lf 7449731143) (lf 7449731143)) (node (lf 62129856716849) (lf 999895880608383024) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1433735) (lf 100061598367768) (lf 1433735) (lf 1433735)) (node (lf 4228243499) (lf 1116992771199811638) (lf 4228243499) (lf 4228243499)) (node (lf 135804116066455) (lf 8781316788803793485836) (lf 135804116066455) (lf 135804116066455)) (lf 1007675)) (node (node (lf 118209782210711) (lf 94568469331996) (lf 118209782210711) (lf 118209782210711)) (node (lf 1405189058061467672) (lf 125359358771296) (lf 1405189058061467672) (lf 1405189058061467672)) (node (lf 123710025162911) (lf 6493947550754970746902) (lf 123710025162911) (lf 123710025162911)) (lf 3277089)) (node (node (lf 4228128799) (lf 11275026472) (lf 4228128799) (lf 4228128799)) (node (lf 15369609413) (lf 8855473099850629562452) (lf 15369609413) (lf 15369609413)) (node (lf 1108012517094375590) (lf 6494001599448057430048) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3375457))) (node (node (node (lf 319495) (lf 16107044871) (lf 319495) (lf 319495)) (node (lf 8486322021408760414342) (lf 116560312827956) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 6107603027) (lf 5682263782215928414216) (lf 6107603027) (lf 6107603027)) (node (lf 974931) (lf 972881979022901310) (lf 974931) (lf 974931))) (node (node (lf 5436219409) (lf 16107044888) (lf 5436219409) (lf 5436219409)) (node (lf 62125695672361) (lf 117660227125306) (lf 62125695672361) (lf 62125695672361)) (node (lf 66526426865689) (lf 8191075021639542636556) (lf 66526426865689) (lf 66526426865689)) (lf 69826438225983)) (node (node (lf 2214797333) (lf 117658213859356) (lf 2214797333) (lf 2214797333)) (node (lf 4094074925) (lf 8265096220299510841420) (lf 4094074925) (lf 4094074925)) (node (lf 123710025179297) (lf 7305658333195195957270) (lf 123710025179297) (lf 123710025179297)) (lf 3309873)) (node (node (lf 14966579351) (lf 963862687690440744) (lf 14966579351) (lf 14966579351)) (node (lf 13893165251) (lf 9150621006130030886998) (lf 13893165251) (lf 13893165251)) (node (lf 16040960203) (lf 855771895499833376) (lf 16040960203) (lf 16040960203)) (lf 3342697))) (node (node (node (lf 221195) (lf 1080949679992307736) (lf 221195) (lf 221195)) (node (lf 97318121824393) (lf 8265105214304626065460) (lf 97318121824393) (lf 97318121824393)) (node (lf 119311307530437) (lf 7010510420318724866056) (lf 119311307530437) (lf 119311307530437)) (node (lf 958517) (lf 8781650087062056714310) (lf 958517) (lf 958517))) (node (node (lf 14161207443) (lf 116556688949272) (lf 14161207443) (lf 14161207443)) (node (lf 3959857203) (lf 1080966173606936634) (lf 3959857203) (lf 3959857203)) (node (lf 104576584825608357357895706) (lf 5903633724897170210836) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3178761)) (node (node (lf 102815008776339) (lf 8265096193911231774748) (lf 102815008776339) (lf 102815008776339)) (node (lf 105015911309487) (lf 9150593979034708475980) (lf 105015911309487) (lf 105015911309487)) (node (lf 1892579) (lf 882787995705966614) (lf 1892579) (lf 1892579)) (lf 3547567)) (node (node (lf 123156108116112) (lf 8855274919476792344620) (lf 123156108116112) (lf 123156108116112)) (node (lf 14497136776) (lf 136347898544218) (lf 14497136776) (lf 14497136776)) (node (lf 7584194605) (lf 8781650066171335786528) (lf 7584194605) (lf 7584194605)) (lf 3408249)))) (node (node (node (node (lf 548899) (lf 100064618266648) (lf 548899) (lf 548899)) (node (lf 15369314437) (lf 8265096202707324796972) (lf 15369314437) (lf 15369314437)) (node (lf 1062970472097464460) (lf 666609718516678668) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 110621361578709332299202606) (lf 855777394668585002) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 253963) (lf 94566456066072) (lf 253963) (lf 253963)) (node (lf 12684992683) (lf 918834387998048310) (lf 12684992683) (lf 12684992683)) (node (lf 122610110881991) (lf 5903624713299868942348) (lf 122610110881991) (lf 122610110881991)) (lf 16577650871)) (node (node (lf 954862087519248516) (lf 1117018059967332376) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 135252212498582) (lf 123159664394326) (lf 135252212498582) (lf 135252212498582)) (node (lf 1008927826794610844) (lf 7231979442191768993812) (lf 1008927826794610844) (lf 1008927826794610844)) (lf 3293463)) (node (node (lf 88521223348365) (lf 1116978477951549468) (lf 88521223348365) (lf 88521223348365)) (node (lf 15235375299) (lf 1080980466318393428) (lf 15235375299) (lf 15235375299)) (node (lf 108203214782563847118798886) (lf 8191075029336124031002) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3359063))) (node (node (node (lf 9463472261) (lf 12482723847) (lf 9463472261) (lf 9463472261)) (node (lf 88859811120682653817520134) (lf 1008900882987483180) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 16040714443) (lf 999895882152001584) (lf 16040714443) (lf 16040714443)) (node (lf 13577312605488510992432) (lf 8781623053369664536624) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1695919) (lf 1080963973643681816) (lf 1695919) (lf 1695919)) (node (lf 7449600047) (lf 8486529194683838267446) (lf 7449600047) (lf 7449600047)) (node (lf 9076770979996205891734) (lf 675616915288408076) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 761917)) (node (node (lf 963870386419851398) (lf 9150359765465805717532) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 94905178124558541550665754) (lf 15033417824) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 123160269275294) (lf 8191048005539336503318) (lf 123160269275294) (lf 123160269275294)) (lf 3227943)) (node (node (lf 6375596059) (lf 131952670539816) (lf 6375596059) (lf 6375596059)) (node (lf 15369543813) (lf 1080980467258097748) (lf 15369543813) (lf 15369543813)) (node (lf 66527500755045) (lf 747685504442744864) (lf 66527500755045) (lf 66527500755045)) (lf 3514795))) (node (node (node (lf 1368199) (lf 117656804606038) (lf 1368199) (lf 1368199)) (node (lf 3288670247) (lf 125356405981236) (lf 3288670247) (lf 3288670247)) (node (lf 14295916691) (lf 5903633718300100444168) (lf 14295916691) (lf 14295916691)) (node (lf 811059) (lf 972881980096708670) (lf 811059) (lf 811059))) (node (node (lf 10805715081) (lf 1026932871938015256) (lf 10805715081) (lf 10805715081)) (node (lf 11216124826914795126800) (lf 131953878499386) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 123709622509781) (lf 7453340366678639755276) (lf 123709622509781) (lf 123709622509781)) (lf 14093884496544365527102)) (node (node (lf 2214797321) (lf 126454307012636) (lf 2214797321) (lf 2214797321)) (node (lf 12685107373) (lf 9150539935839179931724) (lf 12685107373) (lf 12685107373)) (node (lf 1153045214564942040) (lf 765694407004733462) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3277113)) (node (node (lf 53328528777241) (lf 8855464068462118993960) (lf 53328528777241) (lf 53328528777241)) (node (lf 15503843527) (lf 1117010363788755030) (lf 15503843527) (lf 15503843527)) (node (lf 16040878283) (lf 882793494874718240) (lf 16040878283) (lf 16040878283)) (lf 3342703))) (node (node (node (lf 42334217805837) (lf 954855485616750616) (lf 42334217805837) (lf 42334217805837)) (node (lf 10994466657705893576714) (lf 98964502954036) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 119311307415701) (lf 8781397851398063046664) (lf 119311307415701) (lf 119311307415701)) (node (lf 2007221) (lf 972888577166475338) (lf 2007221) (lf 2007221))) (node (node (lf 29139004497941) (lf 1035945568885194776) (lf 29139004497941) (lf 29139004497941)) (node (lf 4094074901) (lf 13690945612) (lf 4094074901) (lf 4094074901)) (node (lf 6510321755) (lf 8191029990041315360788) (lf 6510321755) (lf 6510321755)) (lf 3293449)) (node (node (lf 102265051635858) (lf 9150539909450900865052) (lf 102265051635858) (lf 102265051635858)) (node (lf 105015844192414) (lf 9150611993433217990732) (lf 105015844192414) (lf 105015844192414)) (node (lf 1859747) (lf 8781541974282720559126) (lf 1859747) (lf 1859747)) (lf 3260743)) (node (node (lf 1400995) (lf 116559775957036) (lf 1400995) (lf 1400995)) (node (lf 99739700883462732043010058) (lf 8855473106447699329120) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1974509) (lf 792724799251415078) (lf 1974509) (lf 1974509)) (lf 3506553)))) (node (node (node (node (lf 1204359) (lf 126452897726488) (lf 1204359) (lf 1204359)) (node (lf 810742502202294404) (lf 963864884297777196) (lf 810742502202294404) (lf 810742502202294404)) (node (lf 5436465227) (lf 720652914447876108) (lf 5436465227) (lf 5436465227)) (node (lf 16175194287) (lf 999892582744703018) (lf 16175194287) (lf 16175194287))) (node (node (lf 647199) (lf 1026919677798285336) (lf 647199) (lf 647199)) (node (lf 12684992653) (lf 8412670160794827784246) (lf 12684992653) (lf 12684992653)) (node (lf 119311441649815) (lf 7010429357724455305228) (lf 119311441649815) (lf 119311441649815)) (lf 13872496543863466164312)) (node (node (lf 84022336846697872777953286) (lf 126452293746712) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3691323417) (lf 136353804124246) (lf 3691323417) (lf 3691323417)) (node (lf 69825498701911) (lf 855765300040679444) (lf 69825498701911) (lf 69825498701911)) (lf 3277083)) (node (node (lf 8117288054694580748428) (lf 9150359772062875484200) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 55531042086981) (lf 8486511196778003169364) (lf 55531042086981) (lf 55531042086981)) (node (lf 127008828350631) (lf 7969849208440028119066) (lf 127008828350631) (lf 127008828350631)) (lf 3342681))) (node (node (node (lf 10000375941) (lf 14362402902) (lf 10000375941) (lf 10000375941)) (node (lf 100617059377319) (lf 1026915281496997932) (lf 100617059377319) (lf 100617059377319)) (node (lf 1071978770998051014) (lf 5460866824533992112136) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1153054011731837104) (lf 8191237178713918963774) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 2214731789) (lf 1116994970222805016) (lf 2214731789) (lf 2214731789)) (node (lf 16040468655) (lf 8855473083357955145782) (lf 16040468655) (lf 16040468655)) (node (lf 53332287348821) (lf 7010456379322219577356) (lf 53332287348821) (lf 53332287348821)) (lf 2105565)) (node (node (lf 48929945346069) (lf 100066027552796) (lf 48929945346069) (lf 48929945346069)) (node (lf 104466222637226) (lf 15301853284) (lf 104466222637226) (lf 104466222637226)) (node (lf 53332690018385) (lf 7010483406417541988374) (lf 53332690018385) (lf 53332690018385)) (lf 3195179)) (node (node (lf 10805829787) (lf 8265060171711282511912) (lf 10805829787) (lf 10805829787)) (node (lf 8412670172895966150788) (lf 1117010363385856086) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 66527500754985) (lf 7010555469509138186272) (lf 66527500754985) (lf 66527500754985)) (lf 3457381))) (node (node (node (lf 9739988966106397196292) (lf 756690501989793816) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 7046766631) (lf 12080627764) (lf 7046766631) (lf 7046766631)) (node (lf 1744981) (lf 675614717875765256) (lf 1744981) (lf 1744981)) (node (lf 2007267) (lf 999906876395864132) (lf 2007267) (lf 2007267))) (node (node (lf 1204243) (lf 112158642372632) (lf 1204243) (lf 1204243)) (node (lf 132503030833321) (lf 1026922976333479994) (lf 132503030833321) (lf 132503030833321)) (node (lf 16711885015) (lf 7453376395475658784780) (lf 16711885015) (lf 16711885015)) (lf 17248952545)) (node (node (lf 1269787) (lf 7822338307344378200092) (lf 1269787) (lf 1269787)) (node (lf 12684992669) (lf 963882478899740748) (lf 12684992669) (lf 12684992669)) (node (lf 1153045214564909216) (lf 8191147084731138834454) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3440955)) (node (node (lf 10625756950164884619280) (lf 9150666016837537234984) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 14564253893) (lf 1035953265466703962) (lf 14564253893) (lf 14564253893)) (node (lf 130857723248842) (lf 909815091028377632) (lf 130857723248842) (lf 130857723248842)) (lf 3457393))) (node (node (node (lf 95118293082253) (lf 810742494416699416) (lf 95118293082253) (lf 95118293082253)) (node (lf 12550758563) (lf 837769594705231926) (lf 12550758563) (lf 12550758563)) (node (lf 9003002017000365523092) (lf 7969849198544423469064) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8121147479) (lf 122052770775120) (lf 8121147479) (lf 8121147479))) (node (node (lf 83417800140907063963435012) (lf 123151745499160) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1499191) (lf 131955086458956) (lf 1499191) (lf 1499191)) (node (lf 6510321749) (lf 7305604288900155785236) (lf 6510321749) (lf 6510321749)) (lf 3260685)) (node (node (lf 18143888236557) (lf 1080949679992815644) (lf 18143888236557) (lf 18143888236557)) (node (lf 1597507) (lf 9150666036628746534988) (lf 1597507) (lf 1597507)) (node (lf 13134604257418382426180) (lf 82470352060438) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3293515)) (node (node (lf 15235113123) (lf 126455380754476) (lf 15235113123) (lf 15235113123)) (node (lf 13893214411) (lf 1080987064327864416) (lf 13893214411) (lf 13893214411)) (node (lf 16175177957) (lf 7305766428382346068006) (lf 16175177957) (lf 16175177957)) (lf 3391869))))) (node (node (node (node (node (lf 286725) (lf 3539325) (lf 286725) (lf 286725)) (node (lf 15369347235) (lf 918828888023990316) (lf 15369347235) (lf 15369347235)) (node (lf 44535388921925) (lf 9150666049822886068324) (lf 44535388921925) (lf 44535388921925)) (node (lf 15906480301) (lf 8781505954281794551846) (lf 15906480301) (lf 15906480301))) (node (node (lf 774704907479523460) (lf 954857684640038936) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 33538393350157) (lf 123157516910646) (lf 33538393350157) (lf 33538393350157)) (node (lf 48934106488855) (lf 8781541966586139164680) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986798679) (lf 1071978764487688286) (lf 7986798679) (lf 7986798679))) (node (node (lf 117108525670533) (lf 1026943867054456856) (lf 117108525670533) (lf 117108525670533)) (node (lf 105015642742935) (lf 123159530176596) (lf 105015642742935) (lf 105015642742935)) (node (lf 6241755165) (lf 7453205263087864905748) (lf 6241755165) (lf 6241755165)) (lf 3293455)) (node (node (lf 85837127663781805736280084) (lf 9150593952646429409308) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 13624713411) (lf 8486466160781729382484) (lf 13624713411) (lf 13624713411)) (node (lf 1892455) (lf 8781650060673777647638) (lf 1892455) (lf 1892455)) (lf 3293521))) (node (node (node (lf 1089541) (lf 12080021511) (lf 1089541) (lf 1089541)) (node (lf 1026919682631073924) (lf 1026915279752085548) (lf 1026919682631073924) (lf 1026919682631073924)) (node (lf 6375989323) (lf 720657312494387220) (lf 6375989323) (lf 6375989323)) (node (lf 1974385) (lf 8781541988576371720240) (lf 1974385) (lf 1974385))) (node (node (lf 1433745) (lf 918834384642424856) (lf 1433745) (lf 1433745)) (node (lf 4228259887) (lf 8486466144289054965814) (lf 4228259887) (lf 4228259887)) (node (lf 135804653068487) (lf 7969660049559096819724) (lf 135804653068487) (lf 135804653068487)) (lf 140754200461528)) (node (node (lf 100615985488019) (lf 8855193845887406506012) (lf 100615985488019) (lf 100615985488019)) (node (lf 8120606745) (lf 16107044954) (lf 8120606745) (lf 8120606745)) (node (lf 105784551419033653416149022) (lf 972858889278717972) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3178785)) (node (node (lf 1302559) (lf 112161460944936) (lf 1302559) (lf 1302559)) (node (lf 125907840311491) (lf 8855464092651374805076) (lf 125907840311491) (lf 125907840311491)) (node (lf 1108016365720846534) (lf 8191327230915257237530) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3277151))) (node (node (node (lf 1613957) (lf 15301640203) (lf 1613957) (lf 1613957)) (node (lf 127005875364007) (lf 100067638165556) (lf 127005875364007) (lf 127005875364007)) (node (lf 12396716473473078755344) (lf 630578719991365640) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 974965) (lf 8781541996272953114686) (lf 974965) (lf 974965))) (node (node (lf 5435957257) (lf 15033171992) (lf 5435957257) (lf 5435957257)) (node (lf 16040452263) (lf 1116992771602710582) (lf 16040452263) (lf 16040452263)) (node (lf 66526426882073) (lf 7010483400919983849484) (lf 66526426882073) (lf 66526426882073)) (lf 1941693)) (node (node (lf 48929945346057) (lf 837755301054070812) (lf 48929945346057) (lf 48929945346057)) (node (lf 4094124085) (lf 16107159664) (lf 4094124085) (lf 4094124085)) (node (lf 12986944728738600517712) (lf 720658410730946582) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3178801)) (node (node (lf 12819095707) (lf 9150539916047970631720) (lf 12819095707) (lf 12819095707)) (node (lf 12027736550504384708614) (lf 9150593984532266614870) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 13282196226605860044900) (lf 8781442900588476366880) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3457383))) (node (node (node (lf 11342585993) (lf 1008892084880637976) (lf 11342585993) (lf 11342585993)) (node (lf 7046766601) (lf 8855392017465150701620) (lf 7046766601) (lf 7046766601)) (node (lf 102762974708232082422267924) (lf 8191075019440519381000) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 991349) (lf 972886378143219782) (lf 991349) (lf 991349))) (node (node (lf 10403094675) (lf 1035944469373550616) (lf 10403094675) (lf 10403094675)) (node (lf 1080961229026295952) (lf 9150620990736868098106) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 52232909840411) (lf 972854492306014220) (lf 52232909840411) (lf 52232909840411)) (lf 3350935)) (node (node (lf 85232590957989897410068490) (lf 8855355975473992138780) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 11732412989545260630046) (lf 112158642487372) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1876195) (lf 8191210135125922136086) (lf 1876195) (lf 1876195)) (lf 3277119)) (node (node (lf 123156108132508) (lf 819749698637578284) (lf 123156108132508) (lf 123156108132508)) (node (lf 118760544960648) (lf 126452293746778) (lf 118760544960648) (lf 118760544960648)) (node (lf 1941613) (lf 8191327234213792120864) (lf 1941613) (lf 1941613)) (lf 3506547)))) (node (node (node (node (lf 548875) (lf 3441023) (lf 548875) (lf 548875)) (node (lf 15369347241) (lf 8855355984270085161004) (lf 15369347241) (lf 15369347241)) (node (lf 121509793849541) (lf 1080990362862747750) (lf 121509793849541) (lf 121509793849541)) (node (lf 69826572574799) (lf 972868785957175334) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 253969) (lf 1026915279751708696) (lf 253969) (lf 253969)) (node (lf 11068532865974057410572) (lf 136351656640566) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 103367511432038389123694614) (lf 999873891047030792) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 16712130743)) (node (node (lf 954848892909928580) (lf 123153758814232) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 104465886920854) (lf 136353669906516) (lf 104465886920854) (lf 104465886920854)) (node (lf 14832804045) (lf 720657311219318804) (lf 14832804045) (lf 14832804045)) (lf 3211543)) (node (node (lf 88521223397517) (lf 9150620974244193681436) (lf 88521223397517) (lf 88521223397517)) (node (lf 14161600707) (lf 1008922871206723668) (lf 14161600707) (lf 14161600707)) (node (lf 61029808365639) (lf 7305631313796454940698) (lf 61029808365639) (lf 61029808365639)) (lf 3424597))) (node (node (node (lf 1409392645) (lf 12214919222) (lf 1409392645) (lf 1409392645)) (node (lf 56628540203047) (lf 8412724198492798189612) (lf 56628540203047) (lf 56628540203047)) (node (lf 7449862223) (lf 999887086058979360) (lf 7449862223) (lf 7449862223)) (node (lf 62129722695761) (lf 96764003221552) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1695879) (lf 1008906378532012056) (lf 1695879) (lf 1695879)) (node (lf 7449468971) (lf 8412724203990356328502) (lf 7449468971) (lf 7449468971)) (node (lf 9076798002144061571270) (lf 6493929530858903093260) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 1007709)) (node (node (lf 819742003734659206) (lf 7822194192156302082076) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1531963) (lf 126458870415456) (lf 1531963) (lf 1531963)) (node (lf 123160269340878) (lf 7010456384819777716246) (lf 123160269340878) (lf 123160269340878)) (lf 3326241)) (node (node (lf 6375612447) (lf 123156577386536) (lf 6375612447) (lf 6375612447)) (node (lf 13758931077) (lf 9150621005030519259220) (lf 13758931077) (lf 13758931077)) (node (lf 1108016365720617126) (lf 7231871362397781671968) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3408225))) (node (node (node (lf 581639) (lf 16643981319) (lf 581639) (lf 581639)) (node (lf 8486322024707362447494) (lf 117659824472116) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 6107619411) (lf 5903624711100845686792) (lf 6107619411) (lf 6107619411)) (node (lf 1007715) (lf 999903577189777470) (lf 1007715) (lf 1007715))) (node (node (lf 9731940489) (lf 16643981336) (lf 9731940489) (lf 9731940489)) (node (lf 11215841098488869093392) (lf 123157785346106) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 66526963769369) (lf 720652913172807692) (lf 66526963769369) (lf 66526963769369)) (lf 14093884496544902529118)) (node (node (lf 48930482233365) (lf 10469720092) (lf 48930482233365) (lf 48930482233365)) (node (lf 4094074909) (lf 8412670172889455689804) (lf 4094074909) (lf 4094074909)) (node (lf 141302345490593) (lf 7969741119849947774998) (lf 141302345490593) (lf 141302345490593)) (lf 3326257)) (node (node (lf 14966841503) (lf 9150593959243499175976) (lf 14966841503) (lf 14966841503)) (node (lf 14430036163) (lf 1035945570495938646) (lf 14430036163) (lf 14430036163)) (node (lf 16040960171) (lf 7969849211738563002400) (lf 16040960171) (lf 16040960171)) (lf 3162479))) (node (node (node (lf 352267) (lf 1116978477548142616) (lf 352267) (lf 352267)) (node (lf 11879653513) (lf 9150548929844295155764) (lf 11879653513) (lf 11879653513)) (node (lf 119311307530389) (lf 7305658325498614562824) (lf 119311307530389) (lf 119311307530389)) (node (lf 2040053) (lf 1071965570348154950) (lf 2040053) (lf 2040053))) (node (node (lf 14161240211) (lf 117653784674328) (lf 14161240211) (lf 14161240211)) (node (lf 3959873587) (lf 1116994970625966138) (lf 3959873587) (lf 3959873587)) (node (lf 104576584816600607743361050) (lf 6493929535256949604372) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3211529)) (node (node (lf 837756402579759250) (lf 8412670146501176623132) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 105015911309471) (lf 1008918475173527628) (lf 105015911309471) (lf 105015911309471)) (node (lf 15504007363) (lf 882787997316579350) (lf 15504007363) (lf 15504007363)) (lf 3162439)) (node (node (lf 1335331) (lf 9150422824656682041388) (lf 1335331) (lf 1335331)) (node (lf 14497120392) (lf 8855464099248444571744) (lf 14497120392) (lf 14497120392)) (node (lf 7315693645) (lf 1071944679627227168) (lf 7315693645) (lf 7315693645)) (lf 3424633)))) (node (node (node (node (lf 1204357) (lf 196615) (lf 1204357) (lf 1204357)) (node (lf 12148121733) (lf 8412670155297269645356) (lf 12148121733) (lf 12148121733)) (node (lf 8707854107422429315212) (lf 1103463281961631756) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13503584176538181550126) (lf 891806191687614506) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 385035) (lf 12080021528) (lf 385035) (lf 385035)) (node (lf 11611234445) (lf 7896161326730020814902) (lf 11611234445) (lf 11611234445)) (node (lf 135804653084887) (lf 6124985642184786214924) (lf 135804653084887) (lf 135804653084887)) (lf 1117028512710705334)) (node (node (lf 1237015) (lf 125352782102552) (lf 1237015) (lf 1237015)) (node (lf 3691421737) (lf 125358687682646) (lf 3691421737) (lf 3691421737)) (node (lf 1826911) (lf 7305766418486741418004) (lf 1826911) (lf 1826911)) (lf 3326231)) (node (node (lf 121506840682645) (lf 94569274638376) (lf 121506840682645) (lf 121506840682645)) (node (lf 8338874188302428700867) (lf 1117009263874228308) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 108203214782563297027211302) (lf 720660609754202138) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3408215))) (node (node (node (lf 10000343173) (lf 12482723851) (lf 10000343173) (lf 10000343173)) (node (lf 88859811120685952419553286) (lf 8486529189186280128556) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14966972615) (lf 96765278486576) (lf 14966972615) (lf 14966972615)) (node (lf 132507192107185) (lf 999895881279586352) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 927837191354318982) (lf 1116992771199516696) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 11879702699) (lf 8855464076158700388406) (lf 11879702699) (lf 11879702699)) (node (lf 9076798002144061472918) (lf 675616916899020812) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 14020074998952721350716)) (node (node (lf 7896026205551422750854) (lf 98966515908636) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 105016045559979) (lf 126459138850916) (lf 105016045559979) (lf 105016045559979)) (node (lf 1008928926440472734) (lf 693636812966674454) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3260711)) (node (node (lf 4228112407) (lf 136350717116456) (lf 4228112407) (lf 4228112407)) (node (lf 125908377247941) (lf 1117009264277127252) (lf 125908377247941) (lf 125908377247941)) (node (lf 57731273498665) (lf 7969741125347505913888) (lf 57731273498665) (lf 57731273498665)) (lf 3375461))) (node (node (node (lf 1630343) (lf 117656200593419) (lf 1630343) (lf 1630343)) (node (lf 26940786663433) (lf 126455917625396) (lf 26940786663433) (lf 26940786663433)) (node (lf 14430134467) (lf 7010438362724686807048) (lf 14430134467) (lf 14430134467)) (node (lf 679987) (lf 999903577860980798) (lf 679987) (lf 679987))) (node (node (lf 11879456905) (lf 1035940071326973976) (lf 11879456905) (lf 11879456905)) (node (lf 11216124826914795094032) (lf 136351925076026) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 14564384981) (lf 7969849200743446724620) (lf 14564384981) (lf 14564384981)) (lf 115457101795695841518534718)) (node (node (lf 48930482233353) (lf 131951865233436) (lf 48930482233353) (lf 48930482233353)) (node (lf 12685107357) (lf 954875279644983372) (lf 12685107357) (lf 12685107357)) (node (lf 1013431976714764448) (lf 7010555464011580047382) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3309881)) (node (node (lf 53328528744465) (lf 9150611973642008690728) (lf 53328528744465) (lf 53328528744465)) (node (lf 15503909063) (lf 1026943867054456922) (lf 15503909063) (lf 15503909063)) (node (lf 16040878251) (lf 7453376406470775062560) (lf 16040878251) (lf 16040878251)) (lf 3375473))) (node (node (node (lf 80999653353768227677749252) (lf 1008898681950502936) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 10994520702000933650442) (lf 9150593965840568942644) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 9003002018649834406084) (lf 792708306576998408) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2023543) (lf 999917870841004112) (lf 2023543) (lf 2023543))) (node (node (lf 46731190542357) (lf 1080981565829988376) (lf 46731190542357) (lf 46731190542357)) (node (lf 11363716799950764785684) (lf 123158993305676) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 6241869909) (lf 675621314945531924) (lf 6241869909) (lf 6241869909)) (lf 3326217)) (node (node (lf 102265185853586) (lf 954848891365916700) (lf 102265185853586) (lf 102265185853586)) (node (lf 105015844126878) (lf 1026932873683042380) (lf 105015844126878) (lf 105015844126878)) (node (lf 1876069) (lf 909809593470238742) (lf 1876069) (lf 1876069)) (lf 3293511)) (node (node (lf 1859747) (lf 117659287601196) (lf 1859747) (lf 1859747)) (node (lf 12175202411205714526218) (lf 9150621011627589025888) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 1941733) (lf 7969786164642314584102) (lf 1941733) (lf 1941733)) (lf 3187075)))) (node (node (node (node (lf 1335443) (lf 11275395112) (lf 1335443) (lf 1335443)) (node (lf 1026919682631073954) (lf 8486466138791496826924) (lf 1026919682631073954) (lf 1026919682631073954)) (node (lf 5436465223) (lf 792710508485935116) (lf 5436465223) (lf 5436465223)) (node (lf 132507192058063) (lf 7969849220534656024624) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 647215) (lf 1080962874132037656) (lf 647215) (lf 647215)) (node (lf 8707709976289488486540) (lf 8486457137089800208438) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 135804250415255) (lf 7231790286609372577804) (lf 135804250415255) (lf 135804250415255)) (lf 141303956299993)) (node (node (lf 84023517438318590189256710) (lf 1117024657037197336) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 8120623145) (lf 14362329174) (lf 8120623145) (lf 8120623145)) (node (lf 69825498701855) (lf 8781505944386189901844) (lf 69825498701855) (lf 69825498701855)) (lf 3326235)) (node (node (lf 8117414157133615939732) (lf 98967321215016) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 13758931139) (lf 8855446078252865290324) (lf 13758931139) (lf 13758931139)) (node (lf 135805726941383) (lf 8191210137324945391642) (lf 135805726941383) (lf 135805726941383)) (lf 3359067))) (node (node (node (lf 1155205) (lf 15033171975) (lf 1155205) (lf 1155205)) (node (lf 127005338443943) (lf 9150620983040286703660) (lf 127005338443943) (lf 127005338443943)) (node (lf 62128917192781) (lf 5682227753418909384712) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507124990128) (lf 882809987549134910) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 3288473613) (lf 13690830872) (lf 3288473613) (lf 3288473613)) (node (lf 11745452199) (lf 9150620988537844842550) (lf 11745452199) (lf 11745452199)) (node (lf 66526426882133) (lf 7305604284502109274124) (lf 66526426882133) (lf 66526426882133)) (lf 2105533)) (node (node (lf 18143619768329) (lf 7822239228152575868956) (lf 18143619768329) (lf 18143619768329)) (node (lf 104466222637210) (lf 131956831289446) (lf 104466222637210) (lf 104466222637210)) (node (lf 53332690018337) (lf 7305631311597431685142) (lf 53332690018337) (lf 53332690018337)) (lf 3244331)) (node (node (lf 10805829783) (lf 8855355982071061905448) (lf 10805829783) (lf 10805829783)) (node (lf 1630279) (lf 117656200626262) (lf 1630279) (lf 1630279)) (node (lf 66528037642341) (lf 792721500716531744) (lf 66528037642341) (lf 66528037642341)) (lf 3506533))) (node (node (node (lf 9740061023700435124228) (lf 774704900767711256) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 57727112241161) (lf 918833286070501428) (lf 57727112241161) (lf 57727112241161)) (node (lf 48933972369477) (lf 5903651732698609958920) (lf 48933972369477) (lf 48933972369477)) (node (lf 2023651) (lf 7969903275824812474438) (lf 2023651) (lf 2023651))) (node (node (lf 1543675923) (lf 963886874261880856) (lf 1543675923) (lf 1543675923)) (node (lf 132503030800529) (lf 102263037837370) (lf 132503030800529) (lf 132503030800529)) (node (lf 15101272277) (lf 891789699013197836) (lf 15101272277) (lf 15101272277)) (lf 141303889133792)) (node (node (lf 50031738724379) (lf 918820091930968092) (lf 50031738724379) (lf 50031738724379)) (node (lf 1564735) (lf 1008918473160212556) (lf 1564735) (lf 1564735)) (node (lf 1153045214430691488) (lf 792716004769005590) (lf 1153045214430691488) (lf 1153045214430691488)) (lf 3506491)) (node (node (lf 123705863954589) (lf 1116985075021316136) (lf 123705863954589) (lf 123705863954589)) (node (lf 13356277897) (lf 1080989262411497562) (lf 13356277897) (lf 13356277897)) (node (lf 130857723248810) (lf 909815092638990368) (lf 130857723248810) (lf 130857723248810)) (lf 3482023))) (node (node (node (lf 112710479126669) (lf 819749693805658136) (lf 112710479126669) (lf 112710479126669)) (node (lf 837765199746654370) (lf 112162400469046) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 9003002018649834291348) (lf 8191210127429340741640) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 8121147447) (lf 1071978764487606352) (lf 8121147447) (lf 8121147447))) (node (node (lf 99516339626131) (lf 125351037190168) (lf 99516339626131) (lf 99516339626131)) (node (lf 4228309031) (lf 136353133035596) (lf 4228309031) (lf 4228309031)) (node (lf 6510321741) (lf 7969687075554907602964) (lf 6510321741) (lf 6510321741)) (lf 3162383)) (node (node (lf 33537319477275) (lf 1116978477548650524) (lf 33537319477275) (lf 33537319477275)) (node (lf 4765294659) (lf 1117004866230616140) (lf 4765294659) (lf 4765294659)) (node (lf 13134604257418583777348) (lf 8191327228716233981974) (lf 13134604257418583777348) (lf 13134604257418583777348)) (lf 3342667)) (node (node (lf 11611218083) (lf 131952938975276) (lf 11611218083) (lf 11611218083)) (node (lf 13758980291) (lf 1117015861346893920) (lf 13758980291) (lf 13758980291)) (node (lf 16175177933) (lf 855775194034716710) (lf 16175177933) (lf 16175177933)) (lf 3416479))))) (node (node (node (node (node (lf 548869) (lf 3359103) (lf 548869) (lf 548869)) (node (lf 15369412771) (lf 8265060173910305767468) (lf 15369412771) (lf 15369412771)) (node (lf 44535388921869) (lf 1080989263351119972) (lf 44535388921869) (lf 44535388921869)) (node (lf 1957999) (lf 7969885243834116915238) (lf 1957999) (lf 1957999))) (node (node (lf 918828891648401540) (lf 963864884028997656) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 59926672416781) (lf 125356540198966) (lf 59926672416781) (lf 59926672416781)) (node (lf 52232641372183) (lf 909801896888844296) (lf 52232641372183) (lf 52232641372183)) (lf 7986667575)) (node (node (lf 117110136348821) (lf 1035951066443415576) (lf 117110136348821) (lf 117110136348821)) (node (lf 135802505322663) (lf 125358553464916) (lf 135802505322663) (lf 135802505322663)) (node (lf 15101305045) (lf 720657309608706068) (lf 15101305045) (lf 15101305045)) (lf 3326223)) (node (node (lf 85837127663780156267462668) (lf 8855464061865049227292) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 14161584323) (lf 8855401042256591503444) (lf 14161584323) (lf 14161584323)) (node (lf 61029942616135) (lf 1071939182069088278) (lf 61029942616135) (lf 61029942616135)) (lf 3342673))) (node (node (node (lf 872488965) (lf 12080701492) (lf 872488965) (lf 872488965)) (node (lf 1368103) (lf 1080958476085837868) (lf 1368103) (lf 1368103)) (node (lf 7449731147) (lf 720658412006014998) (lf 7449731147) (lf 7449731147)) (node (lf 62129856913489) (lf 7969903263730184568880) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1695889) (lf 954863182198259736) (lf 1695889) (lf 1695889)) (node (lf 7449485359) (lf 9150548930943806783542) (lf 7449485359) (lf 7449485359)) (node (lf 122609976533143) (lf 8191020978444014092300) (lf 122609976533143) (lf 122609976533143)) (lf 1040507)) (node (node (lf 118208171532435) (lf 9150341751067296202780) (lf 118208171532435) (lf 118208171532435)) (node (lf 8120508441) (lf 16643981402) (lf 8120508441) (lf 8120508441)) (node (lf 105785658228184424395685918) (lf 81370840432660) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3211553)) (node (node (lf 2214846491) (lf 116559507521576) (lf 2214846491) (lf 2214846491)) (node (lf 125908377182403) (lf 9150611997831264501844) (lf 125908377182403) (lf 125908377182403)) (node (lf 1108016365720846502) (lf 972862188887408666) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3318163))) (node (node (node (lf 73735) (lf 15436144742) (lf 73735) (lf 73735)) (node (lf 6715398561535624495238) (lf 102266661453876) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1728595) (lf 7969624018563054534664) (lf 1728595) (lf 1728595)) (node (lf 1007735) (lf 7969903271426765963326) (lf 1007735) (lf 1007735))) (node (node (lf 3288604689) (lf 15301640216) (lf 3288604689) (lf 3288604689)) (node (lf 16040583343) (lf 112162668904506) (lf 16040583343) (lf 16040583343)) (node (lf 66526963769429) (lf 7305631306099873546252) (lf 66526963769429) (lf 66526963769429)) (lf 1810621)) (node (node (lf 5972893719) (lf 112160655638556) (lf 5972893719) (lf 5972893719)) (node (lf 4094124077) (lf 16644030584) (lf 4094124077) (lf 4094124077)) (node (lf 12986944728738600517664) (lf 8781370837496880168982) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3211569)) (node (node (lf 14966579355) (lf 8265105207707556298792) (lf 14966579355) (lf 14966579355)) (node (lf 12027736550504854511622) (lf 1008923972731666518) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 13282196226605860044840) (lf 7231979448788838760480) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3178857))) (node (node (node (lf 756683911430455428) (lf 1026906483658555416) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 11879653543) (lf 9150539922645040398388) (lf 11879653543) (lf 11879653543)) (node (lf 102762974726246480931749908) (lf 720650714149552136) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 958565) (lf 8781623065464292442182) (lf 958565) (lf 958565))) (node (node (lf 14161191059) (lf 1080980466318344216) (lf 14161191059) (lf 14161191059)) (node (lf 1080961228892078224) (lf 1035930177333149754) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 104576584825608357357961290) (lf 999876090070286348) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3482023)) (node (node (lf 102815008792731) (lf 9150503880653881835548) (lf 102815008792731) (lf 102815008792731)) (node (lf 11732696719070564040734) (lf 8486511192379956658252) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 15369789635) (lf 855766399552307222) (lf 15369789635) (lf 15369789635)) (lf 3309887)) (node (node (lf 1008894837821505680) (lf 102266124582956) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 13289160840) (lf 1117024657037197402) (lf 13289160840) (lf 13289160840)) (node (lf 7584194661) (lf 972865487422292000) (lf 7584194661) (lf 7584194661)) (lf 3252619)))) (node (node (node (node (lf 286739) (lf 3506559) (lf 286739) (lf 286739)) (node (lf 12148088965) (lf 9150503889449974857772) (lf 12148088965) (lf 12148088965)) (node (lf 112713566560397) (lf 1117019159881777254) (lf 112713566560397) (lf 112713566560397)) (node (lf 69826438291535) (lf 999890383721447462) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 385041) (lf 1080958476085461016) (lf 385041) (lf 385041)) (node (lf 11879686315) (lf 12214845494) (lf 11879686315) (lf 11879686315)) (node (lf 119311441748167) (lf 5534689831825006821388) (lf 119311441748167) (lf 119311441748167)) (lf 16577781975)) (node (node (lf 954862087519248530) (lf 1035953265466703896) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 135252682399910) (lf 14228111444) (lf 135252682399910) (lf 135252682399910)) (node (lf 14832803997) (lf 7010510426915794632724) (lf 14832803997) (lf 14832803997)) (lf 3227927)) (node (node (lf 86322065875085) (lf 1035913684658733084) (lf 86322065875085) (lf 86322065875085)) (node (lf 15235342531) (lf 1026937269984641108) (lf 15235342531) (lf 15235342531)) (node (lf 61029808136231) (lf 720660608143589402) (lf 61029808136231) (lf 61029808136231)) (lf 3473749))) (node (node (node (lf 4630618117) (lf 12214255627) (lf 4630618117) (lf 4630618117)) (node (lf 88858040197222780681601030) (lf 8855446056262632734764) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13893198023) (lf 999887086461632544) (lf 13893198023) (lf 13893198023)) (node (lf 62129454063665) (lf 8191327243009885143088) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1433759) (lf 1026920777309929496) (lf 1433759) (lf 1433759)) (node (lf 4228243495) (lf 9150593966940080570422) (lf 4228243495) (lf 4228243495)) (node (lf 8191327264458147414166) (lf 7231799293808627335180) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 893021)) (node (node (lf 963857191810515078) (lf 8412490002516081475612) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 34638576115739) (lf 131956428636256) (lf 34638576115739) (lf 34638576115739)) (node (lf 1008928926440472734) (lf 693636811356061718) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3162407)) (node (node (lf 2080595991) (lf 125355600674856) (lf 2080595991) (lf 2080595991)) (node (lf 15369674949) (lf 1035944470984310868) (lf 15369674949) (lf 15369674949)) (node (lf 9076870067985174806694) (lf 7305658338692754096160) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3440993))) (node (node (node (lf 1122439) (lf 16644104312) (lf 1122439) (lf 1122439)) (node (lf 8486322024707295297670) (lf 12080332852) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14430150867) (lf 7010429355525432049672) (lf 14430150867) (lf 14430150867)) (node (lf 1007699) (lf 104460584615998) (lf 1007699) (lf 1007699))) (node (node (lf 10805715085) (lf 1032216) (lf 10805715085) (lf 10805715085)) (node (lf 11216124826914795126824) (lf 125356808634426) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 12691792317210438565912) (lf 8781442889593360089100) (lf 12691792317210438565912) (lf 12691792317210438565912)) (lf 14093884496544902529086)) (node (node (lf 1677893641) (lf 123155772080156) (lf 1677893641) (lf 1677893641)) (node (lf 4094009373) (lf 8486457149184428113996) (lf 4094009373) (lf 4094009373)) (node (lf 123709890961569) (lf 8191102048734865047574) (lf 123709890961569) (lf 123709890961569)) (lf 3424565)) (node (node (lf 8191210140627843104918) (lf 1008898683964227624) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 15503777987) (lf 9150666042126304673878) (lf 15503777987) (lf 15503777987)) (node (lf 15906660523) (lf 8191210140623480274976) (lf 15906660523) (lf 15906660523)) (lf 3285391))) (node (node (node (lf 614411) (lf 85770362912792) (lf 614411) (lf 614411)) (node (lf 96768366002312) (lf 963869284760207412) (lf 96768366002312) (lf 96768366002312)) (node (lf 117112149942421) (lf 7969741112153366380552) (lf 117112149942421) (lf 117112149942421)) (node (lf 2007269) (lf 111057654382666) (lf 2007269) (lf 2007269))) (node (node (lf 945840594210685075) (lf 1008923970718318616) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 1482805) (lf 116561923440716) (lf 1482805) (lf 1482805)) (node (lf 104576584825607806998102042) (lf 7010438369321756573716) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3227913)) (node (node (lf 86871888846994) (lf 8486457122796149047324) (lf 86871888846994) (lf 86871888846994)) (node (lf 860289795624386718) (lf 8486529206778466173004) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15504007331) (lf 7969885235038023893014) (lf 15504007331) (lf 15504007331)) (lf 3211591)) (node (node (lf 2886000675) (lf 837764097147093036) (lf 2886000675) (lf 2886000675)) (node (lf 1663051) (lf 9150612004428334268512) (lf 1663051) (lf 1663051)) (node (lf 7315693613) (lf 7010528451209908797478) (lf 7315693613) (lf 7315693613)) (lf 3449251)))) (node (node (node (node (lf 1335429) (lf 1105944) (lf 1335429) (lf 1335429)) (node (lf 15369412781) (lf 8855392013067104190508) (lf 15369412781) (lf 15369412781)) (node (lf 1062970472097415308) (lf 666609718919331852) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16175194343) (lf 93465468338218) (lf 16175194343) (lf 16175194343))) (node (node (lf 647179) (lf 954862082686615576) (lf 647179) (lf 647179)) (node (lf 12685025453) (lf 954863182601158710) (lf 12685025453) (lf 12685025453)) (node (lf 122610110881943) (lf 6272559594774731063308) (lf 122610110881943) (lf 122610110881943)) (lf 2039929)) (node (node (lf 47830836387863) (lf 1080990361923141656) (lf 47830836387863) (lf 47830836387863)) (node (lf 3691421721) (lf 126458199326806) (lf 3691421721) (lf 3691421721)) (node (lf 53332690034775) (lf 855765298430066708) (lf 53332690034775) (lf 53332690034775)) (lf 3195163)) (node (node (lf 103914654638221) (lf 7527046293573482151976) (lf 103914654638221) (lf 103914654638221)) (node (lf 1613893) (lf 116556688998484) (lf 1613893) (lf 1613893)) (node (lf 131407143526599) (lf 765696606027989018) (lf 131407143526599) (lf 131407143526599)) (lf 3424599))) (node (node (node (lf 1122437) (lf 13691314252) (lf 1122437) (lf 1122437)) (node (lf 88859811120685952352403462) (lf 8855464070661142249516) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 16040714439) (lf 134704670769240) (lf 16040714439) (lf 16040714439)) (node (lf 141303419363505) (lf 8781650074967428808752) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1187857) (lf 100064014286872) (lf 1187857) (lf 1187857)) (node (lf 11879702695) (lf 9150611981338590085174) (lf 11879702695) (lf 11879702695)) (node (lf 9076798001593970114710) (lf 6125012663782550487052) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2105589)) (node (node (lf 18143619768341) (lf 8412526031313100505116) (lf 18143619768341) (lf 18143619768341)) (node (lf 105016045559963) (lf 131956697071716) (lf 105016045559963) (lf 105016045559963)) (node (lf 122609909481630) (lf 6125039690877872898070) (lf 122609909481630) (lf 122609909481630)) (lf 3309863)) (node (node (lf 6375596055) (lf 11275321384) (lf 6375596055) (lf 6375596055)) (node (lf 117111747289221) (lf 1026938369496268886) (lf 117111747289221) (lf 117111747289221)) (node (lf 66528037642343) (lf 8191102054232423186464) (lf 66528037642343) (lf 66528037642343)) (lf 3391845))) (node (node (node (lf 1122313) (lf 8456454151) (lf 1122313) (lf 1122313)) (node (lf 57727649128487) (lf 131953475846196) (lf 57727649128487) (lf 57727649128487)) (node (lf 14430134419) (lf 7969669054559328321544) (lf 14430134419) (lf 14430134419)) (node (lf 111830139851395718072385586) (lf 8781650082664010203198) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 11879587985) (lf 1080976068271767576) (lf 11879587985) (lf 11879587985)) (node (lf 132503030849705) (lf 12483280954) (lf 132503030849705) (lf 132503030849705)) (node (lf 15101272279) (lf 8191210129628363997196) (lf 15101272279) (lf 15101272279)) (lf 17249018097)) (node (node (lf 5972959257) (lf 136349911810076) (lf 5972959257) (lf 5972959257)) (node (lf 12685058221) (lf 963882476483821644) (lf 12685058221) (lf 12685058221)) (node (lf 9445746397716005191840) (lf 7453277321781414592534) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3359035)) (node (node (lf 10625473221738958618640) (lf 8855473075661373751336) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 127008023044291) (lf 1035951066443415642) (lf 127008023044291) (lf 127008023044291)) (node (lf 16040681643) (lf 891800692518862880) (lf 16040681643) (lf 16040681643)) (lf 3408241))) (node (node (node (lf 81000833945388945089052676) (lf 1080956277062172696) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12550774955) (lf 1008905281033994292) (lf 12550774955) (lf 12550774955)) (node (lf 9003002018649834406036) (lf 7969786148149640167432) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 8523817079) (lf 118754235842640) (lf 8523817079) (lf 8523817079))) (node (node (lf 46732801155093) (lf 1117010363385823256) (lf 46732801155093) (lf 46732801155093)) (node (lf 12685058197) (lf 125358016593996) (lf 12685058197) (lf 12685058197)) (node (lf 6241869901) (lf 6125012668180596998164) (lf 6241869901) (lf 6241869901)) (lf 3178765)) (node (node (lf 1286173) (lf 9150548916650155622428) (lf 1286173) (lf 1286173)) (node (lf 105015575691422) (lf 8855473095452583051340) (lf 105015575691422) (lf 105015575691422)) (node (lf 107598678076773038304280644) (lf 909809595080851478) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3342663)) (node (node (lf 11476983971) (lf 123156845821996) (lf 11476983971) (lf 11476983971)) (node (lf 12175256455500821782538) (lf 1035951068054077536) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 1941709) (lf 792724800862027814) (lf 1941709) (lf 1941709)) (lf 3219847)))) (node (node (node (node (lf 1597587) (lf 1080956277062172679) (lf 1597587) (lf 1597587)) (node (lf 1026915284316078212) (lf 8855401020266358947884) (lf 1026915284316078212) (lf 1026915284316078212)) (node (lf 6376005711) (lf 855760903269236748) (lf 6376005711) (lf 6376005711)) (node (lf 16040911055) (lf 855780693203468336) (lf 16040911055) (lf 16040911055))) (node (node (lf 81605370723245044590002182) (lf 1116991671687872536) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1433647) (lf 9150539923744552026166) (lf 1433647) (lf 1433647)) (node (lf 122609976631495) (lf 7305577262904345001996) (lf 122609976631495) (lf 122609976631495)) (lf 1153058410315284696)) (node (node (lf 84023517546404981246148614) (lf 131949851967512) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 8120623129) (lf 15033172058) (lf 8120623129) (lf 8120623129)) (node (lf 69825364451415) (lf 7453376399873705295892) (lf 69825364451415) (lf 69825364451415)) (lf 3440925)) (node (node (lf 8117414157133615939724) (lf 100066832859176) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 14295802051) (lf 9150593983432754987092) (lf 14295802051) (lf 14295802051)) (node (lf 135805726941351) (lf 855768598575562778) (lf 135805726941351) (lf 135805726941351)) (lf 3391835))) (node (node (node (lf 13221601413) (lf 15033491552) (lf 13221601413) (lf 13221601413)) (node (lf 127005875314855) (lf 9150666019036560490540) (lf 127005875314855) (lf 127005875314855)) (node (lf 12396644407632502292496) (lf 5903588682303826657288) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1153054011731837104) (lf 7969885257028256448574) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 5435957261) (lf 14227767320) (lf 5435957261) (lf 5435957261)) (node (lf 12819226795) (lf 1035927978309894198) (lf 12819226795) (lf 12819226795)) (node (lf 48934106603545) (lf 693631313797922828) (lf 48934106603545) (lf 48934106603545)) (lf 2007277)) (node (node (lf 2214797335) (lf 8264961085922410414108) (lf 2214797335) (lf 2214797335)) (node (lf 103366643761306) (lf 136354877866086) (lf 103366643761306) (lf 103366643761306)) (node (lf 53332689952801) (lf 720658409120333846) (lf 53332689952801) (lf 53332689952801)) (lf 3440941)) (node (node (lf 12819112095) (lf 9150503887250951602216) (lf 12819112095) (lf 12819112095)) (node (lf 56630687883331) (lf 8412724221582542372950) (lf 56630687883331) (lf 56630687883331)) (node (lf 62129454227497) (lf 7969786161343779700768) (lf 62129454227497) (lf 62129454227497)) (lf 3359079))) (node (node (node (lf 9740061028098481635332) (lf 10469212184) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 3288670217) (lf 8265060178308352278580) (lf 3288670217) (lf 3288670217)) (node (lf 48933972254741) (lf 7969687068957837836296) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023635) (lf 909835983359918150) (lf 2023635) (lf 2023635))) (node (node (lf 1812111379) (lf 116554273030168) (lf 1812111379) (lf 1812111379)) (node (lf 797232803100295312) (lf 8855464078357723643962) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 16711885013) (lf 76972793921548) (lf 16711885013) (lf 16711885013)) (lf 3187075)) (node (node (lf 50031738740763) (lf 8265060165114212745244) (lf 50031738740763) (lf 50031738740763)) (node (lf 69823216705591) (lf 1026932871938129996) (lf 69823216705591) (lf 69823216705591)) (node (lf 1859683) (lf 7305766419586253045782) (lf 1859683) (lf 1859683)) (lf 3522875)) (node (node (lf 123705863938193) (lf 98967589650476) (lf 123705863938193) (lf 123705863938193)) (node (lf 14564253833) (lf 1117018059967332442) (lf 14564253833) (lf 14564253833)) (node (lf 130857723052202) (lf 972865486348484640) (lf 130857723052202) (lf 130857723052202)) (lf 3359091))) (node (node (node (lf 112710479093893) (lf 837764092583575576) (lf 112710479093893) (lf 112710479093893)) (node (lf 1417261) (lf 116560447045686) (lf 1417261) (lf 1417261)) (node (lf 1761367) (lf 855758702970912776) (lf 1761367) (lf 1761367)) (node (lf 8523800679) (lf 130849266532432) (lf 8523800679) (lf 8523800679))) (node (node (lf 117108525670547) (lf 126450683035672) (lf 117108525670547) (lf 117108525670547)) (node (lf 4228309015) (lf 13691240524) (lf 4228309015) (lf 4228309015)) (node (lf 6510321693) (lf 6125039689778361270292) (lf 6510321693) (lf 6510321693)) (lf 3211535)) (node (node (lf 15944730714125) (lf 8412724189696705167388) (lf 15944730714125) (lf 15944730714125)) (node (lf 5033730115) (lf 963886874530332756) (lf 5033730115) (lf 5033730115)) (node (lf 15369789637) (lf 972859989864153110) (lf 15369789637) (lf 15369789637)) (lf 3178833)) (node (node (lf 12148088995) (lf 136350985551916) (lf 12148088995) (lf 12148088995)) (node (lf 13893198019) (lf 8855473108646722584676) (lf 13893198019) (lf 13893198019)) (node (lf 16175177901) (lf 7969849215037097885734) (lf 16175177901) (lf 16175177901)) (lf 3441021))))))
set_option maxRecDepth 524288 in
private def p34686 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x27a3fbc2a91e591de63fb87789fcf0ad405a4fe585fa08da7f1c047013e1bf43fa86eb00ba00141124f5d813e3d7408e4fe189ae15727efc053056e02d27c4c0611f12076a7eac1b100d63f527eec539087d3f6e01e808a9fb314e42214fd786061cda7eac0e106063e127e9c2fb06f13f0e06184231f853db620d80471ed93f4602383c29f9f027c37e87f50efe110202dc047000e016a383c707013d3f3636583689f9700fc0424fc9808e04f408e4fc7870a0f9a7e2c53f0dd93f0e13186e1808e1b827e0c48708521b8c1e34f9b827a3e6a7dfc6fd013d1bbe37787e70e920b527dec04700c13eee04f86fd0fea1bac02e4225844a08c27dcc1430e6d3ede76f82d48fc31ff43f086569f6b0cc41b24f259e4a01827d9c13d0182095415187369f63011c02d4faf808e00ac02d4fad8a7e110a7d5c0a3015e1b2c3098f398c4a0b9239bc0471eca1e9c39b822f001e001479c4f65808e1bcc3898f649eb73d6c11a4fa9813e0d9c38187658f9e1d9279ec09f1e7a076a7d3c0510396125c09747778ed21dda7a3c1f304351bfe37f809e9d630cc404f8f4702c11bb604f84431d621bf207dc2bb0c7100a60148047018205e402d86ed01f53e967c481d69f47028c16f4fa189e6113428b84e89e3f014c78f4f9f838a3d0a7cec2b705bd1d663fe87589f37011c06081a903ae046c7cccf610e513de606882991ef13e5e15b82469f2b1ad43f587fd0ff5019e05180a900cd1ba637487909e3f0adc78f4f9390161e7e3fe879e8fdb1fbc3f647058e0a027a3ccc7990f66203a3c5c7fd0f151b46340851b0da13e460e283789f1f03940ba4f45858e0dd2403c2ed06be0cca0c9c0cf03251c2640488071e191bb638487f70dd928a6514851f14411b9606686e49e47028c791473b813e3d1439d4f8d83de163c11b4f8b8fce1cca7c4c7291f0f1f9c3774f858092027c7ae81228eaf20243ab47478e761d1c16846f98fee1be27c1c74505a93a9e32b86b51d4e1f7a7c0cf7d0da13dfe3328f0d1efb1ad475388069ef73a4c3da4f79807a02127b7c06d009607bc7b782730e623dde3fb873a9eb73d6c3994f5580963dba397c03f010d1b9601980848dc71ddc04f86e50e0d1b7e39787370dbe1b8c37587751ea91dc6380809e8dc3027c37e87010dbe1b8437587711eab3d5402e4f75813e0f0c3808f738fce1dc27b8c7370f4e1dd27b7c1ef04613db61c083c29ed70e0424383c89ed3050c7a94f678092030c12f8143013e1bf438086df0dc21bac3878f6580b2000c08d42d385a6027a3a3c7f70e8d3d8e0df837480cf00d40334f599eb2027a7b0c7e70e1d3d7e0638f289ebb1c3c7adc7e70e013d663818ed702353d5e04f862b05a71c14169874b8dc61d2a7aac0070785064e0c98f228e171fd43854f5380b23c9604f8f250dd51c6e3e7871a9ea30afc1ba4f359e6a1cba7a7c1af02353d363fa872e9e97013c03347178fee1c5a78ec0a31e391db63fa876c9e93027c7a3c7171e8b1fdc37f4f4385720dd27a0c1d71e7f027c79ecf250e493cee071812c8e231c443e787349e73046c02c8f378e163cd63fa86ea9e67075c07d87270fee1c22798c6e30e6d3cbe1618312844b1cdc04f86e30e09087610e801704493cb60f7822e9e5703a40ba4f29859a3c9e04f87451e4b1fd437e4f2380760212790c05305863c7e0f882468fb7014c16181f104911b9e37387da9e3b02941ba4f1b8cee1b3c74ace950d353c664f984bd13e93c5e069806686e710d429b437186e602bc1b84f158ce20ea428684749e2707e433146e98dd21fca788c4ff03a6151a787c07d082d06160ae81849e1b19dc78142f98ce60be2785cecf00453c262a3866908921ebc3c684629e0f1a0c3684f058f161ff43d64f038d4e1b423f1c7e30cad1c7e38f878d8fde1e32780c66d0d121a823aec7a30f661d7277fc7890f3b20243ce4efd81ae0b7a77dc66d0d3d3be6285819e9def122477ac7890f2720243c9474f8fde1d3a779c68709863bc608c848a9ddf0afc13e4eed8a8a3bae3f687ef0f5d3ba633785830d8611d2773c1f3067d0a4e0f9829304f93b96253849f01dd3b8e02780d504da019a770c38b09692dbe5b78ee10b6216f45bc4ee196f616cc5bb4b6f96e62dc42db8b6e8d4b1b643524edf8e5e1fd43a24edd86a60cfa76dc0a3014e14ca3b0c7f50ec1078e05380b103c53b663b98ed78f9e1c4276ac0ad00453b4e333857d1da31ad43dc87ef0ffd3b3e0fa86629d9b1a2c2964ecb8c72190c15d8ec9887202d2763c0e708b13b1628484129d87197433084b09d8307042974ebf8d121a8a75ec0e3021907ae284841683cb07ac05181e49d7713843524eb98cda1a9275bc0af03cd3ad606b82e29d671db4758c7f50efd14c615d8622896b10bc20044af896a197c257452d8a6202c42964eaf8432081c0114ead8a220d6c3644eab8a221b22754c4e70d6a1e74753c8090ff13a960fb827c9d471fac3dbc7fd0f6d3a8635484f70be23a7e1448e9d8d6a1d043ee88009d37142436445218cbe070c0e2831089df1aa429084ef084e1b3274cc5a11d153a5e27984e89d2b1fa4749c809100d3a46076816e97873a445ce84bd17853a4626084c7170d3a3e1a789fc9d1b114422980229d1707dc15e824e9d1313cc3548517089a139a743c9a9098226b234dc6650d35) (ReplayFast.packedGroup 6 0x6cc0d88d64a14b1be43b750a387863fb402e4e91886a06ec24f8e9103be14ba747c049090e3a3c76c8122a14300b402480bb00ea201c38586f680eb060403a509f854a0d9284ec02b0186098c02e509b8ad6176a84cc2a5212f1c143b38364a12b142c0d150939fda3ec2848c1c301d205b2847c6050829423631385870c21156e17f811a8aab156c35d8554a11706d4181811a80f302fc017840b00f1422634c85c6833717d40cd473d855207bc19883030e79421e0df81e8a10b120c09150078ae6401a841c5970b3a198a840c4a7025d41fe15c82e2a0fb035c0f0507b871e0e3433150798eee0f02758c06d05563ac239dc06d05560cc439d4f359e6a08c27d5cfab046141de12c87f68e7b1cf413a4fa5834e3e9283ac65d0d4141ce21a83d8a0e301440e480b4a0df072c096506d8bee1782835c0151e9541a62b28582a0cf0dd41aa833ea0cb0bf43fb4ffb80a23fea831c50d0d91058619881b102c13efe1778fbea0c301d437d905f8e56075a764c1cd1d9141761d48410a0b7188c2b585e0a0b313542278f14a0af0df41e050558c3202d2829c47f025d414601b8f16a09f3d54826c6110ed21ce27d2c02702f63e92825c2312093004c1e15047887240c2822c2a30b1218a43084ec9858e3b22821c3011e9e1c4411a50418be6178281fc3011e9d40f62058076a077150c0ec50378f661c1c3758777206d40e6767821ea06f017400383c0a06b14f424181d91f320472819c487024540c61638622a05f03f40ff8022a05b0e0c1ec502b88fe40a62c283d89f933b3c111473d9f921cf2813c58b204b0df41e1474783923cea194c75306510a6e163870e84e70a843a38272832f00f4067829b032e0212811c5f70d914086768857aa03f007417c8222a03b1c2c7a7501b883a1eca80cc5f90539405e01b8f4aa02b0bec1bb501387120e1c331501180b23cdc7a7500f858e0dda801c6d71d713f5606980351e953f4640087b10a890cae19585b71e0d3f267c587f69f8704f47a74fbf84fe086a7d9c12f1f5b1a4c1874fab9ee20f0a7c6c69906553e267c3805c80c3011c03046fd80a61bf27c0c42d1f553dfe0238f88844b012c1124f5b80963d6a7b7c6a71f013dae0378fc28dc7108c37146df809a1b7a1b4c04b06d13c6e20f8fac9e0f0a9416a4ebb855e3f5274bc04d1f193a3e2128f6a8053037c01448098d4e3dfa403c1a9200520160d48fc8900706a47d947fd883a3f423fdc2a91edd1fd635588068fdf1a9c78d47e38d4e3c1a3efc66d1d750176023805c80b3011c02c405f808e017a275c6a909d5139e35484e68af7199c2bd416180d60582117c04b045d01e6034807884e701b4139416380d6058a0b2c06b02c90f1602683c4878701341e1407580d201d21fac06f07e90f0602683c0879301341e443c7809a0f1a119c04b046508de02582368463012c1184235809608d2091c04902450476024811c823f012408f41218092048208dc04902350fce03783f287ef01bc1fb407780d201da17ac66b05e91196334846488d319a423444678cd2119a231c66908c509d6036827487f301bc1fc46cd8d4e1b32276c6a909d913a635484e88fbb1aa474b43338d560cca230c66908c11b3e35386ce8dab1a9c36a46d38d4e1b4a3e9ce8f12a915f6333857c8aef199c2bb45798cce15e234fc66d0d3d1f463f787e28f871fbc3e147978fde1e5a3dcc7ef0f711f363fe87fa8f671fd47df476b8fea1f323afc76b0ebd1d463b587508e871dac3a147238ed61c8a3d8c7b30f611e8e3d987a28f231ecc3c847218f661c823e2c7dd0f891eee3ee87ba8f9f20243ef47bf90121efa3b4c7690fa51f2e3b487ca8f531da43d4479b8ed21e6a3c3c7690f0d1e9e3d387d08f931e9c3e447558f4e1d523d2c7cf0f491d4e3e787528e571f3c39546b5900a1ad2400c8030d691fee3fd86b48ff31fe435a47ff90021ad23f2c7ff0d69195e3f286568fbf1f7c32b4fa58182011c7d2500d866206c415583648fef012c3fb4f4f81c201247a7500b819a00cc7a54f9780a63e5a7d0c6a91f411b4635386d09e2f013c78b46a58cda1a9275fc66d1d7d3a660298e98848f014c123424f80a6093a125c053049509260298248849b014c12644778ce211da096c051025904ce0288132826b014409a413180a204c2097c051025d160e337858288fb19c423e44798ce211e223ac67108e911ee338847a8d4319b435046a38cda1a8a745c0531d153e967d28058a01306f479dc0511e753e262a18f88a00f15c401147418fba1d020cdc5650bc106660cd86c703311a7e26d868b0d3d40162fb84109f7318041d584109f6b3e640eb406181860182796c54b03c90f6602a83d88fcf09543f347678f4e1d9a3f3c0c31f711cce157804b03623ed43998f2c8ec70c0439b4369855e06c41988f2d06d21cce39987e70ec5286e28d8a1a8efb1da43be500381ba04dc08d5001803e0eea7ffc01d02e93ff606a8f4a9dc700dc7714ffb837a02d27fcc02107753fde0f8821e9feb0f54259473b8e7609d27f2c15703b51c0e0258fe4813f1c0c04f4ff3880e2dba7f8c48716ad1c3e21b80b48e03035405a46fd808e027c02386fd0e021fd43f386eb0e1e016408d825105f6091a7f7c06d1f093fb63b686ea8dc7011c03786e31ed93fae23f85369fd33e640ed4f5b9eb6)) (q (ReplayFast.packedGroup 6 0x2a1425d8a7ea3cb07c412750f98ac244b430490f8a3c70a9406586ed8c5e1bb2678cc51028633c28f0c4bf098613145cf51df8bda15da8d3c58f234d477627a844b08c1476e19a8292a3b30bec7c85061817641828ebc4590cc533060c08179198147560db91d3890e04728e8c58b04ae0a8c06390a90792003400991aa90070c0c40145258a4a1ea438a45918c1216428e7c1ef04493d561548f54990f05040d481da988b321c2048c44a2cb13d48b251418fd61e2c23450d38ee63dcc76b8771001204726c6c6610cba12ca2d6c2af1fad16a62d6865d0b51331e0d48c8e997b32f46c6817f198d32f60c0817919793176385811a989b19dc3664c4b8c0a434a61fc1af228130f661e8c4d187605ec6254c3d987a30fc0bf8c5c987b06040bc8c3ca38717bc2be40ada386136c40b91d10286474405480a1102e07a48e184b900aa013c8e780ad0292137c1f38839072e20ec343844922e61192056c0ad0152014429a8d42a147004c00290a2a3a302a40568051009e474429a8c58a3a3205c8e781191075473e8dd882ca39b17ec2c151cb89e63dba8e4d0a500ed471e2f390d6a38b112423051c380aa013c1f54c53828e314a8e0c13f189146fe6298139189933ae0a9814f028633aa388c2370e22048a704d1bd1c1e38242c38e10a37b46f473485891cd546f62c5858f1d0943fe87f87aaa377014c028868d062544061ad9100a36b46d477951b9851e0b7a8dbc5630b5546d63c987aaa36703dc87d51b19e96005c123405b8de21dcc02d83c0a35f175c2ec85a4a13f06ac84f51ad84a60b528d5c2a304491d8e0a187628dbf1b7c11851a986a60cf28d3c2b104613e267c48782a34b02c405381e8a347187c8d0c56b0b49467e1c284009e8306ac7a0477b87ea18443d3877aa33b098416a519b810a021c755c3551d55059627281649f9b06e41598fcca33306bc0708122a32f01240db8704a32b11548c9c3930cc5190615482368c7b18f435c8640a32303ac25181349f1f06d4091493786b6067c7c790949137226c49b886701ee25b249bc0f301f2238a44dc89b126e03d4530518f80a202d28bbc073069e45da8c6c6790d35462e22791898d26198a8c3c4df1e2946162858558a30706fc88c50f38cee1a6a870c4fb21e5066e2b2819b21c2176a8c0c5630b0545fe34984aca2fb1aec35c83fb082545ee279851909cd45e61d083b3004545de0c4871f08cd400600a9000807f00fc04551758f721f6279acf3500b945ce3c4911d8f26122a6b5c5610cce3a9a657cd6b196610146574d6b880e10246b54e019aca0c0470050d7a23a151a270c4e11df5136626c90d68caf195c8b8c79108c145be2888412a2db181c3674ff58d1e3fd28b5c50709a6431a8b4c6b50e46061a8b3c4c922cb112c2315163889212fc2314ef58a061a1c08c84bf01ea122c77a8462a2c3009c02c515f8ffe1b9c31851578ffe1eec2bb4cc59efa1b3a65dccc51975362e68c817f19a933168ab8d0102fe331265dccbb1b15457628c84e8a2b7366c6e6817b19a91ba63748462997f06040bc8cbe8fa31f4440650b5a16a1f928acd0d908c133e6332869b0fd61edc3e6864d0af132ee67c81811975455e0bc817b193545560bf8cc8a2a70af40fb8248a2a33cdc08d4f9d84ce3e728a7c2b703e2099c124514d8c92194424441fb83f6198a8a5c79f22931eb42a351478a9614d28a2c4270702163c1e451438b1e0f1a8a0c0e11eb936666e3817b1b3144fe15781b90ee1149e29d852699a710142058cd2a27b19fc367513b81ae44e60df80b4a26f035c89ac1c1016944ce15a828f226307cc13e512f803e4444746810c9bef44bc63c82591bed44be130825304be31c2896c5e721f91c2638487e8a2570f340115129880e101464e5093a1260f020a2cca5028a323a893cf9309d144962f185f70801448e0678ca29ae735c46b985891a9544862038076a23f1684127511d8f62200288dc0c508363d7288cc2bf0169445e2fb85dca22b03740708c909ebb01247ae5113808a008a888c56d221f1a44331510d8856161c1e1510b8c560b52884c1c301d204d2883c35905f1441615f836ea2070ce477742e781a2021a170c2e7014a0b82880c5110106068a87fce930d993c2635984bb1e11353617f8d4ca1fb15842bc50fb889212ec23150f98b261efc3da50f3889243ca87bc54721eb1ec440750f389761b4423190f18f1a2032877c5070d9143b62838474a1d71a34874c6d70d41044e072816c821f044c00a810ea1cf11d4872c6610b05438e15f8376a1c30b0414950df8be61b2286ec6d70d91436e2fd8642a1b31e4440050d78d163bea86ac78b0f6e15dc3288460a1a7020c20b50d18d2612da867c693062143362278478a1971b6c36450c98db61572863c44f08ed431626e84749dbb09dc76e475b8f1a1d6a861c5650bb543061ae833ca17f1c8440050bd8f16146c3d685449dd30ebc77450bb8d8a1af431c50b980d601bc276844b216f1e8485ac78d08c542ce2b48567004513b627a84eca163077c0ee80b4a15f13742a950ad84ee17727cacf950d3542ae13b833a89db112c2764f91857e0ce47c850a980961dd47b98f310ee2002c11850a780de109c3d94d9d802a086a699c6c50d8e1042696cd2d035e429a696cd331a5a06dc6ce4d33836a06c40dc8d32a14f) (ReplayFast.packedGroup 6 0x2cc952533d86320c94451533b964213cc595494f929a13cc4a75339848616ba7cac6651f294cde1f386e5082d4cd628f8bbe86470c8c1928870963f13e427f8b1ea65b1f943a787b905ea4cb42bd532ba6562cc2999c5fb23014cc63478662a65f0c7c522532d872e03c423d532b89fe255a994c36b06754c9e993896709fa2612993c50509fe2daa57ad32515ea14144a7532589fa13fc4a350c19e1a056c86053238bfa4b72990cb9109ee2d3a98fc5fb25b94c76336868d0cc53bb677690f2a63717bc3e65171a2e21ef295cc6c70a164ae298cc44b262f11245dd52d9a5b224d2978c34d25e14bbe28192ee9e1f14447874b5f89ea14045af52e7a5ce1b3298ac0f105e94c4e0e88554a62313d427d8b1ea61f2004753879105e2118a986c44b22b14c2e1cd90d4a51708fc945530985e23a9a5aec4f50a0213ec5ae49e593ca288c08c8892a60f01cc0c444ed89da2c9a982c0cf01094c0e1928880a56f0cfc95b816ea6031a2c33152ff8a12154a97ec6070c794bee32a82f4a58b4b143de52f98a361b3249fc4fb127d4bde16e8642a0eb41d42c140fb81f6190a97ac69106254bce05781e0a2b319a48ac52eb8cd24bac40052f1869624aa977c4fb129d4bb61908880a5d71e4491252e985ba0b5c05a52e78c0e18e2972c4b907c545a62f8807322d1464e1c89192a5c71a442d252e18d1a1a8296fc4bd098e2efa96ec6d70c714b6e36b8f00a2db45b431c52d9869e277a96bc34b13e54b5630385a8a5a71ad40398723031125ae74e828a92bf2c1427f894892b7257c969895b09fa25aa969c4ff0a0a2d2a4afc50109f6140c4af52cf92ba4b3a968c9730a0a2d4a967caef0a0a2522963d2c705e94b362d9918ca59708fc2d552c9a56a0ddc19d52c78caa119a962c79108d14b0e33d8b1ca5830b6c32150d9a1b211a295fc68f0b494af628d90d6a5770f8c01c83eaa57305bc19f52b5a56a0cea95bc36d06754ace95992b5838a0cfa959c35306754ac633b867f18014abe3408f6e99d33b442bc4ce1858e18fa667cce1199e18bc67452ad864a2312955c55f0b054aa6340851f1edd4a9e05380b103c148f691e8950a54b02c41bb4eeb8a8e3bac34d4bb78a362eda951c34515914a861a28ad2a53f0d1456b529d864a22fa94dc32511954a6622a8022a52f0c944635295864a230a949c23f0b514a460b3819ea4770eac6255237a46e48ea947c7910f794a361c983850b054a2e348830ea5074a0c52c528987564602943c3970b054a1630485b70fdd3bfe7448eff21f54a0e1a68956a503158c93b527fa17e062293ec5610b62179c8ab527b8cfe18243665279851e09ba93bc6890b4949d61a68954a4e70d344ac5271855e1d8a1f2cf4b07c92dfe28c851b16fd49be35d8638a4db112c8bd526b804649a622b8662a4cf1b6c31c52658a3e2c525e0c51f1781498e0718312a4c303e407b885ea4bf032c7e7525d8dae190a92dc79d0f55437633690dca4b31aec32152578db6156292ac6590d91494e05781e8a4a31e443f990f2a49f0454245524d87560f9a925c6650cd2299a924c6092279491e0dd80b4a48b12e435152438cba160a920c6a70f9a1fac879523f8fd61a6a91ec1d3118d48ee52383491269237626088dca4730eb420b5237868a0d344a051698cd20d3407c9168913f131c264889ea2ef140c8bb477b884e1dea49bc50b126d40be107902ea06b06b481a4eb183623ac239dc1b10e753dfe0628f7ea03f038c80f50f98b6243e22c8c67f0b21016e062805aa35b0a948d6476384b21d8a8cec2a52339442e065910aa27f012c89f4527883e149a747c1b71d1d4236215908c8fcf0a8c3f346e3818a1b8a0c2c349030946ce27d91b2a2cf13d48b3419b8d8a066a0b2c1b302c9462e338918aa10b06dc84251438856450a81ec0bf207944ee15c913a9deb112477a51478382451a03ac02d00e9156e0da855aa46b1b6c3214f1b8bfa190a783c0c91e353a5e0638f0682930ab474b4029829200a2862c507218947b60e391eca467071c0b74c4b8a22312a918c1bd025d44b62d8912ca23f0b1488f522f839a403a87dc4fb21f542e627a90b8900f012440347df8db21f7a861c5f52185476e15f91da89b31b6426c4ea5857a3a92916c58f0dbd48ae21c9229858202d2913c43d0a89489607b9162a447135423a522186a20cea90fc5b50bde43f290ec2b70499486e0f8824aa4331ecc00683c0a42f179c2bb50a3a14608ca892d1250bb9485609e85aca427030c36f52119e6e3ec2907c35106793c7e1338f1e8dbf428c36f520d8872482e0e685328c8307bc3205209868a22528aacac9069225226cdc3491295257627a85030a0225726c5cd8b1b35330666091551b2131466758c5702723142903c50708ed4816342867b0d02303a46fc8df09ea140446848df91be13e44304c4982a2312246bc91111ae0e6c473520381a20a6417152018f421e8c3dc880f0af2192478151ff8d22158c2d251fd84da03541724b79975a0e6c5bc4373893e0dca8fdc5e70afa45d68ba8632a3f3150c2214fb5827e03840bd80bb1f6947de01a8ebca3eb07cc10f418589f206128f9c663202647c62b780229d2b19dc74a86cca3df054c06080589f6b06a47da855aa3db10c429951eb8bee15c41fe85daa3d301441858f130cc60e4c01151e79502))) (q (q (ReplayFast.packedGroup 6 0x1aac56e547b8c2e1772536c6d114d949a63479268a8f31af40d15477a8ee2e7c27e8b52a8ef13ec2808b6a9fff3ffc13e547582ea067a81ec0b3207951ce15a82bb0bb951c615a827ca8df070c0974a338aca28cca36c0450b053e8e0578fa2a8d73c7415c82dea07b029c16f402f805e40f2678ccf1029e04e462b5469838603a40965467838a05d26cec01d1b3951961c28022a8c7047400487b2a8c3037408e545f87221002a2ec313061e516e0e4812ea73719bc8c4866f287e4e6aa1bcf030fc650da9fdc0a327f5492e335924aa8174814a0554598a3e2c6aa23c359288d515e161824886470c8c44a8327133951562438c3ea8a715942fd90c30bc207cca224fb39f660c32a28ca830a322a1298bd3ef262e2e52a27c34715ad511ea238eaea0e341c418950f1a1e211a2a26c5fb288a430aa25c313289303ac331544781fa0be2a22c5e10c3609f27a3c0fd004528ce2b28f470bc102a602980ab015128ae24e84910cc5288e5198a2b0a2e288aa21c2c504915106366867f167d2eee56a835f15192e3628d8bba96ff2dfc5c65413a82e504aa1fc69324d150f62878e8d004603fc23b50cb8a16432a369c6d3227a2f8c28c8bf4a877020c8b75439919e2d1c1928a5aa86f19fc55e5435a6da1a6a5c6cb810a3e2e32476c8ed11f6147c4775433920650c628b88f8a85f1a54331542d94b226d419088cca78f2a349e389b4a8572b241af8a7ea1a304ac8684df7964e14645984c699bee0994130825b18d150a6346830ea84f039c33153ff8cee4ffaa12c321119d423e288908e8a4314840cf5423909e20742dd88468e7707bc39d40a980a202a41ba830ca84342c405a807b126d507e527851f1499507633c8bcca82f505c25e941709962302a0dc4c511cd50665d8891d097e2f3aa0bcb01098a22faa0ac44b09ea4e1a510ca19144212fc4485413961a2c6c25f88cca0df1e1c22044ad896641bc25652c3a1e64b0c34d54118b7a4a6aa07c6770cfa2b0aa06c1dd0316438aa05c67f1795502605280a306ed3bc628f8ef0a6074c0c4ef516d8cee202c8b6540787aa135c1f4529da53a292aa02c2b906ed2e4e5c984f716a1465622a91950729500e19389b6a8032a2c18f88ca9de311347785387a70e1fe23ccc6810f321b329ffc6810d062a9a9fec68909c1449e340851f089a449c36653fb814e14da9fcc68d09c14fde7be92488db3202c36744e18db213829fad3f509ea13dc5a953f5972a14045b153f3a25a2cfa9f8c7bb22594fbe225844d17112efe48284c5177d4fae26093eaa7db4a5c52953eb899a23c296fd2df09822e0a9f4d38b16414cb6333932ca7cf021c0cf53e58d1e198c8f8c56d23e141762fe905ca7c715bc01153e1a7862e0426288e0a7bf132c43a50c18a3e43029eec4c512191e663cc848aa7b7112c860c7eb0fd21e7c74990c109d14cbe9978894a52b4a54527511da23a1fa29ecd33d14b1431e26a90c6a7af07fc1078022a7ab40bc17c53d38d2208fc2b683cf0b554f461bb82c7058616a29e7c5fd082d4f3622a9110a7972a1c9e4c31f118d4f1e18d88cc89d71e7c27553c585ba18f27d0c15b1f422c9a9e1c4cb097a23ba9e0c79709154efe18d89aca6671a3499953bd8f7244b287bd0f71e054ede28893b6a29713cc261914b1d114eee32587dca6ff1a2c9bf535fa6be296a87fd0ff0a8d2a8e34086831545286e28c8a1aa7731a0c7b748ed8a32146c476535d8a324d729dbc5fd21b94ed61a589f8a767197c35153b18d1a1a8a9d7c4fb09e62e3a539c35514e54eb618d8894a75701543874b4ba7062d2a779c44d0a2e3bcc7d053a98c863b8c1f353a7a0f60f629d2c39b23ba4a3c2be53a3889245ca9d0c68709154e7e0538534a73b26b419388c4a73711547575399934a0c9c45e5397863a228a8dad1b50a894e5616589a6a727132c462539188aa0f341ca538f826e151a973c80b25cd4e3622a8662a717146422584fb098e4e243d0880d22ba3c340ad835d241d4e263c6938508c54e1e3ce84e8a70b03c417c53838f421e348ee52e78d02146c97353818a3649ea871c33f21c60cf29bfc4db0d454df636b869ea6f71f3440586cca6f30f541f54b5d8d220f542d54b4996ba2d225a5c44b0fb9033e0ce81a1019e021a5a4cb4b09fa13cc5a44b4b969613dc5c653778c9645629bac66f0ac6443a8aec44b22b94d0e9a18a58a6e713ec27a8bd8a6e339dc6f3853f1d014dbe2798b94a6db19dc33e8679157d29ce08382f894df1ae42c14a6994d229cc28b8a6e94d3146c28c8a6894bb13f42798a5ca23701bc88d536ba6d60c5c190899ea6d7228c18a8870a6d319f433d8a80a6cf130426688c0a6cb06740d080cf03d14cf699e8a8d062e23329b1ca85062e2312911c44f0a1e488a9b0c44f24454d7e1a58a00a6bb146c588533389be1a8a8f6c3af266514ce21891ed0a664d6e0e6833ca513180494443b58c020ed42c153598a36130474a53578d161a8a986c6a926194d5637283e6a6a7146c788535183a6435a779c7a10f2e3bca9a7c7970f414d3622684e6a6970d2c4fd532d86964cb25dbc519176d4d2636b84df1d714d1e15b863aa68b2c9c2798b30a6870d2c4ff456f8d2215bc33153418a3e14645e24a5f94be13dc53853398cc2197c99c52b7a56e039419f43b78a1a01fc1db8416a67f) (ReplayFast.packedGroup 6 0x12f42314cc1889603d423149d599822752ab5c4dd219143961d790e5218955a610482e2a0b71ae482d4ead8c0a3ab267bc23f04dd1f2e01385c919ee1f2c37a4c858b16321265ec17f1985274e65e89d29c4b1af43504df99bf2162c71241d982f60762ab3cf73078555963008582aac717fc86e495592aa25649248952930b25cc27d8984963f13fc27d896c929f2c7c4a755618866100290ed1c700824872aafc34f09fe1f32965c6c30c711afe29f81ad03b5196e485843d11b1196632d865907aa4b2a35bc6b70d7e190a48bc5b3122d3cde79b811eaabb037408f555b8bce455e2b09156aab32e6c26688e4aaaf131c2658906aaab131c2658908aaa716c45d655518b62244a5d5cba50b662eaaaa7c6b70d7e4bdaaa6c5b11319552e16b823b04dd55269558638aa8f132c478543391da50cc4864f2781963c9aaa2c4d50961550e2fc95418ad6177290ec27704f6087a126c24d243a18eaa9fc1cd0a5d54f6a138022aa7719c418783130392512c8c5812eaa73435491f403b8076022a77bc39b1ded54dea1f8022a55710e4955535b838e4d6aa9ac1af0366360aa99c1af034e06cc6a15531940227ec92489fcaa1f030c131862f2a1d538636186c5033d297e28794e0806700cc52f429185220b82a97d16b0a0e134ca96c04308e93bde8e284491ded225e334866b112d4bbe2b592eeaa57143c23d55298c2e426aa90c2fd2a4132de0c08179196d549e3398662aa4b536449055239796246425f8bacaa430abc11a53bb919a23242db85b311964734463522d8546365e2c594fe9a1301b40358d969a072d04568835f151133fe34c8157119933f613481f1060a0b0c1234cfb885648b2402c485100933de05c805c97ff1464749879d27761b324edc50d08f9275e33485030f99274e4e98c9e93a3274464a49d5994a33f40bd8d0893a7340c0bd8cfa93a333dc0bd8cfe8b7327442dc89d513b616c44ec49d197fe275c4e985b713a1275e2d985bd13ad2ffe2dd85c10b862ffa2dcd521180a16e460055218b6a16fc605551f84c63ef262bc13f02a6055c62b41fb83f609f2a8ec431233d546e1c084230785546626e920685db0bb41995517839604ca8e0c14b238154563a58e96a383074467591c0997301b40358cb89e4f0a9c793910aaa27326c6478c91192a1cf464b551183523fa408d550f85420b52a59c3012965543601b82210436180c2c1503b819240eaa85c1f7057a091aa84c0e300ce04b2a83d4cd2a0b00dc9b2c0a51e9506769b281bd033951be074946eaa07034c0f45501885e0e2c1ec54ffa1520f0ca7ec00d00260892a7dc51b29f323040e9894aa9ef2ccc46781d312b153d621684210a8953062fa94c08c2b10b430a54f381c604c2126c2c5049953c60e48132a9df1a3c1ea85ae9ff301147fc8222a9db106c22054eb89fe435a857c5070db642baa74c56d07ae16aa928c449097a494423154e78b7a179c78cc66719f219243238ce89463041c88347d18fa23c0a509ca131116131c4424a19943228c42648890942713342658a1294433c6451051118ce64442a72d0f905fa5362a71c56b0b4d53867468474a9bf18642ee54dd8d8e11daa6dc35d044e0c3aa6cd2491ef644b2a6bc6c70ab13ca6065841f1e51535602294648ebb1d7427454d380a20cf40748022a4270a8c909477b8702161c3bd4fbb808e3eeaa68c0cb05a211043c3874ca99f086c8e38eeea99b09a4a65c1f1048d41de1809076a99310742429056a98f0af405a54c588460e041e0523381d248caa61c1af023940ce0db9032a98315942ee54bf902e0c5c41651bba376213aa5ec0c300b9214e3788fb0815b20fc42780ad0d16214c42854bb89fa1f32a5cc325104d52de1aa833ca44f13f491354b588921222a59c2ff1bf5214e28d851910a552c6245813f0a8d52be1d791cc9a9f0bfc17e8d4ea7b714649ed54ad80a60144a55c65d06251f3e35582eb0f9d1ba6374869aa9531e2c8e250ab86a642aa856c5f92159529e2d09442a8f7088410f92f186ae0be2939d27314b543e633f90f8a2170a9c88547e786021f9a402c13710094bbe2f9947aa11f020c847505d8a1a41724afd2ef12bd4b6697892d8a4631b5c78d4075817601d28e3c35105f12b763538adca33b038c918512f804244ba7c0c2b31f01451633391c69eb301247ac509983564262869c04921a5424e15287050e9646727b8c58f228a3dc411a48058352518202dc13d00b63b5c40280110006424a61fc06b187d4c6e333931aa94b151487a8f02a9471edc2be54a18cf6131434d549f8b0608048bc549d86ae1b2238fc4f9089603d4231871f03094aae15d91369d4f1f943c6846322b20bc41cb92ab1d4d1c2638490f2a93714643f1549982523632a4bc269062551fe32f80eea7b30b5c30d863c94bf03340434a5d94ba297a99ed47f15e61404581532fa7b24cf4997530d89ea4c32a4ac2670619524e32e8310a81719dca0554918b3e198aa47c1cd06e9523634885aaa68302949294bd9837605d2088c04302212e369a08b8d17b1522e01181690679507622a8394a71b1a4c9c65205a40a5072a16c3232859522628d8fd0a72f4e5c4cf831f10e14e5e1939396a90f483ca42c1bf21c54e0e9c1926ca9070d647a381a2a903186ca39863ea8ff13d427b8aeea8fb0d548654add8d52)) (q (ReplayFast.packedGroup 6 0x4322a31c7830efe3d84a315233a3c6428a380c04f0e01425617d83052b32323a795d233212a0d5479555ad83560a943d94fed84ca0f0c7f68fbc9e8306ac03682ab013e3d043b28177201a0d94648832d02d956ae03682ab0ee10dce20e841b083e108464f8ca1194e32ac1b99500ab5309946545113a026444aad3c053182a0164ad1c02503e200ac0119013193956860ac95a09f57013c06983e1038232741ef8c9f19460df420e8ca91dc6103464c8439016a0a7c16082c5192e32540f7858b04ae3eaaad0cfa71949567e1828c94ab37072c09752e58786478e2c58ca8a31f1084655510d83e209a412445c5818a0172206ccab211a567a1dfc3bf077a4b921dfc0d3009e107402680390b8a0034009838119421034acd8433221a162c1df8c95058a3fec05a8c8f034a07040df8ca7193614ec8f18c992b461c5434c81470f361342886c0d3009e10741e3847f090a12046478ca7037a3c5ca37918f25563b241288c91058a326464d81b1192a032c8d5440d807217141c08ca1097210741de8cab211a161c64c8699221a0f1c23f84850902323c65381bd2a2e3c5c097840d276209ac07584770b52548a886c6270b0e034c3ba87c9211209447a545c5ab4232ac2c3910d0c4e1dd43e490890d32094412d85c5192a15d4ad2c1f128f55686069841d2b360f0c1e0858b090a120464a8c8f194e0b140de8439231d566e069804f083a1dcc3ba8f731dae3cc43c195a12b463264acd959cab47034c02782bb255644ec05a8ffb194e326c0dd8c8f222a0bfc81955a19ee61e0c20e8439194e14ecace959f9dc63262acec0cb0c5e110aacdc53b194e070405a829f05820b1464b8c9503de162c12b8230ab3304fc7a7422580961c1c112877d00260fe28e7c06d239d565e12b8ca8ab27094cac987492215564e2c7842b1ee63e2c1e18013234d564606582b104aa33eaac7c0c7035a4132ac6c41d1945413eac6904f192d563621a81cd009e446419c80d3192606a47958c8ea08b02342c482571eaa1ce43b48fb78c52162412b82a3208a10b465381cd2b1a07bc64b82bf1f6e405411a558d8c52162412b82a31f6e08c2826c6290b12095c151957f00164134118557f8546012c38295458f4e1842a8ec5891e6a5472401c09b1946423464f86291dc2100c22090450f4e1e122cbcca30b0a0a8c79a8057059230547f1841d0842107c64f8cab194e01541b98c9301b23b2464d8803191e072c2cb4f358002002c79a519180de106c7f1459787aa165c8c8812f290703ac887459d9f7a30ea1b9c5970b3a30540e083730cc546468c890829faf323c0a28fd6a89f32a4846d08d04c2442a983c2691fed423615387450ed64232958cc99054e18ac12880cb19524a8c3ba86f3221a001c02e52a38e960b52531c25b195128163138ca2866b0cd41ad8eee8b2b0d6c03d81a283f3168421b81f907b25404abf41f983f207340df937d0b2a135c2aa4595879a1654330848f08ae41047708a0514c52b8e4308865098e21b2531c05303e2008a502c017075a529c03183ec8f870be435bc041021916562d081f9039207341e69587060e55142f9836d037e0d740518607077a014c113892d09720f6c8348add03e2453ca5386430d6e1aec35e95830abe174c2088a630412083c17c8087290603c42ca94f70f862814a278a00940b284433394f716922b7435a87232b1e224c437930711b51f0e57189148b2b2d24369880b101a1e2c3e1859525622d243338a052b1916568aa92b108c611a4325844b073616545b04a6395ba564494f8a632b294a7e94f8a5a94c71ac4369880b101a1edc3e192b10af60e6c9518a62ab23492c5a495930f9a50e4369880d0f8656542f692b1a5625642acac8bd14920c9457e5593901650e4369c6cf0cee1b4aac8c595166928462f78a1095c7262c5d48ae30e3e2f82502c78b0f9a4c6c2f68a03140e459c5024a118bda2842ac7cb0f15ae2ca438f8958ab1b199c3e6931b0bda220a533ca672b12277aaa2c44f2a89562e59584c7160d56265338347148d561e2d082c523c95616543835f159d560e24c848f0cc555ee4f189e706be2802992d583161e233c26484cb17f945a644088bd112a231442f88bf264a45a2629cc5318c6050c6a04c5382b2314a0fcc2c50b4207e4a80957b23c92eee5dd8b46ab072eeca1584c72b032a141af8acca5670d4c9594a19961a255c07c8a589427284c50c49e18956198a496c12b12531a4c258487b90f6278449680f71251278607980f513c121ee442885d01f221ea0fcc5a1086e07e41ec957f871e4102533c34b068a279a531ca6314c2299c2b086790b2955f62888410a413482445c4d23aafa348c2048ca2aafb102c2028ca083f317cc0fc4f89818a3e24a7641f98b420b142f081f9049e55ee09590ceaaf304f40904c01886e3002abbc66f0ce607c41104c01a94e168401083d896f32de460055758352121409051f9883a47e23c0c40529da0fd63c0877907e953b620294ecaa3b0ac412e8fe2a9c70c440e280eea903185ca714e019eba434c00883c09a9f353c70051c1a38221c285bc44b216e139a8e0c9ad03a6248a8dfc5f3290133ae67591c1237d3ed66d18e4f1af637847da8cde881b1034a8e55738a0614145a75571889e4cc2ab4d56904dd55be1d595649d4f1124753556d8892) (q (ReplayFast.packedGroup 6 0x1d566478c3b1f021d546474f8182863e028d5c41f1f753e0664981bf1936070465381bb192257c405791ab0492091caf3858505f632ac7a7842d05661c4caef87a701863e028d5cc93037e326c0dd8c912be207dc64b8341066226823aacc3b2be204f43aa8cab03e2579a3aacc3b027a03040d295b52bc24a8c00080031eb20a9c1568755193246ac64b52a3827a57c4af080c1034a4a8c02c800922a14a8e95180472be2069406095e120223d4c64882b3038a326a842c13f08fe4b8c6528485193e3004651908519554b8e8d881152be202bc1ef8c9f090e329c0e6949303e24434af392e2a363028c05791b0abe30944af580a3202d57be38a8777078d57b61308c98abd732a41328c3aabcf02bc1248ca9294e327c12382fb0b0a06940519017187657a465384292bd6323c24395e6abd706f464980c11f7a1bc439586bf8d7e328aaf4c1cb039a0704647832b1925579e09095e58e2a1ddc82255dd837a055c6495455994a05140aa81bd19254a8e0a98c93037a465e0a18c8e9f033e0464c5045890e0f1a7b2c2511eca06fc0e281cd19263244653904500d604f48cb8c3a9ecb09440d28c9b05664a8c167826b192632a464c813f0c52031c17f82d50e921d147b087611e9e0d9c64886cb1ec94a8e61d81431876326c1598755192606ec0e08c91194e10b413395df01863262822c1c5039a3244653806b232e07c48225197885a09ac6548c99054e18a406392a3232d41160e68ca7085a0714648806b222a06940578c3b01825774a2a9045193d578617d80af29951d56654832b9876099464d82ff0eaa32ac61d80c10656327caf38fbd194e1bac0e3870b1f873f0c6484f65838e329a3aacc3b0182579464881c72bba099464d82ff1936329c36580c1034a3d943b383668657578417d8c3b018207c464d81a50b42529c8a7825119323d94464874b0eaa0caaaf3c0c1090e10a402d8ca2abcb326caee95b52bbd578e31482d4abc3326c17f88a2abbf038403581a505fe3d62aeec2ad05660a9c64b8c9b193246ae78f836d226541160358c3f0dfa120c0158ca507b6327214dc055016a446416182b9192e325464c806d03de0a6c06190452355184e158825d083210d42178613194e328c65080c52322147422155db886e0f62aecc305191e050c7f650a384ba162c85155218862329aa89c0d504d6405a7fdc0d71ff51afe06281530d7d46b60298663202603ac7468458a10b10840648543210a1cb43c384432217189c65450858192150c6434fb784d63eaea278c988fcf329c654853f2b391f1e1c083c28ed70bfc647460da216328a206c52719450b3e2478233859e329411983bf87be327a119c2cf194a3eac65383e1193a10348288251192a32a4069858b06fa10a41e187751ee63cc43c18f55192e0b041198c8f1ff610cc6518ca11dc63264065862f29d908ce64a905104a232a42c582cf194a0f8464e837d1f56329c21483c30eea3cc43b98ed7060208cc0079032859f328c206905104a2325465480d3009e0efc64f8437059e325c30680b51ff606fc0dd95128c1b10348288251192a32a416382bb19363264065862f05fa46b476f87f6881b32a464a8cab0b1241441288499081a32941368c990d32171c3e38f4d0ed65484aea8fb71935103665483df1946103464f4499940a32a2247c03701a60b361348f4a80c3126c6479085194e06dc02a814300c232543f38259193244ec64d85ad018a328a030c49b191e421465381b708fe050c0908ed70de2305424784991e260b34655860d294e32641288060859b06dc0a181211dae1bc43898055085a576c64c913b19360b34aec55db8286030c12f82a71ece000402c55d9836e0154aec913b193557663b382b306cd0b361668c990c1a32ac3658ca7210b124c8a3460d8b42453a166c1b5054a0f7c61d80c30ec6050c12f8c951eca1d9c3a5836706ca0b3416a832d04fe18947528c9700da3d9c20c860d19560b142d08622859f10dc069804f23060b0464d80b51ff60abc0d281c10376323c6538303222a421438987670e963cc40f995d91932094c11a83650b0a0cb4311827d0c4a09fc16755d984da0a3c77e5085a10a575e1ef8ca48537162c2c48c9f053632aaaeac0cb1945574e15e8c9700da0adc64c82c51956012414f80b3015e032c210862b0e0e1da430986cb2ba314dc65355cf836a012418187110ee23e147c5800f046d1c46004800b0e21573616195931929497e315925eab9706a40d595c9991e0c1464d55c78c5e328aae2c305289204d27eccfd90a69570e64d82fb2811570609e812d191d56fe2c38ca88e1f0b0c60a801d0e1e198ca1f868f049d1c3e06d801d022a071423f82c300a619742cc8249049e094417d870f023e1c5476b87770de256f464f85d3298a3282adec1c5086e02d4ad780b70b391c3e6478147027e050c6528c9318763eac069870f096d56ee3b6870b2b760bec1828c8f02860482addce991d16327c2c283c6a3330bec1829199191d56e665286a302b21a6443c4875995218bc16481d101b201941ef8ca50a86055c1308874ab6f129c6534fc5883e3f12adac421194556ce0e68536a20b0ce40e69104ab631d8c64a55af81aa326443b959984c232a243bc0d31926328c06a8c9900ca0f7c6548ca50c5e05042a1887590ee21d436d86430d86) (ReplayFast.packedGroup 6 0x6d402480c50dd61db400480110f660abc1528c951932544c61d914f0b0a16843fe8c9e8f3706d402480c5027a1cac3aa86eb1f0e1db43859579023611fc00480110db232ac6008c9f083a1ff4ad5858522a6325a3aac0c51f611cae0da8049018a0004003800302361c547b0914f0eee16143fe8c9f0b4232ac36cc42105661dc2293c2552979134664f95bf193e0df420e83c31ee61e0c8858f06899f327464f837d083a0134062800f0862133c65584d119260f9c02780d50e023f7c7f382b9192a325c64d858f0356559cad544d1993e1074062800f059e035c61d8fdf192a163c1589084899f10c400782bb0e020f9a222c777193a150c06283f5193e013420e91f906fa415c312862b078612046558585194e175c8238c97193601b40d595ad0e4a3f9221fd59d19510fd62a180c5195218bc35f8444877f03146508d23083610fa1b3c437001e0cae15d8700845b03040aa8fb0845309ac2d4417da1a60f02090c42102410256007829f054e0252090c1a9009203142a1862728c6110a04ac7011931003e65180c502423254007841f194e025461d91b1065502561b38c9f2bae048464a8ca3001e107c65381cd1936072c64783030382324c0e39115018a150c0a09510801f328c0628121192a069460b8229045a324c1fa8c3b012a003c64d81c9038a07346478c91222a329c29f813f077e329424190351eba04740be82b10e2a1e1c3cd87a91e0e10fc26884cf0a4e17a44eb86770db10efe1fa8c3b06ce0efa007cca3018a08a41fa8c3b012a08b46498367193e048464a804b034a0abc04f872b001e323c0e58ca70a7e076c1ef95dd1949003e0908c950096328c0628095034a0abc3b88f8b06ce327c1818237001e0f7c7ac81c38282329204acca3018a0d9c64f8121192a01ac04a8c91038607140e38c8f1936329cae784832bad0fd61168c93194603140908c9507ea01ac00080091922070c0e28c8f193604f4908908a87eb328c0628229024232540d28ca904ba3f8c1578c9b039207147a78c8f192208ce7de86eb0e1640fa116cca3018a048464a81a5046606f40df8c3b191e49c464d40c5818a03247b2422986ce327c6518121192a08a461d82cf19260f741ef8ca9193a32942c485431956474c1b38c9f1946048464a804b034a08b41fa87b30efe10fc35fc4031dc10fd60908c950552175c64b422d99463284691837f07ea10fa114c6bf02423254157822d0452326c7a792e31f011afe0908c950eaa3294a2a8ca904ba20f400086be8eab0d9c64f8121192a06941ed8ca9193a09743aa802b19563eec8e9c06d00de325c7f4c5d719410d9e6518121192a10741b38c8f039206f464d8c93055e03247f48c3b23c61b7c8d8c25d1951421612c86de9fd3328c20e8367191e070c648806b034a048464a804b037a324c06481c919360abc3b88f730396329c05880af1f8a18948138ca509020f1c8a185850c4632aa1b3cca3083a048464a804b034a0d9c6528fe9192603248428487194e07340e38c9b19224454157830300d61dc47ac8f73027a30ec813c3e11952409c64e508599463fa464980c9083a421464d81c5192246c409f8c3ea36346c46518fe91926421464d81cd194e14fc20e80c900b630ec1b38ca50242325415882a91956325c1f083c7193a3dcc3c1843f0bae348a8d8c12123c63252842cca31fd2324c20e80c90242325415791e32b9d3fa6651841d0242325411981bb038206fc61d8c91194e326c06284871d750d9e651841d024232542428367192608cc0dd81bf1876324464d80c51d750d9e65181a50192150c0a08fe90282048464a957523a60d9a7a7c1bf0392324c09e8c8e907b048464a825d0656329c7de86eb1f0e1c2c89f8c9b039207146478c9109064454a6146bfa8aa048464a804b034a3d4c0358c910386071435f475584ba0ac4a8e432b824232540d281cb039a0704647832b19351afe7eb8c9a86cf0c0c64d432ba42a324a090c32b0242324c16781bd232e30ea090c32b024206940e88367187609ac09f8ca91932323c06381c90386072c64d8c91194e01ac651841f0a7e18bc849884b107a495c36d86c30c850d9e0a9832b824246c43858755193209ac6548c3b065657a41b38c9b194e1bc43958f4f0d7e324a7a7c1bd0ed63d3a3aad5d50ea93d9664982cf18750cae8d8870b065604840e491d3191e327c7b2958719551d5609087550e923e1c8424755865657c43aa8c9f03e2447c654852319551d563aa8c3b06ce3e1c02391b10e160cac0d280af23a6326c15291e519521614af48ca708521dc40068feca3a706940e481c5039a323c88a91d3194d46c609086eb210b0d9c7e1c2691875148e15395e286cf32a4090836704ce32621b3c0c32a3d0cae09087551876099c64c8ca901860cac375951e86571d540908ca92bd2329c61d82671932030c02382fb034a1d843858f811e9e326c64982a506560d9c647812b1182206429195ac9e9f06f40dd8c8f1e9e32427c0c1bf039207146498fc3191d1d5613481218146048480b8c3a824304840de8c9302a657c443841218eaa32a48d882fb059e324c7c08cab191e57c40d295131932031c1538629027e421409082d50e961c4a971ced70de23ef27c0cc8f2be23e04af392e32bbf050c61d52e3991e0b3c951c13f19253e0605180171e96))))) (q (q (q (ReplayFast.packedGroup 6 0xbec38d8379065a05921fcc56b07f2576c1c08c9e89530dfc0478c950c2a32a2184c30906ed0dfe1148419011e32540748c9100c20dfc0d981a7194e324c21c8435059e32ac64f8c3b0b1e42121bfc419014e023c64a804b01d2324403580610e0a1dc43838f310f4e3dcc3be826b19560dfc2178c9f0b1e12a400991a704a2565c64c8f390c2112a620c83c286ff03a4648806b00c210640478c9500961c1c3be826b194232ac20c806b00c2012c383877d0ee23e1c7b9837f09ca329c21a8c9f0b1e1f1a1bfc41907f20e041bf8c9f193a0f741ed8c3b19521da412e8fbc84d7106421b84390866327c65384a9194108960478c95009603a4648806b00c206c41358229044a106421b843908661c1c64f8ca719421df4254c4e507020fe2112c26b045203a464881b1011e325403580eb00c2003c60a84ab0b0a420c64f8ca90c2a278464b84a90bae329c650842909ca08924f0c06103de0cc47aa883d8e621cee7bb82748c2b003c12b825d19321c0461d44a98baa12a433144ab803e09ac255822901d232440478c9501d61094025800f182a12a433185d50e7512a62548536895709ac11480e9192201ac03081b1011e3254025801f01d61094383877d0c2a1c6c06d8c15194e20f465084e502ca0cc464b85d50cc60fe41c08c9f0956576a41ecc910096175c39dc73b192d109660a883d194e10a42128c9f1942576c2e989e0907b1c0c3d2d58d193d1c0e25395da8c2b09ac11480e9192206c40478c95009601ac0758061182a027c2068ca71946107420d8c9f1942129c8419500881b107c651426b845232ac0748c910362023c64a804b00d6018413587a90e0a027c3b88f310f4a3dcc30a847f081a327c2c783c900261c0a206c47f01d232440d884a70936329c65286cb081918560748c9100d601840d8808f192a012c3d487050f4e20f4653861510af162465446158d96018430a483d811e325402580e9192201ac03081b10f521dc47b987051e62007c8398c9f0b1e0bf411bd049046d1ea6074842d0856109c6538c9f19423b94a80426b801e09ac3478691026509ae0758c150ad6198a047c0eb182a023c18586630ad608a400e824904d6327c02680e91922023c1828c9b036203ac60a830b0cc60bec03580610f5232ac651841d0e0a1d9c80685d5192d1ea60d8806b0dc30184291cca3052310ac1288fb7187656fc370426b81d232440478305193606c40758c150616198c09482fb00d6018400f859b2bb654041ec8cab1942106421a8ca3194e031427286cb10ae3ea2047c0eb003a3054127808f193e08b62cd85a30cc5023e60a80eb003a093c1fb8cab048e03a46488061011e30ec6518f1f256108a60628ca2811f32ac215804d077a094403582cf0452324c64c8ca9034e031c382874b0a45018600e8c15053e08b41358cab011e093c0308c8f01d60fda030c29f0036003c1358cab003a08b4047824f0c3e02d41238061193e026406d829100ca30ec0a1800f23aa0474653847f090a14d4652854b0f510aae00790330236048c653847f090a14d4652854b25450a4614f800f04d632ac00e822d011e093c30f858500c2327c04e87150eee41141e38feb194d023e1358cab00c2327c116809d01b6003c60a82fb011e16142cc861f07ee50fc0758c8f0a6e329caf29032811f0bec1168099011e0a7c06d801d049209448a78c99054a326c1828c8f1f86050c41e426b80c2327c116809d011e0a7c00e860705660ab41538c9b192e32641558ca107023c7c1828c8f052209241358c3b1952050c2c38fec8523426c11f85f305210aae1598c9b053e003c1bb82ad192e17641538c990566326c3038061045a0c1c2d2914e80c308b460a806119421c3465582b30556326a386c01f003a447c2d085d30e190aae14f801b001e0184650842f016a50241538c9919460184650842f003644ec04a822d013a026404780db05f60c146478ceb02363b8438a910b080641ba030c22d1db20aac64d830500c23d3c65582ad054e325c8998c989e9f323c00f85a12bb6115c38780ee855708b400f8c1505660aac6558c970b421754386d43f2bb501861968ed905f608b404c80db060a323c0308c3b059e324c09f811b0e1a1c5c7a78437086a32ac65382ad02ca325c7c0c33919213d3e14f801b001e56bc05a406181323b641168305191e0bec06d814302363b5c3788057238e0c1c1f7829f003e006c00e800f1e9e32ac21b94a70b4202d412895db229e56f477284570962018406c4f4f802a007430382ad2186325c13b82229db308b400e911f19560a9c600cf1f19311c660918ed929890fde2cc9490845b32541548c97055e326c7a78339003e006c00a8c01056232ac00e8c150baa08b465395b308ae49ac25480ee845b32541548c97056232ac2eb8ca1055e326c7a7833919220cb41518c99001e0a7c60087011876006c89d8c931946027406d84e502ca1c6438e8f870efa0fe41fb8007070244a464f83db045a32927a7cc95001e0abc64d82a91ea2325a600cc95055e326c14f800f06ea0ac46558433194210dc64f83810872329c1548c97055e326c04e80db065a0ce464881650e323dcc972476982b23292309c5890562097411887390f0e1da4309456fa67215ba4ebc0490096567c647483da5c6046a3d4cc930352156cae1811a8023) (ReplayFast.packedGroup 6 0x584198817721323cb464940919936023464f958d011e02340ad80910452323c0d7806b193e012403080db013e3b5c0b2811da066329c21c82aa812351fc2d2866101dd02360478c8f0092024460a811d011a32540918c91035e018403582290e0a1e9c65485a1195616145028610824703b41164121811e0c04647408d811e323c180808c812302340478c8f1946106c65081b101210476651801f02460f6422b808d05f6023c64780610036305414d8ca7092612940908c3b028a047404d81a9036a06bc6498c9b192244ec64c8663220a157c0e18c9684eb00ac0628f8908821afc65041c3987632940628c13182e32a41f6951f0c5e098c1cb86f30dea1d2c3e4878705a2110c22085f1050215043f287b90d3215ec2e4411d803e048c1ec829b194e124c047812118760514062847f191e018406d811d04ea446c76b8ca10de206c47de91b11929048600f812307b20a6c6538493194a11fc0478c8f00c2036c16783dd0386324c6548c9d0352150c090811d19561c541b3878719320fd41df429b818a007c09183d908ae11fc0478c8f0092018406d8515036e107c13a8c3b059e0f7c0e18c931952329425885551eba518c783853d0d1621242db885884eb007c09183d908fe023c647806101b60a6c08e82751eb90a6e047919682930ce464b4123811a0bec0478c8f003a02cc127809186023252046c08f191e012403080db011a106421a842f086e329c6508ca3195606dc03780c50e0e3e143c38483194a0f6c64e8ca90c4e53b2046c08f011a3b5c378829b1876024464a8123193208f40a283db0292327211ed5d52a3e32a20d8cc1508421c346554123982a048cada81b11945024614d8c3b011a3b5c37887131e62018411a823d19320244091429b811a1c543c382cf07ba0f7c6498ca3193a32942a183bf088a32640918367231d08f603091b1000b001402e423584aa149c002c005045d02360478c8f003e003c60a829b19360c24046809b036e06a40d78123194e324c6488c99059e03b461d823d192a09541a083d9046a420c891815f82be32aa1a0c08f191e036c23f8493028a047a11ac1231932018400f800f182a0f642c29083046a32ac39c862b0f0e3f6211ec08d058608f2184c08f191e036c08d81c32bbd0a6e0478c8f00c2036c00f81b51f1e046c23f83d90b0a070c61d8145027a0f6c6498c9d194632a41b9802b018a048c12e8c99192a18bc13185a11f7618f4410823f1061097612e8f351eb5070e16783df0386324a091c08f191e012403080db003e0a6c15b82b9056a325464d8c97036a01b409182290ee10a6e0478c8f00c2036c00d800f016a1c0405b80d71876324c09e81a902363d6413aced70002214a11ec01b001e02d40478c8f01b6007c00e8c15036e06a40d78ca7192632441678e91187608b412483d904a211fc24981451e6e3ef20d8c41b19561c346504165811e1daa091cf611f16048c815864082934274654408f811e052465582bb19320b1464a8253058e326c1608c9720ca023c0a48cab058a32540748c91058e326c1608c97066207bc030883c8293023c0b28c9905720ad415b8c9b192e32540d887310292161417e8640829306c4398808f02ca326415b8c950572326c15a8c97047a327c17e8148847b023c0b28c99056e32540748c910572326c15a8c9706620d04059801f07b23b946538ca90d96162457341b181d23244047816519320ae464d82b5192e0cc415b8c9503de018439d4165811e02cc075801f003a30540d88c950536327c0b2822d07b204a412541658536327c0d88c9504ea30ec12f804701d2324404782c319360af464b95d502ca02cc052806b00c2036c00f800f047a1ea41ec87711d62126c7c38177194a3ef40aa81e119250a6e13a8c3b04be011c0748c912baa0594035806108561c143a5860c84eb03a4648808f036232541618c9b057a325c19883412b3209a44d041b1ab6a0594aea904d1951059604780b3014a03a464880610036023404d81b3034e06c46538c9319363b24167913b058632ac61d8c99192a09540b28cfb193d0596007815f853632a2047c01b001e023c64a837f016a02dc0af8cab02ca328413a8c931ff63264184880319510c2600d800f06fe02d413a8c932246057c6558ffb193218ac21080b7011e32540748c9100d60c24abf427582be32acada82748613057c655808f10ae325213ac0e91922069c0478c9502be32ac42b808f192a012c0748c9100d6018400d800f06fe02d405b87050f4e057c65584990c2108961678cfb187505960af8cab084e006c007837f016a02dc1128c9b011e325402580e9192201ac03080db04ea327c18481291dca0de4653832d03663d240b2430984ea327c0af8cab084e12a400d800f06fe02d405b82251936023c64a80e91922018406d801f07b2161425595d084eb057c655808f192a163c211415f8952006c007837f016a02dc1128c9b011e325402580e9192201ac0758061003e30543b48ca113c20c2421286630baa0ddc64b82fb025207bc3fb87311f163ddc3bc877104ea057c1fc4309801e08941848c9a93c3305400780eb044a326c3b48ca10b0a420c2118c9e8ed3174c1848662884712a400d800f06fe02d405b808f192a03a46488061084653fc0d38c93059e1b7c61d44ab809601ac0d98f5b013e)) (q (ReplayFast.packedGroup 6 0x329c00d805b19260b3c9558c3b04aa326202dc1611956474c1148117012232540468c9f011e323c024806101b606a402d8f5d0ee230ec0a08f7304d505861148117011a327c0478c8f002a059464c8ca3036209440b08c9300b63ff461d4161836209440b081651932045c0488c9500c2023464f858f01ae0b948a186252a8a1dd20d8c08d193e024464a858f0452045c0478c8f00c204740d48225192505960468c9f012232542c78229022e023c64780612b2e04740d48c93059e30ecac88ca282c3045c0488c95011a327c0478c8f00c208a40b08cab0b1e573c64d82b9193257346514161822e024464a808f191e018406d82c70582326c64b81b506063fba08bc229011a327c0478c8f090a329423f8091192a04846538061022e06a464982cf053630ec655825919f5045e0478c8f01223254180808d193e023c6478485194a11fc0908ca700c2036c08b8cab23a60a6c9518f58822f045c0488c95011a327c0478c8f009201842c781610ee23dcc7c5823682c30484653801b001e01bc65084310385045e0908ca7001e02cc29b40918242329c04882bd192e01b403082b7193257540478c8f0586326c0da80b301b6003c08b8c931fd60a0208bc091011e323c0598121194e023464f811708fe12148a38ca4822f0b3c61d8091056e3264aea808f191e0b0c64d81b5057a325c03680a50242329c03080db001e3d7404fc161028902460908ca701223244076808f191e018406d801b003a003c60a8229013e045c65583f723a610e412780b505f63e140da8c9b0e1e4fea08bc09f194608a40468c9f011e323c06d801d02ca30ec08b8585078e1dcc3bb8ed70dea06c412382fb0286047a0d8c08f191e0944091c1431f79045e0b28c3b011a327c00e8249229e4ac204fcca30242329c114808d193e023c6478061003a11fc2428ca50246045c04f8cab02ca30ec09e8c930a9606c4650806f0dc60a442c28248813f023c6478123022e04640908ca70452023464f804900c2036c8e98439013e3b5c1554123994608a40488c9101da023c647806101b6007460a812318760b3c64981a902ca32ac1fb91d3049e0bec7ac4165811a327c6549513211a3262091c08d193e023c6478485194a11fc6518121194e08a403080db003a059409181a919260b440538121194e152c00781e885a311fc0468c9f011e323c2428ca5053632ac00d91371f550a6e21c9146836310c476041658242329c00f800f00de00046508fb10862100437a852f08061e1c7ee412380923d6438386fd05f61ddc003824f0b0a1ff2090c121192a059417d81232baa3002091c0911922048c0b282fb003a048464a82c3049e305407683f71f22325c0368cab048e023c64781b7011a1b8464f41658242325409182c3011e323c0db808d193e121c0488c9101da018406d801d182a40cc38a877704523e14036806f001a325c65083c90b0a093c2ec83070cc5048e1148c9b011a327c06d808f191e059481987150eee3d840908c95036e121c0248061003a3e14ad5800d192e0f2415e858523a6093c65590cf0d962152090c121011a327c0918cab0b1e023c64781b7090e018406d82290e223e12091c1231932023c64781b7011a327c24380911922018406d800f057608a48e98f8503620bec1818c931936035c1b7816903c106c6114808f191e06dc0468c9f090e018406d82808247023c64781b7011a327c243806101b657540918c3b059e324c0d88cab23a60a0609f8f5c84d7409c65241b1abaa023c64781b7011a327c24380610b1e565c08e4123abaa023c6478061036e1d8a08ed0a929fa0f22048c08d193e023c647804900c201ac0d78091193206c4aea8585023a3f04653411d81223264091801b001e575413580b5011e056c077845727f5024608e8cab012232540478c8f035e018400782bb045209ac3808763187509ae08e8cab011e323c0d7806b011a327c0248061083210cc21c87071942329c3bb8381090e0f020d8c08f191e024464a8301011a327cac68c990362326caea811d1956023c64781af00d6023464f806101b6003c7c2847f090e12146538ca50872411c2f985350a92190a0d8c1232baa04746558091192a023c64781af00d6023464f804900c2006c00781b10dfe3aec3bc847f090e329c13581c3a7f602d2091d5d5023a32ac0488c95011e323c0468c9f058e0b0464d8c9706065634091411d8452023c6478091192a0c040468c9f0856023c64781af00c201ac02487070eee1c147988091192a163c11b4091845206c40478c8f01220af416182b7192e326c64c82ff0245024608e8cab00d6023c64781af00c202440468c9f003a148c124411d80d6023c64781af00c2012404881b1013e3b5c0468c9f01b60074162824f05f604720d8c08d0f4902460ad808d193e023c00d801d001e02441618229036232640e1824705f603bc22b8281083210a405a93fb194d0a060478c8f035e01ac03080db1eb23d9c09f8f648387328c11f8091045216140478c8f035e01ac0468c9f0092018420e82910e0e32ac3bb9045245e329a0d8cf1f00d6023c64781af00c202441148049011a327c651841d013e3b5c06d800f05f6466484a9033090a324c6538ca501ae05862a581e88247023464f808f191e01ac0d780db00c23e142428ca5090e329c02486ff0e2e) (q (ReplayFast.packedGroup 6 0x328c20e80d5193202dc05380a5012e16141678c930c2a0a8c1958340812f025464f8ca9059e324c1848c950b16025c05280a7016e035430a8c9919460d04151841d065709ac66394fe812f025464f8ca9061232542c5806119560b3c649804f001e025c0028c9905760cac65180b51942107421c8381194e0f0c7598f06800b325404a8ca9009e003c12b8369016a001465143699952095c04a8c9f0b16018465582cf19260b041638c9719363d5476f8e96812f025464f8ca9061232542c580970c4a0d9c64c825713610d9e0308cab012e0aec172430980c232ac162910c812b018465583671932025465182cf10ea324a16ad5b7191d0a06011838307160a0464e409580c232ac1b38c99086e32a41678c93009e003c05a829f058a0b041638c95192e326c12b81ef012a16141188f8b0e92571c74b4095859e324c0308cab058e326c0d582c1192e01b41b38c9919520b1464a825700960a7caea8ca30c5e3a5c3a487451f161ecc3fb841b083e0c0c6508ca7191e0e2c38140619952013c02d80610b12161c64a8c9f194603142108627006e07c4011837b07060e2c64e8781194101866518095194a018464f8ca9211a326431380c5059e324c1f08c9d02ca13447b98ca70f06133c140409585aa21240308c9f1952189c062842b009a0b3c64991f90f061e1c7b983c3078e0e0423f8481090a32846538c8f061210c404a870685ab018464f8ca9211a326406a8627018a10ac30382cf1926003c2d48fdf05aa32741f08ca523f21e0c7b983c3078e0e04240952119410b560308c9f0c0e16a4654800f211a326406a8fdf0c4e03141678c9302ca13447b98ca70f0610c4140d4ed1941018603083d300c232a46518627059e324c21a8ca70a7e0a045f983df0aa90a06303806119460b3c6498435194e14fc59692570db64b2a030cca900c257b4030800f01aa3f7c5318c9480c3003c0308c950502326406a8fde8503018464a81f1059e324c1408c9b0356328c2108ca90c520b243038097194618f4410881f1e4d0a0665486290592181c04b82cf19260b0c1238ca30c7a572c4eb842110423c9a030cca9012a0b3c6498061194e06b416a8c9b06d23264aea862905023a5a1b4c061194e0b3c64981ad085a0254027800f01aa3f9c64b8229239d0b562168ca9059e324c007958f19320ae43804061995202541678c9300c2026c0d581a719363244502904e80c332a404a80611932575431482d50503012c027805b0e921d147c590a7046232840f6838b006e008a030c095009e003c06a8fe70e02325c15c8c9b05fa3d5439a876500b6003c399806106c9025e04b826d1931025e04b8ca282db0a040b64097812e09a464a4097995218bc12882cf1926016c00782a3012e323c1358341193e0b543a687871e0e420465342d5abaa0b521a0c2a3083a162cace87831ee63e2c8254097854657541288ca9059e324c0d48097193e10746cb409786820944aeb8097059e324c0d482a3009632a431795d5009e3f14653887706d2108420d8cab19423b241fa8c9b2a2a1e121b4c2a300961bb204bc2cf192606a4151804b2baa32a40378097001632841c5842f07be32940a0959d0f06518c7c5847f205208c21a0c2cf192606a4654800f0a7214fc2a18ca7194a0d040378097194210c4297847f0926474464f4341859e324c2a18ca503520a8c0258ca90c5e575412883df05aa327c80d874482fb10740d48141090a05f40068e0082fb05040be432b88660caa184cc93001e06b40d38ca7192210c4795852e84d70b3c649805b0a7e150c135417d835212140be4165883a4092048c2cf1926107421c87e6800b327c64a82a3018a1064ac98cab086610e46508ca7000a478ca7f400580b6003c0d681b71926323c1678091187653143ba87771e621bd40b2800485a3326421b863d03e210bc650806f086a329c21b8cab0c5e1064127824904a20a444258f26852306dc0dc95c8847b453c1488ca5086a014c023800f19320b441ec84a7191e051411e8f87061202d4198c22519510c2606282c3057a0b1464d8c97195606d403686d885a30314010837b07060e2c64e8ca108360b441289443195618ac3c042d187063274015838b19423e24155c62f19510a461ed8493193a54040158ca11952453c64c82630c5e3e22060c1532b96030417d804700b6003c7a095b51956328cad48f7f083a106c20f8ca5193e328465385a109265402140c32d213d09ae65282379f4e329a112cc9904c608943788753014a05648f282fb1f19089605b914f19320564a8f41c380b6003c23f8485191e0c1409a41b184aa0a8caea805b001e3e1c7c58fbd046a05140b2c2fb0259058612a95d50b2d048664781b51fad045e0ac8fbc8123016c0079052811f016c007812f025a129c17d8ca70d963f341b48061865a0182046c2b7048e023464f824906fa16146548ca3018a1074aec408d856e091c1828c8f04921a442c2805300b63054a53907b195632a4a8995b5140a30ec011814304ca328c01280c50eaa1bcc37a87c90f0e42242208ca508060f6c64e84b51a4501860ba8c9080b7023464f958d1946058465591d30452045c0478c8f00c2036c02d8c9303520a0202dc08d193e024464a801b02c232ac0908ca72556326402d82cf1876478c909405b82c232ac0488c950242) (ReplayFast.packedGroup 6 0x30548a783052b96326c060832d06ca0acc65585a107ee12441f540c1800a30ec01c801301ae324c04f8305193603048998c96813f003c02d812c812300e400980d71926057c05b80051876016c0078c150dd6045c64a914f0d1e024465284911e2604747cb95c1013d047601c80131946035c649815f0122329424b8ca70a7e045c64a8725016e001461d81532b96076a048c15f0072001461d8013022e32548a7868f0dd6035c64980b70142016c60a81551f5e024208bc6eb000a30ec12c80978072004c06b8c93016e001461d81531f79004e0af8013193e129c653849b194a001461d8c99012e32540d887831946107c29d843e8027326404b8c950546001461d825502be11fc08b86eb0eda3d348f1823100260f1208bc05b001e04b40028c3b1932025c64a825502be11fc01c80b705f604746538497022d047615180051876095401c8429023a06b464991230b8a08d400390790e71047601c80b70239025e64c815f08fe00e405b80051876011c02d800f025a1a4c1828c9b054a097c0908c9f012e1bacad395a102a6329c64984290522448c81b80010b89025e0908c9f000a30ec64c800f00b604b412f830519360a940af847f007202dc023876d1952025c1128ca51f4e329c21482912431025e007805b025a057c349847f000a30ec2c2823f012e08dcadc4121800a30ec0af8039182a126c2518ca5045a0cc204fc2511f79025e214876d078d025626084c7160100e602d800f012e327c1148039086a329c0db8c8f025e08a404b8c9f007210d465381b704c6323a01cc229000a30ec0078121191e06dc0d48ca71926027c04b8c9f000a30ec04a8c950452048464781b51936003c02a9119192e00e43758f4d20ed0486090815f80b6003c0974039800a30ec01c8095192a0954aea8fbc822f045c652412184ba326c1148121012e327c02a8005187600e404a8c9504aa003c1318c8f036e329c764815e84c7328c0908097193e025464a8039000a30ec24d84a7194a329c29d81b10f0610fa12ec229012e327c0da81b905a908a612e8c970242025c64f80550072025464a82a3000a30ec12a95d5008e003c114877100de328421780b5058232ac13185851e69098e04a8c9510ae212212ec1210072025464a82a3000a30ecaea804700da1dc4114c005187600e404a8c9504aa328c7c38161193a025c64f83db0361058601585c4826b06a46494121994610346538039012a325415195d5000a30ec12a8229026a048464d8097193e01542108ec9195504d609a8097193e124c65180051876026c04b8c9f0072025464a841b19420584a804229812e327c02d800f025e129c09ac40d194d04768f1811c812f328c01c8095192a0a8c0028c3b04aa575420e91e30dbd025604a82c5195600e4651862b08420af464b806d0586326c14f80532baa001461d805b001e07c404b944f193e08a4653823d0b0a0f541228135191e06d4ae94229800a30ec023805b037246ac3d980250efe0a020d9cff7028b4bc41104097800a30ec12f8038812b328c02980392baa0b240028c3b008e003c65482630c5e02d420c809505a2327c8468cab03e210e4219824f194e328417d829100de025c64783052126326a04bc4870e3253140018144812b32a404a83d3193d02562c28419000a30ec01c862f001e423465584390866329c6508f6d1ee61e0cace8f070a7207a46494039993200e4654408f856a46e202ed5c1192500e601c8585012e00e400785890b1632ac64f82bb275500e601c8005187601740288c8f0286206a02ec03900a6014497a803900a6001461d8c9500a2323c0a18301102500e60028c3b04ca00e465580051876003c02e81b3192a16a415880951fce02d464b822905723d5464d87350eca023c64781b5060656d412e41b380ba003c7ef83d3193e328c0028c3b00b6305478f81f10d22444c64e8165005605163bb86f50b89017602e8096818b3c4c124405d807232ac0028c3b001e0ac404a8fe7016a325c11482b91eaa326c39a8f4d0eca1bac02e8c9f08561b7a02ec00518763ef402e802b011e32741ed8144812b0ac40028c3b083208a436f8c9f086a10bc6518ca71942189c8c88613036606e40f78c911936325c19c91328073001461d800f0576328c05a80c5083210dc2198439193e32846538f6d00de1dd47b98f31012a453c01c8c94812f453c64a40959946001461d8433194210dc64f8f6d0eee1bd43ba8f311ee601bc21c8ca70832031415d8039192a167c04a95a900b902560028c3b00b63054ad14091993a01860f891128073001461d800f227e428c80a8c9a800b003c02780611956025c01c800519320aec1b3861d016900166518039012e161404a8c9f00c232ac654804f001e10743178005058a02d4219809119421e0c1c09566807332a406a8c9904c2025c0308cab061232542cf85991952035464c8ca30c5e025464f841d0b0a0b3c649800f182a00e4647826b2b3a1e0c3c28f730e960f1c74b847f2b8a326a01cc309192a32a406a8c991946025464f841d012e1614027805b065656743c18f73078605941c08c9d194200e40f894648657025c0308cab1946035464c80b70b0a025464f8ca9059e324c29c853f194e0cac152920d19350cae0d4841d009a0cac3b687b3001a0f0a195c62f1f050c2604a8c9f1952)))) (q (q (ReplayFast.packedGroup 6 0x14c03040c198ae314a04fc34f0be201cc282896a813b19cca4e409b8752276a04cc44d2181025e224839b0a021182049cee30c85024600a80fd019d02362fc82770bc101de4c2850309fe2e7a02ed37326de2e7a02dc6bb0d72104202cc6a90cd25052023c605287500e65c686cc80571974187402599e2051c0ac8c4880270b1c89c40119146233c1af88b8800f107c05f840709ca058c38e871b0efa1bec1f9800700ed003e2728ff080171aeca3c40098c4610cc2f040058bee426a001c40f0e5d000600082fb008e325478f8005000600aa000c00b191e001461d8003192604f40008039016e016c007800919320a841528c97193632a4a8f805d0dd640746484009808e325400080390142001461d805b182a453c0088c9b0026325c1568cab03e2099c2cf80088027004464d8047192a004c0058c8f000a30ec0018c93027a00e405b805b001e07dc02e8c9120220094133828f299d004601c8ca3008e3254009800b191e001461d8003192604f4000809d013202dc159872b19560164375801118b9011e000805b001e0abc1548c9b192e011c648805d867205d2023c00b191e00e400980051876000c649813d016e08ca009c0052bd5000e000803901ae326415182a5192a326c02380130005011e000803901ae32641528c9b0542325c1538cab0546325404e80990016323c0028c3b008e327c02e86eb2b7611fc0e18487194a0a6c653405d8072001461d800b191e02dc091404780020a9464d82a1192e0a9c65582a3192a027404c800b191e00e405b80a7000a30ec02d8c150b423a6418393a7028611fcad395bb0dd500ae06c80388003000404d800b191e00e405b80051876328cad8958d193e001461d841f0842329c65585a10479004e01c80a503e2094412486910142001461d805b182a444c12f8c9d011a3262000c0390142001461d805b182a004c02e8c9500020944001830704be32640f8800980c2023464e400384a23c82000c00b191e001461d81430016323c00181350006045c375876d0016323c0db8ca70026017464a800101220024183802b193e00e4891800b191e029405080051876016c60a81f100c232740b2837d299216141e08ca5049211fc958829b195500ae01c91230016323c0db8ca7035e32440028c3b182a08f4748822c801300e48918003022e1bcc3a5800b191e06bc64880130002024464c800518763e4464b950f1951000e009805d192a00040488c990016323c01c80b7000a30ec0238f53004a000c0158f59193a0bec06040018016323c01c80b7014a001461d800f00da01ac04980010012325c648805906721bac3858fd3023501760028c3b0016323c0a180971932298c009800b191e00e405280051876003c04f805d035e06dc0d48c91194e324c89181170dd61bd47a68787023a327cac88cab245e0bec1ba87f70291047601c800b191e06a46499123036e329c0d78c9114c6029c05080051876016c60a8e91023a32741558274823b01141c1802303da3b3c11884a50b0a40b208bc039016e00142ce405d94c6017401c409f8016323c01c80b7000a30ec036806b0126325c64891d90e6d025e0058c8f007202dc0028c3b01ae324c0d487628123002c647803901ae324c0d4805d816e001461d80471e49004e0058c8f007202dc0028c3b193606d402e8c9901ae324c09e8013192a46c42d6401380ba32640098f1e80bb004c0028c3b00ba095404881f11929017601c80b7000a30ec023800b191e326c0da80970ee23e2c3d986eb00ba3254181823480bb004c0058c8f193606d40028c3b008e00e405b80970f661bac02e8c9d013e0094060c1f10072029405080051876016c1278585004651941c18ca1193e3dac654409f8016323c64d81b5000a30ec0238039016e025c7b4405d800a30ec015805c812f004c64d800b191e00e405080051876016c036806f0002002464b8ca103e6535464e809100ba1bac38581430ab5024601c80a5000a30ec1288255048e325202ec039016e001461d805b001e058402c912300b9004e64d8013192a024404b8c9d00b601b464b81f700de328401c80a129a9025e048800900020bec0058c8f036a00e405b80051876025c64c80d7192604f48a88fb0812f02440358c9100120bec0058c8f036a00e40028c3b00b6003c04b9123192604f408d8f9b0e2605dc3b3816c812f0bec0058c8f000a30ec04b870b0286046a04bc00518761bac12f81608123328c0058c8f036a001461d82fb01223d9c64c40918072001461d800b191e0bec06b914f192608fc3cd40138016089c186400b8072001461d801301ae324c0a9811d01223d3401c815f016e001461d8c15013e0bec34980c1192a025c12887f7192e002c1588cab0baa198c91984a3193d002e0608c9501223d3404f82fb012e09443fb8c970072004c08b815f0d26047406b8c93016e001461d8047045e002c3d9830f034e3e0204bc0c1192a001461d8259012d0476651815f083a107cadb8c9e812f030464a809f05f602447a680390026035c6498ca3016e001461d8047012e20443fb8f87192e045c08e8c9b03560abc36c87b31956106c7f4411d82be00e400980d719260ce48e38199285a13648e04117818232540488f4d013e0bec3fb8c972266004a060c15f013e0bec04887610072004c06b8c93000a) (ReplayFast.packedGroup 6 0x9fc1538f5694ef09a401b9577009e29da531c42d04d200dcabb804f14c629de071830b00c1298e134842d006e55dc0f8804f140a298c535c691221929960718067025d298e1ae9493284e444a502c2692a0927b6716817d1c6127861ee82691faa37646f0841d07c2379c01b957703e2013c771842d1e96402c6e182fb014a02dc666910d00d21a4488980db01c603940738d451b2a0fdc24281af1bda0a9c7c24985930a276e13481f1006e06ca4ebc4850e3126168ff856307ba160a4b5cded1bb2163c6dc41c18aba07042a9446f88de3b1a4a0c6a909ee556a49cc8cb064a295a496c6a70d562bb2495cbc317f22f3c25d8bb091bb1074916489d913a31e43158c88913b189c3148c7490ef050c09c8c4e90eb33bc0a78c5490d70d4c13b901890b34ae42ac4857897a506a39bc73712ca13fc5b446fbaa16454c34891ae80f31bec852807890ab29dc28f8a6a90a74cd45f848498ce2418a29ec53d10923782425c04900963542424c53b26e120f61808d669063013c01a953c8a7b14f49b84821a5a2140c2808966903f28e451f8a4329b228f240dc16d10d603e444e481391b623e477b891490233bd45e748038842497a3fec147187d1fee70b8cdf050638b23fbce790c5238a23f3cc0f182216c460447dd976a13245fe47a98cc60be40739112882701b4150877081a31b6c2848643082603443cd47a78a020e6c96282248f4b12042418d5e8f37104c7e584108f0b1e145b985f114711e162f785ed141d1e062f785ed13e11dfe3d585448efb10cc8cf471788a61c5a3acc67f0a323c0a38fc1d309921c7a32ac7590f3e0ccc32a87dc8ef3112c0ae86ab00b242d429e81848e731ce43f5476d950e17b453e476b87561b8a3b4c6c7218d1d9e0118573231503ce07988be8ecb1af436286428ec714ac496476186ea0ae4670475d8cc204a4077475589f2230a3a9c62121350b0e281815d08961d74176412382460b0c29347498e9225023a6c1fd0416008a3a4c74912b11d2e3498f2f219d1d261af893a817302e48b0474583c2157239dc44f21d91ce63c591648e6f13f428289828e6b380c3fd8e128e673a4c89e47318e6236f43148de28e6318bc3138dc48e5f19a43358a4a8e572fe42648bb08e4b24d442f832512ad1c7638d85e70e251c6e4d98a570642232a38bc08102151c4e52988c7064226ba388d3ed16711c3eac28b3a8e1b113428f84888d0f4ffc3438ac48e0f2e345f541d9834e0762248c5ed09210d0627a8cc0862b0c549d6425784ae0d02382c429208905f6064817c8e070504aba47018d024be237fc4f5216d1bf633895708df7107482b41b58d1e06d237ac037260d1bce13f95888ddf1a3ca7446ed80a6531a2cbc6970b2d1b8e2fa90688dc317cca9446df80d232e2365c44f2a5d1afe2f7932c8caf3134a2046418cd2195a30ec3552915185678694368c2717cca2246118cca4902306c0c721310ac61588f708b931a0477845c58bda4e922d6c015203d167633991888b2f19dc90245958a123f822adc4f522b9149629294608a97176c2f08437245115060208f0a83b302ec0ec452f8496092417d829f1eb10ce619c80a3014a519c7ff80e50b29149e32f83128a4714247dc44e78db64bfa19bc3371f3d136627e839b098e54e2268c3ef2af9025e2b080970b624a3c1124227844e3eb2267c51b294912d609c8d42895719e42d985ef1f2912a61f6902d07d51296223924f0245126e2f28638893319a485a4497a23a1a6a249c4f902ba4e1a248c501261506c633481b0846b19c411a44458736112407a917688830bdc087443f8f6e1e2c2bc86af22c510d61eb8e8b067510c634784b2885b09a4a834427835a06ac3844425869e01cc2828e9d051908f6165823c88471b1c17c441987564732207cb8b099623e2206c5e10bb60b043114409aa92190a1fcc50d08e9035e06b81e887eb12cc07184ac87e713fc9a840c586220c4c16180c487af0b0c12743d38bee3aaa04bc4bb012d0f268039040878b18dc31a86c8877f053481d4381892e545a079c0f301ee25221bfc92922fe04a4895437d92560d1c4a04373869e0d244f6436f8cd243621b4cc83080e32021b3ccaf1ad10d9605f802723923db2198c017003a0432195c0a525e50c2608180fd23e1030e06186ef23dd0c0e020803d03410b563f2864d0aed0b460739298859f14a42aa42bda2224f8a0c2c349217e061215ac0e502dd0ab666684091ba50aae2de85c3167608444db42a98db6437a14dc51921fd0a462f885ed14490a062a3925b09cd09d65c68bfc84d7008413e82c123d5098e2c3848884bb131c7ca4255803a005410f423d8b7e17ac3049175243d08de2fe86db1d3508d636d90ee846717cc0229068846317cca9492ef1dc246ba117d49f042642ca114c61b20a908961cd91de83ef02cc89241eda19e085409480228387192c3238503216906d62b683d70b4906c628180f5216905b60b680f501ee24e20b6c97101e629920afd1e102be132c2668b8082cb555caac4163886244d20b0c5172295057e8f08bc523c213245c4415582aa39ec3148e2a82ab189c3158e3482932ee428d8bd6827b04f448588e9097623da09ec13d2786238209ec4c711b904d609a8d430286319209ac153027e3162091c65f062104860578248823b306460d927e822f)) (q (ReplayFast.packedGroup 6 0x3afc8008403005a504c6bc402d805a504c6988d811ade356403581a7054e0134401402d8e6234e469e8d47083a0a9c13094d0800f0124216803704d23d2c052910d0d22000cabb804f03e20f7403080db091e0f8401680cd1d7e5694188857f23fe031ca1f807527f6001c8ed811a800f0f842aa83af006e3d2c051900b1dc6001c3b2833f1e89001e0cc80b7238209846ad81ad000d02de69c80b71a81001e6568d5b1aae34ac0038cec809300dc1348f4b014a443407480490ac65692024c03704d23d2c052910d07ba0f84001804f085a1a44074802d2aee018406d82fb2016123c2d28663287e01d422980ed27f6038406f804881c304540d49533036e364a024c3e1006e3d2c9fd85551d7e402c0cc85851dc60f7402480e1023e38847138e8f1c5d047e0af8ae28093275402489d281c30f843178ebf2016066477180e10eca046e17c942c81c30984492404981c20122074c42d006e09a47a580a5221a1a44abb804f00c215aca134049809212140a087191a09038609d804881bf106c20e8d1f19b639746ea8181077e3e6440340dd8196104a05bc62f125501be4ae850516a10126070811a800f05e4003402d87ba0f84001804900de00dc134848f2016033401680dd1e9602dc216869105f655dc027806101de19842d2807501be363c6ef8dd71bb606bc4eb40df8352201c09b8f610e5232fc0eb402d83e234bc6bc8cb31a7e069c0a6802c819b00dc134842d0d2255dc0f8804f00c203ac9ba81b280df123c6928d071d7e33fa036c99f13420d7c4db404980921bd41ee8269006e10b47a580a5221a01bc8ff404987ba09a401b9577009e10b47a580a5221a1a44024859900d901268ff804880df07c413494430b32167c01b9577009e01b633180ed00c1012613481f1006e0512006cb37168617044d9400387c209a40f88037009e003400180491a4e39dc6bd8f171bc205340368da301d245e40d9406d84d200dc78b8de119fa393c0d58d2703e200b48058cde805b05e406f80bb005a3ccc7df9060809300344ed8049058a53340f88269288616642c2859f1dc603341ee83e1001a000c036841d006e55dc02783ab00de45e4a1f80c7235a33d46bb8d5d1a6a1f1c065876f0df2047c65a82950065047e016817f224101be02482c5299a07c413494430b323b8c06683dd07c20034001806d006e55dc0279179290645e4a2185990b0a10740268d771aba354ca1f80c700de1f1c06582a11a6a3dcc3b881a52a6a10e429b404984d200dc02440cd801a09a401b807500930124a85921b2982550c7fb4049801a09a40f880370092454ca60947a80eb1df41d589da80db09a401b9577009e39847328d211ae23c5c67e8dd91c8603240a685430356076c393872d0df21e1c03680d51f3a0a6413f807519b901b66ec80c9019a0c2c0f88e2300da39b4a2183f701d60182066c1f11e3e091c71182c51cda01b6210862b0885000e216800d07c20f74134803703e20bec0018d271cee398409d84852aba51ec38a83ab0eee531473786fb0efa5302001c26903e200dc00193650491000e00183e1009e1614122806d083a047c38a8777019a1c141e384851bce3a040698162823f0bec001800d07c2123c6868de701ba04ec242811e80db01242cc8003001a0f841ee8269006e55dc0f8804f1bb2399469080d328f60e842c083ab00da55842f040c7a2f203b4887406d82761a4408a85d722f2443c72f831101da106c7648da12a6a39a424184e50a761492001c00d07c20f7413481a9018e000c17d806d22a61614024817d100e1c547b087770e52076473283bf02ee060466e82950dc907662c285d7019905f66948d21083a1c0c070c4852bdd01b67718a05221a09a41ee83e1018e000c024859900da1bd42c083ab0efa1782036c26907ba0f840638003140a4434348800d006e276c2c0821700da3d2a066c41d14ed01b6066829d0d7a3beca1640498d2200341f083dd04d200dc8ff89850b4a3fdc36186050cc215b423b83ba800703240d4804903e2542c78f82471e42486c052829f058a16144f680e11cca38647298e83083a01b431586d905a63dcc13f828314ee000c67240e1819206a4024854302fa3854736806d08423cfc64340c7835200341f083dd04d207c46938e771cc204dc06e848501c2542c78f82471c2e38b414f82c500da031c7ae842b1cfd038613483dd1cc20f8473b8485001a349c40287150eee5314737803705f63b8c7a5900b014a337c88690a10d2246bc3fd400d87c20f744f0842d14c60454166813f001a39dc730848501ca368c073826903e200dc7a5900b014a337c886817b08624dd443180fd0441003616680e501b6278453181a9085a0bec1f083dd04d2046c7b08729001a39946d0854303b2402c66e400d81b606a417d811b0e2a1ddc06480e701ca09a401b957703e210742978585078e0f0c242800d01c20fdc7418ee3054e38c2297d1531a1214ba166c42d14d60b3253bc3c70f8e121473940e1835210740be8f5901c2369a166c037059927b64f68e2294d709a401b957703e2013c0528a6b2225298e2168269006e55dc0f8804f14c629dc071830b222529de7718d5c94c710b44f083dd04d200dcabb81f1009e031c5318a771af635c46b3841d009a515c183911301ca039c69a937507ee01ac0d38ff71b0e) (q (ReplayFast.packedGroup 6 0x1af4a6b49338a0613d44bc484f909e2cdc2e189af27da1a441ac9107003608fc31a830f06261bbca2d4855966e170c4d7885527da16dc883863527a62cd2495c56b107d183e3078fce90ab2cdc42a892b0b8626ba495d3ed108e1df6107820906a219cc348823f062616b4218877d20f65232492c6a719892166094843090ab2cdc2e189af12a2213c34c93ed27a608fc3488209061e0c4c78e90910392079c1ba8f43058e33dc94986e507be10c4428c0e313a9213e59b88478b6e2cd2421d44b28b920fe11f8b5c907b045c1f3483b963e140c4bf483985a24cc241bc4550ef120b6072810c8e770ff402d465586920d7ca4d851902ba195440544d389a61cea413c6db0a121572411c34726351fd628c91ca8eaf057427c87f90eae1fd204ec5090139207630f8621016910be30f91a3085e426a40bc0730239201e338850f06aa437a402c0a51d6d10160de8132867301840a18339188a10142058c428827104c0d048039916050c6bf419da8de06720b7c2390045037e12a816e809f013c06f47fb809e48aa3e3c04f248d036e02780da8ecf013c3b34541809e15023d4c04f0f511d36027874c8a97013c2a54409809e10223c3c04f25d10f2602783c883db013c0f642d1809e0b423bec04f23e11de602793e48613013c184437f809e0dfa15ec04f057908a602782288eef013c8894771809e5352009c04f00251dbe02790b28eb7013c935472d809e297a117c04f045d1876027861c8e53013ca324727809e511a38cc04f27351c56027943c8e0b013ca104703809e47ca37dc04f22f11be602791828deb013c89746d9809e44ea31bc04f216118d6027902e8b43013c7644599809e3b2a2c0c04f1d5d02d602780b48047013c0114543809e3a320ebc67303ad14eea378310813b181404e452f889212f49c445258ce60d6486f44d98b7a1acc1cd848f0c92192c8b89216814314041cd80a10c92192c8b891de891f124491f42ed82ba0d043ad82ec890b4a3c23144438cc610e602790068863013c9eb442d80f621aa210c119184d104e5ec81a2880717f40f543f98d523aa21e3c1bb031607821dfc3a307f10e4602781031e8d0da6071812e86cf5124097433986d2310218ecc5b02a6351218cc143027e319a169c6470c9e1ba2166c44909310ab61a482c2801f102c00742a7889606c2146c4490915088616480730519031e0438198815b3964702858b1c8902ae2808f948153031c6b240a18bda136202ac5030441014e36d855280a352cc6af404f80aa02a402880ab0142014c0279568815302a4a5f882681530b348dd405580a202ac0508053009e20741728c6880a30144423805300aa185c2d4405181521614056869700aa014c02782a7105a52b402894230b6609bc42182c905b6493410894af239a208c41b882710720e5c1a58501055a1cfc3a7878d258e03dc40b42ad90460154027924d106e17c41564051815a014440e8327102d0146153882d015a014c027826f05b6208c166805300a20c341ae94ad0a4e01542ce82111076210c42885ef21fa1ed43dd8e930fe23c348798483090235c2156c28904e25302054c0ad00a60144054835d061a20b418e881d05a616cc15642d380a60144160c2ff05fa3542054c2a7105a0b0416994ad00a2014c2938607015a167441d885101521fbc1a885f3098212f441f823510710b4e05682cda972205a160c2a7105a52b42c280ad0d2e199402a8053009e508c2d9826f10860b6c31a8637249a0844a578823106e209c41c85f10696140442886a70f9a45b2156c84304220c6441342a7815a0c7c40b42a1907a380a056c84f0dae1f7c05686a084d31ae42ed4221897a47120fdc4871b01076e0638d6283b315842d8857683af0d4411b41b38a0e55aa0d7c347069224ca0d3c5db0bc20b040fd417f875e137c77d86b90d76439a0bec65d0cbe137c77441798a0603d4ab6401b803e006c9ea41638c4e18bc719415f94d22154538414d9bd2150c73d4145964a2cbc28b8b188283147c4bb413d8b7e26d209dc2ad1bb904de28f8b26823f199c3348ba680df01bc4b8411b8bfe48d2074c6970b7a0032070c4dd0a0e11f206fce8d08f5036e9c69536819b057c09e40c7818e121c2418e3e818f39042428e50816f01342158f7480eb05c4077404986921de2016c4f91605000e024842d006e09a47a580a5221a000cabb81f1009e01d401680e314ca4f340114049885a00dc1348f4b014a4434348900b1dc6000c02483110d423c7435c918110d63fda03ac0370442158ca86406b87224442030ccaf06ce01846584049809210b401b82691e9602948868691009e0c44035856323e20394ad2406b806e09a47a5842d014a443434880a70146123c001957703e2013ca868663005a03b4746883105a204341e7839103220f8c2d2833902ea4fec271885924ae416a024c42d006e09a47a580a5221a1a44805848f000655dc0f8804f009216842cc83e32a1a0fdc746802d05ee509c168810d1df2138a030c40b1ae90126216803704d23d2c052910d0d224684216803704d23d2c052910d0d22000cabb81f10b360f3ca868831005b569417c86c52301001e30281ea800709a401b957703e2013c1ee83e10006123c771842d1e960294886869100c2012400380e3284e03942b185991b1a3fdc110827f0202) (ReplayFast.packedGroup 6 0x1a5c06885650e32138c1b185c1238e26ea2e0c323001a03442fd8565040e234c18643638646003410c82170d2e1dac04580d10bf6159410388d30e32138c37186fb072e0d8c07880e5061a0d744dd836d0a963b8c31e86070a5a079434b84e310e6216c53194330b82500a531cce31b4a05ec6f2454b89520fac053854a9377514c78e950114c5234e8a994430bb921a605384a890a351bc428485b92ba216c2dd886883ab234c0ea49b98df61dbc2c149638c32467a1b1c96306c613ec27e85bb1371258e4b189bb0a0216ec5b349e7abb618e24e9c129018927061249443268d21ce0b285bb1382258c26688729383131c9ef497f8ad209240154963973616ec4e040d1801a17ec8c083a106461c9c3488697001a1dac2fd918106460e842c0821712c647b401f80d109c603340f285630d2219bc9ba942701d603b462889d510bd258e1ee8003236d025604a93e092bb0c9c49148d38bf61dbc0718125238e0be435e88d30ec200aa469d4432175075632e81d48caf145c5fb45c18da6139e8788b7e83ab0c4c3ed831081a3158c348866f26ea50fc08b89d30625003606884e703aa0032273c0d112fe003451885b3006b23241928a54801b034401a85c1001a141c36d81b309ba070495387870be648d2068c00d006a1b6c32b80d10a1614949f640d18cae003401a85c10236234c06884e6909f213caa38b8289cf1a5c59d8b0712a227e4a0988c715ee2c54353834f0be206c2068c4e70bfa034425c83ef16762c1c4a888c7162a2c8407a851f0dfd234e32b800d006a170408d84d709ce199459d8b0712a227e44638af70d4e132c28180f5069e17c485a844b1641219e43388d300e62232422c845170a13144724657801a00d436d897f0cae142c2d988c9064a149452a4845899612f447948418a02258a32bc5b3001a00d42e0811b12fe2d04584895313f61a9c2f7834f0cae2c5c25e81b11191195e4bf85b3001a00d42e0811b13f60d3c2f7850309ae139c4648af9099603d41cd836e8c1f000c1f4452f93f20d1c567436389f613f45a7426393f60d1c56841a7aa024cda07cc34d01f212620bcc4cd098223ca01ac9e71656279c59d817917e6279c2e088c7006a2c540d381d5a52e28c452941a78a3613344a88f110f5625745904035806a143c863810727d900d682c8af709aa113c46384cd03ca254419281d314a608244fc8073006905e64f38b2b13ce2cec4f381a725be2fcc35385c112fe003431286970cca231c4228841160e2c5419284fb0a361124529820904c627e4567834702f225441ac9107271203c43d7880d0fca43842a385450cae17c41b1836103aa183a0bcc1791e0a3c42131c4490a3613ec33c91c706a203c429790fb101a1e24380879304c5069e4f381a7165518d62b880da834f069c4f38b3b160e4a5c529835127d1069e4f3958b13ce2cac4f38b3b0d4e1a4c2e08665118e2b3c583832509f6294c339820913f20d1c60b910701e2040c0ff863505a22c8428c844b0dfe42d41f785e50ae2069a60bcacf160e231c4a8871f16412fce4f3897f1669279e4bf85b3168216cc4bf89e716591c561cf871493cf1a9c2d985c112fe199446484cd13ce2c245f98b170a360c9452a8209146227ec4a985ef03a60d3ca754bf392fe16cc46484cd17e617024f3c97f0b6623244f3832514aa0d449c58b2298034a3c2bd49e78b6625fc59685b312fe279c6008b40982b17bcaaf4c138bda52ea600c6a70b6617044bf8665119213346008b170a360c9452a8209146227ec4a9837d0bde0fca600c8c9099a2fce26a9059089e2be41928a55041228c44fd81e512a601cc0e98035999200d404549e78b6625fc0b28b410d4e16cc2e0897f0cca23245688b0909f6279c4a9832514aa082488389fb01e217bc1a390b508962c8a4f3c5b312fe1c7c591454baa02152a2e0c97f0b822cd42dd89ae86fb0df41a4834f13cd2f660108019043d17062d985c113612f5ea37830c978f14145a6485390a62f525e2c98b147601cc5ba4bc3a8660c940af49bb89f614044dd4b8181464e7a5b9c5f30c2e18e25b4c6612a312c963b282f895cf1b0c92c4035876200d41f644798ce2150c8874035806a11e2538c00307cd1166a54880a845b0f3c22c822c940b2dfc626497f801a25fc5028a710c2e003431e913325dd29dea1382f894e348749774a6b84aa1162534c36b06da02d2532d4270f851bd600c86f494c70fac95d8f4a94bf04bc07182f890ab042442a4a0592fe0c8a4f6c6610b3612da4f0c1bf0621276e1c89106904f54b423b44e78db617f42738409104d275e36186bb0c75274e33084a3291925fe006877d8d2208fca40411b85b6046a207c40f097a131447540e981d22f1c26688f881d313049ee400d801a1df42de85b3167900363be85bd0d2e003449580e88cb320fc33083d50cb2526495d877881d31df42d985bd167a03a44bf823f0d221df42de8a570ce626161878313039215ac1b3417381ca05ca4bfd4110ef912361de81150919211e2f792bc90471aac41140e981d21df659b88470efa170c49589ae92bb147c33d8e930f2631342c3870c884b17c421248558202008a3becb370efa211a0d8c4490361213e26284bd11c51df62e189af109e21549f6823f0d221df418783131e3a07240f0812f06ea038c05982f90a6e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x70e32281c2853713cc14d425d89f6097215ec6730579030e12f80c286cb101c1b2409186b20242422c8452a4528ce2fa8a32997b0d2c4f14cb99276074c5424ac993e60d1c5644cb7863e2a1a659ccad098a32c642f834f110132be49d834f13c532b64fa834f129529e653c8349127532ae6cd8aca995327cc1a78948994f251c1a789f0994b25641a78a0099470e5432f85aa9943231427d88be993f404c64ec0430775326e22984510861326638785ef2af5325e64790c48ef319cc227916b0d9604043bc4c95a8562c3a649c691047e0c4c339812919234f34218497989e613fc4bc495192a213e45904b879b4e34a46f3802919152a6e1c383e68cfb2e1c45f464b9f2a192c33e82f901e2539c24c8a9a991f0ec41cf88551913150ca8c4c8789e211d423e8c8388a221523fbc99d069626520b1c1630fed2b461a28ad099034d2c52a4c79a5ae292a63ad3b514a525c64b8834f142d1ace359834327b530fe9508a5698332c2c87d8b18977f4fac5df4b87898e4e4a55dcc070b66303255ac39d17e50b9e14c82e687eb113c26a8c190d1e0f5436383f505f125be4b7831f122f245c4884981863e2a2a499c933160d215e42b8b87099623d24b7c00d156a16cc55d496592ca13ec281898092cb2e6c27f896e908330fcab9884080df25940374b9d86921d5a4c1c98312e213fc5ce498389f6140c4c14c6794aa0d344a94c6587b24ea262ec85505f1073e1b881e5039d316e1d8804108f931665db885298af483c910816704f202d2629d127152d314616e8065189b47941374c4985ba436a4e8c9d1196e32f46c44b5f96be2d3427b8b8e92db4ebc595496192c225b25e0c39b161105260a485191781311637d91cc988705942d9958a988316cc6814bc79612132c464496d978e25b261fd57312dd30ee9e48ab895a72b4c4a84c27801a309c2d993ca984f00345b38a88834f17f482c850d0752069c82e4c1baa024d52505ca0b124527ee4a9834f13f5044e08982f898331a3c1ea84d5089e0fd48634c17879e0f8a5f9c1ff13b52a4654284fd09f62a425dcc1cd039212ba4baca79068e278a4b4cbb912ea14044b44bb98a0614145aa493f927e0c7c5c2c85f0a0622fa49fc93b0a0629fa49ec93f153213fc49e49618a0614044b04b83863e24ea58fc2f904aa1ada41dcb1f10762e6253bc07314ed2d9e18f88c88c0b18144244b6193fa0d2c52b4aad976e2ab25a7cbe10a2e2f22569c34f13f12b3e33b86ce94ef03d40004a1d93fa0d1c56940f98a0603e24b2c5030a022592230c64f08c1282e1a78994927f140c49f49bb863e2ad24dcc1f10491268605382e292ff0aec13743a5874a5592439d4270219170e1a289a08ad303ac18841a3807a01040d1442f82ca16dc1dc4055875e10ba006c05501a20032217d0c508a2114c109419b89fa3df43804055801a066c108842f00aa16dc4398a5480ab00340cd821100aa295c217c42f0b6e066c006856906c62c222b4c42f0b6e066c0068569069608341b189fa8ad310bc2db8569033621cc2cb85c30d4e1aa45f245c3801a1b8c1cb85f5041a16dc1d58699137225fc2e1930d0a022d824dcc5eb0bd2282a4bfca1d0bd64c345dc4873801a0d8c0cd47a98a022be23adc50115f5170e22484bd0b8645642af92868b871994987456983360c8c006442f80aa4a6a1dcd555173a133447343238d2619bc371875b04021dda109c2130402008a0cdc05503360ee42b4419b801a17d400683230432081c4dc86912512081c33785630b0610bca1387a9233e471c0cd45bb85f21b1c02745698ad226ca2c0c65d0cc219bc06280e3025e02bc0e4897e8ad316dc4d8447989c612a21dcc5c30b762cf206ac563077211e202ac00d01aa085c02a80d502360c8a06ac00d01aa084400680550bf6035411792350db61d6c16e926721ca19bc2b286190452099c0928843061a071400981cd28fe4614087454b86b2432a06ac00d0bf615a402a9267246a1b6c07d82df0aca03547d183230e32152c25c86e3040e08644dc8397083240f443984f1233e184c00685fb00aa48d436d914f21ca16048e380f101c60c341ae916d0f1611a44d385bb161121ce2fd86db01f60b7c77e885ba7f615622c0cb410b7626da2b4c00d0bf6015491a86db01f60b7c06a8efd064619bc8c086910ac60e842c0856927f615643638a768ad3135c9bc4055801a0154068c3af0dc5015600680d1041a1a5c42d84e30ad2034400685fb040208bc00f8055002a1594439861d06da152c032826d113308a431e48738bf608bc00f82010ed6514c20080b30c3209f4a60408b8bf608bc00f801504021a4c045475b8cde1594a1f408b8cde15943ad405581a200341068699001a0344108885b001a17ec068822f0ed61a5c27180150116079402a88510e49015696c810f0d2e138c0f2895b28721c94aca86a713aa056c43983971376292c02a85f113bd015633287e50f1a0dbc02a80f5113126ee192916890e717ec2c183ed0cba525a42dc00d0cde17ec068822f002a08042b280da8b832bbc2f889f28ad3003406883638cde07563488563047e20fc42140d1801a03441b194af0ad20c8c10c81d486c70c8c00686e307421c9c34b800d01a20c8c2b2871909c6081c37186fb042e0864439876b03ca022c1b1885110b50d8e191800d042e) (ReplayFast.packedGroup 6 0x1aa41698b8e8e3f17ac2f3888d13d228545128a2d0e3e24ba4c3c987122124c6447893113d6285c517871f144d2aee35486ab15b500e6a05803892830e6c4a045b7957616dc2de8c0295db2fac5be8b7113252ba64298144958720742d44ac1958605146a74969a266330a4b0c27d19c50bb65f58ac505da2ed2420c8b519ea353a222cb7b176226446028445179d20464228b4e85872ec4560899117ce0b0c574462b8c562ec45608811132101be4b0806f108253644b441af835e21b467a8901116a23a416188ba85db264c1768aec98db1fe4749831f0d9e2b0a604cbeb16fa30242e28bb498232ab408f805d0da6202c3db878b0f9a2f741a38ae897df0ff48364bed8a5a0c64a198ce7191a37a47d28da897bf2f7c5fc4be389aa0e7c1e683e88bc715c42f14bd598b243da5cccbf117322f5462c86fe96c71edc8964b5396fa2d8c1b98b5297bf2e7c5b58bef199a2fd25eecb4f17ba44b44894bdd969e44b45ef8bef22ce2e9a555c3e104dd2a7e5628a9f15560dcc5574bdb87ee20745dbc06504dd183e1e790130c1e16aa5cec26f0b460fa25cdc51702692dc6354809e953324645d684c917e929063ee89208e571cac48e42a7955a29044c48beb132624845da86a9054d2906556811f12e1262608f86a7146a4924a6c880b17de557c4c44a35931a24645d68be3054f0d3c15349719322302c5f38c1117f20d3c33f87f48dd3257c9b694350fd61fa43db878b1d2625c437489bb16e22ea24ddc5e715311ba69b692850dd217ac2f38a3492e350d43f587b726da25c44bd8c070bde29024b8c78b12be1a9c3f787090c0e145425b865d0bb60fbc42e89711f2a4c6c4dd8910953344b42bc8a99175d2e464c98cdd16fa0d3c40b4b8d87362ec25b8d16517c125ee60690fd180d1ba6942881b0dd24594328857917b5206e40d8b9b29362e424b8c34f12e245944bd4ae187722472506c6bb0d721b941f084168e1b1c3468348f3923623cc87088e4928725bc3f3891d17ce250c5fc46e78dce50d457046e78fd61fc43db878b0dce2832570cae10632247239ece551b06383c6d4873d1c352d3e5f1916517592b963318a2b092a28dc63685b119e2244a51bcbe31232250c5fa4a0d8c6615f42348ba4941328342f585e90bce2822506ca0d146e17c45b84a0d8bda17bc5064abd95ba16c42de898d181e2af45f18b9d15c92ade55b8c08920f24142d8890690a7214c48485b1176e2d3a484c14917ca145c5e6485391ea16c442948f582922fda473c145026a23d448f88e721c224225acc911111d2b868fd831912252b7ea1a87ef0fd60c643db857d12292ace4c88bb117ce2ba448e871f17f12ab62f585ef18091c1e1e7838f285d09d65c682750e0e145c5e94773955a398c7178e711afa39d46f2951b019604fc82f8772955b0514a1985bd063e2ab455c490f9afe379c73293711d02121c09f88ee911354041c283e290ff16dc2de890f063e2aca43ec4c5099a2d6242eca41145e285c1b98a268cab21f442e887f1116222432a8892922317ac2f78910930f17ac2f7898717da2b7c5d2871f17b912ce83d84b28a4b080c4ed42b19cfe35ec7058e6f056239820cad1c7032a14924a1c51902690dce28c86fe835f06bc1b98942956f26245ef8ae1173a2ada2cdc67310e6336c2cd4c3d987a09644e84d25a0120be2691d4b703221492690c56b1a0d347e347856b2b0616aa684c5f30c85341e9348837004534168cf840c8dfb15ac37e4c8ba8663a02401cc8b02a6200c8ce8de68b03158c2c04cffa1c223da651cca30b9616a267ecde7027e35fa67dd4df080131cea198c7299ef24743158134945328a45214cf591ee240428f8920996b0c646788c6c98e714b474042b186020ac2637cd7b1ada102c65a4c6d98de31b42c38c7299e30c640a981431a7a162c69b42a38546410a676d1f51909338e00485dc9987321429880090ae23b52642c4390bb931be2c48c84801f36bc6c48d371b6e36b46618db3001e36c205dc0bb1e79097e12f825304b231da12fcc6f04be37d218ec31d06020bf46b1431d9a9a37fa18cc3190639338600f8019021902e664580b919c9012633480488c572f3c5f3851f1821058e0b18e831c6218ac73b4cdf9712046454f4cdd92422ff40e9899292fb140c27a897c855b26245708ab7055a2f7a1bcc1cd2a7e02cc1bc4cdb85f2010475e46b787aa1a3c25982f908ae1ada2cdc59b06250bb61a482ec999b16c42b087a697271b6c86481c120f91d6e3ad8b92929b2bc426288bc928f253457984f9128d00b601689488387070c7ca499d8cf613047ca467d8cfa13342658b048b87170c4ce4cbd997a2912664c7eb0fda1edc16a4cc78a2a4c4a2bbc7b70f1615dc3288466953b140c54e4cc1a2ca2c824a6c50509ee253265fd27514ad2b1e5d484bd17912a7627a894c9533194437448d5920e10f446a40f3a4c203ca54bc10501fe1dba394cc4b0e52011a40dca99153a2a843ac8a9682db206c0b688e693e327c41a38ac6818f04cc88494f3014606f4063454b8ce6152a4f6cb8310bd1f4691e8b2a8f9f19ac3e7470d8cba27b2050c4c70141006e1ac801a8d0f19ec34346458d021c320ecc5e703b111be1c3846e874b159c1d2411f8cca047a249c6ab09250b5633382d4830b1aac0c244078d4e1f42140c4f30501)) (q (ReplayFast.packedGroup 6 0x212466d811300ca09b42178898822711b4104821102d60dc41be82a3055a004442483b90a2a083c0f286e9039e044c2d180cd10d2021467845a3841e08442d143b9823e1a1c50985ef0cfa01dc45a93b91241073e374846d0412084410782ad19b62124151811f014602141b8801118560df40f282f9105a33c40e78a131ab614542f7856112be1f34674880b0b660ee2374c46d0412084410782ad19b6212400882a302d612e4271842f0d0e14542d1c2f90b460432343c8cd184e2b9a2d1c5a327b231322d1c2dd0f0e08a41e8843b07ce0fec800442f885e073c41682f8885f0dc40088c2b06fa14544af86550bde4c6c4a7880b0773185449042ad854608241be837102d60844236820f03ca30a4153806504da000c66d89e9077232e45098c4315321f7417c867f021a039444c8077023e073c28a82ad0bde3dba1dcc37102d60794236820904220a8c61481ff041e0a9c1368cdb00ca18f417c810d01ca08a467081e518520dc4698863d07c2138c4f486e50ce6073c24a88311a12174c5068c271a6e28ba153ccdb1a550a8e0b5820903fe4bbc9ec827c82d7083c108820903fe11b449e91c71a9a1d1c078810d015e02c40b5935b1e462b6c073833d06ba0a8c21a8d710c460a9c1dc85a315c2356c343842f2aa11a1e0f288cf0c1253643e88dec8b4707943438163184e24721dcc4b909c60f7c1f084b70cba4eec6588d68854f07946b682a70b46059454c87dd0e561824a6c87d10e6237b20b2c4cb02ca562c26683b929b22e822d1c1e519fa058c6028b42854f079425c83df054e309c2d187d116862b14aa645a38e622d0a153c4b70cea079415394350dd21fac3db8d5f10761f445698c311f290a8e49e820f08da471c0868d4d02d60cf41ae820915b63c8c0788747042207fc0f2867304a21614690856b09c603344398d6d0b46000c34382a30fa2232c2de94f711d233fc48542a39b2236d46a082a31b7d1a1e6f38ce50d0e369a2d1c26f0b460faa6b6c0cd09c60794060800319fa301466fcaaf145e2b160e98b30955f36d46a0830119be2b1455790e1154d30160f294010b7a1f446da8d4106022a1a49ec211127a21246028ca3945a328c48c85b11239328e2de8916980b11b449e801106e230146b686b71945351e43982f8980b11b466d493d84120df41b8821108da047c10781ff03ca351c1368003127a301466d8c2913d230ac65c8a13085e35de556807715321f749fb872a99730c7465c8dcc98532eec64a84cb1aed30161b881e50972138c1ef8c291aee27a46158d3105f20b446bc87d1279627ac6024d7986fa25bc03b881f0fce4c6c40586150a2a12dc33a86cf0c4e2d0a4b7c5bd12dd35de1be87492af61c3c5dd8bc9192a17bc2818d1f81ea070a614c4b90dca0df41b881e528d247dc614493d800608241be8371042211b468f8cdb0d6e033418e893d1aeb2a2c5468d6fa9ce2a1a68fc00308da19cc68f84e29a8f0dc4108820903ca11b46b78d6d1ae2351c18c8bc91a5535c60578adb189935be66d80c09adb083c0ff846d09c619cc6904d69854e233c374895f0c2135861698ba88dd317943744d5f9abe43f44b289fb19f10a9e153881e9abf17bc2f389fc9ab7059448c4d598ac22462614cc2918ab32ec5174c298e1e2eec4af8c5494f7199c3e88c288843079435386ab29ee2c742108a7a9aaf2c740d88b0e95d72c646ab86a70d562baa6abc1b116153546a7981730a5a073a651c0cd144d325e2de94009857079435394f7185531063e687e510161e349248b4e95cf1c2446741c385a6070a236c1ff041e11b4383c543192d11b610781ff194611b4801870704da0be442a8543073e2b9c23a4be39c26387c1418cd897931c3c6208bba8e0f0be433988550a860e7c5f1870707d111b6651820f03fe19cc26f84d508da471c2a18101179209b431e8bf18872185ca174bc988da35448e3494f919e253c40441618fa231645e48be102c22fc2433c1e50fa2219c6654d5398b22f245f08ab91de62fc2236c2f909aa137c0ff846d1aa201941ef80031aad354626a8d509947083c0ff867319460be408088550a860e7c23a86bb1d7210e41f18663079a0f3c34a4ca3841e07fc33984df09aa1b7417c810108da11cc2388d5307be000c36488550872198c65186949aaf53cc0b9852d039e19cc42a8571158650ba6a9c4d505f23546239846d09be07fc33988550e0e0f9a343c17b10bd196e48e890b11ee248432d8687099d35368e3882d21c5351e2d6812c9a7f04fc6e3413b80c204fc09d4c7b8a0a3b4a45bc8b3116222bca6c88b698ab539ca00415982b2358c0a18c7a82b3051c0ac8c549a7b44cc1374d3998f6054c6e64d3795fa334c6cc8cd09a6b372409f8d5e9a63358409f8dca9a5f27a45748d65027e373a695cd2b02a604fc62a4d2b9a76050c6304d2794c6217a674c66719d133c68ad885e9987007c08682f89093244c9e488ae8e770e8c39d8848971f230c28c88c48c2717cc30985da97070c744514b718d1214b409a8ae906312b6e05780a305c51d1ea348747067928be5c18956945b0dc40f280111ba253dc46587d129b22322513c52d28663942512c1451a9e2a2a4f5cdbb0c5e372a4f4cd67027e37422e2c90111d2244c2e288d8925f4c6424c4445947e111448e42ad855a2e9a325c64b29ce) (q (ReplayFast.packedGroup 6 0x50e45b940110922d9ca6c88ce823b08441b8846d023a073c0f0814287bb28bc2818b0c83c30844222800f0a7211b40f081590dca09b4001893f1042044c1ee941309cd07862788211088a003c23686730a9a20848118a0d03c11536236893e8287084408e844508da073c1be837102860564001941306e20c742db8a8c828711b40078371023a08440e7854d023e0df425c81430b6e000c1ef892d0f9a202c2a885e50c0e16a42d69249179626340d88bac8b5b2f3c5d881b1132115465e98bb50362264a222c5ad0261050e1be8211023a11b400781ff039e0dc42a684b90b6e047c33982a703a24a9c1958d250aa2153c13e8eb5189a408c2b58143088917969ff8cc4828724b417693ff198a181c44e9125029e050c6708cee8b6f0c7c6b794008a9b084429c8673141214248118cdb03c21b941368003141a044c1ee84e714422ab42f5885689cf394c70e8dff1c96095c71f41e1854e15440ac41cf86fa1d24abd870f177617bca09816b0d5a140ca158d5682d7539c575411d88da084408f837d06e2003c33984d719b61adc61481590dca01940b581cf09e201bc089902312660f7425785150a9a27a455e811c839f0dc426b81590dca1adc08f837d0ce605ac1b884d702b22b743e6880b03c212bc0e783dd02263b820f0c5150a5618540f089e9058716dc3f341cf89ae12bc76183d1081a1ae4361855282d7135c0ac86e506fa1794504850903d6408c1ee84af0a2a15344f48d310c5a0476a0082c2822717dc0f5400f88da19cc1048211041e044c9bf811d196205ac8e38d4d0e8e03c4416935b067a0cfc1ae81cf0dd2003c80190e90dae12e433a90df09e20f5ea1983d71ede233a1ebc5ef0fa224145ea8914801f0844104937f238e0d740588ce10ce6083c27383d903fe0f5c79180af15b6188c6b8895f001d1ba6333866911c50ab60f286a70c9a53dc48a891f0e621ba2007d37f01e2073c488867309ce32c40f29433001e19d425882ad0fa22212258c1e529ee23ac48a88f9121a247c61784bb2289003e33984e70d462aac00741cf839e224a0b5c2f9041e11b408e811326fe084410481ff0ce6139c25883710022058451688b70fba05ac0088371185632c43e6880b03ca14b4a198dcf0fc653da3eec9110ca9139e34484218ad621ca0b5c83b130616c44b2416183ca29ea08ec16b02264dfc1078211041207fc23686730842471c6a68747086a03c4670882d01624d6c19e833f07b20d74138811d0dae17cc86f84f121d219d480184b90dae4dfc0f2851324624c8c9d482c904da181c1cb813502c2139c5698c5917524c345f044e789ca329451182890e7e1ee442e857a89cb2dfc0a484690ac230020b0c4e7144617bc0b08d5309ca2f82273c4e70d9d04761ae937f238e338405883d91e4603c40f28adb20621f743518eb90cba19d435c840d07de257c08e8831110e1f445698161110a37a46e08deb0c52301a443c1e5110e53dc445896b0b622d12445cbcd09862fda443c7ed055b199c7b782ad0ac20522418ccfd15d23794143c13f1af904760f2811d0fa20a1c0b081471a85047608e85ef0bce285c25f8a1e8fbb02c48188d7115b60d748e38f230ce62aac25c937f19c20f6407881e512be003c32e86750fba1f445698287110a301c601873112d50a1e3e8895f03ca179420683ef02c22e646e08d4319962f5414389e48fbb0474418895f03ca217415694f70dd22ba439887dd1b6d2176333864d0ca215843e684991016206e40d8bae823b17942f785e7081a0fbc42e400f92be20b4078937f03ca1a844398a0d0abe1764504800f0fa22b4c4428bc5023a262a442caa318b230b47b7400f9412003c418cca50fdb1f4ca6c89fa801f079415694f7001e1ba457487310fbb46f460646e9986233a2156c6670d4e33a43e68ae910163dbc3f186810559108617c816b02264dfc10481ff08da1084258d0e90dae17cc32e91bf04fa177430c8d510f0e3422210d37f29e60dc4108820903fe079425886a301823ae432e80030d72258405780b30a6a257c5128d2f06fa55ec3878d03084217bc2b085b119d112c61b8937f29e6079425c84b10a5a34ba258c37d2af61c3c2f7895f05450ab633f8aa485471d243878d030842158467485b115d505ae089820f08da1a24339856b1a8d044e1078211041207fc2368673023e044c8e38d4d0e8e0434791882d26b6039c19e835d02d632c415182ad0972033450984b10cea19f448989211216168e2f787f512010ab61ae8687171e233a151c1e51a42138c06694331a4d073e442888b21c2221a0b5c11308da083c8e3882d067a0d740b582090be60cfc6a6935b01461d1c108811f03fe079433981cf086a0a8c060826d055a284c31e8d090c0e175c35d879b12be19f454c87dd0f0a44f4353880b0f9a10be1a78956855b079408680e701e233f41568c2719bd0ab60f280c1095e12c41ee86750c7a342430385d700b60ab2151c20f021a039c10482110972138c151826d07be18f468484b70c0e283433a82ad855a2ce459d83b9984e1fba156c95b023e0ab43588ca513f6329c3678561101620343db87ed0af64b341cd8b0c855b0ab45a3878512490ab661387ef142233e2151c1e5063208446138b471bee04d20e7cd210c2e138c060826d0c79044e0b5821108da083c10482a3055a) (ReplayFast.packedGroup 6 0x138c0018267173900be00c801f004201440078571005e06de2ed85e30d8617e413e80a5015e021c44340699a22345c6278d0f1a2a564468e404d946215c4555941d09c500be2b88051081a49dc9bf8889001e01442b8840d24ee3f1c9bf8385042228c400f84b9026208242968b4915ba0dc40bb8033084603c4298802f15d239047268e3b1cae335c2c3862708162dda017c52d1cb2390c7278e3d19b239546b3804d085601a405f802f10ba05140db86f70c161eca298ca090e1e325468181e90ac20b3429885b1143914c616687a713e1108e2118412881b0e141f182090972003c1c2821100a2103451883ef07ce00cc9c28a09023e2d2456e8371086e2eec5ef8a9f16a614c416186830dbe287429785b104c51b7e62087f517cd14c666c8e4f081638f221bca0915ba309c21b44918f161c3c64a849122ca2bca21bd36d286a3e543f5852f159212444f8440d870a28c42b892bf09c6305a028c00f17e6003c02880c700420e3c20682090c2510360288021223e003c36f838f018e10dc1e78531081a09bc35c83df1d711b7e0288673079a0f3c34a907a818f0e2c5f94051801e014406386de8ddf0e74abe46df956a1a76847868f97e615c4135c26b17dd172e6b18a27071304fc6e640c7801e01441fe8bf280a30144063838921d2197410481ff0c2511963878c951a0607a42248561180211921c4c0c7042201440078a310b9601141dd900100420e1c1c482090d1e0d7c1f08eb90d7212b2347c6730d121c0a2e5c2f903fe083c07e843901ba197c35086b90412162e53885ab095b10340598960885302940538622818f082400780c700a207fc5f9841f8ae2184a06ec39517e5031e00780dd1462014430383eb00c600cc1f183970422000c08f8a0920020eec1c380c7019a4c9425686ef0851031e5048371018e107c7238e4b1ca63fcc66a441f9792107a063c00f14620dc437780c7063a2a444ba8d74893b0aec17144298cea19f449694770e56290454c8cc529b214ba20fc70f177615f4751943481bb003c5f9820901b90f0663f81531ba10376028800f1462138c22a80dd07c215c41ca40dd80a2037401083e70712184a06ec051001e03742b88a3109c650741f0835f86be0b144bf435f8c46268462640dd8032007c0078673146220dc271407989ce2332028c209001e2fcc1c28a310ce60be410880f1232601441f18019018e0e1425c84e30d121a7406e807883d30d7c58e40dd8b964ea203cc43306e2188c05280af058a07a429a80791a5e50cc6a788b680f32d2456e8a0906e21c3c64a8d03144a15842d88ccd13e233a2028c6730ba6003c5f9919305f203c4108838514621d5c1f1868f08fe19d401085d7070a0dec12884b9092a127420f861b049e09441f38065006609b431283ef06e22d2411481a500f22f246138a9f1a9e0144026842907821dd47b987c90b8e162c6f88dfd01ba37ba03cc3710dbe390c71e8e4f19b22f8c03c46df9932227220fc4b90bae006400f84330c0e28243118531014a02bc14f82c5010e07a40ba8add1692107c5e482c30772304440f441f8dbe0dc4696884b0e7a3ed444e841f17c6387c7af8dd0913b1c3c5dd8c9508da123c4f84757870a1d5a44cca1d0a5e16f4466488b8e1e325c5dd488783d251d21afca8106be2b2a3fdd22f0ff60cea442c6a726f5217648488f48fcf1a9c3548b968e631cc47ca47dd8d522ca2148d1652ada0a445ab464b8c9617b42f78a028eaf1a2c8ca46b7a2821a6a34cc5e70bda2bea325ca150be22d32315c7490a063252314c97d172a13e44b9402d953a00b22e4cbab176111b66818bc90ac22b7467443dd823e1fe474987e50f721a6487e8b2d098e206a1a7c6a70d56307c4a28ad900e627ba0a0d4e7281e33e208ec0731325003e236800f0fbe04748e387470412083c4168d4d067a0cfc058935b06ba06fc13886b702822e1465888cd0fbe08448e380f10412155408f84b909ae0d3c48888cb0c96539c3148914869f223ca73888c828308243ef91c704e206fc1ae8f230422047c07887570b92044c2aa839707c212e426b8319026a33dc5148aad02820f74315414194523294593834f028118ae3148bb5261a2faa314c6a70bca18a474f45c98aaa1f7c08f87e3141212e426b862b27fe1f745698caf164e329c654839b23ba1e2474987931e061724514834f12ed1f7625c87e30d4e4fd43ee85e51882000c1ef92d48fc72bb452147dda7ea04d45148aed0d4e179474f862906311ade10791c719c2043410886db03ae17cc35b8b73200231923abd1c7037e08247918555127e12e410882090eae044c1f083190b6e1f4c2de8ad28eaf12e410882090b6e1f4c5698ca709b232a2398c6a719f2358208ec00f0fbe082408e42a7992e212208ec211054e0df4236811f023a24b445d8891122622d4490886d0bde1d5c480411d88da0a9c008800f023a1b6c2f98b731a12499c30386190d6e09b425484b90a9f0ee446742a7842211b4007811d0e62111436d83710ce60aa42f98b731a12499c13686190952153c1538bc906311cc6236800f023a1ade26b820f0db619cc6618d09046e0eec0f0c26d07d90476007846d042204740f0862d8a9a24fc474850310d915361be88cd2826139e46594e71091078600884d719b61adc0a1c143039f247448c95251225)))) (q (q (ReplayFast.packedGroup 6 0xe14026801100f2031a0cac087014605d203cc89900f20a9c474850111b1058ea0980dd86e2058c00880dd1199058e1b88cfd02c60e246b1416397761c3c2de898082ab2b7450e875b18d903761538e52818f31fc7248e431c9e0d9466c404d86e20c644458d2a805f19cc0ff820f1a41004e007867317e615c4009804d0be6176c8c980c7005e4b7434a40cb91c21bfc47d402f805e07fc0078a7317e6471c3a382090ae2004c8f5804d0be6176c10780fd190a0ffc06384350ce614cc1c2838b01e208441bb84af09724f1462b80870df20d747c8819f13ae09b406581551236037449085b31229055665a8b408197032c9dd80dd96920a1ca1a87eb0fd21edc3c58e9301ba118c8b2865111a2089447e40dd8c96238c87e881a819732d418c8c27146d031e1c580c6809b003c0178bf30412004c8f5820f042207fc8e38a73009a032c06e843502aa502499f80871112178c37c819082ab14b48f585710e8e0cf404b818b1062033475c888904d1037600780cb17e6004c1e785a900060faa065c04d005e003c1048bf3002647ac2b891c70e8e03c4107821103fe29cc33982510972138c06e843502c65024043907f04de2aac1ef80cb037e540a065d1eb267e54fca04907f06ba06441f780cb036a065414281551c6e18bc73e428597a22ecc5fd8eff17d106567428e5b032a055446b41b5828a21745749433036a2cec6668afe836b2d545508b8b023231ba0d4c13f1b0d06462b885e30bb63e44a7040cb8322464c33a8f03101606d40aa80cb1b0a06a46f541b58f16306459741959b0604fc6f44191828a2174a6c8c5881971b3c40587b7085638dc7428e6b1c2239f406588dc82c700bc0ff800f17e615c400991eb14e6013427180dd086a471c3a382110ce60cf40c5809702c60f7c5b8907a82c714b453984e317e608440b1806518ae0ffc21d41638ce60f9c5b89012812f14b4a198d4f1152229c45988b1114a22bc04b88ac81bb0f3c93b404d805e471c007874717e6013406e933f24160f3425740dd809a19cc017800f17e608242b884550cc619d41bb8a730422047c00991eb169207fc0da84351412471c3a3833d0676063c13c80dd14260f341f5867d095e09b454c872b148214543048ccf110a0a146fc8e3881bb0c741e684af1db60b8c0b18a8a809b19cc017800f17e608242b884550cc619d4539801323d62d240ff81b5086a0ddc1088a09238e03c425c958303220d74a04907f009a0fbc06e82c3181250d43f587b712f626ec61d40dd832a03741588c2717be0dcc59342b1884617242de955281bb0ee406e4191805e19cc0078bf3041215c4ac18a7306ee115436e801323d607fc0da8435042228248e3874701e2094419e833b0322062c13c86c90ba201341ca82c923fa0e5c15882c30632233a158d58309722d2423f839306320a1c37382b12802182446a4393ab06198c24a894310fe2b921bbc45526010ce66608b06832b065419c87090dfe2c9a19ccb8f1bee0c7ca28419596162c349428b0881bb2c9c586837317bd004e007802f17e608242b891c70e8e03c4107821114e619cc303801326fe037430b85f30c361b5c9db900321d243746288d23032a466c32f86751d9a06441ae833f0bae0e4c19c83e106ed0ce625c8b49072a0ef41ef8339026a204c4754339a8660ce41e5cb5b16da145c5b2439389722d241c9839707c20f2c09a86d510161e2c23488be87972d2462c878109c90e4e25c8395077a0f7c1c981350daa20343cb88bf296a23021c9cb4910ba50cc5bf8339036e45948b18b56836f1ccc3c440dd80264dfc007802f17e608242b891c70e8e03c410881ff14e619cc1c9843508520d7c028833d0676315c0db815b031e062c2eb83cb22fa03741f084850a5a2b04298852d15d214f45994485890a14b424e8d4f23cd12762968ae9286614f45bf84bf162512162968831170503765a4937f0a5a014430383e301ba12e4223848515821274298cd4f157e2aa45508ab91526025c558449d90ba50cc6a9912d0f7a1e442318b0e890b14b42428d4f093a118c3c48e930f3a1b342748681162112766298a94890b2dfc242842b828a21748968c588727004c0078bf30ae219cc34483cf202629c42d543778a5a233c58e8b2917362cca0d2ca1b13ed004e017800f17e6004c30b85f30c3631441148167067e175c377802f0412003c00991c70c2e186c628822902ce0cfc2eb935b0c32315c1ae81bf0c0e2fcc2b8874701fa03c4107821114e619cc5a48087033e1aec0d281e107060e1c5dc8bf083c3078468441a58972138c1e68455283a12dc1cb83e10cea069458684690f123a4c3678b46850f0c642e241a5984e0ee418c8adf109217bc4494013801e00bc8e387470ce61b740db80510412502424e835d0ce61b741e98bf30ae2471c078820f042207fc53981770b0a187c31083cf1a0e138c06683e30c1e0e142cf8b490a5a004c1bb81a5121e0e4c32d8275050e2aba1c9c52d0ee506de19e833b032217343644051a0620b1c952402f801e2fcc028800f005e4f1400c801f004247ac2f98c850412021c13e9471015e275c443402f80a247ac01740c7a4ee0e4a017c02f071e003c02880c7036d108e5d18ba90c122e920dbc019003e00840db440d8b12161c6fd440b814a31321c9c38514620e4c2d492bf0b4a) (ReplayFast.packedGroup 6 0xc05a856b00ca0644372858506e2094425c83df0b52181c2eb80bf02aa0a1e46f854c82ab282456e8287023e055441085e50aa105569b48154850f1d2464a81e90022504c0d841b5801e1b1c02682f701b208441ab835906a2501c0b5c6c70d7a0d0c05281472a2e04cc06e81bd0aad051e1b880c70c59037636386bd070204cc0de8558814b504c0b5404d81ba003c108835106ae0d64363819501b206d405286e5035207941b88003053e4244026828702ae051c69d404d83ca013214fc1e519760a7c5178cf0814b003c1a88359042203740da81e5014a0304143cca31091029600783570d8e03740ca80d906a20dc410881b506860d640ef81e5050a02942af8225050d0a7e5178ae2850f0dc4615811f12be0a1c67483dd157a1caa143c37118564f2c55b42859a72050a052d469001e0d641a1835106ae1b1410880dd0d8e065406c81df06e230ac0f2820f03fe047c4b080a5010a32ec4af82250f9a202c4aa4225930e1c7c49841df8e1e3264315846c836b003c10886c701ba065406c8141801e0d441ac8357035212e41a18143036a4f2c4b78140836b2acc176881f0e3e26220a0c95f27960504a738987126106a6614801081bb0654007821106a20d5c1ac86c70ce606d423e81ff041e34840ef86e503ca033406e813110a206a20efc1b507d906060c0885e82d71d243878c990c562eec0b58010836b003c0ca86c70ce607fc107804f1a42138a0d4c9ed12ad065617b800e832351cc1714175a326008a0b1c55f19d104ee48885e71119041ea348c5481b3326c23d40bf97c61cd205ac56b0ea644c42f0404d99722e0a009c37103ca53cc2e5400f8ce6003c009850b05520132030d07b1daa4e9a028c1950825013605f8673001e2fcc00987df009a02d434a9013232641ec8e3940d01e2083c108820914e609a402883e30972058c1f184b9067a063c0ad874701e2036469889e916de01846698d3e81b303645b780610586309c17f93f5164e2a9c28f822481b304ec06c8afc80a350240288087032102d605f8211001e29cc009804d238e1d1ca068bf30ce6115426b83cd096612bc167867526b6438c0ad85150fbe09a41f580650ff602d413c833b0bc60d741f78143020e059c1618c2705621854405879f09d9059e67e814702ae3512083c1070586309c36793f5101613ac5934163918e22fc46588bd199a2322083c1a91bd9031e43b8874817f004c3ef800f05f2013405f8bf30d2a041c108811f01e20824339901323261a7456e8a0902c6031c9fa881f00f220043ff87910f762ce40b38845283216c487e4167968644b45a740bf801e02fc5f9416397764db40b340bf88fe003c17c810701fa03c4107821104120dc402680130a1619cc22a85710cc619d426b83cd04d2059c0da83e3070a0fac0b1806503be12bc28a85290a5605d405a829f050a02fc724428582ce0b0c143887f050a245a143ca09023e4fd440f80791edd0a1643f84cb175502fe7278cd91ace367c05f841b0ff9077ea348d25033d06d65048add023e38fc72982c3184e4fd440f8079188233142c38c0a82cf2eec5e48c950022132c0da416385ce021c019840a81b30c7c53e40c7a8264cf421b404d801e004c02691c7281a29cc9fe802f01e2083c1048bf30a16031c0b191eb27ea0f3c2d481df0006099c19e833b02b6059c0c783eb07ce036425c83850dda10ec28a8b27044b4fbc27487a10f1a118c5864163805e004c9fe800f009a08248e3940d17e6031c107850b02c609a411283cf03bd089630f94f3067a059c0c7881d0a6e019406c8d2b04ce21020b1c61f29e650341ae8b27067a059c0c7881d0a6e019406c826702c6353c09a88b482c751645a340c7801e01345f98013238e083c108820914e64ff40178163018e47ac1e7940d0b52000c11284b907d50896504936929e603c428581df1a560f9c15383970449031e0b1804d041e0844007820917e6471c00993fd005e19cc063838d2105031ea79861f0c4218dc2c2850b04d2077c19e80c702ce019440e4269873a17dc0bbc3fd2af9031e0bb833d067634ac0c785d7054e031a0efd40927a2021c9484163809a0d7400791c7067a062c539801327fa00bca09936917e653cc078821104120f3c0b185a923d6000c50483e7072e077c15382258d361fac3db857d16be238c48a925111e1077e18c82252801058e026800f06ba0cf40b3833b00262fcc1e791c70316063c53993fd005e504c9b482110412187c40e85d70b9a14dc0328ec507ce28241cb8163054e071e34d87eb294621220b1d1c729e60c6409a94010b7a2c8493282aa809b003c0268bf280f30d1c56a404d879e15b41bd800f05f2041c0178209042211140ff801327fa161428585390ce60944026800304da16ac2d4865f0cea181c30f86210c6e09f45f78033033e2f6c0e381630066047c07883710972077c1348079108109a61b88d3113d2055469a841d07861dd47b987c90f06171cace89eb027e35520aaca0902aa08962de8cb683bf2eec3878c97036b1a6c24887ea809b0fac0078209002601340ee81df158620741f38ea5070a178a026c01327fa00bc00782f9020e12e41088209088a19cc0268ea5036a3f1c2f141b595360fda03cc01106e20a9c5f187ef112501362b683710b0a05dc13785a922660aec1f38bef2406)) (q (ReplayFast.packedGroup 6 0x10e406d85970d361fac3c583390f6e15e42be90fd0ca20e5c0e084f1036a0ff480241c18f1607020d6c1ad0a5e2aec7ca8679166906b60d686490c8e19e41318ce8835b1a6c67c87eb0f6e06b20dac7a9264106b650e852f225a098a06ec00f0ce60374348823f25ea0c3c66d81c90ad60d44421938d1e3a0dd47a8881d03ed03760ca800f001a06b48e380f1005a0374323867913f606d206ec69b01ba1cc20dac6650c221f947ca878d0cf22f9448d8baf0682263a0d6c00f06fa00b40068665036a1fac8c6869b0c8e1f943c681ac83bf15842c941c795a61f4c89689fa8383118c58441b58f6e1f343268579157506be87e8b0882f305e459641ad96462c24464834112a506a61a88855032f17dc39d413b82762d620cac1950bd617bc59b419593fa179c4fc419195ae0d244ac4181ab022cca0b5c6670b4622420b2cb750be228ea0b0c6a70d522faa05fc6db09ba141c05f4155885e27fa0a9c2910c95053e19f92b50569051e4668ac512ad050e43684ff1215050662c8a1b0bda281a093d58b0671041e3548ce881bb1fac3e98ad316c627ea04bca99146a28f2044d46921c6072419e4079967e2bf41cd927c80d3020c1ce800680c70e7c42a403f8c9e118c3f34031955a28fc2f38a38805301e44ff401380620f9a007c013001e0d441b8835706b21b1c35e86c50686018c0ca8029072e084401f8f1b073a0ea485d82dd0f3610cc3c3843104da01a43ef937d200643a40f2895f097219d40448161009a0f5c32a404d809a313c0a98d0081131d2464a8011193203d42324069a17610cc2e9860707520d441b8835706b21b1c1a181df00d22e4c25c84d701ba031c2a781ae80d30ea40ef84790752257c0f2811f15ba049c22b8ceb2a4e212432a86750bde3314467404d829e052c630403f807e00a4800800f0052004c1a8835703fe10c4021c771083d00fe03180132692003c3638195218e1b141ac804d008607940148357007e0d441b88c9b08ee12e404b94330d0d010e014839700c6003c1ab835906a20d0c108804280bf19cc3bb402980c6004c007835706b20d4436386bd00be00a49be86bd0d8a01bc85d405f9e363de49e7402980d2004c108819500c6003c1ab835906a21b1c35e86c50686017c0148089172648d2044c37103be07940448c27119a079404bc10700e902267298d1b19b237440a881808053003c1ac835106ae0d0c03181950026084403486c50d7a017c128802924ce135c037d3a900635404aed8021071e184a014c2ef00520f7c9d4402989c611fc1b881df03ca01bc25c8029184e00c202fd2f7011100c63c281e506e200c469588cc80630dc461581e5023e51a465d8ab7161a0e6c4b3402983ca0dc471e8d1b1ba231fc1e080310052017c3438d9f0dd606b4848870b28c2359a037ccd11a26371c0a5818080d3065400786c701b1010e64c804280c7003c35e8b730025013691a84dd1725004e04b8063001e1af43638359009a004c03787df06ae0d44362834304220bdc0ff820f03be06440a090010aa601a4a8b814680d31af436380bf0852154c0e0834303be0dc42ca8197065641f40b88ee523ca01a40a1815102a905063b884390959025e02683b10026003c17b81ff1911018e0098063001e1af43638359009a01bc3ef835706a219cc10882f703fe083c690816a80df01941f080be80c701340ff8c8e80270134007835706a21af436280131e021a8475c865d07c2018a009c06f0026003c1a8837106ae0d641a182110352065404b81431856079405a81550dca34e205ac11f142605946bb4097842201bc009814080df003c1a1835106b20d5c026839700260ea41d78a09008607941b886c7032a01bc03a800f06b20d444248013194501be8638133193602bc56d847723ca2aaa021cbc91776004457a870f19920c7ca1a84cd1509004e007804d072e01bc04b835903ca0d441b88673002607fc1078d2109c6033468c8dcd0296289a009c56b06a20d643398043066220e427180cd0025025e1ab835906a20d0c3a48c950c562eec008932501ea11a43c7878d04221eec3878c99192e0b52037c00f06ae01341d783a914120fd41ac81e5072e0d4436386c5068619cc2b582f7016a326c23b866309720f8433a806f012e33ac42481b5264e1cdc2de81c6836b139c32d4097826602c48cf406f89722eec0088af50b6d0136026800f0d7a3ae426f84b90d4219741ac87df06ae0794780869f0d8a08441a883710d8e0d0c03186e5082e28244ad82f703fe000c4b080af026601bc04b807580ea052c09f8cee80eb340409c8d3a80df0a8c008406386be17747528d3c809b018c026800f0d8a08441a8837106ae0d6436386bd06860bdc06c81df00ea1b9403281eb14120d3c03780bf023e1ffc3dd81df0972135c0a185b716724fcc2d64075801e0d0c1a8835906ae084403186c705ee03640ef804d06e2064403a8147282604cc0de828480eb003c35e86c706a20d641ab8211009a018c17b80d90686077c0c88d7107d2154c1e684a7093e01d4218419189ae051c6b88132817f07043a240a589ae3fd2031c04d001e1b14108835106e20d5c1ac86c7068619cc17b80d9036a1b9403181eb03fe348405280bf050e504c0aacd19027228bc6b194691b1502fe007834306a20d641ab86730d8a018c0ff8d21014a) (q (ReplayFast.packedGroup 6 0x4c007820906fa2b74108802b007603c43c2882104e6083c0ff804305ee338405c8cdb02ca000c1314273823e1ffc3dd8b3904e62de4896828284c717cc189830d0cba3bbc0daccfb0c25065e0dd8170807700ac007820905f2098c35e92e08057004c0078209042219cc0158109020210e40da868d0f0a00ec07881ff017f1c1c0cb402b801e0824108801305f21b1435e86c703fe083c97080d90a8602fc1cf9519264e0a44aa590bb1a12186413382dd0802184c32e907100550a461cb878515ba0df4148855f16720a7e3339020852325840598d04850f08e411d896085072e345bd427390021ffc3c887bb0af619442b084671759098e7ed801304c501e608f80791685098e13188cc84df2c6c8b18b0c83c307845a1426b823e20840aa891d1122236448c88e9122621b41cd85b100e6308c93e426393fe255c57e8a771619065e0f2932702aa065a0fcc5b1167d065e0cb89fe80f32ce403c8b0c83c32ce4a098b3f15fa3334586419792ae2bf40a3881682cf17c42f58b7a802708240094153874e2152027d01323ad004e108804f00261df400741279e3a0c3a019c95b1f29004e0ff80130066471c0d4804f0066471c1a8820f03fe003c339812701b601bc21c826703f1049e34b804f002600cc0eb91c706a2003c00684e3019a31cc401800301d20db41b4950319f900ce009804f001e00cc82c80c380de099c3478ea5047619cc10781ff01b6198401382f703dd00ce009804f006628c40d340338026013c007800d0d2e19cc01382f7046e138c066868f19b6079429681671915009e10781ff05f21d9485d82dd04ce037411481250a4e0c3419b80ee8027083c0ff804f001e009c03780331462150c0098351238e030c95b40e997ae0cf2061c1ff10aa15c42f9867300c6030c13780e924b211d2074c57107be0e542eb863c818709b406186bb08e20782061c5f3078a0f9ca8085da8027003c0198a3106fa07fc1078543004e01bc02785f3001a004c91a826f017e018c56e80c308ea275c30380e9177e0a1c2f785ed10fa220a061c37d09724bf407440bf8a8616ec1f081928027013c019800f004e01bc10781ff0be60b741369133017e04046428063002502fe51880bf06fa150c00682f9032612e485d860701d100ce007802700de00cc8e380f10b2e013c2f9800d0d2e02f491a84e3019a1a6c3f587b70f1614b45a481531d02217487e8126817b07fc2f9867304da02f464e90010ee215c467085db28fa186423c40bd84da17cc1f684e30db6152c93393a919c2576a037c20f03fe19cc34980db062615c442c4033809e07fc1078043004e003c0068697017217cc3128251246a059403780cd006602f49ec9130817309b42f983ed00df138c36d806f24cd009e10781ff009e17cc007800d0c4a19cc1338003017228c42a18fdb032e0d4411a8c5d03ca15c48c58663060e0c2c18c852d2866339c71a8de91caa323401382a50185065e0ff820f0172150c007800d009e19cc0cb80db0ae2135442a8192832f3a945188fdb0006099c10781ff0be648d45928a3103ca150c128867302020f248f4817317d902e60018267001e083c0ff804f0be6003434b867305de065c1a891c70172036c21c81f981ca0cfc2ea863c81730bec128923509c603344348087100602e419486f0832f013c13387650ce6083c00781ff032e036c2b886611d4a099c11d804f17e607be3498cdb219e523c1ba84b703f218f20cbc04f03fe083c021800304ce1a5c0b2c5f3246a138c1f64149845217720a0ca69067902f67068ce51c3238c405e81ef050609ca021d00100860eea074cadd128e165c7ca80e91d2a052462c84ab028103a6508816481bb10e41358022809f003c06e8197001e0374074804f0972113c0c981798202042413140e9841e07fc02780dd0972150c0c9806301ba083c0ff8543009e12e4007819310aa0efc5048a31196600348768c87177e03a43538178850f12e48768c87177e05e6674856102f1064ea6e82f881bb003c33980dd0d2208fc2b5944b1922210a083d4d929b643e206ec04f0972003c0068673050e0d448e381ff041e505c34980db05a2157c2b8843917e604a4a4c92b701ba24a4867831307a217642e7851506ba482c0018ec503260304658813b170a202448a810712050376007800d009e0a1c1a891c7041e12e46708cdb07760374349831300060fb206ec29114120a7c353802d01b90a7e3328ac7161e12f45e68b5b177a25045e84291995212f46564287809e003c339941703fe083c06d857117e619cc007804f282e07fc10780db0cc212e433e876302e210e40e3875c850b12842a941c7802a039c094837f219e1d2ca4741ad8872036a06ec6650fca1ee44278ed321fa2f0457c404f801e037402781978d2208fc2b5953a809f003c06e8a31001a013c8e381ff041e040421c81a92316165c34d87eb0f6e071c4a38a090c2233e459d404f801e03740ff820f1462013c17b81970359098e21c918a832f04044a38197004506b600681ac809f28c400682f90d8e013c1cb87690b2e1a6c3f587b7035a1abc2be8950835b06540d641f78af21eec3f885970d3507062cb8f94836b198ca9d82390a85037600780dd06b206d4348823f25ea0c3c0e48c9314bd06d600780dd03fe441c08180f101fa19cc4ed8195001a) (ReplayFast.packedGroup 6 0x198454b952a818b198406241e187660e8430e41d78bd217ac50341cf8d56268a0e6c4610f99071e15c82e4835b003c4db8327119d06a62619352832f1af45b9418f81fa19cc10183910eee01ac8474051819e104c01e805081b303644da41798cf6125a0bad18b0ae621520b8ca2b062505ae00786732071059e006886c82cb17ec91a41638d8a18fa0a0ce8710f2272426189cc827b4e5c9e340d981b22d0a09dc00f2439037e1a8800f067e4ad406f40cf8606033a092c03d05cd047e08f8b510be2285a08fc5eb0bd2280a06ec03718d1036616589fe819704f45a140c3801e486a05fc3570406317205ac9a7135a02844d2407d840e01f2017c02f133217c44de40859faa157203ec76f188901be12a8cec80c3059c50785e9147d00be2f585e9132d004e5cf839b16d5003e009802f001d016e33981630cc5010e071945c801f004c339800f0d2200ae11f8984804f0da45b4401b92ae0d2456a40138026006c34586a30026136c00dc0130ce6009c8e3800f0d1a006c5f980fd202641ec0b2401b80c2004c00790eb004e006c34691c701e2083c1048351042200ac339804319b621cc41681e504ce000c97093b106220cfc25c835d0bb217544af852d017e016c473839700de04d409d82ad06de22fa037d43310a60c62030c00f004e01bc8e34027802619cc013800f0d1a441c08180fd03fe51740018061107901be009868d005619cc080810928ba08e497086a308e605d2013c013042200ac12885f7001e0824875868d06fa006c01392e12762257c296822503ca1af425c82f919b6083c0788a0d02e6010c188823b1d4a0d7478e8375010a02c45f6862315d2177c09a84b107de1ba40658f6f0cfe23ca013c00f2666004a00dc7df002719cc00781ff041e01f406d8013003610e2009c027001e0d4410781ff0ce601f406d82f901e20844104802b002617dc0d4806f105a099c19f833d04e217642ea835d0c7a18a40b0811f02aa00c440f81cf10021ad43ff87910e861eec14580711d8a25c405a8bdc80fb009c1a8800f05f200ac06185fd01b22fcc8f583fd0c3245bc0c7807d02810366061802b004e075c104835103fe0be40d480cd00260554107821119b60794271882d067a0d7429682751afa379466e87d1027e502c0b5890a818700ac061826917e5030e013801306a2084410481ff05f200ac0d48155006203c40b086292826065a04bc99109fe2fe203cc277029d009e015802704121a3a013c00f004e025c03c8209018600aa013c09700f200ac0098673004e0bdc11b81e509c603342968275028e3792013c02b00f2003c1048026812f08240d68079801e082401580130bee01e4349821101b205e4021823b050e198410780970a120cc434985f7021a071c07183111e3a0dd40e6808521a20f6c20b40d9801e1a4c33981ff041e036c33084390eba04940b840798412004c03c80d90422047c01880f106fa24b43148b430fca1fe45a3878d1d26204493d826f19e903660158209020204240ff80dc80f303640098209042200c41be807881b300ac1d480d8824b0494a7141ad834e00aa0bac17500b5036628680d8830b13e40c24097823e00c41be892d0c522acc59c8097277a1f9205ecce90ac22cfa03cc11f125a2ce43148b431da24fca015c673005601e48e38a7317e607fc108820f01fa02f4007868d193e41ec31a81658d1a29c4a2e40bd8056083c0ff8bf30ce6003c31a800f05f600ac03c8a730422004c1048785238e03c419681e10be6152c27180cd0a5a09d405e8e2f02ca2c3459390b90dfe2d1c4268afd16362cc41f890e10c1a3c220b2c16102c9065e08f892f0ffe2eb45d393f1176105969fa892f161901e6015867300f2003c883810301fa07fc0d640798056004c339807902ca003c1048211220e03c408180fd03fe10e45f9819721d6107c49694770f0a00a408f80cd09c654043e687ff0a5a09d4497880b0f76398c5d68ba7173e2e245da90fd0b0e1c020cbc0f1032e1a349708c9f2326018435c858a832f28244969477005209ca0b2c07900560d6400986730a160aa400782090422441c50480f127f200a456e93f504e501e6518802b80f24dfc015800f00f207fc8e38351041e19cc06d857118ba084464e814f0b9e175403782670006059428986c90c7a1b720b2c4d707d902fe65287ed15a501e6015835100f2471c0ff820f041202fc00787df0a5a256c34690eb01e23f6c108825119b620b402181e50622000c1ae88e717da2ba409a8cb1120e219c258810711e502fe080854308724c740074079802601e405f85130d8600ac8e380f10422078405e923480f3004c015820904221e140aa91c706a2053c138820f017e208408f807904ea1f8ca058f6f06ba20b49074079802605840158211017e2084104815506a219cc1548078817f004c015820904221e148e381ff01e23f6c10780be807733ac466402b801e00ec01584db276100ae009800f041208443c2816501e200ac410803b0d262b741be804304763a9410782f704ce09cc08680e703dd0596009800f041208447ed820f03fe0be435e86c5007600ac339806f01b6000c1338643087209ac094875d032e33aa021c00f06260bdc66d403b801e19cc108802b0076010c970868d0d7a327c66d8313062208ec0018375016202e69d383e68087))))) (q (q (q (ReplayFast.packedGroup 6 0x3bac3d88829104a53d415980c9084e425a07fc50f2446431c1cf83b101fe1d9a0c1c2ab000e003434b832b03064b6439284ff260617bc78c418386560aac003800d0d2e50e496186a70cee4c0c2f78191253a0974533834b0305064600386972872003419592c30fd64c0c353819126362f0c384819d06ba05dc533419d86560034384835d0d2e50b4945833283230aac279929483071acc527417fa622098a019c9a7097a26a2016c007001a15d40168032813b207488b4069929227cc5779395084900ce78c814f06f9001e019800702fe060c0c8835704064bc4020800f0ce61a4c03487c319b607b497a809d01b6166c386854929310646003818300660d5c10192f1008219cc18e823702fe505c00381ad001a43cc3f5878b02fe4bc402080f1105a3b74016819105da539c58541838306001c10192f100820b44349817f001e19cc18f818783da03f42214183800e003c9cc8007035a05fc978800f0ce600340c18691009f15aca138843009e000c11683e6830717b433b9417091e07dc2b088e5064e270a0bfc033000e043610192f100821c1a050c6910c1d00ce2fc800704064bc40208033146203f44ed8729000e06b400686970ce64bc40208439271a033487987e91d2619dc0079399035e123c040809b8c0e2812019c00706ae080c9788041001e19cc0198083021a039c14881ed0605020e101835702fe3172019c007001e0a940d686770d4e080c978804101e219cc00693990bda1414041882d1dba00cc69081ec80671a5c06681910065020e003800f054a17b40d6835704064bc40208673001a31742a186f50ae2167415681f721e615843f98b17165a23243d881a8800f1a5ca1680070106026c26b86588137020c34b942d02360b8c0034083800e1a5ca168083047e4f4c41f94ab02521d32041c2ab001a00d4041929d098e46343f887c5030e19e400386930d2e50b400682db287218f430387ef29b6077a041c0350556001c34b942d09aa09ec34b800720b2565427e85ed09aa113c2b0942d001a07f410590fd06fe1ed428a8e9328721a9c7868ce906ba42ac91b40078d2e50b404d8691047208fc050800d023624e40c1929d282e06741ad850b0372565400380830e524bd4a3780e3034106e62f38501037106760c19417253a028434b942d023624e42f3809b047e0034392850325ea51bc0ff8edd246d060e04d80a10d2e50b49e98691047208fc26e820b0e9a150c97a80e3240d026e01a856101421a5ca16800d023624e42f3809b282e07da04dc0a10d2e50b408d89390bce00d42b0800d0306026c0fb41838142137434b827b2859026e0508697285a046c49c85e70ac20034392809b2b2a141487e87b728721a9c13982bb19d1028600682ab06560cb43488697285a08fca4089390bce0674271929d186e0284aca81830dba3ab20c1c2ab253a13ec195869709c630e40f28725021e0cdc6f38d29030626720cec697285a0cb40ce82e51272179c155872509fe0cac00694390c220d0c194419da7a61a4411c823f06b6143c105802325ea03fc0ce42e592720aac34b9595087a13f4a16832d047e1a44195800d0e4a0b94187834d06ba296c11d8a4c866f0794a7c8de6865b00d4006832b231a1fa474985970d2e50b419682db0c7a50e43038bc30d990cce01a800d0656158434b95950bda07da196c035030f003434b89390bce061ca1c432ba6ce0aaa194c6970dba181218fc2030ce60854690406980d2276a040c5f900d6426a003c081075a001a0f6c69306ae080c9788ce119b607b43ed831280c71354227804118ba018c1bf83cd1db60f9218ec0fd0e510c0e34b80cd001a06b487987eb0f16336c181870906ba0c34a4988d2860703c44af82ed16fd06be34b80cd035a43cc3f587b70cee4e642f6848f035d0ab67438327055a2312176d1652ada2c42146c13905190b9eaa185e10c3e517a0c8d155195649440c842e58d323c620bfc50d02fe0e8c1fe829508290b8e349800f0d2e24e401a8107287109ce3e0880b04e5070e079834d038509ee10581fd02dd08e600e823928b905be38a872c820b4314070865f0cc2114c228810502de54ea04dc4dd001e0ea478a809b0e2e001a0bbc3550bee0edc0c285f7074605da088c08306b614448808111033d01fe288807f2471098e58184f3160907361fe839d0ae24e420dcc4d90399061e87987eb0f6e43f2088c0e50221061613d861c829f0d440a740bb8d4e20043d186b50ebe1c8c3e6880b02ba098c0c2833309de061c0dc836101750b5612990f885a7390c2c78e0284f709ec19d42cf859210920a7d1c70276053a165d0fd0e661ed2161c44f0b3a15c40ba42bf935e0c9c46342bb949a0d344a542b595e22bfc9288aee85631ce487942ad89822302153c2a71f290aae9568a50854f1aa494a42a592ba217a151c39b08cd05d60ba916a852315ac887428b8f7243f2141c5f3015e0afc0a4415182ae05440c441cd87360732139d27b09021642137d1c319d20e5c329931501c109ae265861084d31ab4169417f8ae22fba0bec17d02fd099e1ea822c836312fc0d8416b82d63f22131c349092508ee34084ce844b145429e421185961092107c5f904ee42b4959881d19c508262b285f50bc2258ca6041cd8cca07343f5869b0c8e4dda0e6c78b039907fe308943883df) (ReplayFast.packedGroup 6 0x2c342b086670ff23a4c3ce829f072e0e6caca8b270eb2156c936835d02b60fbc699833c8177199c2f3802c80b3001c0898065001e2cfca1c867f15aa2c3402e8b31017604a4593851900b217bc4ff82db0c7a181c366880b0f3e156c936815d07de011c39240598896146433f86ab0cce1fd402c832f1ad504a6003800f0226019402e8b0d15aa2cfca1c867f0d56158459886672b2a17b41cd87f9164e112c98687cf113d02ee59f94390cfe199c5a185e70c1237dc4424065801e04a4007943902f202ec0038113167e2cc40b78b1b0306565482e83a92a020f9c032905d07f629a48558177034d060e28d867f0d4e003c00386670bda1fe43e68f6f0f3a1eb41ae81830e4a3e84a5b4183835223320bcc00f02f204a682c95950bda02ec0038113167e50e433f816f1662199c2f98b270a321fd4442835d0c0e49bc26a844f26c2209c1cf90cf02521d9a0bcc007001e2c6c0898b3f017605bc59894392816146c0bc85ed2b2a41741d483ef2a022c9c1f1844d1d1212e414087a10f2e122c09f88cc82f3003ca1c800716622c6c28d892d0ac2199c3f287cd110a3dbc3cb860706ba29642f988cd15aa130c17584a525ce1aec31e86bf05b627fa05dc007001e044c59f8b310cce2d0c2f3816b02f24d1482c9595087a02eca1c4179800e003c0898b430bce2cc4333934528722c6c0168b3e82df001c9a2416b83f22d0a089c92b0efa08fc348800f000e199c5a185e725164bd4a2e943906ba03ac353811300ba1fe4749816b02de29b453a416f961a4bac58d416b92161b4447b41138ce20a42085c6a7291103fe22c870081771a9c304915e816b1584674402d8d0a1824016409d88924c24166409988921a1432040719ef60762029c6a70c12066a016c51b110900765be839b1769001e003800d003a003c0d68053054a00b41938995141617bc03889a70a0609aa038c01d00e219cc04c86930137113c365916b0202110a04cc007003a003c0168327132a17bc0298a0b054a06b433b86a7001a26a42628f9509f226aa016c01d001e014c15280710a7206b433b86a7000e003433385751102206440a8cb10bde00b404c8b1f117e0d4428188b90c223b4c674845f08ba194c05d88c28133134c1cb87551da500b600388810bde003c15281ad0d2e0264a09802c8133220400785ef19621a9c00685750a0e026425c825518b63fdca2e865f218a3c541cb8c7b1299026644085ef0cee1a9c00687551f29014e038801d035a003c003800d0aea28c48838bd904aa03c4020839123ea3fdc0fa809b0d260c3c189835d0256014c19389a71356132c15840538a1606b40078881117e230c27a844b056212e404c880b1e1a2b3c28a860700a621c446594ef047a2f1a04cc8810bde003c3db878b0aee02641518397273202742fb8f0e8137001c00686972826517487986910fd61edc04c8327134e26a44d88561087d02664408871243e2322038c01d035a1a9c0078007001a01c404c82a501361fac87980b50cfa22044628cb1089e17bc27f8ce90abe167205ac327099a26b204dc66701360c9c4ca8c151359026e3338881182a231204cc0710d2600740d6800f000e00342ba8a31220e03c40208ff7061e0d7433e90f30e121fac5c7878b064e269c8b289aa80e300740d686a7001e001c0068667055a43cc3f587f30f6201c415280990bde557c9ce409993ea27dc0d4888080e300740d6800d001e0ab487987e91d261fac3c587b7000e15d4518910717b209540788041072247d47fb81f528ba1a440bf8071222e0bb404d40718f0202d487e83271191007634b8007001a199c2ba816b01324b6439280ff02de007494e93030bde042c0c184b909962254a1c80f30d4e33a47698801252a19441cb87210a1217dc208811307de01c41fc8cc70311042e2f7929d0d2e1c9496c85752b2a3fe47ed807307363084769401d8d9645ac085801d044505be34b87250a0a140caca9059253903fe34b80990e4a001c96c816b001a4c0c2f780ff02de4a74a0981c3112a293407a8269036105be00393030bde4b64006866702de4a5435487e50e9e1ee413781a082df001c98185ef25b200340ce8a4d0cf60a9a07fc69701321c9427c92948087010c97a4099800e003434b8667260617bc07f929d03220264265889528720d2c35387e519d23b4c3a7865308be0bd204cc19101fe4a7404c8007260617bc006869703060d0c53394390cee43cc24787eb2b2a43542fb81cd072e55f403f8f0f030a0fec53440ff81fe02660039303001a1a5c0c88099253a504c0ce8895149a528422487eb0f16458c09c8179283e50e204cc191000e4c0c2f7816b0d2e50b40068667013212e40828397076205bc11c8691287200d435391570696068644a84c5149902660039303001a1a5c0ce8895149a52843f58823148e0d54a1c8099252906460c8929d09ea4a520c8c16b0d2e50b408283a92b2a13dc94a41838d2e07fa0b5c007001a1a5c155818303224b6439284ff260617bc0b5929d0cfa070c68f889482d7001c15586930aea19c422781a1097205ac1d880412199068600393030bde1a5c39284ff25b2003478c41918556001c00682fb03424a7433e84fb260617bc15586972872064494a41a181fe060a0cec5ef06963c620c8c67721e6184428c87f3068e0d2c74a87091dda)) (q (ReplayFast.packedGroup 6 0xc436e810729de181c163863323f6419c1ba87d502b60f4c00e801317fe2c9a083c693145638c43958a99020e2902065c04f004e001c06580970d26013c0d08027000e06ac97883570406018c09c41ab804e001c02782e101b207da05fc6730dea215204bc097009e009c0e140978342013c00381cf0356068405f8096827304e446640bf8d22085497886730dea02fc21041ab809e009c0038b47168626d404e8b3e812f013c013800701b20b8404b8691004e15d412a804f000e0794a2e80031fee01040d58305007506ae348804f000e0c44acd82751c69025e2ba802705c2001c02780d90062055461a80bd034e06ac04b40438d22010a0fbc1e5028e370a0ecca9909322eb20e7ca3100cb03342718064839b17e415e88d28387001c06541b993ba16d460741b38cce304a0d7c04f004e001c4da41ab835613fc4c9809d131906ae5fe809d17e9069e4e684ff124d06860278027285903de27d84490d02146c07b419d9896011c1cb83ef2705013e34684e1009d05ae0c192f1040601ea09bca4b064222fa027c13702fe013a09bc04f026e05ac97880410406150c518918715e904de09b80270291066e0cd89aa826f1a3409b86a28337293c19088c283230c8445e4137809e13ec01384df134e292c1908ca0816f04dc491409d8bce02da027c09d0d1a05ac999802725e2080c9bf804f00f50626346937f25e219b40c4418d936e43844d44189861214943318843070e0f3c538413983ca336c18980030631013e346937f25e219b4027409da66605ac34680270aea43a40a4871d013a292c0c286670d464dfc25c8a4d08921a0428d8895019203de07b814b027e45cc87d40f78892151c78487af02724f02064c6a7257a052c16640b78b7e182414587d905aa18ca04ec0f7064222fc19080270d1a43a438d85bf029215d438e818503121614351937f09722304224851b0ad60274855808d06ba0fbc900917b1185027628d86810d4e2064333920911721fe476992bd013a22147b78fd106c21e4c1cc81ab019202dc8a640f7804e052434690e90aea1c744d381850d4e4dfc4d4887101ee4bac87085c306ba42aa0c4c321020e23220c2c9b7284a296a0bcc8c9064229520b5d33302d6009c0bc418384aa04bea2e87db13720c44057812e82f31a34351868d0aea136c0b781779c4a2c7a0b7d107020603f47fb945c82d7009c2ba821c82d34bb44ef4149935a294419088c4826f217c190893482431a9c0e7411b866201ee03d945724c6517203dc311061e04841b4404b8a32272a013c007001e009c02590eb25064d0c08d8ad505b617fc43590ab1dba09dc03d836d026e0522025c027001e001c02592832686046c56a90ab1dba0dac09b820f05b210b208dc34514b1012e3ef811b004e003c2fc804b21563b7413b835d06d600ac6718137197e09dc2fc800f19c604dc93994d918cd04de2b881690e99012e025835d001e009c61f81370056003c013929f06ba30fca6c816a826f003c013929f29b22b44015c92b0055012e0078027023609fc61f813714a24a2c0078027187e046c13f813702d64a7c12890f9009620a4094416b801e295209bc027068a20cc41a8acd04a22b5c094928b15a104a635885b121fa1824a6c90f90f6a1edc1578e930fae49ec31886330a3a3ca208dc027001e2d84007868d0cda4d7c0838c81047e3afc01592f50ad628aa082c105029612d2082ccf3027e342a05ac18d0539019629682751d0101665898b0525d62942013c02726fe009c3ef805908b6009c875800f0cce00ac9d884b900ca02d42b081050bce046c353867f02522944589817f013904a6304867f0bce199c27d80bb110a1464588411b897204142f38b3309f62c7452d87dd25d504165a2867f165e13ec58c8a570892146c8d987890f161e4c3d694b0816b199c5a08b2d0d4e13ec59e85e70fca1e3458b922514a9019646488cb00ca2314304867f0bce199c27d88ed110901962f385610cce228448688f909f61a1404e86a91205016601387df004e43ac01593b109be2c24587817f16162c0405d8b0480571a34336802a804f01640038027161a019405a86930be6135c93392350c321e1c295812b13c2155205ac00f2872001c5a185e70d4e24ac59f816b164e13d405a4065801e50e400381051636009c58680590cce17cc593811b24ce27fc30385ef00c90416003800f020a2cfc5a185e71636009c5868667022750e43048b2700cb1a040324105800e003c5a19439000e2c6c340856b047e1a442f38027161a199c2d38607164e019628f84f51109009e02c816f00b2009c2698397001e50e40038b4300ca2cfc0b5867f0c1207643da8e930f7e49240ef835d044d0196495802780b205bc02c8105004e001c58d8007001e2cfca1c868100b2019409b8128804f1a4411f928b25ea54ec1b68026820b016400381050226003ca1c8b1b167e1a14593851f025205be2f9815d8db606cc20490ae825350e43338b430bce18244424113800e003c58d94390d0208fc348810515aa1aac333877d0ad62d0c59385e70fca147c22692a90f2e22141ae8607061a12342d7410580b201960078007164e13e427b87252b2a0ea40824059800e044c0328059001e50e4586805d167e2cc409485ef13fe3b74855815b06ba2c9c3ac8f930ab504a600794390d4e) (q (ReplayFast.packedGroup 6 0x61400b92d9005200aca7c872f03a600b4464402b804e1a3401540318d1a19b42b286e31b3a045c421402b816e4b640f29245030a1a9c0cd852d0a3230b4a754027a6fe00ec00b92e10d7a0794346802706ba0124014810f005600c4a7b94f921c21dac08f404980761a3400b92e10d7a009c1ae93b125b219b4999895f009253dca7c94fb0e5e4aba024c95f021e009c1b684b925b2079402486e30aca0f841b38cea809314b444b9433185e435a01dd37f002e4b8435c868d0cda15941438842806314b468581450bd64d74500402b90f617ac0b640298aca4ec497086b90026160a00bc0070e262cac015819525b24dfc00387d103ca4ccc087889b184a005a013c53b0679005e003889b1076043c00493b10972343457490d680271a34336846b0cc50026334866b14c1001e00981a10ce6009c2ba8009002e001c01493cd0a4900a68838309020603f4348867317b247d410f8ff725ea0c3c09586910a8228ac25184a10ade0b1c833818b0aa9001e00b80090026068400392f106ae085410182d1021a336c0524007802e002400981a10ef2009c0d08575163e1104003804f06a21b1c35e856b0b3a00a429390cf0246000c7b1803a803721e40328926802f00243488013034219cc01385750ad6210c33182450486005c1ac91070a1605bc1c8818f0bf201ac04082e7011a187c14a86370a421c1200bc009034219cc348856b1086090c009801700364bc41ab8a64803715d401381a10026002434886730ad6210c12180170cc62c7c36283511d4a17840358a6a802f19cc2b586630a86114c084805f01c100260d08017220e040c07e80130a160d6401380090d26013c33980070aea0aa4221843908aa0b444da852503e20b8400d831318d21ae45158084805319843398a2b0509005e004869300260684013857500b6018c58f81a10026002434980630aea009c02d8029029e1b6c3638255088200c400b804906260c3c0958f1d28d608a40b140318be61b6cad2803080c719cc04d405b858607b2014c007004e013c0d0801300122d0c2f38575005206bc349815501b20b8461a8bd904aa05d43e186c500361984314805a805316e42f984d7246a05745c981ed0d8e2c7a004c575004e0684014816b0cba197c883810301fa004c2858359009e19cc00382a9136a018c2fc8203039a019c856813b26520022033c5f900de31a4805905100ce24da037d47312d1018e1ac850b0ce60aa40818ff705c2006c63486b920a2216c7a540498db6510c12482b702c500a60278027000e012401480130342013c3398027000e15d403183570bf20854101807b0cba234c0378237046a336c670814f061a0d7478e82831e960dd405884012082176c899860718d227744ec89bf0bda0b2a037c1a106ae080c01385f911a6004c02780071686043466d830d06ba2d1ca6c8b3e80c700a400981a1009e009c003857500c62c7c0208255087226d4339850705520b840208ff7003631a435c84dd0109018e01482f7034100c60188063015e1d82032c9c903622712014c007004e013c0d092f10aea095417c86c70d8a471c00989b50306197400d8029002e07c4037861b00c700c47b1948f24ad00c67d9830d037a072c92b402997b2087c01e804508061af436291bf052606d200dc2e10036087c46980dc8037005c0f8806f18d210a47a540138342004c01482150ce6080c69081a10052080c10a92f100260b443498673004e061c0d0802906ae080c9788013004e018a009c013034200a41ab8203042a4bc40278673004e001c02180030036138c06689b5006209941308c770532311c032839106120282032c1e519b620b463180c118be05ec4364031809e001c0d0802925e2080c0098065003728c405f40138062013c0038065034200a41ab92f10026013c0038a3100f2199c496801b00ee1abc08340778bfe01dc2f6808315f901de333801d1ab233a2018c007004e013c02440298052004c0d0804f0ce6009c003857517b200c403b8a31220e0e4408181f503e607c4977869306260c3c1ae805d01e215d45ec82550372150451585f3190a111c251860707c61b4c1cb880b0f16119c5864077802600a40038027009e06842ba804900ee065c58f40778dfa00c60038027009e06842ba803102de1a44024c9b50b6a2cfa018c0270aea0954003804f0342032c2da8b3f0d2251747fb8041238e025a014c013009e068401380070aea00c4349804914620d648838bd901e2040c1c88ff723ea0c3c1ae92ef00ba05844ff85ef01be00a45868b271dce112c5a38df702b6480427440498062013c0d08027000e15d405e86fd163e0d444ff85ef00ee23345988957161a2b5459380f5009102f6027800702aa06840138575027201dc58f8351125a27fc2f780bc8273013c003815502c24cac4ff85ef19d2157c8c540df99d219442b081d88063013c0d08007039e013c003866702aa27fc2f780df125a00c206fc1a1004e15d48e3804123ea037a083c6ad003a050a065c1552382199c4e689dd034e266c0a089c90d4e211a04bc1550cce24b44ff85ef0063233400ecb31168e2c6c0a3932b09864af2009c1a1009e19cc0138007012e1a4c0658a31220e03f40208b430026149422a8442802715d47fb821f23ea07d40098b5d0b71004e349831302560c3c17080d90aea) (ReplayFast.packedGroup 6 0x417c86c7004e08641038035005e00ec00d8b9302c9006e17c86c70d7a1b148e38217001e007c0d6801b0756016200dc6a728264e641be805f003617a42f88327111d007e00f806680b307ac02c855c8077150c0c9402f80ba000417c86c70d7a1b140138207238e00d410b800f0972019401781651382499c7bc8ee328d603ec303830d1dfa51bc2ac851500c6003474a81ac805f00ec32e82f90d8a081c10b91c7001e00bc2c1406793fe24b406c8afd161a19a42128956805f0b8432e84b907560f8400d88d318d1006e1be8121005e017c00d403b8aca00ea032c05d0002009c10c82070e0d018e4da8c3d12ad017e00682a5038214149cc405d80020be435e86c5004e086410391c7006a085c007805d09c60334031865d00be160c1d586fb00ca27040498c69207a12a2032cfdb0cba033427182e100ca234c186825f1e3a3d2a032c0cd09c607940328851001a255a032c2e1019a138c0f2946f0616257c032825f20162754152895680cb0df44da89b3132a04842f581c080c708648e3800f007615fc1f68f4b0006049a02fc1e5238226d40068de68077003c09786730075017610c8207075e16ea01ac027000200d4007868d02fa046a01dc8430fb600a201ac68d000200c671282f8804f0004009c00f000e004c00bc2bf1671004e007868d02d50006000801700c5000600b942d26fe00040188603002e50b40a480670d1a00d42b191810d460e5c25c81850026009c1ed84fb007500d600b8149285a43ac38d868d00ce00c401a800100be1a8c0c284b90a364e0440787b1244e48ec0324055875e07bc2c14035802e00d4875942c806b000401882050069014e8a99457067500d600080310c06005ca168149016e1a3427f803523020e5c351818509720354013937f07b6019c01dd2810c0e03fa01ac017029202dc27f871b285a1a3400080310c0619bc02f937f02fa019c01384490976061428d86090f3203fc08a8397018a160a011c66f0cc2159c34989d3004500c600b80070e25005e000820d00a6005c191800716724dfc00bc001041a014c00b820d0001005e00b90eb0061005e000820d002e1f7c0038710805315a4331401780020834003871100aa0004003933327622cac59b896d097200d400b81d1087a2bdc0888c4a802f001c34b8b2b162a00ec59b8b3b0a3608ec014835d002d0156000820d000e4fb45958b150fa225e401a803b8972130c9d88912806b001c58a8b3b0d022cac28d8b3721ee151c1ae87ab1d264e0400bd28b1669000601d8697285a001c9f68323000200ec9818697287219dc353800727da19bc006801700de01acaca85f1006a17eca3e815d0de602ac94e403580764c0c34b806b2b2a17c4a1c800d002e001c9f6806f21e61fa4749942d1272015402e929d006a140493d86110696507a000c0170076001c9f693030d2e01acaca85f128724b6400687250a0a184403986a70cca1ad439181511fb650b444a8055021e03cc000406f8d2e50b402a941680d700ec003876b27d900ee01d8063002d019e4d48a4d06422302032c9a503222922031d3f92859017e0bc89b0807700ec191805e8077017c03285fb002e1b6c03193f9246a3124933803b00ce46142cc85a103965252033c1dd045100ee00f803a80cb017c33781d500c900eeaca89ff0e4a043c50c803a80cb005c9fc8b1b167e27fc5a185eb00c62c3492593430225018e02f8055002d017e00b80070fbe2ce200fd289003d0176337805e807701cc7ed8000803f148c30083ab183607aa00bc01f002e50b201cc1610ff23a4c01c86070aca17d42ee82711d3d007e01d82ab00ba018c0458017287200ec02e806300ca17ec117801f002a08040068a4d0982146c9ac87090c0e0d74a6093d90c7a42ec13e94d32929019600b943900760174031877d01a205fc00680d1012a4b0c3f587e90f2619dc35383250cca00d445f88c124a2112428d935905e212242c687e080c7018c191805c80c7005ca1c803b00ba018c1b1800d127200d430493591499018e00b9439007601741b18065064a4a6c03188c080cb1a9c01d800d064a4a6c98188c1069617ac4ce40638982003428d8e9509e6182447f405d8076014e00393ec807700ec00b8b3080770174029808b0075017600b8a5900a6005c01d93430bf62c6ca1c89ff0d4e1a043718b1b0cd60eac1d79595019a2c3402e85f11d4d014e00b8053064600c202dc3af00b5014e00b8a590cd600ec00b93430cde2c6c5a189ff287217ac0298b3f00bf1a4411f85631085014e029802d2b2a13fc02e83ab0e4a016e0f783b480b300f4982404f8baa175ca26404988964c341fc839709a100ee00b8031800e2ce2015c51b0053151487a927a802f001c00b871326fe00c2013c137134d005e8758017004e1a3497086bd0d761ae4117866d0aca1dac331942701da033a013d0eb000e31d40ca802726fe001c59d8b152516316499d868106ba3dbc3358a52804f4dfc00390eb166e2cec595819518ea4ccc004896d162a00b459a40178d1a19b400b80270ac61a8c35086b9230200a46ce811702e2210a014c68d0d421ae48c085630cda08fc8db944b0706084a013d37f004e2cbc59986a7002e4b64999895f0052016446240298ed6075a013c0270e3600ac2f5937f005100ae0b489948053009c05b84ff0e36)))) (q (q (ReplayFast.packedGroup 6 0x79449d81d303522a0c29690f70f5e113414d934d1bd20acc3cb877b09110186031827f00be01840128ebf00c60164261866700be000454585e700d2137c53f40618cce0004030882b105e2a2c54485e7025200b2030c00115160274544404580be0164000804500c601841d2805b0e4e29fc52284c900ce2a0428d8681244a01bc3c5813f2291018e0008a8e80c3018c022800100c219a43358a7f14622912031c00114f90186012805f00b20004030813f02ae01ac0318001148a009428d868100de05f453f406fa7464892035c00100b201840ab804500be085c51889e314fe17c40338a8100d303dc0644067a6fe0092030c06100cb00940008063a6fe2a02030c02500be016400084c30a361a042a387ad0f5e1e2c3cb817d14fe0a348b14045804a05f43b5805f00b2000453e8a7f12762a3c33480f503a61a9c0228217148a08349b54045927632bc02289e280bf13cc0008a8280bb000454340598002228a029c7df004900c60008052804b00940184029849a31a2010d0db1dc617ec8e693a9071e00a200cc0210032088a02ac351011e004a029d36b11290146112814d26e1013e33385e70ff101162f892d280873a249a78644804b003c0124017802e076a004c667001100fe16082a0807b18243418e930f7e492417e81de807750240e340398902121c6bf40358bf64a3420086e30166029c219804504124c7c31e90bb03e644cc14782df29a6003ca4a932e8067096c1328c6a805f2194431886f01fe2182013ce070906352a011c023004b000409e402383a23b8c01b80031e96028c011937f0fbe50a45c080151a6200941ef813f1a6a35546b28d490a7e095a011c0371e96028c0e88023004b000409f81570296358c79d8d188047000c4f4942909b600560998131014641aa005c00b0bfa01fc01185650831002e0138023006e011400c800b0db60fb45b985f309ae00a2005c0270046010401e8015006e011401286712446201ca95800b0cbe469411880b8804b009c01180190be600dc02280250dae4df401786e10053279c1f34025804e005401480350be609e41aa8023006e01148d28033067a06ec3e380d72a9e0092019c0270046010401986d924b100d613c8023006e011410e8efd0ce600961f684e307ce009431e4029802a17cc0138023008200f41aa8037008a006400581a3005e1b0437093a907da18e4aed80258baa560a00ac0270046010400a80250d761af402840278cde17ec01386db28fa0092013c6e303e6009c0f09133009e18f2013c5fb03e61b8c37d83a1072e159402a866f04e20d748818335006a181c30b861900721aec2788643241a0b2477181250db206640788391284e038c33a80310d3e400c25c8029190231e4013935e805300a401d86cf10161e2c23485c0807700ec09a8a230be20f2a01dc8db0be2224a014c03b005204d444b88db11263a84481402982be288c335802880771a9c1b78cc516fe04d444b40398dc61bec02285650cde033c04883c5284e086c01c80a3037e4f9a01cd00f04520c1c5db40358c7218f435d8125033e06fc06b403383e6440c19a80ce80630004997402f8be6175c31c402985121cfc3c6803f1d3d009e0db8468804b07cc13e91330c3617cc31d402383e6088c00791f4803f01c493d401d8976146c27d84490e021e64405880f0f161ec49c791628037469421492530c45005e3d280a880274b2415c9220801b52148d44007933e04644d440018026003400080070ac61c62009c001000e00340078673040e086401180da800f0034000800f000e4dfc00b400d80360004009800d0086000c34885630ce6090c9ba9427190611bc13383e68037000417c86c70d7a1b140098207238e00342b186910ce6210c122801b23021bec0148f63291e156200dc0010ce60be400680130ac61a4442180030d7a1a84a938219040e150c3629107042e0bbc27180cd03ca4a248c08fdb0df603ac0768025170e27540b340138002004c0068691001e05bc0038189002d004e0038001001a1a443398013003600741ab87c301ce0a4200ec00f02ee005a00dc00d0002010c12180be8027001c000800f002e00343488030801b0004007800d220e03f40978013040e17d437d9242801b00040078027042e00d400d80f10432007c00e8665001a165c017807d020216049cc82a5035a4734353839700660ab451082cf02c900ce96786b7007500be01380010036085c00f801d005e003c9678597001a19940788039081e1a9c01982b510ae01a425e89f50422252a01cd2cf00761a6c3f5878b05d900be01a8001003a009c10b801f1fb6006c17b8219040e003c38393990dba17d4006800f055a06b487987e91d261a9c152807b0cca4954238802f00a64adc074827106ba027ca98401d803e00040138219003603c401a821702aa00e403e810113fe504c4108161262e2c3457e866908c623342f8878f003a1d044ab822102c900e60008027042e00d400f8fdb00360bdc10c820700722084007821701b20b840308155105a27fc0338b0d15fa0cfc33482711d3e1a9c08e8c1c8073003c06c82e100c20554078870713fe07949938b91007214b413a8c3280774b3c65485c10c222c3a017c52d03ca1a9c152850506fa05cc0e08a630be2069200fc027003600041d58601001e16042c1401b80ba) (ReplayFast.packedGroup 6 0x19ac0088925075e05fa008c025000e225410685631e021ae42c18201119e19ac1ae801126fe05f40f0804302fe146c036404ba6fa0092020d0fb08921e24010c7931d26146c010403f8cfe1a0458b4035a5b6009200ac00500b201046a7400f800a001e000802526fe0054012800706e2471c0788053002600d400784df007e06340144015800e0dc48e394090026003c03b8871009a405c0604007800e004c01a800f10e253cc00a40078026003c00388708047004c4db40078026003c0038035001e012c01190511a75012e01a80530026056469591a5228e3594025803280830104a18890c8083147c03740358002003c01a802506ba003c91083512a16010404484db00660164029852d00ad010601291c700820d7491081f3241e039403c86fb0ede29bc75c407986ba04ec91040759d72009202bcd4f0026012a026c3c700ad005603a8015080a013203ac0c720a201d2025c00f00f2012c4e34079801e145c28f89ce80ef471c1a8874680df1464477406d99622212034cebf0049008601086d080c72c5c28f8656804f0e5c013405f8dae0092022c04500c1009e25d8026801b0d4c006405786a2521a01ec005119500e62d8803c804f13ec07f401d803a00e40138d728073161c01c401d803a35cc2418e66804f009c24185891cc90156350802480872304009806f000900fe00989ac8077009426f93b3230d00d6009806c806700cc00288c28067003c00989aa80430bfc9d0400b80161b5c029869f0a59002e000800a803b12040fd4017802e2c5c01980ac80171b5c2fd9075001600fc01d8fa3280a1b5c01a8233004228cca29801d040e348c0a9882c806b00fc005803b1f4650140108a33238e514a010c3ab0069007601d8a33241e514a005c6d71d72136c36b801d0076014c350865d239a008400581e4805f06fca02401d803a43aca78802102fa43ac01f85fb280a0714117800f00761b5c350865d28fe4734087800b8016082200ec2010dae1a8432e91cd26921bec36b86a10cba47341cb803f04da17eca368eb90972197c10082d721d64b6c12782dd001e094401d869700a615d43128021010e00d498f860700aa0784017801d008500be087817f00ae51bc02f8005005d017e4e882fd00b1015e0778ceb02b622fca1988c51a9e2d2c45540558076514a021ccd718fa1f2c72a403f8bf6497201dc217041a1b5c029862500260524031900300ee1a2c4d4403786a620140f187c703ce00341b6833c8067103416940298052001445f4029801e269c009c01300520092009c01304a20004a6540298002004c034802901860944a8582c504820be402080331d7e158c9408f0107b629ba019c2512a86087a014c6c504a20004009950b0052092c12382c52a8100a60f8801380520164128801304b6094c17e8033006e0b8470f40378026096c02c80330602094c1288001006e31a46ae9509007636748e383708077004c12d825300b20c0401b8d5d039200040964037805200cc12882e08067016418d8043112a0164009830104a6096c128800106ae00cc02a82f918d254246ae403380b2004c17e825304b600cc7718e1e802700dc02b8012806f016418d8043112a00dc638805906360944000803b2a12471c1b880111c0500ee01b8c7100b20944000803f2812405a01bc013004a016418d8043112a098401b805904a20004029805f1e96414477180a3014e50246d5937f0a6a37cc099853f1a9d004e634803b006600a402c831b008609441708895051e0a5c0008013002100ee634802904a2000401d402980520092039c4490a36101a014c059063600a446392db119216d403488cf0dae0004029805f1d721a8432e868b1182146c03c8351027646fc964405586e2502402a40298bf6014c02c831b04a200040128315118a4b6c36b86a1049a085c34588cf1182024c28d8029207a3e8c09994050a6a353a038c3ab2aca197435140698086001444a404384a201ca018c00500610076a198005804a001480184df00c2016418b8025000a43a452d868b149a14e403886d70e5e292c0bf801d00d2181c24d400580c2016418b802514ae01ec9bf8071149a296c03f86070c1229542b580050d1216941f78a4f077a010a03fc06100b20c5c0128a5b26fe293428d811900e201ec3cc801d088e461c525407b80b20c5c012807b26fe293203dc059062e296c0308059062e295c524843d0a72297428d807b089a293a03ec6d70bfe4b0203dc4c3236901e600788710456030c7078379070200fa03bc9b3136e137c2fd84b90dae05fc973878b134e47141cb907480e700049b540718972016418b802526ae01842618a4d063601be00789a8806700cc63f82591c0500869be86d707564a24010406b89be0092032c43d00c1018e350942c80c3014c000936300be014c528405f80a62314007805900a64efa02cc05300020164542405d89be05fa02cc0590002017c02280630d4e0174333806100ca278c26186810a3617bc0348a7f00d628c449d8caf07e501ae00089e30bde130c3338a45197a4c6c86b86b50f2a04fc0a5875125f6122a030c065004a19b4031804500be0164029800108fe130c28d80610c4a400c36b85ff25ce01ac1a180f72ac629fc28784710a5a079453c8089020901ae3cf851b0d02130c23f86670d4e1f340d9876d1d5a)) (q (ReplayFast.packedGroup 5 0x233c35380430052232c463851b0892179c07c885f00220d2c440819d0065004602480328007014c000806b02fe019c03080350972001c00e80050052233c02188c7117a0e6c85e91c4800301a401880410022000402280170006001c0098043004205243fb89b3087a007c01d804b02fe02ec00c401f80262692000c0010082000c03480210026005c4d986090046007c00c4023800e01140018043002e0344301802b006200a432e8149004e160a010c0131361007e009899f29ca26c200cc013135d005e011800380a6005c22d817f0082000c034800700321124002803d00c2233c25d80208033019c0214017800e0014015865f00ea1aec0298067009a01a4020802908ea0e5ca1980188007019c0268041000e00ac33a8003002e00140308059003a225402188cf118e0ba401d866b0ac201cc014401780d2005600380051191000e029804d00d201040038017072e00cc00180630031000e029852d0002000c026801f002a060438785b100a1005602980330a5a0d7403a86bd000201a4003833b01123a2c00a401f8082006e003803c8033001401e88c71192007c4674017800e010403a86b90d7601a41f1950108220072006c005118d000e0088069006201148d28ec103ca00e420280410036003400c80070952000c023801c800700e4a808003002d0036018803900ea1ae435e8019001a01a48d4833b03763a2ca819278801b0dc4a04933f0df200bc00680b5006d006601c8045006201340348041000e006c20281e52682469475a8ec1189a034c84387c7296e00648f283d9002d0076002801c809b00ac020865d004b001c002956f0022007601e80651179005e1b880171a0607a400e8e088017002c012404b80e20092022d35700490106801802480734ec401240318d4a0092016c689004900ae351802480430004010802b15110086010851b0efd0046012800f000e00c444a866b0022002c03e90030096231c0298061110212e402188cf069617bc02e810a8023009400780070022231c01e8059119e53944648ebf005a137c014402d804a001c00788950022231c02c803d119e00b4a7288c91d7e12e4179806126fe0104021402d804a014c030800700b2233c01686a70bce2254335804f0072232475f84b902160132016c4fd02fe00ec45e4011800e00f400788950cd600c4000804500a601844678683002223240368057005a13f40bf84ff117a016c42f40578bd6015a036c0070062003c44a834b00af0834440402d804a00b4026d37f008500460128ebf1e02158c35c85830022181c1ed92768023009410688810bd6001c44a834b0ac63c0435c8583119e) (q (ReplayFast.packedGroup 2 0x1c00280530022000c0078059000e2254000803f001212e41748013001a23242b0805f02fe1a9c02188c50052112404c87e107364b9c2fe88bc801b001c0064013800e005400d94e5001900460358000801f003c4674003800e00140018007000201ac004805302fe019c030802d00aa1ae401a84b9112a) (ReplayFast.packedGroup 0 0x43718001001615fc012400180ce)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34686 : (runProg 6 (evenMask 217) (s34686,get4 s34686 0) p34686).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H4 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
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
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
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
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2772 := (m.sepC 53 (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 33] [60] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6175 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6315 := (m.poolC false [15, 30] [60] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6339 := (m.poolC false [15, 46] [60] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h64 h69 h76 h82 h89 h96 h100 h104 h109 h116 h117 h127
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u18 := (R u82 Z864 82)
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s34686 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3877,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u82 Z894 82),(R (R (R Z5246 u32 32) u96 96) u127 127),(R u82 Z894 82),(R u82 Z894 82)⟩,⟨(R (R Z1919 u69 69) u109 109),Z5855,(R (R Z1919 u69 69) u109 109),(R (R Z1919 u69 69) u109 109)⟩,⟨(R u126 Z2815 126),Z7602,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z292,(R (R (R Z4771 u32 32) u76 76) u96 96),Z292,Z292⟩,⟨Z1078,(R (R Z5434 u32 32) u96 96),Z1078,Z1078⟩,⟨Z2194,Z6857,Z2194,Z2194⟩,⟨(R u57 Z3030 57),(R Z7849 u116 116),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z476,(R (R Z4881 u76 76) u109 109),Z476,Z476⟩,⟨(R u28 Z1349 28),(R (R Z5608 u32 32) u96 96),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R u62 Z2365 62),Z7073,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3385⟩,⟨⟨Z663,Z5037,Z663,Z663⟩,⟨(R u1 Z1672 1),Z5754,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u82 Z2605 82),Z7289,(R u82 Z2605 82),(R u82 Z2605 82)⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4179,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u82 Z914 82),Z5283,(R u82 Z914 82),(R u82 Z914 82)⟩,⟨(R u7 Z1987 7),Z6071,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u117 Z2864 117),Z7714,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4798 u76 76) u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1132 7),(R Z5472 u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2228,Z6895,Z2228,Z2228⟩,(R (R Z3119 u92 92) u116 116)⟩,⟨⟨Z518,(R (R Z4903 u76 76) u127 127),Z518,Z518⟩,⟨(R u28 Z1408 28),(R (R (R Z5626 u32 32) u96 96) u109 109),(R u28 Z1408 28),(R u28 Z1408 28)⟩,⟨Z2415,(R Z7156 u116 116),Z2415,Z2415⟩,Z3456⟩,⟨⟨Z703,(R (R Z5102 u32 32) u96 96),Z703,Z703⟩,⟨(R u100 Z1741 100),(R Z5773 u127 127),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2658,(R Z7381 u116 116),Z2658,Z2658⟩,Z3737⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R (R Z4445 u32 32) u96 96),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z956,(R Z5311 u127 127),Z956,Z956⟩,⟨(R Z2053 u36 36),Z6723,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R (R Z2929 u104 104) u116 116),Z7779,(R (R Z2929 u104 104) u116 116),(R (R Z2929 u104 104) u116 116)⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R Z4829 u32 32) u76 76) u96 96),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1171 71),Z5506,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2248,Z6928,Z2248,Z2248⟩,(R u126 Z3205 126)⟩,⟨⟨Z553,(R (R Z4966 u32 32) u96 96),Z553,Z553⟩,⟨(R (R Z1499 u89 89) u125 125),(R (R (R Z5646 u32 32) u96 96) u127 127),(R (R Z1499 u89 89) u125 125),(R (R Z1499 u89 89) u125 125)⟩,⟨Z2465,Z7198,Z2465,Z2465⟩,Z3531⟩,⟨⟨(R u71 Z740 71),Z5150,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1787 u36 36),Z5797,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2681,Z7441,Z2681,Z2681⟩,Z3786⟩⟩,⟨⟨⟨(R Z166 u36 36),(R Z4741 u76 76),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R u28 Z988 28),Z5376,(R u28 Z988 28),(R u28 Z988 28)⟩,⟨Z2157,Z6784,Z2157,Z2157⟩,⟨(R u121 Z2961 121),(R (R Z7825 u104 104) u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4861 u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1230 u96 96),Z5575,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R u100 Z2285 100),(R Z7030 u104 104),(R u100 Z2285 100),(R u100 Z2285 100)⟩,Z3322⟩,⟨⟨Z620,Z5006,Z620,Z620⟩,⟨Z1568,(R Z5727 u109 109),Z1568,Z1568⟩,⟨(R u57 Z2509 57),(R Z7260 u104 104),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3606⟩,⟨⟨(R (R Z805 u76 76) u96 96),Z5198,(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨(R u100 Z1859 100),(R (R Z5827 u109 109) u127 127),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R (R u117 Z2770 117) u125 125),(R (R Z7481 u104 104) u116 116),(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3881,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u82 Z901 82),Z5262,(R u82 Z901 82),(R u82 Z901 82)⟩,⟨Z1931,(R Z5862 u127 127),Z1931,Z1931⟩,⟨Z2830,Z7615,Z2830,Z2830⟩⟩,⟨⟨(R Z297 u69 69),(R (R Z4776 u76 76) u109 109),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R Z1098 u18 18),(R (R Z5438 u32 32) u96 96),(R Z1098 u18 18),(R Z1098 u18 18)⟩,⟨Z2210,(R (R Z6876 u104 104) u116 116),Z2210,Z2210⟩,(R u121 Z3046 121)⟩,⟨⟨Z486,(R Z4886 u76 76),Z486,Z486⟩,⟨Z1386,(R (R Z5612 u32 32) u96 96),Z1386,Z1386⟩,⟨(R u126 Z2388 126),Z7078,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3413⟩,⟨⟨Z678,Z5045,Z678,Z678⟩,⟨(R u65 Z1695 65),Z5759,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2620,Z7294,Z2620,Z2620⟩,Z3707⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4263 u32 32) u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z924,(R Z5290 u109 109),Z924,Z924⟩,⟨(R u7 Z1995 7),Z6313,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2885,(R Z7723 u104 104),Z2885,Z2885⟩⟩,⟨⟨(R u71 Z327 71),(R Z4804 u76 76),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1141 7),(R Z5480 u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2234,(R Z6899 u116 116),Z2234,Z2234⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨Z535,Z4921,Z535,Z535⟩,⟨(R (R u28 Z1415 28) u32 32),(R (R (R (R Z5631 u32 32) u96 96) u109 109) u127 127),(R (R u28 Z1415 28) u32 32),(R (R u28 Z1415 28) u32 32)⟩,⟨Z2432,(R Z7168 u116 116),Z2432,Z2432⟩,Z3471⟩,⟨⟨(R u7 Z710 7),(R (R Z5118 u32 32) u96 96),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u100 Z1749 100),(R Z5778 u127 127),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R Z2662 u116 116),(R Z7395 u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3757⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4451 u32 32) u96 96),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z966,(R (R Z5341 u32 32) u96 96),Z966,Z966⟩,⟨(R u57 Z2086 57),Z6731,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2939 57),(R Z7785 u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z343 7),(R (R (R Z4833 u32 32) u76 76) u96 96),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1182,(R (R Z5511 u32 32) u96 96),Z1182,Z1182⟩,⟨Z2255,Z6942,Z2255,Z2255⟩,(R u126 (R Z3210 u125 125) 126)⟩,⟨⟨Z557,(R (R Z4981 u32 32) u96 96),Z557,Z557⟩,⟨(R u62 Z1510 62),(R Z5709 u109 109),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2486,Z7218,Z2486,Z2486⟩,Z3547⟩,⟨⟨(R u71 Z748 71),Z5163,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1791,(R Z5806 u127 127),Z1791,Z1791⟩,⟨(R Z2692 u36 36),Z7454,(R Z2692 u36 36),(R Z2692 u36 36)⟩,Z3799⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4746 u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u82 Z999 82),(R Z5382 u109 109),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨Z2162,Z6807,Z2162,Z2162⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7830 u116 116),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4866 u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1239 57),Z5584,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2318,(R Z7036 u116 116),Z2318,Z2318⟩,Z3337⟩,⟨⟨Z631,(R Z5011 u127 127),Z631,Z631⟩,⟨Z1579,Z5735,Z1579,Z1579⟩,⟨(R u121 Z2542 121),Z7266,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3613⟩,⟨⟨(R (R Z809 u76 76) u96 96),Z5229,(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,⟨(R (R u100 Z1868 100) u116 116),(R (R Z5836 u109 109) u127 127),(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,⟨(R u62 Z2786 62),(R Z7486 u116 116),(R u62 Z2786 62),(R u62 Z2786 62)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z3979 u76 76),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u82 Z905 82),(R Z5267 u127 127),(R u82 Z905 82),(R u82 Z905 82)⟩,⟨(R Z1971 u104 104),(R Z5872 u127 127),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R Z2848 u53 53),Z7631,(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4782 u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1106,Z5454,Z1106,Z1106⟩,⟨Z2219,Z6885,Z2219,Z2219⟩,(R u121 Z3059 121)⟩,⟨⟨(R Z490 u76 76),(R Z4891 u76 76),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R (R Z1390 u89 89) u92 92),(R (R (R Z5617 u32 32) u96 96) u109 109),(R (R Z1390 u89 89) u92 92),(R (R Z1390 u89 89) u92 92)⟩,⟨(R u126 Z2394 126),Z7119,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3427⟩,⟨⟨Z685,Z5054,Z685,Z685⟩,⟨(R u65 Z1703 65),(R Z5763 u109 109),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2634,Z7303,Z2634,Z2634⟩,Z3713⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4359,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z940,Z5296,Z940,Z940⟩,⟨(R u71 Z2018 71),(R Z6343 u116 116),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z2899 u64 64),(R Z7728 u116 116),(R Z2899 u64 64),(R Z2899 u64 64)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4808 u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1148 7),(R Z5493 u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2238,Z6911,Z2238,Z2238⟩,(R u62 Z3192 62)⟩,⟨⟨(R Z543 u76 76),Z4934,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1461,(R (R Z5636 u32 32) u96 96),Z1461,Z1461⟩,⟨(R (R Z2450 u109 109) u127 127),Z7184,(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,Z3500⟩,⟨⟨(R u7 Z719 7),(R (R Z5122 u32 32) u96 96),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u100 Z1753 100),Z5786,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2667,Z7417,Z2667,Z2667⟩,Z3762⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z4466 u32 32) u96 96) u127 127),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z970,(R (R Z5345 u32 32) u96 96),Z970,Z970⟩,⟨(R u121 Z2117 121),Z6744,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2945 57),Z7791,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4851 u76 76) u109 109),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1205,(R (R Z5516 u32 32) u96 96),Z1205,Z1205⟩,⟨(R Z2267 u36 36),Z7001,(R Z2267 u36 36),(R Z2267 u36 36)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u28 Z562 28),(R (R Z4985 u32 32) u96 96),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R u126 Z1533 126),Z5714,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2499,(R Z7225 u116 116),Z2499,Z2499⟩,Z3570⟩,⟨⟨Z758,Z5178,Z758,Z758⟩,⟨(R u100 Z1796 100),(R Z5815 u127 127),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u117 Z2755 117),(R Z7459 u116 116),(R u117 Z2755 117),(R u117 Z2755 117)⟩,Z3824⟩⟩,⟨⟨⟨Z247,(R (R (R Z4755 u32 32) u76 76) u96 96),Z247,Z247⟩,⟨Z1023,(R Z5390 u109 109),Z1023,Z1023⟩,⟨Z2175,(R Z6816 u116 116),Z2175,Z2175⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7837,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z440,(R Z4870 u76 76),Z440,Z440⟩,⟨(R u28 Z1291 28),(R (R Z5599 u32 32) u96 96),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2348,Z7049,Z2348,Z2348⟩,Z3355⟩,⟨⟨(R (R Z649 u69 69) u109 109),Z5018,(R (R Z649 u69 69) u109 109),(R (R Z649 u69 69) u109 109)⟩,⟨(R (R Z1601 u96 96) u127 127),Z5740,(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7276 u116 116),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3645⟩,⟨⟨(R u82 (R u65 Z840 65) 82),(R (R Z5236 u32 32) u96 96),(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨Z1873,(R Z5842 u127 127),Z1873,Z1873⟩,⟨(R u62 Z2792 62),Z7579,(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z3999 u32 32) u76 76) u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u82 Z910 82),Z5275,(R u82 Z910 82),(R u82 Z910 82)⟩,⟨Z1977,Z6041,Z1977,Z1977⟩,⟨(R u117 Z2854 117),(R Z7683 u116 116),(R u117 Z2854 117),(R u117 Z2854 117)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4790 u76 76),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u82 Z1114 82),Z5466,(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨Z2223,Z6890,Z2223,Z2223⟩,(R u28 Z3091 28)⟩,⟨⟨Z503,(R Z4896 u76 76),Z503,Z503⟩,⟨(R u28 Z1398 28),(R (R Z5622 u32 32) u96 96),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2404,Z7141,Z2404,Z2404⟩,Z3445⟩,⟨⟨Z699,Z5070,Z699,Z699⟩,⟨Z1720,Z5768,Z1720,Z1720⟩,⟨Z2652,Z7362,Z2652,Z2652⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4430 u32 32) u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z945,Z5301,Z945,Z945⟩,⟨(R u71 Z2023 71),(R Z6695 u116 116),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z2925 u104 104) u116 116),(R Z7732 u116 116),(R (R Z2925 u104 104) u116 116),(R (R Z2925 u104 104) u116 116)⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4813 u32 32) u76 76) u96 96),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1163 71),(R Z5498 u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2242,Z6920,Z2242,Z2242⟩,(R u126 Z3201 126)⟩,⟨⟨(R u28 Z549 28),Z4949,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨Z1487,(R (R Z5641 u32 32) u96 96),Z1487,Z1487⟩,⟨Z2454,Z7191,Z2454,Z2454⟩,Z3506⟩,⟨⟨(R u7 Z725 7),Z5138,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1758,(R Z5791 u109 109),Z1758,Z1758⟩,⟨Z2673,(R Z7421 u116 116),Z2673,Z2673⟩,Z3778⟩⟩,⟨⟨⟨Z162,Z4667,Z162,Z162⟩,⟨(R u28 Z978 28),(R (R Z5350 u32 32) u96 96),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R Z2131 u109 109),Z6761,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u121 Z2949 121),(R Z7796 u116 116),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R Z386 u104 104),(R Z4857 u76 76),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨Z1220,(R Z5541 u127 127),Z1220,Z1220⟩,⟨Z2274,(R Z7007 u116 116),Z2274,Z2274⟩,(R u126 Z3302 126)⟩,⟨⟨(R u28 Z566 28),(R (R (R Z4990 u32 32) u96 96) u127 127),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u126 Z1545 126),Z5718,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R Z2504 u104 104),Z7244,(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3591⟩,⟨⟨Z780,Z5185,Z780,Z780⟩,⟨Z1817,(R Z5821 u109 109),Z1817,Z1817⟩,⟨(R u117 Z2764 117),(R Z7472 u116 116),(R u117 Z2764 117),(R u117 Z2764 117)⟩,Z3828⟩⟩,⟨⟨⟨Z270,(R Z4766 u76 76),Z270,Z270⟩,⟨(R u117 Z1064 117),(R (R Z5418 u32 32) u96 96),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2186,(R Z6837 u116 116),Z2186,Z2186⟩,⟨(R u57 Z3020 57),(R Z7845 u104 104),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z459,(R (R Z4875 u76 76) u127 127),Z459,Z459⟩,⟨(R (R Z1337 u89 89) u92 92),(R (R Z5603 u32 32) u96 96),(R (R Z1337 u89 89) u92 92),(R (R Z1337 u89 89) u92 92)⟩,⟨(R u62 Z2358 62),Z7059,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3373⟩,⟨⟨Z653,(R Z5030 u109 109),Z653,Z653⟩,⟨(R Z1605 u127 127),Z5745,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R Z2582 u18 18),(R Z7283 u104 104),(R Z2582 u18 18),(R Z2582 u18 18)⟩,Z3663⟩,⟨⟨(R u65 Z853 65),(R (R Z5241 u32 32) u96 96),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1897 u53 53),Z5850,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u126 (R u117 Z2807 117) 126),Z7587,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3878,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u82 Z895 82),Z5258,(R u82 Z895 82),(R u82 Z895 82)⟩,⟨Z1924,(R Z5856 u127 127),Z1924,Z1924⟩,⟨(R u126 Z2816 126),(R Z7603 u116 116),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z293,(R Z4773 u76 76),Z293,Z293⟩,⟨Z1079,(R (R (R Z5435 u32 32) u96 96) u109 109),Z1079,Z1079⟩,⟨Z2196,(R Z6858 u104 104),Z2196,Z2196⟩,⟨(R u57 Z3031 57),(R Z7851 u116 116),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z483,(R (R (R Z4882 u76 76) u109 109) u127 127),Z483,Z483⟩,⟨Z1358,(R (R (R Z5609 u32 32) u96 96) u109 109),Z1358,Z1358⟩,⟨(R u62 Z2367 62),Z7075,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3386⟩,⟨⟨Z664,Z5039,Z664,Z664⟩,⟨(R u65 Z1689 65),Z5755,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2607 u116 116),(R Z7290 u116 116),(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3691⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z4202 u32 32) u96 96),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u82 Z915 82),(R Z5284 u127 127),(R u82 Z915 82),(R u82 Z915 82)⟩,⟨(R u7 Z1990 7),(R Z6095 u116 116),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z2876 u127 127),(R Z7716 u116 116),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z4800 u32 32) u76 76) u96 96),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1135 7),Z5475,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2230,(R Z6896 u104 104),Z2230,Z2230⟩,(R (R Z3121 u92 92) u116 116)⟩,⟨⟨Z519,(R (R Z4908 u32 32) u96 96),Z519,Z519⟩,⟨(R u28 Z1409 28),(R (R (R Z5627 u32 32) u96 96) u109 109),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2418,(R Z7158 u104 104),Z2418,Z2418⟩,Z3458⟩,⟨⟨Z704,(R Z5114 u127 127),Z704,Z704⟩,⟨Z1743,Z5774,Z1743,Z1743⟩,⟨Z2659,(R (R Z7390 u104 104) u116 116),Z2659,Z2659⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4446 u32 32) u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z958,(R Z5312 u127 127),Z958,Z958⟩,⟨(R Z2055 u36 36),Z6725,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R (R Z2930 u104 104) u116 116),(R Z7780 u116 116),(R (R Z2930 u104 104) u116 116),(R (R Z2930 u104 104) u116 116)⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R (R Z4830 u32 32) u76 76) u96 96) u109 109),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1172 71),(R Z5507 u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2249,Z6933,Z2249,Z2249⟩,(R u126 Z3207 126)⟩,⟨⟨(R u28 Z554 28),Z4977,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨Z1500,(R (R Z5650 u32 32) u96 96),Z1500,Z1500⟩,⟨Z2472,Z7199,Z2472,Z2472⟩,Z3534⟩,⟨⟨(R u71 Z742 71),Z5152,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1788 u36 36),Z5799,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2684,(R Z7442 u116 116),Z2684,Z2684⟩,Z3787⟩⟩,⟨⟨⟨(R u100 Z183 100),(R Z4742 u76 76),(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z989,Z5377,Z989,Z989⟩,⟨Z2159,Z6789,Z2159,Z2159⟩,⟨(R (R u121 (R Z2964 u89 89) 121) u125 125),Z7827,(R (R u121 (R Z2964 u89 89) 121) u125 125),(R (R u121 (R Z2964 u89 89) 121) u125 125)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4862 u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1232 u96 96),(R Z5576 u127 127),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R Z2291 u76 76),Z7031,(R Z2291 u76 76),(R Z2291 u76 76)⟩,Z3326⟩,⟨⟨Z621,Z5007,Z621,Z621⟩,⟨Z1569,(R Z5730 u109 109),Z1569,Z1569⟩,⟨(R u121 Z2535 121),Z7261,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3609⟩,⟨⟨(R Z806 u76 76),(R (R Z5209 u32 32) u96 96),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R (R (R u100 Z1865 100) u104 104) u116 116),(R Z5830 u109 109),(R (R (R u100 Z1865 100) u104 104) u116 116),(R (R (R u100 Z1865 100) u104 104) u116 116)⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z7482 u104 104),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3882,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u82 Z902 82),Z5263,(R u82 Z902 82),(R u82 Z902 82)⟩,⟨Z1937,Z5866,Z1937,Z1937⟩,⟨Z2832,(R (R Z7625 u104 104) u116 116),Z2832,Z2832⟩⟩,⟨⟨(R Z298 u69 69),(R Z4777 u76 76),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R Z1101 u18 18),(R (R Z5440 u32 32) u96 96),(R Z1101 u18 18),(R Z1101 u18 18)⟩,⟨Z2212,(R Z6879 u116 116),Z2212,Z2212⟩,(R u121 Z3047 121)⟩,⟨⟨(R Z487 u76 76),(R Z4887 u76 76),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1387,(R (R Z5614 u32 32) u96 96),Z1387,Z1387⟩,⟨(R u126 Z2390 126),Z7079,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3422⟩,⟨⟨Z679,(R Z5046 u127 127),Z679,Z679⟩,⟨(R u65 Z1698 65),(R Z5760 u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2623,Z7298,Z2623,Z2623⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4317 u32 32) u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z926,(R (R Z5291 u109 109) u127 127),Z926,Z926⟩,⟨(R u7 Z1996 7),Z6315,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2888,(R Z7724 u104 104),Z2888,Z2888⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4805 u76 76) u109 109),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1143 7),(R Z5486 u109 109),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2235,Z6900,Z2235,Z2235⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨Z538,(R (R Z4924 u32 32) u96 96),Z538,Z538⟩,⟨(R (R u28 Z1419 28) u32 32),(R (R Z5632 u32 32) u96 96),(R (R u28 Z1419 28) u32 32),(R (R u28 Z1419 28) u32 32)⟩,⟨Z2434,Z7177,Z2434,Z2434⟩,Z3472⟩,⟨⟨(R u7 Z713 7),(R (R (R Z5119 u32 32) u96 96) u109 109),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u100 Z1750 100),Z5780,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R Z2663 u116 116),Z7412,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3758⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4457 u32 32) u96 96),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z967,(R (R Z5342 u32 32) u96 96),Z967,Z967⟩,⟨(R u57 Z2089 57),Z6732,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2940 57),(R Z7787 u104 104),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R Z4835 u32 32) u76 76) u96 96),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1195,(R (R Z5512 u32 32) u96 96),Z1195,Z1195⟩,⟨Z2258,Z6943,Z2258,Z2258⟩,Z3231⟩,⟨⟨(R u28 Z558 28),(R (R Z4982 u32 32) u96 96),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u62 Z1518 62),Z5710,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2487,Z7220,Z2487,Z2487⟩,Z3550⟩,⟨⟨(R u71 Z749 71),(R Z5164 u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u100 Z1792 100),Z5809,(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨(R u117 Z2748 117),(R Z7456 u104 104),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3800⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4748 u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1002,Z5383,Z1002,Z1002⟩,⟨Z2164,Z6809,Z2164,Z2164⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7831,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4867 u76 76) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1242 57),(R Z5585 u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2319,Z7038,Z2319,Z2319⟩,Z3351⟩,⟨⟨Z637,Z5014,Z637,Z637⟩,⟨Z1590,Z5736,Z1590,Z1590⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7267 u104 104),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3620⟩,⟨⟨(R (R Z810 u76 76) u96 96),Z5232,(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨(R (R (R u100 Z1869 100) u104 104) u116 116),(R (R Z5837 u109 109) u127 127),(R (R (R u100 Z1869 100) u104 104) u116 116),(R (R (R u100 Z1869 100) u104 104) u116 116)⟩,⟨(R u62 Z2787 62),Z7487,(R u62 Z2787 62),(R u62 Z2787 62)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z3990 u76 76),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u82 Z906 82),Z5270,(R u82 Z906 82),(R u82 Z906 82)⟩,⟨(R Z1974 u104 104),Z6029,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2850,(R Z7658 u116 116),Z2850,Z2850⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4783 u76 76) u127 127),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u82 Z1107 82),(R Z5463 u127 127),(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨Z2220,Z6886,Z2220,Z2220⟩,(R u121 Z3060 121)⟩,⟨⟨(R Z492 u76 76),(R Z4892 u76 76),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R (R Z1391 u89 89) u92 92),(R (R Z5618 u32 32) u96 96),(R (R Z1391 u89 89) u92 92),(R (R Z1391 u89 89) u92 92)⟩,⟨(R Z2396 u109 109),Z7137,(R Z2396 u109 109),(R Z2396 u109 109)⟩,Z3428⟩,⟨⟨Z689,(R Z5056 u127 127),Z689,Z689⟩,⟨(R u65 Z1704 65),(R Z5765 u109 109),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2635,Z7304,Z2635,Z2635⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4369 u32 32) u96 96),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z941,(R Z5297 u127 127),Z941,Z941⟩,⟨(R u71 Z2019 71),Z6521,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z2900 u64 64),Z7729,(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4810 u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1149 7),Z5494,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2239,(R Z6912 u104 104),Z2239,Z2239⟩,(R u62 Z3193 62)⟩,⟨⟨(R Z544 u76 76),Z4935,(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1470,(R (R (R Z5637 u32 32) u96 96) u127 127),Z1470,Z1470⟩,⟨(R (R Z2451 u109 109) u127 127),Z7185,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,Z3501⟩,⟨⟨(R u7 Z720 7),(R (R Z5124 u32 32) u96 96),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u100 Z1754 100),(R Z5787 u127 127),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2668,(R Z7418 u104 104),Z2668,Z2668⟩,Z3763⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4590 u109 109),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u28 Z975 28),(R (R Z5346 u32 32) u96 96),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u121 Z2119 121),Z6749,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2946 57),(R Z7792 u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4853 u76 76),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1206 u32 32),(R (R Z5518 u32 32) u96 96),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2269,Z7003,Z2269,Z2269⟩,(R Z3235 u64 64)⟩,⟨⟨(R u28 Z563 28),(R (R Z4986 u32 32) u96 96),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u126 Z1535 126),Z5715,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2501 u104 104),(R Z7236 u116 116),(R Z2501 u104 104),(R Z2501 u104 104)⟩,Z3585⟩,⟨⟨Z771,Z5180,Z771,Z771⟩,⟨(R u100 Z1797 100),(R Z5816 u127 127),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u117 Z2757 117),(R Z7466 u116 116),(R u117 Z2757 117),(R u117 Z2757 117)⟩,Z3825⟩⟩,⟨⟨⟨Z267,(R Z4758 u76 76),Z267,Z267⟩,⟨(R Z1046 u53 53),(R (R Z5396 u109 109) u127 127),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z2177,Z6817,Z2177,Z2177⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7838 u116 116),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z452,(R Z4871 u76 76),Z452,Z452⟩,⟨(R u28 Z1300 28),(R (R (R Z5600 u32 32) u96 96) u109 109),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨(R u62 Z2351 62),Z7050,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3357⟩,⟨⟨(R (R Z650 u69 69) u109 109),Z5019,(R (R Z650 u69 69) u109 109),(R (R Z650 u69 69) u109 109)⟩,⟨(R (R Z1602 u96 96) u127 127),Z5741,(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7277,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3647⟩,⟨⟨(R u82 (R u65 Z843 65) 82),(R (R Z5237 u32 32) u96 96),(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨Z1893,Z5844,Z1893,Z1893⟩,⟨(R u126 (R u117 Z2800 117) 126),(R Z7583 u104 104),(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4030 u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u82 Z911 82),(R Z5277 u109 109),(R u82 Z911 82),(R u82 Z911 82)⟩,⟨(R u7 Z1981 7),Z6043,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u117 Z2855 117),(R Z7685 u116 116),(R u117 Z2855 117),(R u117 Z2855 117)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4793 u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u82 Z1119 82),Z5467,(R u82 Z1119 82),(R u82 Z1119 82)⟩,⟨Z2224,Z6892,Z2224,Z2224⟩,(R Z3092 u64 64)⟩,⟨⟨Z514,(R (R Z4897 u76 76) u127 127),Z514,Z514⟩,⟨(R u28 Z1402 28),(R (R Z5623 u32 32) u96 96),(R u28 Z1402 28),(R u28 Z1402 28)⟩,⟨Z2407,(R Z7143 u116 116),Z2407,Z2407⟩,Z3446⟩,⟨⟨Z700,Z5071,Z700,Z700⟩,⟨Z1729,Z5769,Z1729,Z1729⟩,⟨Z2655,Z7366,Z2655,Z2655⟩,Z3732⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4434 u32 32) u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z948,(R Z5302 u127 127),Z948,Z948⟩,⟨(R Z2024 u104 104),Z6713,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R Z2926 u116 116),Z7773,(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4824 u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1165 71),Z5500,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2243,Z6923,Z2243,Z2243⟩,(R u126 Z3202 126)⟩,⟨⟨Z550,(R (R Z4953 u32 32) u96 96),Z550,Z550⟩,⟨(R (R Z1495 u89 89) u125 125),(R (R (R Z5642 u32 32) u96 96) u127 127),(R (R Z1495 u89 89) u125 125),(R (R Z1495 u89 89) u125 125)⟩,⟨Z2459,Z7193,Z2459,Z2459⟩,Z3519⟩,⟨⟨(R u71 Z733 71),Z5141,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1763,(R Z5794 u109 109),Z1763,Z1763⟩,⟨Z2675,Z7435,Z2675,Z2675⟩,Z3780⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4733 u76 76),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u28 Z979 28),(R (R (R Z5351 u32 32) u96 96) u127 127),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨Z2136,(R Z6762 u116 116),Z2136,Z2136⟩,⟨(R u121 Z2951 121),(R Z7815 u116 116),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z387,(R (R Z4858 u76 76) u127 127),Z387,Z387⟩,⟨Z1221,(R Z5560 u109 109),Z1221,Z1221⟩,⟨(R u100 Z2276 100),Z7016,(R u100 Z2276 100),(R u100 Z2276 100)⟩,(R u126 Z3304 126)⟩,⟨⟨Z599,Z5002,Z599,Z599⟩,⟨(R u126 Z1546 126),(R Z5724 u127 127),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2505 u104 104),Z7245,(R Z2505 u104 104),(R Z2505 u104 104)⟩,Z3593⟩,⟨⟨(R Z783 u32 32),Z5190,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u100 Z1846 100),(R Z5823 u109 109),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R (R u117 Z2766 117) u125 125),(R Z7474 u104 104),(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩,Z3829⟩⟩,⟨⟨⟨Z287,(R Z4768 u76 76),Z287,Z287⟩,⟨(R u117 Z1067 117),(R Z5430 u127 127),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2187,Z6852,Z2187,Z2187⟩,⟨(R u57 Z3021 57),(R (R Z7846 u104 104) u116 116),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z461,(R (R Z4876 u76 76) u109 109),Z461,Z461⟩,⟨Z1341,(R (R Z5605 u32 32) u96 96),Z1341,Z1341⟩,⟨(R u62 Z2360 62),Z7061,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3376⟩,⟨⟨Z654,(R Z5033 u109 109),Z654,Z654⟩,⟨Z1659,Z5750,Z1659,Z1659⟩,⟨(R Z2585 u18 18),(R (R Z7285 u104 104) u116 116),(R Z2585 u18 18),(R Z2585 u18 18)⟩,Z3668⟩,⟨⟨(R u65 Z856 65),(R (R Z5242 u32 32) u96 96),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u117 Z1900 117),(R Z5851 u127 127),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u126 Z2809 126),Z7598,(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3879,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u82 Z897 82),(R Z5260 u109 109),(R u82 Z897 82),(R u82 Z897 82)⟩,⟨Z1925,Z5860,Z1925,Z1925⟩,⟨(R u126 Z2818 126),Z7604,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R Z294 u69 69),(R Z4774 u76 76),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1090,(R (R Z5436 u32 32) u96 96),Z1090,Z1090⟩,⟨Z2198,Z6868,Z2198,Z2198⟩,⟨(R u57 Z3032 57),(R Z7852 u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z484,(R Z4883 u76 76),Z484,Z484⟩,⟨Z1384,(R (R Z5610 u32 32) u96 96),Z1384,Z1384⟩,⟨(R u62 Z2368 62),Z7076,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3388⟩,⟨⟨Z675,Z5040,Z675,Z675⟩,⟨(R u65 Z1692 65),Z5756,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2613,Z7291,Z2613,Z2613⟩,Z3694⟩⟩,⟨⟨⟨Z35,(R (R Z4261 u32 32) u96 96),Z35,Z35⟩,⟨(R u82 Z916 82),(R Z5286 u109 109),(R u82 Z916 82),(R u82 Z916 82)⟩,⟨(R u7 Z1992 7),Z6111,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2878,Z7717,Z2878,Z2878⟩⟩,⟨⟨(R u71 Z321 71),(R Z4802 u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1137 7),Z5476,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2232,Z6897,Z2232,Z2232⟩,(R (R Z3123 u92 92) u116 116)⟩,⟨⟨Z531,Z4918,Z531,Z531⟩,⟨(R u28 Z1410 28),(R (R (R Z5629 u32 32) u96 96) u109 109),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨Z2423,(R Z7163 u104 104),Z2423,Z2423⟩,Z3469⟩,⟨⟨Z705,(R (R Z5116 u32 32) u96 96),Z705,Z705⟩,⟨Z1744,Z5776,Z1744,Z1744⟩,⟨(R Z2660 u116 116),Z7392,(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3754⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R (R Z4447 u32 32) u96 96),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨Z961,(R (R Z5314 u32 32) u96 96),Z961,Z961⟩,⟨(R Z2056 u36 36),(R Z6726 u104 104),(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨(R u57 Z2933 57),Z7781,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u7 Z341 7),(R (R (R Z4831 u32 32) u76 76) u96 96),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1174 71),(R Z5508 u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2252,Z6937,Z2252,Z2252⟩,(R u126 Z3208 126)⟩,⟨⟨Z555,(R Z4978 u127 127),Z555,Z555⟩,⟨(R u62 Z1507 62),(R (R (R Z5651 u32 32) u96 96) u127 127),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R Z2475 u64 64),(R Z7200 u116 116),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3545⟩,⟨⟨(R u71 Z745 71),Z5155,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1789 u36 36),Z5800,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z2687 u36 36),Z7443,(R Z2687 u36 36),(R Z2687 u36 36)⟩,Z3789⟩⟩,⟨⟨⟨(R u100 Z186 100),(R Z4744 u76 76),(R u100 Z186 100),(R u100 Z186 100)⟩,⟨(R u28 Z990 28),Z5379,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨Z2160,Z6790,Z2160,Z2160⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7828 u116 116),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4863 u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1233 u96 96),Z5579,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2310,(R Z7032 u116 116),Z2310,Z2310⟩,Z3328⟩,⟨⟨Z625,Z5009,Z625,Z625⟩,⟨(R Z1574 u32 32),(R (R Z5731 u109 109) u127 127),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7262,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3610⟩,⟨⟨(R (R Z807 u76 76) u96 96),(R Z5221 u127 127),(R (R Z807 u76 76) u96 96),(R (R Z807 u76 76) u96 96)⟩,⟨(R (R u100 Z1866 100) u104 104),(R (R Z5831 u109 109) u127 127),(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨Z2772,Z7483,Z2772,Z2772⟩,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3883,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u82 Z903 82),Z5265,(R u82 Z903 82),(R u82 Z903 82)⟩,⟨Z1955,(R Z5867 u127 127),Z1955,Z1955⟩,⟨Z2833,(R Z7628 u116 116),Z2833,Z2833⟩⟩,⟨⟨(R u7 Z304 7),(R Z4778 u76 76),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1102 u18 18),(R (R Z5441 u32 32) u96 96),(R Z1102 u18 18),(R Z1102 u18 18)⟩,⟨Z2215,(R Z6881 u116 116),Z2215,Z2215⟩,(R u121 Z3048 121)⟩,⟨⟨(R Z488 u76 76),(R (R Z4888 u76 76) u127 127),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R Z1388 u89 89) u92 92),(R (R Z5615 u32 32) u96 96),(R (R Z1388 u89 89) u92 92),(R (R Z1388 u89 89) u92 92)⟩,⟨(R u126 Z2391 126),(R Z7080 u116 116),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3424⟩,⟨⟨Z680,Z5049,Z680,Z680⟩,⟨(R u65 Z1700 65),(R Z5761 u109 109),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2625,Z7300,Z2625,Z2625⟩,Z3710⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4318 u32 32) u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z935,Z5292,Z935,Z935⟩,⟨(R u7 Z1997 7),Z6337,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2890,(R (R Z7725 u104 104) u116 116),Z2890,Z2890⟩⟩,⟨⟨(R u71 Z329 71),(R Z4806 u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1145 7),Z5488,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2236,Z6906,Z2236,Z2236⟩,(R u62 Z3182 62)⟩,⟨⟨(R Z540 u76 76),Z4927,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1447,(R (R Z5633 u32 32) u96 96),Z1447,Z1447⟩,⟨(R (R Z2448 u109 109) u127 127),Z7179,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,Z3475⟩,⟨⟨(R u7 Z714 7),(R (R Z5120 u32 32) u96 96),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u100 Z1751 100),Z5781,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R Z2664 u116 116),Z7415,(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3759⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4461 u32 32) u96 96),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z968,(R (R Z5343 u32 32) u96 96),Z968,Z968⟩,⟨(R u57 Z2095 57),Z6733,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2942 57),(R Z7788 u104 104),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u71 Z361 71),(R (R (R Z4836 u32 32) u76 76) u96 96),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1203 u32 32),(R (R Z5514 u32 32) u96 96),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2261,(R Z6944 u116 116),Z2261,Z2261⟩,(R Z3232 u64 64)⟩,⟨⟨Z559,(R (R (R Z4983 u32 32) u96 96) u109 109),Z559,Z559⟩,⟨(R u62 Z1519 62),Z5711,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨Z2490,Z7223,Z2490,Z2490⟩,Z3551⟩,⟨⟨(R u71 Z751 71),Z5176,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u100 Z1793 100),(R Z5810 u127 127),(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨(R u117 Z2749 117),Z7457,(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3818⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4749 u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u82 Z1008 82),Z5388,(R u82 Z1008 82),(R u82 Z1008 82)⟩,⟨Z2166,Z6811,Z2166,Z2166⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7832 u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4868 u76 76) u109 109),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1248 57),(R Z5586 u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2320,Z7042,Z2320,Z2320⟩,Z3352⟩,⟨⟨(R Z646 u69 69),Z5015,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨Z1591,(R Z5737 u127 127),Z1591,Z1591⟩,⟨(R u121 Z2547 121),(R Z7270 u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3642⟩,⟨⟨Z811,Z5233,Z811,Z811⟩,⟨(R (R (R u100 Z1870 100) u104 104) u116 116),Z5840,(R (R (R u100 Z1870 100) u104 104) u116 116),(R (R (R u100 Z1870 100) u104 104) u116 116)⟩,⟨(R u62 Z2789 62),(R Z7488 u116 116),(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z3997 u32 32) u76 76) u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u82 Z907 82),Z5271,(R u82 Z907 82),(R u82 Z907 82)⟩,⟨Z1975,Z6030,Z1975,Z1975⟩,⟨(R Z2851 u53 53),(R Z7671 u116 116),(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R u7 Z309 7),(R (R (R Z4786 u32 32) u76 76) u96 96),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u82 Z1108 82),Z5464,(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z2221,Z6888,Z2221,Z2221⟩,(R Z3069 u127 127)⟩,⟨⟨Z493,(R (R Z4893 u76 76) u127 127),Z493,Z493⟩,⟨(R u28 Z1396 28),(R (R Z5619 u32 32) u96 96),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨Z2401,Z7138,Z2401,Z2401⟩,Z3430⟩,⟨⟨Z691,(R (R Z5060 u32 32) u96 96),Z691,Z691⟩,⟨Z1706,(R Z5766 u109 109),Z1706,Z1706⟩,⟨Z2639,(R Z7305 u116 116),Z2639,Z2639⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4371 u32 32) u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z942,Z5298,Z942,Z942⟩,⟨(R u71 Z2021 71),(R Z6527 u116 116),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2908,(R Z7730 u116 116),Z2908,Z2908⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4811 u76 76),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u71 Z1158 71),Z5496,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2240,(R Z6915 u116 116),Z2240,Z2240⟩,(R (R u62 Z3194 62) u64 64)⟩,⟨⟨Z545,(R (R Z4939 u32 32) u96 96),Z545,Z545⟩,⟨Z1475,(R (R Z5638 u32 32) u96 96),Z1475,Z1475⟩,⟨(R Z2452 u127 127),(R Z7186 u116 116),(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3503⟩,⟨⟨(R u7 Z722 7),(R (R Z5125 u32 32) u96 96),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1755,(R Z5788 u127 127),Z1755,Z1755⟩,⟨Z2670,Z7419,Z2670,Z2670⟩,Z3775⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4619 u127 127),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z976,(R (R Z5347 u32 32) u96 96),Z976,Z976⟩,⟨(R u121 Z2123 121),Z6755,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2947 57),(R Z7794 u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4854 u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1207 u32 32),(R (R Z5519 u32 32) u96 96),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u100 Z2270 100),Z7005,(R u100 Z2270 100),(R u100 Z2270 100)⟩,Z3237⟩,⟨⟨Z564,(R (R Z4988 u32 32) u96 96),Z564,Z564⟩,⟨(R u126 Z1536 126),(R Z5716 u127 127),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R Z2502 u104 104),Z7239,(R Z2502 u104 104),(R Z2502 u104 104)⟩,Z3586⟩,⟨⟨Z776,Z5181,Z776,Z776⟩,⟨(R u100 Z1799 100),(R Z5817 u109 109),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u117 Z2758 117),Z7468,(R u117 Z2758 117),(R u117 Z2758 117)⟩,Z3826⟩⟩,⟨⟨⟨Z268,(R Z4761 u76 76),Z268,Z268⟩,⟨(R Z1049 u53 53),Z5401,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z2183,(R Z6834 u104 104),Z2183,Z2183⟩,⟨Z3018,(R Z7843 u104 104),Z3018,Z3018⟩⟩,⟨⟨Z453,(R Z4873 u76 76),Z453,Z453⟩,⟨(R Z1313 u18 18),(R (R Z5601 u32 32) u96 96),(R Z1313 u18 18),(R Z1313 u18 18)⟩,⟨(R u62 Z2354 62),(R Z7051 u116 116),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3359⟩,⟨⟨(R (R Z651 u69 69) u109 109),(R Z5020 u127 127),(R (R Z651 u69 69) u109 109),(R (R Z651 u69 69) u109 109)⟩,⟨(R (R Z1603 u96 96) u127 127),(R Z5742 u127 127),(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨Z2560,(R Z7278 u104 104),Z2560,Z2560⟩,Z3649⟩,⟨⟨(R u82 (R u65 Z847 65) 82),(R (R Z5238 u32 32) u96 96),(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨(R Z1894 u53 53),Z5845,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u126 (R u117 Z2803 117) 126),Z7584,(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4138 u32 32) u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u82 Z912 82),Z5280,(R u82 Z912 82),(R u82 Z912 82)⟩,⟨(R u7 Z1984 7),Z6059,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2857,Z7701,Z2857,Z2857⟩⟩,⟨⟨(R u7 Z316 7),(R Z4796 u76 76),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1126,Z5468,Z1126,Z1126⟩,⟨Z2225,Z6893,Z2225,Z2225⟩,Z3103⟩,⟨⟨Z515,(R Z4901 u76 76),Z515,Z515⟩,⟨(R u28 Z1403 28),(R (R (R Z5624 u32 32) u96 96) u127 127),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨Z2411,Z7144,Z2411,Z2411⟩,Z3449⟩,⟨⟨Z701,(R (R Z5075 u32 32) u96 96),Z701,Z701⟩,⟨(R u100 Z1739 100),Z5771,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2656,Z7367,Z2656,Z2656⟩,Z3733⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R (R Z4441 u32 32) u96 96),(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨Z950,Z5305,Z950,Z950⟩,⟨Z2044,Z6715,Z2044,Z2044⟩,⟨(R (R Z2927 u104 104) u116 116),(R Z7774 u116 116),(R (R Z2927 u104 104) u116 116),(R (R Z2927 u104 104) u116 116)⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4827 u32 32) u76 76) u96 96),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1167 71),Z5501,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2245,Z6925,Z2245,Z2245⟩,(R u126 Z3203 126)⟩,⟨⟨Z551,Z4956,Z551,Z551⟩,⟨(R (R Z1496 u89 89) u125 125),(R (R Z5644 u32 32) u96 96),(R (R Z1496 u89 89) u125 125),(R (R Z1496 u89 89) u125 125)⟩,⟨Z2461,Z7195,Z2461,Z2461⟩,Z3521⟩,⟨⟨(R u71 Z736 71),Z5145,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1765,(R (R Z5795 u109 109) u127 127),Z1765,Z1765⟩,⟨Z2677,(R Z7439 u104 104),Z2677,Z2677⟩,Z3782⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4734 u76 76),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z980,(R Z5365 u109 109),Z980,Z980⟩,⟨Z2138,Z6764,Z2138,Z2138⟩,⟨(R u121 Z2955 121),Z7819,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4859 u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1227,(R (R Z5565 u109 109) u127 127),Z1227,Z1227⟩,⟨(R u100 Z2279 100),(R Z7020 u116 116),(R u100 Z2279 100),(R u100 Z2279 100)⟩,(R (R Z3315 u96 96) u127 127)⟩,⟨⟨Z609,(R Z5004 u109 109),Z609,Z609⟩,⟨Z1553,(R Z5725 u109 109),Z1553,Z1553⟩,⟨(R Z2506 u104 104),(R Z7246 u116 116),(R Z2506 u104 104),(R Z2506 u104 104)⟩,Z3595⟩,⟨⟨Z788,(R Z5192 u127 127),Z788,Z788⟩,⟨(R u100 Z1848 100),(R Z5825 u109 109),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R (R u117 Z2767 117) u125 125),(R Z7477 u116 116),(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩,Z3830⟩⟩,⟨⟨⟨Z288,(R Z4769 u76 76),Z288,Z288⟩,⟨(R Z1070 u69 69),(R (R Z5432 u32 32) u96 96),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z2188,Z6853,Z2188,Z2188⟩,⟨(R u57 Z3022 57),(R Z7847 u104 104),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z472,(R (R Z4877 u76 76) u109 109),Z472,Z472⟩,⟨(R u28 Z1346 28),(R (R Z5606 u32 32) u96 96),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R u62 Z2362 62),Z7064,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3382⟩,⟨⟨Z655,(R Z5034 u109 109),Z655,Z655⟩,⟨(R u1 Z1663 1),(R Z5752 u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2586 u18 18),Z7287,(R Z2586 u18 18),(R Z2586 u18 18)⟩,Z3670⟩,⟨⟨(R u82 Z891 82),(R (R Z5244 u32 32) u96 96),(R u82 Z891 82),(R u82 Z891 82)⟩,⟨(R u117 Z1903 117),(R Z5852 u127 127),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u126 Z2812 126),(R Z7600 u104 104),(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3880,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u82 Z899 82),Z5261,(R u82 Z899 82),(R u82 Z899 82)⟩,⟨Z1928,(R Z5861 u127 127),Z1928,Z1928⟩,⟨Z2825,Z7614,Z2825,Z2825⟩⟩,⟨⟨(R Z296 u69 69),(R Z4775 u76 76),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1092,(R (R Z5437 u32 32) u96 96),Z1092,Z1092⟩,⟨Z2207,(R Z6869 u104 104),Z2207,Z2207⟩,(R u57 Z3034 57)⟩,⟨⟨Z485,(R Z4884 u76 76),Z485,Z485⟩,⟨Z1385,(R (R Z5611 u32 32) u96 96),Z1385,Z1385⟩,⟨(R u126 Z2386 126),(R Z7077 u104 104),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3390⟩,⟨⟨Z677,Z5044,Z677,Z677⟩,⟨(R u65 Z1694 65),Z5758,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2619,(R Z7292 u116 116),Z2619,Z2619⟩,Z3696⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4262 u32 32) u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z917,(R Z5289 u109 109),Z917,Z917⟩,⟨(R u7 Z1993 7),Z6175,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2884,Z7719,Z2884,Z2884⟩⟩,⟨⟨(R u71 Z322 71),(R Z4803 u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1139 7),Z5479,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2233,Z6898,Z2233,Z2233⟩,(R u62 (R u57 Z3125 57) 62)⟩,⟨⟨Z532,Z4919,Z532,Z532⟩,⟨(R u28 Z1414 28),(R (R (R Z5630 u32 32) u96 96) u109 109),(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨Z2426,(R (R Z7165 u104 104) u116 116),Z2426,Z2426⟩,Z3470⟩,⟨⟨(R u7 Z707 7),(R (R Z5117 u32 32) u96 96),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1746,Z5777,Z1746,Z1746⟩,⟨(R Z2661 u116 116),(R Z7393 u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3756⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4450 u32 32) u96 96),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z964,(R (R Z5327 u32 32) u96 96),Z964,Z964⟩,⟨Z2083,Z6727,Z2083,Z2083⟩,⟨(R u57 Z2938 57),Z7783,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R Z4832 u32 32) u76 76) u96 96),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1175 71),(R (R Z5510 u32 32) u96 96),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2254,Z6939,Z2254,Z2254⟩,(R u126 Z3209 126)⟩,⟨⟨(R u28 Z556 28),(R (R Z4980 u32 32) u96 96),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u62 Z1509 62),(R (R (R Z5652 u32 32) u96 96) u127 127),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R Z2477 u64 64),Z7201,(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3546⟩,⟨⟨(R u71 Z746 71),Z5158,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1790 u36 36),(R Z5801 u127 127),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R Z2691 u36 36),Z7453,(R Z2691 u36 36),(R Z2691 u36 36)⟩,Z3793⟩⟩,⟨⟨⟨(R Z188 u76 76),(R Z4745 u76 76),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u82 Z997 82),Z5380,(R u82 Z997 82),(R u82 Z997 82)⟩,⟨Z2161,(R Z6791 u116 116),Z2161,Z2161⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7829,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4865 u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1234 u96 96),(R Z5580 u127 127),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2316,(R Z7034 u116 116),Z2316,Z2316⟩,Z3335⟩,⟨⟨Z628,Z5010,Z628,Z628⟩,⟨(R Z1578 u32 32),Z5733,(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨(R u121 Z2541 121),(R Z7263 u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3611⟩,⟨⟨(R Z808 u96 96),(R (R Z5222 u32 32) u96 96),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R (R (R u100 Z1867 100) u104 104) u116 116),(R Z5835 u109 109),(R (R (R u100 Z1867 100) u104 104) u116 116),(R (R (R u100 Z1867 100) u104 104) u116 116)⟩,⟨(R u62 Z2783 62),(R Z7484 u116 116),(R u62 Z2783 62),(R u62 Z2783 62)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3885,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u82 Z904 82),Z5266,(R u82 Z904 82),(R u82 Z904 82)⟩,⟨Z1957,(R Z5868 u127 127),Z1957,Z1957⟩,⟨Z2842,(R Z7630 u116 116),Z2842,Z2842⟩⟩,⟨⟨(R u7 Z305 7),(R Z4781 u76 76),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u82 Z1103 82),(R (R (R Z5442 u32 32) u96 96) u127 127),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z2217,Z6884,Z2217,Z2217⟩,(R u121 Z3058 121)⟩,⟨⟨(R Z489 u76 76),(R Z4889 u76 76),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R (R Z1389 u89 89) u92 92),(R (R (R Z5616 u32 32) u96 96) u127 127),(R (R Z1389 u89 89) u92 92),(R (R Z1389 u89 89) u92 92)⟩,⟨(R u126 Z2393 126),Z7098,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3425⟩,⟨⟨Z683,(R Z5050 u127 127),Z683,Z683⟩,⟨(R u65 Z1701 65),(R Z5762 u109 109),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2632,(R Z7302 u104 104),Z2632,Z2632⟩,Z3712⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4319 u32 32) u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z938,Z5295,Z938,Z938⟩,⟨(R u71 Z2016 71),Z6339,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2897,Z7727,Z2897,Z2897⟩⟩,⟨⟨(R u71 Z330 71),(R Z4807 u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1146 7),Z5492,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2237,Z6909,Z2237,Z2237⟩,(R u62 Z3191 62)⟩,⟨⟨(R Z541 u76 76),Z4931,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1459,(R (R Z5635 u32 32) u96 96),Z1459,Z1459⟩,⟨(R Z2449 u109 109),(R Z7183 u104 104),(R Z2449 u109 109),(R Z2449 u109 109)⟩,Z3498⟩,⟨⟨(R u7 Z716 7),(R (R Z5121 u32 32) u96 96),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u100 Z1752 100),(R Z5782 u127 127),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2665,Z7416,Z2665,Z2665⟩,Z3760⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4462 u32 32) u96 96),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z969,(R (R (R Z5344 u32 32) u96 96) u109 109),Z969,Z969⟩,⟨(R u121 Z2112 121),Z6739,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z2943 57),(R (R Z7789 u104 104) u116 116),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 Z362 71),(R (R (R (R Z4837 u32 32) u76 76) u96 96) u127 127),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1204 u32 32),(R (R Z5515 u32 32) u96 96),(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨(R Z2264 u36 36),Z6991,(R Z2264 u36 36),(R Z2264 u36 36)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u28 Z560 28),(R (R Z4984 u32 32) u96 96),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u62 Z1520 62),Z5712,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2493,Z7224,Z2493,Z2493⟩,Z3566⟩,⟨⟨Z754,(R Z5177 u127 127),Z754,Z754⟩,⟨(R u100 Z1794 100),Z5814,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R u117 Z2752 117),Z7458,(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3823⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4750 u76 76) u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1021 u92 92) u116 116),(R Z5389 u127 127),(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,⟨Z2171,Z6814,Z2171,Z2171⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z7835 u104 104) u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R Z436 u89 89),(R Z4869 u76 76),(R Z436 u89 89),(R Z436 u89 89)⟩,⟨Z1288,(R (R Z5598 u32 32) u96 96),Z1288,Z1288⟩,⟨Z2321,Z7044,Z2321,Z2321⟩,Z3353⟩,⟨⟨(R (R Z647 u69 69) u109 109),Z5016,(R (R Z647 u69 69) u109 109),(R (R Z647 u69 69) u109 109)⟩,⟨(R Z1600 u96 96),Z5738,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R u121 Z2548 121),Z7274,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3644⟩,⟨⟨(R u1 Z823 1),(R Z5234 u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1871,Z5841,Z1871,Z1871⟩,⟨(R u62 Z2790 62),Z7569,(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z3998 u32 32) u76 76) u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u82 Z908 82),Z5274,(R u82 Z908 82),(R u82 Z908 82)⟩,⟨(R Z1976 u104 104),Z6031,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u117 Z2852 117),(R (R Z7680 u104 104) u116 116),(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4789 u76 76),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u82 Z1113 82),(R Z5465 u109 109),(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨Z2222,Z6889,Z2222,Z2222⟩,Z3071⟩,⟨⟨Z500,(R Z4895 u76 76),Z500,Z500⟩,⟨(R u28 Z1397 28),(R (R Z5620 u32 32) u96 96),(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨Z2402,(R Z7140 u104 104),Z2402,Z2402⟩,Z3443⟩,⟨⟨Z692,Z5062,Z692,Z692⟩,⟨Z1712,(R (R Z5767 u109 109) u127 127),Z1712,Z1712⟩,⟨Z2651,(R Z7341 u116 116),Z2651,Z2651⟩,Z3719⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R (R Z4426 u32 32) u96 96),(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨Z943,Z5300,Z943,Z943⟩,⟨(R u71 Z2022 71),(R Z6694 u116 116),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2913,Z7731,Z2913,Z2913⟩⟩,⟨⟨Z334,(R (R Z4812 u76 76) u127 127),Z334,Z334⟩,⟨(R u71 Z1161 71),Z5497,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2241,Z6919,Z2241,Z2241⟩,(R u126 Z3200 126)⟩,⟨⟨Z547,Z4946,Z547,Z547⟩,⟨Z1476,(R (R Z5640 u32 32) u96 96),Z1476,Z1476⟩,⟨(R (R Z2453 u109 109) u127 127),Z7189,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,Z3505⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5126 u32 32) u96 96) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1756,(R Z5790 u109 109),Z1756,Z1756⟩,⟨Z2671,Z7420,Z2671,Z2671⟩,Z3776⟩⟩,⟨⟨⟨Z141,(R (R Z4645 u109 109) u127 127),Z141,Z141⟩,⟨Z977,(R (R Z5349 u32 32) u96 96),Z977,Z977⟩,⟨(R u121 Z2125 121),Z6760,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2948 57),Z7795,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4856 u76 76),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1215,(R (R (R Z5520 u32 32) u96 96) u127 127),Z1215,Z1215⟩,⟨(R u100 Z2273 100),Z7006,(R u100 Z2273 100),(R u100 Z2273 100)⟩,(R u126 Z3301 126)⟩,⟨⟨(R u28 Z565 28),(R (R Z4989 u32 32) u96 96),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u126 Z1544 126),(R Z5717 u109 109),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2503,Z7242,Z2503,Z2503⟩,Z3589⟩,⟨⟨(R Z779 u32 32),Z5184,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1805,(R Z5818 u109 109),Z1805,Z1805⟩,⟨(R u117 Z2761 117),(R Z7469 u104 104),(R u117 Z2761 117),(R u117 Z2761 117)⟩,Z3827⟩⟩,⟨⟨⟨Z269,(R Z4765 u76 76),Z269,Z269⟩,⟨(R u117 Z1058 117),(R Z5402 u127 127),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2185,Z6835,Z2185,Z2185⟩,⟨(R u57 Z3019 57),(R (R Z7844 u104 104) u116 116),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z456,(R Z4874 u76 76),Z456,Z456⟩,⟨(R u82 Z1331 82),(R (R Z5602 u32 32) u96 96),(R u82 Z1331 82),(R u82 Z1331 82)⟩,⟨(R u62 Z2356 62),Z7055,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3372⟩,⟨⟨Z652,Z5027,Z652,Z652⟩,⟨(R (R Z1604 u96 96) u127 127),Z5744,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨Z2581,(R Z7281 u116 116),Z2581,Z2581⟩,Z3651⟩,⟨⟨(R u65 Z849 65),(R (R Z5240 u32 32) u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1895 u53 53),(R Z5846 u127 127),(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R u126 (R u117 Z2806 117) 126),(R Z7586 u116 116),(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4177,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u82 Z913 82),Z5282,(R u82 Z913 82),(R u82 Z913 82)⟩,⟨(R u7 Z1986 7),Z6067,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u117 Z2863 117),(R Z7703 u116 116),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4797 u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1129,Z5471,Z1129,Z1129⟩,⟨Z2226,Z6894,Z2226,Z2226⟩,(R Z3118 u116 116)⟩,⟨⟨Z517,(R (R Z4902 u76 76) u127 127),Z517,Z517⟩,⟨(R u28 Z1404 28),(R (R (R Z5625 u32 32) u96 96) u109 109),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨Z2413,Z7152,Z2413,Z2413⟩,Z3454⟩,⟨⟨Z702,(R (R Z5089 u32 32) u96 96),Z702,Z702⟩,⟨(R u100 Z1740 100),Z5772,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2657,(R Z7368 u116 116),Z2657,Z2657⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4442 u32 32) u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z952,Z5310,Z952,Z952⟩,⟨(R Z2052 u36 36),Z6716,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R Z2928 u104 104),Z7778,(R Z2928 u104 104),(R Z2928 u104 104)⟩⟩,⟨⟨(R u7 Z338 7),(R (R (R Z4828 u32 32) u76 76) u96 96),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1169 71),(R Z5502 u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2246,(R Z6927 u104 104),Z2246,Z2246⟩,(R u126 Z3204 126)⟩,⟨⟨(R u28 Z552 28),Z4959,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R (R Z1498 u89 89) u125 125),(R (R Z5645 u32 32) u96 96),(R (R Z1498 u89 89) u125 125),(R (R Z1498 u89 89) u125 125)⟩,⟨Z2463,(R Z7197 u104 104),Z2463,Z2463⟩,Z3530⟩,⟨⟨(R u71 Z739 71),Z5146,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1779,Z5796,Z1779,Z1779⟩,⟨Z2679,Z7440,Z2679,Z2679⟩,Z3784⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R (R Z4738 u32 32) u76 76) u96 96),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u28 Z987 28),Z5366,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z2151,Z6775,Z2151,Z2151⟩,⟨(R u121 Z2956 121),(R Z7821 u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4860 u76 76) u109 109),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1229 u96 96),Z5574,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u100 Z2282 100),(R (R Z7029 u104 104) u116 116),(R u100 Z2282 100),(R u100 Z2282 100)⟩,Z3318⟩,⟨⟨Z615,Z5005,Z615,Z615⟩,⟨Z1566,(R Z5726 u109 109),Z1566,Z1566⟩,⟨Z2507,Z7258,Z2507,Z2507⟩,Z3596⟩,⟨⟨Z799,(R (R Z5195 u32 32) u96 96),Z799,Z799⟩,⟨(R u100 Z1853 100),(R Z5826 u109 109),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R (R u117 Z2769 117) u125 125),(R Z7479 u104 104),(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩,Z3833⟩⟩,⟨⟨⟨Z291,(R Z4770 u76 76),Z291,Z291⟩,⟨Z1076,(R (R Z5433 u32 32) u96 96),Z1076,Z1076⟩,⟨Z2189,(R Z6854 u116 116),Z2189,Z2189⟩,⟨(R u57 Z3029 57),(R (R Z7848 u104 104) u116 116),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z473,(R (R Z4878 u76 76) u109 109),Z473,Z473⟩,⟨(R u28 Z1347 28),(R (R (R Z5607 u32 32) u96 96) u127 127),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R u62 Z2364 62),Z7069,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3384⟩,⟨⟨Z657,Z5036,Z657,Z657⟩,⟨(R u1 Z1666 1),(R Z5753 u109 109),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u82 Z2596 82),(R Z7288 u116 116),(R u82 Z2596 82),(R u82 Z2596 82)⟩,Z3689⟩,⟨⟨(R u82 Z892 82),(R (R Z5245 u32 32) u96 96),(R u82 Z892 82),(R u82 Z892 82)⟩,⟨(R u117 Z1909 117),Z5854,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u126 Z2813 126),Z7601,(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z3876⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34686 ok34686)
