import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s20838 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 139651399090216) (lf 90117) (lf 90117)) (node (lf 8486322024707295297670) (lf 6789068426640514777096) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 52232641372183) (lf 3440955)) (node (node (lf 106507) (lf 1117004870256787514) (lf 106507) (lf 106507)) (node (lf 12282388627) (lf 792714907673067532) (lf 12282388627) (lf 12282388627)) (lf 15369789635) (lf 1105931)) (node (node (lf 10403111059) (lf 1130496974085505032) (lf 10403111059) (lf 10403111059)) (node (lf 1613893) (lf 7231871355800711905300) (lf 1613893) (lf 1613893)) (lf 140203773485263) (lf 98967589650476)) (node (node (lf 121506572181645) (lf 1130514567882424352) (lf 121506572181645) (lf 121506572181645)) (node (lf 5167947789) (lf 828753597209968678) (lf 5167947789) (lf 5167947789)) (lf 3252619) (lf 15034138710))) (node (node (node (lf 1204359) (lf 8043600165833586163756) (lf 1204359) (lf 1204359)) (node (lf 129204361732267) (lf 693629111821877256) (lf 129204361732267) (lf 129204361732267)) (lf 123709622509769) (lf 3293511)) (node (node (lf 6346382602072256233604) (lf 981902379396579414) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 34638307581975) (lf 693631312589963276) (lf 34638307581975) (lf 34638307581975)) (lf 15906676933) (lf 14228185172)) (node (node (lf 810733704834072708) (lf 137998104821772) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 117111478853765) (lf 693636812295585814) (lf 117111478853765) (lf 117111478853765)) (lf 2056439) (lf 17047126068)) (node (node (lf 6375858207) (lf 1130514568285077542) (lf 6375858207) (lf 6375858207)) (node (lf 647239) (lf 107756837699646) (lf 647239) (lf 647239)) (lf 3244303) (lf 17047519332))) (node (node (node (lf 2483134469) (lf 1144016572013559860) (lf 2483134469) (lf 2483134469)) (node (lf 130303739125901) (lf 6789149491433807593480) (lf 130303739125901) (lf 130303739125901)) (lf 121510733373595) (lf 3277145)) (node (node (lf 1695889) (lf 1117021363870974024) (lf 1695889) (lf 1695889)) (node (lf 136901614297269) (lf 96766419058700) (lf 136901614297269) (lf 136901614297269)) (lf 16711999689) (lf 136350985707564)) (node (node (lf 963870386419851398) (lf 1130496974890811412) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1646665) (lf 6272640667264605274138) (lf 1646665) (lf 1646665)) (lf 7986798647) (lf 13423345736)) (node (node (lf 1008894837821505680) (lf 1130522266074546232) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 14698586323) (lf 3375389) (lf 8412526031313100505116))) (node (node (node (lf 581639) (lf 981890284097585206) (lf 581639) (lf 581639)) (node (lf 16040452263) (lf 882780298319216648) (lf 16040452263) (lf 16040452263)) (lf 14832738461) (lf 3359079)) (node (node (lf 139273) (lf 136354475982934) (lf 139273) (lf 139273)) (node (lf 1432179320012783646) (lf 720657308400746516) (lf 1432179320012783646) (lf 1432179320012783646)) (lf 131407411765419) (lf 119857237147676)) (node (node (lf 6862900449933387776138) (lf 1130491477735243802) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1663051) (lf 130853024088100) (lf 1663051) (lf 1663051)) (lf 2056427) (lf 17047289928)) (node (node (lf 55528894308389) (lf 16846274654) (lf 55528894308389) (lf 55528894308389)) (lf 119311307530437) (lf 3326247) (lf 1144039660147474460)))) (node (node (node (node (lf 155655) (lf 123159664312360) (lf 155655) (lf 155655)) (node (lf 31338833158153) (lf 7453151213295266594824) (lf 31338833158153) (lf 31338833158153)) (lf 118761685926038) (lf 3277119)) (node (node (lf 1155211) (lf 1144034164602519610) (lf 1155211) (lf 1155211)) (node (lf 11363446580124630417428) (lf 666609715362562060) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 15504007331) (lf 10470121500)) (node (node (lf 14161240211) (lf 137997836599304) (lf 14161240211) (lf 14161240211)) (node (lf 55531042086981) (lf 7231952420594004721684) (lf 55531042086981) (lf 55531042086981)) (lf 1144045712696983726) (lf 125355869110316)) (node (node (lf 990878240020267148) (lf 16844832804) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 112713566560397) (lf 7969876236634862157862) (lf 112713566560397) (lf 112713566560397)) (lf 3211529) (lf 16644751446))) (node (node (node (lf 1335435) (lf 981890283426496556) (lf 1335435) (lf 1335435)) (node (lf 129205167055019) (lf 6789122469836043321352) (lf 129205167055019) (lf 129205167055019)) (lf 136904298930389) (lf 3490125)) (node (node (lf 7527046286980775231620) (lf 16644833472) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 101717107859607) (lf 720652908609404940) (lf 101717107859607) (lf 101717107859607)) (lf 1612353544697692198) (lf 14630871130)) (node (node (lf 7822230220957683957892) (lf 137998105034764) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 125907840311429) (lf 828744799506333718) (lf 125907840311429) (lf 125907840311429)) (lf 2056419) (lf 116560447045686)) (node (node (lf 1318945) (lf 138000118300714) (lf 1318945) (lf 1318945)) (node (lf 6375989319) (lf 107758448328772) (lf 6375989319) (lf 6375989319)) (lf 3195157) (lf 17047568490))) (node (node (node (lf 4630814725) (lf 1053947878001426484) (lf 4630814725) (lf 4630814725)) (node (lf 1062946280693907596) (lf 1071947979906400264) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 1126020867820175514) (lf 3162463)) (node (node (lf 1302663) (lf 1026943874033811532) (lf 1302663) (lf 1302663)) (node (lf 136351858475188) (lf 972854491232124940) (lf 136351858475188) (lf 136351858475188)) (lf 15436906696) (lf 136353133191244)) (node (node (lf 50031738707987) (lf 1130488178931875862) (lf 50031738707987) (lf 50031738707987)) (node (lf 5973286983) (lf 6789167515727921758234) (lf 5973286983) (lf 5973286983)) (lf 16712130775) (lf 15302393956)) (node (node (lf 2617548835) (lf 16845094974) (lf 2617548835) (lf 2617548835)) (lf 14430134467) (lf 3244321) (lf 7527109337371195686940))) (node (node (node (lf 1122313) (lf 8043744286519220420662) (lf 1122313) (lf 1122313)) (node (lf 105564995960976) (lf 7969876220142187741192) (lf 105564995960976) (lf 105564995960976)) (lf 1576312102422429726) (lf 3285391)) (node (node (lf 11879456909) (lf 1117021365078933594) (lf 11879456909) (lf 11879456909)) (node (lf 12953518240) (lf 747678904554389524) (lf 12953518240) (lf 12953518240)) (lf 9224435015574619766954) (lf 16644276252)) (node (node (lf 8043618172539877081226) (lf 137999044558874) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 99739700883462732043010058) (lf 101159767834660) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 2056413) (lf 125358016593996)) (node (node (lf 88255274414894044026257412) (lf 792710509358055432) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 121510599237781) (lf 3260715) (lf 123156845396008)))) (node (node (node (node (lf 548899) (lf 16644833320) (lf 548899) (lf 548899)) (node (lf 1400875) (lf 675614713312362504) (lf 1400875) (lf 1400875)) (lf 135254360342678) (lf 3178821)) (node (node (lf 1155085) (lf 1053952276853243976) (lf 1155085) (lf 1155085)) (node (lf 134152768102578) (lf 1071938084570038284) (lf 134152768102578) (lf 134152768102578)) (lf 1876069) (lf 12080701492)) (node (node (lf 10182981046450943836164) (lf 1130514566271811592) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 117111478853827) (lf 7969876226739257507860) (lf 117111478853827) (lf 117111478853827)) (lf 9372022478413690945710) (lf 100067638165556)) (node (node (lf 2214846487) (lf 1130496976098770982) (lf 2214846487) (lf 2214846487)) (node (lf 1062970472097464516) (lf 130853292720170) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 3326217) (lf 126458467762266))) (node (node (node (lf 1597603) (lf 1117004869317263404) (lf 1597603) (lf 1597603)) (node (lf 8633913990596238000266) (lf 828737101985251336) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 1117015867454570708) (lf 3342673)) (node (node (lf 647185) (lf 17047683264) (lf 647185) (lf 647185)) (node (lf 1107986675685179542) (lf 720652910891106316) (lf 1107986675685179542) (lf 1107986675685179542)) (lf 16577847527) (lf 15436144742)) (node (node (lf 10256777031044682629126) (lf 137998105296908) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 8412634141899923931268) (lf 972859988790263830) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1859763) (lf 126456051843126)) (node (node (lf 106113677910173) (lf 138000118562858) (lf 106113677910173) (lf 106113677910173)) (lf 598033) (lf 3211543) (lf 918820090991149084))) (node (node (node (lf 10000375941) (lf 1144039661758087220) (lf 10000375941) (lf 10000375941)) (node (lf 3154468903) (lf 96766150623240) (lf 3154468903) (lf 3154468903)) (lf 14832853205) (lf 3318163)) (node (node (lf 1695903) (lf 1117012568583127124) (lf 1695903) (lf 1695903)) (node (lf 1414164371814629402) (lf 6125012668180596998164) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 199018786078794) (lf 136354072715354)) (node (node (lf 85232590957989897410068490) (lf 1130496975025029142) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 4899512329) (lf 87965628137504) (lf 4899512329) (lf 4899512329)) (lf 17114783927) (lf 112163608428616)) (node (node (lf 12013854883) (lf 138004682801220) (lf 12013854883) (lf 12013854883)) (lf 8043744303020015894674) (lf 3260709) (lf 1144024266984456220))) (node (node (node (lf 9740205152082650513412) (lf 1026943872557416502) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 3557187619) (lf 74773099495432) (lf 3557187619) (lf 3557187619)) (lf 15101296800) (lf 3424627)) (node (node (lf 1204243) (lf 1130480481410842632) (lf 1204243) (lf 1204243)) (node (lf 1597507) (lf 81368021499924) (lf 1597507) (lf 1597507)) (lf 15906726061) (lf 12214255656)) (node (node (lf 15944730714125) (lf 137999044821018) (lf 15944730714125) (lf 15944730714125)) (node (lf 8043708269824413548682) (lf 828759099599945766) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 137455329968348) (lf 117661971955796)) (node (node (lf 88858040197222780681601030) (lf 7453115184498247565320) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 9003002018649834406036) (lf 3391797) (lf 123157382332456)))) (node (node (node (node (lf 1204357) (lf 6715425585324827770924) (lf 1204357) (lf 1204357)) (node (lf 90067113590792198824411146) (lf 7969669054559328321544) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 189121973370952) (lf 3162439)) (node (node (lf 81000834017446539126980612) (lf 981901279884951636) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1499191) (lf 693631310845132812) (lf 1499191) (lf 1499191)) (lf 1603336999258325028) (lf 12483387450)) (node (node (lf 99516339626117) (lf 1103463281961631756) (lf 99516339626117) (lf 99516339626117)) (node (lf 125908377182403) (lf 693636808403271702) (lf 125908377182403) (lf 125908377182403)) (lf 1666396739890462770) (lf 125356405981236)) (node (node (lf 4228112411) (lf 137999849865254) (lf 4228112411) (lf 4228112411)) (node (lf 8707854107422429315212) (lf 882806686732550200) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 3260685) (lf 2031840))) (node (node (node (lf 1409359877) (lf 1026943871886327852) (lf 1409359877) (lf 1409359877)) (node (lf 164929764409380) (lf 972852292208590856) (lf 164929764409380) (lf 164929764409380)) (lf 1794139) (lf 3490133)) (node (node (lf 1187979) (lf 1117010368754532424) (lf 1187979) (lf 1187979)) (node (lf 1405154423445291048) (lf 6789149493632830849036) (lf 1405154423445291048) (lf 1405154423445291048)) (lf 135805726941351) (lf 2080903)) (node (node (lf 118209782210711) (lf 1130491477332590612) (lf 118209782210711) (lf 118209782210711)) (node (lf 56630687899719) (lf 720660606935629850) (lf 56630687899719) (lf 56630687899719)) (lf 2007269) (lf 112162668904506)) (node (node (lf 123705863938193) (lf 138002266718282) (lf 123705863938193) (lf 123705863938193)) (lf 6107619411) (lf 3326231) (lf 6641602571436743295004))) (node (node (node (lf 1105927) (lf 8412553067204515938358) (lf 1105927) (lf 1105927)) (node (lf 11879702695) (lf 828737102924939272) (lf 11879702695) (lf 11879702695)) (lf 15101305037) (lf 3391845)) (node (node (lf 1140957193) (lf 1144042962440503380) (lf 1140957193) (lf 1140957193)) (node (lf 137451504222362) (lf 693635711173345300) (lf 137451504222362) (lf 137451504222362)) (lf 131407546245323) (lf 10469310492)) (node (node (lf 120407060603027) (lf 137998776188950) (lf 120407060603027) (lf 120407060603027)) (node (lf 119310502109321) (lf 87965628350496) (lf 119310502109321) (lf 119310502109321)) (lf 16712130745) (lf 125357748158536)) (node (node (lf 1017911383730471075) (lf 138002266046538) (lf 1017911383730471075) (lf 1017911383730471075)) (lf 1531272257522516036) (lf 3211559) (lf 1008922875233206300))) (node (node (node (lf 900799099506311300) (lf 7527172404258653405242) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 12148170915) (lf 5903624713299868942348) (lf 12148170915) (lf 12148170915)) (lf 7181475939) (lf 3187075)) (node (node (lf 10134659219) (lf 1130488177992351752) (lf 10134659219) (lf 10134659219)) (node (lf 14161584323) (lf 6272640663966070390804) (lf 14161584323) (lf 14161584323)) (lf 1067481769849749676) (lf 14630469672)) (node (node (lf 88521223397525) (lf 1130496975696117792) (lf 88521223397525) (lf 88521223397525)) (node (lf 8634058124478159274122) (lf 7231952430489609371686) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 17114808558) (lf 126458065109076)) (node (node (lf 819750800901554310) (lf 666607514057605128) (lf 819750800901554310) (lf 819750800901554310)) (lf 1761367) (lf 3522869) (lf 139650190983208))))) (node (node (node (node (node (lf 155653) (lf 954875276826345512) (lf 155653) (lf 155653)) (node (lf 31338833174565) (lf 666607515802435592) (lf 31338833174565) (lf 31338833174565)) (lf 119311441748119) (lf 3473723)) (node (node (lf 221195) (lf 1144026468021010490) (lf 221195) (lf 221195)) (node (lf 1482805) (lf 6789068428839538032652) (lf 1482805) (lf 1482805)) (lf 15369789603) (lf 100064618266635)) (node (node (lf 12013723795) (lf 138000521560072) (lf 12013723795) (lf 12013723795)) (node (lf 46734412161093) (lf 747678906701889556) (lf 46734412161093) (lf 46734412161093)) (lf 140203773485231) (lf 100067101294636)) (node (node (lf 720662262378037388) (lf 137999447474208) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1495237412451287052) (lf 1071957877524463654) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 3318163) (lf 125358687682646))) (node (node (node (lf 1335431) (lf 8412535047308448284716) (lf 1335431) (lf 1335431)) (node (lf 102815948431523) (lf 6125012661583527231496) (lf 102815948431523) (lf 102815948431523)) (lf 136904298930391) (lf 3342663)) (node (node (lf 7526974222789667537028) (lf 136353804714070) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 93696104703966975552176150) (lf 7231817308207136849932) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 1099008066820260036) (lf 14228217940)) (node (node (lf 954848892909928580) (lf 1130494775330652172) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 125907571875973) (lf 720658408449245206) (lf 125907571875973) (lf 125907571875973)) (lf 2023651) (lf 102266795671606)) (node (node (lf 10805829787) (lf 137999850127398) (lf 10805829787) (lf 10805829787)) (node (lf 778319) (lf 107758448312382) (lf 778319) (lf 778319)) (lf 3260687) (lf 16644882534))) (node (node (node (lf 4630618117) (lf 900825490670551092) (lf 4630618117) (lf 4630618117)) (node (lf 130304007577741) (lf 7231871349203642138632) (lf 130304007577741) (lf 130304007577741)) (lf 120410684874907) (lf 3359067)) (node (node (lf 1302667) (lf 1144042961635197000) (lf 1302667) (lf 1302667)) (node (lf 136902151184567) (lf 972874285931233292) (lf 136902151184567) (lf 136902151184567)) (lf 16711983305) (lf 981886982408585274)) (node (node (lf 1269787) (lf 138000521658388) (lf 1269787) (lf 1269787)) (node (lf 4899528773) (lf 6789149501329412243482) (lf 4899528773) (lf 4899528773)) (lf 7986667575) (lf 13691781196)) (node (node (lf 8265006124671624773776) (lf 138001058086968) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 14295916739) (lf 3490077) (lf 8486313007608072929308))) (node (node (node (lf 1122439) (lf 136352328237110) (lf 1122439) (lf 1122439)) (node (lf 106114751783085) (lf 74771488817160) (lf 106114751783085) (lf 106114751783085)) (lf 8265136760400524181660) (lf 3408231)) (node (node (lf 270353) (lf 1117019165787209814) (lf 270353) (lf 270353)) (node (lf 1432179319744348190) (lf 7231844334202947633172) (lf 1432179319744348190) (lf 1432179319744348190)) (lf 9224444023324234498250) (lf 15033663516)) (node (node (lf 8043492070650799079562) (lf 1130494776270176282) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 58829040083011) (lf 101166881374244) (lf 58829040083011) (lf 58829040083011)) (lf 2056411) (lf 116561923440716)) (node (node (lf 55528894341157) (lf 5460866824533992112136) (lf 55528894341157) (lf 55528894341157)) (lf 119311307530389) (lf 3408169) (lf 819749693805658152)))) (node (node (node (node (lf 155659) (lf 139652338729000) (lf 155659) (lf 155659)) (node (lf 1333096278779019300) (lf 7969660047360073564168) (lf 1333096278779019300) (lf 1333096278779019300)) (lf 1108004270019068054) (lf 3309887)) (node (node (lf 1269899) (lf 136354475753530) (lf 1269899) (lf 1269899)) (node (lf 1387137825643986964) (lf 7453151215494289850380) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 15772442819) (lf 1105960)) (node (node (lf 1220629) (lf 1130511267736879112) (lf 1220629) (lf 1220629)) (node (lf 97926090784102505085681668) (lf 828743699994705940) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 1076488969238724782) (lf 126455380754476)) (node (node (lf 990879889489035404) (lf 138002265882660) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 121509793849485) (lf 972868784883286054) (lf 121509793849485) (lf 121509793849485)) (lf 3227913) (lf 17047404630))) (node (node (node (lf 1597579) (lf 1053947877464555564) (lf 1597579) (lf 1597579)) (node (lf 6862972516324592599178) (lf 7231844327605877866504) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 136903762026697) (lf 3178833)) (node (node (lf 139275) (lf 17047486656) (lf 139275) (lf 139275)) (node (lf 828762948696850582) (lf 6125039685380314759180) (lf 828762948696850582) (lf 828762948696850582)) (lf 13208400238163494748198) (lf 1835143)) (node (node (lf 954862087519248516) (lf 134699570216972) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 125908377182341) (lf 82469680824342) (lf 125908377182341) (lf 125908377182341)) (lf 2056403) (lf 117659958689846)) (node (node (lf 1297054836638056464) (lf 1130511270018580522) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 16040714443) (lf 118753564753990) (lf 16040714443) (lf 16040714443)) (lf 3227925) (lf 2081016))) (node (node (node (lf 9463472261) (lf 136352328220724) (lf 9463472261) (lf 9463472261)) (node (lf 129753983303820) (lf 792727002032717832) (lf 129753983303820) (lf 129753983303820)) (lf 9224362949183415074970) (lf 3211615)) (node (node (lf 1433735) (lf 136354475901004) (lf 1433735) (lf 1433735)) (node (lf 136352328261814) (lf 5682272796012252938260) (lf 136352328261814) (lf 136352328261814)) (lf 16644882632) (lf 981902375571374166)) (node (node (lf 85231410240267290920763402) (lf 1130491477466808342) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4899528713) (lf 765696603209416730) (lf 4899528713) (lf 4899528713)) (lf 16712130743) (lf 15705047146)) (node (node (lf 2885984291) (lf 16846274622) (lf 2885984291) (lf 2885984291)) (lf 14430134419) (lf 3277089) (lf 8043618171436002656284))) (node (node (node (lf 9740061023700435124228) (lf 1117010367546572854) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1466419) (lf 882780300064096264) (lf 1466419) (lf 1466419)) (lf 1576312102153994270) (lf 3482023)) (node (node (lf 10805715081) (lf 139653279383652) (lf 10805715081) (lf 10805715081)) (node (lf 12953452704) (lf 765693303332306964) (lf 12953452704) (lf 12953452704)) (lf 9224444022773874507946) (lf 17046929436)) (node (node (lf 1286173) (lf 134700509741082) (lf 1286173) (lf 1286173)) (node (lf 99740291179273090748661770) (lf 4698128420) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 2007277) (lf 126457528238156)) (node (node (lf 1368103) (lf 6789032397843495747592) (lf 1368103) (lf 1368103)) (lf 119311307415701) (lf 3309867) (lf 139649519812648)))) (node (node (node (node (lf 77978150488493595035746308) (lf 136354743484456) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 58827026571307) (lf 6789077433839769534472) (lf 58827026571307) (lf 58827026571307)) (lf 1777753) (lf 3195205)) (node (node (lf 42334217805837) (lf 139651400073288) (lf 42334217805837) (lf 42334217805837)) (node (lf 1098979476296319124) (lf 5682272791614206427148) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 195719848542276) (lf 12080734260)) (node (node (lf 99516339626131) (lf 1130522262853320712) (lf 99516339626131) (lf 99516339626131)) (node (lf 125907571876035) (lf 972858889278636052) (lf 125907571876035) (lf 125907571876035)) (lf 811091) (lf 109963242962996)) (node (node (lf 4228128799) (lf 138000521805862) (lf 4228128799) (lf 4228128799)) (node (lf 990904631520952460) (lf 11811733566) (lf 990904631520952460) (lf 990904631520952460)) (lf 3178765) (lf 16644784218))) (node (node (node (lf 7158066364012550996100) (lf 8043744281021662281772) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8633913991695749628042) (lf 882780298319003656) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 1117012018962530504) (lf 3375445)) (node (node (lf 385035) (lf 8043699260418551283784) (lf 385035) (lf 385035)) (node (lf 1107986125593821334) (lf 7969714092754625363980) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 16040911015) (lf 15704580202)) (node (node (lf 10256777044239291965446) (lf 138004682342412) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 8412670170696942895236) (lf 720660605190799386) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 1728691) (lf 16644489270)) (node (node (lf 123705863954589) (lf 138004682588202) (lf 123705863954589) (lf 123705863954589)) (lf 1513252360850833424) (lf 3227927) (lf 123155771621404))) (node (node (node (lf 13221601413) (lf 7527109351664846848054) (lf 13221601413) (lf 13221601413)) (node (lf 4228243499) (lf 972874285662797832) (lf 4228243499) (lf 4228243499)) (lf 14832853197) (lf 3342687)) (node (node (lf 1695919) (lf 136354475966548) (lf 1695919) (lf 1695919)) (node (lf 1414162721943142426) (lf 6789095454835348815892) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 199018786078762) (lf 16644833415)) (node (node (lf 102815008792731) (lf 138000521674774) (lf 102815008792731) (lf 102815008792731)) (node (lf 48933166948361) (lf 6789149504627947126816) (lf 48933166948361) (lf 48933166948361)) (lf 16577781975) (lf 116561655005256)) (node (node (lf 15235080355) (lf 138002265882694) (lf 15235080355) (lf 15235080355)) (lf 1744981) (lf 3309861) (lf 1117004868243521564))) (node (node (node (lf 9740205152083120300038) (lf 136354475720758) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 3959873587) (lf 972852292611670024) (lf 3959873587) (lf 3959873587)) (lf 15101264032) (lf 3473779)) (node (node (lf 1543675923) (lf 1103463281693196296) (lf 1543675923) (lf 1543675923)) (node (lf 4765294659) (lf 882786895388770324) (lf 4765294659) (lf 4765294659)) (lf 15906676941) (lf 1572904)) (node (node (lf 18143888187405) (lf 138004682457114) (lf 18143888187405) (lf 18143888187405)) (node (lf 8634004080183119200394) (lf 96768163889190) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 140204511772910) (lf 119860995244116)) (node (node (lf 88859811084653856798556166) (lf 5534689829625983565832) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 9002984002601856041108) (lf 3424565) (lf 139650056749096)))) (node (node (node (node (lf 1335429) (lf 8043591158634331406380) (lf 1335429) (lf 1335429)) (node (lf 90068884478223274941366282) (lf 675614717204676616) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 123709622509781) (lf 3211591)) (node (node (lf 81000834017453136196747268) (lf 1053958873923010644) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 34638441930791) (lf 6125012663782550487052) (lf 34638441930791) (lf 34638441930791)) (lf 195719848296484) (lf 1572999)) (node (node (lf 117108525670533) (lf 1130484879725854732) (lf 117108525670533) (lf 117108525670533)) (node (lf 117111747322053) (lf 6125012669280108625942) (lf 117111747322053) (lf 117111747322053)) (lf 2023669) (lf 126455917625396)) (node (node (lf 6375596059) (lf 1130511269750145062) (lf 6375596059) (lf 6375596059)) (node (lf 1062970472097415308) (lf 972878680487936056) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 3326221) (lf 2080992))) (node (node (node (lf 2483101701) (lf 1117018063456993324) (lf 2483101701) (lf 2483101701)) (node (lf 1351104630041640972) (lf 74773099216904) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 52232909840411) (lf 3539285)) (node (node (lf 1187975) (lf 1144031966518755400) (lf 1187975) (lf 1187975)) (node (lf 1405154423445291048) (lf 7231871351402665394188) (lf 1405154423445291048) (lf 1405154423445291048)) (lf 1108016365720846502) (lf 136349911965724)) (node (node (lf 819742003734659206) (lf 134700106809364) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 98530627489893313900199942) (lf 7231844337501482516506) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 2007253) (lf 15033909306)) (node (node (lf 123708011454621) (lf 16845766750) (lf 123708011454621) (lf 123708011454621)) (lf 6107586627) (lf 3162395) (lf 8412490002516081475612))) (node (node (node (lf 73735) (lf 8633913996089433210934) (lf 73735) (lf 73735)) (node (lf 16040468655) (lf 7453313342881852227592) (lf 16040468655) (lf 16040468655)) (lf 15101304989) (lf 3457381)) (node (node (lf 2214731789) (lf 1117012568717344854) (lf 2214731789) (lf 2214731789)) (node (lf 1126002723126591642) (lf 7969687075554907602964) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 131407546245291) (lf 100066027552796)) (node (node (lf 120409073885339) (lf 1130514567211335702) (lf 120409073885339) (lf 120409073885339)) (node (lf 13490495625) (lf 882793492593016864) (lf 13490495625) (lf 13490495625)) (lf 16711884985) (lf 126457259802696)) (node (node (lf 55528894275619) (lf 138004682850378) (lf 55528894275619) (lf 55528894275619)) (lf 1531272257522515988) (lf 3227943) (lf 8043744272225569259548))) (node (node (node (lf 109960357789828) (lf 8043681238323460374586) (lf 109960357789828) (lf 109960357789828)) (node (lf 12148170899) (lf 666609713080860684) (lf 12148170899) (lf 12148170899)) (lf 7181492323) (lf 3219847)) (node (node (lf 10403094675) (lf 1130491476527284232) (lf 10403094675) (lf 10403094675)) (node (lf 15235326147) (lf 792724803814735892) (lf 15235326147) (lf 15235326147)) (lf 140203773485287) (lf 15301640232)) (node (node (lf 88521223397517) (lf 138000521756704) (lf 88521223397517) (lf 88521223397517)) (node (lf 1679437) (lf 828753595599355942) (lf 1679437) (lf 1679437)) (lf 3162371) (lf 128657088397396)) (node (node (lf 1035923583015338118) (lf 6124985639985762959368) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 52232775721031) (lf 3408183) (lf 139650459451432))))) (node (node (node (node (node (lf 286725) (lf 139652204494888) (lf 286725) (lf 286725)) (node (lf 22542605918217) (lf 7231790284410349322248) (lf 22542605918217) (lf 22542605918217)) (lf 135804250415255) (lf 3506491)) (node (node (lf 352267) (lf 1144030866067587130) (lf 352267) (lf 352267)) (node (lf 1387139475112869924) (lf 666609714825691148) (lf 1387139475112869924) (lf 1387139475112869924)) (lf 15772475619) (lf 112159246352395)) (node (node (lf 14161207443) (lf 1103483072902791176) (lf 14161207443) (lf 14161207443)) (node (lf 55530505183301) (lf 7969741118750436147220) (lf 55530505183301) (lf 55530505183301)) (lf 140203773452495) (lf 109962706092076)) (node (node (lf 990879889489084564) (lf 138004682506272) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 121509793849541) (lf 91264163233830) (lf 121509793849541) (lf 121509793849541)) (lf 3350935) (lf 126458199326806))) (node (node (node (lf 1597575) (lf 900825490133680172) (lf 1597575) (lf 1597575)) (node (lf 129204227498147) (lf 693629113566707720) (lf 129204227498147) (lf 129204227498147)) (lf 136903762043081) (lf 3195211)) (node (node (lf 7527046280383705464964) (lf 1053962172457893978) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 101717107957927) (lf 693631313126834188) (lf 101717107957927) (lf 101717107957927)) (lf 1892455) (lf 14362402902)) (node (node (lf 954862087519248530) (lf 1130496974353940492) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 125908377247941) (lf 6789149499130388987926) (lf 125908377247941) (lf 125908377247941)) (lf 2023635) (lf 109963377180726)) (node (node (lf 10805829783) (lf 138004682555430) (lf 10805829783) (lf 10805829783)) (node (lf 5302214727) (lf 130855037599806) (lf 5302214727) (lf 5302214727)) (lf 3293455) (lf 17047535718))) (node (node (node (lf 2483200005) (lf 954868686199095348) (lf 2483200005) (lf 2483200005)) (node (lf 96768634470540) (lf 747672309632122888) (lf 96768634470540) (lf 96768634470540)) (lf 1126020867820241098) (lf 3440987)) (node (node (lf 1433739) (lf 8412679180088710447180) (lf 1433739) (lf 1433739)) (node (lf 136902151184565) (lf 828739301948194828) (lf 136902151184565) (lf 136902151184565)) (lf 136354878750920) (lf 16644571271)) (node (node (lf 50031738724379) (lf 137998641905684) (lf 50031738724379) (lf 50031738724379)) (node (lf 48933166964805) (lf 7969741122048971030554) (lf 48933166964805) (lf 48933166964805)) (lf 17114800375) (lf 14631305306)) (node (node (lf 1008911880453079184) (lf 16844898366) (lf 1008911880453079184) (lf 1008911880453079184)) (lf 14295916691) (lf 3178785) (lf 8412535038512355262492))) (node (node (node (lf 1237127) (lf 8412634131997808754742) (lf 1237127) (lf 1237127)) (node (lf 106114751766673) (lf 882780298453483528) (lf 106114751766673) (lf 106114751766673)) (lf 1576312102422495310) (lf 3391851)) (node (node (lf 9731940489) (lf 136354476015706) (lf 9731940489) (lf 9731940489)) (node (lf 106115288670369) (lf 720657308937617428) (lf 106115288670369) (lf 106115288670369)) (lf 9224444023324234498218) (lf 125354795368476)) (node (node (lf 8043618172539944263818) (lf 1130496975293464602) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 58829979623499) (lf 11811733540) (lf 58829979623499) (lf 58829979623499)) (lf 2056379) (lf 117661435084876)) (node (node (lf 88255274378863047984037892) (lf 5682227753418909384712) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 117112149942421) (lf 3457321) (lf 954857684640038952)))) (node (node (node (node (lf 286739) (lf 136354072313896) (lf 286739) (lf 286739)) (node (lf 10920724715757726105608) (lf 666607517949919240) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 1108004270019068054) (lf 3350935)) (node (node (lf 1400971) (lf 1144040761672384570) (lf 1400971) (lf 1400971)) (node (lf 1387139475112755220) (lf 7969660049559096819724) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 15772442787) (lf 1138728)) (node (node (lf 46732801187861) (lf 134699301781512) (lf 46732801187861) (lf 46732801187861)) (node (lf 97926681079912863791333380) (lf 882786895523250196) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1144045712696787118) (lf 16644407340)) (node (node (lf 1302559) (lf 16845094948) (lf 1302559) (lf 1302559)) (node (lf 121509793800333) (lf 130853024350246) (lf 121509793800333) (lf 121509793800333)) (lf 3260681) (lf 15034171482))) (node (node (node (lf 1335443) (lf 136352328155180) (lf 1335443) (lf 1335443)) (node (lf 8633859947400709554314) (lf 720650711867850760) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 136904298930377) (lf 3244369)) (node (node (lf 139271) (lf 136354878455910) (lf 139271) (lf 139271)) (node (lf 1107986675685277862) (lf 720652910354235404) (lf 1107986675685277862) (lf 1107986675685277862)) (lf 16040911075) (lf 1835147)) (node (node (lf 1237015) (lf 137998105100300) (lf 1237015) (lf 1237015)) (node (lf 8412670172896167502018) (lf 882787995034877974) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 2056371) (lf 119858981978166)) (node (node (lf 1297054836638056464) (lf 138000118366250) (lf 1297054836638056464) (lf 1297054836638056464)) (lf 15973605578) (lf 3277077) (lf 774704900767809564))) (node (node (node (lf 10000343173) (lf 1026943872423198772) (lf 10000343173) (lf 10000343173)) (node (lf 129754184654988) (lf 7231889363602151653384) (lf 129754184654988) (lf 129754184654988)) (lf 1126020317460381850) (lf 3244383)) (node (node (lf 1695879) (lf 1117010369559838804) (lf 1695879) (lf 1695879)) (node (lf 1531963) (lf 675621310382129172) (lf 1531963) (lf 1531963)) (lf 16644866248) (lf 123159664713814)) (node (node (lf 85232590831888008332066826) (lf 137998775910422) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 48933166964745) (lf 84668704079898) (lf 48933166964745) (lf 48933166964745)) (lf 17114783975) (lf 2031808)) (node (node (lf 2886000675) (lf 134703328313412) (lf 2886000675) (lf 2886000675)) (lf 14698569923) (lf 3326241) (lf 1144016570402947100))) (node (node (node (lf 9740205138888510980100) (lf 1144031965310795830) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 3691421747) (lf 1071964472581062664) (lf 3691421747) (lf 3691421747)) (lf 123709890961569) (lf 3359091)) (node (node (lf 11879456905) (lf 136354878718054) (lf 11879456905) (lf 11879456905)) (node (lf 106115221553312) (lf 96766955651092) (lf 106115221553312) (lf 106115221553312)) (lf 15906726117) (lf 11543085096)) (node (node (lf 18143888236565) (lf 137999044624410) (lf 18143888236565) (lf 18143888236565)) (node (lf 99740291233317385788735498) (lf 118753161953316) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 2007261) (lf 128656551526476)) (node (node (lf 30239321546787) (lf 7231754255613330292744) (lf 30239321546787) (lf 30239321546787)) (lf 121510330671253) (lf 3522861) (lf 819754091852234792)))) (node (node (node (node (lf 1106053) (lf 139653278367784) (lf 1106053) (lf 1106053)) (node (lf 58826892337187) (lf 7231799291609604079624) (lf 58826892337187) (lf 58826892337187)) (lf 48934106603593) (lf 3227973)) (node (node (lf 80999653353768227677749252) (lf 136353133625420) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 134152566751380) (lf 7231799293808627335180) (lf 134152566751380) (lf 134152566751380)) (lf 195719848542244) (lf 12214919222)) (node (node (lf 117108525670547) (lf 137997836861448) (lf 117108525670547) (lf 117108525670547)) (node (lf 117111747289283) (lf 81370169262100) (lf 117111747289283) (lf 117111747289283)) (lf 811059) (lf 117659824472116)) (node (node (lf 6375612447) (lf 1103483074916057126) (lf 6375612447) (lf 6375612447)) (node (lf 1062962225558880396) (lf 107763951255620) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 3195149) (lf 17047437402))) (node (node (node (lf 1089541) (lf 8412679162496524402732) (lf 1089541) (lf 1089541)) (node (lf 1417261) (lf 74771488604168) (lf 1417261) (lf 1417261)) (lf 1117015867454570696) (lf 3424597)) (node (node (lf 647199) (lf 1144026468960534600) (lf 647199) (lf 647199)) (node (lf 1515577) (lf 96766418780172) (lf 1515577) (lf 1515577)) (lf 16577781927) (lf 2031751)) (node (node (lf 84023517546408279781031942) (lf 1130485979774369812) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 8412670172895966150788) (lf 6125039693076896153626) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 9224480056518695862450) (lf 17047142454)) (node (node (lf 123708011454623) (lf 16845766718) (lf 123708011454623) (lf 123708011454623)) (lf 5839167571) (lf 3277079) (lf 1026906483658653724))) (node (node (node (lf 13221666949) (lf 7896044233139708969014) (lf 13221666949) (lf 13221666949)) (node (lf 4228243495) (lf 828737102388068360) (lf 4228243495) (lf 4228243495)) (lf 14832853149) (lf 3514795)) (node (node (lf 7600842271574581133446) (lf 139653010849876) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 137451504287914) (lf 693635710636474388) (lf 137451504287914) (lf 137451504287914)) (lf 1630361895557480490) (lf 136355146457194)) (node (node (lf 120407194837147) (lf 137998776123414) (lf 120407194837147) (lf 120407194837147)) (node (lf 5973286921) (lf 747685503771656224) (lf 5973286921) (lf 5973286921)) (lf 16577781943) (lf 119860189937736)) (node (node (lf 12013887651) (lf 16845094982) (lf 12013887651) (lf 12013887651)) (lf 46734814781461) (lf 3326245) (lf 7896161312436369653788))) (node (node (node (lf 79174032212100) (lf 1144039661892304950) (lf 79174032212100) (lf 79174032212100)) (node (lf 12282405043) (lf 5534689831825006821388) (lf 12282405043) (lf 12282405043)) (lf 123709823844512) (lf 3252619)) (node (node (lf 1812111379) (lf 1130484879457419272) (lf 1812111379) (lf 1812111379)) (node (lf 5033746499) (lf 81368558370836) (lf 5033746499) (lf 5033746499)) (lf 15906676909) (lf 13422362664)) (node (node (lf 1279039888305635348) (lf 137999446999072) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 8634058124478226456714) (lf 972874287676063782) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 140204511772910) (lf 15034122324)) (node (node (lf 88859811120685952419553286) (lf 5682263782215928414216) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 9003002017000365523092) (lf 3473717) (lf 918834384642424872)))) (node (node (node (node (lf 1597573) (lf 1008905284120641580) (lf 1597573) (lf 1597573)) (node (lf 90068884532267569981440010) (lf 1071939183813246984) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 119311441764553) (lf 3227975)) (node (node (lf 112711552835717) (lf 136353670496340) (lf 112711552835717) (lf 112711552835717)) (node (lf 34638441930775) (lf 6272586616372495335436) (lf 34638441930775) (lf 34638441930775)) (lf 15906676963) (lf 13422878792)) (node (node (lf 117110136348821) (lf 1130485979237498892) (lf 117110136348821) (lf 117110136348821)) (node (lf 125907840344261) (lf 6272586621870053474326) (lf 125907840344261) (lf 125907840344261)) (lf 2007267) (lf 128654940913716)) (node (node (lf 4228112407) (lf 134701315047462) (lf 4228112407) (lf 4228112407)) (node (lf 1695823) (lf 101161378562104) (lf 1695823) (lf 1695823)) (lf 3162383) (lf 126459138850916))) (node (node (node (lf 4630585349) (lf 1144042959756148780) (lf 4630585349) (lf 4630585349)) (node (lf 97318390292621) (lf 130851010805768) (lf 97318390292621) (lf 97318390292621)) (lf 1558297154224275482) (lf 3178841)) (node (node (lf 1302673) (lf 1144034165542043720) (lf 1302673) (lf 1302673)) (node (lf 171527639564328) (lf 7231889365801174908940) (lf 171527639564328) (lf 171527639564328)) (lf 16711999717) (lf 15033491496)) (node (node (lf 963857191810515078) (lf 137998641692692) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 98531217785703672605851654) (lf 720660607472500762) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 2007221) (lf 16644522042)) (node (node (lf 123708011454609) (lf 16846274736) (lf 123708011454609) (lf 123708011454609)) (lf 6107586579) (lf 3195163) (lf 8633850931400998748188))) (node (node (node (lf 188423) (lf 900825490804768822) (lf 188423) (lf 188423)) (node (lf 11745452199) (lf 7969822176946659196936) (lf 11745452199) (lf 11745452199)) (lf 14832804045) (lf 3506533)) (node (node (lf 139277) (lf 1144034166481567830) (lf 139277) (lf 139277)) (node (lf 34638576148527) (lf 720657306655916052) (lf 34638576148527) (lf 34638576148527)) (lf 130307900137643) (lf 109961632350236)) (node (node (lf 120409073901723) (lf 137998776385558) (lf 120409073901723) (lf 120409073901723)) (node (lf 14564270217) (lf 96768163627044) (lf 14564270217) (lf 14564270217)) (lf 1121531563521802424) (lf 128656283091016)) (node (node (lf 29140078370853) (lf 138003205570648) (lf 29140078370853) (lf 29140078370853)) (lf 1531270608053633044) (lf 3260711) (lf 136354475507740))) (node (node (node (lf 109960827576454) (lf 1144024268997722170) (lf 109960827576454) (lf 109960827576454)) (node (lf 12550856883) (lf 6124985642184786214924) (lf 12550856883) (lf 12550856883)) (lf 15504023779) (lf 3416479)) (node (node (lf 12013707411) (lf 137997836386312) (lf 12013707411) (lf 12013707411)) (node (lf 14161633475) (lf 6789149498030877360148) (lf 14161633475) (lf 14161633475)) (lf 131407411994831) (lf 2031656)) (node (node (lf 86322065875085) (lf 137999447212064) (lf 86322065875085) (lf 86322065875085)) (node (lf 5167996997) (lf 7453313359374526644262) (lf 5167996997) (lf 5167996997)) (lf 3187075) (lf 16644735060)) (node (node (lf 1035927981061849222) (lf 6272559592575707807752) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 52232775720983) (lf 3277113) (lf 17047224360))))) (node (node (node (node (node (lf 548869) (lf 981902372551442472) (lf 548869) (lf 548869)) (node (lf 31338833174537) (lf 666607516339306504) (lf 31338833174537) (lf 31338833174537)) (lf 135254427492562) (lf 3244351)) (node (node (lf 614411) (lf 1008926175781404730) (lf 614411) (lf 614411)) (node (lf 1387139475112869908) (lf 7231790286609372577804) (lf 1387139475112869908) (lf 1387139475112869908)) (lf 15504007363) (lf 10470088732)) (node (node (lf 12013756563) (lf 1130504670667014152) (lf 12013756563) (lf 12013756563)) (node (lf 55531042054213) (lf 909823891684802580) (lf 55531042054213) (lf 55531042054213)) (lf 1144045712696983758) (lf 119858310889516)) (node (node (lf 990879889489084556) (lf 138000118136868) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 130305886871749) (lf 882796791127900198) (lf 130305886871749) (lf 130305886871749)) (lf 3178761) (lf 128657222615126))) (node (node (node (lf 1204363) (lf 954868685662224428) (lf 1204363) (lf 1204363)) (node (lf 129205167038635) (lf 693629114103578632) (lf 129205167038635) (lf 129205167038635)) (lf 123709622493385) (lf 3342667)) (node (node (lf 7527046286980976582794) (lf 136354073149530) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 101717107957911) (lf 7969687071156861091852) (lf 101717107957911) (lf 101717107957911)) (lf 1612353544697692230) (lf 14362435670)) (node (node (lf 954862087049461892) (lf 138000521592844) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 117111747289221) (lf 96767090147350) (lf 117111747289221) (lf 117111747289221)) (lf 2023603) (lf 112162400469046)) (node (node (lf 10671579287) (lf 138000521838634) (lf 10671579287) (lf 10671579287)) (node (lf 6375989323) (lf 972885277557702724) (lf 6375989323) (lf 6375989323)) (lf 3326223) (lf 16644915306))) (node (node (node (lf 4630683653) (lf 981890283963367476) (lf 4630683653) (lf 4630683653)) (node (lf 129754184655018) (lf 7969741112153366380552) (lf 129754184655018) (lf 129754184655018)) (lf 1126020867820241050) (lf 3473755)) (node (node (lf 1695883) (lf 1117012568046256204) (lf 1695883) (lf 1695883)) (node (lf 105565532897460) (lf 882782497476739084) (lf 105565532897460) (lf 105565532897460)) (lf 16644882660) (lf 963882479503720524)) (node (node (lf 50031738740763) (lf 137998641971220) (lf 50031738740763) (lf 50031738740763)) (node (lf 40136939708425) (lf 747682206847385626) (lf 40136939708425) (lf 40136939708425)) (lf 16712130791) (lf 1835200)) (node (node (lf 1335331) (lf 138002265882686) (lf 1335331) (lf 1335331)) (lf 14698602707) (lf 3211553) (lf 1116992773615435804))) (node (node (node (lf 1368199) (lf 1117004869988352054) (lf 1368199) (lf 1368199)) (node (lf 97318457409680) (lf 7453367386077380771848) (lf 97318457409680) (lf 97318457409680)) (lf 12913148743045081579550) (lf 3457387)) (node (node (lf 10805715085) (lf 139653010899034) (lf 10805715085) (lf 10805715085)) (node (lf 12953518256) (lf 7969714097152671875092) (lf 12953518256) (lf 12953518256)) (lf 9224444023324234301610) (lf 126454307012636)) (node (node (lf 8043618171440365453450) (lf 138000521707546) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 58829979607107) (lf 118759067680804) (lf 58829979607107) (lf 58829979607107)) (lf 2056429) (lf 15034056780)) (node (node (lf 88255274414891845003001860) (lf 5903588682303826657288) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 121510599237829) (lf 3195179) (lf 981879282806915112)))) (node (node (node (node (lf 548883) (lf 125359358771240) (lf 548883) (lf 548883)) (node (lf 1333096278779002888) (lf 5682272789415183171592) (lf 1333096278779002888) (lf 1333096278779002888)) (lf 135254427492502) (lf 3547567)) (node (node (lf 1663115) (lf 963880284305670216) (lf 1663115) (lf 1663115)) (node (lf 101716973740181) (lf 666609716973174796) (lf 101716973740181) (lf 101716973740181)) (lf 8634112179769926238370) (lf 11543863340)) (node (node (lf 10182836931262867980292) (lf 137997836664840) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 97926681115943859833552900) (lf 7453367392674450538516) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 1144045712428351662) (lf 17047060524)) (node (node (lf 2214846491) (lf 16846274596) (lf 2214846491) (lf 2214846491)) (node (lf 130305886822541) (lf 972874287944499242) (lf 130305886822541) (lf 130305886822541)) (lf 3293449) (lf 125358956118106))) (node (node (node (lf 1597587) (lf 8043681230626878980140) (lf 1597587) (lf 1597587)) (node (lf 8633913991695816810634) (lf 96766150344712) (lf 8633913991695816810634) (lf 8633913991695816810634)) (lf 1008925627905638600) (lf 3260753)) (node (node (lf 253969) (lf 136355146891370) (lf 253969) (lf 253969)) (node (lf 1107986675685277846) (lf 7231844329804901122060) (lf 1107986675685277846) (lf 1107986675685277846)) (lf 15504007335) (lf 15301927012)) (node (node (lf 10256632915856606773254) (lf 1130514566540247052) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 7822338331541218279556) (lf 7453367393773962166294) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 1859795) (lf 125356540198966)) (node (node (lf 158331889238032) (lf 1130514568553513002) (lf 158331889238032) (lf 158331889238032)) (lf 630857) (lf 3162391) (lf 810733698323644444))) (node (node (node (lf 13221568645) (lf 1117018063993864244) (lf 13221568645) (lf 13221568645)) (node (lf 1433647) (lf 828759097586679816) (lf 1433647) (lf 1433647)) (lf 15101305051) (lf 3277151)) (node (node (lf 1433759) (lf 1144031967324061780) (lf 1433759) (lf 1433759)) (node (lf 34638576050203) (lf 693635708891643924) (lf 34638576050203) (lf 34638576050203)) (lf 1925227) (lf 123159664312331)) (node (node (lf 85232590957989897477251082) (lf 1130494776001740822) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 5973286981) (lf 882790194058133530) (lf 5973286981) (lf 5973286981)) (lf 17114783959) (lf 2080960)) (node (node (lf 11476983971) (lf 138001863196740) (lf 11476983971) (lf 11476983971)) (lf 14698569875) (lf 3195173) (lf 7527172387765978988572))) (node (node (node (lf 79791760605864921497911300) (lf 1117012566569861174) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3959857203) (lf 972852292208869384) (lf 3959857203) (lf 3959857203)) (lf 15101296856) (lf 3391859)) (node (node (lf 11879587985) (lf 17047683296) (lf 11879587985) (lf 11879587985)) (node (lf 106115221553312) (lf 828743699055018004) (lf 106115221553312) (lf 106115221553312)) (lf 15906726093) (lf 12080021544)) (node (node (lf 18143888236557) (lf 1130514567479771162) (lf 18143888236557) (lf 18143888236557)) (node (lf 120410282221763) (lf 6789167522324991524902) (lf 120410282221763) (lf 120410282221763)) (lf 1941725) (lf 16644669516)) (node (node (lf 56628540153895) (lf 630578719320277000) (lf 56628540153895) (lf 56628540153895)) (lf 9003002018649834406084) (lf 3375413) (lf 981883680853491752)))) (node (node (node (node (lf 1138821) (lf 139653681070120) (lf 1138821) (lf 1138821)) (node (lf 58827831877675) (lf 675614715594063880) (lf 58827831877675) (lf 58827831877675)) (lf 1549287205854937160) (lf 3342661)) (node (node (lf 81000833945388945089052676) (lf 963886881375436884) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 134152768102548) (lf 7453160222693544607756) (lf 134152768102548) (lf 134152768102548)) (lf 1603336999258325028) (lf 12214951990)) (node (node (lf 117110136283283) (lf 138004682309640) (lf 117110136283283) (lf 117110136283283)) (node (lf 125907840311491) (lf 5903651740395191353366) (lf 125907840311491) (lf 125907840311491)) (lf 679987) (lf 119858847760436)) (node (node (lf 2080595991) (lf 1130504672680280102) (lf 2080595991) (lf 2080595991)) (node (lf 1062970472097464460) (lf 101159767883832) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 3244301) (lf 15705309290))) (node (node (node (lf 872488965) (lf 1117012565898772524) (lf 872488965) (lf 872488965)) (node (lf 24741897609229) (lf 909801896485879816) (lf 24741897609229) (lf 24741897609229)) (lf 1117015867454554312) (lf 3473749)) (node (node (lf 81605370723245044590002182) (lf 1144030867007111240) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 31339772813353) (lf 909804095509135372) (lf 31339772813353) (lf 31339772813353)) (lf 131407143526567) (lf 2031755)) (node (node (lf 118209782145171) (lf 1130488178797658132) (lf 118209782145171) (lf 118209782145171)) (node (lf 8412670172896167501956) (lf 6789122479731647971354) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 2040053) (lf 109963645616186)) (node (node (lf 106113677893777) (lf 16845766726) (lf 106113677893777) (lf 106113677893777)) (lf 6107603027) (lf 3293463) (lf 139648446038044))) (node (node (node (lf 882786900221427845) (lf 8043618185729653817398) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 11879702699) (lf 7231952413996934955016) (lf 11879702699) (lf 11879702699)) (lf 15101305045) (lf 3375461)) (node (node (lf 1187857) (lf 1144039663905570900) (lf 1187857) (lf 1187857)) (node (lf 137451504287898) (lf 7231817312605183361044) (lf 137451504287898) (lf 137451504287898)) (lf 131407546245347) (lf 139653681340522)) (node (node (lf 102814874558611) (lf 134700241305622) (lf 102814874558611) (lf 102814874558611)) (node (lf 14564270277) (lf 96767761236000) (lf 14564270277) (lf 14564270277)) (lf 16577650871) (lf 15034024008)) (node (node (lf 15235113123) (lf 16846274630) (lf 15235113123) (lf 15235113123)) (lf 48933972254741) (lf 3162407) (lf 8043735265026314502172))) (node (node (node (lf 900799099506311300) (lf 1117019163639726134) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 12550840499) (lf 5682263784414951669772) (lf 12550840499) (lf 12550840499)) (lf 6913040483) (lf 3449251)) (node (node (lf 1812127763) (lf 1130485978969063432) (lf 1812127763) (lf 1812127763)) (node (lf 13624713411) (lf 972858889278357524) (lf 13624713411) (lf 13624713411)) (lf 15906480301) (lf 14227767336)) (node (node (lf 1279039888305635340) (lf 1130494776672829472) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 8634058123378647646346) (lf 828753595062485030) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 17114808566) (lf 125358553464916)) (node (node (lf 88859811120685952352403462) (lf 5903624711100845686792) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 9003002018649834291348) (lf 3506485) (lf 1026920777309929512)))) (node (node (node (node (lf 1138823) (lf 1144013272941756460) (lf 1138823) (lf 1138823)) (node (lf 102816082665643) (lf 5903651732698609958920) (lf 102816082665643) (lf 102816082665643)) (lf 136903762043093) (lf 3260743)) (node (node (lf 112711552966797) (lf 139652205379668) (lf 112711552966797) (lf 112711552966797)) (node (lf 31339772698647) (lf 6789095450437302304780) (lf 31339772698647) (lf 31339772698647)) (lf 15369789637) (lf 13691347020)) (node (node (lf 117110136283269) (lf 1130491476795719692) (lf 117110136283269) (lf 117110136283269)) (node (lf 125908377215173) (lf 693636810148102166) (lf 125908377215173) (lf 125908377215173)) (lf 2007251) (lf 16644472884)) (node (node (lf 6375596055) (lf 137999849930790) (lf 6375596055) (lf 6375596055)) (node (lf 647243) (lf 1071975470918729784) (lf 647243) (lf 647243)) (lf 3211535) (lf 16644866148))) (node (node (node (lf 1409392645) (lf 8412535051706494795828) (lf 1409392645) (lf 1409392645)) (node (lf 130304007577771) (lf 792724803009429512) (lf 130304007577771) (lf 130304007577771)) (lf 1558295504352788506) (lf 3227993)) (node (node (lf 1433745) (lf 1144039663100264520) (lf 1433745) (lf 1433745)) (node (lf 106115288719541) (lf 7453250294686092181516) (lf 106115288719541) (lf 106115288719541)) (lf 15504023753) (lf 15033524264)) (node (node (lf 963870385950048390) (lf 1130494775867523092) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 98531217821735768159698950) (lf 7969714100451206758426) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 7986798679) (lf 17047175226)) (node (node (lf 864779649745649808) (lf 138001057824824) (lf 864779649745649808) (lf 864779649745649808)) (lf 14430150867) (lf 3277083) (lf 6715425576528734748700))) (node (node (node (lf 319495) (lf 954868686333313078) (lf 319495) (lf 319495)) (node (lf 16040452267) (lf 828737104535552008) (lf 16040452267) (lf 16040452267)) (lf 14832803997) (lf 3539301)) (node (node (lf 2214731785) (lf 1026943874704900182) (lf 2214731785) (lf 2214731785)) (node (lf 11732412989545260630046) (lf 6125039689778361270292) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 131407411962027) (lf 117658213859356)) (node (node (lf 120409073868947) (lf 138004682424342) (lf 120409073868947) (lf 120409073868947)) (node (lf 118760746287240) (lf 828753594659684388) (lf 118760746287240) (lf 118760746287240)) (lf 2089211) (lf 16644636744)) (node (node (lf 55528357437477) (lf 138004682965080) (lf 55528357437477) (lf 55528357437477)) (lf 1531272257522401300) (lf 3309863) (lf 8486529180390187106332))) (node (node (node (lf 109960827576452) (lf 8043699252721969889338) (lf 109960827576452) (lf 109960827576452)) (node (lf 12282388643) (lf 6272559594774731063308) (lf 12282388643) (lf 12282388643)) (lf 15772459235) (lf 3383707)) (node (node (lf 14161191059) (lf 1130494775062216712) (lf 14161191059) (lf 14161191059)) (node (lf 1017928978064244931) (lf 747678906165018644) (lf 1017928978064244931) (lf 1017928978064244931)) (lf 131407411994799) (lf 2080808)) (node (node (lf 88521223348365) (lf 134700912394272) (lf 88521223348365) (lf 88521223348365)) (node (lf 5167996941) (lf 7969822193439333613606) (lf 5167996941) (lf 5167996941)) (lf 3195139) (lf 17047388244)) (node (node (lf 1035927981531652230) (lf 792714907404632072) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 48934106488855) (lf 3359035) (lf 918844280247222312))))))
set_option maxRecDepth 524288 in
private def p20838 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x31dc0c680d1019e016c2af8561010a094c05b85a10cea18744cd89a1134a14442528c53133d313601b8039124631cc49f499b816631b44a580d10186016c2b1856106f2267c17882f708020cec1a3899a930b261460cc945180d26164c28945139526166528985128a26ca4c2cc190c3a19d42d081a3031a0344067805b0abe15840428253016e037c4c24c199832329414c81a3031a034406780c90186016c2b185610aca07e4016803102ce0de40b58981138e26bc06f808504a6308260cc2991296033c064805b03fe1294629894513ad262625281fa92973034059894f12be251606880cf0abe15842efc4b30a2107ae02d81eb0ca2177c0f8800d000a30620f5c05b0b1e16dc62640b3928a02cc606852d0a4207ac159855f0ff1251610280d1019e157c2b0850d131d16be334860883db0634061805b0ac6159409781ab01e232da059c1ed054202cc102898886c702f4067826883db303465a8c0d1972247401b895d0b5e255412a81a31296037c0c6805b019e251405b859f0cf615fc2ce86790b8a161c2c98c810186158c2b2806b03da0d8c0b3816b03550d8e60681a31296034406185630ac200bc07880fb06f2004c49a895b06c605cc04b4cb9981a25742d7895504aa068c4a580df031a016c0678945016e167433c858718e624d401c806b040a25324a2c08501022544656891c8b5f0ea44ac40b38346033c061805b0ac615842b282a118ea25f406f806b0b0e162433c867b0b3a16bc2ca8945016609444da89a918f232b41198235125200b404a8cb782d6059a4a2c9c9031a016c65b894501e604c420089c4996f068c4be80df1392063402d8c73125202041d180b6996b26d41508952996706340d589748bd719442f54cb192e60b3c4d946158cea1852657c60d0c4532b604485610aca08f41174cab84b6143261ecc3d016d31de06f80d912ee31dc4914ca981ea03cc4b18c0d129d329e4d382cf136932960468c8c994731840d54c9f80b6036464f4ca1807224f264fc09500da32762c5859699370b3c10c4c99980603ec0c54c9784ae08ca646c5610aca32324c2c50d1309325602d80df032206ac0978c430b9117a633485e89927018c0268c0498cb12cc1308c64992318c4647c60d0b3532360e7825d0465322e12c81f8991317d42f2c66b0bc9302e1a580b7181601b2643c019009632160c58166990702f40648c4a9903157c2b087a88b4b169405b4c7f92d230344aa4c7d84de0a1a63dc1bb05d531e604585610aca08c4117802d019e300a63bc1a3185d30360d38c0c98e7022c2b1856518e531d604585630aca00dc01c8929128a31ce07d817d02cd30e60738c38977f2efc47c4c718abe1584259850898df0bd40094c6d8752267a635c0e50bad31a62af85610a19302605e80c31811319e060850c98cb157c2b085088cef09bc33b4c23816e308c2f34c638cea176a630c5c90b1719d42c5413580ba02dc620813498bf10044d14677850a19dc16845ff8cfe17fa62ec67b0b29316e24a8c178a32305c32b4c3d8b3a19e42c945d78112012c050407780ca01dc2c2c569009601340c445838c4602dc2c285a68afb175c2ef857d0b06161c3108c3c98b3168405b4c3d987a01ba62bc6750c39315602f8061133d314e17a8401067d31460168232989f30bc4bd4c0d81163032626c06b000604ba2c0c5810b6604ba625c04d00e9312602e812e988f01345f14c45988202da61fcc3f016d310e33a85b2988316cc33a85a0987f168c5f0812e987b001c19e4c3b810602144b24c39811205fc6044c378cf216ba605cc0b0b0d30d633485be91bf078446f4c33880e04f2618c197025d30be0bd8c1e985b19e42eb4c2b8cf616f2614c37b0712275c4e88343184e278230cc6790c31309e1d080610336309605b859d0afa18ac1d94c238cf6167a610c1ab016e302c2e24c1f8aca158c0b2c08b02c930760728074983703e409d4c19825e01ac2d786790b0d16a633d85a8982f19fc3364c158b06177a609c04b00e9199633e8664981b15942b18c0c98230d6403d4c0f839a07c2606c10102d1302e33c859c981301440504c078752275a03dc06300f530160758074980715942b18c01811605a25ffc53b063611741f746778cee17fa5fec53b083e15725fdc1d103a614d22f8c67d0be12fe629e827505252fde2a585370586157233bc67f0bdd190e1db83da8c6b19dc31a45c18c8619fc2e045758abe15142ba4bf58ab611d25f9c63317e319fc3214671837611d221ec43d0a32191433b86708be719dc2f94bef83ae097c1164bed84ba08b21dec3b7077a0c2c00986110cf215ea5f5c415076a0f625f4c019005e0cba5f3c0f902410b6e2b282da97cb157c2b84be380c603ac03b4be18cd216d25efc27705212f7606380cd00652f6e07581a5037d2f6622c839697af148c297840a97ab03ac0d281c097a703ac5e8c06300e92f3e075806306b201da324c6790c912f3607c8122979711641cd4bc989ee15c25e3c5370a8a15725e2c06306b601e25e1c0ef17830b94134440f8766186433c862a8813103c2928408977f244421d8914977b14cc28f8290977711842b84bb984be08ba5dbc1cf0455196633e8658976b14ac28f8bb389ee2ec622c8570975f0d9421f4bad8212058a1e2c3c3078a00ca100c1cf04ba0802465c3af1195) (ReplayFast.packedGroup 6 0x7e00f89e1003e07b44e5819b01060b3c070825305c124ce63b837685c3301c02d82e083db24cc0f68257003e26f20f6c1ed011e158c2b0893301a60dd41bd824f131626b2499c01f01c224cc65289b29267007c33781ed180e066c041805b016e167433c85931265261601b80989267023c04185630ac215944d9822f046608d40188377131e0dec614803b013224ca4bac0c104d107b621d89db003f007c0f683ab12ea31a20f6c01f03da25d612d89ba83db157c2b081ed0a1924d61cf805b05ea24d24a2c05b126b0d2c19e41ed803e27644e4801f13aa0d2c17a80c7073e0384041805b0abe15840cc81ed1362094c05b85a10cea187419e8883894a14220f6c05b191a268c12a89451319051e06c8926803f007c12d824f01a6031421d85630ac226e41ba837b028d052649a80b6828f262c4db401f988a157c2b08c79028e094c4ba843b0336007c041805b0abe158448e80f701c20e8c05b859f0b4219ec33a85bd0bce18740a5850d0746031c06680c113a60d2c44181ed0431051e21d819b0106158c2b081470292023c1d5802506f125d6032801f0abe15840a4825318f2157c2b0850d010610ec070819b00b60e8c05b85a10cea18742cf867b0bce16f4032800d018e03044e9834b110608640f6814b01e2003c19d892f87f204f2441c05b038e00440e6833d131226820f6c16b0ad2159c11a81ed0142029c029839083db15a42af85670aca0e5c49780931105052621d819b0106051c60c89751359051e1d1894d13a5007e0a3814918de007c04185630ac207b404783ab06ea0dec4c2824f130e27124c2c561184e07b60f6801f8876158c2b08565059e302c011801f004a032c0668233130931be4e480830ac2159416789b1011a323412f8c190466268c4ec81c704aa263401d805b01c20e7c05b859f0cf615fc63789d498f30eac2864c458ac210ec4e38c278756171a605c43b059e302c4d689d318331594046856104be08cc018856307560de2605c2cf028e25d61d4843b010600342b485630ace15844ba894d80b626bc0468c8d01c225324cdc25f0a1925d604783ab06ea0de41bd803105ee0e6c4ba898b8106261e070834b184d25d62b08565049e035411980e9134d25361a589a104aa262c4a2c0b7040a00ec49ac5a10b1601ba006c0e100191b3e4f0840112bd169e2d380b6801b003436789d6923b257421d895a8a2330244e541ed8876271a006c00d0d9e272a04ac401026100364cd86cf012a07b46528c3b031a016c60480b70b3e19ec2de85e7128a14440d2897912ea261c0a589b3001a03d407b8219126a08d461c894d046e24724c3c1ed194a025465849798ac6157c2b28cb1111125d64a28145012a07b46528c3b1336063402d86cf18120b8605b85a30cd2182417049458d9e3062288c1ed194a1b3c4d98511012a07b46528c3b1336063402d86cf181202dc2cf867b0bce16f44a280bd019e0b3c0a5800d043208d4133492192f205b44a045118a2202540f68ca51876266c0c6805b0d9e302405b859f0cf616f449082cf02a2003c1a58c44924302540f68ca51876266c0c6805b0d9e302405b859d0cf2161c1a58987007601b2288c16b012a07b46528c3b1336063402d86cf181202dc2cf867b0bce05144ba8c0b000a00ec65089871242144410c4c0b812a07b46528c3b1336063402d86cf1812302a63bc37b076531ce02d813092eb05bc4bc8975039608dc10c4c6d817a31360678266988b02540f68ca51876266c0c6805b0d9e302405b85a30cd218242d086750c3a033c064833d094a07fc14c82de983302544b94c0984a626ca4cdc6cf075227824c2c379135d25de2c5862c9297094c167800f002205441b3821c928b07b44a289bc927f100409a493993ae0e944ed491f8b3a02da367c94503db0344067855f0ac214340f6467d859e221a0f6c1ed0cdf269412a89ca83db038404a818d00b626944b989e1180e020c05b859d0cf2161c0f6898e8b8f157c28645998cfa19bc28c4595839a0b3c11a82188a2308d460441ed80b6081401d806a83570b3c16f40b381a2033c6344095831a034406780c30ac615842b281a30166252c2e381ed134625dc288899118f208cc11a802d0062059c1bc816b1342021c6268c77035632542e58ca90cd224fc2cc8c73012a248a0f6c94b0346303465289850b2a30640f645958ad214842958085135a100420884710d9d07b60f68ca501a2033c2af85610a1a26ca0f6c0e10b8e252c0c6805b03da000c63a812f04a631120f6c0e1130a171c4a5818d01a2033c06480c300b6158c2b0856503da059c016802f01e20de409785b50cd2168c30f80b704a607ec4e384a518a62712109c253136907b60c680d1019e016c2af8561042603840f680b704a614344e541ed8b8e252c0d1818d00b616742d086790cea17142d9812f01e607b448f8c731271084e0b58c810346063402d80d90b2a084c11b80b70b3a19e42e28cb28b2b03644c285c71296063402d80950b2e165433a867b0b66167c09980b70802094c4e2498581a2033c2af85610a1a27822e3c5c70166268c4a289e08b8f02cc0d1818d01a2033c06185630ac215944c28c7712ee3134288899118f208cc11a802d0062059c1bc816b1342021c2e3867b0b2a02544918cad1325171e2e381aa8a2302cc636894b1332)) (q (ReplayFast.packedGroup 6 0x6744af412f854204ba2dac56501a615840638563001a05a40168233181200bc1a580e1073a007c02d8889075a0ddc1bd89b3010a30921b3c01f12e5025600f800d0ad2158c2b2825b01c202544b4808b183e05a401080fb0c46007c63f896918ea016c1ce83ab138e27244e282f5181d02562b0855f04b6143404a801f11120e7406680c701c2096c006805b0ac61594497896d010a094c6068169016e256407885a10cea16cc09789850542267a04ac01f07560d9c2b185210abe14ac04a896f13b230344ad84110802237204ac941194a007c444839d019a031c070825b001a016c2b185650d8630340b4802d01e207ec25289350b06187c1298669136225442da80948d872504652801f11120e74070825b0abe15844b282530d85250600f888907560e7406380e104b600342b1856513a226844ae896f13b20954042894093a3007c444839d018e096c00685630ac2159460c8169005a08cc4e8825318a309544c849d181c2274260cc01f11120e74070825b0abe15844b182550d850d9e070825b003e00342b485630aca0d9c4b4808b183e05a401080fb0c46007c63f896918ea320402d839d0756271c4e48c191389251e0458c1f02d2008407d862398a203521b3c0e1130e007c44483ab073a0334063862304a6021412d805b016e168433a85b306ce251c4c2c01f001a016c2b1856512da30340b48959005a03c409782991915251e00f800d00b6158c2b2885712de2764606816912b603c404a43678c460214129801f11120e7402d80b70b3e19ec2bf83ab018e096c4c28085003e3204006805b0ac615944b6899f13a605a40e6836701e203ec0098039128d261600f888907560e74063800d0ac6159442b896f13b226844a0cc0d02d2256c078893f854224fa311c25b003e00342b485630aca03844c28ca512ca188c0458c1f02d203ec4a08c2718a303a4077818a9283007c4b28c0d12a2158c2b2808b001a05a407d89410072320402d83ab12ba26c44978c1986ce303e1a5840100da0cec4efc6190b0d26164c380e104b6007c06383ab130a24bc4ae888904aa0e744e8c25b10ad24be00f800d0ac615842b2896d125e26b24c2c01f001a158c2b0856512c624bc4c8495d803e00342b185610aca25bc4d7892f98a205a2444c19d03422574606897090af157c2b086c39106160e02d80870b0624d200fc0e10c46007a288c2cf0542215a00fc511003e26da30ec4a704271664331401f8a2226f44c285df13ae0d2c444808300b6144410980b70b4219d430e859f0cf616f4108801f001a158c2b28ca70d860544078800f01ee0cec4978952911314444da89a71832097c44449858a2226f44eb8984931b26ec2008952930b0eac06985110106016c2af8561130a26346528511134d263628889bd13ae0eac0698511136a2226288808300b6157c2b08989111126161098889816e220c4c245118c4614422cac5630abe1594444451193ae165465289d10a2227444e5808300b602dc00f85630abe15944a6898c93af06640cd89c893a316544e7c25918e1239e2b481a908e2158c2af88e6930b168433a861d0b3e19ec2de8935128a31dc4e346238742188a4bcc251181d253616788889297157c2b08882925b19ec312487b811a095c06a4375811e0dd2311c3a313a916562ca8623130e275a2cec0ef0381165631189c50c46007c02d89d703320e7406980c7010615842b283ab13a6267c12a80b70b3a167c33c867b0b2616f42f386250b2a0da4003894b135a07b4117892d046a02622cac2550182031c041837b06fa0dfc4e7892d03da014c4d685950149188e31189871396188c4c3866f06960e8400f80830286003402d85630ac2066405b85a10cea18744a6898501de21ec0478379004a035412b897890f70e8400f8c6f0b3e19ec312834b0106158c2b289e113b626341fd8369059e277c1be887b06ae2742637c2f513b526164c3856908e2007c2b185650cfa26324a6c33b05e20bd462289da8c47188c4e489990336272c06983a1003e020c02d855f0ac20eac4e382f51266220c49a49338c36187433d86750c4a16841b480b706fe094449481ed1351188e1a583a10106003402d81990c4619bc1d680b70b3a19e4315894d07f21b3c06680c70ac6158409e802f126525362d086750c3a167433c858706960e84491c05b18dd188e0cc80d3019a031c1d08083001a016c2b085650c460fe465080b704a609544d18991080208cc4a7802d0279188e1d5819901a6031c1a583a10106016c2b08565195202dc1298255129a264417a81ed045e0cec49182350c460dfc64789849953016c2cf85a10cf619d42de861d18ee0cea650c3ab01a60e842af85610b3e168433d86750b7a187463b888312893236066813d1243066406980c7010615842b2802d01e203e41198151029a0b3c4904c778332007c041800f05ea0544167894c988302dc620813098df01b4003833a988b158c2b08c29811e0de2613c06704b20352605c3510765261e2af89868bbf157c2b085de85c3066404182e0980f03044c7c0d304cd26362d086750bb626cc0468c8d134a19bc006805b0ac215944c78257040a072411981f1004600b414c82a10276257a2efc2610bbd07ae15081ea93170e841cf89d2931309544c949878ac232aa170c0f7054204d20f6c2571959) (q (ReplayFast.packedGroup 6 0x4d6097814f0ad2061c4d382cf0ac615944bd8927137605bc21d87ca80ef01dc04a899280ef02540978077026a012c5e9414f8096018c60e41358ad2159c1cb89a7059e249c2b1856506fe21fc21d89ba80ef02540978989026a039402f81990106269c16781cd030a167c33d85bd0bce086411a85d700ee05ac0a7814b01ee24720c2c39f016e038c4bd40778096039404480630ad214842b3852b0bae02940c28077072203e41ac8c32826b02542b48567072e061c2b485630aca11c44d382cf03da10ec443412f801a240a059c2cf0269025604a812f016625ca0f6c5651262260c0b7837f0f9104d62b48471001a158c2b28bbf110d04be04a80d1130e272c04a80d1130e276c04a80d1130e02f406780c9018615842b28135028e26cc2888232812b04bc0a38095011a15942b08257046603b42c0412f8aca02542b0808d04ae08cc00681ed018204bc2c088f8825f02540f680c10aca15840468257046600340978581121107b62b082570b8d04be041812f0ac2025404682570aca08bc11a81ed18aa262c1bc8987018215942b0808d04ae16041194379801a0de448845818046144600d807486f3003447f88fd11e20954020837f01ba30f404c4095812a04be4eb888912d1025604a89cb012a276c097809512e604d6167859508762782097c9b3012b14b42908095056604bc4b4896312920a84290855f0a5625b42088971080221b2097c095026a096c2968521056604bc61d85630a5631544c3839d082214442c089c7133227144e4895505ea100421d8869053e26fc40381ef067e24cc5e183788b0314ac2908411130e159416785810b2a24742c289a113a62764150840110a916162958521082215a42b385610aca247421d89a313aa0a8442d885506ca0ffc42989dd072e0e440258bce8b030e7462a8595123a161407b89a113a627642c0893e8b0b0e7421d891d1346260c07b82a101c630fa288c52d0a420acc00685630aca23fc47b8909177e144209ac52d0a420acc4d489af1322254415089510ac6148429589ad082226c4200843b10d1025609a809512e6051c03285ad0b6a16145ed45b580ca14b429085b48b5b272c4ed856913c210ec23885630aca19f20a3c00d122d02564c3809501de0194006852d0a4214ac0a385df11f1051e04a80ef026a003429685210aca14ac30481471392268c48a82cf0b66101c2d682e5055a270c14d87228c1303bc032800d0a5a148429589110bbf16cc20385ad0b6b0b94156836786ce04ea2d6c1c517b6108403b4147873a025409a8c3b0876051c33d864b0b5a16cc1fc84668b0b161460245b380ca04f41b3c0191809051e21d839d00ca18942d68367138a0bd41b4837f028e24a22d6c43b001a158c2af8565129a242204ac12f0b5a25840718095130d16b64c38135025e02541bc858106ce038c4c1458181c626021bcc0e312f90d9e21d85630abe15944a641ab801a038c47d407f809e01fa09ac065135e0e7c4c8805f001a24040978c3b026a02dc06e8925028f012c60e4135935e26b417a8965136210ec1cf800d120230ec2cf867b0c4a0da41be837f135624940278c1c825f04bc1298251133104be62889a8812b31541ce8c3b016e167c2d085a30cf619d433485bd0bb6182404a80c100ca00340978299026a051c47c41358182019400681351212051e03a8019027504d60608065001a04ec00c892100ea2efa097cc55026a06ac0978962826b31544cc812f84b6157c2b081cd110607da04ac5a30cd2193c2cf867b0b7a0e744d489af12ca26c421d846707f2323200fc6690b59003604a89b5012a26dc04a812f003e15842b1808f001a159409a8169005e16d41bc413586ce007e00f800d075631140178c0312cd04be04a89b7025e025409a8ca506ce30340a3862318120d9c2b18565011600340b480f1181a24e402d8581010e02dc2d086750b66257c36781308b03016c4d7895b13b202142008c40826b007c444812f0cde02541b3808b181a051c2b18565001a05a4078893900b6160405b85a10cea16cc497812f012a19bc1b38c0d0ac61594045800d02d203c40a389390269160604389da826b26e465a8953131a021c09a412f812a26dc2c085df0b0204bc4a08095028e31a412f88571371250600f8888828f003406f8c4f028d215e17a83a5010e26242b18565011600340b480f1181a016c05b859f0b4219ec33a857f0b66269c42b892f929e317c09848578ac61594045800d02d203ec078805b039a004c01c8942825f02540974581812a26dc04a856501a6031c2b1800d025e05a401680cd0b021b0e25981fa8b0302544dc839d012a262400f888901c2034c42b412f803e259a04ac095139602540068581025e09643618366825f02542c0801f001a158c2b0812f011e0de40178c0312e504be04a8939003e22243378581001a016c2b1856501c20d9c0458c0d02d21b0c07882571366021405b85a10cea16cc09746c38ad2158c2b289468b030e7406680c7012a007c006805b0ac6159407086c3111225046528c09125e30340b4802d01e226b44ac8085016e322c2d082990b01250600f86c31112025433780e1073a034c063800d00b6158c2b08565125e30340b4802d01e208cc4d6899f12b202141508c3e825f016c4af812f134924be00f896c8d8702542da83668c47) (ReplayFast.packedGroup 6 0x120c2408032836706e40d980d49283047414a493f8a4a15da49cc41b08dd24ce13782d289ab11e426a4931876e10fa109c213095124be02980a292530dd461482f71795249e4948197124d24a64948b1f033e2d32494c19d03320684590492783360664595492598ba186a490c33d13be01ba48fc48509c5247622d818a922f277c0364915889e11640b180190145244e02580a29223041c13b8160921f03b4485c04f178924260d3813a920f06741508c48920703ec0d1817902c1240606e80430702026242dc4ed10b504260b08165021211122c2c48d0b0923fe17280ef187205fc02882430146220c47ec45d0a7615c247dc45f0ae123e62a88572845f021412982cf045d23de13a829091eb0e8c30748f1804e04ea2a7c54f0aed239e01b8351070201b4444cc9d012d221e12d82669107048c09580fd052121fe20e83bf17fd21b6179833a90d313c4125485b88fe13a2367c5dd0d9d215e01b806a90ab0e0404b4853866613cc5ec48078ab610ca3e5c5370ae119fe1eb81108cf70bcc19e45dd8bba17f415c421b8bd6086a33cc2fb05f214d233ac19b0c1d16060268bd0877b049c22f8186856301442c042ab8556149c15843bb87760ef22c1c3a50b0515f6030857c82d3094c0b44673810a326a336c0e118150b8612a82e08cd70e9c62946698102327a333c19118e519861d0894480df016c037406b80b601aa038c05b00e101b602d806c80e7016c039414b8106052a0f8c05f03e1026604080988137020404d421b810a086a0a6c083029905460418150867b018419e436b810e0daa19dc06106750cfe030833e83ef017c0fb41f380be07ca0fac05f03e904c602e8130826701740994369810e0da204bc081012d0db6043836c8cab0194625463f8cea18fa2d5c6750b55183e33c891e8af719e42bd45f98c1e17e22f6c60f0bd918e632a86388c53195431445c38caa170a32dc66b0ccd194e335865a8aff19fc2bf46518cfe1982306c60d0ca518c630686308c2f183430b45d38ca2174a327c6690c9d190633486408bfb19a42fe45cb8cd2172a009c67b0025184e33d86128b9f19ec2e745198ce614622bfc66d0a31004e2bf80128af715ec00947c981be168602d85a08e470b3c0cc825305bd1b3e02f89788d8703dc02e8c308cfb019c645466f8a922ff2325c08d17dd189e0468bec86e3023c1b840a9811202a2052c08901490a5629e829483f3019c0fc4373811e0dca1bbc08f06ed13962b084e483fb019c0fe41fb80ce07ea0ffc06703fd08ce046823284570234115422d811a08b2312c08d176d08c604682308af3157c2bc42d78aca0b5a2b9c55f0ae515de2af857687e314ec1f844478ac6111a274c56109d111262b184488897158c22544458ac6111209dc06502750506032814080fb018c03e40a38112028a050c0890141029e04480a6827f019409f413d80ca04f2251c53909450fde29d83f687e714ec1f943ef8a760fba1fac53b07e9139e2b084e689d7158427544e38ac2138a03cc06300f10a4e29e8292852f14f414b42918a7a0a422aec5370ab90b662b282d885ab159416a462381162eb20b1c08b02c50586045816082cf022c0b3444d8ac61132305c36100e906ae04681aa8c1314f45ef45e9809e2f3a100c0670401179e00689148bbf003448945db801a24422ebc00d121d171e006890a8b7f003448345bd801a23fa2ddc00d11f916d600688f68b5b003447a45a3801a23e22c0c17f0b011436032850c8b43328c035459f834a16560328c1a8b0b122c019458181ce022405180a117660702288c065034a04ea0b4c08503320b3c0b4814a86cf01940d283668a1b012c602421d89ee0e420b4c21d0bd216fa097c6510c1502de2ed86750c0d02ce306862680ef19e42dd4075816601dc04585630aca01d40d1816900420064602812e80eb01dc059812f016e1444031856900ea307405e850c816f03ec6418c02816702cc12c806700ee303404585630a5a14842b280b7034603bc0b4802d19162f0415740b78166019c03b858101da02da2c0c0b3001a273c48b41ab8ac2159464b40b38ac6159403b808b0166068c0b48019004203bc606852d0a420acc00681ab00ea24220d5c5630aca022c0d18169003200840778c2f1902303403a800d0ad2158c2b388ff122223dc150872d06ca0e5c39340b380ee02cc00681ab12111446026808b0ad2158c2b28c868a1b062c60f40b380ee02cc0d5c0ed00c602de04585690ac6159403a8c130032013464240b3981a022c00688ff122223ec47b825503260a8448b808700be00342b0856504b606ac1cf80b70b4219d42ed80b303ee071c0e68233120102ce12d894a80ef01dc0598c6512e504d6216846e816704d44de850d00ee019c05980eb00ea006c13086c28a1b04d40974379801a2efa10cc0670d8504d60598077194a019c2b380ef026a051c10c80ef04b2099a09ac9cf00ed02ce09a80b3136904d605989b900ee02cc6528134816702cc4e389c90876239c4be422f98460872059c077194a02cc0768259194a019c2b382670433304c12540b3801a02cc4804095811a2ee203bc09512ce01dc04a89b480ef02544de8567012a158403b808d04be15941178233049a008c00d800d183a240a03bc5610abe01dc0f6c0d1019e143203bc09500ee26e20c2c5a3016d)))) (q (q (ReplayFast.packedGroup 6 0x286e5068a1a962b11641974a5d80c629641a48a5c954b13ec2b94a6b804a005429d85390665286e50d8ab2949b27dc2b8409987d60262506cb41141a0d040318025002a2d142f38343162a29aa04ccb4b1549008e1d0806300b2008c526808504a2183c2c98b63099a033405d8063004a005427984f5014a0dcc51989ed14ce08dc1bf80988047032c0118b4d045a2d8e27684cc969b13d42664b4b87d62c5a305c60b0bb52d260ad8b4784fa0b5a5a2c06314e22d061a88a0d001a0d041a58025002a2ea458ac3eb16292cf6012801516292ce629c8b3789e62eea58ac333065e13cc5524af5966e2bd2569c06715a62e2a57ac35516d9279e0318a0700ce2c0c4f38af4941b283458a4b37840a1af2506c34b00c62832595c06300ce27ec12a8a0294170d245054aa58042005409381230a7a2eea50fc4cd099611f425149f7819602ec26684f504cd279e102868a8be317c414649e593ca2cf40b88ab093cb05cc0b68aa486d30bd41b4498b832e262a490c92113ee278c0b789f4924324844f38171143d24860b9816d13c91a160318081010e1a144f5838914b5004658f8a58800b00440028920964311dc2494b1f86960d445cc4b1b96360d2c1a88b0c9637018c503834314092c664928096962f009400a84a106652b8627a857095ab019c5b94ad380ce018c566c34906aa291233bc1e10ced294e1028a528cef19dc4b64acb84da078423b896d0a82305a556c68b155a1a5250dc06500c629cc50d83ff14e12ace03284090d492ab60f786b09543117c230832e953f0ef463e4a938d621a7419c86a4944b08145b14a0f89ea257414849e180c629641028b6893bb019c03282aa93b70d7403e49238b1a187c1a589228afb15f40f949d985e60d1419d49d7824e048422f83ee9387012c4e149d5809e30424e9c2f706e127460c98c20939f03d40b8814c82a310ec0a849cb81fa006c13c8120939302ec05c82f700aa00ca0fbc25103ed270e0728078937b06f423849ad830e247407d8c008c8f196c323495f827a0aca478c7190dca04343bb485395ea2bdc1ff8acc804f019409e802701a91c0e03381fb005203522e0c70301261b6a21ec273028a10f20bbc5c102ed1b5e2b285708dab0efc368c5570a691b26026807a8a2b0c1c1ef86370c76194c2fc84990a2a0a2235dc30708f2124a356c45b08e11aa62a885768c5318a432e469f8aae101a34cc27b022e0a5234bc47b09a11a3e189832300651a3602980a88d130224046824a8cef257c32f46038112023427a824a89d71a6434b86ad0d761a3c33b868905a2270c33b88f10d1a0514301855d0a8a13ac34f82170dad1a7e046808b16922d0414d8b4a8c07022c04489bd0126009c00b8429085a048c301846d0d3e023c044802b002e214c1c9468d8d1a113c35444eb818e0314047808d0a46151c2a284ea8d8315142bb468d8d1a1aa235dc6ad0cee1a5c16888f10d821aec36484590daa1a3436846d58d8219dc35d80c5011a00a40458145135a1b5410b8b49163a0a7c0fc8b40935b023c04484ef17b11b26478808901161b2404989b90da2051454f8a93053a2a824d1c1df0935180e0458089137a180c4d1829f135a2b2a4e3c425133d27161bf837d1529270e062802903f126fe211899e937b2a7c549829f153526ee31c83d8872f11841cb44eb8a1e13aa4dcc44f0d190b4616886b6936f109c1f749b58ca617d24d9c26d050d19de044808b0ced26c622b841b129526be56e816f14f526b60b98b168d4f077c4cc469384ce0baa346c08f0116112233bc45b0376061a168c2d1058a060c0dd86ac85a3031401481f911e20b4434489ad0d2e1a8c0138017058a048405c8bd1056a030c34986990d1a1aa40a286a7136626bc4d886770852070430149b38d1a02e400b8bd101162c6c5078205163126c605c801717a20ad404589af0cee2d141fe8b468cef0a841028676935f022c51182a1144926b620f83bf134f152420646a3811e022c22889a685a30b1435182d10d2d1a8e3448693021a1a8a168c6890d32009c00b82c50242031401481f9056a23c44d6827301161a4c3548287028a17bc5658ad10bfe0a8416849ad811e022c224844f0d5926ae1ed89a9850e0ef62fc863a83070224013801701160ef40c149a78782112a478c0c311e112b625685348c0702240458b3515a205cc54d44d3842e0b4c269865b0c0526963298492933311e424a49939332264c5708171155926664cc8b38934702240458b37153e05cc56949a18a7a15c24cfc5490ab9266656a81731541264e0b6816f150926460b88ab2931b09740e781fa83af014c05241d583aa075c29a498b81ee25ea4c4c25704cd261e032840892870f1c4a1498588f212624c1c37f06fa2a1a48bc9170675260622d846e92fb065c07b814a8cff011c33f497b80ba31024bcc5550a6925ce25184f309ea02a2210c41b08420cba4b8c27d05a925be230809f031525b623b849492d3194432b496788ee316a4b2c45707dd258e1e38446825703ec0b0412582560064092433787820fba196c32d003a0cda4b0c05307120bdc197495f8bf20a124aec5310945256e22883c107e1256613b82da92ab09dc14a49538aae10424a8c31f129f0efc1f9494d863e0fda4a5c3bf07e1252619284a2928f11fc271494588aa250e0ad84468373) (ReplayFast.packedGroup 6 0x30a403a437980c6175c1bc85e68f7709dc16a44af89da251a1c8c4af0721192e26f864a8c4b097431247b985ee0fd23dac52705a908ee0f1823a8f5f06ec35646d383c2125235ec4290ab91a1e34f859e8d0b10741f7465984b207fa106c20d12da19642f142a5854a07f2341c27705ad15f61d5825f09c2142a002c0050af907de0e681f6804b00944c88b3e8d03115c1f841f1839209540f8462781ca244a2ecc3c1088d173e24480328b6b073c31345a18b6a2dca28ec0eb13b5142625981fe8a0f141c28487b903c21eea284c1dd03be1f02283c7ad0f6a078c3d743b18a0e034c28443918a461474294852f17f609640fd438f839207c40f380218b9e176200ac0ed13b50006000801500420d2c032806306922862064c45d07e901660bd80a2802b0054000c3b1000101161db83d8802b00841a58014804b05cc0b68aa6802b005401083ff156500560108063130e2d34539400d88521332000c00d00c60e3c00080451461000600a800100c60e3c1a0800d00ca284c07980210686295c34084010b4216c42d4839100ce290448285bf00b2009458b8a310392004c17a8a5b01770e142b8402580c6019450980f30216032405d83d3022205ac0e089b10d490056031838f06822974010834314ae24142df8025002a0cbc19883e703d712842b840018b4216c42d4838f00c600841a18a57001a019450980f306820204000868513d60dec0f54681871e018c52f45a1871e018c010800d00ca284c07982b114bd0e461c7806300420e840068065142603cc51486810322038c2d08c43072204c22d0c06300ca284c0c880671482016462c825514a90e462008a5e871f0d2c01042b1833e1004098402180420ac40068065165203cc0708b9d033e0e8c0328b2900ce2dec02c82ab172e09541508683187d07ae05d8025002a028c197816b07210086158800d004207ac369803900ca03840358587186e0e3c59380f3120e2e4a1c7cad503d7032c5e140218562019c0108b5516ae07ac2d08243071e2d4410280bb002a028c4bf80630bae15c422d86bc871f1684121897f00c6175c2b8838d071d168606580bb04cd0e3e1a88b5a83d72ac406c80651646019c5aa8b59033a09540f5820516a100860328021071e16840c88b268b430ac400680df007206b42e4858b0da601aa1c8c3d302210e3e01082b101be003401c806700ca0e3c5bd8b29032227842d0438f86820034158802106a20e3c34383550f9203cc1c8468780c6175c1a08067004a0054569899d0d0e2e1a3e4c0630bae0194012801512ae2cb459886878ab62a8452643918072064464a87c9054208145b5438f8d0e008600680c902d600841588351071e058c1aa817300c6175c1a08391158a2b1c4958ac90ab6201c5268ac0900f009400a845307ce0cba1c8c2b1072202ec00a80a3014213dc064802102c6114c03185d707122d2c2b843918176005405180a109ee0324010816308a6018c2eb8341072229ac2b8438f82da05ac03185d7017600544b589e5169e0e3c05146d395aa16d61028b648563018c0068a590b6a0ac451686ab00c6019450b819101e604c462185c9121a175c06480bb002a038c0d6816b02e605b44f78a270146028448a8bc88563018c06582b08d8f117c4a545b580c6019450b86c70b691b3601f817102211b2e012801508ae2c52363c0630d560fe452c86c708521ad2363c341100d16d653883fd14dd026629783f4804711741df83f4801b003404c806313e6008c366855b0da5008e00680990d9a283406580630d8e1b2c4fb8023145a0ac65e18a50804716d447983410192019403183790686281450a8a2b033e15c4158855b13da03740118041146527de006809900c627ce52c89e78686295a365c0990b6a06a423845b58042005422b845b02462c6a1bcc0cd019201940318025004214ac29085630b6a3114601841108020de436548f380c6008400a853d0a76049c47949cd8ade11c2363c00d0132019c0318467948a0d0c521400d86a20d2c00680990d9a0d045cc89cd0ab61aac2338b5b08da15c44fb8b9488cf2e642ad8b0d0352119c1fc843307d211c2233c021002a1a9420d86ad02450f86233860d0b710ec62ad86b48133279c1a586cd06820ec400a80250132018c19783eb13ce283403289f308020ebc36343b1802a0d0401280990d9a282c2ad832f07c201942088557059201943668341004a005404c832f07c2104429383eb0529026650586cd068201941d883eb0ab610cc04c852b0a42104204cc3410d9a02641d8438f871a0e3c2b843b1941a279c1d4806500c60d2c4f9840100c628241d88b129413020404389e307122822589c063165601944f9819f00b2286e50d85a693cf279c03185d70d9a0d041f58b3c94171b340318a0b07d628041a58b0a9417282c1a080630696280403185bf16792bd62dc8a1b8c1a11aa505c0630b7e1b341a08b0b004a005404c832e940f14cc29384108d9b282c5068a0716261b3450d8af515a51b36589834906961b32589c021002a116c22b8122941711bc3554a07940e0d2c1aa8b12940f018c5058a06969b10043524a5d94ba0d2c1aa8b9a96970d444e646cd930e01940318a1908021b3250dc98700ca018c5378a1707fa1b32506ca1b069628325a2c1e3051a2d064da849a941b286c50683551755)) (q (ReplayFast.packedGroup 6 0x8e244ac31907860fd2449c5531321217e047885e879f158c1e746d1971e2b0c11b8b66879f209c368415982b20f3a368c3c70da122462b88c99030d223e12b822a90c7013c03d4861834e04f242ac04310a90b265a3868305910de61bc81870316022c42480fb00aa01d442fc2f7006521761bb848105ee128a425c0f302612126018802d0ac630040688847988a01d2422c4011315210e13a86d08c97192c52a88d082ab0554223483d8aaa209c29a4837807201b2105c1dd041520ce0898032905f0b2c148482d84f209ec019482784fe209a415c2a70a6920a62018534904f0a0401948258d320a5413c80329043047414b480d88be0f14019811507e11f9604f83968f831a7c2ab87878a660ab23bdcb71120a293a362c13912a519c62a586708d7703f407f85348cf313c42b085708ce30a04156422f839a08ba1e7c3cf088d16d611389708a8b027c125451988b615c2282c77f0ec210543c544d5879a0dca24cc4990ef50f661ec877c89331e1c20a875c87b31d7c20a8788801b2c9c006841313010bf65a0828485b728541a58b2c83670adc37e4135964e011622d8670801b0bf45938045084e0032022c135008a13543a6415383c21f92022c0450a9e1ea4593827d0a9e108c3e0845b04ee19c429383d9113e0b6c3a24045808a2c9c13e82770a4e14cc4a2815307b2226c42488a51056078c448830716550116593804502a706ec174845b17e90116593827d04ee149c0a9804503661d141ec82db876e0b6a1ecc42d15810116593827d04ee09ac299894510c212641ec850503c60114183888f16a22172282c3b71376210a24cc479093220cc410882f076a150c60b86ba8933211c0f1867882a709f413b81b3104e2264422889710be0ee40a941b38a66251209ac1350366126426ac7af164d01164c280448933153c45843d99052296c41242fd93022c9a0d9cb27084626020a9c54305f904d60a981350f55056e16282e8826b2c9c0ad81350932116c0dd81b311b220f446183b7060e0f6431b86531346205a24cc15b026a2c9c22d81bb03661dfc1db89bb0ec10bf623c8b54826b1ea40ad8b27113e0edc09a82db9376224a09ac45b0269056e0ad8794836710b423a4153964e1ebc0a985450e99054e0a981b305fa227445782db11290f4629e84d485fb056c47488d1106e236c4638479076a0c241ec86370ca612640ef880c83672c9c22d856509f21f2a0a9c3d1164e2c34450864b05fa14f4425882d115e228c0f1847902a6218c362854304da1464329896d115a14140d942fd82b62c9c2da82fc9143056c45343d182b62c9c2da853705fb0b5c17e83d090c310b459e467990c22d44450450593c20b520d9c5730d5a14140d9464b876e0ee446643d18c9615ca17ec5650a4a0f4433c82fd08b60e4c0bd86ac8c8f191c5d745cf890e173a319c63307b5252e20e894a96af32441d949f393e601123f5c1e30fd52d461368479076a150c5a8498593e626125aac1e304da2d462bf865713311f9e0f087e68fd71fac40f4aa788be2a9a5a7c1df0ddd2d3623d8b4b8a8207bc2544b3f80620f424bfc58106bd135627c857082b7056c16b42db86ca0c24022897f0c6e050c32d84d505b52cf62a28ac0858f0b1c4e34b3186122cae0228b2993e6126a593c79b16471b043cc4b1b8a9a15da4d5c26d076e26aa325c5650c95186e58d87568b5316a430d4b1b882a1e02522c26d03ba291258bca19087d2c5600d8031065d25e629c847d12f12c4e18b84a2816f02dc16f400180021a72586c08b05ad2b5609e82aa95a70eac2ba4a1982862862564c22d05a9071605c80c3038a060a2dac15705ad054e5a38157168e16d40a9813c958f022c044818894170dd45058410943328642bb4ac584ae08b2560c2c70ab916d613e85510b6a0aca325c2d50c9614d2559c1b705d5257e13e895e956307741424aa7877e107c1f74aa185ee0dda4fbc3bf13ed24ae49587b494e7014405047e983c61fa24fbc41f13ed29c6017801d024129ae07480a08b6b16d416a47e783c61f9a52fc055066129762a9853494b70edc4ddc3070d7626ec32e45178612145a52ac3b511b5293624184a2948b0adc1424a2d88022a3a26ac21109a926a64d483de8a2f043428b89848fd707843f54a2b8a960b0c1564a298bea194c4b64a2784da0a12314c3c70d3d0e0e1c1862909311fa60f087e8944b149422345178cba197c2fc86390516145c1ee4a198a4e0b5a3dac7b50aed1a1e34384089427151c25d4a0d8aa612ea3dcc08f006604843dc4a0b81a204ea504c25704652816017801d024d27de2a4840693e718e432e49b78756097c4db49eb8a9a12ea4f0c25f0af126de1198031185126b6157899d834e04040b146eb821a1baa4c8c3cb0a6925fe1db893117e60f624b5c51b0ae1255e0d182ea894f0ce42534947860e2faa4a1c32909451b8e08686e2925715e42bb854d0af9248e0d181c2922b116c4d6422f833208ba489c0e112452436075807c9213037c0d64907874611aa2c1c0e10b051b3607a86cc920b081c51241518336054236ac53b0da9215606e885491cf0374473467384a619ca335c0610cd519a601b866891e7115c4db42a583a20a92284c2590a11201e12d8bc28f93069409e47c188aa250a2f3c101121105962b1856502ce00bc2b0816501a2) (q (ReplayFast.packedGroup 6 0x1740c68723067a161c2c58619186e31240078a89074219845ef84a517710cf60c6806d06962a22171cbbb15090b8606f806c826709540328a75033a0a8417186070b5e310c0998184831b038407187c08007000c544414994fa001612a8a848007147453e805f031a0e840018a75034e06945428a77151e29e412a808301c631640c2860f18ae16bc31582e113c60d2c1d98807000a0fec5468a91067a12941ab8a87007a2eac0a4857d03de16da002c51d14fa000c53a8a8504aa069453c80e305c2278c1a583a1000a21a45484005800a241e1028a7a90d3034406784a50a1e1b0426548078a3a29f40018a75150a09540c681a714ee020c0d28a7901c62a3c02f83a114350b8617088068def0d0c43642e18742000c53a81a714ee020c0c6851d14fa017c0d28a7901c62a1412a81850c9e2a3c1ae8a8d07f6241a001ca2d05c229e41d080e30006278c37b8a8d017a276a170c3a10a3a29f409781a313c629dc5478a8501c2100417046f78742147453e83ff0dee29e409781a313c629dc54280e105c11bde0c680e30dee310c41cc5c9035d1bde28e8a7d179e1bda403c0bd00f907560ea82328f8329e409789e28e4700ec53d451d95221474540433d86ae2f1419e45b78e4629fa28ec0d1017a033c25988870a162634434450997da2a021b3c4b315210a6e07088388267002c624412f81d62a245488a851502201c12d8887150614741348a8d0a1229f412a829b0f820d9c53a819d026616dc09782e28f830aac0d28bd300321f0409e4509896614245ce8bf709ea131a5f6cbe3151203bc53c80ed13c6035c516800297d72f7c5424be387462a3a5dfc08f13a32a2c5df8a8880c7018c07680d485bf064c0428253030a27442d7816b0e460b7c53b82cd02c12f7e042825318b12efe5df8a81151e243c4c180e3073e0ecc3168c57128a0fec00a8a8c97b70d6c4314bbf86862a1c0278bbe83a307440e782d497b30ea45474bcf85422a125e2c2f3150d16ce0d285b2978300645f14bbf868201ea5ddc1a1151d2ee64c68a7e976f2edc53c8511020229dc0cd8a8e976f063c2f38a769767065454744ad896212b225fc4bf09ea287a534c343069629a25d6c0bd17a11bae375877e80af0e6c02b84610249115609c840b8aae102a0aac45502a92eae1c0837d15151ef636880250f792ea623884368def0644099c3ff026504a602881288ddf015409446d98dde1bdc08686d8973b26341254b9b801e0cea375c6eb0e412e5e1eb83450ea52e4e15b86f4966703b403e4add877e2972563c11d08be2b1a0b7c4f315b90096012816e95bb1174192839895570c7c342494d88ae109c4a64aa9884e1a02525c2bf055d27a627b8bba935f26bc56749e595522ccc0b88adc922f05c4555484f93ca213a335ca4b13d208dc51740f7832e03dc200866b122e187a4acc08d0116256204cc45d064a026446c4b8f811a023c42d4b1989ea0cac25148df8496213607480a2907306540d747118e222076394810d0db5203e0b58b188fe31fc442681df10391fa63f4883903ba203a404c8df10112e1630c863c93bf277c4a24493982e124a308c6190c212dce1d0840f12892c6606e894506fe2c62333c0e10ccd2dae38f81e30f3d250e08687b283eb011c4a140b784aa0a8405b81f485a709bc10b82d28417322410548fb8a7623ea552c54d15492d9602880a896c713ec47c4b5b88ba0c941f74b5980b601740308a1696ab14ec2b184510ae12d46227845b02c5268e22f89a2814b012c0524847908e0bdc03a4b3b9362115c20d8ae780aa0fba572c05502412b8e22f83f48d0b0efc3424adf85362b7a54dc17302da2a6a56fc25503e91e1e292878695b715dc1d84aaf88ba0fda551caa302e205b45574aa3954605cc59d484f909e2a2256cc83f14f905be5468adb02de2b9a56bcad702de2b8a427cae502de2b6241fcad102de2b7a411c1dd03be213a40cc819107e0774411481983c2077c40c4b3d807601b2596c02b066104c607b8130965707541154ac382ca168a560c03700d92a76049870c94b706a422b847094ab02140418a9c949f293c5bd82a1172d293e14f829d1709166e30b859a84bb038c0d641f9839e09740fc4981930207fc08280cf027521860808860942b0d241d9491d89da24724f0c44f088d276607c813e936f09840ff48c3821a26ca44ec5331139177614d85dd1185268e1e283ee93230afc5fc498b857e23da4c2c1a302c1052602d814893032fec0fe489b829a226c036496d833e0ff44254963875227624a9c3a107fe27624a4c08d04ba03524a2c3a505ea0cea484c1951211250e179834507ae0c2a49cc4e11335247623f84e48bb311442ec491797c204c21f1c53b0a6a0f8c14a491389ea026425149058742244a474c4f71285236e27089b691b313cc4a448d1889e258a0acc45502b10cde2288336919b03e43e4484988ae24e21cac56510910e4e1ca856f0725230e14d81f08ccf0d4401e806c8007244c1a58be10cce003c0018916915f113c23848ad80aa2fa409148a7809a01e2452c10d18f9228e02a832e914309ec1494263849a092c1318232913f02fc633462589ca189425d43998112023c1cc489d8a4e102a052c0e50149226e6158588897312e429a4899837624721eec3b707b9225e02a812687930f2417f4239842e) (ReplayFast.packedGroup 6 0x1fc61d5857284bf138c274825f16551fa63f487f082db05b44d7421d8c4e31ac22c821c82db27940b9816d153108e62f682389087024c0014841884e115c1fb42af938a0abc1c08a96905713dc5e546ef8dde128a414c38d125d207e278848d044a13923f9c637124a240233ac0830ce9125e23b81e1092d16be2d787f303be078440f48079912083a3f5c3b9028a0db23f2c3ab13a51f365ad852f11b11f0618e84ca8e4713ec48f471b904e00cc24686d48e2f005c59646f788fa02ca193c1e1064d19ee42087cd021a2212339c0d910ad19863b9810d0e2d191e1df89648c7f1df4374810d0e3d0ef6153840c85c70ef4145416785c6112a083c10702cd068614081a084a700f4129463d8a762b720e2cac703890de62b28378801b12440064369874a0da211fc561047d18de1d086f68c5703645604621875624e230dc3fb12c5181e03389488bd710744a845e188b226f20f8c17f03e107de0bc81f68ba7020452a45b7877e2cea2d7c2830fd5169e29e884287c30f8442540e781ce24ba02cc0e700b104c60cb81308663014c17b8389066106160c2834914d106160c2834f06aa29920c2c185174d169622b842908dd166e22f86848afb15f44a3459988b22f922c7c4f70dad160e23b8b4a8afb269431b43df821a0f7a28ec4e909c6097c28745098c361dd225cc47d14b912de0f08a290519101625084c888070b141c8c2910a4e15721b6c3650c8e13421b3c3bf080d08be276822e867f09cc2cc433d80860c2c2cd809680af015c1b84191832206b2193c26f05f90b8e222816685830dfc53342af938a2cba020c0370082010c519429b803600b409142618dce1de4086871a816b0ea4200833e8163105c31e863f0c32172419d80b5016206b212bc3a907f60cec5c2841684a70d4c4848c6105c1070e05c80c3038508fe27887ca847706e4059421b81f6058a0fbc0fb0346058a0f8c0e703cb014405141d188ae1e6a089c56f0226257414a41a1968e25c4080898d05650666416829481930c9c064419389ee09320c6c53915c10616534835114dd0606242815188fe13120a4c5370a962fdc51582af05ce0e444148860826709bc0f182d3042e08ec0b8828a825f043454f83de82270c6419583ed104903f613d81130529037e18d8aae816713d42514085823e0a52039c4f70fc901c6148829701fa01440c080a308ba048a032c3a30342183a02fc3891541017607188f4807703a411e8988800700ec53a8509000500ee02e8a7d025e278c483805d14fa00ec6168185053229ec0f88a8480bb000c540812f13c60d9c02e403b80062a040778a790b8a035c5d981ae800b09d4160829280072a0402f8a890076000c0398a8b00e229fc046887b184e29f40328a75025e278c05980050b0501c6544803b025e278c0398a8b126a188460a808514fa09440fb80710b060a645db8a74810b017c0018149152101ce02f8003011e309c53e8a890742063409789e300b62a4412d80d502662a12038c3a1025e278c0c6805b150a0b8c1508bdf18c607da02fca8901a6017c134803b025e278c0388a7d010a29e45488073151e187c2e5829a810b04bc4f182e515062a141038adf0bc232bc5488073825e278c1d5815080e3263c2b783671739017e069807104ce0e74069812f13c6016c02f8003046a01cc11f8a7f14f602140e58205041229f45418bc314f2062c54280df0326098412985a50cfa17ac0e88673067901ce48d89190ae101c601d8a89025e278c0c6834b15220eac5458935195e1644039406f84ae09a201dc03b110e2a4201dca8903ca0d041b68a7d031a08d4252812f13c6017c00183a115222a3c03884c7043629fc2be8a8b14f6081401d806f0b0e18640cc894484372a3c0c6812f13c6016c0428251039a2a1436081a107621694267821a80e30d0411a812f13c6124403841e586da29f411a84a5025e278c264849115120d2c038ca7b040a072401d807103ca174c2c7436d894a2a4432c88870d522e7427883b0825f0db409789d114f10db6540812f14f22efc0018a910756096c031433d82c229da16fc3a1068619ea130c0df0532016c02f800317c60b7a02ec65914f600ec0778a7900b6035c5d9805d15060824035858b131a2f8c5f58a7e80bb0a641548a7500ba2a12117c47f0945086609e813b08061014415419987f2100419e418580be000c09d414984c212cc381405f95122f645478a911502096c02f818514ee00bc0168085010e29fc0a48a8a80bf063402f414987561384119815f1851017e02f8a750292067c544840101e225ea0c2c05f14ea020c5448149031a0e844228a8e82a324d454540b3833e2a3a02fc05f1522096c540405f950a086453e805f020229dc0418103029203c40168199152206340c28c35045e0e741d585a715122a3c54580b30876054417a82cf09720db2117ca91031a040453b80830292066410c8a7d00be00bc081810517c6169c0598185186a03c40168a8f045e2a2c21d8151059e29fc25b84cf06da0bd4544422f94ee08bc614837308a6111a117c05f099e13841178a7e830b06340808a770332086453e805f010605245f181848973133c53f84b785ae08ca10cc1050206246c48c8219096e2a420a4c1491521086601681fa82930524127802d043112de25b84b8867b04f453a405d833a))))) (q (q (q (ReplayFast.packedGroup 6 0xd0c5278a16853b0b6c14e8a6080d70af42fe858d01c201aa008c391089612242e380110f52104c4b2852f0a5614941f147a988ae133419284a113422d54550807485a30afc4ac82d08b8f0e44225848908ae171c14cc6c910c60a622e3c0110996133424487a90b8d0f8e22b8299051e0f8c23745c7913e171c1a185d6913f061423e845705320a3c1f1854d0f551ea622b84a106320cac4d086b507d6177a008c48908ae1ce42df89a1099a12843d480108d6b0afc35a895505a1122624487aa8e731b2414b44898abe133446584f311f9121e3648863052a14cc1f9444b8896104c201444b890e112a0f6c89f03da07040ad4487858a10a44e089e48897100c16286c10912151c0ad82e701de070406181ed034a121c2258a130c3b19f414889cb052d1226162815b05ce03bc0e080cf04ce27c426444878a62121c244850590660a4a1c8c39108260f641628bc70a090e461c8861d0ebe0e4430e87ab072218742668941075e1dba30ec61d0d821d8230ec6c10efe187425e878b076a26ec3d0461d8d821dfc16289ad0992182417481bd00fa16fc21187350f161ce41da854304e61e9423d861c8e730ebc39c43918722279e16287988723279c477842f0721279e2178bc70f311ea658f89e68c3b0ce430e474b8e9628243cbc7a7058a1e5c2098bc70f511e5e16284c10f2e2f1c1d88b9e8f2f10b43cb4947860e2ca44a34a098eda1e9a4ffc4cd13e3283c1f5823a8edb1db43cb49eb941e26964d2829693cb0b142ae85470a4a115c4b2840513411db64f289eb0eba0ebc3b649eb88b213242798c81134127963d485470aed26b616288f68d6706e435986d4921f113c5f2419989ee0a540cc8531162506663018295033214c4474445188a22aaa44ac89505320cac35a43239386243c12643138c06283c148831306461ae211dc9ad0c0608ec14a889506561ae24f1c4f3143d277618f823a93b7271450749d983c2289a4e8c47d0c7927164a8829080df064c0378544937b092c504824c92330c6435c4115823604540dc416f91b205bc48c809884771a6411d80b30a620212393c44f0e4d11ae1d1846a833b038c0ce49af8a4e15da2bec5610af90de62b48378917f1a6c45f41ab8ace09340d5824a82930b0c0a4405d832a0172235c19508d506761d08a14816f067405b45dd840617724d6c603022508ee301823a894f14fc25349a580aa220a450c9d9114204fa413c525104d268e04e8055073507ce2a985310975008601081f291eb0c1c18287628b9f15342af85ce9153268c47945cf8b9e23d2424c8491151268e190831110660f145544999884e01124c7c41d129d261e18d839a89a711ec269491795b22a6c48b8b3492f7154c20e83668f7714cc20345a58b4a0a52393c1b508e117062e08726845b033c11687ba8e3709e438d4963821a26a208ec45f0239257627b88fc92a30c6413c88329293085c0498abe928314e427985989273049400142e384de0b8a49ac457086924ae48e885b0a0314041b841fb931a07ea492c6bb0245246e27a824c92331204241883284b3148c15941fb83f6096412346cb86221b2a483c44f0ae105561e38154836306c4174444b84ea292a0b3c16701f6112a47ac3c50a691fbe3f387ee878314ec2b183c10a69217e02683f49067047c419485795ce0fc241ec27d135a2d1a000c561000120ce08b803285c70ed408682e307b51aae07d81228c8f106c323417594b605d227fc09f08c2061a21fc4590d550b6627e84ff01a90ab64ce82b2826711e4099849482ef05dc21f424389660ab2120c24304820bac0bd82d885830b041be838113e1142e2858578905b09a41224095812a15ca413c52f09751abe35786dc8e370a6c14a400180021c6a0ccc001033108ee000823a8b9f00042e741138002044a412c001107906e600081b8901b00044d147b98002217a1e7c001079d1b2e000880c8d73000441646b580022092359c001104d1ac600087b88d1f000434740d580020352019c00100650f1600083c48ccb199433146af821a1c4a355c4f7134113564f084d50891042608484488d4b13dc5f246a187460eca34ec4f70f95189624286248d371b042664239847226622a2c4f70a8908e611c865e8c67042c3194695805a2cfa346c68d045d1a4629a858580021612345c5770a4a113c49584448bdb13cc5e545a580020464419406f81de01ba160c2c113d9129e23d84a686170bcc185442389e6108a2bec4ef084711644d0429991ea0a5208ec11d128214cc1f840cd95f627fc1028aec8197115c5f2400180021ad2033c42d17ed0006355806700020ad421685a480cf1aac00082b500ce277434a40678d6a1ae400082b5137e1a9414c8001056a2f1c21484130d3a1a841da8067097a17b435789bb0d65019e00082b5178e10a435089bf0d3a0334065806715261ac421186af0d962ab42858b8c88470c1c23b857c80031ad4000842310ae16965e386b88847000421185a50d360b1416184c10d4a1a8434a83b509861ac4348868a88471aac21189868d231a4456586ae8b4b1694355490187420cea47ac53307e9221627a88fa8327027c0c940af815e01b2365c4ed08fe14dc5f286cb094521ee2a3855c90d3115c2374857885a1aaa2f6c067090a13ec4f541338cae197c2ff85ed0bf204ca422c3c10c45) (ReplayFast.packedGroup 6 0x132a0adc02f0665044e0898894823b0b1426640b785d6144444e4035806a004403e81b7016b03b4175403580221ebc01a40a9837611c201ac01101520b1401a8821085d02a60088035086610d40dd845f08e100d62018034808301243af40358022133408e83d90bbe2ce43af8011099a047445984a10a7a0f642ef85190091004601a8041058a00442438935053101ae13b82d7045a086a008c041058a1d7c01a804100d600c400d86b500220fb4162879900e30b1426684a1134215843d4401180820b14266822f002101ae020803500e201aa049c16d040a245a038c2d1058a1334195831910661ad2035c0350d32010416882c50a7a13342658a1f0ade225408f828f0b9e1d8402082c5099614f401a82d1099a287c2b78895051e159c24e811f078a14d425a83ef086a1a6441982ff095a05bc25f80a90b9e129411782bf027e119c0ea806b08e201c41a884890f9e0a842e04071827e0754178807112060b345368ba5054202dc10285c1156901c60ea8b5905921764493823106ea174c128839d00e22984150873480e3038462c8c5700e20a843994071974602d45d0406b85ca11c2008c041056a00443a540418e720102024c3af0ecd01060208297006a01242668b8f138a08ba024c035052e047c14882791316158420181ed07d60fa4117823f0f96132403582070a6214cc17f84d9142501064c58297006a01c403582910092254402084570a5a268408f8279040e0c5427c404985ce010401a82910a662594214875f00e201044c5860905d206f413380d3006a0a442998965052e240c2ec8429099a05bc1ba849104b6093c29688ff04be104c13c823111420a0c0ad87a7012628f45368a1d14920124101829f071d024e45b80930de1097e4c581ed8c3a0b9a0f3c8bd1481024e0f3829f0dd21dbc38680931195079e15787d3110220c44638217028a2c720eac2db06a20752035c95909d5010601a829104f20a5c08f80711316182427582070a5a01044a883ed062a0f42020c2910a6600d4020840307de15bc50f4041852200d413c8297023e01c44c5860909d6081c21a853d0a5a0fa42b882bd05e208c445083d3050607b427c80a9092212f40fe80410e0a0e4433582c10de90106233806b053a122410181c90082079c2e885d50bfa185c15d829f05b60e0418741ed806a10d40b784c9052209e44c58531117e1b040f641d58686285a035c467138201aa038c035052214b40388457031a097c16c4071806a01c427a82d903aa0b9a16cc4030999075621a82bd052209e44c5867d0d8207b40ea86fe857b112c01a41d583aa080c1048a4883ab22dc51e4071852209e4293852d0a66182429e826300e2091c0ea839305d901c61488297023e14c42968265109a01c446c869d0999097e21489fe840f1ae4282418188ae15c20adc5c70e9501ae15e85fd0b1a081c0358673116902ee1aa834f148500d605d80350e72218c162822f099902ee0ad83d9086600d42b0853d099a132c0c084ed045e269405d82d905ca268422082950a66149c25d825f0c4a258427d44bb833212c6073891a8883158436788ad09620e1427140bb8ac214f44aa86cf115a12c405d84e285b300d40ad84cd099608bc27683d908660b644b08441049a12ec14a85270c4a13ee25984fb0c421db436844bb806a056c266822f0302132c2b0853d0d9e22b42a6857d11dd110601a815b099a08bc4b082f7099613b40c083d908661c6c4c585610a7a19f42b88385115a0a5429384bb09fa0dc4220872285b3056c219847305b11c8e01286e885b300d40ad84cd09da132c39188ee82b71c6c4c58035058a100c1488297134a10bc2988883045e005c264815b037a06d416c88bf942619f417348bd86962dea45ac03d053e2a52273c4e509ce023c2c248b3830a1d7a43cc1ef122d1b4636886ec8f7b19f4175476d96ea294c5b346cf80aa249215cc0550665081e10386cf057217f42c6867306a22af211bcb5f157208dc5b7446d88da291a24cca4706962e2a128c25104aa2e4201ac76d138600d424c87390d92218c03e82c5052a255438d8a1f017e02f407580ed0866133411984f512221ef2233c9ad08cd1db601a88790eda100c01a89a5030a230243cc2b50e951db621980350ed91ffe1cd83748feb00bc00e81228bbb15bc237446d97120d1c5c54393817e0e4a1c8c39105d10e4e06781c0872303bc62681c0806b00d426580f796361eaa01ac391056a1ce41c882b50522149c07b84c915b600d2160c209040e2d7201ac391056a0a4413c88f703fa100c2968533052e1824141815b05ce23fc48180ef13d610bc4418267084611b400e803500aa111c0698c29072628f452482c114da177410187ff0f9f0d0c5314393916e01aa14eca35068628ca07bc40308260e4415a82910a660a5c30488f70506129425e842f1142220c01a805500a222f4259815b05ce1b04236890304b631e4223839301ee22d437a820904060b0451187cf10f2051445940f78726272c16080f708ce080c14e87f4917b0e4415a88f7052209e4298852705ce19f425d40f79422288451a8a3701ee28ea45bc209040e2d8245ac69b116e22fc45a8b311179279615a82e6939701ac4e0c207135b0d441a58b8691970d4455d489f807200dc001448993da0d0c4f743e38d361d8214ec2b5053a)) (q (ReplayFast.packedGroup 6 0x1aa43cd41df8fde1f9c0ef881a855b0c1c4a3849b13e62372104c6a90dfd045608a82ac8407080c10442bb85ce0ab46038c2684130b0451742038406082451f429f853e1bb40f08700855f0ad41c889e4844b0ad4174414984fa05245a3411b883a089408d832115c50ab63388ad4854714a43058c791419000609b80008267078c09942a1876a10544dd429f83c62d3a14dc94710fa0b8c3e84283900220144a3880a84d3184418542498ac20a0a046c08d01120922112c6cb1019061e04f846112de0a6c0c34221813e13bc230806f0a8a064c4b781870442089407d8269072e27241cd429d813e13dc21f81bb06f22f2a14bc4f7052d0a6e07d8896852f0a5c2bb4299912e0e6a14bc52112d50a5618d8bb511e502fe05f89bc851f05145614283890a2092038c8f500e109ee20d862884f30adc4ec42778abe23ea008c6c1002109ce5128572844f089c3da425f8a7615842788180817f014405f423b92e22d1c4c6823a84ab0cac18c86b2847726741554115834a0aaa059c45f01660454489423389da158429c8518823b03b412640bf823a079405f823284570ab416b42238a62120424185a4843f2bfc501820515e1086e0cf83e0843300443d54211923a12bc11580d313a5081e2b0869083e7116423740118d520042065c08d011202e4062882c812b1e4c1b2876e8023153c59382070f5e02544aa8277040e0b54108822305ae008410c801101961aac02a81f31636131a0f9c0b30a4615da008c0950422255410c868b04ee0b541118431002207ca10cc27705aa087c1138b1b0505084604a8277040e2554108879884271684528421185ae1a2c10d81f7019e02f434941f3898e09dc4ac853d010a045c2e741e985ae07a431141d984f220ba04ac7990e9a1ebc04a41d589da131a04ac54f0129059e108836110b504ae0f987d507721f5a065c6a3066e07544ad409596361e6406586fd025602542af843f04be1e9c39e81670f3e0764227810906c21ccc3d181c98d2e19945a641678e7a14f427a81070c96059c3d1847b04260724435421384e607bc23d8212840f26bc41741c98f8e219c3f5886e8257025426380118c0608ec4ee80110596276a065c53d012a13c4065890f0f31032e09580950392032c445879f043220443ee887302ce192c103866311ca23b4470847703de10f41fd84aa8433222c469864b04320ad4439816704e623b423b857f0c660a5a10cc7dd040e17ec331887302ce2394139881111da23840f7847709560a8c200843c840f059c4768477067e21ca0f9c3b7076a1f6a065c4f10a7a032c2318be4839304ac29e81f303921cf43cf81d98e66059c32582730f4611dc249877d06121dba0e4c53d012a07cc23f822f043208940e4802106260d5c23982e5096107261178603105e09ec34784ca8257025426389dd00220b2c095829082cf059c435853f10ed059e2a0854311c502564d7809482572e3c0e4822e823f08bc089c31f0995025604a829081971f041174095898e1e6414a853d12820b2c04a80cb0fea008415a825f0256044c12a87968227113c0b384d5089214943f840cb85361fd44a084ed020e081a04ac02105a214f434c811f0196044c18f81b909da23cc292809503b226dc2b942558dd21e8c39e87330f260954386425f819e097a141c6830436097e068850a84ab09cc0a284d284a30c0c3b4416782ce0dcc068812b088d08b65518ad700050866278811d09d2139400e8500809301243ab4207925608ac281857883e713bc2cc40bb89de02ea0f4c0cf1591075618888328227047c08940b5891a02d20e4c32b123102d62c280b5011a139a05ac3b10b0a137c26b80c50169047646f824682270f1445441078ac6241a05dc56111f902d624584e717ba143a010c02100fa03ac05a40718ea61d4418487588043262c0104035937e132a010c021052e0a442938533006a01c417440938ad2158c2b3856100ea211c3ff40718b3e1042035c0bb08d9008601087af13cd008616282bf006a01ac17280210a56158429085630ad201d40388407099a024c1928ba8812714a42b384a280e3282c017837680430b4408e81d502260a5403582e5058a14f4103843700e212842b8802101d220a2010c2c5006a0afc03582e5023a07544aa82d102260a5413c87bd040e10dc038853d094215c4227810709961294248828303e608d410c86e9113e05b40498917132607240f482550041086649086e883e7132c13d85310a4e14cc29e81f3110e02f410c841080e314c4038420783aa0a5429387bb006907b6049892083ab047416882c5006a0a3c0f6871b040e108c21b81d4840f00d4162806b023a0a3c0f682e5115a081c21b89cd143d081e08e8035058a0a3c0f688ad116507b64e884ca82df07bc37341239756260c58740b78ac2121431e406b806a279c08e806b084613cc0b7852b0a4214a429684a3052a0ca409180f9082101ae16282bf006a132c2a9806b052a14cc13d82eb0a221042038c9cd094501ae08e82c513ce01c4265847d006a154c20d871b0a7a0a3c456822f094612fc2b38535124a0f1c028806b0462153c3b0870f0cd60d441a58b9480e30afc01a8071052a09ec05b407193ce047403882c5099611f445685dd094501c601a845700e2191a0eac53d13c60c5c19486b900660a5407c8bd71126) (q (ReplayFast.packedGroup 6 0xc2c5bd424386862dea11dc76707d62de406b8381157207c402881e516a605ac0be8b4304762f44520423b831e038c6518666847301e45204223869a088a114c2571701088e4ef862a8443324c5a940ff824a048407f83ee83ef189c5e48c6a83b3012c0d541d581ae242a0e7ca41006e01541fc899705f20bec17b85a716fa2dec0f3880f17cd06de3e48b248357035c5e841a187020cf20cccb7f03270d7406b807c83172e042008b7a83130e045ab885482cf0d64364415b93aa2dfa077c39f16f903b61fc863681af2e040ad8ab901ae2d4c0778b7081af035c52080ed16e1035e0ca83a30232035c06081670c5a19341d9837b06fe0e045be8b7913a610e4234418796fa0dfc1d9862d02cf04642c5862a82b703a45b84157800e0b82032c06516ed051e1a48b7a82330d040f38b7b0686218c5bc40fd928a02ce1fd8b80813f0a740dd809f09ee11644c381871055024e0f1823880e71304010405f8aca017c2b1852d0a52148429584f502ae0c74191860b11b6051a02fc52911d2158c2b0806f09ea092c4b9805f00e901be29c809f00de27a412180d1012501be03780fd00e6118404f8193016604640ad40fd80e6118429c86a501fa130c010415b92de13fc07d809f08c213d414c411989ea14e42b882e50a561484294852d03560e541488157005a225c0c44073811e01ca07ec09f09ea14e40cc80fd1236151411184a302320c7418b8021099600cc110806f02b607640e7899b06f2209c412415f914a17bc5f885ff1262059c499415d802e1cca000c3bf0002102a0abc5390946159c29a411f880e10241e5851081771abc3a940a98a3615da031cacd0931015e02b814900c614e42634063817615842b880570292075202bcb470b6a0ab402b815d090a155413e856100c6267431182b30a6a15ac259891e80c702ec0548b63023d015e0ae8b63017625c411485b5168e05242b084dd00ae099c4d0857105d607dc0af8c7b11dd015e4b88b6309ba057405d82290ac225c413e8b0d168e05244d085710a76068406080bd02ae2acc0db803b00c6062c5028127112e015a0d0c0c1017a058c01783710bc223ba0afc5390a7618fc0af415d96c612142aa827d0b6a2d1c0a4856116920f040ae844312f214d44c5863f024a057e49d85af055505762aa8b4702be05740d083c712be25c428f8b63017605242b0857109b608ec12483ad0c0d09260de8798847711c447741a1888a02ee05d86a9089e047e0a488ee817715b42b781490ac202ec28c86a911dd02ee5a385b5055a15b42b78971045209f458681490d52058c3118019005e09240d085230aae047c1338c0701da14741b880bb08b20e14218818506be1d8208fcb470b6a0ab40b1856d04fa2c343118019005e09240a484c7168e16d4156816300320bac11d856d04fa2c34311802f04920afc0a4822f023e132c18e8463037a029a156cc6d12ad0aae409882310750a86060809285371d0401087131726005c392426391761b0445c420b83de082c5224245913e01b2112c13d079e04ea101c2030ef5085e02989bc817314e405c42098e1a085c39e41f9873e0df433641b1986e186420083a917360ac209fc13f028200645d6416f80fa03ac239415b81a625d208ac16f0db5031e0fc86590489031600c815a817313cc5d8408b936e15d201acb6b0e1900a65bd83a91701009e03c890b10bd005e01a82ad0d6e12f400b80350d6e0ad401389bf0e8d005e01a82ad002e12f435b4017806a1adc01380350172005c5e8808b168e0ab45c7808900520ad44df80c509ea098a062c0b9018e03140618703022a1afa013c0350172031c06180c50e060ad401382aa822b099c1014067855e08944794035806a019c104874909861d32033c2bd006a1aa403387aa806b00d408a86a90f55045610484bd054100d615e82b5006a132c354874f056a0af426481b109ea0a6c1578114853713d415a829b05762c5408ac1fb02290aee15d8b9d02290b261168343109d00961168025068a213a160c4f5045e26f211fc23f05d10aee1c4838d00ea1a72157c4f5149908962978b19078902ce19280b2836306c41578551044a0ad43a6855d085a1d0415d83af0e850aee15781b112820ab2157c74f044b1aa43d5822503620ad44df81b5037a0aea156c20905431aa43d0429b8a961af2053c70d0ede049431f80a710861ba20d8c7990e8e0ad40d882e884871184279889083630ad41578243098606c429b81b713ca301c6138a2b0a5a2cdc02442438d52090a08ac11505d10a0e3f08851021a235a121c20911d508ee11d8555107908fe2ce82e684131aa43d582b511ee0af415a854b0aba10b424884c904121d3c47c89af0485082615e82b50a96157421682830412113c2148413137e052435482ad047e1ebc3bf829b0e2a1c4c150871c8537078414d42ad856a0af42a5855d085a1aa40a48429137e1ebc3bf8413053e0a6c38a89470e250a6e14d878a85070ad42a582bd0aba10b414180210de5090e2a5824285070a0c15e82b50a9615742168209089e10a44df86a9047e2014400880b0542205a141c2830579082615a88f7057a082416086a9056a152c2ae842d08261d8415a89bf055a078439042c1857a0ad42a5855d08521aa43bf4283856a152c2ae842d085226fc35485af050505262b28148857b) (ReplayFast.packedGroup 6 0x2ac0718b5316e2043c11e8b2516de2d7c1fe81cb04360eec0bb40819482038404040a58096029401980b3103d02c60008afd05e20bdc5bc8b7b07ae0d141fd80b08087010c0778b5280870d8402180d91701013e5bf800115fa035c0d280790032013c09e8b79129e2e5a021cb7b00022bf4007816b02e22d0c0878b2517020e840cf8042821f068c5ea810116a211ba077c00115fa05cc00740d994820364040cb7f16fa000457e8a4100720d5403685870c32025c0408b7901db186c5bd409796fa02461d58b8281032dfc52083550746000457e803900da164431883b306f6274c21c8a4116fe0d540008afd007201b42c3864907462dec1fd846480ff277c036400f801e01fc52081e70cd101fe11a809101ae2dc44c48236801f07545bc824316f221542cb85ab18ae000457e803f001e0f5403f810f16f621542cb861518ae164c1c0808100c20bcc31b82df061a15ec29f81db04e2259a03fc00115fa03cc07a8b25168621840768b7a801f21542cb85ab01ba00fc0d0800f02210196032838901ae24bc00086c701ae014c1c482f7066a023c4978b81074601fc3f28b8280ff2e041fc800115fa265421c815502b2086c0dc8225164901961c4805305ee10841ab8048803f0d5c00f807f1481007e06e80ef16f60e840008afd007e0fe4482806d003e30d42c385890c32317419d800f170201945a1819b02e21b344e780970cd2052c1e9843906f608d41668aa1162a0cb43f2821080cb0fe45bd80ef01ba000457e803f00da0e842c386190676003c0938b25034e2e040308081011e035c5c183ab01aa093c0324127920a03f65f080fb85622e0203fc0d700fd03be5bd834902b6079a06dc19b170102ce12d8b70808703cc2008af5056100f630d85a90cfd00de333897703f100060008b7a800f06c45c040018002010c01e83d316f20bcc5bf834504510006000800701ae265c0598037157229cc06d8b2501f210fc09440db81ae00f45bf804316f20d141ff80db12fe098a06dc03d025a1022059c0d70002079455c8037807a2dfc0218b79068a000406b83a102fa037401b83b3148218b432a8c5712a62c92021cb7b007a2dfc00080d70692010c316858b01b62df40598ab90c560922059c38903c9010e5bd803d16fe0d240ab8a4100862ae4315858d0c8202cc20c40db807a2dfc1a48c5701f901de1ad82628087000406b81e5007a2dfc0708355005100f606b858114822dec02181e70742038401b8b7907d601dc1bd803d076501de01b8b7901c2000406b892f11462ae417b818680872dec06b858114820e840218037800205f433389770cd900a61bd838901de0eca000c001157205fc35680068003001c3568131148200dc06d8b7900aa05ac0038179168600a459280f90b3e233446881cf03ce03ec1bd837f08422df4047837700021a1c5de81268053290406c805b0102059c014807682cf29042c381e70c5501de0cb8c3700ee183c361897d05ba2dda098c221000e036c5bc816708b606a423a40db8262036406d8221148104c60b580d70262229c5bd834107420622098c16b11ce290207dc62b01b22222013c24f01a9001e5c080fb16fe035c0c7816b02622c9432a8a41000e2d4c0c883fb16f5001e0138131164a03e40038b7900aa167c47b8126832324242e5890516f504c607d8b7f07fa04b4098418f81f62dfc0038b7900aa009c5e68b2507fa04c62048780807b18b42c58b3d16bd001e07d8b7f000e0d0406b8b81074600f45a98131164a1954520866704a616440b5863102fa19b2098c3a307fa11ac071864f0c1a18bc2e683b3026206420abc04d035504c60b5817c81f7035c07d824902622de45a980e3000e0d0433385910c62055c0be86a1170105f606b837b0702079455c415782622de4333858d0b962d4c071816b11ce2ae40be8b43031e06b2098c357000d03ee003803d00870d5c5bc403d807a324c520403d804e035c02d80e10cce161c61b803d024a07045c081a503460e8c5928b430d062ddc361867505ba1cea01ec16b02fe010a003c02701ae001c5bc803d114e290421783f90cce161c062c6190c6e2dea021c8e7157100f63cc899f16fe009c2844007807a009c003850916fd001e003803d82ce29045bd834b0ead001e1fc8b7b16fe0314520834d01f60dec4828be10742055c0708b53081e0dec0218b7b00aa009c06b894506762df4178800712c20e1c3dc82b900da2ae42418589007a31745a18097026205ac5e68b2482af0e841a6819d0c5a315c2c58157067503ee5bd834d004e035c45182f716fa088c4a28ab90c3e07c449785cb16a605ac4848b80818b015406b807880872dec01380f901f62fa45928b4306f6010c1fc81310b722f8431880c516fe24145208c47033a2d4a062c043004e031421b8995132e152411cc49f0d75010e01380f9164a2dec02a8043085e2dfa021c0d707fe098c1a68238807b03ec0bc892300421bba013c043007a2dfc06b823b069e0d545bc8a4107ca0fb4013423b8eae010e021803d16fe2dec059878080870d0401e8b7f07a6035c1fc8b7b0086166c485823a808700f45bd887f07f20d045bf83d301ae079455c804316f20d6c11dca41120a190420b40438c6e010c1c08268807b0f4c06b83eb16f208ec1bd803d04931604520403d848600f433385890c26)))) (q (q (ReplayFast.packedGroup 6 0x843ad8047011e00f438280870d521c9201ec741007a1d743ab82330dba0084023876100a61d5414d822704be1cdc0138752807b025c392808f007a1c143af87610e821a6c0108047010e12f43ad403d807a025e3548760807b1c941f184f50ebe023c29b84cf0ec21d5c0298599007a12f40e4875a80e323c41a08070812b080c047409180aa29c4090823914bd023e37e86c10dfd021e15b820a80cf0c7c03340838a760602040c485016901fe161866e80ef0efc08d406d86ca051463e85f50bde196c5f88baf0a261342032c11309ea14e42b281810946148c2bb88ee80c3270c431839a80bb07744038ab080b7078424d89b50511016618281e1168209e2029c6c10e9a26e4227868b00a6016445781bb036a2c6c0de854f0212035436085770af2140c29289e11206261400c802f01420dcc237805b098e0c742f6405b886602642624059915e0344345844f037601640844053889e24fc222805300b30eac2bc4053889e1ebc02c8053015219e202cc44f052d014e227868b00a624fc2228373005e1c9c0b04053889e278422482730a3e0f345da83ab0cf20dca027c42b084e1e62025c28d0516005c13687328037006c20980451645006e29d801b0abe07aa00dc4130f9a0fdc19b83ef14e203fc297853300362c64028804d045e0ddc0f4823100961e9c014803904122afa025c22f08260cdc1f7853303d208c426181850dba00f439b87050ea225243ae40478e421b0438f4043894a132201fc58312d22c8201ec7550eba0d943a84039812a1e9a01bc27d045500a63b78a9d0dd1009e0a2815e803f14e425c401390321fb43f181e30fed001e14f8006801f18fc49c4009802e1c7c0d98732800f1c2438c81dd0df5000608c802700122d4c0b5800f1572004c00080e1005100060038b7d003e2dec4a28caf0b22009c0048b5302d6003c55c801300022bf441b80298a1a2902013c01f00262dec0048b53000e2df40008afd004e2f5452081e70072038403f4027803e00245a9801316f6001c5be8995132e009c0148ab901ba0dfc5b983410326013a014c62703ee0e3410e4027800e2df45bd83a51482079c01b401f80122d4c00981a501ae007c0e08027003e0fe40048b53002606940a08787005100de0048b53000e2df40008afd0072038401b806d16f2164431883b306f60dfc0738ab880530004340800916a6069457e80d7037e05045fb89910c7d009e00f83f900122d4c00981a5000e2df40008afd01ae1f2401e8019020a040c0e08b4305262e042268bd30876079c3aa86e1084e198200fc3f900122d4c009800716fa000457e816b003e290401c8043007a2d0c5c081e7033610ec070889a803f0fe40048b530b66004e5bd8b250052009c00f800115fa2c94079800716fa2dec17a83a500c200245a98087008e251402585b1125a31741b4836b0872133c5c0843b1686014c0b5817b157200fc04d801316e208d40e38215158a2dba029c00916a6068c1a08bc102c5012e5bd8b2500022bf407980fa808f000457e80f301fa187a013cb2516f6001c5be800115fa290401c804703ce009c4a2404783162c92014c4011701007e00f8b24804f187c6578be10b2202bc425401f86f6001c5be800916a60dfc1be8ab916f2014c073805902d62d0c0cb800115fa03cc0038b7d004e16c4615814d08762e02004c029001203bc55c8b7b003e270c0f3401f800e2df417a858b18ae038c0008afd1202007c41b8a4080532e0407181951071009e0008afd01e62e041588b7a80132dec1a080ef15722e040718195000e2df406b82f5004e2de41ab8b7f07f6240430f8c570b9618b4004825c804f001c5be82f51702038c1d3837d006e0ecc520862d003e315c480401f97020fec0cc400982d600a44974007803e2d4c0718b81032a06bc0038b790b92162c3338a410326002200fcb7b000e2de400f8a410cce162c070805b004e011c592803d034a2d0c04180db0742023c06b8c59049e024406a4047804e010c0038b79003e29043338587186e03ea021c00115fa03c407981b6804f001c5bc80270b0e199c00f8a40804f0fe400380c516f1007e00f81d91571007e0038b79003e0fe45bd80dd070218dc1d08343081d007e0008afd003e2d0c0b8800e803f00f45928b8100022bf4079800716f22dec1a183a1056210042dc8caf10d9001e004800115fa009c55c801f16f6003c06e817302e22d4c5a185e91482079c1228587007a001c592403d82021f22013c00906ae014c06b83890146075c17b8997065e2214198400980862ae4013804b17022dfc0008afd01ae2dec1fd800901460dec1c48b790c6e18440fa400997022dfc5bd83fb004e000457e8009168603d40218ab902d600f45bc8065028e01da013cb8106c20202005c1e302a500265c0804315722dfc1b0800115fa020402380ab02f62d4c0ca80b101c606b42e48c4312da2c940d3810100122de41c48097011e035c06a80a506e500260718195035a17242d585c5011e0d840008afd01ae19fc004800b012e009c02e40ab808e010c55c836101022dfc0008afd0c4e0e241c58b79155e0f5c23787d8808f010c55c836101022dfc1d1816b0c4e0dec1c48b79069e011c1d9862d18ae03b2023cb7f00862ae40b583610102189c1c48b79069e000457e804706f631ac1d18143015a) (q (ReplayFast.packedGroup 6 0x158436a848b091a02dc278894f007604dc34480330642018a01dc56117ae1b52016c0b70ac2054436a401b805a155c2b086d5003613c41df853b0d12081c02885b70496137c3cc8575115500b603f85610daa11fc05b84c6803704dc2b086d517ae14ec1f48678800b00142b083bf0b4e09d4042801109e2045c0404005802200144c888b08033130402440078d821e6c4348045000e00b40478003015e0b145fb8019097a0cb40928047007a006c01f803b0e5100fe20a8b1111ea094201dc76300b21dda00dc04711e21c440f0894700b21d8a00cc0af058a001c0168003056a2fdc00c8261008e00f43b587310ef209b41818415135100660578007005a023c0018bf70032218c58a81fd007a0ce410982e508e50066003803d02de0612003c02d011e000c1fc80af058a0ad45fb84c108de15bc22d8457089e049400d8069029e04fc261803f17b600ec02188f1000e0064125812315a624a4270857480870784023403b824a00ea01fc46f09862fdc00183f9015e006c09f8069058a115c22d81250982023c15a803b008e07843d0401b88e611bc227845708b615a4260800307f202bc5fb8537003607f415281d30d2a156429a401b815e2fdc00182e5058a049404780cd0986006c023403b90a61c4413088f103de0832016c1f3164d00960498096803723c4388801b1596098200dc3f9077219840954003811e02cc00d8003004a12f42a787a0804b2fdc05780030a8e006c25e84c1026a0b1415a802506ce00b405d871104da017401d8071060e010c3ba403b826a000c00d802d0a8e2fdc05782c506ce0ad4388826d03c20bf2016c0af058a04d400185470982006c1b3812503c200b443180b1007900b609a8003003602bc2a381e1004a0b141b3812513f10096260803d0a8e0d9c05782b517ee0784012849b0cbe17e41468a27103900961a3835303c22db200dc003098202bc15a8bf704c602cc00d802503c21cac136828500b217d43b2865309360c041838aaf0ee1009600184bd0f05006e5fb80af056a000c25e80b30216006c180872b01ae1e0a00dc0af000612f426086c9021602cc13182b517ee009400d872b0f0609b41a8805a804b000c05984bd03c21e0a00dca39069e28ca001c01b098602bc00182c517ee011c395878501a21e0a001c0b50005006602381e10ed1000e012801b0986152409a80af058a2fdc29b812501b210242f38003029e00ec00c802d127a260201dc01b000602bc5ed814f17ee10242f380d9058a04d4092802509860ad4062402d807e024437340198122141a001c0af17ee10242f380d900d60b1409a8125004a006c26185490a6e16b44c08003019a31b410f813b005a006401780f10796040c4478535019e123c06384cf039a00ec0b48a6b03d900ee4fa8205159d000e29b80af17ee15242048025058a04d409285ad1302179c06c806b0036130c15a82eb0d82000c01d821f019e028c02340cf95a22be416780968147028c3d2826f03de19dc43a40a381462232001c003012d028e0f784b710b1000e05782c5008e02bc162812517ee130c11a85370a9216b44c085e706820ad463e85f50bca028c0f080cf000605b433440cf856a083a051c5e7024a028a063c9fd040a2baa062c003046a031c06a80c5019e07bc3df84b70f8903662a48bf7023d01ae09a806a819f01a43ef87c303c217c42f1820e818b213c3f9822c8123001c0b6406b8a92101c29983c701b60b5a01fc003007e2ba40b68114807f141c40c81ef107d009600d84c3026a02bc1628bf7021600944a782610e2223c406880b2804b006c2618135015e0b145fb830113ee0984388803f11e1006e09a801b004a02bc2a482c50aee27dc375406388fe1322012c01b17ee00940fe81ff005a033c06c4025803604d4031806b17ee02bc2a482c50122009406284070a5e102406685ad17ee04ec06780e90992099c0c684f51052128a062c549018901ae5fb80af0a920b14048802500d60b9420383c7022a07b406dc99d081103161e5840680d710242a48bf7080e0f2c28882ea804b218c4e1807d017a03ac20383c70c4600f4012811480c7006c2a48135015e0b1429b806310c616f403580c515c901ae43189fb160a0d5401e406380c601ac01e409186ce0492031cb330d922bea00dcbf70e561e140f7806301c2098c00d806b0d92036a00dc0af056a0b14023813517ee1cac03189b30bea194c3c281ef0602125c3c180e1015e218c13182c50b7a024400d89fb069a2c0a00dc12507da006c3c540918a6e2c140928559064a0242031c78517ee02bc39581ef026a1b7c162804704c6042c086877101ba2fdc131806301c3022c3c540dd90c6270c03e83f3017a03ac42282c881b72c141a78b0081b304ec20440a983c202a206bc26d00b503560018b030fe62c02068c1ef0a8211dc36986570ca212a2062c0f917ae1aea05ac54906cd02ce05782c5008d02be20180af008d02c6579834f15ed02be0578bc717ee1cd2057cbf710f602bc43d8bc70f4902be04781ef056e0004056c65905cd02ae08686de8153077441a40a583de156c00040a38f3a1b9443c872e81431a9c047409b860600f204bc73d0d821cfa043c2b7011d010e021808f03c2116427b806109ee16ec3e5404380861c2c58d870e80871244021403d87c61d7c3b08741097a) (ReplayFast.packedGroup 6 0x572004c7950022011c003879500121e3c25e86a90f221be4396808b010e0292004c00d00361dcc3ca8011011e077c00483070936197c2fc80470f2a1c1c52286a90e59006e047800d0f2a004402387730e8a006c00b82b70e59006e004830703c2126c32e8639000e104c1ef87950abe0c9c28a878d0dc2025c085845b0f96090444c400f8852001a006c745000e10a43c6400980061d543a28007085a1e32001c799004e0864006801b003e00e40018029001218fc09280a7001e03040748375160d0026004800d0ede00744a6802a803b115c10c801f001a009c00d801d000600a43868039008e2d9455b81dd0df9002610c8027001a006c00f8457003a000c01480390ede1e9c3cf803508f20e0c55b8b65006d000e013800d003e00e43c9876f00361ba43d386b7001200943cf84790056000c3c487ab07721fac1b68a19012d00ae1d7803c803b0ddc018802f003a0f0c358402588ae13d4033818d10ba14a42ed8b190075002600f8793001a1dbc00d86e9004e1e9c10c80470efa18fc012879f001213d40368097006617cc31a88c3050e0f74399826b06022d1c4b884a30dee26344ce8258804b1df400d8219001a1dbc37480270f4e011c016851680371ebc3a6400d8e9a009c3d38219008e006c015870d007e1e7c0068024807f25043d5402b80de027c266401b88b20864023802b0036025c2b280b90f3e00fc2c7895d024a010201fc0270f4e006c04b856501721e7c0158219008e1c3401a804b0bea194c050401b8036007e02987aa80370864015801f0e1a006c02386e9004e1e9c3c9814505a618142e1817480371ba401387a70e9a0864023877d0f56014c3c9814505a618042f9863518fa006c321401f8056116410c804709ee007c092803f0ac6041c0c68042807f1ba410c80470f26051401f818d0ae2010e3cf8041805a24ea01fc165126d007e27b802b0dd20a544ae8b5502ca1e4c0a289370b46007c01d402b8dd2009c3d38219008e042c31f809900561e7c01f809702661c3427b8bb512ba2d54064879300760a3a01fc0270f4e042c10c863f01321e7c23c89b10f1200ac01e853b08b2163c01a84950cae194425380f70f4500de180830510821d7a019c53909ea041c3c98645004e159405c808300721df41db8b170f55009e3cc8027007e00cc3cf84ed0a72158410c80b90ae200a43468457001d009e01f86e9006e025c019879f09da14e410c80470012097c083877d004e1e4a01fc033007e1e7a01bc0330f3e00dc01fc2330f3100de3d580330f3e0864113853909da1b5c01b80290d1a003c22b8798806f1584019879f01721e62019c7ab154a086402380330e6609b43d1808f001219da019c7ab0e9a0864023801716c6015c3d1809704de19dc37e402d83c21bf2015c04f01bd008e008874e8037104c0038008800b011c63e8096800725ec001831f083a0efc2038549098d000e20e8005077e008c001802b058e271c34c83630276006a015c74d0007008c2cd887f12f6263c20e83f9000609940f284c7055e019416040238d0a15bc2cd887f131e00144bd83bf083a091c12682010c4e07940f880bd0b2a0254175801b934e0b2a002c01b000a008c263401b92f6006a00fc45d1345006e002802309990016015800509ea1a2400d813704aa007a00dc01b00561b545eb802d07ce0632016c00509ea007e0118a1e800b0c7c2cd84510bd621fc00d802b0daa120c1df801f09ea00142ab81fb006e02fa015c02b0ad22aac01184ca805715a455585291632017c2b1855f000a155c00b83bf00f616fc03a83750822034c15482a28047107c021401b8a6209d4140802d00362c640118aa7083e04844a74023803600b427a8647004609dc4774023803600b42988b19050209d41df812107ea1aa40e8401b803600b4140827f04fa09d40028023099a10744c7859b00560482011c01b005a0a0413f827d04ea00141df841f0056275c4a7401b805a006c140827f04fa09d42988005077e117427b83990092008c0198121079213fc1b78044805b0a0413f852d005a0104044803304aa0c4401f807f099900fe01f8848808300b400d828104fa09d41df8041083611544d8827b122a0482020c55700820efc016827f05020134019840d054e0c4402a866f0999013602a800504ea09f413f828100a200b400d871703060484026894a80ab09fc13e800509ea26f2028c4f71379010620e841f04fe09f400289bd09ee0102016c27f04fa00142db8049064200ac20f804080371aa4002827d04fe006c016804989ee02744de402d803616dc002827d04fe00ac20f88ee80570efc42b856f08be085c05f894e80370a0413f8275003600cc01589b114e227dc0dd8848805700ac4fb8848805700ac016807f003609fc03b84cc805b14b4442802b805a281a00dc52d018600ac00d84f5110a1674046401b8056006c03f8049099901362b7868880931074021c3bf0d3d00ae015852d12ba0a0413a89b10c8e115c0c68a5f01962664090401b838a070a002c04900360a0427880050086158447d81208093010c02a804d009210741af404980860154026803d09e2158429d857107d20612022c28104fa1b146004043803600fc4d88798807f155c1df841f077a19ba01dc9c3023a01e2016c139054e08fa00dc01b083e1074016401b8036))) (q (ReplayFast.packedGroup 5 0x5c013800f024a00243bc800d006200dc585400d801e006c46a400b801e006c00688cf000600bc005400d8006009c012800b005e02ac001800b0986000c012800b005e00c40088017001e009c092880915dd002e008800f0036009c37580270022003c09280170032218c584803d161500260018027004a002400984c1005a003400d80170056002c011801d168a1eb43d980150f61002e00184c1001200b4013800f00560034401800b002a1dd2005c011002e009c0078125004a002c577401d800600940038413004604bc3fd40138006003400484c10036009c01280070826003c0a487b7100a1fe4011826d002e258a006c003001212f400d88148013000c25e801b004e0044007800d0506000c007800d00420024260801b004e0094008867b00521dd2006c0330006130425e801b004e00940ee81e111d600ac38480150ed1002600184bd0036009c0128011001e00d40f082830006009401a81e1097a003c3bb8003004a07840a4800d097a13040138011001e00240098871002a0cb4432812501362c22004c003001a00940f084bd0aca13040038413002209b44d989ab135217dc04d863907b60ed400487e9003a2322004c003004a07844df800901521a744624035803e00ce00680270022003c0928aee803f009c008800f0042007a016c021004e009400789430ee900a6011802c804f000c36082e903761e6a00ac459002900960088046802b000c008800f024a1a7401480148033280401d8b0a802300440014015801e010c2d6400f8006001c2ad8003000e10ac00b801510c616fc00783e7080a009a00ac003000e006400a855b05cd006600180070856156c00b8024801f130401a80070ab6005c012800707ce130425e800f00e6005c2ad8033006a006434e87e9008228c200cc00f003100d6003855b121a00541774033898200cc00380170ab600d42df4033898200e40198035806a01f2019c55f00661ff201cc5690a5613042ad83f10d92156c2ef84c1007e175a012c02514ae00ec5cc4025807a00e452c401d804a0072010c0210062000a020c03b16d1008602080210f5e18fc36086ea8087008431f86d9000e156c0194041801e000a01ec343007900fe1a4803c80770d2c01e403986a200f201bc339007900262278008806b03941504033801a16fa018c42d000d00be2128006805b0034193402989ee018200ec01d0b1d009e00e8570804b114c004c0090e89008e183803c80130024001401f8eea1b8c023401d8a6e000a00dc6c10005005e047800d801a011c001801700230084003842d00221e6a00bc023008e003600686c1056e005c39a400d856e) (q (ReplayFast.packedGroup 1 0x1d3c00180070ab6007c0478003001600341da8011002e002400d8027004a001c20983db0c7617e40028149015a000408a88c30e690036001800b0022) (ReplayFast.packedGroup 0 0x36))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20838 : (runProg 6 (evenMask 217) (s20838,get4 s20838 0) p20838).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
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
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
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
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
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
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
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
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  intro h12 h40 h56 h64 h76 h82 h84 h94 h95 h99 h104 h111 h116 h120
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u52 := (R u116 Z2666 116)
  have u55 := (R u64 (R u56 (R u40 Z2886 40) 56) 64)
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
  have good : Claims4 f s20838 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5137 u63 63) u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z969,Z6738,Z969,Z969⟩,Z2207,Z3593⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5540 u60 60),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u121 Z1277 121),(R Z6890 u24 24),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u121 Z2541 121),(R (R Z3895 u12 12) u76 76)⟩,⟨⟨(R u65 Z424 65),Z5984,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1712,Z7099,Z1712,Z1712⟩,Z2865,(R (R Z4768 u12 12) u76 76)⟩,⟨⟨Z696,Z6328,Z696,Z696⟩,⟨(R u40 Z1937 40),(R Z7594 u111 111),(R u40 Z1937 40),(R u40 Z1937 40)⟩,Z3322,(R (R (R Z4869 u12 12) u48 48) u76 76)⟩⟩,⟨⟨⟨(R u65 Z25 65),Z5214,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1053,(R Z6765 u82 82),Z1053,Z1053⟩,Z2273,Z3649⟩,⟨⟨Z294,(R Z5617 u32 32),Z294,Z294⟩,⟨Z1358,(R Z6923 u95 95),Z1358,Z1358⟩,(R u116 Z2598 116),(R (R Z4010 u12 12) u76 76)⟩,⟨⟨(R Z487 u76 76),(R Z6048 u82 82),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1753,(R Z7185 u111 111),Z1753,Z1753⟩,(R u121 Z2954 121),(R (R (R Z4798 u12 12) u63 63) u76 76)⟩,⟨⟨(R u7 Z725 7),Z6428,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u40 (R u7 Z1984 7) 40),(R (R Z7769 u95 95) u99 99),(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,Z3385,(R (R (R Z4893 u12 12) u63 63) u76 76)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5339 u63 63),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1112,Z6808,Z1112,Z1112⟩,Z2330,Z3729⟩,⟨⟨(R u71 Z322 71),(R Z5703 u60 60),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1424,(R (R Z6985 u24 24) u99 99),Z1424,Z1424⟩,(R u116 Z2700 116),(R Z4248 u60 60)⟩,⟨⟨(R Z544 u76 76),Z6124,(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1818,Z7320,Z1818,Z1818⟩,(R u57 Z3033 57),(R (R (R Z4826 u12 12) u32 32) u76 76)⟩,⟨⟨(R Z806 u76 76),Z6556,(R Z806 u76 76),(R Z806 u76 76)⟩,(R u121 Z2115 121),Z3451,Z4946⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5435 u32 32),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1174 71),(R Z6848 u95 95),(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u126 Z2394 126),Z3784⟩,⟨⟨(R u40 (R u7 Z341 7) 40),(R (R Z5800 u48 48) u60 60),(R u40 (R u7 Z341 7) 40),(R u40 (R u7 Z341 7) 40)⟩,⟨(R (R Z1577 u32 32) u63 63),(R Z7073 u95 95),(R (R Z1577 u32 32) u63 63),(R (R Z1577 u32 32) u63 63)⟩,Z2761,(R (R Z4743 u12 12) u76 76)⟩,⟨⟨Z646,Z6236,Z646,Z646⟩,⟨Z1871,(R (R Z7500 u55 55) u82 82),Z1871,Z1871⟩,(R u126 (R u121 Z3155 121) 126),(R (R (R Z4848 u12 12) u63 63) u76 76)⟩,⟨⟨Z879,(R (R Z6708 u55 55) u111 111),Z879,Z879⟩,Z2164,Z3506,(R Z5046 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z5158 u48 48) u84 84),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z984,Z6742,Z984,Z984⟩,(R (R Z2237 u99 99) u111 111),Z3610⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5565 u63 63),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1312 u58 58),(R Z6894 u99 99),(R Z1312 u58 58),(R Z1312 u58 58)⟩,(R u121 Z2548 121),(R (R Z3976 u12 12) u76 76)⟩,⟨⟨(R u65 Z431 65),(R Z5996 u95 95),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1729,Z7129,Z1729,Z1729⟩,(R Z2873 u120 120),(R (R Z4778 u12 12) u76 76)⟩,⟨⟨(R Z703 u94 94),(R (R Z6368 u82 82) u95 95),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1957,Z7608,Z1957,Z1957⟩,Z3352,(R (R (R Z4874 u12 12) u60 60) u76 76)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z5239 u32 32),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1064,Z6783,Z1064,Z1064⟩,Z2280,Z3677⟩,⟨⟨Z298,(R (R (R Z5636 u32 32) u48 48) u60 60),Z298,Z298⟩,⟨Z1375,(R Z6932 u82 82),Z1375,Z1375⟩,(R (R Z2635 u52 52) u55 55),(R (R Z4020 u12 12) u76 76)⟩,⟨⟨Z491,(R Z6068 u95 95),Z491,Z491⟩,⟨Z1757,(R Z7250 u99 99),Z1757,Z1757⟩,(R u121 Z2958 121),(R (R Z4803 u12 12) u76 76)⟩,⟨⟨Z758,(R Z6460 u95 95),Z758,Z758⟩,⟨(R u7 Z1995 7),(R (R Z7800 u99 99) u111 111),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3413,(R (R (R Z4900 u12 12) u63 63) u76 76)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5348 u32 32),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1126 u94 94),(R Z6817 u55 55),(R Z1126 u94 94),(R Z1126 u94 94)⟩,(R Z2345 u111 111),Z3750⟩,⟨⟨(R u71 Z327 71),(R Z5732 u48 48),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1444 u76 76) u84 84),(R Z7018 u99 99),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,(R (R u116 (R Z2715 u84 84) 116) u120 120),(R Z4548 u60 60)⟩,⟨⟨Z618,Z6172,Z618,Z618⟩,⟨(R u40 Z1823 40),Z7333,(R u40 Z1823 40),(R u40 Z1823 40)⟩,(R u121 Z3047 121),(R (R (R Z4832 u12 12) u32 32) u76 76)⟩,⟨⟨(R u1 Z814 1),(R (R Z6592 u95 95) u111 111),(R u1 Z814 1),(R u1 Z814 1)⟩,(R u121 Z2123 121),Z3471,Z4968⟩⟩,⟨⟨⟨Z141,Z5473,Z141,Z141⟩,⟨(R (R Z1233 u84 84) u120 120),Z6859,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,(R (R Z2425 u48 48) u63 63),Z3823⟩,⟨⟨(R u71 Z363 71),(R Z5833 u60 60),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R Z1655 u94 94) u95 95) u128 128),(R Z7082 u82 82),(R (R (R Z1655 u94 94) u95 95) u128 128),(R (R (R Z1655 u94 94) u95 95) u128 128)⟩,Z2770,(R (R (R Z4749 u12 12) u60 60) u76 76)⟩,⟨⟨Z651,(R Z6260 u95 95),Z651,Z651⟩,⟨Z1893,(R (R Z7524 u82 82) u99 99),Z1893,Z1893⟩,(R u126 Z3198 126),(R (R Z4853 u12 12) u76 76)⟩,⟨⟨Z889,(R Z6720 u24 24),Z889,Z889⟩,Z2175,Z3522,(R (R Z5066 u48 48) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z5176 u48 48) u60 60) u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1023,(R Z6750 u82 82),Z1023,Z1023⟩,(R (R Z2241 u99 99) u111 111),Z3632⟩,⟨⟨Z247,(R Z5594 u32 32),Z247,Z247⟩,⟨(R (R Z1336 u82 82) u94 94),(R Z6900 u55 55),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,Z2560,(R (R Z3986 u12 12) u76 76)⟩,⟨⟨(R Z462 u12 12),Z6008,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1740,Z7148,Z1740,Z1740⟩,Z2877,(R (R Z4784 u12 12) u76 76)⟩,⟨⟨(R u7 Z710 7),Z6404,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1971 u104 104),(R (R Z7659 u55 55) u95 95),(R Z1971 u104 104),(R Z1971 u104 104)⟩,Z3359,(R (R Z4878 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5266 u60 60),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1074,(R Z6796 u82 82),Z1074,Z1074⟩,(R Z2291 u76 76),Z3696⟩,⟨⟨(R u7 Z306 7),(R (R (R Z5652 u32 32) u60 60) u63 63),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1392 u95 95),(R Z6939 u99 99),(R Z1392 u95 95),(R Z1392 u95 95)⟩,(R u116 Z2644 116),(R (R Z4030 u12 12) u76 76)⟩,⟨⟨(R Z515 u12 12),(R Z6092 u111 111),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1761,(R Z7274 u99 99),Z1761,Z1761⟩,(R u121 Z2962 121),(R (R Z4808 u12 12) u76 76)⟩,⟨⟨Z787,(R Z6484 u111 111),Z787,Z787⟩,(R u56 (R u40 Z2049 40) 56),Z3424,(R Z4910 u84 84)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5407 u63 63),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1141 7),(R (R Z6832 u24 24) u99 99),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u126 Z2380 126),Z3756⟩,⟨⟨(R u71 Z331 71),(R Z5766 u60 60),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1470 u30 30) u61 61),Z7055,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R (R (R Z2740 u54 54) u55 55) u61 61),(R Z4644 u60 60)⟩,⟨⟨Z625,Z6188,Z625,Z625⟩,⟨(R u40 Z1831 40),(R (R Z7404 u82 82) u99 99),(R u40 Z1831 40),(R u40 Z1831 40)⟩,(R u121 Z3057 121),(R (R Z4838 u12 12) u76 76)⟩,⟨⟨(R u65 Z851 65),(R Z6628 u55 55),(R u65 Z851 65),(R u65 Z851 65)⟩,Z2131,Z3493,(R Z5001 u63 63)⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z5488 u48 48),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u57 Z1244 57),(R (R Z6866 u99 99) u111 111),(R u57 Z1244 57),(R u57 Z1244 57)⟩,(R (R (R Z2504 u104 104) u111 111) u128 128),Z3837⟩,⟨⟨Z387,Z5956,Z387,Z387⟩,⟨Z1659,(R (R Z7086 u82 82) u95 95),Z1659,Z1659⟩,(R u126 Z2807 126),(R (R (R Z4753 u12 12) u76 76) u84 84)⟩,⟨⟨Z657,(R Z6284 u111 111),Z657,Z657⟩,⟨Z1919,(R Z7578 u24 24),Z1919,Z1919⟩,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R Z4859 u12 12) u76 76)⟩,⟨⟨Z938,Z6725,Z938,Z938⟩,Z2185,Z3564,(R (R Z5081 u48 48) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5193,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1044,Z6760,Z1044,Z1044⟩,(R (R (R Z2267 u12 12) u48 48) u60 60),Z3642⟩,⟨⟨Z270,(R Z5609 u32 32),Z270,Z270⟩,⟨Z1341,(R Z6918 u82 82),Z1341,Z1341⟩,(R (R Z2585 u54 54) u58 58),(R (R Z3996 u12 12) u76 76)⟩,⟨⟨Z483,Z6030,Z483,Z483⟩,⟨Z1746,(R Z7174 u82 82),Z1746,Z1746⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z4793 u12 12) u76 76)⟩,⟨⟨(R u7 Z719 7),(R Z6416 u95 95),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1975,(R Z7741 u99 99),Z1975,Z1975⟩,Z3376,(R (R (R (R Z4887 u12 12) u48 48) u60 60) u76 76)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5292 u48 48),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R (R Z1098 u24 24) u30 30) u54 54),(R Z6802 u82 82),(R (R (R Z1098 u24 24) u30 30) u54 54),(R (R (R Z1098 u24 24) u30 30) u54 54)⟩,Z2295,Z3713⟩,⟨⟨(R u71 Z318 71),(R Z5678 u60 60),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1415 u12 12) u32 32),Z6961,(R (R Z1415 u12 12) u32 32),(R (R Z1415 u12 12) u32 32)⟩,Z2657,(R (R (R Z4046 u12 12) u63 63) u76 76)⟩,⟨⟨Z538,Z6112,Z538,Z538⟩,⟨Z1773,(R Z7298 u95 95),Z1773,Z1773⟩,(R u126 (R u121 Z2996 121) 126),(R (R Z4815 u12 12) u76 76)⟩,⟨⟨Z799,(R Z6512 u24 24),Z799,Z799⟩,(R u57 Z2095 57),Z3430,Z4921⟩⟩,⟨⟨⟨Z88,Z5425,Z88,Z88⟩,⟨(R u71 Z1161 71),(R Z6841 u99 99),(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u126 Z2388 126),Z3776⟩,⟨⟨(R u7 Z335 7),(R Z5785 u63 63),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1497 u94 94) u95 95),(R Z7061 u99 99),(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,Z2748,(R (R (R Z4733 u12 12) u76 76) u84 84)⟩,⟨⟨Z632,(R Z6208 u99 99),Z632,Z632⟩,⟨Z1859,(R (R Z7454 u95 95) u99 99),Z1859,Z1859⟩,(R u116 Z3106 116),(R (R Z4843 u12 12) u76 76)⟩,⟨⟨(R Z859 u82 82),(R Z6664 u111 111),(R Z859 u82 82),(R Z859 u82 82)⟩,(R (R Z2157 u46 46) u58 58),Z3500,(R Z5014 u48 48)⟩⟩,⟨⟨⟨(R Z190 u84 84),Z5521,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u121 Z1270 121),Z6886,(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R u57 Z2512 57),Z3866⟩,⟨⟨(R u65 Z415 65),Z5968,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u65 Z1694 65),Z7095,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R Z2821 u120 120),(R (R (R Z4760 u12 12) u76 76) u84 84)⟩,⟨⟨Z679,Z6304,Z679,Z679⟩,⟨Z1923,Z7589,Z1923,Z1923⟩,(R (R (R Z3261 u95 95) u111 111) u128 128),(R (R Z4863 u12 12) u76 76)⟩,⟨⟨(R Z964 u84 84),(R Z6734 u82 82),(R Z964 u84 84),(R Z964 u84 84)⟩,Z2189,Z3570,(R (R Z5101 u63 63) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5138 u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z972,(R Z6739 u95 95),Z972,Z972⟩,Z2219,Z3594⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5541 u63 63),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1288,Z6891,Z1288,Z1288⟩,(R u121 Z2542 121),Z3915⟩,⟨⟨(R u65 Z427 65),(R Z5988 u24 24),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1723,(R Z7100 u99 99),Z1723,Z1723⟩,Z2866,(R (R Z4769 u12 12) u76 76)⟩,⟨⟨(R Z699 u94 94),(R Z6340 u111 111),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z7596 u55 55),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,Z3326,(R (R Z4870 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z5216,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1054,Z6766,Z1054,Z1054⟩,Z2274,Z3651⟩,⟨⟨Z295,(R (R Z5623 u32 32) u60 60),Z295,Z295⟩,⟨Z1365,Z6924,Z1365,Z1365⟩,(R Z2611 u82 82),(R (R Z4012 u12 12) u76 76)⟩,⟨⟨(R Z488 u76 76),Z6052,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1754,(R Z7195 u99 99),Z1754,Z1754⟩,(R u121 Z2955 121),(R (R Z4799 u12 12) u76 76)⟩,⟨⟨(R u71 Z733 71),(R Z6440 u111 111),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u40 (R u7 Z1986 7) 40),(R (R Z7773 u95 95) u111 111),(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,Z3386,(R (R (R Z4896 u12 12) u60 60) u76 76)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5340 u32 32),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1118,Z6810,Z1118,Z1118⟩,Z2339,Z3733⟩,⟨⟨(R u71 Z324 71),(R Z5704 u63 63),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1427,(R Z6988 u24 24),Z1427,Z1427⟩,(R u116 Z2706 116),Z4390⟩,⟨⟨Z599,(R Z6128 u24 24),Z599,Z599⟩,⟨(R u40 Z1819 40),Z7322,(R u40 Z1819 40),(R u40 Z1819 40)⟩,(R u57 Z3034 57),(R (R (R Z4827 u12 12) u32 32) u76 76)⟩,⟨⟨Z808,(R Z6560 u111 111),Z808,Z808⟩,(R u121 Z2117 121),Z3456,Z4947⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5441 u32 32) u60 60),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1210,(R (R Z6849 u95 95) u99 99),Z1210,Z1210⟩,Z2396,Z3786⟩,⟨⟨(R u40 (R u7 Z343 7) 40),(R Z5809 u60 60),(R u40 (R u7 Z343 7) 40),(R u40 (R u7 Z343 7) 40)⟩,⟨(R (R Z1578 u32 32) u63 63),Z7074,(R (R Z1578 u32 32) u63 63),(R (R Z1578 u32 32) u63 63)⟩,Z2766,(R (R (R Z4744 u12 12) u48 48) u76 76)⟩,⟨⟨Z647,Z6244,Z647,Z647⟩,⟨Z1877,(R (R Z7512 u24 24) u82 82),Z1877,Z1877⟩,(R u126 (R u121 Z3156 121) 126),(R (R Z4849 u12 12) u76 76)⟩,⟨⟨Z882,Z6713,Z882,Z882⟩,Z2166,Z3509,(R Z5058 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5164 u63 63) u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z992 u24 24) u52 52),Z6744,(R (R Z992 u24 24) u52 52),(R (R Z992 u24 24) u52 52)⟩,(R Z2238 u111 111),Z3611⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5570 u48 48) u60 60),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1313 u30 30) u58 58),Z6895,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,(R u121 Z2550 121),(R (R (R Z3978 u12 12) u76 76) u84 84)⟩,⟨⟨Z440,Z6000,Z440,Z440⟩,⟨Z1734,(R Z7130 u99 99),Z1734,Z1734⟩,(R Z2874 u120 120),(R (R Z4779 u12 12) u76 76)⟩,⟨⟨(R Z704 u94 94),(R Z6380 u82 82),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1959,(R Z7614 u99 99),Z1959,Z1959⟩,Z3353,(R (R (R Z4875 u12 12) u63 63) u76 76)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5243 u32 32),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1070,Z6785,Z1070,Z1070⟩,Z2282,Z3689⟩,⟨⟨(R u7 Z302 7),(R (R (R Z5637 u32 32) u48 48) u63 63),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z1388 u95 95),Z6933,(R Z1388 u95 95),(R Z1388 u95 95)⟩,(R Z2637 u52 52),(R (R (R Z4022 u12 12) u48 48) u76 76)⟩,⟨⟨(R Z492 u76 76),(R Z6074 u99 99),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1758,(R (R Z7262 u95 95) u111 111),Z1758,Z1758⟩,(R u121 Z2959 121),(R (R Z4804 u12 12) u76 76)⟩,⟨⟨(R (R Z779 u12 12) u32 32),Z6464,(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,⟨(R u71 Z2019 71),(R (R Z7827 u99 99) u111 111),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3415,(R (R (R (R Z4903 u12 12) u60 60) u63 63) u76 76)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5350 u32 32) u60 60),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1127 u82 82) u94 94),(R Z6818 u24 24),(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,Z2346,Z3752⟩,⟨⟨(R u71 Z328 71),(R (R Z5736 u48 48) u60 60),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1445 u76 76) u84 84),Z7037,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,(R (R u116 (R Z2717 u84 84) 116) u120 120),Z4590⟩,⟨⟨Z620,Z6176,Z620,Z620⟩,⟨(R u40 Z1825 40),(R Z7334 u95 95),(R u40 Z1825 40),(R u40 Z1825 40)⟩,(R u121 Z3048 121),(R (R (R Z4834 u12 12) u32 32) u76 76)⟩,⟨⟨(R u1 Z817 1),(R (R Z6600 u55 55) u95 95),(R u1 Z817 1),(R u1 Z817 1)⟩,(R u121 Z2125 121),Z3472,Z4971⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z5479 u60 60),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1235,(R Z6860 u111 111),Z1235,Z1235⟩,(R (R Z2426 u48 48) u63 63),Z3830⟩,⟨⟨(R u71 Z365 71),(R (R Z5842 u48 48) u63 63),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R (R Z1656 u94 94) u95 95) u128 128),(R Z7083 u82 82),(R (R (R Z1656 u94 94) u95 95) u128 128),(R (R (R Z1656 u94 94) u95 95) u128 128)⟩,Z2771,(R (R (R Z4750 u12 12) u63 63) u76 76)⟩,⟨⟨Z652,(R Z6266 u99 99),Z652,Z652⟩,⟨Z1894,(R (R (R Z7532 u82 82) u95 95) u99 99),Z1894,Z1894⟩,(R u126 Z3204 126),(R (R Z4854 u12 12) u76 76)⟩,⟨⟨Z917,Z6721,Z917,Z917⟩,Z2177,Z3524,(R (R Z5072 u63 63) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5181 u60 60) u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1027,Z6754,Z1027,Z1027⟩,Z2242,Z3633⟩,⟨⟨Z267,(R (R Z5597 u32 32) u63 63),Z267,Z267⟩,⟨(R Z1337 u94 94),Z6901,(R Z1337 u94 94),(R Z1337 u94 94)⟩,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R Z3988 u12 12) u76 76)⟩,⟨⟨Z472,Z6016,Z472,Z472⟩,⟨Z1741,(R Z7154 u99 99),Z1741,Z1741⟩,(R u57 Z2945 57),(R (R Z4787 u12 12) u76 76)⟩,⟨⟨(R u7 Z713 7),(R Z6408 u24 24),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1972 u104 104),(R (R (R Z7698 u24 24) u95 95) u99 99),(R Z1972 u104 104),(R Z1972 u104 104)⟩,Z3372,(R (R (R Z4881 u12 12) u60 60) u76 76)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5277,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1075,(R Z6798 u82 82),Z1075,Z1075⟩,(R Z2292 u76 76),Z3707⟩,⟨⟨(R u7 Z309 7),Z5655,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1393 u95 95),Z6942,(R Z1393 u95 95),(R Z1393 u95 95)⟩,(R u116 Z2646 116),(R (R Z4034 u12 12) u76 76)⟩,⟨⟨(R Z518 u12 12),(R Z6100 u55 55),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1762,(R Z7293 u82 82),Z1762,Z1762⟩,(R u121 Z2963 121),(R (R (R Z4811 u12 12) u60 60) u76 76)⟩,⟨⟨Z788,(R Z6492 u55 55),Z788,Z788⟩,(R (R u40 Z2052 40) u48 48),Z3425,(R (R Z4914 u48 48) u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5420,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1143 7),(R Z6835 u24 24),(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u126 Z2382 126),Z3757⟩,⟨⟨(R u71 Z332 71),(R (R Z5772 u48 48) u60 60),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1472 u30 30) u61 61),Z7058,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,(R (R (R Z2741 u54 54) u55 55) u61 61),(R (R Z4666 u48 48) u60 60)⟩,⟨⟨Z628,(R Z6192 u24 24),Z628,Z628⟩,⟨Z1833,Z7413,Z1833,Z1833⟩,(R u121 Z3058 121),(R (R Z4839 u12 12) u76 76)⟩,⟨⟨(R u65 Z853 65),(R Z6632 u99 99),(R u65 Z853 65),(R u65 Z853 65)⟩,Z2136,Z3495,(R Z5010 u60 60)⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R Z5492 u48 48) u60 60),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u57 Z1248 57),(R Z6878 u111 111),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R (R (R Z2505 u104 104) u111 111) u128 128),Z3839⟩,⟨⟨(R u1 Z389 1),Z5958,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u1 Z1663 1),(R Z7087 u82 82),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u126 Z2815 126),(R (R (R (R Z4755 u12 12) u32 32) u76 76) u84 84)⟩,⟨⟨Z663,(R Z6292 u55 55),Z663,Z663⟩,⟨Z1920,(R (R Z7581 u24 24) u99 99),Z1920,Z1920⟩,(R (R Z3258 u111 111) u128 128),(R (R Z4860 u12 12) u76 76)⟩,⟨⟨Z940,Z6731,Z940,Z940⟩,Z2186,Z3566,(R (R Z5087 u63 63) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5200,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1046,(R Z6761 u111 111),Z1046,Z1046⟩,Z2269,Z3644⟩,⟨⟨Z272,(R Z5613 u32 32),Z272,Z272⟩,⟨Z1346,Z6919,Z1346,Z1346⟩,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z3998 u12 12) u32 32) u76 76)⟩,⟨⟨Z484,Z6032,Z484,Z484⟩,⟨Z1749,Z7175,Z1749,Z1749⟩,(R u121 Z2949 121),(R (R Z4794 u12 12) u76 76)⟩,⟨⟨(R u7 Z720 7),Z6420,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1976 u104 104),(R Z7750 u99 99),(R Z1976 u104 104),(R Z1976 u104 104)⟩,Z3380,(R (R (R (R Z4888 u12 12) u48 48) u63 63) u76 76)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5301 u60 60),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z6803 u82 82) u111 111),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,Z2310,Z3715⟩,⟨⟨(R u71 Z319 71),(R Z5679 u63 63),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1416 u32 32) u60 60),Z6963,(R (R Z1416 u32 32) u60 60),(R (R Z1416 u32 32) u60 60)⟩,(R Z2665 u99 99),(R Z4116 u60 60)⟩,⟨⟨(R Z540 u76 76),(R Z6114 u82 82),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1787,Z7299,Z1787,Z1787⟩,(R u126 (R u121 Z2997 121) 126),(R (R (R Z4819 u12 12) u48 48) u76 76)⟩,⟨⟨Z800,(R (R Z6524 u24 24) u111 111),Z800,Z800⟩,(R u57 Z2100 57),Z3441,Z4931⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5427,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1165 71),Z6842,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u126 Z2390 126),Z3780⟩,⟨⟨(R u7 Z336 7),(R Z5794 u60 60),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1498 u94 94),Z7064,(R Z1498 u94 94),(R Z1498 u94 94)⟩,Z2749,(R (R Z4736 u12 12) u76 76)⟩,⟨⟨Z635,Z6212,Z635,Z635⟩,⟨(R u116 Z1860 116),(R Z7461 u99 99),(R u116 Z1860 116),(R u116 Z1860 116)⟩,(R u116 Z3117 116),(R (R Z4844 u12 12) u76 76)⟩,⟨⟨Z873,(R Z6672 u55 55),Z873,Z873⟩,(R (R Z2159 u46 46) u58 58),Z3501,Z5021⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z5524,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u121 Z1271 121),(R Z6887 u82 82),(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u57 Z2518 57),Z3868⟩,⟨⟨(R u65 Z418 65),Z5972,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u65 Z1695 65),(R Z7096 u24 24),(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2862,(R (R (R Z4762 u12 12) u76 76) u84 84)⟩,⟨⟨Z680,(R Z6308 u24 24),Z680,Z680⟩,⟨Z1924,(R Z7590 u99 99),Z1924,Z1924⟩,Z3317,(R (R Z4864 u12 12) u76 76)⟩,⟨⟨(R Z966 u84 84),Z6735,(R Z966 u84 84),(R Z966 u84 84)⟩,Z2194,Z3574,(R (R Z5114 u63 63) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5156 u63 63) u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z973,Z6740,Z973,Z973⟩,Z2225,Z3595⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5550 u63 63),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z6892 u95 95),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,(R u121 Z2544 121),Z3931⟩,⟨⟨(R u65 Z428 65),Z5990,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1724,Z7103,Z1724,Z1724⟩,Z2868,(R (R Z4772 u12 12) u76 76)⟩,⟨⟨(R Z701 u94 94),(R Z6348 u55 55),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1955,(R (R Z7598 u95 95) u99 99),Z1955,Z1955⟩,Z3328,(R (R Z4871 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z5235 u32 32),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1056,(R Z6770 u95 95),Z1056,Z1056⟩,Z2276,Z3663⟩,⟨⟨Z296,(R Z5628 u32 32),Z296,Z296⟩,⟨Z1369,(R Z6925 u99 99),Z1369,Z1369⟩,Z2613,(R (R Z4014 u12 12) u76 76)⟩,⟨⟨(R Z489 u76 76),Z6056,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1755,Z7217,Z1755,Z1755⟩,(R u121 Z2956 121),(R (R Z4801 u12 12) u76 76)⟩,⟨⟨(R u71 Z736 71),(R Z6448 u55 55),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u7 Z1990 7),(R (R Z7775 u55 55) u95 95),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3388,(R (R (R Z4897 u12 12) u63 63) u76 76)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5342 u32 32),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1123 u82 82) u94 94),(R Z6811 u99 99),(R (R Z1123 u82 82) u94 94),(R (R Z1123 u82 82) u94 94)⟩,(R Z2342 u111 111),Z3737⟩,⟨⟨(R u71 Z325 71),Z5719,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1433,(R Z6994 u99 99),Z1433,Z1433⟩,(R (R u116 Z2713 116) u120 120),(R (R Z4462 u32 32) u60 60)⟩,⟨⟨Z609,(R Z6136 u95 95),Z609,Z609⟩,⟨Z1820,Z7328,Z1820,Z1820⟩,(R u121 Z3045 121),(R (R (R Z4830 u12 12) u32 32) u76 76)⟩,⟨⟨(R Z809 u76 76),(R (R Z6576 u95 95) u99 99),(R Z809 u76 76),(R Z809 u76 76)⟩,(R u121 Z2119 121),Z3469,Z4960⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5458,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1222,(R Z6856 u99 99),Z1222,Z1222⟩,(R (R Z2422 u48 48) u63 63),Z3803⟩,⟨⟨(R u71 Z361 71),(R (R Z5821 u48 48) u60 60),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1649,(R Z7075 u99 99),Z1649,Z1649⟩,Z2767,(R (R Z4745 u12 12) u76 76)⟩,⟨⟨Z649,Z6248,Z649,Z649⟩,⟨Z1879,(R (R (R Z7515 u24 24) u82 82) u99 99),Z1879,Z1879⟩,(R u126 (R u121 Z3157 121) 126),(R (R Z4850 u12 12) u76 76)⟩,⟨⟨Z887,Z6715,Z887,Z887⟩,Z2171,Z3512,(R Z5063 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5170 u60 60) u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z994 u52 52),(R Z6745 u111 111),(R Z994 u52 52),(R Z994 u52 52)⟩,(R Z2239 u99 99),Z3613⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5580 u63 63),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1314 u30 30) u58 58),Z6897,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,(R u121 Z2551 121),(R (R (R Z3980 u12 12) u76 76) u84 84)⟩,⟨⟨Z459,(R Z6002 u99 99),Z459,Z459⟩,⟨Z1735,(R Z7145 u99 99),Z1735,Z1735⟩,(R Z2875 u120 120),(R (R (R Z4782 u12 12) u60 60) u76 76)⟩,⟨⟨Z705,(R (R Z6392 u82 82) u111 111),Z705,Z705⟩,⟨Z1968,(R (R Z7617 u55 55) u99 99),Z1968,Z1968⟩,Z3355,(R (R (R Z4876 u12 12) u48 48) u76 76)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5245 u32 32) u60 60),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1072,(R Z6786 u99 99),Z1072,Z1072⟩,Z2285,Z3691⟩,⟨⟨(R u7 Z303 7),(R (R Z5645 u32 32) u60 60),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R Z1389 u95 95),(R Z6937 u95 95),(R Z1389 u95 95),(R Z1389 u95 95)⟩,(R u116 Z2640 116),(R (R (R Z4024 u12 12) u48 48) u76 76)⟩,⟨⟨Z493,(R Z6076 u99 99),Z493,Z493⟩,⟨Z1759,(R Z7265 u99 99),Z1759,Z1759⟩,(R u121 Z2960 121),(R (R Z4805 u12 12) u76 76)⟩,⟨⟨(R (R Z780 u12 12) u48 48),(R Z6468 u99 99),(R (R Z780 u12 12) u48 48),(R (R Z780 u12 12) u48 48)⟩,(R (R (R Z2024 u99 99) u104 104) u111 111),Z3417,(R Z4904 u84 84)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5397 u48 48),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1128 u82 82) u94 94),Z6821,(R (R Z1128 u82 82) u94 94),(R (R Z1128 u82 82) u94 94)⟩,(R Z2347 u111 111),Z3753⟩,⟨⟨(R u71 Z329 71),(R Z5759 u60 60),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1447,(R Z7039 u82 82),Z1447,Z1447⟩,(R (R u116 (R Z2718 u84 84) 116) u120 120),(R Z4594 u48 48)⟩,⟨⟨Z621,(R Z6180 u82 82),Z621,Z621⟩,⟨Z1827,(R (R Z7367 u95 95) u111 111),Z1827,Z1827⟩,(R u121 Z3055 121),(R (R (R (R Z4836 u12 12) u32 32) u60 60) u76 76)⟩,⟨⟨(R u1 Z823 1),(R Z6602 u99 99),(R u1 Z823 1),(R u1 Z823 1)⟩,(R u121 Z2126 121),Z3475,(R Z4978 u63 63)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z5480 u63 63),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u57 Z1239 57),(R Z6862 u55 55),(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2493,Z3833⟩,⟨⟨(R u71 Z366 71),(R (R Z5845 u48 48) u60 60),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1657 u95 95) u128 128),(R (R Z7084 u24 24) u82 82),(R (R Z1657 u95 95) u128 128),(R (R Z1657 u95 95) u128 128)⟩,(R u126 Z2803 126),(R (R (R Z4751 u12 12) u76 76) u84 84)⟩,⟨⟨Z653,(R Z6268 u99 99),Z653,Z653⟩,⟨Z1897,(R (R Z7548 u82 82) u99 99),Z1897,Z1897⟩,(R u126 Z3205 126),(R (R Z4855 u12 12) u76 76)⟩,⟨⟨Z919,Z6723,Z919,Z919⟩,Z2180,Z3534,(R Z5073 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5182 u63 63) u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1030,Z6756,Z1030,Z1030⟩,Z2244,Z3635⟩,⟨⟨Z268,(R (R Z5606 u32 32) u60 60),Z268,Z268⟩,⟨(R (R Z1339 u82 82) u94 94),Z6909,(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R Z3990 u12 12) u76 76)⟩,⟨⟨Z473,(R Z6020 u111 111),Z473,Z473⟩,⟨Z1743,(R (R Z7155 u99 99) u111 111),Z1743,Z1743⟩,(R u57 Z2946 57),(R (R Z4790 u12 12) u76 76)⟩,⟨⟨(R u7 Z714 7),Z6410,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1973 u104 104),(R (R Z7705 u24 24) u99 99),(R Z1973 u104 104),(R Z1973 u104 104)⟩,Z3373,(R (R (R Z4882 u12 12) u63 63) u76 76)⟩⟩,⟨⟨⟨Z35,Z5279,Z35,Z35⟩,⟨Z1076,(R (R Z6799 u82 82) u99 99),Z1076,Z1076⟩,(R Z2293 u76 76),Z3710⟩,⟨⟨(R u7 Z315 7),(R Z5662 u63 63),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1394,(R (R Z6948 u24 24) u82 82),Z1394,Z1394⟩,(R u116 Z2648 116),(R (R (R Z4042 u12 12) u60 60) u76 76)⟩,⟨⟨Z519,Z6104,Z519,Z519⟩,⟨Z1763,Z7294,Z1763,Z1763⟩,(R u121 Z2964 121),(R (R (R Z4812 u12 12) u63 63) u76 76)⟩,⟨⟨Z794,(R (R Z6500 u24 24) u95 95),Z794,Z794⟩,(R u57 Z2086 57),Z3427,(R Z4915 u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5422,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1146 7),(R Z6839 u95 95),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u126 Z2384 126),Z3763⟩,⟨⟨(R u71 Z333 71),(R (R Z5773 u48 48) u63 63),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R Z1495 u94 94) u95 95),(R Z7059 u95 95),(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,(R (R Z2744 u54 54) u61 61),(R Z4716 u60 60)⟩,⟨⟨Z629,(R Z6200 u95 95),Z629,Z629⟩,⟨(R u40 Z1836 40),(R Z7416 u99 99),(R u40 Z1836 40),(R u40 Z1836 40)⟩,(R u121 Z3059 121),(R (R Z4841 u12 12) u76 76)⟩,⟨⟨(R u65 Z854 65),(R (R Z6644 u99 99) u111 111),(R u65 Z854 65),(R u65 Z854 65)⟩,Z2145,Z3496,Z5012⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z5498 u63 63),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u121 Z1265 121),Z6884,(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R (R Z2506 u104 104) u128 128),Z3854⟩,⟨⟨(R u1 Z392 1),Z5960,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u1 Z1672 1),(R (R Z7088 u82 82) u99 99),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u126 Z2816 126),(R (R (R Z4756 u12 12) u76 76) u84 84)⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z6296 u82 82),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1921,(R Z7584 u24 24),Z1921,Z1921⟩,(R (R Z3259 u95 95) u128 128),(R (R (R Z4861 u12 12) u48 48) u76 76)⟩,⟨⟨Z942,Z6732,Z942,Z942⟩,Z2187,Z3568,(R Z5091 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5201 u48 48),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1049,(R Z6763 u55 55),Z1049,Z1049⟩,Z2270,Z3645⟩,⟨⟨Z292,(R (R Z5615 u32 32) u60 60),Z292,Z292⟩,⟨Z1347,Z6920,Z1347,Z1347⟩,(R u116 Z2587 116),(R (R Z4002 u12 12) u76 76)⟩,⟨⟨Z485,Z6036,Z485,Z485⟩,⟨Z1750,Z7176,Z1750,Z1750⟩,(R u121 Z2951 121),(R (R Z4795 u12 12) u76 76)⟩,⟨⟨(R u7 Z722 7),(R Z6422 u99 99),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1977,(R (R Z7751 u99 99) u111 111),Z1977,Z1977⟩,Z3382,(R (R Z4889 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5309 u63 63),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1105,(R (R Z6805 u55 55) u82 82),Z1105,Z1105⟩,(R (R Z2318 u46 46) u61 61),Z3725⟩,⟨⟨(R u71 Z320 71),(R Z5686 u63 63),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R (R Z1420 u12 12) u32 32) u60 60),Z6974,(R (R (R Z1420 u12 12) u32 32) u60 60),(R (R (R Z1420 u12 12) u32 32) u60 60)⟩,(R u116 Z2694 116),(R (R Z4162 u48 48) u84 84)⟩,⟨⟨(R Z541 u76 76),(R Z6116 u82 82),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1788,(R Z7300 u99 99),Z1788,Z1788⟩,(R u126 (R u121 Z2998 121) 126),(R (R (R Z4824 u12 12) u60 60) u76 76)⟩,⟨⟨Z804,(R (R Z6532 u24 24) u55 55),Z804,Z804⟩,(R u57 Z2102 57),Z3443,Z4933⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5431 u32 32),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1167 71),Z6844,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u126 Z2391 126),Z3782⟩,⟨⟨(R u40 (R u7 Z338 7) 40),(R Z5795 u63 63),(R u40 (R u7 Z338 7) 40),(R u40 (R u7 Z338 7) 40)⟩,⟨Z1564,(R Z7068 u82 82),Z1564,Z1564⟩,Z2755,(R (R Z4739 u12 12) u76 76)⟩,⟨⟨Z641,(R Z6224 u111 111),Z641,Z641⟩,⟨(R u116 Z1864 116),(R (R Z7490 u24 24) u82 82),(R u116 Z1864 116),(R u116 Z1864 116)⟩,(R Z3120 u128 128),(R (R Z4845 u12 12) u76 76)⟩,⟨⟨Z875,(R Z6692 u111 111),Z875,Z875⟩,(R (R Z2161 u46 46) u58 58),Z3503,(R (R Z5040 u48 48) u60 60)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R Z5531 u63 63),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u121 Z1274 121),Z6888,(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R u121 Z2535 121),Z3875⟩,⟨⟨(R u65 Z421 65),(R Z5976 u82 82),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u65 Z1703 65),Z7097,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2863,(R (R (R (R Z4766 u12 12) u60 60) u76 76) u84 84)⟩,⟨⟨Z683,(R Z6316 u95 95),Z683,Z683⟩,⟨(R u40 Z1925 40),Z7591,(R u40 Z1925 40),(R u40 Z1925 40)⟩,Z3318,(R (R (R Z4866 u12 12) u60 60) u76 76)⟩,⟨⟨(R Z967 u84 84),Z6736,(R Z967 u84 84),(R Z967 u84 84)⟩,Z2196,Z3585,(R (R (R Z5126 u32 32) u63 63) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5157 u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z978,(R Z6741 u99 99),Z978,Z978⟩,(R (R Z2236 u99 99) u111 111),Z3609⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5559 u48 48),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1311 u30 30) u58 58),Z6893,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,(R u121 Z2547 121),(R (R Z3974 u12 12) u76 76)⟩,⟨⟨(R u65 Z430 65),Z5992,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1726,(R Z7122 u24 24),Z1726,Z1726⟩,(R Z2872 u120 120),(R (R Z4776 u12 12) u76 76)⟩,⟨⟨(R Z702 u94 94),(R Z6356 u82 82),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1956,(R Z7605 u99 99),Z1956,Z1956⟩,Z3351,(R (R Z4872 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z5237 u32 32),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1058,(R Z6772 u99 99),Z1058,Z1058⟩,Z2279,Z3670⟩,⟨⟨Z297,(R (R Z5630 u32 32) u60 60),Z297,Z297⟩,⟨Z1370,Z6928,Z1370,Z1370⟩,(R (R Z2634 u52 52) u55 55),(R (R Z4016 u12 12) u76 76)⟩,⟨⟨(R Z490 u76 76),(R Z6060 u24 24),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1756,(R (R Z7241 u24 24) u99 99),Z1756,Z1756⟩,(R u121 Z2957 121),(R (R Z4802 u12 12) u76 76)⟩,⟨⟨(R u71 Z742 71),(R Z6452 u24 24),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u7 Z1992 7),(R Z7799 u99 99),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3390,(R (R (R Z4899 u12 12) u60 60) u76 76)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5344 u32 32),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1124 u82 82) u94 94),Z6814,(R (R Z1124 u82 82) u94 94),(R (R Z1124 u82 82) u94 94)⟩,(R Z2344 u111 111),Z3738⟩,⟨⟨(R u71 Z326 71),(R Z5730 u60 60),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1441 u76 76) u84 84),(R Z7009 u99 99),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,(R (R u116 (R Z2714 u84 84) 116) u120 120),Z4518⟩,⟨⟨Z615,(R Z6144 u99 99),Z615,Z615⟩,⟨Z1822,(R Z7329 u111 111),Z1822,Z1822⟩,(R u121 Z3046 121),(R (R (R (R Z4831 u12 12) u32 32) u48 48) u76 76)⟩,⟨⟨Z811,(R Z6580 u95 95),Z811,Z811⟩,(R u121 Z2121 121),Z3470,(R Z4964 u60 60)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5462 u60 60),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1231 u84 84) u120 120),Z6857,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,(R Z2423 u48 48),Z3806⟩,⟨⟨(R u71 Z362 71),(R (R Z5822 u48 48) u63 63),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R (R Z1654 u94 94) u95 95) u128 128),Z7078,(R (R (R Z1654 u94 94) u95 95) u128 128),(R (R (R Z1654 u94 94) u95 95) u128 128)⟩,Z2769,(R (R Z4746 u12 12) u76 76)⟩,⟨⟨Z650,(R Z6252 u24 24),Z650,Z650⟩,⟨Z1888,(R (R Z7518 u24 24) u82 82),Z1888,Z1888⟩,(R u126 Z3197 126),(R (R (R Z4852 u12 12) u48 48) u76 76)⟩,⟨⟨Z888,Z6716,Z888,Z888⟩,Z2173,Z3519,(R Z5065 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5172 u48 48) u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z996 u24 24) u52 52),Z6748,(R (R Z996 u24 24) u52 52),(R (R Z996 u24 24) u52 52)⟩,(R (R Z2240 u99 99) u111 111),Z3620⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5589 u32 32),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1317,(R Z6898 u111 111),Z1317,Z1317⟩,Z2556,(R (R Z3984 u12 12) u76 76)⟩,⟨⟨(R Z461 u12 12),(R Z6004 u99 99),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1737,Z7146,Z1737,Z1737⟩,(R Z2876 u120 120),(R (R (R Z4783 u12 12) u63 63) u76 76)⟩,⟨⟨(R u7 Z707 7),(R (R Z6400 u55 55) u82 82),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1969,(R Z7639 u24 24),Z1969,Z1969⟩,Z3357,(R (R Z4877 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5250,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1073,(R (R Z6795 u24 24) u82 82),Z1073,Z1073⟩,(R Z2290 u76 76),Z3692⟩,⟨⟨(R u7 Z304 7),(R (R Z5648 u32 32) u60 60),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1390 u95 95),Z6938,(R Z1390 u95 95),(R Z1390 u95 95)⟩,(R u116 Z2643 116),(R (R Z4026 u12 12) u76 76)⟩,⟨⟨(R Z514 u12 12),Z6080,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1760,Z7266,Z1760,Z1760⟩,(R u121 Z2961 121),(R (R Z4807 u12 12) u76 76)⟩,⟨⟨(R (R (R Z783 u12 12) u32 32) u48 48),Z6472,(R (R (R Z783 u12 12) u32 32) u48 48),(R (R (R Z783 u12 12) u32 32) u48 48)⟩,(R u56 (R u40 Z2042 40) 56),Z3422,(R Z4905 u84 84)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5406 u60 60),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1129,(R Z6829 u24 24),Z1129,Z1129⟩,(R u126 Z2377 126),Z3754⟩,⟨⟨(R u71 Z330 71),(R Z5760 u63 63),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1461,(R Z7054 u82 82),Z1461,Z1461⟩,Z2719,(R Z4595 u48 48)⟩,⟨⟨Z623,Z6184,Z623,Z623⟩,⟨(R u40 Z1829 40),(R Z7370 u99 99),(R u40 Z1829 40),(R u40 Z1829 40)⟩,(R u121 Z3056 121),(R (R (R (R Z4837 u12 12) u32 32) u63 63) u76 76)⟩,⟨⟨(R u65 Z849 65),(R Z6604 u99 99),(R u65 Z849 65),(R u65 Z849 65)⟩,(R u121 Z2128 121),Z3489,Z4991⟩⟩,⟨⟨⟨Z164,(R Z5486 u60 60),Z164,Z164⟩,⟨(R u57 Z1242 57),(R Z6865 u99 99),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R (R (R Z2501 u104 104) u111 111) u128 128),Z3835⟩,⟨⟨(R u71 Z368 71),(R (R (R Z5852 u48 48) u60 60) u63 63),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z7085 u82 82),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,(R u126 Z2806 126),(R (R (R Z4752 u12 12) u76 76) u84 84)⟩,⟨⟨Z654,Z6272,Z654,Z654⟩,⟨Z1902,Z7568,Z1902,Z1902⟩,(R u126 Z3207 126),(R (R (R Z4857 u12 12) u60 60) u76 76)⟩,⟨⟨Z926,(R Z6724 u99 99),Z926,Z926⟩,Z2183,Z3563,(R Z5080 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5189 u63 63) u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1032,(R Z6757 u99 99),Z1032,Z1032⟩,(R (R Z2264 u12 12) u48 48),Z3641⟩,⟨⟨Z269,(R Z5608 u32 32),Z269,Z269⟩,⟨(R (R Z1340 u82 82) u94 94),Z6911,(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,(R (R Z2584 u52 52) u58 58),(R (R Z3992 u12 12) u76 76)⟩,⟨⟨Z476,(R Z6028 u55 55),Z476,Z476⟩,⟨Z1744,Z7173,Z1744,Z1744⟩,(R u57 Z2947 57),(R (R Z4791 u12 12) u76 76)⟩,⟨⟨(R u7 Z716 7),Z6412,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1974 u104 104),(R (R Z7734 u95 95) u99 99),(R Z1974 u104 104),(R Z1974 u104 104)⟩,Z3375,(R (R (R Z4885 u12 12) u48 48) u76 76)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5290 u60 60),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1082,(R Z6800 u82 82),Z1082,Z1082⟩,(R Z2294 u76 76),Z3712⟩,⟨⟨(R u7 Z317 7),(R Z5671 u63 63),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1396,(R Z6953 u82 82),Z1396,Z1396⟩,Z2652,(R (R (R Z4044 u12 12) u60 60) u76 76)⟩,⟨⟨Z535,Z6108,Z535,Z535⟩,⟨Z1764,Z7297,Z1764,Z1764⟩,(R u126 (R u121 Z2992 121) 126),(R (R Z4814 u12 12) u76 76)⟩,⟨⟨Z798,(R (R Z6508 u24 24) u99 99),Z798,Z798⟩,(R u57 Z2089 57),Z3428,(R (R Z4920 u63 63) u84 84)⟩⟩,⟨⟨⟨(R Z87 u82 82),Z5423,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R u71 Z1158 71),Z6840,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u126 Z2386 126),Z3775⟩,⟨⟨Z334,(R Z5778 u63 63),Z334,Z334⟩,⟨(R (R Z1496 u94 94) u95 95),Z7060,(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,Z2746,(R Z4720 u63 63)⟩,⟨⟨Z631,(R Z6206 u99 99),Z631,Z631⟩,⟨(R u116 Z1858 116),(R (R Z7437 u24 24) u99 99),(R u116 Z1858 116),(R u116 Z1858 116)⟩,(R u121 Z3060 121),(R (R (R Z4842 u12 12) u48 48) u76 76)⟩,⟨⟨(R u65 Z856 65),(R (R Z6652 u55 55) u99 99),(R u65 Z856 65),(R u65 Z856 65)⟩,Z2151,Z3498,Z5013⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z5501 u60 60),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u121 Z1268 121),Z6885,(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R u57 Z2509 57),Z3861⟩,⟨⟨(R u1 Z398 1),Z5964,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u65 Z1692 65),(R Z7091 u82 82),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u126 Z2818 126),(R (R (R Z4758 u12 12) u76 76) u84 84)⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z6300,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1922,(R Z7588 u95 95),Z1922,Z1922⟩,(R (R (R Z3260 u95 95) u111 111) u128 128),(R (R Z4862 u12 12) u76 76)⟩,⟨⟨Z943,Z6733,Z943,Z943⟩,Z2188,Z3569,(R Z5096 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5207 u63 63),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1051,Z6764,Z1051,Z1051⟩,Z2271,Z3647⟩,⟨⟨Z293,(R (R Z5616 u32 32) u63 63),Z293,Z293⟩,⟨Z1349,Z6922,Z1349,Z1349⟩,(R u116 Z2589 116),(R (R Z4008 u12 12) u76 76)⟩,⟨⟨Z486,Z6044,Z486,Z486⟩,⟨Z1752,(R Z7179 u95 95),Z1752,Z1752⟩,(R u121 Z2952 121),(R (R (R Z4797 u12 12) u60 60) u76 76)⟩,⟨⟨(R u7 Z723 7),(R Z6424 u99 99),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u40 (R u7 Z1981 7) 40),(R Z7765 u55 55),(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,Z3384,(R (R (R Z4892 u12 12) u60 60) u76 76)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5321,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1106,(R Z6807 u24 24),Z1106,Z1106⟩,(R (R Z2320 u46 46) u61 61),Z3727⟩,⟨⟨(R u71 Z321 71),(R Z5697 u63 63),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1421,Z6976,Z1421,Z1421⟩,(R u116 Z2695 116),(R (R Z4164 u48 48) u84 84)⟩,⟨⟨(R Z543 u76 76),Z6120,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1791,Z7303,Z1791,Z1791⟩,(R u57 Z3032 57),(R (R (R Z4825 u12 12) u63 63) u76 76)⟩,⟨⟨(R Z805 u76 76),(R Z6536 u95 95),(R Z805 u76 76),(R Z805 u76 76)⟩,(R u121 Z2112 121),Z3446,Z4937⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5433 u32 32),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1171 71),(R Z6845 u111 111),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u126 Z2393 126),Z3783⟩,⟨⟨(R u7 Z339 7),(R Z5796 u48 48),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1574 u32 32),Z7069,(R Z1574 u32 32),(R Z1574 u32 32)⟩,Z2758,(R (R Z4742 u12 12) u76 76)⟩,⟨⟨Z644,(R Z6232 u55 55),Z644,Z644⟩,⟨(R (R Z1866 u99 99) u104 104),(R Z7491 u82 82),(R (R Z1866 u99 99) u104 104),(R (R Z1866 u99 99) u104 104)⟩,(R u126 (R u121 Z3151 121) 126),(R (R (R Z4847 u12 12) u60 60) u76 76)⟩,⟨⟨Z877,(R Z6700 u55 55),Z877,Z877⟩,(R (R Z2162 u46 46) u58 58),Z3505,Z5042⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z5534,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u121 Z1276 121),Z6889,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u121 Z2538 121),Z3881⟩,⟨⟨(R u65 Z422 65),Z5980,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1706 u99 99),(R Z7098 u95 95),(R Z1706 u99 99),(R Z1706 u99 99)⟩,Z2864,(R (R (R (R Z4767 u12 12) u63 63) u76 76) u84 84)⟩,⟨⟨Z689,(R Z6322 u99 99),Z689,Z689⟩,⟨(R u40 Z1928 40),Z7593,(R u40 Z1928 40),(R u40 Z1928 40)⟩,Z3319,(R (R (R Z4867 u12 12) u63 63) u76 76)⟩,⟨⟨(R Z968 u84 84),(R Z6737 u24 24),(R Z968 u84 84),(R Z968 u84 84)⟩,Z2198,Z3589,(R Z5127 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20838 ok20838)
