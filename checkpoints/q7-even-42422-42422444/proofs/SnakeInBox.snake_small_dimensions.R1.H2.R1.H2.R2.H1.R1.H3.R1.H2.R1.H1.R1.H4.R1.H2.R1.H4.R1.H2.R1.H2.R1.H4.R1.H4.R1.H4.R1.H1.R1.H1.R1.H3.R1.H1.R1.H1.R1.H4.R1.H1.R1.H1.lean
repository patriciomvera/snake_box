import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s34280 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473761) (lf 101165808025632) (lf 57349)) (node (lf 8043618172539877081226) (lf 8486457120597125791768) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 7084410014100092207262) (lf 112162668986444) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 1576312652513787934) (lf 14497022040) (lf 1576312652513787934) (lf 1576312652513787934))) (node (node (lf 1138699) (lf 810742494416699403) (lf 972874283515314224) (lf 1138699)) (node (lf 8265006124671490523280) (lf 1053952274437046300) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 57730333745223) (lf 123158187999296) (lf 57730333745223) (lf 57730333745223)) (node (lf 62129454243913) (lf 792708308187611144) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 10805715081) (lf 128656283328584) (lf 1071978764487688286) (lf 10805715081)) (node (lf 11812577450) (lf 112161729380396) (lf 11812577450) (lf 11812577450)) (node (lf 5302214727) (lf 9150666036628746534988) (lf 5302214727) (lf 5302214727)) (node (lf 16712130745) (lf 101164465848332) (lf 16712130745) (lf 16712130745))) (node (node (lf 84023517546408279848181766) (lf 16644104312) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12349513906) (lf 8855392017465150701620) (lf 12349513906) (lf 12349513906)) (node (lf 119311307530389) (lf 8855473106447699329120) (lf 119311307530389) (lf 119311307530389)) (node (lf 3227943) (lf 747680006079299606) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1204359) (lf 3375481) (lf 93465468026916) (lf 1204359)) (node (lf 86321998758028) (lf 1053965468308340760) (lf 86321998758028) (lf 86321998758028)) (node (lf 12953575585) (lf 1523798) (lf 12953575585) (lf 12953575585)) (node (lf 1585320401457315872) (lf 7453115184498247565320) (lf 1585320401457315872) (lf 1585320401457315872))) (node (node (lf 86321394720901) (lf 11543085067) (lf 108864000032838) (lf 86321394720901)) (node (lf 1368103) (lf 10469687324) (lf 1368103) (lf 1368103)) (node (lf 99135754527527676485861384) (lf 954873078876897352) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 62129856897103) (lf 972852292208853000) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 12013723795) (lf 128657088634964) (lf 12013723795) (lf 12013723795)) (node (lf 12819243183) (lf 1053965469650518060) (lf 12819243183) (lf 12819243183)) (node (lf 8781650092566125297862) (lf 123159530176596) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 3260675) (lf 7305586274501646270484) (lf 3260675) (lf 3260675))) (node (node (lf 18143619751945) (lf 7822194189957278826520) (lf 18143619751945) (lf 18143619751945)) (node (lf 135801968320663) (lf 12080414772) (lf 135801968320663) (lf 135801968320663)) (node (lf 48934106603593) (lf 131956831289446) (lf 48934106603593) (lf 48934106603593)) (node (lf 3424565) (lf 1071957876451164182) (lf 3424565) (lf 3424565)))) (node (node (node (lf 2483134469) (lf 126452897726475) (lf 891803990382641190) (lf 2483134469)) (node (lf 14966595743) (lf 6641602571436743295004) (lf 14966595743) (lf 14966595743)) (node (lf 55530505183301) (lf 1917114) (lf 55530505183301) (lf 55530505183301)) (node (lf 15504007363) (lf 675614715459846152) (lf 15504007363) (lf 15504007363))) (node (node (lf 647199) (lf 918834388602028086) (lf 8191327250706466537534) (lf 647199)) (node (lf 12416589961) (lf 8855473069064303984668) (lf 12416589961) (lf 12416589961)) (node (lf 129206509478091) (lf 128656283041864) (lf 129206509478091) (lf 129206509478091)) (node (lf 1080995317645164718) (lf 1071931485487693832) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 83417800140907063963435012) (lf 14630551563) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11216124835161333678096) (lf 8264961099116549947444) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 123709085573325) (lf 131956025983062) (lf 123709085573325) (lf 123709085573325)) (node (lf 3195149) (lf 891813891221798932) (lf 3195149) (lf 3195149))) (node (node (lf 119309428007063) (lf 98966247473176) (lf 119309428007063) (lf 119309428007063)) (node (lf 12953526453) (lf 105565330604086) (lf 12953526453) (lf 12953526453)) (node (lf 53332287234073) (lf 9395535884) (lf 53332287234073) (lf 53332287234073)) (node (lf 3547567) (lf 7305658335394219212826) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1368199) (lf 10201686040) (lf 101166479114282) (lf 1368199)) (node (lf 87045020344130017658339344) (lf 810733701544968220) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 127007083520195) (lf 9150539929242110165056) (lf 127007083520195) (lf 127007083520195)) (node (lf 131407143526599) (lf 101164196855816) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1695919) (lf 14631256203) (lf 909835983359918150) (lf 1695919)) (node (lf 129205167022243) (lf 7527136367765052981292) (lf 129205167022243) (lf 129205167022243)) (node (lf 42336231399437) (lf 9150539935839179931724) (lf 42336231399437) (lf 42336231399437)) (node (lf 2023635) (lf 7453205258689818394636) (lf 2023635) (lf 2023635))) (node (node (lf 117108525670533) (lf 131948912345099) (lf 117108525670533) (lf 117108525670533)) (node (lf 12282405043) (lf 8855301945472603127860) (lf 12282405043) (lf 12282405043)) (node (lf 8855446076609906966672) (lf 16643981398) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 3424537) (lf 999880488116797460) (lf 3424537) (lf 3424537))) (node (node (lf 10404098780955983101962) (lf 864774698050256920) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 104466155389082) (lf 15704965174) (lf 104466155389082) (lf 104466155389082)) (node (lf 1117012018828214424) (lf 91270202834976) (lf 1117012018828214424) (lf 1117012018828214424)) (node (lf 3260753) (lf 972865486348124192) (lf 3260753) (lf 3260753))))) (node (node (node (node (lf 548869) (lf 3457381) (lf 972865486348386336) (lf 548869)) (node (lf 18143888187405) (lf 116558433779736) (lf 18143888187405) (lf 18143888187405)) (node (lf 864796144030826654) (lf 1080976073238118476) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 123160269373646) (lf 13959299140) (lf 123160269373646) (lf 123160269373646))) (node (node (lf 614411) (lf 954857684640038919) (lf 972881985465417790) (lf 614411)) (node (lf 11476983971) (lf 1053954473460334620) (lf 11476983971) (lf 11476983971)) (node (lf 57729796874309) (lf 126456722931776) (lf 57729796874309) (lf 57729796874309)) (node (lf 66527500738633) (lf 909828288926007304) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 14027071633) (lf 13422911560) (lf 14027071633) (lf 14027071633)) (node (lf 11812577420) (lf 1053958872580653100) (lf 11812577420) (lf 11812577420)) (node (lf 7449731143) (lf 116554944135252) (lf 7449731143) (lf 7449731143)) (node (lf 2040049) (lf 7674737324360576057356) (lf 2040049) (lf 2040049))) (node (node (lf 6715326495144419672198) (lf 837755302798655512) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1499191) (lf 98962758090804) (lf 1499191) (lf 1499191)) (node (lf 14295908500) (lf 136354475212896) (lf 14295908500) (lf 14295908500)) (node (lf 3195179) (lf 747680008495218710) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1335435) (lf 3473785) (lf 114361557975076) (lf 1335435)) (node (lf 2214846487) (lf 1035911484024848408) (lf 2214846487) (lf 2214846487)) (node (lf 4765294659) (lf 136354073100408) (lf 4765294659) (lf 4765294659)) (node (lf 123710025179345) (lf 828743704423596040) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 112710479126669) (lf 954862082686615563) (lf 972891881070067792) (lf 112710479126669)) (node (lf 10847144912192639614982) (lf 1008892085149630492) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 119311039013001) (lf 116561655005256) (lf 119311039013001) (lf 119311039013001)) (node (lf 1648378493358686254) (lf 7674737322161552801800) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 7748434236364146507923) (lf 1117009264881107028) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16040452267) (lf 128654403993644) (lf 16040452267) (lf 16040452267)) (node (lf 53331750395977) (lf 14227898452) (lf 53331750395977) (lf 53331750395977)) (node (lf 3350935) (lf 6125039689778361270292) (lf 3350935) (lf 3350935))) (node (node (lf 10330573015638421454868) (lf 1053936881005592600) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 9076626847213796245654) (lf 15704948788) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 66526963769431) (lf 16644915320) (lf 66526963769431) (lf 66526963769431)) (node (lf 3359031) (lf 909809593067536406) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4630814725) (lf 819738704125280280) (lf 8191246172719034187814) (lf 4630814725)) (node (lf 12819095703) (lf 981879287236100124) (lf 12819095703) (lf 12819095703)) (node (lf 55531042021381) (lf 900825484362317888) (lf 55531042021381) (lf 55531042021381)) (node (lf 1053968771877191842) (lf 8191029983444245594120) (lf 1053968771877191842) (lf 1053968771877191842))) (node (node (lf 1187975) (lf 1008906381149601846) (lf 999907975236206660) (lf 1187975)) (node (lf 12349390984) (lf 131951865233436) (lf 12349390984) (lf 12349390984)) (node (lf 120410416439491) (lf 8855473093253559795784) (lf 120410416439491) (lf 120410416439491)) (node (lf 62129856913457) (lf 828744804203675660) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 99516071190675) (lf 1785991) (lf 99516071190675) (lf 99516071190675)) (node (lf 12953460911) (lf 864793395116638260) (lf 12953460911) (lf 12953460911)) (node (lf 123709085556937) (lf 1080987063388209238) (lf 123709085556937) (lf 123709085556937)) (node (lf 3244303) (lf 1071957876316946452) (lf 3244303) (lf 3244303))) (node (node (lf 101715094446217) (lf 9150404799263056248856) (lf 101715094446217) (lf 101715094446217)) (node (lf 16711622837) (lf 954863183272247350) (lf 16711622837) (lf 16711622837)) (node (lf 136904298930389) (lf 122055186694156) (lf 136904298930389) (lf 136904298930389)) (node (lf 3227975) (lf 101165405077530) (lf 3227975) (lf 3227975)))) (node (node (node (lf 79791760533807327459983364) (lf 102265051471900) (lf 101166881472560) (lf 79791760533807327459983364)) (node (lf 106113677910173) (lf 819740900799725596) (lf 106113677910173) (lf 106113677910173)) (node (lf 8486430125394151096454) (lf 128655746056256) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 135805726941351) (lf 828753600028393480) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 3288473613) (lf 1523719) (lf 8191327255104513048646) (lf 3288473613)) (node (lf 8633913990596238000266) (lf 8265006130714777223212) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1495239061920055308) (lf 13690912844) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 1728691) (lf 7305658327697637818380) (lf 1728691) (lf 1728691))) (node (node (lf 7822122132367603810436) (lf 819211) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12550856883) (lf 9150485879449511854132) (lf 12550856883) (lf 12550856883)) (node (lf 14295916739) (lf 15705260132) (lf 14295916739) (lf 14295916739)) (node (lf 3195163) (lf 6125039690877872898070) (lf 3195163) (lf 3195163))) (node (node (lf 102815008792731) (lf 105563317338136) (lf 102815008792731) (lf 102815008792731)) (node (lf 35738356211743) (lf 918839889582719040) (lf 35738356211743) (lf 35738356211743)) (node (lf 122610245066907) (lf 114359947362336) (lf 122610245066907) (lf 122610245066907)) (node (lf 3391829) (lf 8191102054232423186464) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 548899) (lf 3244399) (lf 891800694129475616) (lf 548899)) (node (lf 1279039888305586188) (lf 1080947480969527320) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 175926223028272) (lf 1008922877246570580) (lf 175926223028272) (lf 175926223028272)) (node (lf 123160269275294) (lf 118760812511306) (lf 123160269275294) (lf 123160269275294))) (node (node (lf 1663115) (lf 94564711235595) (lf 114361557975108) (lf 1663115)) (node (lf 15235113123) (lf 1053958871506911260) (lf 15235113123) (lf 15235113123)) (node (lf 57729259970569) (lf 136352327729216) (lf 57729259970569) (lf 57729259970569)) (node (lf 131407411765419) (lf 101164197412872) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1543675923) (lf 13690830855) (lf 1543675923) (lf 1543675923)) (node (lf 7449485359) (lf 1008900880974135340) (lf 7449485359) (lf 7449485359)) (node (lf 14966989007) (lf 14227783764) (lf 14966989007) (lf 14966989007)) (node (lf 1974465) (lf 7674755338759085572108) (lf 1974465) (lf 1974465))) (node (node (lf 819742003734659206) (lf 8486204919017992585240) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 170428463505430) (lf 1008926175378800692) (lf 170428463505430) (lf 170428463505430)) (node (lf 48934106488855) (lf 131957099724900) (lf 48934106488855) (lf 48934106488855)) (node (lf 3440941) (lf 7969786155846221561878) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1597603) (lf 3219847) (lf 130854232637476) (lf 1597603)) (node (lf 4228112411) (lf 10201366552) (lf 4228112411) (lf 4228112411)) (node (lf 15235342531) (lf 15033909344) (lf 15235342531) (lf 15235342531)) (node (lf 123710025113761) (lf 7969660047360073564168) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 112711552835717) (lf 12080021511) (lf 999917876880851032) (lf 112711552835717)) (node (lf 15503515811) (lf 9150593952646429409308) (lf 15503515811) (lf 15503515811)) (node (lf 118760746303624) (lf 1080973869248593992) (lf 118760746303624) (lf 118760746303624)) (node (lf 132507192058063) (lf 909801898499457032) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 29139004465171) (lf 14630838358) (lf 29139004465171) (lf 29139004465171)) (node (lf 1450033) (lf 126455380754476) (lf 1450033) (lf 1450033)) (node (lf 62127843418129) (lf 126458065109076) (lf 62127843418129) (lf 62127843418129)) (node (lf 3547567) (lf 7969714097152671875092) (lf 3547567) (lf 3547567))) (node (node (lf 88520954929301) (lf 7084360455804573614104) (lf 88520954929301) (lf 88520954929301)) (node (lf 12416639157) (lf 918836590779400246) (lf 12416639157) (lf 12416639157)) (node (lf 66526426882073) (lf 12349145096) (lf 66526426882073) (lf 66526426882073)) (node (lf 3277119) (lf 8191246163922941165590) (lf 3277119) (lf 3277119)))) (node (node (node (lf 81373256810629) (lf 83571944112152) (lf 972868785957175334) (lf 81373256810629)) (node (lf 1318945) (lf 94568469331996) (lf 1318945) (lf 1318945)) (node (lf 47834058006599) (lf 981896881838325824) (lf 47834058006599) (lf 47834058006599)) (node (lf 1603338648727093284) (lf 6125039683181291503624) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 1302667) (lf 12214919222) (lf 111057654333508) (lf 1302667)) (node (lf 10994466657705893576714) (lf 981883686356418604) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 8043708269824413548682) (lf 1117021363871088712) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1657386792662138928) (lf 7674521151578461880332) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 117110136283283) (lf 1035951068658057312) (lf 117110136283283) (lf 117110136283283)) (node (lf 16174686381) (lf 1008908583192756276) (lf 16174686381) (lf 16174686381)) (node (lf 123709085556881) (lf 15704293462) (lf 123709085556881) (lf 123709085556881)) (node (lf 3195157) (lf 7969885233938512265236) (lf 3195157) (lf 3195157))) (node (node (lf 119307817394313) (lf 1008908581313708056) (lf 119307817394313) (lf 119307817394313)) (node (lf 16711622809) (lf 116560447045686) (lf 16711622809) (lf 16711622809)) (node (lf 136903762026649) (lf 12349243412) (lf 136903762026649) (lf 136903762026649)) (node (lf 3490121) (lf 891797393312874522) (lf 3490121) (lf 3490121)))) (node (node (node (lf 9731907717) (lf 85770967482396) (lf 999900284157935664) (lf 9731907717)) (node (lf 123705863938201) (lf 128655343976476) (lf 123705863938201) (lf 123705863938201)) (node (lf 1646665) (lf 119859653148736) (lf 1646665) (lf 1646665)) (node (lf 1108016365720846502) (lf 7674593206973476683784) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 5435957257) (lf 900825487650652224) (lf 8781650087062056714310) (lf 5435957257)) (node (lf 26941055131661) (lf 7822320301741961707564) (lf 26941055131661) (lf 26941055131661)) (node (lf 114362968260748) (lf 123158993305676) (lf 114362968260748) (lf 114362968260748)) (node (lf 16577781943) (lf 7969759128750899150860) (lf 16577781943) (lf 16577781943))) (node (node (lf 7822230220957885309060) (lf 15435874315) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12550824083) (lf 981896881033019444) (lf 12550824083) (lf 12550824083)) (node (lf 981901281160872082) (lf 15436824678) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3440925) (lf 8191075027137100775446) (lf 3440925) (lf 3440925))) (node (node (lf 120409073885339) (lf 1053952274168610840) (lf 120409073885339) (lf 120409073885339)) (node (lf 1432179319744348190) (lf 1008911882130292800) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 122060489244826) (lf 1507364) (lf 122060489244826) (lf 122060489244826)) (node (lf 3359063) (lf 7969786161343779700768) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1204357) (lf 3441009) (lf 8781623044573571514400) (lf 1204357)) (node (lf 88521223348365) (lf 1080983767537811480) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115691389089) (lf 14228602964) (lf 106115691389089) (lf 106115691389089)) (node (lf 53332690018337) (lf 14496366680) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 80999653353768227677749252) (lf 1116987274648551468) (lf 130854232637508) (lf 80999653353768227677749252)) (node (lf 55528894341157) (lf 85768618557468) (lf 55528894341157) (lf 55528894341157)) (node (lf 57730333745161) (lf 9150503904843137646664) (lf 57730333745161) (lf 57730333745161)) (node (lf 130857655943338) (lf 855758702970912776) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 10403094675) (lf 1008922873824018516) (lf 10403094675) (lf 10403094675)) (node (lf 7449468967) (lf 1008926174841929772) (lf 7449468967) (lf 7449468967)) (node (lf 16040714443) (lf 8486511196778003169364) (lf 16040714443) (lf 16040714443)) (node (lf 3187075) (lf 972854492306014220) (lf 3187075) (lf 3187075))) (node (node (lf 48929945346069) (lf 85772107743256) (lf 48929945346069) (lf 48929945346069)) (node (lf 105015642841255) (lf 8855446060660679245876) (lf 105015642841255) (lf 105015642841255)) (node (lf 1540279456911376406) (lf 16107044964) (lf 1540279456911376406) (lf 1540279456911376406)) (node (lf 3211569) (lf 936849887629803542) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1409359877) (lf 85770966892555) (lf 936849888703545382) (lf 1409359877)) (node (lf 6375858207) (lf 15704719384) (lf 6375858207) (lf 6375858207)) (node (lf 55530236715075) (lf 128658297012326) (lf 55530236715075) (lf 55530236715075)) (node (lf 15101272225) (lf 6124994647185017716744) (lf 15101272225) (lf 15101272225))) (node (node (lf 7527046280383705464964) (lf 102266795638791) (lf 1071978769453793374) (lf 7527046280383705464964)) (node (lf 8486322024707295297670) (lf 1080949679992897564) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12175202411205714526218) (lf 1053965471529566280) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 1080995317913796814) (lf 8191327221019652587528) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 29138736029701) (lf 126452897726550) (lf 29138736029701) (lf 29138736029701)) (node (lf 62126769446957) (lf 131952938975276) (lf 62126769446957) (lf 62126769446957)) (node (lf 101553901283135817486237712) (lf 131955623329876) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3260681) (lf 7305658332095684329492) (lf 3260681) (lf 3260681))) (node (node (lf 88520954929289) (lf 8264952076524132401176) (lf 88520954929289) (lf 88520954929289)) (node (lf 136902151184567) (lf 981890284097372214) (lf 136902151184567) (lf 136902151184567)) (node (lf 66526426865737) (lf 9127657480) (lf 66526426865737) (lf 66526426865737)) (node (lf 3440961) (lf 936831192845123606) (lf 3440961) (lf 3440961)))) (node (node (node (lf 319495) (lf 1080947482513244184) (lf 7305703380186586021930) (lf 319495)) (node (lf 53330676293661) (lf 7527082315773431414812) (lf 53330676293661) (lf 53330676293661)) (node (lf 98530627489893313900199942) (lf 8265096213702441074752) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 61029942616103) (lf 7453205256490795139080) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1433735) (lf 12483354710) (lf 999917870841004100) (lf 1433735)) (node (lf 129204227498147) (lf 100067101294636) (lf 129204227498147) (lf 129204227498147)) (node (lf 8634058124478159274122) (lf 136352864600136) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 132507191877809) (lf 7305604284502109274124) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 99516071190661) (lf 15033171979) (lf 99516071190661) (lf 99516071190661)) (node (lf 12953460881) (lf 7822284277342989189172) (lf 12953460881) (lf 12953460881)) (node (lf 132505178546321) (lf 15435874390) (lf 132505178546321) (lf 132505178546321)) (node (lf 3227927) (lf 8191291198819703324692) (lf 3227927) (lf 3227927))) (node (node (lf 7969822186296669536392) (lf 7822284261949826400280) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 105015911211163) (lf 123157516910646) (lf 105015911211163) (lf 105015911211163)) (node (lf 136903761928345) (lf 12349259798) (lf 136903761928345) (lf 136903761928345)) (node (lf 3391821) (lf 936833391868379162) (lf 3391821) (lf 3391821)))) (node (node (node (lf 110511187435657) (lf 1080949681536499740) (lf 96764003123248) (lf 110511187435657)) (node (lf 8264866511433774596240) (lf 1053947876390469660) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 40136939708425) (lf 1008911876358930496) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129454243941) (lf 828759097586614280) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 9731940489) (lf 12885426187) (lf 8781623070961850581072) (lf 9731940489)) (node (lf 1351106279510458380) (lf 109962706092076) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 5436465227) (lf 13691027532) (lf 5436465227) (lf 5436465227)) (node (lf 25233924200) (lf 792710507210866700) (lf 25233924200) (lf 25233924200))) (node (node (lf 47832447000599) (lf 1917067) (lf 47832447000599) (lf 47832447000599)) (node (lf 20669964308) (lf 954862082821095476) (lf 20669964308) (lf 20669964308)) (node (lf 186922882998292) (lf 16644784248) (lf 186922882998292) (lf 186922882998292)) (node (lf 3277089) (lf 101165136379926) (lf 3277089) (lf 3277089))) (node (node (lf 6862900449933387776138) (lf 112160387203096) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 106115691372719) (lf 109963645730888) (lf 106115691372719) (lf 106115691372719)) (node (lf 1826911) (lf 11812012080) (lf 1826911) (lf 1826911)) (node (lf 3277151) (lf 891813892027105312) (lf 3277151) (lf 3277151)))))) (node (node (node (node (node (lf 90117) (lf 3490145) (lf 1071957877122252832) (lf 90117)) (node (lf 1286173) (lf 1053958871238475800) (lf 1286173) (lf 1286173)) (node (lf 864796144299327662) (lf 112162669101132) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 1576312102153994270) (lf 1507432) (lf 1576312102153994270) (lf 1576312102153994270))) (node (node (lf 106507) (lf 819749699241558060) (lf 8781623053369664536624) (lf 106507)) (node (lf 2617548835) (lf 8855337961075482624028) (lf 2617548835) (lf 2617548835)) (node (lf 48933166964745) (lf 128655746170944) (lf 48933166964745) (lf 48933166964745)) (node (lf 66527500755017) (lf 855785093397463048) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 11879456905) (lf 1117002667811340360) (lf 11879456905) (lf 11879456905)) (node (lf 96768634470540) (lf 954857684774584364) (lf 96768634470540) (lf 96768634470540)) (node (lf 6375989323) (lf 131955086458956) (lf 6375989323) (lf 6375989323)) (node (lf 136905775325369) (lf 891789696731480076) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 84023517546408279781031942) (lf 16643981323) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 101167217918100) (lf 9150539922645040398388) (lf 101167217918100) (lf 101167217918100)) (node (lf 14497259730) (lf 126458870415456) (lf 14497259730) (lf 14497259730)) (node (lf 3260711) (lf 7305658333195195957270) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1335431) (lf 3408249) (lf 101166881308708) (lf 1335431)) (node (lf 87971467526284) (lf 8855446045267516456984) (lf 87971467526284) (lf 87971467526284)) (node (lf 12953526449) (lf 123159933567072) (lf 12953526449) (lf 12953526449)) (node (lf 1585320401457250336) (lf 630578721601978376) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 95117487743109) (lf 819754097288069172) (lf 1071965575314260038) (lf 95117487743109)) (node (lf 30239724199971) (lf 128657491460124) (lf 30239724199971) (lf 30239724199971)) (node (lf 119311039013063) (lf 1053958874459701320) (lf 119311039013063) (lf 119311039013063)) (node (lf 62129856897071) (lf 999873890375729160) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 14161207443) (lf 128657088217099) (lf 14161207443) (lf 14161207443)) (node (lf 16040468655) (lf 8855446056262632734764) (lf 16040468655) (lf 16040468655)) (node (lf 1712209) (lf 1035944469373681748) (lf 1712209) (lf 1712209)) (node (lf 3293443) (lf 7969669061156398088212) (lf 3293443) (lf 3293443))) (node (node (lf 48930482233365) (lf 774702704563159064) (lf 48930482233365) (lf 48930482233365)) (node (lf 7010591510958326464662) (lf 8855473082258443518004) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 66526426882133) (lf 136354877866086) (lf 66526426882133) (lf 66526426882133)) (node (lf 3473717) (lf 7305766419586253045782) (lf 3473717) (lf 3473717)))) (node (node (node (lf 4630618117) (lf 1105931) (lf 91266444984358) (lf 4630618117)) (node (lf 10671579287) (lf 7084324429206577840156) (lf 10671579287) (lf 10671579287)) (node (lf 55531042054213) (lf 16107651184) (lf 55531042054213) (lf 55531042054213)) (node (lf 15504007331) (lf 7305586267904576503816) (lf 15504007331) (lf 15504007331))) (node (node (lf 647215) (lf 954863185621057590) (lf 909835981346619460) (lf 647215)) (node (lf 101166882275464) (lf 126454307012636) (lf 101166882275464) (lf 101166882275464)) (node (lf 120410282221763) (lf 1080973869248708680) (lf 120410282221763) (lf 120410282221763)) (node (lf 1076488969238724782) (lf 675616912335618060) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 83418980732527781374738436) (lf 126458468032614) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11879702701) (lf 819754094939258932) (lf 11879702701) (lf 11879702701)) (node (lf 132505178595533) (lf 1785942) (lf 132505178595533) (lf 132505178595533)) (node (lf 3244301) (lf 936849887495585812) (lf 3244301) (lf 3244301))) (node (node (lf 88520954912905) (lf 837769596450029592) (lf 88520954912905) (lf 88520954912905)) (node (lf 106115288703129) (lf 109963377180726) (lf 106115288703129) (lf 106115288703129)) (node (lf 66526963769369) (lf 12349177868) (lf 66526963769369) (lf 66526963769369)) (node (lf 3195205) (lf 8191102050933888303130) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1630343) (lf 774704900767711243) (lf 7674737340853250474026) (lf 1630343)) (node (lf 87046200935750735069642768) (lf 8855247889082935050268) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 127007486189767) (lf 116561118134336) (lf 127007486189767) (lf 127007486189767)) (node (lf 131407143526567) (lf 74771354386440) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 7600842271574581133446) (lf 12483067915) (lf 7969930297422576746566) (lf 7600842271574581133446)) (node (lf 6862972516324592599178) (lf 7822284272944942678060) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 44535388872717) (lf 116561923440716) (lf 44535388872717) (lf 44535388872717)) (node (lf 2023603) (lf 7969714092754625363980) (lf 2023603) (lf 2023603))) (node (node (lf 117110136348821) (lf 136348502524004) (lf 117110136348821) (lf 117110136348821)) (node (lf 12550840499) (lf 105565196386356) (lf 12550840499) (lf 12550840499)) (node (lf 8855446076609906933904) (lf 128657894621280) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 3490073) (lf 6125012669280108625942) (lf 3490073) (lf 3490073))) (node (node (lf 10404098780955983101962) (lf 1053947876122034200) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 102816283967642) (lf 9150666024534118629430) (lf 102816283967642) (lf 102816283967642)) (node (lf 1117015867454455960) (lf 96767761055776) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 3293521) (lf 828753601639006240) (lf 3293521) (lf 3293521))))) (node (node (node (node (lf 286731) (lf 3506533) (lf 999887084515262496) (lf 286731)) (node (lf 1279039888305635348) (lf 1008889885857857560) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 860289795624386718) (lf 1117004870257147980) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1008928926708908190) (lf 14496235588) (lf 1008928926708908190) (lf 1008928926708908190))) (node (node (lf 1155211) (lf 954857684640038923) (lf 104465953521726) (lf 1155211)) (node (lf 12013854883) (lf 112160655638556) (lf 12013854883) (lf 12013854883)) (node (lf 44535120437257) (lf 1117021363334217792) (lf 44535120437257) (lf 44535120437257)) (node (lf 66528037642313) (lf 936849886690279432) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 14027202705) (lf 954875276826345483) (lf 14027202705) (lf 14027202705)) (node (lf 3288719403) (lf 8855392013067104190508) (lf 3288719403) (lf 3288719403)) (node (lf 7449862223) (lf 128657088233556) (lf 7449862223) (lf 7449862223)) (node (lf 2040033) (lf 7969885229540465754124) (lf 2040033) (lf 2040033))) (node (node (lf 711652314142883974) (lf 7822122132363240767512) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 34638307581975) (lf 1080962874132316212) (lf 34638307581975) (lf 34638307581975)) (node (lf 14497259668) (lf 1080990361923141732) (lf 14497259668) (lf 14497259668)) (node (lf 3244331) (lf 828755799991205910) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1597579) (lf 3506553) (lf 118759604551716) (lf 1597579)) (node (lf 4228128799) (lf 128653061816344) (lf 4228128799) (lf 4228128799)) (node (lf 5033746499) (lf 1786042) (lf 5033746499) (lf 5033746499)) (node (lf 15101321433) (lf 666607516205088776) (lf 15101321433) (lf 15101321433))) (node (node (lf 112711552868493) (lf 98965106901044) (lf 999913478834339920) (lf 112711552868493)) (node (lf 10847144912193109417990) (lf 8486511165991677591580) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 118761216090310) (lf 1008916274136924232) (lf 118761216090310) (lf 118761216090310)) (node (lf 132507192090855) (lf 7969885227341442498568) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1220629) (lf 14227767303) (lf 1220629) (lf 1220629)) (node (lf 12819226791) (lf 11543543852) (lf 12819226791) (lf 12819226791)) (node (lf 62127843418185) (lf 1053968770869805140) (lf 62127843418185) (lf 62127843418185)) (node (lf 3449251) (lf 828750302298767380) (lf 3449251) (lf 3449251))) (node (node (lf 10330573011789929414664) (lf 9150359763266782461976) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 9076653869361651826838) (lf 9150666023434607001652) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332287348761) (lf 136355548954736) (lf 53332287348761) (lf 53332287348761)) (node (lf 3424567) (lf 936831191234412566) (lf 3424567) (lf 3424567)))) (node (node (node (lf 9463472261) (lf 102264783036440) (lf 891803992664358950) (lf 9463472261)) (node (lf 14966579351) (lf 8264916049926136627228) (lf 14966579351) (lf 14966579351)) (node (lf 97926090784102505085681668) (lf 1053952276852965440) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 57731139018789) (lf 675614717875765256) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1302673) (lf 1035927978913873974) (lf 108858631045188) (lf 1302673)) (node (lf 101166882275464) (lf 136349911810076) (lf 101166882275464) (lf 101166882275464)) (node (lf 129206509461699) (lf 9150620998433449492552) (lf 129206509461699) (lf 129206509461699)) (node (lf 62129856716849) (lf 675616914483101708) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 117108257235091) (lf 1785867) (lf 117108257235091) (lf 117108257235091)) (node (lf 16174686383) (lf 918836590645182516) (lf 16174686383) (lf 16174686383)) (node (lf 132505178579145) (lf 1117015860944044118) (lf 132505178579145) (lf 132505178579145)) (node (lf 3260687) (lf 891794094777991188) (lf 3260687) (lf 3260687))) (node (node (lf 119307280490633) (lf 918836588766134296) (lf 119307280490633) (lf 119307280490633)) (node (lf 136901614280857) (lf 1053958873251741750) (lf 136901614280857) (lf 136901614280857)) (node (lf 123709622493337) (lf 9396092940) (lf 123709622493337) (lf 123709622493337)) (node (lf 3293511) (lf 972878684917268506) (lf 3293511) (lf 3293511)))) (node (node (node (lf 9740205138888510980100) (lf 102265050595339) (lf 891813893100847152) (lf 9740205138888510980100)) (node (lf 123705863954589) (lf 918836589034569756) (lf 123705863954589) (lf 123705863954589)) (node (lf 1035937878814244998) (lf 1116998268757917760) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 131407143297191) (lf 747672309497905160) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 5435957261) (lf 1523847) (lf 972886378143219782) (lf 5435957261)) (node (lf 8633913991695749628042) (lf 864785693166534700) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 114912724082829) (lf 128657491853388) (lf 114912724082829) (lf 114912724082829)) (node (lf 135255098540210) (lf 8191102043237306908684) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 7822230220957885309074) (lf 1138788) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12282388643) (lf 109963242962996) (lf 12282388643) (lf 12282388643)) (node (lf 14295916691) (lf 131956025983076) (lf 14295916691) (lf 14295916691)) (node (lf 3277083) (lf 828750302432985110) (lf 3277083) (lf 3277083))) (node (node (lf 120407194837147) (lf 7822320290746845429784) (lf 120407194837147) (lf 120407194837147)) (node (lf 11732417495893667069982) (lf 954868686601748544) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 122610245001371) (lf 118757993938976) (lf 122610245001371) (lf 122610245001371)) (node (lf 3424597) (lf 747685506053357600) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3285391) (lf 8781587015776552484896) (lf 77978150488493595035746308)) (node (lf 88521223397525) (lf 1116976278525362200) (lf 88521223397525) (lf 88521223397525)) (node (lf 175926223028256) (lf 116560715612244) (lf 175926223028256) (lf 175926223028256)) (node (lf 122610177917086) (lf 118761215164496) (lf 122610177917086) (lf 122610177917086))) (node (node (lf 1155085) (lf 128654403534855) (lf 118759604551748) (lf 1155085)) (node (lf 1017911383730471075) (lf 8855392004271011168284) (lf 1017911383730471075) (lf 1017911383730471075)) (node (lf 57730333810761) (lf 7822338331533634011208) (lf 57730333810761) (lf 57730333810761)) (node (lf 129207851638955) (lf 1071957875511640072) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1812111379) (lf 13690830859) (lf 1812111379) (lf 1812111379)) (node (lf 3154468903) (lf 94564711579692) (lf 3154468903) (lf 3154468903)) (node (lf 16040730831) (lf 128657491918932) (lf 16040730831) (lf 16040730831)) (node (lf 1843393) (lf 8191264172823892541452) (lf 1843393) (lf 1843393))) (node (node (lf 1253401) (lf 1053928084912439320) (lf 1253401) (lf 1253401)) (node (lf 170427993604118) (lf 128657491656756) (lf 170427993604118) (lf 170427993604118)) (node (lf 52232641372183) (lf 136355146301540) (lf 52232641372183) (lf 52232641372183)) (node (lf 3457325) (lf 855785094336987158) (lf 3457325) (lf 3457325)))) (node (node (node (lf 7158066364012550996100) (lf 3416479) (lf 936857579513495588) (lf 7158066364012550996100)) (node (lf 6375596059) (lf 1053968766843273240) (lf 6375596059) (lf 6375596059)) (node (lf 14161633475) (lf 15704997988) (lf 14161633475) (lf 14161633475)) (node (lf 15101321377) (lf 8191020976244990836744) (lf 15101321377) (lf 15101321377))) (node (node (lf 112711552966797) (lf 12080701492) (lf 118759604682840) (lf 112711552966797)) (node (lf 12282355879) (lf 123155772080156) (lf 12282355879) (lf 12282355879)) (node (lf 972891882211819656) (lf 1117002666804428872) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 132507192058031) (lf 7969930263337716285448) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 46732801122323) (lf 123154362794070) (lf 46732801122323) (lf 46732801122323)) (node (lf 35737416622125) (lf 1117021361992040492) (lf 35737416622125) (lf 35737416622125)) (node (lf 62128917192777) (lf 1080992567657365588) (lf 62128917192777) (lf 62128917192777)) (node (lf 3178761) (lf 8191075026037589147668) (lf 3178761) (lf 3178761))) (node (node (lf 84122774184073) (lf 7527082313574408159256) (lf 84122774184073) (lf 84122774184073)) (node (lf 136901614297269) (lf 12483739702) (lf 136901614297269) (lf 136901614297269)) (node (lf 53332287332425) (lf 108860778528776) (lf 53332287332425) (lf 53332287332425)) (node (lf 3309887) (lf 891795196571336726) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1105927) (lf 1008889888475185176) (lf 999890383721447462) (lf 1105927)) (node (lf 35736342749209) (lf 6715425576528734748700) (lf 35736342749209) (lf 35736342749209)) (node (lf 56630687899719) (lf 112163071557696) (lf 56630687899719) (lf 56630687899719)) (node (lf 1603338648727093284) (lf 828750301493461000) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 1433739) (lf 112162668904459) (lf 972891874627551300) (lf 1433739)) (node (lf 102816082665643) (lf 8264952087519248678956) (lf 102816082665643) (lf 102816082665643)) (node (lf 8634004080183119200394) (lf 15705112648) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1657386792259289136) (lf 675616916899020812) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 86321931657349) (lf 128657893941344) (lf 86321931657349) (lf 86321931657349)) (node (lf 106114751766673) (lf 128655344173108) (lf 106114751766673) (lf 106114751766673)) (node (lf 132505178579089) (lf 131948912345174) (lf 132505178579089) (lf 132505178579089)) (node (lf 3227925) (lf 8191246162823429537812) (lf 3227925) (lf 3227925))) (node (node (lf 119309428072601) (lf 128655343943704) (lf 119309428072601) (lf 119309428072601)) (node (lf 9150449853405433594008) (lf 1116992771199778870) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 136904298930377) (lf 108861583835156) (lf 136904298930377) (lf 136904298930377)) (node (lf 3195211) (lf 7674737332057157451802) (lf 3195211) (lf 3195211)))) (node (node (node (lf 10268778629) (lf 85768618082315) (lf 101166881767472) (lf 10268778629)) (node (lf 106113677893777) (lf 12483526684) (lf 106113677893777) (lf 106113677893777)) (node (lf 44535120453701) (lf 128657491755072) (lf 44535120453701) (lf 44535120453701)) (node (lf 1071983720075411622) (lf 7969741112153366380552) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 3288604689) (lf 1035933476472012864) (lf 1071965570348154950) (lf 3288604689)) (node (lf 24741897609229) (lf 900814489246040108) (lf 24741897609229) (lf 24741897609229)) (node (lf 13758972044) (lf 1035940071327170636) (lf 13758972044) (lf 13758972044)) (node (lf 136356019617974) (lf 765688909446594572) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 1237015) (lf 15436177510) (lf 1237015) (lf 1237015)) (node (lf 6863008549520194945170) (lf 8265060178308352278580) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1744981) (lf 136355147104376) (lf 1744981) (lf 1744981)) (node (lf 3178785) (lf 720658410730946582) (lf 3178785) (lf 3178785))) (node (node (lf 120407194820755) (lf 9150485864056349065240) (lf 120407194820755) (lf 120407194820755)) (node (lf 106115691405495) (lf 128655746875456) (lf 106115691405495) (lf 106115691405495)) (node (lf 122060489179290) (lf 12349390886) (lf 122060489179290) (lf 122060489179290)) (node (lf 3490135) (lf 8781442900588476366880) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1335429) (lf 3457393) (lf 1071944679627227168) (lf 1335429)) (node (lf 720662262378037388) (lf 14630977560) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12953575609) (lf 12483067990) (lf 12953575609) (lf 12953575609)) (node (lf 53332689952801) (lf 130856380121176) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 81000833945388945089052676) (lf 1116987274916986924) (lf 936857586492899398) (lf 81000833945388945089052676)) (node (lf 55528894275589) (lf 128653330137116) (lf 55528894275589) (lf 55528894275589)) (node (lf 99135754527527676485877828) (lf 112163608428616) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 129207784521898) (lf 891787497708224520) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 12013707411) (lf 1008922871206674443) (lf 12013707411) (lf 12013707411)) (node (lf 7449600047) (lf 128657491591212) (lf 7449600047) (lf 7449600047)) (node (lf 14966972615) (lf 1053965472334872660) (lf 14966972615) (lf 14966972615)) (node (lf 3195139) (lf 999876090070286348) (lf 3195139) (lf 3195139))) (node (node (lf 18143619768329) (lf 6641602569237720039448) (lf 18143619768329) (lf 18143619768329)) (node (lf 100617327796375) (lf 123157382692916) (lf 100617327796375) (lf 100617327796375)) (node (lf 12617996333166656798742) (lf 16643981412) (lf 12617996333166656798742) (lf 12617996333166656798742)) (node (lf 3244337) (lf 972878684648833046) (lf 3244337) (lf 3244337)))) (node (node (node (lf 2483101701) (lf 12483354635) (lf 972878685722574886) (lf 2483101701)) (node (lf 10805829787) (lf 9150666008041444212760) (lf 10805829787) (lf 10805829787)) (node (lf 55530505150531) (lf 15436562534) (lf 55530505150531) (lf 55530505150531)) (node (lf 15101206689) (lf 6272568599774962565128) (lf 15101206689) (lf 15101206689))) (node (node (lf 7527046286980976582794) (lf 102266795638795) (lf 130854232637544) (lf 7527046286980976582794)) (node (lf 12416589991) (lf 1116978477548732444) (lf 12416589991) (lf 12416589991)) (node (lf 1486230763019452426) (lf 9150593976835685220424) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 1080995317913796782) (lf 972852293282758664) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 46732801155093) (lf 131950455947350) (lf 46732801155093) (lf 46732801155093)) (node (lf 62126769446929) (lf 136350985551916) (lf 62126769446929) (lf 62126769446929)) (node (lf 101553901350691461298454544) (lf 136353669906516) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3293449) (lf 8191102047635353419796) (lf 3293449) (lf 3293449))) (node (node (lf 101715631349911) (lf 810731502521712664) (lf 101715631349911) (lf 101715631349911)) (node (lf 12416639129) (lf 8265006136212335362102) (lf 12416639129) (lf 12416639129)) (node (lf 48933972287513) (lf 81373255860236) (lf 48933972287513) (lf 48933972287513)) (node (lf 3473729) (lf 8191327228716233981974) (lf 3473729) (lf 3473729)))) (node (node (node (lf 581639) (lf 1116976279532273688) (lf 7969786166841337839658) (lf 581639)) (node (lf 35736342700049) (lf 7822230220953321111580) (lf 35736342700049) (lf 35736342700049)) (node (lf 98531217785703672605851654) (lf 954868680830386240) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 57731273252903) (lf 7969714090555602108424) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1695879) (lf 12482953227) (lf 118754235842628) (lf 1695879)) (node (lf 129205167038635) (lf 119859251085356) (lf 129205167038635) (lf 129205167038635)) (node (lf 1679437) (lf 8486457149184428113996) (lf 1679437) (lf 1679437)) (node (lf 16174948529) (lf 7453178237092054122508) (lf 16174948529) (lf 16174948529))) (node (node (lf 117108257235077) (lf 15033524320) (lf 117108257235077) (lf 117108257235077)) (node (lf 16174817457) (lf 981890283963154484) (lf 16174817457) (lf 16174817457)) (node (lf 8855446076609906966728) (lf 1917014) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 3277079) (lf 936830093333495828) (lf 3277079) (lf 3277079))) (node (node (lf 7969822190145161576584) (lf 864774697110732824) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 102816351084699) (lf 1080963973644058678) (lf 102816351084699) (lf 102816351084699)) (node (lf 1117015867454554312) (lf 108861718052886) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3490125) (lf 8781587012478017601562) (lf 3490125) (lf 3490125)))) (node (node (node (lf 13490069641) (lf 1116978478555529244) (lf 7674737344151785357360) (lf 13490069641)) (node (lf 8265006124671624773784) (lf 8855301932278463594524) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 48933703852103) (lf 1053965470992695360) (lf 48933703852103) (lf 48933703852103)) (node (lf 66527500755045) (lf 792708305771692040) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 10805715085) (lf 954873081225707592) (lf 999913473465630800) (lf 10805715085)) (node (lf 1351104630041640972) (lf 7822338316140471222316) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 5436465223) (lf 8855473095452583051340) (lf 5436465223) (lf 5436465223)) (node (lf 25233924184) (lf 101164465553420) (lf 25233924184) (lf 25233924184))) (node (node (lf 47832447049751) (lf 16107233392) (lf 47832447049751) (lf 47832447049751)) (node (lf 169328347742228) (lf 981901279079596084) (lf 169328347742228) (lf 169328347742228)) (node (lf 1531272257522401300) (lf 128657893654624) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3227941) (lf 891795194289356822) (lf 3227941) (lf 3227941))) (node (node (lf 8043492070650799079562) (lf 954846689658306584) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 106115691372703) (lf 1117002671233892424) (lf 106115691372703) (lf 106115691372703)) (node (lf 53332690001999) (lf 1507396) (lf 53332690001999) (lf 53332690001999)) (node (lf 3318163) (lf 936849888300892192) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 155653) (lf 3514795) (lf 891800691847757856) (lf 155653)) (node (lf 18143888236565) (lf 8855392002071987912728) (lf 18143888236565) (lf 18143888236565)) (node (lf 864796144299327646) (lf 1035940076964331596) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 123710025195727) (lf 114361960628286) (lf 123710025195727) (lf 123710025195727))) (node (node (lf 221195) (lf 102266124468235) (lf 104465953226814) (lf 221195)) (node (lf 2885984291) (lf 109961632350236) (lf 2885984291) (lf 2885984291)) (node (lf 57729259986953) (lf 1116998268758032448) (lf 57729259986953) (lf 57729259986953)) (node (lf 66528037642341) (lf 101164197117960) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 14026940553) (lf 13422362631) (lf 14026940553) (lf 14026940553)) (node (lf 96768634470540) (lf 981901278542725164) (lf 96768634470540) (lf 96768634470540)) (node (lf 7449731147) (lf 136353133035596) (lf 7449731147) (lf 7449731147)) (node (lf 16711884985) (lf 972854491232108556) (lf 16711884985) (lf 16711884985))) (node (node (lf 100615582834835) (lf 6346382606463792283672) (lf 100615582834835) (lf 100615582834835)) (node (lf 12148162708) (lf 116560312827956) (lf 12148162708) (lf 12148162708)) (node (lf 118761551708308) (lf 15705309280) (lf 118761551708308) (lf 118761551708308)) (node (lf 3309863) (lf 7674593214670058078230) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1597575) (lf 3424633) (lf 972874282441244708) (lf 1597575)) (node (lf 1302559) (lf 9150593950447406153752) (lf 1302559) (lf 1302559)) (node (lf 12953526433) (lf 15705260218) (lf 12953526433) (lf 12953526433)) (node (lf 12986944728738332016672) (lf 5534689829625983565832) (lf 12986944728738332016672) (lf 12986944728738332016672))) (node (node (lf 112709673787525) (lf 102266661404683) (lf 972888582535184458) (lf 112709673787525)) (node (lf 10846928735012479320070) (lf 1080983767806246940) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 114912455614601) (lf 8855392028460266979400) (lf 114912455614601) (lf 114912455614601)) (node (lf 13503521126143398363182) (lf 74773770567688) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 12013756563) (lf 128657088667732) (lf 12013756563) (lf 12013756563)) (node (lf 11745452199) (lf 9150593961442522431532) (lf 11745452199) (lf 11745452199)) (node (lf 53331750412365) (lf 128657088348244) (lf 53331750412365) (lf 53331750412365)) (node (lf 3318163) (lf 8191029990041315360788) (lf 3318163) (lf 3318163))) (node (node (lf 48929945329673) (lf 8264916047727113371672) (lf 48929945329673) (lf 48929945329673)) (node (lf 9076653869361651925158) (lf 9150620987438333214772) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 48934106603545) (lf 1117024664687673456) (lf 48934106603545) (lf 48934106603545)) (node (lf 3506485) (lf 855766399552307222) (lf 3506485) (lf 3506485)))) (node (node (node (lf 2483200005) (lf 702645113813434392) (lf 7674737338654227218470) (lf 2483200005)) (node (lf 12819095707) (lf 7527046286976412385308) (lf 12819095707) (lf 12819095707)) (node (lf 55531042086981) (lf 16644522104) (lf 55531042086981) (lf 55531042086981)) (node (lf 15772442819) (lf 7674521149379438624776) (lf 15772442819) (lf 15772442819))) (node (node (lf 81605370723245044590002182) (lf 100064618528822) (lf 936857579513495620) (lf 81605370723245044590002182)) (node (lf 12349472934) (lf 1080992563899269148) (lf 12349472934) (lf 12349472934)) (node (lf 129206375243971) (lf 1117002666804543560) (lf 129206375243971) (lf 129206375243971)) (node (lf 1974385) (lf 6124994649384040972300) (lf 1974385) (lf 1974385))) (node (node (lf 83418980840616371454885892) (lf 15705260043) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 106114751783085) (lf 8855256909476329340980) (lf 106114751783085) (lf 106114751783085)) (node (lf 123709085573321) (lf 123152013983830) (lf 123709085573321) (lf 123709085573321)) (node (lf 3162383) (lf 972878684514615316) (lf 3162383) (lf 3162383))) (node (node (lf 101715631349909) (lf 7822239225953552613400) (lf 101715631349909) (lf 101715631349909)) (node (lf 136902151184565) (lf 112162400469046) (lf 136902151184565) (lf 136902151184565)) (node (lf 66526426767385) (lf 108861046964236) (lf 66526426767385) (lf 66526426767385)) (node (lf 3162439) (lf 7674611231267590848538) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1122313) (lf 810733703893778460) (lf 936842187961401386) (lf 1122313)) (node (lf 87046201075363972919820304) (lf 9150395794262824747036) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 127007486173379) (lf 119859653034048) (lf 127007486173379) (lf 127007486173379)) (node (lf 127008828350631) (lf 909801896485879816) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1140957193) (lf 126456320548966) (lf 8191291226307494019142) (lf 1140957193)) (node (lf 8633859947400709554314) (lf 864785692227010604) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1495239061920104460) (lf 1008918473160179788) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 1859795) (lf 972854491231846412) (lf 1859795) (lf 1859795))) (node (node (lf 117110136283269) (lf 819207) (lf 117110136283269) (lf 117110136283269)) (node (lf 12148170915) (lf 900818887292551220) (lf 12148170915) (lf 12148170915)) (node (lf 8855446076609772716176) (lf 15034171488) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 3522841) (lf 828747003898052630) (lf 3522841) (lf 3522841))) (node (node (lf 1270031589404983306) (lf 8855301930079440338968) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 1564735) (lf 131953610063926) (lf 1564735) (lf 1564735)) (node (lf 9150593986187708924056) (lf 12349341728) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 3342673) (lf 7305658338692754096160) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 548875) (lf 3539301) (lf 87967910101024) (lf 548875)) (node (lf 1279039888305635340) (lf 83569595301912) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1581121) (lf 13691732044) (lf 1581121) (lf 1581121)) (node (lf 123160269373598) (lf 114362497499206) (lf 123160269373598) (lf 123160269373598))) (node (node (lf 1269899) (lf 119858310512651) (lf 108863999754308) (lf 1269899)) (node (lf 15235080355) (lf 8265096193911231774748) (lf 15235080355) (lf 15235080355)) (node (lf 57730333745221) (lf 15705047104) (lf 57730333745221) (lf 57730333745221)) (node (lf 131407411962059) (lf 972878683709308936) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 7674638256168252833928) (lf 119860458258443) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3288719399) (lf 9150539918246993887276) (lf 3288719399) (lf 3288719399)) (node (lf 14027448523) (lf 1080980466318360660) (lf 14027448523) (lf 14027448523)) (node (lf 2040001) (lf 8191246158425383026700) (lf 2040001) (lf 2040001))) (node (node (lf 819738705199775878) (lf 8264843990133075312664) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 1396149973036613654) (lf 1116991671688151092) (lf 1396149973036613654) (lf 1396149973036613654)) (node (lf 52232775721031) (lf 1117019159478976612) (lf 52232775721031) (lf 52232775721031)) (node (lf 3260715) (lf 7305676347593705472022) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1335443) (lf 3539321) (lf 122058139484196) (lf 1335443)) (node (lf 6375612447) (lf 1080947480969642008) (lf 6375612447) (lf 6375612447)) (node (lf 13624729795) (lf 128657894359136) (lf 13624729795) (lf 13624729795)) (node (lf 123710025179297) (lf 7305577260705321746440) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 95118293049477) (lf 1080962874132037643) (lf 114361558171728) (lf 95118293049477)) (node (lf 11745419427) (lf 1053965468576776220) (lf 11745419427) (lf 11745419427)) (node (lf 972891882211819656) (lf 109957874368584) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 132507192090831) (lf 8191246156226359771144) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 29138736029715) (lf 14228185172) (lf 29138736029715) (lf 29138736029715)) (node (lf 16040452263) (lf 8855473077860397006892) (lf 16040452263) (lf 16040452263)) (node (lf 62128917192781) (lf 8855473099850629562452) (lf 62128917192781) (lf 62128917192781)) (node (lf 3482023) (lf 7305631310497920057364) (lf 3482023) (lf 3482023))) (node (node (lf 10330573015638421454856) (lf 94568200896536) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 9076653868811560468630) (lf 131953475846196) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526426882121) (lf 82472499068936) (lf 66526426882121) (lf 66526426882121)) (node (lf 3522871) (lf 82470351962134) (lf 3522871) (lf 3522871)))) (node (node (node (lf 10000343173) (lf 900803497418096664) (lf 8191291208715307974694) (lf 10000343173)) (node (lf 14966841503) (lf 1053936881274028060) (lf 14966841503) (lf 14966841503)) (node (lf 1630279) (lf 109964048269376) (lf 1630279) (lf 1630279)) (node (lf 195720049893444) (lf 8781325793804024987656) (lf 195720049893444) (lf 195720049893444))) (node (node (lf 1433745) (lf 1116992772206690358) (lf 1071965570347876420) (lf 1433745)) (node (lf 12349472904) (lf 7527082324569524437036) (lf 12349472904) (lf 12349472904)) (node (lf 129207314800843) (lf 126457259802696) (lf 129207314800843) (lf 129207314800843)) (node (lf 62129454063665) (lf 7305586270103599759372) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 99516339626131) (lf 1785995) (lf 99516339626131) (lf 99516339626131)) (node (lf 12953460909) (lf 954865387664212020) (lf 12953460909) (lf 12953460909)) (node (lf 114912724066449) (lf 15033172054) (lf 114912724066449) (lf 114912724066449)) (node (lf 3293455) (lf 81370840334356) (lf 3293455) (lf 3293455))) (node (node (lf 119309428007061) (lf 954865385785163800) (lf 119309428007061) (lf 119309428007061)) (node (lf 12953526425) (lf 8855392018564662329398) (lf 12953526425) (lf 12953526425)) (node (lf 136903762026697) (lf 82473304375316) (lf 136903762026697) (lf 136903762026697)) (node (lf 3342663) (lf 999900282681540634) (lf 3342663) (lf 3342663)))) (node (node (node (lf 9740205143286557491204) (lf 954848891969896476) (lf 936849889374634032) (lf 9740205143286557491204)) (node (lf 88521223381137) (lf 954865386053599260) (lf 88521223381137) (lf 88521223381137)) (node (lf 1035941177416278150) (lf 12885606464) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 135805189808295) (lf 7305658325498614562824) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 2214731785) (lf 1523723) (lf 8781623065464292442182) (lf 2214731785)) (node (lf 1417261) (lf 1053947877464211500) (lf 1417261) (lf 1417261)) (node (lf 13960323274) (lf 14631403596) (lf 13960323274) (lf 13960323274)) (node (lf 16712130791) (lf 828755799320117260) (lf 16712130791) (lf 16712130791))) (node (node (lf 7822230218758660702340) (lf 1117019160485757030) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12282388627) (lf 7822338320538517733428) (lf 12282388627) (lf 12282388627)) (node (lf 14698569923) (lf 1785956) (lf 14698569923) (lf 14698569923)) (node (lf 3293467) (lf 7305631311597431685142) (lf 3293467) (lf 3293467))) (node (node (lf 102814874558611) (lf 900803494129762328) (lf 102814874558611) (lf 102814874558611)) (node (lf 1432179870104141854) (lf 105565599219776) (lf 1432179870104141854) (lf 1432179870104141854)) (node (lf 120410684874907) (lf 10738270240) (lf 120410684874907) (lf 120410684874907)) (node (lf 3490133) (lf 828759099197227040) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1106053) (lf 3309935) (lf 8191327234213792120864) (lf 1106053)) (node (lf 88521223397517) (lf 10201251864) (lf 88521223397517) (lf 88521223397517)) (node (lf 1441187619047604256) (lf 128657089052756) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1843297) (lf 122059750096976) (lf 1843297) (lf 1843297))) (node (node (lf 42333143965709) (lf 128654403534859) (lf 122058139484228) (lf 42333143965709)) (node (lf 55528357404707) (lf 9150539909450900865052) (lf 55528357404707) (lf 55528357404707)) (node (lf 48933703852041) (lf 8265060189303468556360) (lf 48933703852041) (lf 48933703852041)) (node (lf 130857656139978) (lf 855758700554993672) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 1812127763) (lf 116557292945492) (lf 1812127763) (lf 1812127763)) (node (lf 4228243499) (lf 1116987273641639980) (lf 4228243499) (lf 4228243499)) (node (lf 13893198023) (lf 14631469140) (lf 13893198023) (lf 13893198023)) (node (lf 136355549806784) (lf 909804097522712588) (lf 136355549806784) (lf 136355549806784))) (node (node (lf 18143619768341) (lf 8855139800492854706200) (lf 18143619768341) (lf 18143619768341)) (node (lf 135802505339063) (lf 1080983769416859700) (lf 135802505339063) (lf 135802505339063)) (node (lf 1540282755513507910) (lf 1917028) (lf 1540282755513507910) (lf 1540282755513507910)) (node (lf 3506477) (lf 101165136642070) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1089541) (lf 3383707) (lf 118754235842596) (lf 1089541)) (node (lf 4228112407) (lf 9150620972045170425880) (lf 4228112407) (lf 4228112407)) (node (lf 15235375299) (lf 131953878499428) (lf 15235375299) (lf 15235375299)) (node (lf 15101272273) (lf 666607518621007880) (lf 15101272273) (lf 15101272273))) (node (node (lf 6346382602072256233604) (lf 12080021515) (lf 1071975470918910040) (lf 6346382602072256233604)) (node (lf 15503581351) (lf 1035913683048103964) (lf 15503581351) (lf 15503581351)) (node (lf 118761216090248) (lf 13422477384) (lf 118761216090248) (lf 118761216090248)) (node (lf 131407411994831) (lf 8191291192222633558024) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 29139004497941) (lf 123151745466379) (lf 29139004497941) (lf 29139004497941)) (node (lf 62126769446959) (lf 15704883244) (lf 62126769446959) (lf 62126769446959)) (node (lf 53331750363153) (lf 15705210964) (lf 53331750363153) (lf 53331750363153)) (node (lf 3211529) (lf 720657311219318804) (lf 3211529) (lf 3211529))) (node (node (lf 101715094462613) (lf 7822230218754297856024) (lf 101715094462613) (lf 101715094462613)) (node (lf 12953526455) (lf 7379562420672666271798) (lf 12953526455) (lf 12953526455)) (node (lf 66526963769429) (lf 118756383326216) (lf 66526963769429) (lf 66526963769429)) (node (lf 3350935) (lf 8781541974282720559126) (lf 3350935) (lf 3350935)))) (node (node (node (lf 73735) (lf 83571944226840) (lf 8781650069469870669862) (lf 73735)) (node (lf 35736342732825) (lf 837768497206820892) (lf 35736342732825) (lf 35736342732825)) (node (lf 56630687883331) (lf 954868679890862144) (lf 56630687883331) (lf 56630687883331)) (node (lf 1892455) (lf 720650711733633032) (lf 1892455) (lf 1892455))) (node (node (lf 1695883) (lf 116560715481095) (lf 999913472794427460) (lf 1695883)) (node (lf 129204361732267) (lf 98967589650476) (lf 129204361732267) (lf 129204361732267)) (node (lf 8634058124478226456714) (lf 9150666034429723279432) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 16175194321) (lf 6272586616372495335436) (lf 16175194321) (lf 16175194321))) (node (node (lf 99516339658901) (lf 1117015861950873696) (lf 99516339658901) (lf 99516339658901)) (node (lf 132504104607917) (lf 1080966177230815284) (lf 132504104607917) (lf 132504104607917)) (node (lf 132506252353737) (lf 136347495727190) (lf 132506252353737) (lf 132506252353737)) (node (lf 3162391) (lf 891794097059708948) (lf 3162391) (lf 3162391))) (node (node (lf 6789122479188201341064) (lf 1080966175351767064) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 105015911276715) (lf 12214517814) (lf 105015911276715) (lf 105015911276715)) (node (lf 123709622395033) (lf 114359142055956) (lf 123709622395033) (lf 123709622395033)) (node (lf 3293515) (lf 7969885237237047148570) (lf 3293515) (lf 3293515)))) (node (node (node (lf 13490004101) (lf 1035913685262712860) (lf 1071957878195994672) (lf 13490004101)) (node (lf 123705863938193) (lf 864776897073512476) (lf 123705863938193) (lf 123705863938193)) (node (lf 48933166964805) (lf 1080983770222166080) (lf 48933166964805) (lf 48933166964805)) (node (lf 1108012517094375590) (lf 8191102041038283653128) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 5436088337) (lf 1116998269764829248) (lf 972888577166475338) (lf 5436088337)) (node (lf 26941055082509) (lf 8265042159511796252716) (lf 26941055082509) (lf 26941055082509)) (node (lf 13960323212) (lf 1080976068271964236) (lf 13960323212) (lf 13960323212)) (node (lf 2039929) (lf 828759097855049740) (lf 2039929) (lf 2039929))) (node (node (lf 47830433718291) (lf 136355146457208) (lf 47830433718291) (lf 47830433718291)) (node (lf 1482805) (lf 8855355988668131672116) (lf 1482805) (lf 1482805)) (node (lf 48933972254741) (lf 1917146) (lf 48933972254741) (lf 48933972254741)) (node (lf 3211553) (lf 747680004066017302) (lf 3211553) (lf 3211553))) (node (node (lf 120409073901723) (lf 109961363914776) (lf 120409073901723) (lf 120409073901723)) (node (lf 106115691405487) (lf 12886425664) (lf 106115691405487) (lf 106115691405487)) (node (lf 120410617757850) (lf 11140923430) (lf 120410617757850) (lf 120410617757850)) (node (lf 3162463) (lf 855785095008075808) (lf 3162463) (lf 3162463))))) (node (node (node (node (lf 1597573) (lf 3482023) (lf 101166478606372) (lf 1597573)) (node (lf 87971467575444) (lf 1008889886126374936) (lf 87971467575444) (lf 87971467575444)) (node (lf 106115691323553) (lf 15704997974) (lf 106115691323553) (lf 106115691323553)) (node (lf 53332287299617) (lf 828739306377019400) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 81000834017446539126980612) (lf 11543085063) (lf 972886383511928902) (lf 81000834017446539126980612)) (node (lf 10773132750418740527108) (lf 1080949679992782876) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 99135754527523827993837576) (lf 954873077937373256) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 1071985919098699946) (lf 909801896486141960) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 14161191059) (lf 116557293060180) (lf 14161191059) (lf 14161191059)) (node (lf 11879702699) (lf 14631141420) (lf 11879702699) (lf 11879702699)) (node (lf 16040714439) (lf 8855446078252865290324) (lf 16040714439) (lf 16040714439)) (node (lf 3227907) (lf 5903633724897170210836) (lf 3227907) (lf 3227907))) (node (node (lf 48930482233367) (lf 7084324427007554584600) (lf 48930482233367) (lf 48930482233367)) (node (lf 105015642742935) (lf 1035926877187637300) (lf 105015642742935) (lf 105015642742935)) (node (lf 1777753) (lf 15705358438) (lf 1777753) (lf 1777753)) (node (lf 3309873) (lf 999900282413105174) (lf 3309873) (lf 3309873)))) (node (node (node (lf 4630585349) (lf 116557292929035) (lf 999900283486847014) (lf 4630585349)) (node (lf 10805829783) (lf 131951596797976) (lf 10805829783) (lf 10805829783)) (node (lf 55531042021443) (lf 131957100331120) (lf 55531042021443) (lf 55531042021443)) (node (lf 1013431976446263456) (lf 6493929528659879837704) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 7527046286980775231620) (lf 864791193073483830) (lf 7674737351848366751806) (lf 7527046286980775231620)) (node (lf 11879637129) (lf 10469802012) (lf 11879637129) (lf 11879637129)) (node (lf 113813212455107) (lf 123158724870216) (lf 113813212455107) (lf 113813212455107)) (node (lf 8855513644349823500462) (lf 8781623031379431981064) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 46732801187861) (lf 136348502523990) (lf 46732801187861) (lf 46732801187861)) (node (lf 11215908654132681342992) (lf 7084369478396991160372) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 101553901350691461164236816) (lf 14630551638) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 3326217) (lf 747678908983590932) (lf 3326217) (lf 3326217))) (node (node (lf 119307817394327) (lf 8855247886883911794712) (lf 119307817394327) (lf 119307817394327)) (node (lf 16711622839) (lf 1053947878135300150) (lf 16711622839) (lf 16711622839)) (node (lf 66526426865689) (lf 82472767504396) (lf 66526426865689) (lf 66526426865689)) (node (lf 3506497) (lf 972859989864153110) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1122439) (lf 10201653272) (lf 792726999885283370) (lf 1122439)) (node (lf 53328528744465) (lf 981883685282676764) (lf 53328528744465) (lf 53328528744465)) (node (lf 98531217821735768159698950) (lf 1053958873922830400) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 61029808136231) (lf 8191075019440519381000) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1433759) (lf 14631256071) (lf 122052770775108) (lf 1433759)) (node (lf 129204361715875) (lf 128655344107564) (lf 129204361715875) (lf 129204361715875)) (node (lf 44535388921925) (lf 1053958874728136780) (lf 44535388921925) (lf 44535388921925)) (node (lf 132507124760752) (lf 7674539165976971395084) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 117110136316053) (lf 126452897726564) (lf 117110136316053) (lf 117110136316053)) (node (lf 16174686353) (lf 8265006135112823734324) (lf 16174686353) (lf 16174686353)) (node (lf 8265082710607389065360) (lf 1117024657037197398) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3293463) (lf 8191327227616722354196) (lf 3293463) (lf 3293463))) (node (node (lf 7969822190145161560200) (lf 981890282084106264) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 104466155454634) (lf 12214632502) (lf 104466155454634) (lf 104466155454634)) (node (lf 1008925627771322520) (lf 114359276273686) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 3178833) (lf 972862188887408666) (lf 3178833) (lf 3178833)))) (node (node (node (lf 13490135177) (lf 10470088732) (lf 891809490222497840) (lf 13490135177)) (node (lf 8265006124671624773776) (lf 9150449837458353291292) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 57729796874311) (lf 8855446067257749012544) (lf 57729796874311) (lf 57729796874311)) (node (lf 57731273498697) (lf 7453277314084833198088) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 11879456909) (lf 109960223178824) (lf 999917871512141912) (lf 11879456909)) (node (lf 1351106279510409228) (lf 8265060173910305767468) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 6376005711) (lf 9150621000632472748108) (lf 6376005711) (lf 6376005711)) (node (lf 206716307046488) (lf 909828289194442764) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 84022336846697872777953286) (lf 16107044875) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 169328347742228) (lf 8265096207105371308084) (lf 169328347742228) (lf 169328347742228)) (node (lf 186922681532436) (lf 1117015860944076896) (lf 186922681532436) (lf 186922681532436)) (node (lf 3162407) (lf 82470351699990) (lf 3162407) (lf 3162407))) (node (node (lf 8043618172539944263818) (lf 8265096191712208519192) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 105015911309487) (lf 13423296584) (lf 105015911309487) (lf 105015911309487)) (node (lf 53332690001951) (lf 13289062470) (lf 53332690001951) (lf 53332690001951)) (node (lf 3408225) (lf 972878685319921696) (lf 3408225) (lf 3408225)))))) (node (node (node (node (node (lf 286725) (lf 3391845) (lf 936836688792551456) (lf 286725)) (node (lf 18143888236557) (lf 9150539907251877609496) (lf 18143888236557) (lf 18143888236557)) (node (lf 864796144299262110) (lf 128656552181836) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 123710025195679) (lf 130854635290686) (lf 123710025195679) (lf 123710025195679))) (node (node (lf 352267) (lf 918828887084204043) (lf 891817192172601406) (lf 352267)) (node (lf 2886000675) (lf 981896879422406684) (lf 2886000675) (lf 2886000675)) (node (lf 48933703852101) (lf 12885721152) (lf 48933703852101) (lf 48933703852101)) (node (lf 62129454227529) (lf 891813890416492552) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 11879587985) (lf 13422878792) (lf 11879587985) (lf 11879587985)) (node (lf 11611226252) (lf 8265096202707324796972) (lf 11611226252) (lf 11611226252)) (node (lf 6375989319) (lf 1008922871206690900) (lf 6375989319) (lf 6375989319)) (node (lf 136905708208312) (lf 7453376395475658784780) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 100615985504407) (lf 6641530511643681980440) (lf 100615985504407) (lf 100615985504407)) (node (lf 12349513876) (lf 1008905279020646452) (lf 12349513876) (lf 12349513876)) (node (lf 118761551708308) (lf 131956428636256) (lf 118761551708308) (lf 118761551708308)) (node (lf 3162411) (lf 8191102048734865047574) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1204363) (lf 3449251) (lf 96764002959396) (lf 1204363)) (node (lf 2214846491) (lf 123155503644696) (lf 2214846491) (lf 2214846491)) (node (lf 869299194036617376) (lf 131956026589296) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1585320401054597152) (lf 5903624711100845686792) (lf 1585320401054597152) (lf 1585320401054597152))) (node (node (lf 95118293082253) (lf 954862086109429812) (lf 111063023288394) (lf 95118293082253)) (node (lf 10847144907794593103878) (lf 14631010332) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 119310502125705) (lf 9150539933640156676168) (lf 119310502125705) (lf 119310502125705)) (node (lf 13503521126143398363182) (lf 1071931485487398920) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 14161240211) (lf 1080980467862077524) (lf 14161240211) (lf 14161240211)) (node (lf 12819226795) (lf 123156845821996) (lf 12819226795) (lf 12819226795)) (node (lf 53331750412361) (lf 1117009263874310228) (lf 53331750412361) (lf 53331750412361)) (node (lf 3326211) (lf 675621314945531924) (lf 3326211) (lf 3326211))) (node (node (lf 48930482233353) (lf 774702705502683160) (lf 48930482233353) (lf 48930482233353)) (node (lf 9076653869361651925142) (lf 126455917625396) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332287348809) (lf 16108044400) (lf 53332287348809) (lf 53332287348809)) (node (lf 3522869) (lf 891795194289618966) (lf 3522869) (lf 3522869)))) (node (node (node (lf 4630683653) (lf 810731504870522904) (lf 7969885243834116915238) (lf 4630683653)) (node (lf 14966579355) (lf 7822194192156302082076) (lf 14966579355) (lf 14966579355)) (node (lf 55530505150469) (lf 7822320312737077985344) (lf 55530505150469) (lf 55530505150469)) (node (lf 15772442787) (lf 7969669054559328321544) (lf 15772442787) (lf 15772442787))) (node (node (lf 1187979) (lf 119858981683211) (lf 972886377069330500) (lf 1187979)) (node (lf 11812520072) (lf 15704752156) (lf 11812520072) (lf 11812520072)) (node (lf 129207314784459) (lf 13422592072) (lf 129207314784459) (lf 129207314784459)) (node (lf 62129856913489) (lf 6493929530858903093260) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 86321931657363) (lf 1785863) (lf 86321931657363) (lf 86321931657363)) (node (lf 132503030849709) (lf 100067638165556) (lf 132503030849709) (lf 132503030849709)) (node (lf 132505178595529) (lf 128657893621846) (lf 132505178595529) (lf 132505178595529)) (node (lf 3211535) (lf 999900282278887444) (lf 3211535) (lf 3211535))) (node (node (lf 119307817394325) (lf 819738700836945944) (lf 119307817394325) (lf 119307817394325)) (node (lf 12416622745) (lf 954863182332723254) (lf 12416622745) (lf 12416622745)) (node (lf 123709622493385) (lf 114358605185036) (lf 123709622493385) (lf 123709622493385)) (node (lf 3211591) (lf 7674638252865355120666) (lf 3211591) (lf 3211591)))) (node (node (node (lf 9739988966106397196292) (lf 819740903148535836) (lf 972870984980430890) (lf 9739988966106397196292)) (node (lf 88521357631641) (lf 98966515908636) (lf 88521357631641) (lf 88521357631641)) (node (lf 927851487757353094) (lf 105559827857472) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 135805726941383) (lf 74773770305544) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 2214731789) (lf 15704997899) (lf 936857581124190278) (lf 2214731789)) (node (lf 8633913991695816810634) (lf 981890283426283564) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 1495237412451287052) (lf 128656551362636) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1859763) (lf 76972793561100) (lf 1859763) (lf 1859763))) (node (node (lf 6641530511650192507012) (lf 1106020) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12148170899) (lf 8265042163909842763828) (lf 12148170899) (lf 12148170899)) (node (lf 14698586323) (lf 126458467762276) (lf 14698586323) (lf 14698586323)) (node (lf 3162395) (lf 7305604289999667413014) (lf 3162395) (lf 3162395))) (node (node (lf 87421711769747) (lf 9150449835259330035736) (lf 87421711769747) (lf 87421711769747)) (node (lf 35738356211759) (lf 136351656640566) (lf 35738356211759) (lf 35738356211759)) (node (lf 122610245066955) (lf 108862389141536) (lf 122610245066955) (lf 122610245066955)) (node (lf 3375445) (lf 7674593220167616217120) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 286739) (lf 3457383) (lf 7674737335355692335136) (lf 286739)) (node (lf 1279038238836817932) (lf 128653061701656) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 35738356162593) (lf 116560715497556) (lf 35738356162593) (lf 35738356162593)) (node (lf 1008928926708908190) (lf 118760544075846) (lf 1008928926708908190) (lf 1008928926708908190))) (node (node (lf 1400971) (lf 1008900880973791243) (lf 111063023042628) (lf 1400971)) (node (lf 12013887651) (lf 954848889621086236) (lf 12013887651) (lf 12013887651)) (node (lf 48933166948361) (lf 131954281152576) (lf 48933166948361) (lf 48933166948361)) (node (lf 131407411962027) (lf 999900281473581064) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1204243) (lf 128656551796812) (lf 1204243) (lf 1204243)) (node (lf 4228259887) (lf 116559775957036) (lf 4228259887) (lf 4228259887)) (node (lf 14027448519) (lf 1117009263874195540) (lf 14027448519) (lf 14027448519)) (node (lf 1974497) (lf 891789699013197836) (lf 1974497) (lf 1974497))) (node (node (lf 819742003801809030) (lf 702645111464624152) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 170428463505446) (lf 12080300084) (lf 170428463505446) (lf 170428463505446)) (node (lf 52232775720983) (lf 15435874404) (lf 52232775720983) (lf 52232775720983)) (node (lf 3391789) (lf 7305703369191469744150) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1597587) (lf 3187075) (lf 12348882980) (lf 1597587)) (node (lf 2080595991) (lf 1116976278525476888) (lf 2080595991) (lf 2080595991)) (node (lf 14161600707) (lf 1080987068354396256) (lf 14161600707) (lf 14161600707)) (node (lf 15101321425) (lf 7674512142180183867400) (lf 15101321425) (lf 15101321425))) (node (node (lf 112710479093893) (lf 1116991672695062580) (lf 1071971072872398928) (lf 112710479093893)) (node (lf 12282290339) (lf 8855446047466539712540) (lf 12282290339) (lf 12282290339)) (node (lf 114362699792520) (lf 128656282927176) (lf 114362699792520) (lf 114362699792520)) (node (lf 132507192090799) (lf 891787499989942280) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 46730922074131) (lf 14227767307) (lf 46730922074131) (lf 46730922074131)) (node (lf 16040583343) (lf 9150620983040286703660) (lf 16040583343) (lf 16040583343)) (node (lf 53331750395921) (lf 9150621005030519259220) (lf 53331750395921) (lf 53331750395921)) (node (lf 3514795) (lf 7674566191972782178324) (lf 3514795) (lf 3514795))) (node (node (lf 10330573015638421438472) (lf 837768496938385432) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 106115288719541) (lf 136351522422836) (lf 106115288719541) (lf 106115288719541)) (node (lf 48934106505241) (lf 87970057289736) (lf 48934106505241) (lf 48934106505241)) (node (lf 3162431) (lf 7674737329858134196246) (lf 3162431) (lf 3162431)))) (node (node (node (lf 10000375941) (lf 954846692946640920) (lf 8191327237512327004198) (lf 10000375941)) (node (lf 8191210140627843104918) (lf 9150359765465805717532) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 47833655337027) (lf 918839882871832640) (lf 47833655337027) (lf 47833655337027)) (node (lf 195720049893412) (lf 828747002958528520) (lf 195720049893412) (lf 195720049893412))) (node (node (lf 1695889) (lf 12214255623) (lf 972888576092618820) (lf 1695889)) (node (lf 1400875) (lf 7822230229749414133804) (lf 1400875) (lf 1400875)) (node (lf 129207314768067) (lf 1080992566852059208) (lf 129207314768067) (lf 129207314768067)) (node (lf 1657386792662138960) (lf 7453160222693544607756) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 117108525670547) (lf 123152013983755) (lf 117108525670547) (lf 117108525670547)) (node (lf 11879686289) (lf 119859251150900) (lf 11879686289) (lf 11879686289)) (node (lf 132506252353741) (lf 126450683117654) (lf 132506252353741) (lf 132506252353741)) (node (lf 3326223) (lf 7674737328758622568468) (lf 3326223) (lf 3326223))) (node (node (lf 101715631349897) (lf 119859250921496) (lf 101715631349897) (lf 101715631349897)) (node (lf 16711688377) (lf 9150539923744552026166) (lf 16711688377) (lf 16711688377)) (node (lf 119311307448473) (lf 87970862596116) (lf 119311307448473) (lf 119311307448473)) (node (lf 3457353) (lf 101165405372442) (lf 3457353) (lf 3457353)))) (node (node (node (lf 9740205143287027277830) (lf 85770967367708) (lf 972878686393663536) (lf 9740205143287027277830)) (node (lf 106113677893785) (lf 119859250954268) (lf 106113677893785) (lf 106113677893785)) (node (lf 1035941177349128326) (lf 1008926176184107072) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1108016365720846534) (lf 7453232278088559411208) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 3288473609) (lf 1523851) (lf 999907975907491910) (lf 3288473609)) (node (lf 26941055131685) (lf 105564659515436) (lf 26941055131685) (lf 26941055131685)) (node (lf 114362968260748) (lf 1053965471798001740) (lf 114362968260748) (lf 114362968260748)) (node (lf 16712130743) (lf 7453250294686092181516) (lf 16712130743) (lf 16712130743))) (node (node (lf 7822230220957683957892) (lf 15436144742) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12550824099) (lf 918833285802065972) (lf 12550824099) (lf 12550824099)) (node (lf 14698569875) (lf 1080990369036763238) (lf 14698569875) (lf 14698569875)) (node (lf 3391773) (lf 7969714098252183502870) (lf 3391773) (lf 3391773))) (node (node (lf 120407060603027) (lf 8265042148516679974936) (lf 120407060603027) (lf 120407060603027)) (node (lf 11732417495893667069982) (lf 119859653853248) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 122060489244874) (lf 11811553316) (lf 122060489244874) (lf 122060489244874)) (node (lf 3539285) (lf 7674638256163890004000) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 1138821) (lf 3408241) (lf 972865487422292000) (lf 1138821)) (node (lf 86322065875085) (lf 128657491427352) (lf 86322065875085) (lf 86322065875085)) (node (lf 175926222913568) (lf 1080980471284629588) (lf 175926222913568) (lf 175926222913568)) (node (lf 53332690018385) (lf 13959495760) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 42334217805837) (lf 1080958476085461003) (lf 12348883012) (lf 42334217805837)) (node (lf 55528894275619) (lf 116558702215196) (lf 55528894275619) (lf 55528894275619)) (node (lf 57729796874249) (lf 918844281857867848) (lf 57729796874249) (lf 57729796874249)) (node (lf 130857656139946) (lf 8191210127429340741640) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 10134659219) (lf 119860995194891) (lf 10134659219) (lf 10134659219)) (node (lf 4228243495) (lf 11543429164) (lf 4228243495) (lf 4228243495)) (node (lf 14966972619) (lf 1008922871475208276) (lf 14966972619) (lf 14966972619)) (node (lf 3162371) (lf 8781559983183671934988) (lf 3162371) (lf 3162371))) (node (node (lf 13745439023113) (lf 9150287705672744402968) (lf 13745439023113) (lf 13745439023113)) (node (lf 101717107859607) (lf 14631206964) (lf 101717107859607) (lf 101717107859607)) (node (lf 1540282755513507862) (lf 1117024657037197412) (lf 1540282755513507862) (lf 1540282755513507862)) (node (lf 3178801) (lf 891813891356016662) (lf 3178801) (lf 3178801)))) (node (node (node (lf 872488965) (lf 83571943604235) (lf 891813892429758502) (lf 872488965)) (node (lf 6375596055) (lf 126454038577176) (lf 6375596055) (lf 6375596055)) (node (lf 1017928978064261315) (lf 1523812) (lf 1017928978064261315) (lf 1017928978064261315)) (node (lf 123709622460577) (lf 5903633718300100444168) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 7526974222789667537028) (lf 12080734260) (lf 122058139566174) (lf 7526974222789667537028)) (node (lf 15503646887) (lf 128653330251804) (lf 15503646887) (lf 15503646887)) (node (lf 1663051) (lf 14631370824) (lf 1663051) (lf 1663051)) (node (lf 131407411994799) (lf 936823496263729160) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 46731190542357) (lf 6711590923) (lf 46731190542357) (lf 46731190542357)) (node (lf 35737416605713) (lf 9150666019036560490540) (lf 35737416605713) (lf 35737416605713)) (node (lf 101553310987325458780586000) (lf 9150666041026793046100) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3227913) (lf 792714901499183124) (lf 3227913) (lf 3227913))) (node (node (lf 119307280507029) (lf 810731501582188568) (lf 119307280507029) (lf 119307280507029)) (node (lf 106115288719513) (lf 7822284278442500816950) (lf 106115288719513) (lf 106115288719513)) (node (lf 53332287332377) (lf 122054918258696) (lf 53332287332377) (lf 53332287332377)) (node (lf 3408193) (lf 7674755344256643710998) (lf 3408193) (lf 3408193)))) (node (node (node (lf 188423) (lf 1035911486239457304) (lf 828759099868315690) (lf 188423)) (node (lf 53328528777241) (lf 7084360458003596869660) (lf 53328528777241) (lf 53328528777241)) (node (lf 56630687948871) (lf 981901279884902464) (lf 56630687948871) (lf 56630687948871)) (node (lf 61029942616135) (lf 7305631303900850290696) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1302663) (lf 116560715481099) (lf 114356189265988) (lf 1302663)) (node (lf 102815948431523) (lf 7822239236948668891180) (lf 102815948431523) (lf 102815948431523)) (node (lf 8634058123378647646346) (lf 131954818023496) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16175194289) (lf 693631312992616460) (lf 16175194289) (lf 16175194289))) (node (node (lf 117108525703317) (lf 15033491552) (lf 117108525703317) (lf 117108525703317)) (node (lf 132503030833297) (lf 12483723316) (lf 132503030833297) (lf 132503030833297)) (node (lf 123709085524113) (lf 819286) (lf 123709085524113) (lf 123709085524113)) (node (lf 3211543) (lf 7969930269934786052116) (lf 3211543) (lf 3211543))) (node (node (lf 7969714099905612644488) (lf 12483493912) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 105015911276699) (lf 14631223350) (lf 105015911276699) (lf 105015911276699)) (node (lf 136904298930329) (lf 87970996813846) (lf 136904298930329) (lf 136904298930329)) (node (lf 3342667) (lf 7674755346455666966554) (lf 3342667) (lf 3342667)))) (node (node (node (lf 10268844169) (lf 128653329661963) (lf 7305766433879904206896) (lf 10268844169)) (node (lf 7084274890716363292816) (lf 8486367050803601473564) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 57729259987013) (lf 14631305280) (lf 57729259987013) (lf 57729259987013)) (node (lf 1108016365720617126) (lf 747672311913824264) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 5436219409) (lf 12886007872) (lf 972891875701358672) (lf 5436219409)) (node (lf 1351106279510458404) (lf 1053952275510788140) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1695823) (lf 1117004865827799116) (lf 1695823) (lf 1695823)) (node (lf 206716307046488) (lf 7969786150348663422988) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 30238650343447) (lf 1916939) (lf 30238650343447) (lf 30238650343447)) (node (lf 20669964324) (lf 112162266251316) (lf 20669964324) (lf 20669964324)) (node (lf 186922882998340) (lf 16107913328) (lf 186922882998340) (lf 186922882998340)) (node (lf 3244321) (lf 792716001010810902) (lf 3244321) (lf 3244321))) (node (node (lf 120409073868947) (lf 981896879153971224) (lf 120409073868947) (lf 120409073868947)) (node (lf 106115691405471) (lf 954873084648259656) (lf 106115691405471) (lf 106115691405471)) (node (lf 999919527894007962) (lf 118759067680816) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3244383) (lf 101165807730720) (lf 3244383) (lf 3244383))))) (node (node (node (node (lf 1138823) (lf 3252619) (lf 972870983906312228) (lf 1138823)) (node (lf 87971467575436) (lf 8486511163792654336024) (lf 87971467575436) (lf 87971467575436)) (node (lf 12953575601) (lf 131953878499414) (lf 12953575601) (lf 12953575601)) (node (lf 1585320401457315920) (lf 630578719186059272) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 81000834017453136196747268) (lf 11543830572) (lf 999907981276201030) (lf 81000834017453136196747268)) (node (lf 10773348927598900822020) (lf 1116978477548617756) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 99135754527527676485877768) (lf 8265096218100487585864) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1957999) (lf 936823494653018120) (lf 1957999) (lf 1957999))) (node (node (lf 10403111059) (lf 1035944471588290644) (lf 10403111059) (lf 10403111059)) (node (lf 11879702695) (lf 1008900881242652716) (lf 11879702695) (lf 11879702695)) (node (lf 16040845519) (lf 9150593983432754987092) (lf 16040845519) (lf 16040845519)) (node (lf 3252619) (lf 828744804740546580) (lf 3252619) (lf 3252619))) (node (node (lf 48929945346057) (lf 7379472332187444281368) (lf 48929945346057) (lf 48929945346057)) (node (lf 135802505322663) (lf 1080962874132430900) (lf 135802505322663) (lf 135802505322663)) (node (lf 53332287348821) (lf 9150666050922397696102) (lf 53332287348821) (lf 53332287348821)) (node (lf 3391797) (lf 101165136936982) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1409392645) (lf 9060401163) (lf 1071957877524906022) (lf 1409392645)) (node (lf 12819112095) (lf 136349643374616) (lf 12819112095) (lf 12819112095)) (node (lf 46734412161093) (lf 136355146842232) (lf 46734412161093) (lf 46734412161093)) (node (lf 15772475619) (lf 828744803935240200) (lf 15772475619) (lf 15772475619))) (node (node (lf 647185) (lf 900819990092513334) (lf 8191246185913173721150) (lf 647185)) (node (lf 12416508041) (lf 1053968767111708700) (lf 12416508041) (lf 12416508041)) (node (lf 120410416455883) (lf 1035937872303915080) (lf 120410416455883) (lf 120410416455883)) (node (lf 1080995317913600174) (lf 999873891047030792) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 46732801122309) (lf 1106006) (lf 46732801122309) (lf 46732801122309)) (node (lf 11216124826914795126800) (lf 819754093999734836) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 114912858317001) (lf 15705260118) (lf 114912858317001) (lf 114912858317001)) (node (lf 3178765) (lf 101165002424340) (lf 3178765) (lf 3178765))) (node (node (lf 119307280507017) (lf 9150395792063801491480) (lf 119307280507017) (lf 119307280507017)) (node (lf 136901614297241) (lf 8855301946572114755638) (lf 136901614297241) (lf 136901614297241)) (node (lf 66526963769417) (lf 87970325725196) (lf 66526963769417) (lf 66526963769417)) (node (lf 3522881) (lf 8781623039076013375510) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1237127) (lf 10200743947) (lf 972878685991010346) (lf 1237127)) (node (lf 53330676293657) (lf 8264952078723155656732) (lf 53330676293657) (lf 53330676293657)) (node (lf 113812943986883) (lf 8855392024062220468288) (lf 113812943986883) (lf 113812943986883)) (node (lf 1612349146718330950) (lf 720650714149552136) (lf 1612349146718330950) (lf 1612349146718330950))) (node (node (lf 1695903) (lf 14631256075) (lf 130849266532420) (lf 1695903)) (node (lf 129205167055019) (lf 12483657772) (lf 129205167055019) (lf 129205167055019)) (node (lf 44535388921869) (lf 8855392030659290234956) (lf 44535388921869) (lf 44535388921869)) (node (lf 2023651) (lf 828750301761896460) (lf 2023651) (lf 2023651))) (node (node (lf 99516339626117) (lf 15704612964) (lf 99516339626117) (lf 99516339626117)) (node (lf 8855301943827497320592) (lf 864790091213045812) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 8855378520966094717072) (lf 16107044950) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 3408153) (lf 972858890352525332) (lf 3408153) (lf 3408153))) (node (node (lf 1269787) (lf 8265006119719660945432) (lf 1269787) (lf 1269787)) (node (lf 104466155454618) (lf 126456051843126) (lf 104466155454618) (lf 104466155454618)) (node (lf 1117015867454554264) (lf 10067181590) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3244369) (lf 101165807468576) (lf 3244369) (lf 3244369)))) (node (node (node (lf 7379382255801213173892) (lf 10469212171) (lf 7969930285327948841008) (lf 7379382255801213173892)) (node (lf 8265006124671624741008) (lf 105563585773596) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 44535120453641) (lf 9150593972437638709312) (lf 44535120453641) (lf 44535120453641)) (node (lf 66528037642343) (lf 7969786148149640167432) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 14026940557) (lf 1008916276754251848) (lf 1071975465952804952) (lf 14026940557)) (node (lf 97318390292621) (lf 8855355984270085161004) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449747535) (lf 15705145420) (lf 7449747535) (lf 7449747535)) (node (lf 16712130777) (lf 972878683977744396) (lf 16712130777) (lf 16712130777))) (node (node (lf 84023517438318590189256710) (lf 16107266160) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 101716973740181) (lf 954862083760619572) (lf 101716973740181) (lf 101716973740181)) (node (lf 1531272257522401300) (lf 15033204832) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3211559) (lf 828753600967917590) (lf 3211559) (lf 3211559))) (node (node (lf 8043618171440365453450) (lf 954846690597830680) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 105015911309471) (lf 954875283671515212) (lf 105015911309471) (lf 105015911309471)) (node (lf 12913153249393488019486) (lf 13960151120) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3440993) (lf 999900283084193824) (lf 3440993) (lf 3440993)))))))
set_option maxRecDepth 524288 in
private def p34280 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8c6118831507d5462602c9188a33b045402b919c839f08fc0e75151811e45428a9c08f22a544b6084912c89a3024426840bd811602f205cc08b01714456030911489a7024426944d78122135a15cc06105710bae04782ea85c7023c17142e5811e0b92173c08f05cd447e047911e85d3023c174446980c611a20c4c05f0311064602f819080ff017403f40b7811602da05ac08b016902ee04580ba8317017c0c5510f811a443a0fdc08d03f507e604681f883ff02340ff446b80c611aa236c06308d944e62169138a20f018488351ff865e1eb28fec1b523f147ee3228032a3f3045c0c6c05f031947de3d18793903a1e4a8c2c0ef230947d611e818f80be063a8f9c0fb04f21c4c13b51f18f660fc2237c06308dd47be31691ed848218428f5d1450c211ece3fd87b2801f08d400747d78f6a1f5a8e0c54b09d91d9e41787668f0b004c8e08784a3d304440ca817ca3cf08f407151e5830a04a28c1c3290d85031606286cb2305478e17a80e9230d0a9e02c82a68e971d2c06251e18216143c07151df8a22038a8eec34901c5476e1a580e2a3b31f1439951d787760e923bec77d018946261899188a3ab1f1c3e9c8310fa54696047831d01c5135604884d48e8b01540628745105e1ccc035800723151f261ab80e28e9303148d2817e801303143a28749105e207c39987c90012116226cc09109b1474e030831f01c50026004806aa3a30e2c00751cf806e02723c5c7370f151c7e07785070cb61c7a3eec7dd0a7147360628745105e1ccc03551af80aa066c0bf471f890a015438f51958e8a03128c1d1830681462e8c582a6926b015449a479b8e6e1e6a037c05500dd24d601d80668ebb066c076830d001d1cee30d8934801f015439d87fb0f0a0a94007800723291cee02a873b0eba46ba3bec77d05551ec640987b0a333004c06291990e351db6070856283c308c404283eb03c21ecc3fd876c8e8f1d1c0625125818a14dc8928744a397470c20b51c98e6e1d0a8e3c245238b0c8420342d1810e0b428e1c8250f7147063fd87228e5f1cbc3f651bf8aca1882412c82710491d363a680c48fd320cc3f451bd8cf630ca8ddc67b2239467e07d919e8f5b144c071472981f21ca220cc0cb01a21eb20e7c1cf0832040413b4787905e1e1a3c0c81f0f0146e63bb8737903e1cda8c2c0592309060e02b80c5234a060a8d1c1090c6e09fa8d0c0df081545ee1bb8799a2f61be23c4c7890f320cfa8a0c04d2281461601c80668e8320c43a047cda30a0cfa3bed1a30f011d3e07482f5067d1ca6045804b01691c963e680c50e521d3a38cc77d0f0a1c6439287330f9646828dbc74901891c7e06287450e921c6438f87330f9246868d0806aa36b207c3e451b38f0a1fec3e551b1822a44fa8d7c067000a05f28d6c099067a46ae3a0879990621e628d4c091234f1434071513fa27e03123acc81f0eb146963ac91a3903e1d2289fc74b227e05f23cec7250f394686004845aa33f022c10c87ac8eab20bc3aa476b90261daa3b9c7c50ee546468c8877ca33b08bc0be519b905e1df23b4c8310ed11f1641787c4a33320c43a351978ee6098a40dc0f304c2031440d877283fb02340fe475b8eb6204c3c1519582fa019c8c9c755232320bc399475190621d428c7c0f3230d44de0489136a31b1c943c2518b8f0a0314392874c840302341005189850e0a92100c11f0401461e19e9185818a460e3cb881b905e1d123d6c04f01691cb6396881a880b02341004403880a037420147318e621eb2146c28b051a1baa8c0cfb51f0619647d9472f8e5e20aa8bfc2570c4145f605484f4a2f7208c3cfc8330f3d1cae412872b0f7210428bcc331082145de1b08382a2eb0934203917381c218428b8c8030e5e45be3de8412a2db05548b6483584be104a3d4c8350f5145b61b183cb070545ae12c8412a2d3055c10e5165878e45928b3c07d096545961b1815d0705458e0bc8390a2c31dc43f5c8270fd51d8e39787628fcf1f9c3f8c8350fe1457e1ef83e106de0b928aed1590dd5456e3b887a1904e1e828acc02d005e19228abc0a904ea087a8aac5ab02f2165a8a9c32705c50cee19d825b082d454619282e4a29f131c276514d8dee187c2b2c825104e1ffa2adc55b019e15928a5c5a10aed1836216860c99fb024428a842d09b133ee1e0838099e7045c0b34c0b981633cc33c868519f933ce680867b19f5302e67b8cf50cfe33ca601cc0318161a146045149a2923acc23e8eaaa293450c75b84811d5100060038001061a0a9c19f91478efa20bc3cb47af905e1eba8a2c0cf01be09e28a1c49308f63aba233c06308cd450602e8101038601fa89fc8130eb544f61b18380a277035406d8032a273018c28a8466a26f145c26c51358a3e038a899c11d0ae144c63768706a25f040411e81b904f11fd641787f48503032406b827c84f70a04065827aa25b18c4895c5110ac544a606e827ca24f041c1af5125905e1f72891c3230d811836048851509a1182630680df0c1144862e186faa23f0a24171511d8df2446e32791199046201e4198806a22f1ba437083bb056e0ea288ac66b220d444e08e8127043915162a2855701c544462d886faa21f049c0fd510da21a34742d18d48a21b16a42da8d0ca21715a42b58032a2130ce4369510785120c9415c510586720bda881c4530935) (ReplayFast.packedGroup 6 0x4c9e3f793258f4e0dea991c4410d1219323f2d3230fca193a991c7a306f54c8611f92b2a63f110c93f531d898e13ca98dc7db10154c6626084f0a62f13d498ac6350b054c4e1b3815107094c460598304a2c308448b0857ca61f172c94152098122023c904530d86621b42942d28510194c2e3cf837aa3234644035506180fa0b327d5d0611e020bc48394eed85ea3bb2768c12b0af13b2e048808d0be513862708ed109ba3b2a270c4df09c23eaa984c1791f394c1e14c837aa60b024404584f2a60711143265301888a15da97fc5bd25fb04ec97c52fb827a4be61bc92f78f4e4bd641686faa5e7171c2c152f18d0a44721aac08b011e0d5418252ef826a0de2976c6a70f861d32975c29922394ba6048808d25bd4b9e2d28578a5cb15e4971c3790f4e1fba970c08b011a087a96fc5670be94b7639686cea5b7148c259473187221bec398882ca5b3158c27852d781160234138821ea5ab1cbc2bc511ba2361bda969c28f05221baa185c08706161d328eac6110196158225dd1d509754b46085856087d7016414183eaa59f04543a445038112140c3e052cd862e08e48db52cb85060a72964c159070d436602792c8a017436430b861d2015436686c861b20114b2607e82ff01714b1e12283d903f14b16083823f01c54b0e12080e2a583424c24590a8a57f14742364cc98d121a146644cc38cfe1a0c33d8cc2a57b446437c52bba566038c04683e2a5731b443ebc72d1051004e3eb8012a56f19ac15c52b5a3920262959c08f064e038a958c7170e691d2602b874885a30a1c16852af8202074403f52ad8c821bc437552ab86a602ac18252a98a12195c22d52a78486047c0c852898a2a4a22952c24507b20c9c20052a38f421ee2950c3f306d20f7294fc0b304454a762cf8578a537201c32743cb87964a660aa8382a52f05741e1838282e304640fc416b82e200640b552958ede1ff2949c32708114a4630284d2a51f159c2c1528d8a3e1b02945c0ff0ac14a262168468a50f03fc05c52858f4e0dda941c5670b094a061b183e2a4ff201c32644e7888a139a93ec5670b1149ee1e18386a4f302cc93bc1f1044149d616d83e2a4e717e42f852718b4649be9338578a4db131c2f7526b83e217c2934c07d0969499e3f6926590561bea931c327080d498612f8626a4bf05842c4525d8b521bea92dc5b50af204ac11184f504a2148c31347c98ace17ba1a3c3470f91496637d9257a386104a92ac27504d6038a929c59d0df549460b18384a49f055c2c2524d86720be2925c13d041d49261f28412a48f0b6c34b5245839a0872921c2db07b949060448083247d46368c68770a47f14b4272523d810a020c106c2590419463641286fa8f9701643e591b5231a48ee8db800b054d141604485050f811f1e3a087c6a3b3116c8ec806a902700fc02b80e72476204c3aa873ea477082404c5239807a03bc248806aa46f18fc34a5235809602da919c243023e07e2918c5e9221d48be31f86be8eeb02643ba8262a45b04941b181f88f131c34385827c8ea7046411d821303f107f6075804309c60272093c1f903fa049c2f7428585de0a143c4429f8e6601aa0a2c7530ef61c6c14f8144a45708fc13f52298492062a8f9c6c123e61afa8fdc64723f5489e2888610a44b00bc08d811d08de198633086670dd5488e23784aea4430c841af521f886210bc3755191a3220a9a118c7b1046148761b08380a437129c03f521980be092407152178c6209fa90ac0370916138c03491c9013548469088406a3cf017c8f3521381ca00dc03352118812483e1b483e287ef0fdc0715135849a44d2906c16902e2046c1c0520b8d821afc904c63f0d35481e2148458a40b1ab40715203822e06428ffc24900be47fa3bac7410ee9480628f91aea26b0cbc89a443d8a3611b214fc43d053d47ce31f8674a3d346e413151e38a36119a8f0c50f08cd473e1bb879f0f6e10428d9c7332309465e3e091968fbb1f043ee51af865e1b023c5c78b05a146b6124818ea33b1cdc03551958a1e11ba8c9c2492313045c0c4478986161e24168475ba3121d6c8ce518b8e6e019a8a1d19300cd20ce11987c090630cbc204482f861a207e074804105ea207a3b3c1170315078e399876703c50eae10c91f287470e8c37183aa904f46cc22d481f810646b240ec08323c5205602c918a8efb01643be471f861a1c7a38cc05b0e31204e11491e8901f018c8f04809845246ba3aec2290eb9201604191ce900712548a1406b80aa01aa033c05500cd01b602a806c80d3015403442a580b20a9204ec0830139027e041809e83c702140f141e5810a079222dc05b08b50266041809888b3016c22c445d80b61172154c05905510aae02c82aa82ff015c0bf418180ae06020bec05702f912e604484b88137020c04d44bb811212ea3d5c8270f551d8641387608fb320cc3ec478f90661e3a3b7c8330edd1c6e40f871a8ef7207c3bd4753903e1d4a3e0c82f23290fae41783ea8f7f1f043df47a78f821e9a3b2c7c10ec91fee40288028fe720143f947ed900a1fb23edc8050fb51f4640287d08ff3207440747cf903a1f3a3f2c81d10111ed63da87e48f871fec40a477990261fe2393c8130ef11c5e41887168e4720c43e140138e4e004a390c72300251c7639080128e371c7400947178e36004a1f5c7170025)) (q (ReplayFast.packedGroup 6 0x1749c8938f1d214e4633b805d039a4d4475c538f80ba19dc3b0c4771d09189602e86250ffe20943b081af271e1bec42d538fa71e3a340e38e52a71f07340e28e5a92bb1a0c344895ca71b017416347d18fa220aa47ac87b04b223d29c4ce9f08ee3ada9c3c5050e6519de33b937d21e20f149c4938b229a4da49c3514d890645329c5d38908e2036c064805f039a4e3423c8fad21ae158c9c1938b20194e3603180db0192017c8738fb30ac64e0c808938b833621729c4c471078a12642429357270f036c06b80630c2243a29c2c56327071c449ae53098e2209fa8a6c0db261243f26e9d14d12d919de33b8479090a3d323eac3190cba1f5233bc0631ba519ce33b86df0ce54d7606b80c926b94e061e29368a6ff3e540cd8ff6a6fb018c9bdd37b092211e4850537ba11a121484b5379a1364dde23c9090a6eb1b6c16553738dfa20843f88594a6e31bf4397914aa6df065c796536da65a1bf29b5c4c70d294da62df85a712794d9e02e80631b654d862389360a6cb02cc27a53638ace182a9b0c3c50bc54d7e23883c50bb54d760e9827ea6b346fc37e52cf810a08bc18892cea6af07342f15353885612e24b1c899115e0a644b1534f90464a163cf8376a1830e2c89f504f832a188247ec0d70192064c13f90be91f7018c02e8e8708fa3a42478c06300ba38d423e8e2c878b430447d904f11e223f40bc83c50b9a22fc1de934c878b43040c988fb078a148c031805d095e177247ed04f078a148c031805d095e23f2478d04f01ae1c3406490c1032609fc1e2852300c6017494284af11e14a1606d80d700be18447b851d98022001c8ec504f81ae0f1406d8611209d43061e290c121e34d4482750c1920e23ec2ec885ca17f017c02e90f0a157122c84644598e661f1422c504f80c6017482790ef092e3ab2827c47f08fa3afa47fc13b0afd23ee47d83c511fe4d44031805d1d7211fc874485390a614cc42c48ff878a148c80a88ff11f6035c064805f109a42ac1e783bd04fe23c445f8f6f02f223f247fc8fb07a24d4485848fb878a148c827805f00ba0f4480a935103b6076447f870d050242fc0ab8e49092a23ea85fc8fd08f64d3a827cfbb202b018c02e84b291ff23fc2cf85b311f923fe47f85a112651e6e942864e867f1e6c19f43c5a6a20f127ddcfbb202a24cc2e088fca02b16ac2d788fe9f77214c42685a710a10f169a983cf078a018485f904f00be3eec49f8e4926a6036406b80c926ae09fc80a819b077a21241c58409218142fe1e2893f26a642fc9ac83d11c92017c0318fb10906035c064827f1ee223c49adc06300ba12c29acc3cf26a542fe9a983cf127e16441e28e49033e4d4c9ab83bd00c6035c030904901b221241c58409217d4d5e1e893529c93018c02f805d1d7239242c88eaca6a70f149a8805f00c60184858909f1f3a40f42c887070dda24e432d90b6a6a3036c984c0d70c2142ae06b80c900be064c8559351033e069c9848f6aa6a342ac0c980d70192017c7cd819b26123ff2855c19301ae032485593098e1a09fa855d0ab00be0174917ce8d033a38fa1e2c0db01ae18441e250f1a0aa43c4714805f00ba44060ca8e3ea1e3017c82a90ab80ba394a82ad0550336068478f50559e56065c7b54fff832e3e621e2c705078a036c06490ab1d2f1c242b14e5d83363ffa45ec05f00ba39248808e5c878b4d440c980db01ae03242e6861120aa0f1487883cf04fd0f1606b80db0c22064c01080151d2e05b41e283b311793a5e02f805d1d2e3924880c1951c653a5e02f935703423c9245ec0d701b61844880819301b2017c0108015081222f474b935703424d547924e9780be0174724838b1d2d43c602f805d1cba4d5c7b85055a0aa4d442e680d701b61844880806300c201749a6922f26124d4c87886d905954c2606b80db0c22017c9845055a6a2035c06d861100be4154382934d245e4c26465930912714d5e0c980d70192008400a819703360f3c13f8f3326ab0f240b651018326035c064806100be017401080151cea3e1c0cb819b207a3cec7f4816d078a09fa82ac0db01b2018c03086550d82414e87890532092195c82a50f1a20243bc32c90f0a203196c32e9100a6a7018c03090fb21ca196c826535190ba0f4491780d701b618442ec9351269d48be06d80d900c6018437686750cee1c249175351920e25bc229893ea69f018c84f534d81b2035c030805f07461bbc1d4870d06d2101a464c1f1043922f6464825f11794d2e3cf837891e323fc426825f11e14d260bc932f9ed23dcc32d8f6c90cb2194997515580c6017c02e8f971d0e066c7fc47e7a68e1f9c8aa534782764a729a2c6910d2619ba38cc30d10290a9e38c82a6a6871b943748292a6830da41ef519d85061f7e18c82a68a6f14dc8ce87dea67f012c07c807e804b0074012802b0062442c2c3533d8a3a11a299dc63f0d394ce635a863f0cdd4cde18880e9236d1f5625c86a50f861f5221ac4350dd506c60d8818aa66b17ac306533382460642998c25f16ff495c37e47eb8af21fac3dc4a8f843e088c08c840494c31464346843509a526ee4dd8a61131e04ec5474a61826a04f44ff49bb9376298409b8b7ea65f2114427813d108d21969978865027621b2997c137026a229a996d27f1045458604b9160a32b12c48ca84b4a65717342c153298af6) (q (ReplayFast.packedGroup 6 0x1dda716c61526ce11740d080ed04c611749b38e2d04120684095805f00c63b3402e862f1e1a18d40eb8e451e1538b6102820301ae00847168e4103f539162c788509c83032400a80b709d604ac02f805d0c5e18d42f781d70b161ba41c288649c5b018c7e88635091e3f52715c61b21e1254618982d08e33082438c48f3807e1c66073809a8c4b24c42ce92831229127637b87d109391176238806300ba18947398f4b1c8a47a47dd845d26aa38b222ec47101b603242b1806300c2017c02e850726ae38ac7358e411d4a07349c182370b26196c72a845d1cf61b643398ea711e6254222ec65b061a03cc3e5845d001a004438c535788e2141c06d80c90ac6018402f805d085211dc71a8e4b039a164c9c182371cbe39dc36a806300c201743398ea700a60c6432e895110ae210422e91b504ba46da8f4cf4b1e9b018c02e8f551e9a3a6a7aacec11d4a11cc75b4f4d9d5212247574e459e9639cc031805d1c8a3a6c757806300ba122431a8ea89c8b18947398f4b0c6a39142c9893e9c8b017c02e8e4108e63912760c47d1d813d2e73991e90c6a11c47a584911e9a39cc031937b00c63d549aac70526ad47a67a5849109163d3403190e6a00b066c8f48066813b0bd404e4f4b9e9a018c7a58f539ea643127a5c0631e9a42347398f4b00be3e9c23880db01924d542b1935f03364e0c802535f80c6432c0e693610e0a216a9aac0631e9a42347398f4b039a017c7d38021002a18dc802819b26be4d8442d85c926a94d863448854a6bf3d348a6c06321953d36242847f08f2435c739914d0c6e3d34242847921de066c806514d9e9a064c242847f08f239cc238805f26fa45340cd8faca29b035c064914d200e109413f514d81b603242b1938320193d36031937b1ce611e4242914d039a3d328a6c62508f2121487790fb8b262142877c05f1f5943a631a855ca1cb1bf43e8849aa193176c1e885dc9f7711c473980db0192018402e8fbb0c6a42ae9ba8562a01f1f4c25c4fbb80ba3eec80793771d15403e7dd847f11f53eee02e80631d0e42ac84d4f618e5e15da739c6771ec239ca3a4c50700a608dc2c9883f000b03bc18687c10e921ccc00280669ec33d6c7b04e7380c60174874914d0c4a11c47398eab1f760714877806300be017487d4eab80c601747174e738c4a018c02e900f1d56017c723859300c239cc75d865b127219cc36a870b21c9403e31290c900c6017c02e8e431d5e163c385870f201d4d46240848d1d354536031805d1c5a38c42408e34a1f7390c72b858f0c3224ca877c05d0b1a120449986191cbd43a67438e8d09023a42872c62500be01748648e471d76164c80750c98c4a163449f500f92761a2c49e4f6180c63d467a890c70932432a7a8c48f1ea13d6e23c84850906436a33bc06300ba19dc4018f5b1ec23aa27adc48109063ada33bcf5b0cee3d827adc06300ba452475d4287850e20523b0c4830cef121423f90f68c4b1d84312867700c63d6c7b0862f21d212648774f6180c623c27adc47f090a120c87e862f21ed3ae61c484088cef1894031805d0cee4524757806300ba452475d806300ba452423d8eb68cef1d84312862f0ced3ad6030938c9d5b3abc23a8ea49c5f3aac75084771d751e663cc83788cef018c02e8eb91d5a120475f46258ec218d4312876100ba19dc7178ebf0c561d82724c1f1268138be02e847d0c563ad233bc6250ec2018c02e862b1d5918962ce87610cee1894031805f1c92122c24884791c5e172c2e48f5b21ca3ebc316900f0336216c9b988509eb7018c7ad4e2f88f2124424580631c5e3d6e31490ee9c5f018c02f8021002a4de48728faf039a18b40b4900f040603b40cd82291c5e40ca724c7610c5639227a9c4972195392603190c908fe121431a90fa9c5f47a449a47618cee38bc7248f53078a11c402e93570ec23a427a9c06308fe4e2c9bd4e499c5e3924242914c9c93189406d80d7126618447244e339c661bf2717c625078a2554031805d1c5e24642dc935f1d56431c7a8c49121d538be7a886771c5e018c9b081cd26f53d4633b8e2f078a11c4031805d26ae3a1a717c0db01ae018c71790e926c6160a717c625078a38bc4aa4f4fa696208a478c8f1092a125c87548f1a1c61264873467780c6017433b8e2d11e23d3c24b8f549c67208c3f4857e91e319dc4784e2f8b5a24ca478c05d00c638b47a980db01ae3d5424c8f510c52184233bc67708fe12142418f5f1eb63d8431493508cef0174719847111e219dc1e28fbb0bc638c233bc05d00be38947178e271d7a19dc7184ebd833a16444284e2f8c5a18c4718847b1c5d23c602e8e3300be3894714862511e2389c0e98e3108f616447178631126523c602e8e3300be09440eb88f10cef18a433b4dd38e5e1bda478c05d1ba519de4788e2e8c4b017430a86770c4a374e9a88e328c4b374c30a83c50cee11c4031805d0c4a3a1c9ab8eaa9ba718549c04625878a4da433b90f108e20f1406d80c90c4a4e3c75e93890ac623cc9c8865d1ba523ce34f806300c2195c339885704be1c444795389a1e219dc9c78ebd00c20174738865d1d82374a75ec47101b6032402e8ebd0ac64e2275ec471078a178c75e4ec188ee3a7a753cec108ee3a9a75ec05d1d661b5475e539180c2017473b4dd38d3e0f14878806300c219cc6e9538f8cee) (ReplayFast.packedGroup 6 0x332e37483a899870d8c1ef4cbf831e480c0ee496381fe02ea35ec51906521a4435e42a7a3b20a9a4aec5a30b3124d634386810d163632478c47f05a11d863b0914890071d8475b88031d751d863b088f0926719e43438685199524666628cc3197d019e01b806691e703e491a4841809a045c0d9816890130b6418347df8ace17c23eac24702e11ef632180328f170a248a8406781ca4ad403347858a2e17ac307473f8c8a131434a46bb8492102235cc6b901c21aea38cc2db0601051602381448c4b16942d585b11a3d141628289190b522452282c5b50b4624ca227c67b05474cb437c41438cba1f7a01fc03f0286113c151445d80be3dca227c48508f243ba151c05d007e017c6d6403f82861c6423c847f090a435c31282a308e2141401f845d0e32065c0a1862508e2113c22e8719032e050c24284790072189408886291c56403238cc62508ba0a8c0a1873f032a1c623bec215016d1c66238805d1eaa148c282871908ee395239fc03f0c4a050c238873f089f113c2f1473f807e18940a1805d1eaa214431485931d4611dc75f471980ba3adc2828e5e8c6f1fa43fe862688a318dc415444fa1f60f12212c42526b90826355867282ff17ac0fd403f889e189415181d303261174088814308e2036c064806100ba014c3c284510f161df439f82290c6a157426d84eb007e39ac73d8e1f061a03cc10488f30e8205fa01fc47101b603242ae84eb09b608a4088805d00a610a40238477007e030c05f817f0e821c64711403f81b603242ae84eb00ba388c06d80c90aba136c030805d00a600fc73b477d8286189422784510f161e1415181d303261174088806100ba014c3be87bd0a021f547358e551cf63a54186822901e643023eac05d08ee397c23b805d1d0211dc030805d1cee03cc114811100ba014c186913f07163a623dec05d0fa91df60a18625089e11443c587850546074c0c9845d0222018402e80530efa39647378e9d1cfa08a4214804701e60c340bf8717050639923bec1430546189422784510f161e140e9819308ba044431a850100ba1df4404822910821ef40798e809083018402e8e81061a39da404c05d1cbd1ef623880db0192157426d842b0a02014c807817e8efb036406b806100ba11dc7358e551cf6196c11480f3061a106c75c877c8f171e2c044805d0f7a13ac3eace9d08ee3ac23dec47101b60324874478b8106017470f84771c4505fe3ab817f0e8d11462278f4c82ff11440bf4785889e1894151814308ba3d3402e878b0db23a9c03080630ce60f4402e811100c2014c1a883c70f7a39dc7528e670cba10a4023828310821e148ce47bd80ba11dc4ae89631cc51e2e23880db019218d42b1473f80ba395423b8e5e889f113c0a1848508f2189415181d32019113e39f8143090a11e422e81930c4a11c406d80c900a624d43de8e410aba158c26d86c5089e13ac83c86d921a2437c280842b0fa9113e0768039228611c406d80c90aba136c02984850222035c3c58809089e114401f86111e35390601c8193022218a4715c0ed22861e2c86e49358286121423c806120851cfe39f814291f711e486b47bd845203b40889185061a1ccc39b875523362024229845124751cfe23c847f090a435a312c1431eb6189231bc7fb0c4d189622e8eab0332050c2c882a3025621441e8893d0b721892318c4170c4e120e3fd87bc8547117402e82a30c62120c0cb81991d19120e318814300be017471f84831f3518c622e812b054642fc0c9805d028611c402f86311c7e11fc31b8ffe8c630174151845d032e04ac85f819308e218c431bc0db01ae032431b93090ac50a8e02e937d054618c647d8e8a85470174030847101b6032431890aa807f00fc041811104521c6407387430e7e1d6438d87c1054605f2318c93526fa050c22e812b00be017431b86311d1a0764747858d10a124d602e805f26fa38fc0a1845d025607547298ebd10a23a342c986291d1d207e28093528f1708dc2c9817e8287018c9b3814326f51e1e17a8283061a207c3c3840d0e861dec3c092cb054a0dd41c483d28f0f0bd404c414382864d9c03184711ea2141416846778672105a282c0db019218dc9c242d19ea6122c24890e6840b1b6c2b141438286018c6f34143828614149b38497040a117407680391c820b42282c6151c550b46031805f1f65050e102850526ce1174031909b00be018c7d7822902220684076803908e219dc03390050e6a18543a881430ae64322102c50526ce11740d080ed0192018c030805f002a080c10482051ce641147d78f091fa608a405a82ed05a20bfc8199063126a0a0c189878a85a3008402f80631f5e0184822907b1c8a46148e88733217a1e1c96382d120c539ce9b3849709164532722c06300420c3418b831320ee4b1c82c4e41845240123f9c5950fe64992716c22901da4012282c50504524d9c02f80631f6612447d34505a6ce117423880db019238b42ae85631c8a141426d81a101da00e403186db1c82124403387350e821c647814e41834200e4787907d0e3247248c2450581b6032423885630aba13ac0d080ed0072018c02986db0daa390418c85050922430c9c380668a0b0c640d080ed00c6014c870907d0a0a46ca722d36700c60184820849120953906866849121e538b69b3845d034203b401c8e2d2316)))) (q (q (ReplayFast.packedGroup 6 0x173c2c253a182564a0a9cfc72b0df14e7620483dca70b0cc49c2539ba5d62c6a9ccc13b0af116ce2d984430aed49fe222927e9cef0adc73b53978b4635322bac5751ae94e5656c8b1702f226b29c9c2e507b94e4609b89c0a71f1b8c373866ea71b0964583524984a249229c5c299237545e61f291788aeb15d469a5389a316345a9c3c5a916f14dde1b493258de20ea288fc5a30b7232aa740c6f126ed254e2f686ea8aeb4c947408953097e15d43879369158e07c473d85f10dd20f7c19382e50036008c8a69321043a04ac88f534f85324b8e9a786faa29b02a410f914d0441387e9718e1ea70b094420b51db86ba476a9c1c25904aa26e29c0c5a3170d41ee15b91d692a734d44a98e7b1d022b1a74ac29906ed3a065d487091b52401c3878d84886b10cc21a477ba00e35fa14ec77b05390a3e7408e951d461e2c0488e9d03e2087c07080df099244ec2f8822122be0a3c370816d03620714137907a92a7254c69a5307a60e2cd286fc51901c540ce1b483f307bd39de3788e2292a71c246d489530aea1c247518ba92066437c73b503383e20884819937d825649ba4a9c953264b1c246d449538406254c5d44e81805a00bc740480da64a20329bdc3510601447e88f926ea6f316d49375377856e19d29bac2cd26e723cc18453698ade07dc2f853679ec21bea9b1c44526ad4d8628684d2a6bf19ec37c5357827a35f61bc857d8afa1e924a9d0331af915d669a8709175215d44a98e771b5240ce387911e9cef36a46bec6fb1cee208a6aacd551af9402e1b492ac9eb310b428a84d29cef1fa42bc8577027a2adc2228a8892a707c42f88e770ade10cc16b871109a61c3c06780df227602b4110821f02a609fa2bad0331cf61c3c2ba900a92430da41ff83dc8c3b0f7412281fa8aeb40cc73b81f5097e15d4048892126ad15d68198e770e221c3c9af801505023d649b084eb12a615d430e536186a20c1230ece77002a3d64384861d09d61b6c182461d8502018c02e861d095e176a9afc091206612fc73b81f526af0d1c18053558a1a160c2b4856709b14d4e2868562a66f096412a8a1ca663358c2d48d3ea6530244993d10b0b054bde97b837aa6131bbc1de870695071a143448a82a59b136428684f49fa73f4c53a52cb81be1022962c5190db94b0612c899299a31a143438cd09c2f14cc70b52b7876a0e8a95ac59d0b054a8e2c185890ba204640b352958a66189a932c5bf0b5a351a92dc03f120d48ee01f8902a46b160c2c485cf02cd48c666b8da10cfa3662912c327242b09142035203805e00740b651e98b4616d46a251d582560de28e8c3e5071d470e8a486f8a3671534071519da3961bea8c5c5a91a1135562cf8d54a30b0d44184515b8d0a1be28a8c26701c54536136816ca29707a410f5149904620ac3f487fb24b5450e3f6880aa27f168c2dc8caea23f16d42d18d46a1f7168c2dc8cb0a1e71a2c37b50f18486047c0fd50ef8212158a874d18d1f75438634286d0a1bf168c54d457d8fda15f2819d0331ae943769938578a1ab0ffc1d350718dda19ba836d06d1fda186c83850d1827a04ec4cc4f558b6e3d52866c5a90b7e3272401c3510db91d863b08802a1930de49518416a0171c248058b929ccf399c10850c381ee1f72860c417217b470c37c5079a5823a32819d033097e02cc83c90bd0442087c2f8856f061242ac18e810705d6469400d826702d942f683c84bf03d642f265fccbf03b542f6059830921560d3c8d250ab80460364175507d86a60c2283cc0b3097e024416981f124f2087c2f8811d03621b8437483df047e108483c801500c205b40e2907b8752102283ccebf061141de06e827ea0c7159437e50598886452a825c34d0611410e6d3853319a518de2cf813d04b218dc94e5033975240cc3858d35208604f456350439ab649c46d450339a6a3614563813d206541062d9859f195d40ce6ad900fa5c64a72805d00b1a6940362d192faa01736a46c28ac7200f16d497d50058476038a7ffc3b707453f5641186f69fa7095c4f04fd1827a4ca2480c03f1201187602f805d03ae219430e4fbb84b2082a7d9c5a71a15261e12f89869f4f0964313929504153d7603e81d69eb70a2419282ea9eb304640b74f578b6616d42cf8cb29eab16cc2cf89ec9ea716a44fd4f51847609f2797c34f061118767988f570c363d7230bc3290d7d15d62ce8f2f0c2e187480585751e653cbe79790d50c32401a797c5751eb218647974f4d8cf21e6a29bc0f10a6d3d2e2e193308eeb039c3ba4f1b84960642787c083266d3c3602c92cc9e1714448ea4f098a3a4892478c52311e10276020809c9d8312147604f039eb63d42664c67b19913afe19092c481d703ac90a4785848e1e120bfc24702fd109631c8424836308f40d8464f8cf2193a75ec32d256d3ae61268830900b03944024eb186c60f72755c24724613a9e192911e9d4739cc74a80b89d3b13542698031086649ac1744e9985821b7274ac01b003a3a0617280e109a539f60f885f29cf707c473bc5f10dd20f8a739c0cd019e0b9401884d29cdf147c735c32901c5399e8ad83789ccb14b430f4e6385320bea72cc72f2221209641286f89cab07c43ef4e45810e020c14c82fb1c831e44715c7a106ed388e1b483a49c3f04ec9734d8d8dce19d23ebc6d30fae1bf2153c0ef054d) (ReplayFast.packedGroup 6 0x4a469488d74a60f1b842c15291851e159c0f893b500624a428abc28f03e239541ef93b507c6455c983860500464acaa32c26b04264a4a948ce55252217d2a31c0cd01961022a30c2af0751517e37485889b3f19f46cf54399e0a457e1b192509e0b0a3c389945528720d8c5c98f0522bd51760bc8f9aa88f0c842045439a88e50e4a2a545ba69e2ce2a2cc3e524b1511ea2a8d350df6208c3f494469933111464c515f851e1c4c1b486e903e249ac2fa86070c0a18cc04884d3043e457c00e80cd01713c161b4836306e21ba414781f124d617d4303809122be0364782863327c1515e00b816d27c55156a268da8a60f07a498354538a92514603e85d50969513e06786129933110c64c544d8e160a3aa25c5510a82038aa24ca1d0b623512147c28f1b2951162d49444a88f3b441c2504fa09e4442a22c5c31419462e8f4918a9ce705e46ec428f9aea39cc14741e182260782a21c807264550de05c821e8f7b19043de428f851e3612a06c643281950c60f883dea78316c4513504f9046208441587e90fe21fec8274b93a7822e4a9ebc5a90b6a2c0a998c3bb05910a3ea1b828f28864f5c58d93312861510e9289436a883442c2c4543b8de20adc32084610ce950dea1b828f1a6a16d4a1cd43b166950de6ba9437287235d2a1fc409065e0cac339543d8b523442a1cc28f1a6a16d4a1c8b35286a50ee9a78ba8a87307c41ef828f252608fc9be821c851f0a3c6d44e738dd239caa1bc1f11986106c89e5435876244f2a19c78b058d50c69a78b92a85f0d8c1c2812b25ab4b5437e542d81ee1b2c18887cca85707c4689435d86ba156436e4a0b8b7a168c5054c95888a110c64a54298fd24b9aa13c0af0445500619c8f909e0b07c42618f0527c94ffe09d8378851f1c341474f4d85323d328b6c59f26011d2e1e4870689af0f4438343b382ae17442c2428f9aea135c0f88e730dc21ba42b3856f276a0f8c1d9801b0f1645b4a02828f260e184494980cf077e02e41d481b1043d135e0f893ff03e21d2c8b685f309ae2ea2147c1f1051e17ca739c1f124d617d498393f6876707c41f194011ce644f498383b325253c160a980af04411d2e78294270ace1d2aa13c1f10bea49ac25f93070c21205e94d88168b3705e42cd47bb867244243dd8410a84b1e7c3af41bb86be0b1a0dac1b503760872a00d4012769508e00d802d02d9506628b860aa82f146421a84d8a36714fc8d952df83e24b7a4d3c25f134d433e90f846e9e0b0f2489e44df887e434c86784df1e094f8610e8ea3843e3a76027816c9957505c64e85ab13d527bea0c8cab0b4a27ba739c5f31d3a3a8c73980df27c150869fb85f48f771cb43dd541f82460632a0ec10904fe506e06f8560a09f4b9c827859689ab143426a54198b4216ec50554178b4e17044fd474b83e21d2a6e6c13b1b994a4e1f1929307bd505619c86d0a803006c0169400a48b04ec70f474b8dd215bc9da801b28010cde0e9924486670cdc199874aa8270c741ee515f8812457aa08c51709a5503e29185f90c3d5036158867499cb168c672540b879a0772a04c25f082d501e09d89f2a80b087411080fb017143368668d20a80734842e18a08a80305b49f953ffa60e4fee96c8610a60f034498352d98a2212fc2764f578116024406380d525b1007e046801f27dd347e68f8f57219a4fea87ed0f7202e186c87e53fda7ca0f7288fcd1f1eae4fac50386251a1d347e68f911f27f9347e6838d1f0b5a327a007cf9b20763a348378f4521120c5c1c5819701de003a9feccbb0b42352a9fdcd0f0b4e329a9fcc18b07452d962d48b64a77b4ef42c153f78a2e18429fac6750cde0ad435f53f3a7be0f7c9f8c23f04394fbe1ef83e1011e4f929f6c08d011e0f829f5c5c30b5216fc4f653e9818e034413f92e0a7cf4f9c2d885c519554f9e4f785ad14154f961b7837100654f8e046808b04414f8613f821ea7bf087411080fb04fd4b3696684f2a7bb03fc2b153db867210429ecc43700654f5e2b392e91caa07c42fa8517260e18429eac5a90b7e32d28d8c05723614f4e0ab93d18b9e162a83dc6f120f54b76414852b0d164b72711c3f306d20eb471183b703154f3e33a867127671474233530781ba09348af4fa7859e4eca3f7c12b25f1135e7d387ef09ae10cc9358d74a29b36542228cfe8fdf36147d38d351aea07c473d9369097e17c437483df276a006c011914d264208740958d5b253a1fbc6ca87a7260d4f362ec9130a79704f41bc532b8d161f5a26bc4d7051e39ea864c3392191139604b84e49b83025c6e04fa79aea159c2c1859d0b1204ac2ba8e550be24f2c6c281df1b522b1c99590431f4e1c3464653cb9aea159c9e24ccf999e1a143458cc0999f36443448ccea7931bd438a53c786720a648e753c58b12160c095859d25f14f0e02780b4a7831bec411879f1d2a2c6a2bac5751ae943a612c86208aeb1c3c38487110aea36a42b385f11caa4ad45638d85191a077c2b393a721d14efe2d485bf195d4ef62c481570bc54eee37886430dd54ee602780fd01694ede05784f4a76b0f8c1ef832705c94ece1f283e0a183096486050c58926123424090c4a7631b9c1ee53af89ea1ca425751bfa37e1bea9d6c5ad1a89446688c86f6841f04ac10753ab812e08329d4d1390ce54e9e0958588a74b0da41fe83dca747)) (q (ReplayFast.packedGroup 6 0x16ac927885a8e0724fc41c8703130137662c98dd892df018c02f909d0b263e6a381c26111ee018c03086ed12de00fc48387030bb20f44859909d0cb640ea381c6ef12ae234406b80c900be09fc42e825f02f23dac3818f6e9073098441c88f69fff4b6c31348399292255c7ff883904b221f437085f924d623aa41ccfff116609844ab86fb105a1efc2098417061e08e437085f910461dbc41c882b0ff600fc02e80530c4e13f407b87c10e664b8c97c804500d636bc6d8935d1b6920e691e8838a09f0eec1d14fff92ae1bec41587fb007e018c02e94f3120d397619882c28fcf3e7472e8e8e82871424141814284c325244ab950704c21dce2d4893e84c3036c06b86112a1222cc4ab95070dc2098449f877310ba444441587fb22fe54323b9d25b0b9e1fbc941426181b6035c30895091166255ca8386f5081a24fc49693a31ffe1bcc92d88d10caa11c43f386fb2a02208c410882b0fd21fc43fd929d0aee165c2ca861f027a10a40bd84fb01ea09843b9845a9fff3ffc827885ca7471b849d183f311d54e8e06c80d7081649ac97d887c9fff018402f8ffe9077055c9d14839907249ac41d5509aa1224faa88c5c329d55426475950712ae16a401f8907129217e445986e124d621f497c812b026a04f442e95091259543e2d486fb10561d8ca8781352a19543e0d482572a1b23ac935887caa17255c02f805d0bbe24b494e812b027a0754137887caa13173c94151b9a37201a2a79d4f30c3d541e3868980aa0b018c02e92daaa070944a80c5b5237d53fe342881921c140f60318061206e164c81e4e5f832e065472f43eb8dce1b7c1d4429f80760fac14f54fd8076208403587f10e661fd42cb85070c014ac6958806aa9f71bac2c08384a9f3018c030805f0de2531437383aca9ef018c0308672a9eb491c16d93b0a9e7148c25749558a0a24a42cf8954904f02cc279409d81d202720d8c11703611e1e0728786828719744138142a9e3122c01e8068879752341e5435386a20b321a2c353068a038a412c04d00fd20664128818a9df0d9c1c147ad82121eb2a76c5cb0b0953ae09a92f8a9d319fc6e954e79e8a3a340cb8f9aa0fb029c83e54e5819a033c35f54e381ba037c35f482fa0de40ac77f882f2075538604680910be938be7818e2ea9bf0e5437554dd81a2184476554db830a0ea2a6cc34b0d661b72a6bc34b0d5e1b7200fc08d011e03440699211003d535637882b7279d03e607c80b8a9a70aec1d654d18dce1b7c1d354cf855e0a4aa66c0d10c21532e2d18cb4a99319a437554c7849a101aa62c6f10ce9530e8ce8c76a7e74f949f954c1a7c6055c9f453f3a2164fcc01954bf8d561acc17554bd819a41daa5dc23b080952e61b68404a20300cc0f693ee989308fc9494c47988e168c2dc8c48a0ab415472991011c5152de0ab930ea58b114c6b0505b8ad2162282bc6ab0d2d409675393a8a03b023404783e29ddb415c776901ca03f101410f4ef7849a0f7a778c54325893b96772905b1dee0bcc8124ee59dca0bbc17a8ef09dcb3b94178901ea96b489c2f954b38dc24f3a630c1ef18c152c618e83230d2d52be18e82e29e63090c0c54f2386c60e0a0c4c243023e0622723c245080938c67238f311c62066c79154ad8b6a2732723d4ab1c8e06847b754ab832a065c72d54a9864e0baaa53c43309a148a61d492290749513e065944e83c30c540f054a582aa0762a51c32f0d8552860f3821d047a04a2a4fc4c309d952762b781ef293a50442fa549d8bde17c426981ef2275526e0f585f0a7e751e40a781ed025208740de93f28ebb3e6c746906f20761d747fe53eb8de2522437553e7a7d64f9aa4cc3a9292f048c3755495819a032c203549388fa125c74354918d361abc171548f829a00caa46c36506ce00caa44c36b2911522e06680cf0d8552261b68032800b016400254878a52189aa42c1ef0be9520e0f582670439276e496859f127d27664ec89daa8f3442c019814f0b094336a3c90cca903099c127547f816613c2a3ec155070d51ee37483a4a8f316e42da8cbc97f316e45fc4f55a11241bc2078ffc99573d5465554778de61baaa3ac1eb0be951ce66b85291a0551be37794388237046c08e86eaa8ab033c06f827ea8730db41d2515184da4542782c0a7043d2a3e92a80e3014e2a3a630c56f0be10fde2dc8b8487eb0fd41fb49fb814e0d4c18249db93f631824ecc9d90b4627642de89da8fcb0a643f24a0f941e51ba62ac5b11409276662a85b113b131aea2a9438962b3c1458a85bb0b4a32ca579cd37147616946ae49fb98d616944f349a38b7217144fd499f933e2bcc2e289a2933f16b42d8899ea8af009ca2b5471a8e2168c2de89a2a8e32c0c2d889a0a8df342c2d88a02941f168c2de8a0ea5e30a649784af195e216e42d18af295e32c0c2d68af0a27f44fc65185ad1a15311e62385ad18a9455e9479156a8ab515450785a113e151562dd85a5195d50e66858a030b5e328a782cd0f140e16bc6534b1593e616845094791961a2c542d289aa85ef0a64715879105ed2e4ea2a8f05172650e437d88230f3e51b68ea945ea87350e45d44bbd977a278c0bc8c68a8d74a9c10e4ba38cf61a145d151578a92160c2c5856909ea13b410c91370c792e4e78292911e0a455ca2a9439172551a68009073081e422aa33c1f10be9) (q (ReplayFast.packedGroup 6 0x135a79bc2f305e23cdaac1d28111dd4cee048808f2675482e90586989feb3fd40cd8f9285a31214168558181a6034480e8406a41f023c046920eaaff022c0478304aafb0afc33a4d8d8dc63632abdc9792af30244047869aa99b0354a665577856e19d437383a4a503023c0469280aaeb1c2435f5573806200bc1b950ab860e0c2485591a4aae300bc2b693958bea4e542f7556f85fe0c841f1824501c555b6ab482d727f955ae2b385830c6a527aab4c03303ee4fbaab3c4bf0c0a17baab2c2db0e32558e18380fd016d4c6e0988378a3930cbc34b4805a39220125cfcba3173a19fc5cf465385060dda154c283055113a6274931b0ca5558627580ff0a1a157aaafc5bd136d557616d92a08f370a643cd409b8e82026aa78c1070611346607894f0940334642e18a00aab726fc14c8a2e952b16d42de8a1e94cb2a5409d8a64aab316d42de8a22a81709bca054b8d971a04ec5094a0d8b7a283251aca3502762e92062c0f70189555e37883acaaab18fc34b55539e620eb2aa8c11b0065553e1d283a9049252640c547d58bea1f542f7554d85ae0f8aaa5c59d2235552629590d6aa8f013c05e55458bc6160aaa1c10104f139f62638e7caa830b14163807d07a554fe28f8517246d3bde1238ef6aa7b0f8c1bf837102d903e62e5858a8097012c07c495392a60f8a0bfc2db07c20f74373812502fe1a6a82bc63f20ad4a1e275804f250d54ee08c811d0be148761d8921caa73153c27655378d5648daa9ac317055554ce2618436a8f71b84a3d553181ca01aaa97c32905d554b6287846caa571104326481990321b4a917c03b00d13e4691781a703363e6a73fce7f034e066c7c84e7f9c7a067473f5529805a059aa93c6b705ba1a5aa92d2d305c5548e12283d9024d3c9e0cd8f26aa431afc338551fa5a6454aa8ec10b0abd116e215850108b54e5612381f8a06f092c0c74397873a0e5c21340c586220312555d395012e2f144fc817919d129de81b838b210d2646555899104be29daa8dc101047a09faa8cd3df047a0872798c11f1e6133ce0268cf2aa2f01340b64815820209fa3e5c18f031a032c00c807e80231454216846e801b1f2c22d800d0022205253fd517190227a412b8a7eaa2f545c5598255144d545e12f82591331545628584ff0c3d544e02b80590725543e26385f4aa1b28c469485cb1afd542e09d934aaa1305741c3550781de0cfc03553678b464d9aa82d48d006605241c154f38d0a446a9d1c16322ed4d769ae89a50b6a2682586cb0d164a16dc4d5535d8b8616f45834791a8e21e4296dc63f0ce14a2e1fd8426a3bf0d3438c51cd899e17ba8d3d10705893ffe1db826f084d0ebe1d7921c9e6703dc27e91869e4b13ac9454e9780be4fbc08f80329c47197432c90a0854f0c341534dcd85be0b4c14749db8476023408491a692df085c0fd490380aa473245ec70b1d2d1c0e082805d049a477a173c08f064a038a148c2e705c60a4434a46178d22185a1e2d03b07164222130c0ef00d5075e2fc8620838b22cc49f81d7038a098438188bd078a0eec46843c5838a075c49f82610e0622f42ce89570df620b43df806100be234442e83b511ee20d41f283c5075922f613081c503ae24fc381859d007e241c45e885d039a173c0e9892d11d6255c37d88230fd24a7409e887d1192252245ec9570dea036c06b8611032605e448185de8e0716744ab86fb10461fa401f86f501b6035c3088703117a241ca8585cf10ba05e4481c9490ace543a45ec59d0e06035c030802111a2388c475470380c2017c02e88f725f204ac47e885d03aa094472e919c877318fc92341d7927e22cc38181d7038a017c1dc8179007e260448385cd1b9a24b21dcc70303ae09841dc8980879f017c45e83cf1e66066c79243cf832e06847b843b991a20ee41de88fc87730ee41e7470383ae064c0e28021002a05b44c085cd24b50f3e030805f07520f161b488ea83af21744c081c50bb2496a0e2c95700be01740e281d703b20f141e7885d0b56539a1e7c05f00ba076449e88510e1a23f21e2c05f00ba07641e288510b86539a1e2c05f00ba07642d494e710b9075e0e2805f00ba22cc1e281d704a20f3c1e88980879f00fc483893f12ae018c02e85a90df620ac3fd8ffe878b24fc4ab80d70192017c02e885d0b5638c413f83cf13021bec41187e9268e24b49418948838b036c06b86110042005445989030e0607140b388eb1caa25220e2c93f038a04ac1e892f9130107164ab806300be16a42d5898110ba0f140e2858f0b1a18647b64703920624fc4ab805f00ba1c0c2d485ab1302217438681570502076a381c93f01b6035c308896f0e05240e49f812b12ae017c02e8021002a276c496816f02da4a743f687e910561ff448181db04a225bc310490381b6035c30880d911d61bec4c0870d077e2524204926b107307c43b9c6e907bd1c0e031805f1f3a42c42c8909e84c3255c37087030ee6098441c83b310ba16ac49f483992ae276c381426192921c0c4ab859d04c24a0c4ed426184c20a043b987030b3a017c02e8021002a059c1e881da8ee7255c38187730e0609843708957120620e447a4903915e09844ab87030b3a018c02f805d25b60a0449e85a70b56240c42d81d702560de4a8287a50ff6188c2c7858d1ed94b6e38186e1107324f42ce895712aa) (ReplayFast.packedGroup 6 0x6660cc94aa803f005c00f49a393462c52505c5b514154eee1b593baac2b10bc2c44e6b8d2a1a6c28e8e6a8efb03ec3be5613a51e05aab08c4a52c1f0724ace43ef86360fbab06c5eb226d332e3708ccaa5db08e4976560b8dbe1b9c49a560982c2053c3de47898f1232fa960d2c104ae097c53c52c1a582278ab03d3a725f1581622285b526d91b462e1906322fd1a8e19a86a30da118c612c8630ac070cc429186d2ac0317e472a516da2da19e48a1d143260557fe09b8dce9dcf05e4773410dab5e15da03cc079014e0432afec5672b8d57ee2e6928eabf309048f555f78ace20ea2c3c15b0b0d493e2e5924ea5734ae437c52b7856e4ada3a1c13725a90a7614e8742a8bb16c4a2e55afa286193272cc1371cb2562a8b0c445026e45827fad5ed220e0f72683cff51d0532ae28995ae993f07c4a024c9d8bbe15542f049fd9a2216f450a49ed8d361a544f5c3290d81268e4f585ad134527ae4f585b10b7a32724f5c9eb0b4627b24f7ccab13de327c4fe85af1a0d57d6083827eabe755cc90f4d8b82f2362aaf8c2e105252036406864eabdf3f8c7bf819b1cd157b619582b8abd7012c0ea55e982aa077294dc2992535579e82e86e52a1d1c9602d8724abcb336465e85a9196919a68fd869a851b0adc3348663051a0dca64bc489192d578e343868519b14f660b093d8a2b338a432491590036059aaf0c567098e1f542c44fa989c23ea2aefd21f08cd577600d802d02d1325e271864b192d576e0af814d0f7911fe1e1838088b311fc27d8458abb3087c027821ca947460ca5183dcabaf04640fd542581f6367e02780b69b2f0d9c0c64d8b826a06a4a128378926b487c2354919923224d46cb86890d06362a6cbc9351b3e365aaeac6072935367e49a8d9e85d300c417182e906521cfa954c64720b91c9695485090e49574e0e5959ca8fb0f1ca3e55d19fc2192c80455cd85b60c1aad3c52d0d9d539e0af82a4a83315a4a6a52c3aa6e415c3069344a40b17643778706a1ab061c1b490d4a1bf1aac1dc4f378d5e4812799d48d07093be62a584f49de709545bf4ee78dfa06a43b1882a9c5300bc00e81668d7b1af409b813b14c51af654981351701189631286bd0b7a170c6834a958122018419690de94032a545004dbb8122145c96142f185e23be477382ef1de51af631286bd1a952c362a484f48d7b18942db8d0e864b0e8c50d95cd2832067c15e8b0d2b9a286ca0c819f0e1a103404883a300c2572c2138585047604040d281fb080a0e9c389821525421bc47148711064a0a2417386bd0022276c184828f0996440403a8d1f1e652c36389836d074e1bc400895cd143650640cf802f003200b4386840d01220e8c0308e2929ce569c0f381ed28f209cc10a82bd0566276c071851906123a9c58695d11b763ccc5208f371dd957460cc8f32961b3ccc7c58b0d14815066ae69418ab9f3e647a181971d155736ae78213143657343898ec70746109c18f871102321c3404880610bc6177c0b082b7055e0d640088033095e14342b086c10e7e35d2ae7d5cd0232286c38681fb0476109c763859d0e220d341d78d77163a35e46b68b97053253caae6c3a30e26539c10995a6a9cf0e8cad394b98476550aa0cc7130e1a572c2c485de9ea73d4c5128a070b3e284a714c247283106961b494b8833f539c0cf8f1f034a38fa0cfc19f033238a27a9cf53141627f27a9c5b51ea5572e37086e9074d3cce77f90a92056427484490b1216a41bc04182f500b60c6c11c8f32ab9309646f5428786260a1a7c8c10b22553b1e7c88ec6ab8f0da49fb4353878e0d4aae2c5a326014c36aaa83010d3e4c32a35d46b03a94fde93594671dee4fdaae1c24d0c21570616d869aa4370594152505d898e1a6a813c1650709408627684f3199303fc05a47c189fa08e43e0496f823225ba499c04d24350bc6178905d05e6409a178c2f505e2408236cc3230db20d7a48cc919199224cc66a55bf8d721b0428c869aab7b022c05791008f03130491b42a586c60e12004c1bd0315001e02a87c1236e240c00487330f02001c0378179054956ee389856288ff11fc8c847458d2254ba001c0030e8956e61c582a489b317c426c54c987be0baa332c6650cda1baa331c663299156de27f831b236d56d60de91a2ab6700f448155b188e6481aad7c6d90ac556b696982eaab5718fc3488670ab53128ca9655a7857a109a861c6cb2185525e0909496a6bb033c237519181e201aa143c087050d451e8a382aa80171f0c3f140038006002c8c84f77814e088a4c6c98b131a16d44cb4f1d80ea12d268bc5bd0b86345a763cffd1ca6067c7b541a7833e06940d38f1c961b2c3417982ef1d8d2c3676182f11eed29069ae8b0c93434344504499b93362684523813b1481268609a8137159d266e4d08985027a266a9bfd37f1d09569611e818aa55310a495455a39dee15d2ad0c1f519854b6e35592daa7230f8c12283dca1a343449c88a66ab3f0d4438c460f8c1e537407141f9824a07e2acec1051049566e23f84731d49438e24490e2ab330d6c166559782c64f8aacac2b70595564e0aa93e2ab230adc164557b929a024404685f50dca55eaac7c52d0c4d5636abc86e529c1562e2d18578ab13171c2c54ef59dda37c417782f31de9561e2e38584a9bb0354a6e55858116023c18344d78bb2))))) (q (q (q (ReplayFast.packedGroup 6 0x17c02e85a30df63e6c746882d0f7e003c11480ed2372098a007c06100be01748ce841306620f9400748a386ea15cc3af925b0f12008400a88a312aa4de44ab88fd10a205b42d18f4491fb017c02e88fc92ab1e2492d875f11460dd42b9805f00ba24f442d81db140e09c44aa8e0091fb3e4c0ed48a38b3a49bc45148af8c5a2322451c93d10b6175480789568ebf1e2447b806300be0174010801503261d7c85f857302da067c82a88fd0c5a228c457893d02763c7c7a085931e8d228e02f805d002a064c010857302da067c2ce925725fa017402f8015032600842b9816d20aa094403088a2a4af017c02e8015032600842b9816d033e167437d88230f3e4ffc73988aa9147228c45583a322220f9492b50bf8f1226043af925b00be017449690bf1d8e50a62e381c4a17f064c92d80d901ae0324030805f04fe171c85f8389081245bc1e2c3c51f3545be2d8893ea17f234406b80c90326017c92d827f0b8e018466585828fcf496447b475f8fce1d7c4964d0786c650c23afc05f00ba1d7c76389c51a0e42fa4e2c78913011d7e3c489c5127a1e243f389c512525164095825111ee018402f875f02f223341d183e522de1fb4973475f8b4a09440d494290ebd27164e2838901ae03240c9827728b2084c06c8409198623aa4e2c19328b204ac12887e70f1223dc030805f138a0e8c1f292590b7a16c448a49c5918a230c4e2872ea8b3035c064819304fe017c02e8639033d1f9e0c9925b01ae032402f805d0fce09fc13b85c702c6067a3f3d25b0f1223dc06d80d700be017476390bf22aa171c0b1895704be3daca2c893d0b2618443f3545980be255c12f8f6b00ba3b1c2ce915500c257bcb2094590df620ac3fd88c510ce164c8bf564187164962397c6fb0e5e562aa52c1630b121ba41c15459a8b20e8a9a6c12b2b153e4e1388a069a0f16749be4a7780be01749bf45919a0e018c0308a770716164481d4d0780be341c7c9859121113e8e2e981c48f134d343c44d0780c6018402f8fa28f1323dc06c80d70192018402f805d0812496c385895711a21e2442e827f04be57bc683838b1ed51e26b2080d70192017c02e85d9294a1e227d1ca771f45590638581c4ac7f4dac372926cac7b1a5c1474fbf8b263efab1dc6790c9958a60f8963924ea58a4a3356398dd23ea4b1bc2e107c558d616d927507c21b9c1b4824d1062491a47dc567221d0f6e37583db2a4923c64788eb711f6439aac0c05d00be076294bc6950d360ca4a924ab9864e2ae2757d2970dd205742c448f191e2560475755eba54e57aab19c25b233a03bc0d751b18a86154c30750e3826e562a841d3d71622168c5834d938d8e1b348414cd19eb60c02667cccf1b2633446d25005811a4012062c4ff0189404623b90e29ea7436c875847321ed3b6e04180891db51a9e04291b08017404400584ff06221b2c35346258c4a3d4ab18c461271d3ea62b78fa89f6f09c410e4fa98ada00ca270c4e11f523b3c2718fb6ac5f08fc13e501b8786109a808c4ff0d9614ea7f5d01b202219747f5562dab821464923562b86621c62b14c4cf27c9589e2f1928eaa63361c6d58bad200e34e291cc0cf01961842737c64705b21a5a62ac2db06091f1e2d18c5483fb54c43e381fc9067023c73743d7810a20ca0fcc24507ae07e2000c30d01de0004a83433f81de0cfc91c56258196037c2b155518c8a191cad8540fa29e503c9364bd38aea1f225e7c05d009a55425e3cb8f0b462e124e4c4cd2c3d271e35e8995027a26f24e2c9c5178e27242d189c6978f16942de8bd2938b27145e385b1179d43e62b3856f02d1430e27f90c2a0ff43e4364907eac47368c6d586791b35537ea4494deac43035426685f30bea44d4372869cac3f18142f9561d847a064265dd3e7197616ac4f94cb3a7ce284c65985c11a95586e37186e70ce154ae33e952aa99f0b6432394ceac330b6414956178ad6059a556c56b155947961b691e4aba7173c94751ab8a5a1b4a04ec211061e02748d5874eab73144c2b150d1956616d454b4dd38d12374c2d9501394f62d8409a89e49c4b1464268419d833a38927f9c32f080d268686889a1152e04d45c2416f805e00740b74a07802a008402e8a069ef31adc91b4b83ab960cac6654a6596ae29cc09e8c18940f05bc0ec49af923242ca4c4ca07131226ba503c135026e2d324dfc9bf14ca04dc09a8b82937f281c4cb813d137d3dce7cf8f790c963e5279acf351cbe3dca7f7cff31fde1b248094ff38d9a1b1c7f955b5958e36148038d34939b33c4545900719c526264e68a6d027626224e6c13d026a2732556c0b102cd28869608c7b155a095451055ad9446279412c89948ef734a43bd8abca4e7077c9394ab98dc61ba4ad64a8395062ae2969c6e70dc61ba49698f5b2a5e19c2872c68b21c956c60a5815b00650fbe11c83eeab370c5cadc558188fa566aab8c4c32ae1485e1209216a93b00b4a4e4b158dca2c528abc5c722ad161e2e785869957042c6555205877e4812a98c4fb2b6124ce0e589328db3042c36c5527847a56d2004c23d001133ce3869580836706cc679551b8c86549aa59c0372a6106e60dc951a9e4b143479246178a32185a173c06105cd007e015801ea84b0864a1254ab8952574a100c243040152661b69498a85b13fca16549d8032527258ac56d2965) (ReplayFast.packedGroup 6 0x5d413b829f1d9a196c769429f81061e1c4818317082109de031805f1ef6196c7be417580be00ec01b8ec2807b255c131925b0b8e008c2ce86fb10461fa440381750cb609dc01d803d0ca2098c2ce857b123909de13180230b3a1bec41087f1007e01ac39987f504ee240c41f86010b2d09de13180230b3a23dc10dc6fb105a1efc18b830d082105d6003803f01b20324031805f1e42085c7bd8f6700760214481830d06260c647c78f8d1f6a1b5c06040eb8046098c2ce88f70df620b43df882b0ec620a439680070406003c01f80d70192018c02f8053002a06a40d6803901d63db413f91a30c5a18547d78fb101e213f48c885370e661cd439e84db0e821ed429d867f0cee02643518ecd07ae1df47b340eb800a098c32d842508b9008e92d826301d60012003d25b04c600140ba8007004621ea003c00f02ea2114437800110ea001c06b80c904ee0014031806100be0a7c432821b07624d24433429f82ea21bc00788452222208c3f4800725ce21b210dc00f108a017c02e81a1032a36b20bac00f00420054003816924b6098c2ce821b12ae174c0ba885b10a2213c37d88230fd2562c43282a5109505d6003925b04c6035c064800f04ee086c4ab85d311ee0004031806100be0954200891f1252245499788f7222220ac3b18001123e20f40078021002a05a406b80c904ee098c2ce8005007e018c030805d02f205d446183b1114e219497b96331c4e3ca47968455053d100647b8255000e035c064800f04ee008400a81692bfd086e131800f000a18540e283c90bbd001e06b80c9001e09dc92d800104c61674002803f11ee018c030805f00ba17342e3942912ae0ec400388cb10ae24e44b6817904be3da471b8f6d233a46fc2fd82a6800f098c92d85c712ae003ca1485cd01ae032413b800500c6018402f83b1000e233442d893d11ea4d22003c00504c6167447b925b0b8e255c37d882b0ec6003ca1483b101ae032413b88d1000e21bc422817904be06a409582a510d1001e131859d11ee496c2e389570df620ac3fd88230ede00fc91e825921d249648ce862707d20f9c07b84fd00c6018402f805d1bc2379c6eb80071b5d0826a2f9250827f02e410d400180c60184000813f24761bb433a863f120104fe002800104c603ae4c0802387923e8a000c93f007e241c131800100460f94a7c813f0b3a23dc37d882b0ec6003c06d80d70192018c030805f10ba210c468817907d203ac49685c712ae09fc308825f035a3da47b68f710e3e4672075c00f11a223ac42e81790df620843f888230fd2438c2cb887d0bf249ac4a4402384c6167437d88210f521bd4007885d0046458c4684023801e01840318673000a036c06c805d07621bc4a1491f3193a12ba000c06100c619cc47b865504c616740078005007e036c06c805d0042005410486bf0d8a008c42e80eb076250a4459816d12ce24b4975813b273e38d40008f3c81d7036406b805f081223440bc8fa48047036406d806100c619cc2ce82090d7e001437a800f00460f94a7c83d311d63ac407582e48413018403186730d3e363447b86fb10521cb406c80d7041218fca62840912f6505444f924311d50e2e8b7885c850316c412a8ee684c700fc9ad8906846b058c2c5400f801e496a104c06300c208220a0c5a9237d04fe37286e100c6018433a40eb86a23ad2034c0b30611003e00283c7001e0712023c4830829003e031805d0baa12c2002c75f10ba001447b89c5001e255c02389150a0a497441587fb00d221b412c813f21d101a64ab891524ba208c3cf805f00ba01a40ea812b02aa0de4453406984a2255c48a925d105a1efc030805d1cba105a023d25b01ae032402f805d0b9e56040ed815704f900163c489810ebe21740028957001f496c2ea805d00be076c92d806300ba18ec259400591ee003c3af805f00ba16d4002825104b221740ea806902561cba002c05f00c200141d183e50b6a1f9a002c5b50c2a003c02380eb000a22aca80813f02aa3c8c46c413f8ebe23dc031806100be01741408f6b1ff23f8c72987492339001607580470b6a185447b875f01ae0324031806100be017441b827f10923dac7fc8fe31ca61bec1c59501105a141c11b87bf000a1052075c04711ee003c3af825104b201a602f805d10a222ac437815503a9011e2da8615001e15cc3af878901b2035c02f805d0df6208c3f485790256011c12881d5108e21242ef8f231f3610042c840478b6a1bec41187e90af215dc023812b10561fec30a800f0ae61d7c92d878901ae0324031805f00ba540431385950a46346425687350bbe1d440ea827d040603ac0a0811102263b2410a8f64801f23dc3c4925b0ebe228c007806881830bfc1af406986ea0712007c13f027a04ac238806100be1854007859d0baa216c42886fb105a1efc11a85f90b2a1ddc034903d1efd01a603487390e4e20dc031805f0e6e030428382631f2e23f4209477781da03bc8ce473780d21ce439b87271e1a104c11682628b2b018c02f805d1c7e164c74342358b3a1bec41687bf10421fc430a805d0b2a165c11a8413082208a407982630eee1cdc0348db0846b20dc30a806100be017402983e5046a23f41d18e69207a2124316862907ce3f8c81c80ed09f6465a007c61508e2560442d800f10a123f6030805f07ca0e2c1d18848801f)) (q (ReplayFast.packedGroup 6 0x164c0fe403f8002057ca474037a5ba43ca00ad4970315000600a870d0001005601b806300ba12c400a8001017e1c4c2ef40158002005401f94a501b100fe01b800100c601741e09429096100de000871300023ad4211895724763ad4000835b017e0cc401b8859109a214c34585bf0fad00de01f8eb50002107c05f89572476170c02f8061074622fc2f1806100be0f1200ac001002a0362010c5b129d5005600083c1070e00041d780bf004200540b4857300020f040648eb5069a02d4031805f00ba00fc035885b113221ec49e88cd02f23e5c71f8ec9006e52cc04b87350e463e54214844a80d702fc1c5803f017e008400a816900020f040648eb5069a02d437d882910561cb43b187fb00d6212445f88671106231406b85c7202a3bfc2a480971181035e06b80c900be255c13c917f1bb24552035c03f017e00041e08eb506b60cc4031806100d6216442a8dfd1be637ec87094f30852050a035c06b007e02fc00a812b00020f040648eb5069a02d406b806100be01744ab82792bde455453b842901d6095c7b58edf035e189c0bc803708b103ae75a800106b60cc443c887121c21a7c32e94f710e9036e2d88ee6817f02fc030805d0591036638981c481871e7c97740bf879a000204cc13b1af901ae38980008007000c1c1405389ba138c78a403da8be0e1201cc1630411008e0bc84e0801f3f7c816861b205100360bb82390e61001e2979198800b025c17e40038dd21612000c00f10ba001c92d8263000a036406b800d0b8e000412880031262008c1d8803906c61024a18403980062362011c00f004200540b688c911b1000e131925b001a171c496802304c6167437d88230fd2000c000819525cd000600282630b3a008c92d800d0df620ac3b188230f3e171c001803902f2014c46183b1114e000409c81af00760df2000c00111ee0014131859d0046496c00686fb105a1efc2e38053000600e40bc88c30762229c20988230f3e194cacd919b0e66105c01f82610079014e00180390046098c2ce800d0df6208c3f492e7032e00f6031805d1b5e36cc31685931b6d00e6131859d0046496c00686fb10461e7c2e38915007a4ffc455400d91ee255c12f80d7001e032413f800300461bd4003826301b6177c0e2800d0b1200f402985670071014e031805d26de395a01ec0010006008c131859d000a23dc1d89641118900e63058593079d000600180230dea001c131800f11ee035c064806100ba00044ab827f04be39440cb8f29001b177c0b181c48003098c001800d24b6171c30a80230002167401f88f700c6018402e8039032a094c0cd8e6d007a164c3878939122a24eca748052807b017403080030072066c131862b1ce900e61318003000e00fc030803d00d602640cb80390c563fa201cc20300c218b479d821304323f0c775822f00710266030805d1ca218b473a406b84c6000c006925b0b8e1854011859d007e08dc2c989150df6208c3f48053025604ec45582a511b1014e2ff87f7236a481c2bd403d8406018c030805d1cda3f940cb862d1e7241241098219046e3f047748039822a078ca59400d80c6018402e800d007213ec27e8e6d2092066c3168fe48073018c030805d1ce241140cd85071fce18b4826400d801e035c0318061234618a4006819b1fca141c7f4400d80c6018402e8e750a0e39b2001c26311ee018c030805f00063e0c01c825f12ae003428384fb1f0e18a47c2400d80c2017c02e80031c7200fc47b803904b6098c92d825f12ae06847ba803b00d61cf43da87330f8a008c2ce800d0df6208c3f4803d1f0a14ec33f8f88807b171c031806100be3e0c2aa8f891f0219fc90392e7124d00e601182630b3a23dc00686fb105a1efc415876310521cb4030805f00ba000c71c80631f06001c101800f007e035c0648053002a3da40d4827f234618b401c86151f0a3e1c8c880f109f61ccc39a873d0a6e1d043da84db0a7619fc33b80990d463b141eb877d1ec50036030805f00ba000c71c80631f06496c00082630b3a003c01f80d70192014c4b8800d01d63da4411882b04fe468c3f487630b8e3e140d4891f01e213ec01c812f23b24ac42148576801b0004030805f00ba000c71c80631f0623dc01182630b3a00fc12f825b04a624e47ba94fd0df5000e47b802324b60004131859d007a000c006825f12ae171c49c891f0df620843f8895d0a0e165a006c003017e030c0068001007a008c37a800704c616740078005007e03ac4158763035200e4035873323360aac1c483d311ca1cc41b183e52862250a075c02324a6098a001c00d007a008c007803f01ae0324031805f000603ac4ab827f1eda0a9c89091cb11ed03ae01e800d0006000447b802324b6098c2ce803f0b8e24e448f86fb10421fc44ae82a72339000e47b802304c6167401f825b04a6086c00140c18e561bea006c03d00460004131859d00c6017c02e8e43018224e437d882d10421d943f881ab0b2e04ac283800c8183008c131859d035a1d9497a400d80be01740318e43007a001c01f88f701b20324128825b04a60034143830d063238ec71e8e4d0dae0304111403d80c6017c02e803d1c86196c725403d91ee03ac12f825304b6068401e806300be376c22b893e807b098c00280230b3a23dc37d882d0f7e1bd40038203001e00fc031805f007a) (q (ReplayFast.packedGroup 6 0x4a7c9b2882713b60882212c5bd03810a9e059830684ef168c65641c1a4fe3f5205fcbfd017e32dc0e0856704ee1094947859d08aa3ac45b59607054d115600081c1196e1154947859d19a6133c5fe827703ee02fc663890905c20b6c0198af90e12486c66c934f16d511565fe8cb704ee07c466981c10f9202fca9b8ccd0bf22a143888c4d0ace331c3878709197a336412c867b256a4d62212cbfd196e07c454280bf19a61c446268cc707ca0f64387870920ae32f466c8ccd04b219ecaf28b7e84ef2ff465b81c1251e167413b8cc316d60f845fe80bf19a6331c16d8af9269e0a9a13bccb719a6070413b80be87b71b9c1b48eb90d2d09de3ef85670bea133422541c18002334c05f8cb712122ff40e084c7084a1b94374869b26d60b843568fa904ee07d41ed8f3684ef32dc66984c7017e17cc13b844b8e1e570a212ccd3017e32dc0e0890917fa1056000950f03ea49b42639539229e154c8d88f3705be1a62200c0012a1e07dc93684c707b219a434c913507b7154c189c0a509e10a9e3848cd884ef0f7c5fe420f85b64ec4ae041c1817e1c3c38481c083c71a4c1f141c19a3e176c153417f800207c496f84cf27dd02fe65b80bf0ace0704669890917fa331c0f184c724da543c96f81df03ee05fc5428af9263a024c10783db062605d20f1c001196e02fc0e08cd719a624245fe8c9b03c632f42ad852d04ee10040f892df28621334267928f27ca47bcaec4401993632dc05f85670382334c5fe817f150a2be404b8dc707af02f4189c04f0b1109de0e081e30ab6326c66b8cbd0a5a38146638cb7017e159c4828bfd26d217bc72a87df1c2a12dc9478a8503ea08e42ce831319b2578ca7986f7104620a441587d90e5a1fec91f95a70da6563c285831b04b220720f1c70b19362ff465b8cd3038202fc0f18277150a05fc57c8097198e335c66c95e3041e077c6618b6b251e0a64aa5420f99ae32dc05f8567256a578c66c8bfd29e61bdc14c882316d61dbc10782a484ef159c20a41e3996e02fc0e08cd312122ff49b48e55251e2a142ce85cb0b9227d466c94eb16d63ac490d81e2817f2ff465b8cd307ae02fc66b8ca9197a331c20085f904ee0704263842502fe2be4542870d189a453c12c8339225a3e446f143dbaa1e131c34d936b05be0f6c28f86ed0d81109641c946684ef32f46548cb717fa336468f95e304ee4d6496a8b6b04a204ac09e88c9150910066698cb7098e24245fe926d1cfa17cc3728a8503ea1a6c9b595c1196a0b7c57c84010e1a313412c8339229e00043d686d91bc5108e09e92d4882b00040f89467099e18ccaec93ee87af32d46548cd7198e0f5c3858401996e2ff466c95e30b4609dca7992d516d604ac09e8299150a49e457c43d7998e32d46548cd719361c2c66c95e3228657121e7d4b101fa0d7a1bec3c722790aae95e93028383334c65b8bfd05560f3c2b381c1053f0df41ec950e838332dc1e785670556093414f8cbd0382335c64d855b0a5a160c65e8cd3196e2ff42e8861113ea133496f8a8523d6095c6f443cf8556093414f8cd3196e2ff405f84c706fa0f64a5a914e86fb131c82e86990c7e4802155c29f197a070466b8cd3196e2ff410d8c9b0ab614b470a82ab0fbe1f249b481f5251e0c4e2e88cb52272062c70685931bb90aae14f8bfd196e334c05f821ba4da39f4372821a817f331c6548cbd19ae326c2ad80be854f331c6548c9b088a382a14fc70b038307042ce8cb7053e4a3c654429f8382532c66c41c199b20aac65e829f16d607042fc82a7195232dc2b3960719b10a9e65b8bfd24de04ac09e8a852a0623220e0c29f16d60aac65e8cd919ae334c65b8bfd054e32a42b38e550f9249b45428c9b0ab653ac29689f51c26385465a91391c1a164c6ee81c11bfd0a9e14f8b6b0556336465b8bfd24de04ac09e8a851192108438a429f855632f466c8cd719a632dc4848bfd054e17e414f8ca906262a1438a8eaf13ea1bec2b2917e8627000490d856703e2058cb14950f193d0bf628f8610854f0aac65e8cd719a632dc1538ca90ace49b464d855b0a5a384c65b85670b1205742f142ab99b232dc155837d16d60bf46548567062632dc5fe92f902560e2e457928286fb0aac65a85f919ae0a9c6548cc717fa32dc90d856706c6336466989092bc61bdc41082a5227a4c4c3f8815d02ea165c4fa86eb02f20e545e1431781260b3c92642ab99b232dc5fe82ab16d60bf465485671caa0c4e54294eb13ea1fbca7642fd996e2ff4937812b027a04ec54289f504e22322155cbfd196e4da466b8cd31212098454282ab053e32a42b387df0f92486c93684cd099e071464d8e6f251e119c57c80bd0b96025c7988cb51b9237142c98dbc853f2ff414f8cd8855700045fe8cb726d2334c484832f054e32a42b387df0f92486c0fa83d9099a1a340e280e32b7e1c4c9dd9462854f2ff466c8cd7053f331c13bd5e3285d098e09582a484c300040f882a524d6057cb1c40bf8a5a02fa10dc4c720ba548c2f942098856116c28084ba83fb329c64c8cc483c70b840e2c0011f52473401941958dd605d600091fa8287539c0314115a82a0a6440b40eb814e315206cccbb1965035e0bc8dde819305e46eb40bf888a3822035d1710c4d018e0008e7b24d60b5c7d44061a976088a02fc21902ce05ac08e858280bb) (ReplayFast.packedGroup 6 0x1d6c7e540c18182565200ac93d002a1a1439781ad17160ec489e8c1e835b005434480bf11ca250c39783ad04060adc37880150d0a06b448e836111fa2e521b0c36107620e941d482490316045c0919586923b250c39783ad002a1a1449683b1227a396460b48e592861cbc00a8685137a0ec489e89d48e5f005434288e50f82307c1d680210e5d23de08c81fe8e5f1cbc47287c1002a1a144ea472f91ca0054344872f017d23961d68375040606b400a86850d12239465888d1142223dc2de8d0d11fa350247bc68529d62842472c0150d1202fc00a86850d1206b41d688e506ea080c47b87c70b6223f450c48f7802a1a1434481ad075a23941ba8203123a23f449883ad002a1a1434486fb105620b43b187bf143204d412a88f6923b1a2434288e512ae403437d8a05105620b409a82550ec61efc47bd2f7233a104c0d7829b053223d6187950691cb23448068ca50b96210e4218582875b0eb438981ac875b00541d6857b8d0a357a1d6c1ad002a1a144a183ad150615ec47b8a628af71a144ca85b106ea15ec54988fd15490eb600a8685243a2eb40d680150d1202fc342957b28760eb42ce87c70b62239450c43ada8760adc342957b12aa23d448e891f18ea171cabd88f50de21a1437d8821105a1fc43df83ad12ce309a1d6c25108260f941d69557036216124b3c8eb07fa0ffc22e863d289e120a4abc9e518be15ee09d86fb10461fa42bd49558d0a249c69c4949a49223222bdc57b25ed249e37d88230fd2249a4a1c8d1002a24fe34480be927b0054342893b8cf636820d6c0150cf61a140d68da09273004425741ad802a1a240d680be926353ac4f2492d970239644de49298b9e49a2493c5770c964b8a48fc6e924be17fa48ec2b70de255ec33889158dca1f5c2c4457b8c9615ea0d6c8d1002a1a140d687c1188506b600a8685035924264848d490b62288a484c5c30b522842483c30f0f9906b66c38d5f147a323c2d486fb105a1efc41a83e5035924160a88032802b366433f8d8f002a1f0461b48c18b62168c4ff472f856e0ed446640159aae1a2c05f88c111a223dc00a8a7516be00844f040159182234447b872f1a5200542d88a30802b005415b86fb104220b43f887bf120a0f9497983ad8de21b9437494c5075a11340b98598920b104c55e8255146123de15b86f106c20ec41d288f7075124064dd926e91fb171cb0992828e5f15cc2d189bb0e5d23de124818b022e45da46cc36d29b5230646c88c11b3123d62e3928e91b3366434580bf2876005446c957b1a52171c6b688e58ace49f49dd81610c51236646c921d11c923ae1b4955307bd239697f8ba091b328c434580bf11a30eec15b88cd80fa0b2200ac0151b31232e03e81570b9e502a45fc195051d030619880c0835b4974415876328760adcabd825f233a0cc4163806500ea06b42ff81732aad005661b801527920fcc33f87c1117d230e7989556917f39246b3480fa88a28c412f9258802b00546bf47c187e60ed473b477784f6379200ac0151b31161e12c919d0df63a34415882d0eee01bc3fd87bf0e66189c874916b061e1f0200acabd186e50d433f86f5002a24645ce88bf0b0e0eec40745878b0e203ea888a288b0f173c6a785a91c01005600a83bb174254445184015986e39dc1ff86f106d20adc1d4868b017e161c6ca863f0029161e73b83ff07fa1bc41b482b7075255ec0c2807d0b0e565431f94c51186203c69485cf0969161e15b957b11961b943c38587118634a2465c6f10ce2531423186be918b04f486e48c3a00e2e82460c67f1b1d22fe6918b9d200e2ad2459c6e924bd22be08c81689157133cae0400d801a463a453c36319f5228e2de8742913f0de45d4438b8716395244cc1f106c6341c0a1824d252509de13b8ca09107133c34a487d8166087a43dc5f903be1f7a43cc15d261d21d609e879890e3093c071486f8d6a1adc071403b807638b228ac6b52672145491b486d812e36fa434c3e51e95219e12b85ab1b1521960bc8f9e90bb0d0c1a780e290b70334894405da1423c0485b90ad1f3e017484b434583d20d12030c0610441216612e918690af580c9b2485586f204ac42748539cfe3fc2428c5ff0751213e94f938500d12136198806890970ac49a1484985920b14081807e908f3cc4a8c484583125462421c6e5283120fe12293f0907b57741c2472386b21c8a41cc0fd0175000600096389067000441948378002401240ec0011f51205e00095508fef0004ad847f5800258823f7c00129bd1f9e0008e6a8faf0004b0447c58002476a334c0010cd11ef600093d88f5b00047994789800236ea3c3c0010f791d9600095da8ebf000479b4751800256f23a4c00123511d0600094408e730004ab74737800255b2398c00127d51cae00095688c1f000430747238002477238fc001264d1ab600093fc868b00041a2468d8002276a1e5c0010795197600095048ca70004880465180024542316c00127e50fd600083f48c530004a3c460b80025232300c001289517fe00094888ba700045474595800246ca2c8c00127c9159600093ee8a8b0004994453b80024c8229bc0012349141600092b28a03000495d44dd80023afa1a3c001068d12ee00092548907000489a40e38002038a22ec0010a8900ce000803288b7000488544599e620e9a22ac0010166)))) (q (q (ReplayFast.packedGroup 6 0x2f1e121821703a915966598547041615944fec351002a1bd4abd80e3056a55022b2c56507ca082c1a886f519660054aa082a10df6208c41087e90f520e3c6568bd117aa57145e249d5a5f22e5a2b2c11d03d232cc105835707be159437186e708c21b543374357815a461208ec11d019e03341058cb30ab20d5c36e86c30e1e1bd403d84b5178e32742ef44d98cd612ba08ec4d9023a082c659854706a23bc427644d9841632cc08e85470e220d444ea86dd00fa1474257435386a227f49bd411d84160d44659871106a627542a586dd2af62f1c9bd8329107a0c24071952f01620d8c15281691dee0464017811d09b213b260fccd12a812f1e1a9816b002a1c4437a83d30e1e09ec53f8f2b1fbe26ec3258ff693fb441c60f49d59882082c1a889fd06c627541c249fd84161bd41a8801507a64dd21a9c20b19661c3c03e835313fa2f1a4f2c1f513c92f1e37d88230f3e34d45d493cb158d27f686889c5178e04f44fe4db383ea36cc2f986e91ded36ce0fa85f49b5f152c20c4dad99a20b1a19fc311067d367677b92929b1746f461c4d81a3d24e226a7cd251af6401c55b4d1787825292500ca010cf6249a108c54b04224702105c20b1b3a19ec6ca49279a2e249a6a4c1710705082e387820a9a832e4c6ca4d2d8b3a1bd4312807d078e57a2691c381070e057c305441988c212ba105ca19158e1c3c105400b81ee002a105c7110832310489e83c71a461cbc1e38363231a4bd453f87bf08260f941ef81df04c6082a691c7111919346628592ec9a0f16f4546483d86ca20f220ccba90832365459a934f1aea167494744199a6a10645d4457d879a418220ccac7279604f420c914d0af933962228c52868f0d1c36e4419996633942a591c114ee13d42e38729095e118c67e927d0ace106402792350c2254ea672cd35158e2ea49e587a7105a32cc2a58ef90e52494c25a4a778a9647049478a768b0f258c2c34cd7a6f60d448838309058e0b141e3933e950734b45418d80998f0f346634ccd92ce4a0a659ccb3017d331e0ab826f044657ac10e45358b7e1bec41687bf10561fec8b5825907ce0fa48ce85278c4e14d429387cc97a717e45e94cc589da527c304857485a30b447608e9b09123aa265dd4931d16121484d4cb5848e1842659c6891b2932c69878d68995b00545ee4ca9a9c6102a650c81d03e617d264fc5ad0b72342264ec37d078e4dec969838099330ad41624c758f0e19c2626c0cf06bd276e31289da983f4dcc1634bc386460b125ced2f917512d4e97c8b5296ff0d3c03b82cc95f3046c0b44ac1815613c255ac65104452a9692793bc951f0ce46fb4a85aab234742e18a049507401c5604a7799fa12aa531c3f9074528a606680e10ac1288ea7295b8943f053c2c44a1d80fa0eec1664a19851e3102506ca0929d62a5a503c59d096927fe2da8ce493fb27144f0d37924e235324e2d43d1a4126469b38b8e9183264412a8259143d1f7612c94868eef09147f94769a82215d23a3ce8d1e8a06847fe46b38aa6150c07140c1819e037c13e4015802a1c3c0604683918228346844587809612d2108c011275d03063bb8d7f01821a0c3bb89c5002a1b14643896912ca161c5188113157a1acc1f28d6d1c9230da089c5c30df620b43df882b0ff6208c3b7825f22fe189c8ce841309fa03dc11c830f0f9a1f743a3809727561da4108811303c9161e3bb896512d2271464380c10d06331c4f081930776173c03e8d570b52161c55e95f71ad927863bb8d7f0eee462c4e289e1190e34a44fe86fb24de20b409587bf129235b24fec7771aae2af4806921d174125264a48e4893c31ddc61b4927943a16d44ff40c18eee03046c74777938a030433d8927146e360c644825f13fa27845d383b127461dda4f0c0c10cf6249c4f089fd1b0628dc2e194eb158657f46b849fd9b0628dc2e186f51a624bf45d383b113b7177c700492793b619ec06083bb13c235646c185a9124e34c42e78e00924f16a433d80c10776249c89e8ba693cb20742fb49e18cf6030461d49db818226024eacd9f061127163888014937b01d425749958b9e459a4c0c67b0d1233324bdc26903d65764a1b429185221a624b6d20302d652740f58ea292cf159c3ea4957aa2e12d24aac6e50bdd250e55e8b2b012e33e249ec45b0e610d1e2a3855901c501e632880e3068e01e2498c9cd16ed24b616b8300923b0ff41ff80e2920b02c496648fd82ca2412475c5830ad21fdc2c548e58c22091c2fa47d78dca1f5c2c240a589e217bc052881c88b30da422c83de901f0914071475b8eb626d42d88b788eb7168caaf43ad93fa168c2d88a0881830054388870f018106b690c81da818306b406083ad0e5f1cbc6a685c314291cbe2d493c0875b03041d683e5002a1bc415b92db1b0a1bc415b92db0df620b43df883514711ace4078d7e875b030400a86f1056e4b6c4758c4086c3129c16440c1818206b600a86f1056e4b6c64640c1802a1bd446880c12bca16fc34493ac818323441b083e507761bd437882b72af606b406085db039606fc03983a91b1a58542ff43a58a1e577a1b0c3bb056e1bc4abd91d72aee0e8cb0d851d030e1acc07187c500ee56520d6c3bb056e40ec37888d903264b6c1c4957b07ca030403b80730f0e5354a62867108ca487c359921906d22ae490a8f9b20be) (ReplayFast.packedGroup 6 0x3342130cecb04c1050e76581429bd3042490b4de3805e52726f0c0851db52ae61ea8ab88f7b16043de4dad8622430a39cc08b0e711cae9f6872a95534fb474b4737a7da1cda356d3ed0d5921168fc884494bf2e4c56e4439887219324c7ca75131e097c5544987930e297a662c6f519670f4c6594bcb9e9e1bda541d097214211cc856499582aa2a0a401d1f929de0632141c0791a362f2c501825f01b5082e03c8a8903822a42020ccc5132a0dd403c86f51882229c89e82a50416200c0b180b300d20d4415d8715075a2c342f0903520a20a0c0204803900636b26eec0ab1e5d327631a84f4900726541058c41054a229c1b1928100f24c4c0b28787100623f46ee870f1939377645386f50e2a55ac6ba420b932a3104940820b114e487444c8d749baf10dc3708674841736b44ca8c41054a229c940807902c6375c1058c9c853b4e449ce409f86120c1c1a182ea8083136c176820301663c64020829d013d376e25d821c9b974cfc1844995998a26543888dca9bb3110c2208bfe9b9726543878dca9baf371c05f80790dee3654411944319fd371e6e380be9b9701e4620828f1939372603e8a82932b369c4ca8dc586fa31024cac9951b8a310405f8dc70e2601e437b882d0f7e2cd46ca8a39191a19dc5c98255158d371e2d685c5142937164ca86f527ce178c620828f06c633ec6deca7f04f637aa6a0c8fd070d33461b288fd0b112656668947d19a226546208a0f1a8136ee69a85a31ab536de2ef90b299a32654668837d1b5b34d451c8ac71cb2356a6c9cd0b02f2280a6c5d57d095d33464ca8cc519a134b61e3860b0701334603c8a71182a228c4e94cc5878e32ca4cac039132912f625e93f4932b26541e08cb380f2380a555c3c10dd20e024cacc41196648748b285c7132a307c2c380791b96377c5558ac6996731048b28079193b09ec5108dec983f171c2a4928f095612d467e8bcd8e5213ba5d1cd9320fd082e1b185c7204e082c2c148038562200a031c8c924ee094405686210bf2018a5cec4611b192a76a22944895070f34137946a94231904230856d2a6525ee065897a836b01f413885d51eba077495381b4927724ec6cc49fd83e24a4a2ccc1790b3126560c691f90ad616124b7c3c1069a229c1c092d3060125b60ac927a90970f1c418c34d20c1200e16b82928417082c22d47c78f8e34342de8a108acb200c2b28b7c900716d49c347658b522a72331cba9158e34d48068d5a8acb16d49c0455995062e8a2aac6e10dca4fd2105c2d71095047600a8bcd0d0a2f2205bc5130d7d01e603c8da70d0a365203cc0790aaa00e400a8cb3041602dc1a8937b06a6152c08e91c08aab32cc10583510dea005405b871119a11366186950688331bcc08d41af880609ec12740b780f2082c659801506a202dc2a58a770e2216742e79365083200f409584d91b5a019437d882b0ec629cc4eb81ab035e09545de44d9996601e405b8a77041610642a5803d0b0204ac989937b09ea02c41a886dd26ca173c2ce87110e1e55ec1b182d70cc600cc16386fb293e0194415876314fe06bc50d4419996602dc2a594d904160d448e08ef12af613d405580e301620054388870f0dea307c2ba8cc50b223bda05bc20b06a201e405b918508324dec6d692d324a223ca20cc20b19660d4405b8711002a1bd460f40b780f202dc8af8079041602dc1ab83512af60c0416b845b0b121c7c095859d173902de659820b016e0d4403c957b09b24dec1b1902726260c2416b803311e6106226cc20b06a202dc36e8cb30e2201e400a86f52a824dd4335899507a502de1058cb3016e13622a3c5cf0b0502de388820b196615641a880790a8e0d8c813830924a202da2a3c20b1966151c2ac870f00f255ec2aa8357122a27f436a85650e070b5c158836f05251596abd862d08b6118421b938f2b4515566598079041615641a880150dea4dd418483d31b3e4f4208ec6dd1de2460a03cc0791966047410584d58a964d9203cc20b0aaa1c4426a8079023a0054abd835106ae4dec36e83092306037c4188d8b12da330c4b782a48aab32cc2a385590aaa135403c820b023a00541a8947d26f6441c1638565186e1ac633d8c3a8acb2804abd8565054a3734381812b02861bec41187e90d6234a433d8d308d63562c6a144d5841632cc26a85470d62200a26ac015041613543888765080601e408e8cb32af60d44387947d26f653646d6830925a60bac03d8385005a038c0958217284a34b437a818d0bbe1bec12784ab104617e422687e90fe615e4688476589aa082c37a811d00f21c3cabd8cb328fa4dec15282d7007e11842ef84aa8acb330c75881e91b9a038a26ac079041632cc26c88a709a913661a8937b1b5a3d6c25286d50ce51356659820b023a01e49bd80152af6226415282d709aa1d9401f84610daa19bc370843680f3082c08e8cb3002a1bd4abd83510aca033406580cf0ab201ec1ae80790e220f4c16584d9291515961058cb306a2005437a87110aca33424b6c06303e2147c75c918307c1159610583510e2232cc00a86f5183e15946ba811d04160d4436e86b12af6536407181e90e220d5c6598063193a09047ac821d095e01f44b645658e2232cc10585650dea00541a88cd1aa8232b68838300993b36cc4fe45658aca1c3c4e2c9c50b6a4e5a2b2c5651881)) (q (ReplayFast.packedGroup 6 0x35a45e9814081f301e437c88210f52544c41587fb25d622545908a4d200e096458493d115ee4efc94a853480c701e437c88230f3e063c56e40459906018c024804517e6050c62e807918d2168ca1740459906018c03c8c7b01f231740228bf281f3320c03180f90091050e43c8c7281f345945f94063800e2bb403c92eb1751001e0248dc5000d01162da942e800f018c0038049008a198c03c8ba90f3204ac9e8814301f201e437c88210f52544c41587fb10461dbc1768145017e49946168259252a1a820a2cba9017e499403c95850f3204ac82d86f910421ea4b038567120a0a0a0a1c0790f3204ac0a14045975201e453c804510ea3172022c0790f3204ac9e88c4b18d216b4b03856718e5001e03c86f91046001c024864f0fd2011466e8c07054a04acac58ce6808b01e437c8823000e0124327880706fa30549818c32800f018c331800700f21be4411879f17520de409580f90091001e0318c8d00f21be4411879f17520de48bd804510421ea4a89882d0f7e20ac3fd8807036a051498d93cb1246346c6928d0b04b245ac32682970b5205ec310862707ce17ec0038cdc828b43440a241b580f21be4411879f17520de409581b524fa33aa0dac0790df2208c3cf8ba906f204ac0a1927d00f21be4411879f26360de48bd804510421ea4a89882d0f7e20ac3fd88071a7e358c6b489450b5205ec12c916b21d2193414b862707ce17ec003c43b000d050e93e8aa280c7012403c8c8d0df2208c416879f0f7e050c031885517521fe494f82710166088444f81b524f2452461641b5816645246b14063836a012403180790df2208c3cf81431f6e301c0f88cea836b018c02480790df2208c3cf81431f6e096c03c86f9104601243cf81430fd206d489f889f0aee243e21f80be913f50ac60a41438256055444f4063924a24b467389ff00f21be441187e919de4a740958cef121e01e437c882b0ff6050c0318c06925b01e437c88230fd224944968d472b8a35ea496c0790df220ac3fd88230fd216d4b02895f1aa24a740958c3300c635a2492c0790df220ac3fd8049125a249468d8d0b0b52264c5d4815512b9264e2d4892500f21be441587fb10461e7c1bc812b12bb344c0318c14925b53040248157125a16749418d74925b01e437c882b0ff631046ba80631b09206e29695a72b1e39943699515062208b440d48778b72070242bd22d1a91200e69485a31aad1fe6acb815d20b6334494c929f03a6162a3e5cbf70b5a303a35ecd0d0b5a3292351d0e924e63eea13bcc9f04ed165e0ab901d0b2e1fda0bdc3e902f60e42350d23d0a69197e06380d306bd193e0ae83c7070d165e1b782d70aff0f8c9c895d686770d44496425b82ae03e2024c33b0092167412d8a0e889304ac3cc433b809216c46ad4295936a16d44dc428388b61ba465982d7054247441ee428184ae2ba2131c25514f5094e89b85748417215c034418f9d2a30ca0a2c20b156d050e03c8d631ad25814675412f938e1af450240db88f23a42024c04917c1035e21f85768093331402080d70092050c09780db028a27c45198a2b0886113a0a2c6f50bc201e40978179047a285a097c079285e307206dccc50092035c03c86f71046050c3f480db1006274a06dc0d7198a010403c86f710462084024814308e2063c41687bf0fe220a439687e906ea438c0bc895d0b2e016c283826301b62adc55f8877149a264c562927f06764b0412986a3224a442206dcd9500f21bdc41087f102f225742cb850700b6208c3f490e3105a1efc415876310521cb44038a5f172630e461e88e70c9a46ec351867706724424a0a833b08920a5406d8253082256dc097814484c701e466280d70f95063e03c86f710461fa44f18c691906438c53c8b9317e5050e03c8d25140631746858c1517260a94548812b0501012666280d700f21bdc41187e90092050c0c78caf1aa2110c2bf82631839063e06b8049028601e437b88230fd2063c4f890591455063e06b8cc5008201240a186f50bc201e437b882110461fa48718179031e2a020a1c6f50bc201e45018d93047a3832024cd5b1472035c662804100f21bdc0a1804910421fc441187e921c605e42cb85f90c9e063c55b820b1326094451085490c79063e03c8283054e063c7de464f8dea177c563828308af02cc58642838fd201e4ac5812b054a30cc93f8c06809311c403c86f710561d8c414872d0ff2208c4038d251246280c6858d2b182a0a9409582830e1e34cc351963b0c9e012406d84570d42197a0a1c8210fe2208c3f48c5d177a278c63490e314f2165c5f985f9028631ca706c6f50bc2280c50b8d0a831f06340c792a7235a048401680dd2991381618f82b894e3029c0714803a69a0a923e5c17910061f2c6cb8fbc8f9705e43e588031f7a47f41c248038dea1c3c2ef47cb90063e7a11ecfbd031e47f43e5823d1ebe3aec0d09016942f285c3e5945c827f063c95391f9019608f409f4a17a8ba063c8fc823d0e8d261e1e98e0292074e0c4c3425ba51e285a06dc17901b606ac129825b1205264e03c89931c0a29c2659c45b05ae4d0a54dc18d031e0484a504a8195021fc44c98abf1536114c2cc4a7b94f6097c55740d78dea32cc06b8be0931f263c99b8fd318f13826235842f0b05381613180da81af4c4c0c68a391ab601e406b4cd18dd2) (q (ReplayFast.packedGroup 6 0x2c2a0e3c1030082212cac18cfb0dc61ba4020896d1a5a1914017810300fa0f0494b842d099e132c0ff8609157e12c40e381b715552afe20f90609557406c127872280831c4c0204a959a0a366c69d91611595284e11b8fcc942349f46154a058c8a264c89d86c092f7131434d496f8fbe30aa478c5170d3121b62ca84ec8d3b191434e466da84217c21d7c6e108c219b421b84ab00f60eba336c2cb0cda12c242ac4ab1e12227a3f9cb3b0ea72b2c42a886d1a091b3639494ab09e919fe342867f1acd124e748900103363e7a247cd771ae219e46b6447f8cfe1a146c743af898a1582020c7110fe60f041c383810dc61b9c1b283af2b06124c5e7810300ea01ec3868367227a0104162847f1a2e01a4825830104323d6c8838427140614541268561038a177c31290b3215241bc3668d7688ff0f04162838707021b8c3738365075e560c2498bcf02061ba423f896f08c20c041d5d345086d01063f983c1070e0e0437186e706ca0ebcac18493179e040c03d86e9227a123c162804107560ae4af680dd01c2109c30887530be10eae37482b508c24e3c508897b01c62a5428f85ee80830f0489e87f3058a3a9c081848f1a2e0e0438686250bbe0ebc249807506ca0d9c02082b9140a3102020c3c1227a0b14753838707021b8c3738365075e560c5e7810300f61c341b38461271e284ca7188f10082109c1d58ee51675284e501933904d2109c7238a13043e1314025448f82060f041c086e30fe60e1c3738365075e560c2498bcf00ea01ec374913d091e48342c18933086e0b1423f8a7994be4fd23f9ca791a2e0f0438687f30bbe189485980791b511fce08183c10702124c1c386e30dce0d94ac18bcf0fe644f41a4834d15470b8c4dc4a9f8022132c2b084aa94f30f04081849300ea0e041c3920d0dd2160c08183c10702124c1c386e30dce0d94ac18bcf227a1ba403d8933086e310452fc4cf18551fce2308a5e89270f04acc83c1059a0f041a483af0926040c1e083810e1a0d2489e8365069a0b8c37382c90fe6177c258866b12bb1a5c62047f387820ebc1a4849307020d9437386e92b06040c6a08461095e4e3c21b80b70a261314968449980fe01341c3449387020b241b282b8891f45143f9842688ff57b423f82b883433cd40d08f26891b123c4ae8499091a124c74f49239c5e3c0c9a88922892b29e4725448f92ba125424784871d6d1256752849521ad27c6276928905a1040e081840b87820e1a081c3c113e2040c0aa815f228201fc06680cb06b2109c1d7913d081527c638689f10e26176c75785e293e31c3408182350e26347c54f8103046a1c4c68f871113e2156c89c850f09e602a42b14a9f817e25764ae8a9f0912122c75d4a9f9d66124487b4a918db60b32540ce5f1c9529e67dc848b1f5928ce374856911fa0e12081c1031d5e2aac389870d2a8928be79883a293a744e44e94a1794761a1c517490587021ba42c143c3935e03661e180d888ff249421343c3a7ce2412081c47f07820e1c1c086e7009a0f0c3718af903961c341d7913d2282040c388958306ca2f3c50b9139098a132c267855f017e1c4c68f8a3294bf0af46c64a17942e0f041c086e707861b8c89e86e9252d285e1e0838708fe0e04373804d07861b8c57c83af227a450408187110e26412c4798a17144213b2519cd771ea61a1c3458d9a944302442628d2c942f158c06a85130e7e34b2509c3f522a61a6a4f1d139257e582c34a447f88fe0f04166447f878211fc1e1834d107a0e0489e83870dce52bc906801d13c61c342f089a313e1278e89c93b30d39271e7dc8fad09c63b4a23fc71107820b344b683af2b0611fc30583650dce0f0489e83c3069a0d24a5782c90e1a0ae405f89e30e26271c3b091390cd61a72507d1390a6928161968992940721bc15a92370996038a4f8ce2f017d278e38985da93a74afc34e49c78ab632ac39f4197832e3aea4dcd5bf0d2d0ca619482e2936b264c89195bf0c8a44ea4c9c6970d3202440ba495fa2820e1a4aed0db21a6125c75043c38e220f0a350d2bf086d0f0e1e18c6b0e1a1784667895c87871c4c1e186a10e1a176c4af4197832e3d7a4afcccf216525761e090b2847b436c75d8e2f091654b487b4197832e08f24a2c02f003a05a2496d20d070d249606680dd04f1040e06680cb0206102c80d48f1865e32a2168c2d111e1248e7818eac85070a0c491849709123a12491ce910916425a482c9050b82169c5094905944a16bc6a5489f974643fc84086cb21ed22562c990a290f31b9c21b46638cc6424a42aca3f1b12095c56547f99426352c12b8a9e8fe703848d047878212158232dd0a3207e196c85d46a18d4232bc651859f19711a8635090410b42351a350cfb31a35198e74684792139193e067846c8a6b32ec5414283a15a3a2c2489090836b058493e418fa89e18f20a2c1f128ce587c40e81438976576207cd2ad0f0e1cc2003c00717c1018e2dc92fa809317e43f94045825649f2003c0491b8a01e437c88230f3e001c0248ba90f3204ac022806301f22adc9e58cb11a4903e603c879902561be4411879f25d629349e58b09261e2c6a031c06300f21e640958271119235a403c939a808b012400380451752018c03c879902561be441687bf10461e7c14780f9156e2ca46bd8259279619dc6928d911aa2) (ReplayFast.packedGroup 6 0x24b237fc13f00623af400e8848875f02442168d22827f000c09f83af18824c144138d23097b19141e5c2e912f50ebe09f83af0e12000c020813f0122348c2628ba2875f000c0488d23098a130c35c834b0dda12f20aac5ef0bea147c65a413f875e04fc00186ff25924a640aa86e90dce10dc9f183ca8dff04fc37f80028e9717d461546ff8702010437486e7086e4fa4691465d819a033c36044b38d7205d434780d314090ebe001947d075e0e041b2834b06a24deca5f91a6875f12cc025804100060ebc09f865d09561b6437f47458c82375a37fc041046a0e0416286e90dc61b9c7539297086e18940038d231dca226a259c041075e197425986d9059919765fe89230abb2c6c1be42099c220824707449f86460d7a244c4ab0a2619721d7c003294a177a09fc00328fa0e0437183af0e9604fc1c380030122348c0188745294a1464020840323f2127c1838301014e086410b834310e10ebe09f80030122348c018874526f60d2a09fc0030122348ca52801d0a3229840208403091210d409f86ff075e1c2489886c12246033406e8a29065a09fc25589ef0aba2b121d7c6f30c22310436c86ab075e156a37fc6ff0bbd1846255837d017d122628c84890c2212ac36a865d8ac201ec2584611891214645fe855d86fa15740828922893f14642ef86110c121c2426794e28913000ca52804109121b642ee84a90599122600180911a465294017851914c201042ee85df0e1212bc03d804b09121b0435c80dd099e09fc80f44898006024469186e314f106ae37b882b0ec606aa23dcef70c210e0e24f87d10ded0df61c190c506fa435c23d90ca890f18d41684475817e347c1c1c3831ea50eae49180be87074044869847d218d0df6243847521cd03262678436800703241be800285d7122405f400381924b24001838106ca28b4385865d1855000e064800307020d941c392c907560e0c17580cd01ba03846cf90aa87570324964800307060e1c1c086e90dc61b9c51695851a5a0eac383838106ca0e1c0e5880a875744c49e681cb05920eac89c91150d29288615e961a925b10b422f89ec8707558c180415d88c227b20accc37188a30645e98689088638ca0a4cabb165e349a001c0c9000605646204003986e000c064807d029224b41c0400387061c2c06483830006288405f815d17a731142dc8c1882932884020814922622f3a510c0c9070601042eb8149179d000e2e5800282bb3764705400382ba000a0a4c0c925920e1c1c0814914410e0e1c18c40925b0d9440544bd8c8233f425e480b859a381416443838192202c1c18159870e0e040ac86e90dc61b9c496480b945a03242ec87070dc60e021c1c383145a2ff461b8bdb22622b745e9880b0fda30642d98c3097b728b45fe80c917b60e1c1c0814902b2072c1b2913b0e12119c2ad82d097c3191489c842f252d2f6e00e802f01920e04510c6e914412ef675386728cbb071cab880270cb90ca634d83290d292cbe21f844319ed2aee220844319c128b61c080c9070e05640a48c4500821ba40038a2198564e5404884cf1a5924b6510929687075424064d13d01910c7e3858d788193275c064870b188a0e0c064831f070e24b403a91f9145a3b1c31d84b4945b03241c183870e1e0c7c496807523f230dc31c8a2c952353cc621440b8816588a516c493144b1a14621495f8af2282247bc25704aa31fa064c041070e44f48fc89d704f629fc61080c9176506be8fc88f70c1206ba482c45b25e523be309863c90af30dc3588c44909719141e094768ea7289412c89e6863f0c7c4824499a51e30aa18fc38106ca44f41c383830b8e173418f834b06a24decabf82c526ea23f47ad84c523810d2e0208714863f0e0c1a584a915220b34085831e869744f41c383830b8e17341c0836502ca4c4c1a58729093213d43a98ea7057a1b7419682b920ae31023a9c38106ca44f402082c5295e1b5c4c980070ea512661c180410b8e173438a434b870e0e0c1c083650696031c06688fd095e0b2423082b886970e0c89e838106ca0c7c25782c9059a0d2c15c846111de350218fc04105920b3418f835e87070e0c24c8071125a212c1c1895f0932041442b863d019e032c947861290af215c5f04a17915e4a4a42bd13d10ad13865168a168047008c68284e112de1a1c7f78c8504aa2aea4b7cbe302f23572011c6890d1633d45ed80231aa5215e1c184990196215c425862b12dd0e0e89e838292eb001c4ba4383977a0e0c5978d97033e275a5dec0bf177a25145978bf317ef47844914bf3817e2cbc2464be190961c2c2f04bd39bb219325e7c0071b5128b6345868914592ef65978904976b4e546154ba3800e3112597c84b017e18d4141484bab06212a58dc1050931212e89e884a96134a0c615484b909631023a9c27b0ea62b7a57bc0e1189911fe1b1860b05d211fa56ecc3b0cfa30da563d0572a6e1aac8124ac5878a3d545da4abfa9221a52555ccb7091e2a0a4cac0dd01960d7a4b6c1fb2525259e0c4919307bd212e4258387241a0134020913d04f647e42ee893b9d8e275a425c381070e0d9489e88fd109630aa453c679165d212e267896688ff1b9c4bd860a80831c4c4538040838f55c4a6e803280833104020837d038d102e23f893a878321bc33941c7a43a0104081807d132a071c20541ff8aee)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x118425a85c702b2453c2ce8003078e0dfc4b3812b07920e0c33282c7277211a437e88230fd24b541be447fa8c648821c1c003078e008c616834b08c212d42e3815921f2013c8a783c906fe259c1c184699a0a2a044e3438380460d2c6168461096a171c0ac8003078e43e4027914f0b3a0dfc4b386fd10461fa40958ed106fb14744af415980060dfc02091330cca0b1c4ca8ac480a735fc0358c86807b18946de4023807a000c1e48023078e014c0ac80bf054a00e455d415982be583c03f80cf02c602fc23685e106f9014e01e803900060f2401180bf078e2cbca9685e1124500f600183c900822f3c05f803d00060f2401183c712320a943268159186e1104502403d80060f2401183c700820dfc01e804d2c1e01fc06380cb019e014c05f42f182ea51da029c46d06fa014c98981750de653ea029ca17109100f6001837f0792008c1a5804100a60aec883803d009e0c0405f80bd199227c201ed10712320c1417880bf220e00f41c182d10abe0f7456f4383a20e582c4e9431d81c20ae2029c00306fe0f240118041058e014c04593b905fe0d0c14e89b9017e191432388fd1091014e00183c900460b1c1bf834b078e010418e830705b202fc01e80530c6a0b442f0931302ca1bcc09f431d817e00f402984870c9e4a2424f835f01c20c7434e846880a7248c246850f2a3900f664e84f32512248a011c34b00060f1c1e48041007a4cfc16082bf0046014c003838304460e1413a86e30dce01fc00e93ce87074cfc026960f02c601fca7293a913461784277889f19aa340426f8d3680a74cfc0298223070a4f8c135827510de586a029d33f009a45041bf960f02c6053403f821f0bc218f405f917d06fa4cd491b8661085e2c542b840238082000c1e483c7069600f416082bf179e4cfc1848023054a0e143718d8d0c7e2f849e74023a67e0194026914106fe583c03f80c70196008c05f80cf0196014c1c1859d0b0232745ed86730d3e2c6c6224383a51e23ba029c5e1128a119c1be4023a31218fcaf89293115e575c08c88fd11f6071498e84cf0bf223f431f847f086e11343308053017e366c68284410046271caa4896e80a7167405f80530047008c27040538df620843f8849d0706014c67489f90b362f1258dcc0d006e310a429c63f05625862333c003079236a201ec03d0aab000c02083c9179d065e085922128260d7a01ec03d0072000c1e383c9017e15545fb85e11346275c6228b1b032d155600183c9007a00e405f83c706fe2fcc2aa4495947e2cec6d584951921155600183c9007a00e460344958672214a01ec03d0cce0d2c5d193150dc21b942b491e10aaa144c337403d817e2e8c01e8003078e47e43338bbf0792333c54084949873038421893928ccf2efc00183c9188a18fc1a58ba325020d8c33386350b1611fc61ac2b12be130b61b192810c7e1c6492382db069e4e444374667974602fc1b1863f091a0b4489c866729f52e8e00183c9177e2e8c6224c0f86120aecad54ba397460a92603c3c7165e02fa5dfcbbf007a01040038003079202fc1e3815917ef000c1e383c906c62cbc5f9c5e11246143c89c95df0ccf199c91b4be3858e1b643394bdba2722f4e3309236977f000c1bf8041000e2e8c05f834b177e18d449185830a1e1b84aef4bbf8c7e123416885812272198434a4ba380060f1c1e485e1017e2cbc4a28bf6965f17842464a3b816200ca4b7c96f14752a066b08a3f02f22f9a2afd4630862157a4cbc04f19911d4e3a98996834306845408e3496371a2c3448c3495bb4a0447e82a48697000c1e4834a958b575c9494abf94fe37aa548ca9118892aee56e8c19186e110c326cc4513ae30dc32685c522312a4637b8823100e30ec61b952b181929e60b2890494bf4b5462244b38c8e12ca516cc3715223112510d4b106bd11fe0b2871e82b329cc60c847f02b115762ae82cc940b30acaf08c0c92eb489c276489b818243ba43cd35309e5212609581588abb4ee41af810b09e912ce0ba84b3011e264a23fc13713ad0e060c881d4827f487c89d90ce805720742f84003827e1c3c89e8c410702000c01586e72af2348c00e836706ca04fc61581c5099e18144f6446586ce018423f94050172032c202402ba27a00aa1c3c4c50a9213b2015c381000651f409f870b000601040158d23241225d2015c387003a00ac1b3818d06ca04fc38580030082058c2ae846108ca268c2f0884913ae3af415a84bb11362884763455d98824e3c6c6832d0006058c01583670dd204fc38586b50976157443c807b13df038c49dd5d5185524b61d68c449137100c7aa89d72166311461b8c210d0a51745df487986ce3634001813f271e0cb401586b50976063449d83671b1a000c0b1813f0e164e3c196802b0d6a12ec2ae88718c6a12ba2aec18d017e17844eb855d1d8d04fe89e813e8dff07c42b684cf0be914766718bd11a2205e44e3443181c24b2a0aad26f1a2904fe0018041027e05521d7d45523dd05763748878827f310409f864514be1a5209fc003008204fc0aacd232b264fa209fc003027e0ebc01884311d7a05546208abf06a20b120aac13f000614740aa815d0d721afc1918c9882bb10c41d7851d02ba147423694a5226251f42ee4155800604fc21783af00821bfc00381551af11bfe001947d027e10c437f87d188c2) (ReplayFast.packedGroup 6 0x1bec41187e9260230320c6c069054e02cc15d95ab09e502863428d768093047401c803d023a4f8c1c286e9004618fc02480a10c1611840648464814300f408e93e303420e14374804900060f241e3818d0d6e1ad42ef84bb044602844f741a1807a0e140118003034201d415f8b9d0c150686011803d00920e141b28041031a12c425a8ebd0db20b1a0c6c6e3026d047601e83850dd2162408e803d070a0d9c3748c2d000608240c682bb0602185c5da418d8376047400183c9078e177c31c803d070a0d9c0c68023185a36342538c4513ae30dc51281a0841306ec08e8023007a0e14371836706ca30b4904863f00060f241e386712c62177c0c682bf006618e414989d7186e306426f81a1088a300a0ddc0230006082416e8003078e047401e838506ce008c0c6820907920d9461692090c7e3634230803300ea0b1c496834b0c2e0c1c25a8f250c7606ea1a5c69b05fe0142149c0b100a1082600183c9023a00f41c283670dc630b431f8023078e19c491b818d05760afc18484b51e4a18ec49681bb9c62275a08ec02300060f24020811d09c200f408e8049161104de31f86971d4e19c208ec00307920f1c024811d0b3a31144eb8c3714e6306426f8a2d026e192c96a411d85260104024802300060f1c1e481bb0b0e24b408e82bb1d4e125208ec587125a1954238834b0582047425284950c2e082208ec4ab089a31144eb8a73183204dc08e434b858e1b6425a41bb8526008c00181bb05bb0afc33584b08377008c31f803d0092010416e81bb17c61ca498e8c2a85bb18fc1e592091e3a1eb2149c63f0d2e012401e8ea72c360e12127c10b1441073e31f936b185506ee252854d14420b1a024c2a5007b000c1e383c900820dfc01e8163009248246168853080600fc8fc81bb0bbe18e431581cf05760c2410b80a7049e280a0e7c03d00060f241e3837f02be012442981630376177c904814d0c56071431c8635004600fc23091f9008230b420186730d6e1ad42e9824f042e0c2416084ae8377008c01e80492412000c1bf8853007e1184616863f03760b0415f8309060219cc33a82170c2e1b843a541bb804600f4024920900060dfc429803f08c212c2024c1cf00060f2401e816306fe18fc0118041078e01240dd807b057e012c25484a71b1619cc2ef86e1052630acaea94e107810a4e9409465229621ba0ddc049007a000c01183c7079206ec158849d02c612bc31a85de837700f400183c90092008c1bf81bb0b3a12bc230829302c631149be8c1885274a041a5803e8093073c01e800306fe008c1e383c9008211742ab807b05820afc02496110ce61224abd863f06f9012602584ab08c2118cabd81630c7e00fc14982dd01c60124330913303d61c5425d821e8093113431f86710dc2012431295d5090d012644f8d5f188a30ac024949a8aaf12d40dd82b1096212762308ebd267600fa0ddc041058e2f8c36c810b08c24cec0dd803e88bb00f4001837f00464a041a5803f08c2117424cc2bf09611176011803d2502000c1bf834b007e11840af863f02c601041e483c70ce619d4370845d17c601ec425874503d2185ca9e445d88c212aa0e7c03d00060dfc31f8023079201049048715070e00fc15895f1039d0df633a83c10dc224ea0e7c54902b3453c615403d8006008c1e48041007a1384011800306fe056415f803d0792073c24c9281069629e456e8461091219ca0e7c04108ba13b427a9209098a166c394403d8006056415f82c1004601ec03a837f02560f1c1e480412bba05a44578027093a23cc184837d007a584433983c10d6e073c171892d092b3b9456f41cf839e0eb41c1437d804e04ac2ce8933078212540e7cef726d20df201ec03d125a12ac226812b0abd00f694983df1dee073c31e803c893b008c0ac807500060f1c0b480270c7e2be437088af10820afc03d83c90082543c24e85232c2212a42a483c104f61894304824f07ca014e13d8a7f202e5744029449d80060f1c31f802302b201d457c86e1115e543c160807b079212746168c2a893b05a405a8b0d0bbe189442a8d7682b3000c1bf80230792010424e815908ba16642ab459b90a623f22ccc04100060f2401184e102b1155e02084b108c2118c2cc8557241223f442981bb8c7e0ac414982dd037516669688561058e031c15888fc82b3000c1e383c902b204ac2cc859d188a1bec41187e913ae30649738c208b33000c1e483c70046056409584b1089a24b42afcc45023b047470c451d988a275c2d88c20893b000c24e804100460f2425a84e18b8e1c5226fcc1918424d9c622449d80060f240ac812b004612d42ce8495892a311437d88230fd215e46098685182d125652f8c18890f44cc3068bd288bb152438a434b8c7e30d20acc0230696056443884b086fb05541c142078af234520acc0230696185400183c706fe259c616928107920104226846102b2148c2a481970946258c16382b1056a199453c845d226643e4ad081f5006a0f9411f820706fa0e0c234c6830d0a1f1a1bec12b023a1252103c2070f2227643dd87c715e5081e7ee8ebb1f7a405c78c82071c5905660118461089a0d2c616812b0082000c1e483c7096a16742e38159229e0df408e8383947e2b2c59d8c9104aa2a5208ec6fb104620843f487f112be15e408e85991a210df661680230696)) (q (ReplayFast.packedGroup 6 0x65e01984cf0cd105a64c9808f02ea220c01941658b5a350a0aad0fb0d79054663685a318c5010612f80408093147c4f640238762008a020c255149500fe2968450807b097c12a8ab08047008c387804100060f245e780030792010401e80230d8a0f1c01f8351009231144eb8bf51862097c2e182ed11da23a45d983e707d244848ce882b0ff605445398069181a189c29785250f99054612f85c30a4e044a024c049007a30c2024c003079200f46228003008200f41e3872f00922fd201fc0030792010401e8023078e00fc0a88adf1862275c62285c317ea097c5d988ed11d20fa437d919d10560cc43fd86210c4e13f429183330dba1de4355860310ae05e44228dde82a3000c1e48151007a31120a8c03f00060f241e381510b3a08d431241518006010401e83c717ea30c4024c6fb105a1efc209825f13ad00fe00183c9008200f401183c7007e311402484710d8a275c5398c3117ea23b4474811280932b1c62280bf185630dc3448a910b3a4a3c88f403f804600fc108804880a723dc0af825f15610126024803f007a578401e8003079202fc1e38aba809300f4615403f804600f400183c70082415ca9b86ab24122b1c75384c1098e152c1ae961b29ae038c0d78384807b01040248293000e000c94083c902aa0124011803f06a6012401e82a52502014c47e803f06c6008c00183c902a20b748e041518092008c01f8cd680a70124152802306a20c24027803d052600fc00183c7079225140b48649083101262aa80490072008c3878003078e0f24312804900060f2402082611af2010402482610df6208c3f482a50256081a024c03f00060f1c020805302a20d8ca5180df1872146428f802d009220f20a8c16502a20a920b2c2a500461c3c00183c70792010413d820902ca551c3f941658082008c0b2805306c61abc14e8691007e441c2a586d7032d08260208003078e09ec011816500a600fc1b19281057e280410442bf82561abc14e869105c2441c17286fb0662208c16387e900ea01ec3af8ef713ca081a0cbcbcd058d0596011870f054a000c1e483c7008209ec029836300461abc14e8691007e441c0b295470fe6251499e812b0bca447c1728331058e583c23a416582ca0b1c65593b909dd0596394960f09dd014e020800307922f3c00183c90082008c0b2870f06c60f1c1528151057e01d474c88af0a4652ac1ef83e50c4a014a0a8c03f0082000c1e48151032d0afe152812b0082000c1e3802302ca1c3c13d83c9007e0d8c41e8ff5058e0cc49dc82bf0b3a3be43f982e58df6208c3f48a7f0af2467463142bf82ca000c1e3803f054a25148ca416580060f240208bcf0006008c15f870f02c90afe74c960f0549059600183c9007e0d8c94082a5057e4c4c0b2899302ea0b8434a88fd05bb1bcc21a42bf854a000c1e4803f078e25142f2824988d60eaa0afc9e711ee29f20aac8991af100fe020803f02a9047606e82e5272100fe0118003078e0f2402086ab21be057c387835d054a00fc13d8249023a059405a8ef90fe504760018023007e09241e480410e1e0f1c1b1818d0bbe189408e403f8006008c355815f054a1c3c1b183c70792494401f85df08c21264339424980461aac0af800300821c3c1ae9537096e415c17090df25020f1c152824902ca23f405a8ef908c219cc15d82bf0dba12c4291859d0df6208c41587d90ff629fc3138b2719e2139455942498082008c3878003078e09ec1e485df0c4a2afa0afc00307920f1c01186ab2a6e4ea415d870f20ae0b840af85e5223e0a9486f86dd250e0afc362804105ba098401f842d04910b7613d8a7f1fc2405c80c8ff11dc6396c80482f5067d09264918cb682bf4a04519954482ab001c333403d85ae00f2011c04100060f240118bce807b0d8c020829d06860c02011c03d02aa008c00183c9008230ac2b392f30e2900f60aa8003079231140af80030792055401e83c70816310c37c88290e5a275c60c8c370b7a0704606820b0e8629ca0afc003079205540af8c44834307bc0ba415f80060f240aa803d0082102c37c88231052201c3968c2b15be310c60c8bf5186e44249818523229e30320aac29302aa00e4020829302aa098400183c9034235e201fc363250201040af814d007e05d4124426186c607c46ce826083430a9401e829302aa0d8c94080230082000c1e483c70256057c0a68175049200fc6b682dd0df2208c4038715070e068468a42f193f22824b028a2685bb19fc6b7867b1ad50a4e1b1804103770b6c38c83430539055601e81550376054693e856724360d8c9408003079205441784249abe20b84156829c837705540208003007a0f24152819786c64a040a8816512da05d49c882e1037505560aa82a4831b0624949824907bd05561b1803d0046000c1e383c9008257747fa8293031a065c0aa8382832f57747fa8945058e065c23f83dd05be0d7c9ae84ae82ab04ac03a8169115e4a4c77b9369075a05520c6c00306c60f1c0208549031a22bc94983df07c6032c06f89951dee14ec16386cd0c790a4e01e8003078e0f24020827b0816082653f8dec8377116ca3b41a1a5aa4c0c2de89f8831b013c586403d8082000c1e4803d179d047613d8a7f15023dba024c7c912d900f6001811d007a012461683850dc606341e483c70072311461b8c19125a) (q (ReplayFast.packedGroup 6 0x94306953723291366095927d17ad0a861518441088a111c97586c50006001c37a85d317a21be47018821105a0f4c3d487bf00fa36e445184d905420aec1c788f51bf113660018e0307a601f46dc86c51bea1d0c26c8351082e4e3452348a397d6567c571489f800611fc37a82a3088202fc40f8e0307a6574c5cb44758b522cfa227c70f089e11d4425c6851a0511d62278003109611d444f463988fe001c606801d0c71227e227889e9097113c0018b768f772db41518443114602fa227c003089e1a2405f86850f76171c42548c1803a310a3ddc6850f7634e49b18ac88f772e0422293671715113e00182a3088202fc227958902561e643dd444f8546113c00188c1088a174c23f80070df220a439688ef092a0b6c9868d3891830a8c001864e889f1bd42278c0b000623045bb84758f3204ac2c5927d0b3a172c23a48c18dea113c605889f8546227c05f88a30f32338c09e8a8a9147000c52c8b6d114626cc5b785d50b46386244fc44319c5113e37a840b0006113c44f80bf11821e6409595890546111469848c185461114460444f800611fc00386f9089e20b42228441017e1efc47788fd0f3204acac48c63092a0b6c38c8331068610441f2820f29ea2984adf48fd800623dc2e3801d251e2d3a47bc003170923be4608799025656243e348c18f762e12457c63916ed227e22082a290e316fc4384839817e16fc9d647ad984649f460846f78cf61a145cf934f165919a633495d3169d11fe001871308fe35fc5d08abd2a2228c41e687ad107202ec4a18dc28c0719ec5618883166111fe23f86f70b521674301928f1a85220e14c8dc090974a3c6bb46f78e2611fc2ce8603251e35922bed2eb164d11fe23f86850d121bdc3888ac9017e516ca75834d0afa28f237bc0030e222eb223fc603110611fc606801d19fd11fe44187131096180c23f86f71046510c05f95d31856226600e8d7488ff000c97c812b24fa11fa441c84b22360a6452894eb135a0f34701487188824db242ad2eb148911d623a8a869097180c001871317362ddc5338711175a212412b89c1172e1bdc41194432ba602fa424d0632b1d180e38986030ef6201241cc34d26e920160018ba08c071c4c3888805079a20e430186850d1202fc03e82cd069a4434422c68528b521064ff8ce290630f3441846038e26180c420834d100a0f3483090cc90831f1c41c460390721c4c40283cd0c060d344e690610ba64db2301d11b0532180a41cc711000620e441ec685175920e60018713103f2e6c5c2960516ed19a63348b4c900b1c4c0018711100a207c41e8685124e20e241eca85025e4be240fc81f100b1c440018805175a1a145d0483993764be240fc00313421e62402c003100916662218598900b1d6c37b8ba1265a2e142228b768feb005470147f3a5d62b6a3f8d2eb15bd1f2e93e8d748f771be49968b7708822e5c3dd928e8f8f4bac3dec799161e04f452847bb8b8e02fa3d6c07706b20b323c8d4710d064bac3ad4703a5d62e5a321c6430e05100600c84008ef319144bd474b8ad2160a3a2c14f0f790a36001828c8e87000caa04739a7c62ad2052c0c701491c9618d8d188daf11dc39246cd842a2f1a200c0d119410f6e20688c087ab0ecc552429f87aa0f6a02fc04f00bd071676581c48437100414f821a8d4f08bc35346bd8b6a374a35bc0cf0fe91a7610189888cff03f439c466b94a22b545939511135919a65a5960516e6111499646498c922dd21a2cad3159a581456742bf8e32573483e808b015a0d141fa962d0dce05d40f69274803b0b6cab282bf0032007493e86670dce187493a4667ab8258b42684661ac5646aa327c44517090536017814d0f590d1616d820f07c253d428c83448c9b0b6c923939110de26e2324cb992c0a2e0231cd2eb1601188697586028c1711145a64603964e2c04b028b0e8bcb4bac5c245d3888202fa211cabd08462e822cdd573086916662dc93708af31f2c2d18bf889cb16e421f84e48abf347c2ed84de8aaf0da494845558c0a13343e44527855e57c2272cf610df913862ed83bb1c01137e1dd90b2896f0eec70144a5a7aa129465e406180320584030426186d20fcc950878b04c112ae1f994a8872f0ed4161839703a912962d68d4c8497092c3ef449d84d24a2a24cc2e10c59125637c88230f3e29941bc4489826a2f2a01fc03f0df911262249282890f14cc65e852b19e111fe5538b971aca544450d446188c216fc5b2447596e253ac4fb4465900a484a231cc2117fa114c61d4461970e16b45b3445d83ba58740ec4451898e4dac4f6844d8a2613b2215c86f02d11066065941a879703bcad943c99f5601721e3c3391031004e2158013103d0f062e194ac87633aec0338f18875b16f44e843ab931a170c683403f84ae00fa1c2cd551a4d0e0e372869486ff1734984437d8c0213c21b3c2db0afd0d9640e84c30bea17bca3a8217244e13c21a9c45313e50cbe9628cd8835f0cbc0d7434b818e01fa011c535017d000e011921d000507f66878d2f08a6329a0a4c14903f90cfe15782b3154503260648032817b20e439480bb017a0b1c066801b05710cce34b86990c8a1342172c2bb06110b7693a82172b990afeab2804f2b990a4e37882b725b5098651783de846b1a4436e42098ebe1a5a064c81d019106be90a94c70be1) (ReplayFast.packedGroup 6 0x29448038ad48803179498f80be83f71c0c58e41c78df2208c3cf8703161e29449e58ad48263000c012813100f2071cabd87110e2610040f2844705b61de421d863f089e07ea223c025026201e4389840103ca30aa200c02502621a2403c81c72af61c4405f8713088e18fc2008c2b05b607ec3bc844f8b2202c4ae644018c7e108c12284c72ae23de491b905d05b200cc200886f0b2a2b02223c67b0d0a156221dc67b0d0a35ba0e3c1310d0a1c4c3888d87175a357c2d4945a8263000c0e3813117521e6409587ca826304c48ef81c7004a0fa6af08c2a838f04c41f481c70e2656d20e3d1df038d108ea6e821a838f00943898c2b29ba131c1a6904b0602377405882d505b2071c40e840124da4b6407143e982622ea401288b716ae0d1610d8b96826304c405d8131175200945cb931d229e265c93e4329a5d62cd2098c7c70e221c4c5d48329004a2e6c5c288b70df216d41518443105602fc5cb87fb0262131c8a7936b08a236cc2a6886e8653009437c882b169e2d343fd8b51098e453c98e85b5281e3324372801b06510a869758ad8848b02c498e421b898e570410786e5043507ee16d92432c5a4aac1fa41e5898e159c3e4950f048e4fea098c6e5281d00fe3878bac804b00840128cf88043000c012847f004200fc00a8c8717421e6409582a10df220ac3fd81311af6353c6b48ab70b5254443ee92831456173c6604131804a11fc010803f190e005415081e5157a0d146b6403f804a35b4122813108fe009401f8007004207ec8068d29068b009461b8d7f003a09642d48b2b0282463443d93aa826311fc012803f000e00846a28a991712401c12c8d091a7a009454c8c1b003a2c4c04b80451ccd00fe23f8025004229d46338b5f18f216a480392f918b601146384021804a07ec12282a1201a1c3c010803f1b3234a4518868b017e574c6b6403f83f6091401282a1201a008430a803f2a1a04c2150c0251aad09160128ba083f7009455e41e59a52200c21141318f3204ac9418d6c822700543cc40ef86d2025201fcd2910ea2e82012c003007e33fc077803f004a0054089801d115d044e01f8c0c81df000c077803f126103be077803f004a00545d48a890f3204f466e40ef807e009400a80ef06d2044c09881e525d61e6409e8afa83cb00543dd413190aa2962089d5cd2aca49d492187190cfe006412281fb2c5a1814266895481df00545358b4b0f3204f45ff4095a48645e438c406d87ca0cc49cf403f8006009401f801508fe01b404a8025002a1e64095927d113202ee3cc812b24fa4bac58e409594ce2d8c1518441017e2e5c37c8567251e49f4411882b25e61674095876f0ff61a8c5cd406d804a005404a8015223a1e64151829b052e268422284410876174c0c9892f12562a5c098806c807f00fc05d8025002a0a8c2228441087602fc08980150f3204acac4927d223a0a5c14d81e5026a04c44e78c2311ba237c86083bb00fa1c5c6d8873501de48ba0f2c799025649f45374113817e009400a911d052e0a6c00a879911aa235c536813502621a74036c717077601f439a806d1b6102f631f87308177009401f80150176005452a82a3088202fc37c8b4f104620ac2b3928f24fa1dbc3fd92f30b3a04ac3518b508177182c15140958c9e0a8a01fc47f004a00545a482ab17d600543cc812b24fa2fba012c025007e212c01f844f017500fe23f844f004a000c003803f0d0a1a2405f883d017a044c04a88c116710256342934f012a1d92089c6850dea54c456440bd8d0a2abc9b18d1d012a2c8c00e8c2e812b4d3c2ce82ed0b0e220a01fc47f089e00940018007054644742238445088210ec05f80bd0df220a4410872d0f52544c01f92eb0f320a5c0958113054202541a2927d1492007453740958df220b43df882b0ff620a439688230f3e1dbc98d90c104b248f48b587210e3a1c6c1f483e70f3a1dac0f2820d012a1d3c27191b72b4e142c3114345948e29b43308a9285434bac37c88230f3e1eb4150927d003a2c62150cd1d151a246c583931b0e321c6c19894ff10324e7c29883e92b6d044e08982a124fa2fbc00e8ae68543317c5f5866115c5044e62c8bf1003a2ba201fc47f0dea1be441687bf000e00fc0898669054211d412c841706621c641a295d3172a19dc56843458c9219dc1a2447594ba574c52d42a196fa574c5c8411384f60f4c4818de4807f2d845ad8b5d16b2295c94795d30b3a00fc4d840bd804a11fc22782a3088a000c05e81130f3213645e8411380062d145a08a5304b211d442440bd967a2edc3cc812b24fa2ee2012c47f089e009400180bd0d12314c5bb86c5139a33c454589111226326c08989f919d2173c2d492f9274233b205ec44f004a02ee0018b770c722732012c0250d1211fc003844f00061bd415080bf017a1aac1ae80bb0c060d44acf8c2b14e630c49ba900707a6574c60c4603963a2c5c528866b201a574c58740bb85da3a5405d87a7110620b4559925d154102f623f867b000e02f4598959f187502f617680bd0c050a86344867b000e02fc150889f0d8a000c5cd88b514ce22c45d3825902261aac4e08b8f00fa173c0a085a91b6a386c92c919d01de1c9244fc003170a11144c842a180062d8a012c44f113e000c23f80070dea0a8c3cc844102560a8493e80bf1c060f4c03e85cf0962)))) (q (q (ReplayFast.packedGroup 6 0x7fe25d885d05aa4c42005c4950aca18ec27181ff0e96003400386f501421254200800b017e09d49048387071e18a42c8951b05c20a721c3c00d000e1bd424a8401001602fc34482750c7e15942a88a2109c6000c1e984031eaa2b7c9758b4883ff003437a800308020f4c27180a1000e125400580bf0d1209d42ac86fb10521cb42b2863b0c5e0e1c73e81fe8acb13d400686f5000610041e984e3001602fc99f90788ab33064221909289c7003400386f5092a100400580bf04ea000c1e9863509ea4cfc27143cf941e13b21c3c63f2412148c367869f246e1a5cab082df043e07a4300427580060f4c4d7863503bf13d499f89f08017003424a80070a92453c24a854908e2003437a800308020f4c30a800701424c140ef86550c7e0f3c8548f1d070e09ac13a886f144242d4005906e870f42cc34284950a92003400383870c7a54fc2ac85911dee184a2acd45b16a90f3e24a81df001a001c31f93050a9202841c384710dea000c20083d309b62c342768c2b015e0f3c27185910876129c0c6943f044a07a441f93910256185c7b980570ab21a1497c8b948ab342b48398fcf217602146d644e38c7e0f3c16641df8dea12540ef800d000e2c341e784e30d2e26e4196874289c7441c3a140a989e21a5434d80a91065077e24a800d000e4c142a480a1070e1b9c32381df161a13b40578693006607b41f141df80061bdc0ef4401892a003400380a109c610042639305229e15042a885590c7e48dc1c6860710dd156624a800d000e0284a5b914f0a82148c26380bf0d121bf441487cf13da1b941d6853083ff1a2437e882303fe2e54221929b1615100624a80a104b61002298cc19184230ec22191028803138c05f868900061002271d453092907fe37e88230fd207fc9758b948093012434a44d98396074494f446188c216b42df92eb1621129637c88230f3e159474a9082892b00349e442fd875a1b9417e43b181660bb40c984db04060ec424a846488031bf4411931f08024bac5bd449583a6073494f44659d221194780400d8006003223fcc61038911d65059402857f15348be400d8e261c44006847501421a1403c82bf188511d63888475001a1a14484800d0d0a21145d644758e261c44050800d0d121a1405f93d3221a028400686850df6208c3f48689017e4f4c6e4812b25f22e04ac58b8a88a307b40a3821c889f13042264425884a01fa1c7c161284d08ce5de8696845f08bc5098f64845f08bc1198f9c801b0284006838f0166412a223d20325990e3e1c7871314320282212c10522f9106e39f869705c200ca1e0c153284d0e3e0ef800d01420e3c37386470c7e3fd41e0841b083e0b121e0c6470c8a1b9c1ee87510d2613ca1d6c4c728cd0a5637a8a4125d60a542de85c316f90e3e38980a1001a077c17e8b1d0e26003405081df0e060bf6263936b1cfa36cc17e438d898e4dac17b886f13d90c663f98b5685ef131c0f585f285e3045c9f042a18b722e149758b0e841b27ec1fa417787820eb4608400d8e2600340bb82a1041a2102150c0a1094a232c397420d8dea347c41882f10b8610946904177801a02840bb8c0d057e33fa0bbc7110e261bf441587fb10421ea4414872d10461f6400682ed081a05dc10682a11cca563c8d592412b4e142c116831101e60cf48c3879700ae016446787af07da0e32150c0a1057e3612106c711001a05dc37e882b0ff620a439688230fb20bb4206820d1cca563c8d592412b4e142c116831101e623a48c3420d8e2630c20bbc0a118860afc6d340bb90561fec414872d10461f64920881a801b1c44389840d014200341f282a1088e1be4414882110561cb43d487fb041a331c05d82f725d60e3c44e8b3911422c044d683912b4e14b48d585c302ee545418c88590c4d0bde5bb89c1175a14b42e1844f2c02187a000c1f124d65764000400d81420bdc66382f70e221c4c050840d05421be4414882b0e5a1fec22380bb051e05fc22792eb113a2ce44508b01135a569c29691ab0b860c44a8a861f001a189a227c70315a902ee05d8b56888f15f45cd443b8876194a0bfc1b502fd108e1ef837127c10d1698f8d3485430a845a342f78e260836310881e839f131c66641c78ace1c440f2926d0e2604c68a7912b01ff03fc98e40a18006071c0e780a1038e1a240e780bf02621a14003802503ca2eb45648d39201a357a0f2d28f0b8e07920e7c1cf0262001c012820d0d5618fc86f90570e1e4dac16783450a961b741988b9705ee180a1a2c93f038d08360e3867b0262001c012820d1ae2152c8a7420d9302071a0e7c1cf144a071a0e7c131000e009410686ab039d083635881c7838e04c40038025041a0d1497583e901761ef21f4c2db0e3257343bc808b0162164435684310cfd0d165d688b716c60fa41a28ad487d31be4414872d0e064424263852309d908360988007004a2d5c3cc83e914c9077e3f88b56838f071c0ef81312b3e001a0efcc2b02621c3c0e38025000e108c26386f910461dbc22385670f92543c0ef8247244e13c40498bf514e60834618444782621c3c0038025038e108c24a8b56882b0b6c14e44018dfa208c98f8b04838f04c400380250e1e071c20080bb15a9100638195e129ba159c20a41c78262001c01284010a96453c0e3443b85c21ab2200c70f0df2208c2008b27161e) (ReplayFast.packedGroup 6 0x5642118c3b5056e40ec37881550f821954206838921124adc13a95351e620d34a5787831f9608c482f45bb9e863cfc2398f408b6704a40ca45878166209c1b2821f034a10d22b8cf310ae107fe5c181fe8afb10f4008846b085e17ba2bcc0112a5a13b219fc33f14c62a8a2b8c7670439159655e8ba1027a34a22acd4b113690d9e32288ab06cd0cc637883308aa7133c024847e8aa321e42ad454f8ece088a29ece292c2908261b4835118aa490c93a82db014e0ffc29e820881d70da4921927507fa14f4326834f01d514f60f68175015a573229cc8a7166d14c6a038b688a4f0adc001841b2a2e0b22148c4c1089a0a4228ece2920b513ee10a830489f32c944d58257149d0dae1b594ce89c7130427644a5836a0fec19e81ef02ea0fe427184cd099e038c01982af0949138e38884bd80921f22252c07b05851286a3793f8893f3cc433644958982150427644698dde118637286e92a9d06be0d78f310006211c20d81b127c1092e798824b067906be15b9377264a0e8c66581af2c35032693e8161029e05d406441318ace04c4936443b8b7623fa21bc74b0c5205842c5441b86da045c19b4411975619e45d2440986d2490a200d13909e50f1e05f85b30d0e56ba1d8cd05088a34ea1c6c65d093d0cee19d8032865f0cbc6d143878ba244c219ec5670cd90cde15b932486634c9408b92288633131c8a7853f13da1b94a87926d048e489a17cc3690a4d0a8636d84f0852b0b6423f41c9aafe0c0418480ad267e116c38f8589094e053c10c82170066109c81981c929510186056806084cb01cc132428581622c3213ac2b70de2109c95b94392b4909ae8a3833c84cb02c40ad805084671cfc26286a083ff101cae541fba9c2559c07141c9869a05d4825907d060210dc10c84cb2516141421341a1815a01d40b0805082ab00b41b582af2451051e1808f5b058504de2c196170b1503c66ba955d1855024e2e380030b06162c5869453155900ee00c81ef028e5012005c0a10076002c1a880688077002c01d854b127e024c00180a1001a001c005803b0a9e0bf40fd4093801600ec2a580bf0a9e000c230800d000e002c01d854b158e02fc37c88290f9e154c29180a10126563426380f10ebe51d42b3853081e3131cac6936b0dca17d40f78175015f02bc98e409380060c6201dc00b0e1e000c005800d000e028437a803b276e055404986890cf6535c0d080bf27a607941e98d710c7e415c3558233026e3a9c37082c9094e160a049c0a1001a001c01d8155276e000c005809301e1055626284ec81e3055407841a1803e164424c829c82ab482482b8499158d03c600686f5000e028437981fb05fa5634263856728ea4a5c0d0866c812700ec001800d000e07940fd403b8dea00ec312800d0dea001c049800b0cf6055412880a101e218fc355936b0dba0cc4a61415580761bd431280930d1202fc00686f5000e024c00586890cf6000c01d83d30d8a136c05082030bbe42a47fe86fb01ea20b43df80f10c7e415c355953706ba1b7485a936b09820cc429b84ff0c1214e485887e30fc2186c3e187270d4a0894132831b082103c66b882fd10ad024e01d8003052a003437a800300760f4c6db403b81261a2405f807d140e00ea049c03b0006129201dc00b001a001c050803b04ce09b4abd94d70ebe194439f84c1263202bc0aa403b807624fc0068007001603c40c986c501421bd4a6b90b321ee405c07a809300ee0b040e48e99210240d410e93e30d561d7c14286f303d2520c0f39067097a15c4a924093891a024a078c03b0dea176a01dc03b24d1024e26d8ebb21ee03c4037873d0f6a14f429c90fd09f2182426390f48077003400580070df6208c3c780a1276e01f401d957b0cf607fc0e683370446024c021863f20ae1aac6d7936b059e4a9436e843b06620be456d41ffa76e01f40ff863f0d5654dc9b586dd098218243e2826b0d9a13d2135c21d036e051ca40841b080507fe0ff84c71ae107fe164880b220e191c34d403b801a002c00380a1276e01f423881930006136c01d81cd066e4f8c021863f20ae1aac6d7936b254a10ec18c41558ebe102421d8290808724e4276403b8d8a3a4485680f100de1cf43da853909fe13ec27c90bb2142429c35580108017002c2ce8495001a001c050803b008612540068007014200ec059800b26ca1524ae685788077000c0058495007605542a480bf0d1217142d6899f25d626da0aac03b02aa371c00541558142003400381550dea00ec005859d092a4a3c2c1858b161a13b43748219098218f43098ef70a39055601d800b08d2002c01d80030f2100ee005859d014207fc24a803b0a9202fc3448523001600346238155078e2bc201dc0a10016167401d81ff82ae162a01dc00b000600ec05f8689054100eea2884948017125400680070142002c13a803b0087010c033c63b26c9010e3a592e1071e18a416c82a6807709d4050800b0166000c24a8615001a001c37a930500860f4c01d826b0c764c640ff403b8166080c94f821f1ffa0464a8b818920563a3401d8f9a808709d4050800b01660bb424a8615001a001c101819304e20f0494f821f023205d49b285230a9215042a880bf0d12573431786fd071a20a420287cf044a010c0e483b080873bfc7fe877500ce010c25042758142002c24a80b31939)) (q (ReplayFast.packedGroup 6 0x41cc1ab82250946425c35590bb27a61c3c238863f2af21d040a791f902d23e7ca55860902f23a4401a88c70795057e35583610ce505262ce863f2af21aac82b8437003600b4144930718e904fe29d821e81cf039c4fa4131a4ea1b9cae040a9898e0eb473e8db30dca18bc05440fda8aa197483b86c081cf38c40d380e70332068c71b40e7834e067471340e585aa0c1a06cc48d074a248a04dc43526c1015662483de80a35154877404d81c6479c11f95ca807b015402d8e86806b142c284909e801f039c00780e9071203f401e86552262036481d8d790462013420d961304064ef40b68e9d212600d48158eff0292136c02895171d19014615480e501361dfa026d13101b235e49418f45035e26fa01ec0fd001e03a4028813101b200f46bc82310afa571c2c1909302922fec331804d084904c607e930880a34c2406c8d7900a215f484e40fd801e178c37785dd01d204fc07e815f009a053c03f9229019a032c1b4813082bf4cfc03840fd827e178c377800f01fa06cc0268e2910a104fe00782c881fb03f42f14131880e128207ec4690b121772073c6f50bc64f9c073403d81b2178c01e8e2908d64272007c00f0e1203f2028d2831e8a01440fe40fd8bc6036470040518a6228d42298b8c807b03642f1827b1ffa057c3fc803d06a60f6a007c00f02620adc07e93090bba01442ad82af027e0a0c65b857d0192334a09fc0fd261217742ad80e9027e0a0c4fa8cb7049609ec24982cd069e367c0d8898f1ee6066c0b8ce610c963a1209fc27b0ab604fc125857d20aa14d44fa413f8ab606aa02ec55b1436573c65b84871aed014615b80fd05660abc074930900ba0144098c2bd1b9501762ee80fd0dde11540b0814f00664d94b1291a30b0d014615b80fd2612177437780510b020174b1282b705660b346ee8cab0e92154402782ff02ce1a640b8405d8a3a11ac07e86ef0a6a13d4027813102cd014615b80fd26121774074827b24fa067a007c2b701fa0abc07480510ab64c242ee81c9057a4cfc0c58071228205840a78581043e01fc79880cb019e48e4236805d03620694064878b001e0784669400f827e3bb46bd800f05de41b20f0c67d0d0e36820d2c6ef034a22fc202418ba67e0af42ee80fd0dde156c0c58e2903661604026846b0bfe0e9c951807f292a0ffc19e9239091e01720c5c27b01fa1bbc2ad927d0b12062c374898f126a32dc54185bb0cfa1a1c1ed90128393156c14180be83633f7c76f8ff7192e3fea0d5c283196d01c6111822104762052028c051267e01c4ace84f480e3014499f82b701fa4c242ee82af0e8213d40388550833f29fc0c5c48f2001014615b80fd2612177415980e900a20b341af810b22f903f62f183c280a30acc074855d01d20acc15782cd06be03f4028413182e204c465b41738a261b020b8c36d22b904fe57589a7163d0146028874081d31c4c02fc3b50e1a017c4ed40e7802a42ca02fc0e701d201d41da805f28760adc2ff83310315017e07380e90e1a0ed40c5805f06b60af4118813f083e0e8a09fc12b00ca05cc12585830b3a35e450d848f0355017e1da82c5076a039c074807b031601d415782b308b6017c1fd8399073e038c3758171029e1c7c0198195027e12a421a87110d721484135860882e301ec1fd80e307e61c341da817122b20cf40cf830126ea1a4c436419f852209d202fc2af00ea1c341da84270362534402f849d0e3e072410982190e2212a42539033067a0cfc75386091b5200541e4405f876a109c0d88075055e116c159870d1c5257e48a294b90be240cc0cf871120961b04614805f002a12a485d9073215a1b2c6bb419f855e1c34388903308de0ed4a68833f033e30a20c5c0750e820abc118858881d30ed4ac880e9076a0b22074c0e906b60d3438683b5031618942ef90b3205600546cd8539053210420c5c18b01d20abc07383b503c240cc1f984591e621b7c13081e9044d09861da834d04c20fcc819835b05c6037c0fa832513d90b8e1ad87232bae133425e422782c21c7c0a7803306920d641da87230ece117ca6887450e9212ba0f0c70d076a1fd4622419f802a089a0c5c0e906920d3438683b5081a0e2417186250bbe42cc8158f45002a26fc10182f30e8e067c20e82691e620e840c590891f96048c0f090332a4a417a179d55b13550b8e1da8a1107e61164143c6e10b1109d60128d7884d70fcc1da84a5188108c63708460844f428485b8f9f0b263072074c3b505990176839902f1e020bd402e40e78e261c341da85e301b2039c10180e907f60fcc38889af0caa1bc415b81550462089c99f854f264a0db411188432a2d089e1da8ffd044e40ec746826b01da0d34a57872320be13dc14342278452089c7cd8f311f9509ae1c485710eb908c61da840d083a0b0c99f882e81d30ed4118834081cf1c3406c85e3076a10341c48275267e3bfc07483f907f60fccaa18ffd01ce0c2c32a86f1056e055481d82e305da0d34837830d04d50b8e1da82e320be40ac85982f3002a13e2185c5e301b20d02074c3b501b2178c99f8eff046226bc362835b20de109c074912f0616015c7cd42758e1a03642f183b504ea0d0638889ae861741bc20683892112109c1878925228a57e41a0846d21621e5c3ce909d04721ebc281850707de429418590b520be1a443614275876a) (q (ReplayFast.packedGroup 6 0x17ec1394469959e09d45bd44678546111460c4461801605b4050800d00722c0422c827519d911660058c0c870f2c3c60c831984ea3452140c6890b3100e601c800b002a4bac18c800308b22e6a01cc02506320bb401c828112e6118461d828f0e2235c40dac1b50dfe07c41c3859107c5118614086f50816118437c428185020c6409f846124ba1be409f857a88c3000c411879f08c21a1474a8bac88c320a4396800305024bac5bb8bad23562d5c19c819716c50a0601c83191b0604fc6c3868525d60a0201cc31900724e2c18c82ed116e2d5c1478b9708bf159c37f93f724be164218cc003138a4d3c4e282ed06322e6c5c78a67170a497441187e9172e2d5c980828716ed0c6610180a1002a4bac0018b9b0406028400a82a3004a11645c285b508864b5405f89a1175223445cb8b57014a0c6222ccb970ace4a3c2ce86fd10562ea43fd940e88ab023c04880d301aa482a225c031087f191c21f4449811e109a21fc2d9084d10ee01985912a9910de2558300886b3fdc800864b1fbd109e34b8e250d35059e01993e902cd107e20f818a80a7014c3a9441ba0d6421c2078ff8819b03343b64411887e10ea18ec46b08da00c418e44078a7a119a1fdc67d017d0fe60018dbb0b3a0f6e03c8d7508922ea21eac00317590a060018b9a808301044c2899d04b22692020c0410502290a1e9c8fb0b090f2e001815e8793082438f43c380060f4a1dcc0150df10bf61de800306fe003a129c5b926d905361298768804f009c0a642f98c8e0be2054c0a905f90eb69e983d4874b1ad43c0436580620d921d0c4c5153d0e1e0478498847b11c411e40d78b72035a1b0c6450fa10d7631f84b286b717449414359923a102213cc56724fa4c74af082172a1d03fe07f914e81f70d34abf87190e1a40cc95083f3076a0b5c213904b0e26085407d823b06b209e41ad8079143a157a1adc7191b510d6607d8215047609e447d854706b200946d44359816223ac95782cc831f152497985c709ea159c9e1919f031d0d5e9ff83538f4a1fb49cc434987a2380a1a3c3bd001d0cee220868905450c4e34080be841308242e785cd147d082619d82090b9e0c4c518867b027e28da189c209002a173c0508a308413173c51885cd0b9e08240068003130d094e052825284130c4c1a380250b3a1bf441185cf10c200e44e0929b135a08244eb43478b9e47042638a1a8677171c2e685cf1462275c0cb87148627173c51c42a5a0961c52131d31d0ace49f4186950e832f06ac006411d87ea247400340a584c6000c0528197054a006c1b493b5023a17ac2ba411d814a065c00d8263054a0da408e870f29ba0a1c27684f30db61acc39494332749029638784c7014a36cc4ba42a58e121c445e741978006098c3878287032e4082150c04f0549065e387857529ba131c25f84c32c1a570c2c883de814b1c3ca6e84c7032e58fc6d982e10daa02943af4197898e5634af392a90d32065c0fa86af0ebe1acc189426386761c3ca6e826305420d2405980b1068e3aac179434986a20d221a5cc911b12096456543498542147c2a186dc868f17d4374954d10390cee1a8833b098602441a0c309060202c416b803286770a8426184bf005a0064225872a85433b2c1a093691d9617bc2b6826301620cea131cdb309e20a8413186b28683086c0018574867f47e4a0f8a9a866321bc1dc432d8096057a192c5ed221d0c360278119042e059a185d2ff1a510bd66f98e230cb50bce4728608816b00641b8927501690bbe23e80be85c7072c41242ad890a02fa154c48b017d0a5624b80be852302cc98e427583e20b6c13a428b903a5214019428785fa0a3a141c309060202b414a415782ae56b2009c05b0112004a0e9c1d304f509d6b1a8e7a829b539c0a642738a5e1f32135c0a729e23dda131c2d3060909862ca947e832f07dc0cb4257826a095c7334227a17222547d041fda41221ba0f0c6b9065a441c4dc41c993f228f42968a2682531b94373812883670ab4145829c8363006ca9441af806617fca3041ab876a1f04388870d0816380a0d3c27301c5069602485ee83470934282419f9c8244120cec58d0b263ef202ec05d00e30f441c3405d8b161b8438594550ad215ac2b386e90dca17349e795df0cde0cb4aba94552bbe19bc004827b0d5643bc27a870500e2017200bc017069506664d08dd083171b7c37394d329a1058e823858f1f05057e111821f0232545a0abca7b04ae098c63e413f829255ec03c80150c7e415ca9b86ab027e4b6c3378289085a055c00592c282af159c92f8a1f006504fe0a480790d561c3c37a8015001a415c370828702c605840a7815707a604fc0b496270512057c2c1413f829201e4355870f2af61bd400a82870016053c0b086e30dc254dc82b860d0ce60a2401984cb277a0d745018c2b20ae437c0f480b9027e0f7a0a4c14902da062c0cc819d0b120584398900b188106760a485671ae906660a4897883170524372891529c256142c1859d172623820b6c00d000d052614981490c7e54dc35586f50e1e44e433786e127790526001863f2af2052400686ab2a6e415c387816d0016003437a863f031619bc370883b130d062e216860d036a12620b6c63f2af2100c00186ab20ae1bd49e983d3211642cc85d89d718420c6c0af8289056a3a9c1a886dd068e) (ReplayFast.packedGroup 6 0x4934001803e810b221c0d28085111a1dbc4bb8083249622140548862842b08544b4425786ee2202129c977036a10340538025128209d447141699116398c0b4419592ee06d420682db29ea09d40ca42158fb207bc49741fd8772029a0f7c0890106139a0f6c76f010a020c0f641b591f206d4053800d12d107b6925886a83d7020c04382fa838b1c4c01c41b591f206ac47641a5800622020cac4310665029e4a58125014e260c0da88f9034a06544ac41a5810648f412b877110be1e841bc93cb02560d6c49741958e16260a053c0a710fd05a600188a8824b000c45a40a7930606d438580a71295038609d8d20814f23b4053828f015223e44ac88a10112020c043870912fa49343ca87db0329029e4a580a70102021404180870e1203840f8927704ea378410f8ed505ae0b4c0b48de31eb23b640d29455283a3b740928ed7251e11cc2e680be824b02040f88de102d2000c040927703e2378410f8085010e020c76a82d705a6378c0d29203282204920d2c65102a6132489d416983e2087c25f91ed024b07c410f85f10dd20c2426e83de81c30384148897681c31c24053895901c2087c4be89131bc2021404188e70a5a13343c38edc81c304940709239069e0a0a070c0a703d61c2404080890106021c07086e50bd217b47778f130fce1a5416a8f0703fa05cc78881691e6209fc7678ee10b261cea0b4c08301120f4477e40e18102029c384816903d603840a981a5038a1a5c34a82d5099a1ce20e2c3070c7e25c4044808305aa1a4c39c85ef1e2e146c78386571e2906960448083010e07f40e28eef0d1e06920e2c4cd0c2e448c182416983de07ac1ae816900660c2416c8e6f296207f44dc416983de0d740f580310856154a070c1eb01c2029c24f827f07960204044808301ca038c2668ecf1dc238840cd885e81c3029c07081250ace0ecc0b480e103de16240b08809038905a607081ef03d6159c91c878505e6147c13f8e6f044605840b440e1843e1f7c120833c814f1c244a580a701662564070897d016607b4296891283db021404480871fae3f1417f86171f8e3f6c3648fd881c33c9420c94b4814f1c24070894b03d607bc09280a7015a0d7434a869b05b220cc23f4195a47e244a0c5c35d2b8104960f888e681c31c24040825301ce03844ac40e7814e02b4059827503d207b416d87190662112c1ae855881c3020412987850e123c9410a80a7015a02cc04380e7032a049418091c7058211fc306820109a2109c07085190c7e062c4b882b920a6123c7f5861b20c906563c287091e4a00bc3228361099e132c219840504020a3417f87090c2e0d84267864520e20e8438288db20da089c6bb848f0d9642b2073c2530e1202b4073802f0c8a133c2658433085a101414682ff0c2e41c40ca86ef04e5065600184cf005e020421684331e4a0654ab983bd15550a3606e8709132626e4376828d23e5039e04082530f0a1c247928215042e02b405981250602471c160847f0c1a0804268842701c2146431f818b12e20ae407342c1814e02cc21f8e6f03d613340fe9122824b085405682d905fe1a4c0199113024a1bac37786ed04e71c048d3425391ce07c44a540e785ea0b0438283d105a2039a106c2db041906d6386898282ff0d5422a417b82821bd4006816d02f605fc050800b298201849de417b88c200e40a0817b06762bd20bdc17b08c10186372856b0ace15a4225866700c200ca0bfc00b02fe34840a08c95017e1a24129417f828202fc35e800b02da00e40bd817f15f6567c5ff417f82f605040058c930d12337c2ad8e1682f705ec344887082f702fc0a0c00d028205fc0bd800b007206d4570831915c506d6005816d014200340da8be904ea31420dac16d0142003418c8beb04ea315a0bfc17b02820284006817f0b5216c49e989de82ff00340a086fb10421ea40bd816d014206d45dd93d313be05e41c883e5186205fc63741b5814205040b6800d007209cc0da8ae7014200340b681b5104205049e98bb913ba028437a800d298205b49e983c3067e0b6c3d4817b028200e41e481791f160e441c983e5062a2544107878d0f0a1ec47ce85fd07d909ce0a0800d17e905ee006814102da028401c8ae518ca09d45f6414184e60034050816d02f605040da8bd684e70034050816d02f605040da86f504e64f4c1e1833f1ce6286a1e4c3e311660f841f183e506de458c1e441b5a98206d2139c27300722c5a139c0a1001a05041f3816c82833084139817b014200e4618925d0b5220ac41687fb0f7e116445d88b927a6270c12f92612b1e0504292852f106a105c2fe890688b302840bd800d0dea4f4c1e189d7067e39ca139c0a102f6002c00686f504e619ec22c8c0084e7002c60080a1001605ec139800d0dea11669e983c3067e2ec443289ca84e705ec00580a10d0a301409f8c0882f7002c0bd827310820284005803916021a1433d816d001a116413a846700061bec41187e90aee192c9718b7088cf336c86f8cde84e709cc23383191831119e610827382da0284006803904e60c6458b83e784ea350a18cd5c50b46499a139c16d0142003401c8319161d05ee0b680a1001a00e40018461054642f42228d210df2208441587a90ff6119c234879902560c6456b888911164f5c5818b0502f6232412892592b1e0504313841707ce))))) (q (q (q (ReplayFast.packedGroup 6 0x97417d8abd004a0bf46cc868b000602fc5d08d57201a34a40f28d6c85fb54dc263811285f70e240508d8e84bb09741c4879902560dd4050856524fa35b212ec389000602845d040e7800e0b6c1f083e92b9a039c01240f781ee097431342d19b020e12160c0b3098613ca14ec3f917250a4689c87e70c7e582a0c1c2370b26060a146c36f2c6d07f62dc81fc85074b5ca2b41d39b7e074c6e1427d8b1a3efa13cc23f288d00ae765802a84e717bc01b425790b6030441b827d00aa0ffc1ef425381ee13f40f5422b97520ca46ca4207856e41ec46141fd8b7e34820f7c22b09fe03d41f887b303d500fe01f86d6818b00fc06241ed807e50b20f5c03f0e99060e01f8182835b00fc8c341a5a0aa075451f40dba12e036c8504165808200e44c741498672473c7d3819e8113321c6728c62806f350c0b28d65006e32dc0448149025a2f5c0018b97129a06946bb81ad163a07ac50d817910ce16ac5538c2b03420cfc38f8fbd0c86123a0f5c1131af206946bb80891ada0f440388d71036b19e470141ad822635e43868c7702ca35940448d6d00062e5c19c82991d2a4f1c3d1879f07ca30ac3c987b7220a19dca0482cf04b2286c1ee8aa70dd20eca0d2c1130e1235e20b2c113063d022668a81131af200dc0448cb68293000c5cb81131af200dc65b85d90b9a350c50d92451a2904b60898d79025a1c3463b412d822635e401b8cb71ada06941bf8d14822706b46b68113163a00e497586850e1e35da089cd6d0dea00dc65b812d18ee044c68a814902ca115c01b8cb70dea04b463b81131a2a05242e3894d02ca068438f837508960f6a0b2c0930049052637a812d02920d4438a41499aea1c64615412d81e2003201bc037025a35e41a4812d1af235b434381ec825b04b43448d6c825b00dc25b812d18ee1bd401b81b51ad904b60968139801a35b2096c1ab185500de0018b9702ca286c0f58d79025a2a9c244803718ee07ac6bc868b0e2235da096c03718ee07ac6bc8003172e05946b6868925d61bf458e8823069a01a4a218cec806f07ac6bc800314362e5c0b280371aca04b40b28d6d0d124bac37e8b1d104620b4a2187bf19da2134a04412da9d62a9a01bc003172e07ac6bc8a1b02ca1bec411879f006e4bbc55340379ada00fc0018b97143607f4096813903d635e40b286fb1046201c0f789470d12081c676911d2a56110421c82971ae21c6c0a488111aee14ac01b932b21ca0c4428486a8840f1bec4118003172e4a6c58e894d001635d438780eb185507f60f58d79000605944ea41ef83d635e40018a1b172e4bfc68a41eb9436350c0f58d15000649145cb41eb8e1a07ac0f6c7091aed07ae0018b9703d607b42e4894d05f907b62e48d650a6631dc50d825f0d8a350c2388bd702f2219c553833f0e0a3e640288f6a83d7000c5cb8d43143605943858d6526122f5c0bc8867154e35b419f86871f7905960b28d790e1635942d38d42836b069468a8d7902f6096c05041a5834a1c24089cd79022633b418c8d42822715cc37a81b50006044a0dac1b500722c746b280b3001600548e141b58e1e069600181a51af235dc3428573172e044c9758b1d05461e6485e84450256213c67641a5834a022604481ad80062e5a0d2cd77196e110c38583c71ac902260d681a5025604ec0448a1a834b15cc3858d65034a0de43d287ed040d06b69028a1b248a350a0d2c59f1a85044e68a8aa7172e04f46bc811301410656083853682d31a448c14125892202fa077c00301d1029e193808f0a7606b2044c3d10bb201f49e6845d010f00b44054085a62e18ac18687de8107123405f408187ee2daa01fc081014e00fc41186f90d0a25a2040c0a7007e208c040897126be25a2040c97d12ee23b486f88a1024a39144b4403f8006022405383b912ee00fc04095cd0e32020c04480a7010a009405686fb0b3a25dc0da840d04ea112c16d819506460a7437395c10a8a24ba042c977036a10341f44081914a0214041803f01121e7c4bb80a70102235c37d83790b3a04ac471800b014201842c24085811207f2041c03f010602144a54083807e1f644bb81b5081a029c012825303de03ba01fc0830fb224bc01f81ef12d1020e001816901121e3c05381a50106225c8ad8890810706d40418087249a22b414c8960834b1e3c0f5879f04ad05a63b781a50e1e029c0b48039036a253c91e8872834b1c3c04480a7034a253c92e8936834b029c9af813f12e105a60da888f247a218a044c125011205a40d2897704f2237a0d2c1690112069444280a712ee02040128061278a029a0d2c78f0106021c73188e282d305a40d280a701121e3c0418087004a07b44bb808124fa07c437f8161029e1644b1b8032842b1304227869482d302244bb81a502d20854263878f0106021c0f642158f1e020c04384f3009e49f40f6c9411cc622320b4c08912ee02040b4845b05f2029c005896882d302243cf8168834b06d4044882d0f7e1e7c4bb946d012905a69d38378811325dc0408215007e022448588d70436245c044c215007e20b43df8977036a10340538089004a03be486827511a50226042894112ee029c0da88df01de002a042c977014e02040448083098e086c00188e3114a07b400580b3002a3c5201fc78f0106021c4b4816912d21e3c0da80a70106021c04280391cc6) (ReplayFast.packedGroup 6 0x268401d800b002a051469088750dea0eac937414580764de423a8a0c813b00ec1ba89a10076002c1dc882309b60004985959f0d8a30c44eb817726f2318c04e8a6c81530b64954403b80062ea401d808d011e579c01b403b800600ec5ab402b8032131c40e802b06fa02ac0fd403b8002086c01b403980160ee4414872d002a082c000c001032e2b7c0e28001815200e4000803b25e2310a07fc7df006d00e638780390153000456f40a58c0e00da01dc00100062d5a000c0a5000205ec00a8039007600dc0548e49135a2c9c4348aee815300dc0b2827b004a4c748a780ff19924f0c150927d1336373a052c00102f60ee441687bf10561fec00a8389007200ec1478165149a26a457688931642104c20b85c30da24984187823923e2094a000c0a5003e0a740d6803706d207c40548e4900021bfc4e4828d07c60ff425d8ddb028a576410f85e70d26436402586eb0fde0e7c16141ad814a007c14e803b00c600dc0f880010dfe2724303929306e216440a9807523de37a425a418f835a00da052c0a1002a00ec0528037004a000c131822a813b0ee441687bf10461dbc00a809c814b009401d80a503e6000c0c7899b28e2028400a92d483e7029401d8003014200541dc882325361d6c050801513424b540c740a5814a00da04ecef304aa027420b418f961e2e149788d38807700ec0508015096d00ee14e803b04e2114400f803702a707c437f828d031d00ee00f817b00720a3c1dc882d0f7e07cc01b81f100761bfc146803302a6252457741f3815200da0f2d283006d00060f889c91cf6000416f84ba838f377401241b18b4202fa0c7d5d9006502162b385cb010905364648036828307c416d827507c227ec35b83f4813b103c04e4139975a28f46af92451a7104de3b084ad017d03de73295a72356142c18880f68087010cafd80368087010c01b40e99af205046b640438086079494785c71b5205046ca40d785322032049c56700221f24029c51b05e5010e029801501260fe402185cf09bd010e0018043026e03a498280ef01ad03a604993050a964704074927d027233f44de40e98126470400180430a3a05342a581b101d20d4436e952f060103a677c82110e524ee415b82c68087024c0748a7722ae152c9828003276e470477c8139029e0c342c0803704960d9425f87df067a247c01995c301ba03e415786c3008504e693e85890e8233f437086e902aa12bca0b8e9881d34c14077809322ae035e1bf87148127035c9e9809281af000c05340538006014c06b93d304c60dfc9828305057e0c5461440d780a6000c04980a784c600da049d30500fa0eec2e793d1102e056c475858301ae0abc1b5947b19964f0c81084f5098247fc053869680a70dfc0298c3e8087010c74c83a280a74c141bf800306d2014c0c780e90126455c0598ef90e29024e001930506d2014c0c780e906fe147404981390e29063e2e793d32ba6063a029c1c7051e014c2e795d327a21d2c06b93c32599071e8ab8c1e80a70dfc0298d72827305348e0405386fe000c98280e9251e49f405285c702560a3c0298ba91b4a2ccc8648c8a81af01ec2a684b48177483c20482db06b2120c47840818a1e101a036c4010a1e4f72031c0030272018c036800b017602fc34480a1000e371c37e882301022e14975838681031e7c93f89f927fe2dda036c1390176018c05f80d700da04ac031800b027202fc34486f910461e7c1bc8b77170a02040e0406d82f602841388007038e4a7c03681f3006e09d4606406d814205ec14180070e1e1a240368c18838f05ec050827100160cec0e341f38d1221da0e3c6890df2208c01b88c916964a6c580413980c605ec050825b006e02ec0038063014205ec0d685672baa155497480bf0d12371c37e88230142001c5ab929b02722b7a06bc06302f6028405d803701ae2fd40d6ce550c564a3a09cc85d06020c2416a8a7081af02fc03180bb18c616e4344800b03820a0462740638176000c03180bf17ba09745d080d7027216b46ab4139a5f204ac61b838b006d035e4b5825d000e30dc22f803680c702ec05f800301ae09745348b4300c62f2206bc007186e327c37d88230fd234a406b8cf9015235b205dc1f3017606b40068103861628c2022c04525f102ee09c80bb062e00340e38d948177003413b81f30206003405d856525f102ee18b80bb001a1c4c6b68287186d0c5e05d800d017e0094663871119f234a46cc868b09c9080e55e94eb146102ee05d871303e600343bd81ad801a1c4c6bf80bf0b7e07cc97c812b24fa00da05dc34d00d202fc0f9871304061bd4006840d1afe259467c85bf0df6208c3f481ad03261c446cc868b017506b667c80bf1462104469485e3251e35b207bce652b1e03dc11681ac83e7040c0068ba08057181c0f9802a81cf170405f406d8e3201b4073431586d224741ee83df05be07a407143058a7e138a142c443017d063e475802d00361d2c2cb82d708764e441e94137831e171c142813685fb1c6416d83e91242217217dc0b11279063e0c7958884bb0e2412e80a1190d0b86323802d05c20dbc146905d0c39097601283890142097400383e9186d097608983890142001c12e865516560bec0528c3685f71bd46cc840b06721be440c92b91046148c34f878f0226131c34c831709e109761c480a1000e)) (q (ReplayFast.packedGroup 6 0x12601b80450052004ca6081410ace571c00340138092004c02fc093006e011400f845f00510126049818f0051004e02280290086001c2ab8012808b1c440498003008a0d34024871300c2483c1f98fff00bd0186014804500921c4c1768001081a018c00d88cb153a1bec414882b0e5a1fec518806112ca35fc67c80f71b310186022834d01261c6403c40498e2600040248061153a080c40240618052018c37a95d301d101260d58092808b024c0d580450052006c01240458e2600a4049828f0226537422f403b871200541dc8829105a1cb43df9415221219dc9ed831b03dd00a60008d29008a1c4c00180450076024c141804900520004003810304e211440a98d6c8093024c014803b008a012409d812b077220b43df871300c209c44f48949006d018601d8085009300543cc8028808b2784014813b0092011401d812b00c6372403080010126021412882672a0217e46b6926b0dd227f2049c001186d0216095814c80c300046bf4049800228c2022c015005204ec00084b7146100ee022803b24dd011600180010ac900ee01280010dea0b442dc80bf28a60004341800100062402014c00110090086375962d2b82529cae082db12a5006e0218062802730cc000c013000200362b380368017159c2b486e508920182000c0130016000c01280210002003438983ad00bd0006010800100160094009816d02f6497c00d844b05b21554aea885d0601003600580250002004c014836b00421bd400680bf24be1c7c2e380370e2a1c7c2e3813f01260322014c013001600941fc80030b1204ac00680bf25e600dcae38b52801b0ee4411880726460032010c01325d200da00dc063120a05ea006c0010042003401d804900360d34abf80ef086e3ffa00dc021001a004c01d8001008a1b842b38031005a00a400d80ef076a06bc137916901f60802022c029004200ec006804500250126009803b0002002c010817f00c20034022c3ad01dd00860058021181900e695680bc8043002c67f802100021b14009800b0072115402280630142171c0308582808b1b14000845501d600ee005802480731b149e440218016340c606870f0016004c0bd8369006e00942b393f6802700e400980a1000205b40bd870f08aa002c0108c0c8073004c050800102da05ec38784550042306422282a3002605ec3878a248027005400982ab008a00ec1dc882d0f7e002c606803906d2025400040458026002c67f83b91046201c00a93028077004c1dc8823002a002c0cb927f181900e600980150016314c0a881c08027002c6718013183234d4000920f0043050401b40138042002e01c8013009202fc00583b9104600541a24039800200e40098049001600ec04e80b3008900ee0008069000200e40058369241e012401d8375002a1bd41848301016202ac16b845b0056160c17180c10fee178c042812c818302fc71492ad039a02a62bc80da808b0da490786f5013a02c405582ff07c64e4402288fb09da162408e857e813b13cc27a850d26aa18d40858204808b0da495093a5272218043598714807300e40098c1c8073002c1dc88230fd2012405f90590b5a00e4009803b008a305201cc013184900ae9828740802700ec009800b0002027402483b910461e7c01591d50071029e019817508b603e4119403984ca0dac3a095791eae1b94a76402b80760dd405380138056000404e84550152012405f800b002a004c16d82fd0ef213041d283bb0d324cf42898a82802700ac0058159077630642918049017e00ec00583b910521f3c411879f002a136c2dc8443250a126c01b829b052e131c847801302660de2015c001013a1154054802b02b2138c17e402b815e1bd40058049013a00e40a2802b134617842798049017e002c00a933f058e0adc11e40af898e00da015c00106861504317802b060e13ac905402b80020d0c1b58455006e131c015963f24da17cc96391230dd2081a01cc001013a1154054800b0dea02cc07580e50e2a00e49b286010c5e0bdc613409d8e1e002c0248001013a1bd405780bf03fa1382057c3512afe0dac47583bb059a01cc0e58740813b1c3c000835100d2567c05480490dea178c04e81cf006d02a600583b50fea002a024c00b000203040788001001601240609585015e0edc0b28147048a086c26380a9103a1f52060c00b015e00040f986f528a61c52024c165015e002c0008177011602c405581ad03f6082c0c284c701522074ab885f5272a49b405e9233009203041db841f29a201f42108396830b002c057816502ee022c00080ab035a082c61540c180fa0eec0c281d503b217547a880c110b601348f2420b80020da493a819704360d6487883bb00fa07540ec85d5018107ee00080af03e6002a0d6c0af001600040d681f386a228720d6c001015e002c0d683b7028f01f41a680fb028d06b6057800b002a0eec1fc93c90baa42ca0bbc0af0326002c00a800109b60bb41dd807d08c9059600080b30dea135422b82a4815f010c01d8375001600040b280b328ae02bc1b4817705ba0a9c03482d3035a4d0443e83ff09ba09840e2c4bf006d06b60f8844682ef49e401b40af807600040b2804306ea515c01b8c41015e0b0426380a9051505960b2800b0772208c9a5803a823b527c39b84bf02390596021803b06ea26820a2c03b06ea) (q (ReplayFast.packedGroup 6 0x2bc0068272804f03748b9402581d2018c0128039012500960c780250172006c09e809506f61e943f68027007502860d58062804f02e41ba8026812b1c4c04a811500f1025604280fb01720464074802506ea005408a8001018e024c08b809501ae0ce40508def01a618fc127411981d203ec00082990125045e0319357003e006a08ac0b901f600943878093000600ec00380450036167c0c788c481f700840314005800a0dda06dc72d2c561b4a05dc2430476076a055d13900da13b2052c3bf014a3a4405590a102ee425a055c709077e1c2c03690ad0552425a052c3bf014a02ac74582eb1d0902ae1df8125052a4242052c7090e160efc0528dfd00db01b42ad40a5877e05a4051c2ad1d09013e80090030d923fb2024c0a5006d00e601091df0029009e0228025018e4a72010c0db002a573400a804906d20b6c9d2840908aa0084051891d017619340a286e504e5008601380150092008407d836924ea0b6c20484550072047c02780ab123a13042268698817b0af438c404f91e61df405e403986d249d416d93a5124211540ba818b13720c9401c402186d249d416d93a508aa04641b3804f006605d417089b90de2008207dc01500920da493a8455025a0b6c01380fb05c21de451d40fb86d210241ca80210dca05d4051891d017605141394049804e005402480010006001c1f4801b004a4d8c034404985b611540dd86e70d36045c1f080fb022a028c024859081f70b6c37386972c5a3154891834f028203ea08bc1bb03f20a7c07f4115803a00ae262802a81ab04a401b40d3815e13b2068c0af2a6d031e0c280248173007c031409b82520f7a00fc129003d02460ba8214803f026c04880c701a2034c06a801f03321c4c307409b823a1c4c0998015051a026c05c86e9022a0f7c1f18033064e050a05cc13701360a340138037029618ac31980af043e0874aec804b0172194c0199463022e11443f78ec7015104de37286e703c6052a099c1330332051400a411d804e0a3c09b811d028a06640a5851f070504de6e683e307c21b9c8e4411d804e0a3c04d828d023a5764329859100660f8c03092390345047608e8715026e47b40cc4137823a04dc08381090196009c147813f046a484209fc23507c104de0718789047e04c63b98036823b09a40d3409b823a01240a54067a98204a4006814b051a497c024862c804f04a40988713003e019c01381a1043e0884138813f0332018407f80372a2e1b8437495cd01363d6409b84af0bc106860988713003e02b409f819f80c200dc08e843a827f04c438996350029009e1b18cc329ce009c1f1843b05a604740a58037027e093425d8f050a01019e0338131802a04a416d813107c202440a280db041a1c520cec0790a5a00ea0ccc12902a1019e094806710f9065e374814a831f0a6400040d78126035c03c4185800e04f400d4005a3ee00120c1cd5907f6354a0bfd4630862158a0bdc12b03c901be238806e817f11cc05f417788f202fa0b6c481017d05a623b80be82cb14cc05f41638b5e02fa0adc453017d05662d380be82a71a1c05f40378be200da0a8c5f3006d052e2fa8036828f17dc01b4145899a00da0a0c1f5006d04fe26480368267181401b412d83ee00da094c1f1006d04762b68036822b15bc01b41138a0e060a081c51902d103be14480ee81f7482419840f9883a09e207bc3cf017d03c60b5819881df0abc0d940eb8532045434f9555059e067a074c003000d02d607480eb016a4602075c657033903a613e91810b1e43b205ac1630b1e196487540b1a32a0922015c2e1012202c4019802b023202d206dc0db26f5039629480be81b70b6c00a40d9825205d2064c85d0681030672a8036800300046cd40bd80020692054c001147d029e000834a814300046d1409d80020cba04ac0010761024e0008b3a810b00046484079800236aa034c0011a09018e0008c44808b00046b0403b80023622014c00117cd00960008d3a803700045654015800236a2003cbaf000300a40038025003600ec1dd8001002a010c05f8045056e02a2022c0290076001c01280012662006a000c029000e009400d803b077601cc00081cb037e1624031802a80630f6491240018076001c014802500360054018804300021c3c41c84de807700a40038025008a00ec13d8001131e006c00a8dec80771c3c018c06901260114000803700f200c4641809300d201e4000803b1b2100c60498069000200dc03c8031165101e601492e900360da4021800324fa098c17c814b02b6029a01dc02900d2006c0008965007501a600380248063001c0129585000e071c014801b00620dac03c8085008615e405f80690c6a172c0ef40858052010c05f85830b1623ac37086e9104a036203cc029003600c41b595850086011437a82930c7e1c5403c874b29a901e6014801b000e000c31a85cb09ea147417d40698052006c00a8043017e1bd42f183bb04ca036c0e581bf0b121d04031c2af19950186630803680bf02cc03493651bba0d442a84049899e00da003c0930062011400f8049000e04b403140498052001c96f81f122720a34064403180023652009c3690dd5001e01480450002004c0d080490b8e017c0038c33241e1c7c016803105ae10ecac48217060d017e01480490026010c00592f280930004024805f1865) (ReplayFast.packedGroup 6 0x1ac29181370c22004402982728203009c94640e5921e0394690409793260a3a041c17701390086074806b0dc200840ba91ed0105021e15e8cac8107077c139803704761a340c584b50105008607486e100d604dc01d8021010e025c08480f90a7e47b41398011096103e651484191e161d24139408781060424022402181d2008403586e1038601f42c2808702b203a43708137016a30dc61d846307f643aa05ad139087a09ca043c02118410116b129227008a158a010c06b033203a43718021010e04dc1ef83dd220e0b24080812903dd021e08c8177037214ec07c805509f607ba010c0e90dbe066403580b5010e04640bb81b90a7658f40104087816a03a43718199026e00ec04383dd07be441c11d82c50172065205ac0e90dbe066409b803b03aa0784162408783ea06640358137007607dc0dd80b9020e074c8e991ed010e02d4466846c810f063c043819083ef03a436f82c51d4e25720fac06b02ea077c01d81ad23da03a41668101106e1b8401b41b18cb22f7a0acc1b102b2348205acc3b184202d4829407180e2019a0f9c12f281905fe60c8285186d0086010962e803b008400e40a5804205fa000c0a5000107c6a26800083df008412b4089804202220f1c0210eed00c6010803083bf0084a5e41678042059a0edc02111350106010804080bb0004010805c81df008407741d980425072028c02100a103f601080fc83af00840ff4055804201520eac0210719074e010865e839f0084afa41cd804210520e3c02107d107060108846837700844ca41b9804210c20c6c021031906ce010898e835b008489341ab804247120abc02102ad069e01091c6834b008436c41a38042549a0d0c02127d10676679800083334c240004197804229fa0c7c0210371062e0108814830b22f4000417b804248520bbc02128c505d6010945482c700849ef414ba0e200020a2c02124c5050e01086ba827f00848ba4137a262000209ac5d9000104ce2eb800082631bbc000412f8dda0002092c5cd0001047e0108c6c823b008463141198042100a08bc02106bd0456010827e81f7008413d40eb804227a2074c7070001039e0108bc081c3008464740db8042321a06bc021191103460108c80818f1c1400040c38ba2000205cc02115ed00160028a9281530f4400040a7800a262a050c021075d006e010801a813b00849154099825204c204bc0010bb249a204ac0370296145cae14029a47204a401484228127004413940799b2a0a1469a407182ca51ca033c0010e12000c0388079004230c40338d8480f300046908b9b1b0e35fc14281530132289c1e8909680e32e6c5598071000a04f46bf82851af901c65598071004209ec03c4071800217446a6807107a2360c0ad8e091bf901e6010800100f229fc04a8097026a024c6a6895b25de1e943b181a902f20d1c5ec4093812a024c0b28d5f10ce2f94000897f068d025e51e8a3102a637b204ac095142a0564513409582c6039c6a640938c4e030c3fe4079800200845c7808500f2270404985cd0e162e6c13d85ab2b91024e000802100f2024c385827a812700ec5d6809302a62e82049c0791382021412a8dec810b00845b1407980021744006c00d0b050016000800507a20084688806b1a4201e40018b8518c609646948085161e0a646f84085800202143848d38810b05640b281530c4e306440080db1a6901e6010800518c601ac69082591a52000401085d900062e141e891311a62135c37187091a7219e47a69001161e30645bf8256800b00145e8806b1a423444504886711ed01ae3858000800b0004385802100021c246888c631a42096403c92051832056469c8165000a01ac19c83e5161e102469a4079804200041de800302d609ec4d08f2a800b05940024069877a000200fc021025e007a031c00301e100a60148129032e0f7a022c50d04e500ee384800080730a141e3402b81c22e6a012d099215e02fc85140218e1a000200fc00304f6055c0b58f2a803b589444d83808037084c13d40158b561694690400782b24272002c1590c61000600e80070172007400280a70036000403482ed012e0282002c70f0009001e07d8092800b00740318021003e024c00080050071000600180b9003a00940318021000e000402180450076027405381591c5600543ff81d70129000600e80fb0006001c01280430056172c04980010e1e02140a98078810b05ec3f2402b802a02a405c8025008600ac00e8495080e0214022801b02c609547078de723de025201cc01d010900ae05c8039005600740638093010a0016001801b00d201e404e800706720012063c02b0036024c0348097003a1c3c05380a1803a009400683d703a6160a04ec09300020a64074402b807200ac00a8093003a00940218001010a027403c815301d603a2015c02500860054068809c803b1c4c00e80628053009c3c4401d804a035c388801f0052007400a80430c7e0b6cb1695c1255600acadd84f4803b00a40128015003e0072014c0010052035c0128015074a031a014c01f01421c440018025000e01e403480930052067400d82990152025c1e681151252054c2e984e8822b156c20c820900fa12c465f850f0f0d00a6022803b0036219c01440d78e22000c06b80398072018a06bc40b000e00043cd8092818f003405782f3012b)))) (q (q (ReplayFast.packedGroup 6 0x19cadf86c12276040c0ae403f8622031420d8159081e00fc845406d800a006416282b3000e00b40928003027e05ec00e806127c1013600c802d009a007a02fc12913ad0136003843501ea03b46ff84a9005f05c4748402d800a077c01681cf0476001c050817501f60684083804c805b03ec00c8005034205d40048131005e11bc016836d074e027403d8109095d00be00c8007024a000c901802f00bd019e85d90990c9640c2031d07320d2192c811405f800a001c050817503be03ec0d08163019601360268036805f08ec0c582cc805b001409881af00ea0b32004c019000e0024798801d0032001c092800305e20872004c1750346063c004802f2445007600c8007024a018a00cc0190039007e00f8d5680234d1c008401f803e001c0928003146234a49228ba0803f0014001896b001d007600385dd000a000c07f808d001d00660028003299a003a002c03b000a001c036813502660074b129333244e033400c92a700e20b2c0858749028d0076002800700da04d400e805f00e2008a00ec019000e01b4099813500e204bc00e86730cea18fc5118022803b0014003806d254e04d40338f1b003d006600280190656050a00cc007000a01b40de81b7026604d49538071043a006478d801d0046007e89c815080330014003806d00fa030c09a8071005a0064017812102462aa4332817f003d01f6003800500da04cc09a8071063a01f40c8802d05720334011407d800e04cc09a80712c4a008a036c06d000901c60038005037e01b6a0f9037031200da033d139005e048c8f1814680bf11ac236802f01be0642020c46d019e037c1484039883602fc0ac4005808200e4002805f1aad001603580410072056c0338005000e00ec036807102ca37fcad490a080e3017c6cc406d862648c202fc3fb1c05010601c8007000604d402089c1171e2e845a381791f3e19e401d8bac8083001c09a8039008228c401d81b514790106003812500be001c0928e73248a2f4201cc005000e000c01c8135024a35646988a37248a2e9a01cc041000a01ac0038d8f00ce28dc0618d31007200ec6d04041808200140358bdf1ab2019c12f8003174e064c003817910ce17747b58c3b158602840604041823e0014003859d0082035c06d80eb026a030c1fd811d050a0432020ce7301cd00160018041000e0014092805f1ce62f449228b4680bf001c2ce80031a22014e1ab8b8e8083014c002804100be148c003813501a628e202fc003000e04d44e081251bfe128c25480eb142a282431b8999147218fc057814b104e06941664053800a001c001806b0076010409a8125009e37fc0ec84a900a64dfc044825f1bc9014e4fc8a09146211146fd404f827207242968b7719c64914674400580d600ec00280458ab601c46ff4005809e0014035805f000e030c01d8053019a0144022838f084a0b32029c00701864edc8be807f01ed013e0358005009e148c9b28003007604bc7ab80070bba014c1e080ab03e601b403e82cd039601dc10e84ed038a038c0f381e90b3600ca03ed17d022d01b615a8bc30ce5014e01d800703a209b413382cd0172474c164404f800a01ac02f803b1bfe01ac06680452c4a00147ab804f01c60e940f88c40809f041416640458216045a002c041007601ac0018045009e014c0368005159203845d686371abd01b6035803b008237fc0ed806d01b6379412c8abc80db054c70140539bfe076c003800301860204036807d0366014a03ec153032e4002036c0070186076c0ab8053a0023fe40b48ff6809f001c0b28d99009e030c07d815720020bbc14a8ff91ca64cfc200404f82ca0014003859d00060a145648bad16720a647e84045808a148c069804e808b01140358dff188200ec09785151bba158a022c03b00d6071c0278dff019a071c05b80a500da052c9c786e50c820f7cb128f57008a04b406780c8809f010401d9042808301ac033806b000e049409a8d21000601040158a268083000c5cd80070b3a4b92010cafd02ca2bfa00fd09701464232008c25f0239001e01d80111bfe001c03580e90dc2007c067853f01f1007e00f90b300fa066409b803b004246bc8d680ef216a3e6c6f986591ab22f7c0bc8a368043007c85980211ffa01f407486e3033201ac09b803b008206341ee910713d60f146f981b1216901066188c3b186e275c33c825f01c1007e03e811901d21b8c03580111bfe010400f851108f6275a00fc13701d21b84049800700d6066407486e100fa00ec09b8119008215cc0088021096201ec00f40418ae600542db8d4c803f37fc0018a3704e603e47928053015e057c35c801f05ea0af40438ef50082013a03ec0070332008403e8cbf002237fc01d800700d6106406580dd023215cc0108137000601f40ee80bb01620b340b7887d022d046609b803b02ee42cc08c818482ef03a4371806b002237fc01081370076046469081951a6205dc85b851108f630620cac6192002061669881779a7219e46944119a60e03a2003c199023204dc06b8119023e056c03580111bfe046408f81372a5a001c033416d80f2423208cc11902ee00446ff81b9030905668429069081e3fda08cc0111bfe04dca9680210232106c7aa816d28d104660088dff021600ec074806b0dc20112077c11901de57b2029d1070c2e0bd2008c0e90dc2) (ReplayFast.packedGroup 6 0xc0088b570002004c22a8003000a00440c9801906860d3c0e681c72b9a1ba437383712c5a3a7442e814100922e6c2b0804f1ba9006638c8012802f000460c40138026000c0008011170a00440358b9b0b6e2b5404283390fd65022009c3d5002300040088013000a2f42009ce1f002200145ea40118022004c2d285b700d63532009c011000234440358014802300040098d1100020de43d287ed0ec605e40d4801100d63482009c35306f10036053800180020032007c25f008e4982005c5b7005500060638000801300040638001015204bc03580fb034205d40ef80090076003c3eb80130b0a01742b480ad016618a400582b12a41004e007800300d603ec004821902c2053c00980171012059a00bc00f00d603ec0b0801b02ea47b400b401380d603ec007821902ea06843eb81df001200ec35f8020801f0024001800f00d603ec002808302ea077c01d80130032086400d9423003a007c35f80210dce015404f4021800204bc1728670803f1844a11812f0c7e083c08d837312ae577a00ec0010006480c09784d3181e0c1a00cc00900d6003c00980fb034205d40ef826b022a20dc1208221015a006400e84d300c200dc01986e910a5007603581df02ea03ec004826b106e04541208150803301ac07d8009015a005e001800f025e01ac07d81a1000a0024308819f2be5004e035936501f5003e000812f00d603ec002808302ea077c004803b00a207640848043016620dc110800328460c2415382bb104e185cad5961b299100260358009000e05d48f681e5003603fa004c06b0076001c0ef81ad0012003c08e8a091a722c3c68883390b5637da007c06b000e00148fa8003001200ec0ef81ad001e004c4d68a15147a167c54740138b6e004c02985b7248a05e45d6940115a9004e5a3924517a9003e003800301d60214922811e801300ec035800704a2348400180d117362c9c6c386770f6e542c513400781520002002c069000301ac00380012b220012003c001000e003c00481bf0396074400282b7066e0874827937703c6586a004c009000a001c09a8125094e149c15b8e8103820faa007c0070006003c09a812501e1003e0038001001206fc00282b7222e0cdc82781f9012900260028003002e003a000c005000e002409a801300ca0002009c0130012001c09a843d0076040400c8517247244ac00e4019800e04d4002803b247244ac6ff94cd004e064c07191ef2b8608940c38247209e012c00c82bd004a00fc01c80c4803300141c48e931ca63a0c71f8e4f09fe03d418d86a6802700140038009026a00640008009000e06fc002803b026a004c15981730d82146400ec4ed0089004e002813100760b141f58ccb0746448c00980df035500660028007001204d400c8001000a04c40038009037e0af41f58ccb0746004c190817b006d006601d8007001204d400c8e9320ea06fc0e581d11f423d24801811101e642ec00e846b085e02d200ec0051f4242e41c490a3044e044c08f8335030500660038009026a0014098838900323a3c1618e790a160c4400e81bd07360e7472989351d0603cc116803d081e07ac3d983ee803b00ec0038009018604d40c98e3f1d0a01e44f180051d0a08dc02b850b0712008c743855b0852164c26d81810eae1d643e98f0f09723874ab08e888033001409880070012030c09a8193037e074400c801d003e00841b48719126a0e9c6ca8079006a05b40188f73086a018c7e490950b2603cc967402185da022c0048077000e072c03981bf000a04c401d813500420104017802d1bfe156cb12956109b21cfc0eb81270bfe16ca016c04b0a460134112802c809b00840028131028a0b9c1d38521099617fa025c05700b63e5a01fd07305d641a2017c0051be60fac1d180590d2a00c4792822f1bfe00b60f69069017e41aa010c00502623d6c1d48ab90745007e00c8301003b022c0048077000e074403981bf00961ca400e82c50012001c0e881cb00e606fc00282b3043a007c0bd94d112b9007e2288096803b001400e8ea70f1611440488314803b001409883eb19960e8c009951e8033002403b800703a2072c039803b026a00641768ef5003a0114047807700e6001c0df80050262008200ec03b0ab6088c00f401980120074184808f00ee001c0e881cb00e606fc00281310076030c09a80190446007c010c0211d4e0ba446c81ae80430014098836921aa0e9c1d484ef07fa1404260878a803f00ec06696250e92408200ec009000e07440e581bf0076030c09a8303003a00662ad80191bfe0394010401d800a007415982c4803b002403b800703a2072c03981bf000a00ec06181351eae006403c89b90d32534406c84c1101d006600283891f2a3cfc77d88131fed00260168009003e3dcc21a822900ae007c0168019086a00140048f73009a0e2400e802f033601bc399875502fa043c00f802d003210d40048f730336000c0038125032e017c9f0401d803200140168009000e04940988003007e0af411883eb0746526400981a727c2007201fc019000e12a46ff807b003e00b421a8005007604942ce8003058a018c01f839900da067448e819700e21ae45c982ed03da019a038c0bd060a0cb201fc00500320b14159801f00c6001c2548dff00ea129c0168435009a04c40aa800900760e9ca68836d007e)) (q (ReplayFast.packedGroup 3 0x4ac50a916d146e00240a689d6801f002c51e400d8016000c0078001138205ac006813d00d603ec0cb8dce801f2664005c003000a002c00880130f561ee403580010276064c4d0811d0056005c41a83e5001d004e0008011001604ec5e88d11032626848b18c1907ca01ac007c1930031002e005801100d600041f2812b032626845ab8193003605d48f68098801701ac0c9801d00260e248fa800900222e6c005808301fa2eb40428e07001e3e940bc8b8e80170004005801516f10076008800103262684095801b829a2d5a009c005168d0046008800300262ea200cc00101361ba401480d4801f1b24363800e8027) (q (ReplayFast.packedGroup 1 0x2cc0358129043e020c00c4009801e003400580031382275c4d68a31053204a40a4400180d6000c00589c1001a003c5188a27000228244fc84451afa) (ReplayFast.packedGroup 0 0x1d8007001603ac00589d70012001400680010006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34280 : (runProg 6 (evenMask 217) (s34280,get4 s34280 0) p34280).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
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
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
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
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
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
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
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
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2934 := (m.upC 56 0 [57, 60] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4381 := (m.poolC true [28, 41] [2] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4549 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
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
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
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
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 46] [60] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 51] [60] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 10] [60] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 46] [60] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 34] [60] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6175 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6207 := (m.poolC false [10, 34] [60] 0 0 (by decide))
  have Z6215 := (m.poolC false [10, 39] [60] 0 0 (by decide))
  have Z6227 := (m.poolC false [10, 51] [60] 0 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6323 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6539 := (m.poolC false [27, 33] [60] 0 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6583 := (m.poolC false [30, 39] [60] 0 0 (by decide))
  have Z6599 := (m.poolC false [30, 54] [60] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6635 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6659 := (m.poolC false [36, 43] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6679 := (m.poolC false [39, 46] [60] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6699 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h61 h64 h82 h84 h98 h107 h116 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u57 := Z2931
  have u121 := Z2932
  have u58 := (R u61 (R u57 Z2934 57) 61)
  have u59 := (R u61 (R u57 Z2938 57) 61)
  have u49 := (R u61 (R u57 Z2942 57) 61)
  have u41 := (R u61 (R u57 Z2943 57) 61)
  have u25 := (R u61 (R u57 Z2944 57) 61)
  have u125 := (R u61 Z3124 61)
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u94 := (R u128 (R u126 Z3203 126) 128)
  have u114 := (R (R (R (R (R Z2612 u82 82) u98 98) u116 116) u118 118) u122 122)
  have u63 := (R u62 (R u61 (R u57 Z3125 57) 61) 62)
  have u53 := (R u62 (R u61 (R u57 Z3129 57) 61) 62)
  have u45 := (R u62 (R u61 (R u57 Z3130 57) 61) 62)
  have u29 := (R u62 (R u61 (R u57 Z3131 57) 61) 62)
  have good : Claims4 f s34280 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3761,(R (R Z7451 u28 28) u116 116),(R u1 Z3 1)⟩,⟨Z651,Z4863,Z651,Z651⟩,⟨Z1600,(R (R Z5533 u29 29) u107 107),Z1600,Z1600⟩,⟨(R (R Z2425 u45 45) u63 63),(R u61 (R Z6555 u28 28) 61),(R (R Z2425 u45 45) u63 63),(R (R Z2425 u45 45) u63 63)⟩⟩,⟨⟨Z194,Z4191,(R Z7728 u116 116),Z194⟩,⟨Z810,(R Z4998 u53 53),Z810,Z810⟩,⟨Z1826,(R (R Z5637 u63 63) u127 127),Z1826,Z1826⟩,⟨Z2672,(R Z6837 u116 116),Z2672,Z2672⟩⟩,⟨⟨(R u71 Z365 71),(R Z4498 u53 53),(R Z7852 u116 116),(R u71 Z365 71)⟩,⟨(R (R (R Z1124 u82 82) u94 94) u118 118),(R (R Z5267 u63 63) u127 127),(R (R (R Z1124 u82 82) u94 94) u118 118),(R (R (R Z1124 u82 82) u94 94) u118 118)⟩,⟨(R u7 Z1990 7),Z5750,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u128 Z3104 128),(R (R Z6999 u28 28) u116 116),(R u128 Z3104 128),(R u128 Z3104 128)⟩⟩,⟨⟨Z518,(R (R Z4730 u63 63) u127 127),Z518,Z518⟩,⟨(R (R (R Z1336 u82 82) u94 94) u122 122),Z5379,(R (R (R Z1336 u82 82) u94 94) u122 122),(R (R (R Z1336 u82 82) u94 94) u122 122)⟩,⟨Z2166,Z5844,Z2166,Z2166⟩,⟨Z3501,(R Z7219 u98 98),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3858,(R (R Z7510 u82 82) u116 116),(R u65 Z25 65)⟩,⟨(R (R Z703 u94 94) u110 110),(R Z4885 u53 53),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u128 Z1642 128),(R (R (R (R Z5558 u29 29) u63 63) u107 107) u127 127),(R u128 Z1642 128),(R u128 Z1642 128)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6725,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩⟩,⟨⟨Z284,(R (R Z4251 u63 63) u127 127),(R (R Z7752 u28 28) u116 116),Z284⟩,⟨Z917,(R (R (R Z5028 u63 63) u107 107) u127 127),Z917,Z917⟩,⟨Z1844,(R Z5666 u114 114),Z1844,Z1844⟩,⟨Z2831,(R Z6859 u98 98),Z2831,Z2831⟩⟩,⟨⟨(R u65 Z427 65),(R Z4574 u53 53),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1163 71),(R Z5294 u53 53),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2024,(R (R Z5773 u63 63) u127 127),Z2024,Z2024⟩,⟨Z3323,Z7046,Z3323,Z3323⟩⟩,⟨⟨Z557,Z4774,Z557,Z557⟩,⟨Z1387,(R (R (R Z5407 u63 63) u114 114) u127 127),Z1387,Z1387⟩,⟨Z2244,(R (R Z5867 u63 63) u127 127),Z2244,Z2244⟩,⟨Z3566,(R Z7256 u28 28),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3955,(R Z7605 u98 98),(R u1 Z41 1)⟩,⟨(R u71 Z740 71),Z4921,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1724,(R (R (R (R Z5583 u29 29) u53 53) u63 63) u127 127),Z1724,Z1724⟩,⟨(R u121 Z2547 121),(R Z6756 u98 98),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 Z315 7),Z4326,Z7791,(R u7 Z315 7)⟩,⟨(R u84 Z1013 84),Z5048,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1900,(R (R Z5694 u53 53) u114 114),Z1900,Z1900⟩,⟨(R Z2876 u127 127),(R Z6883 u116 116),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z461,(R (R Z4627 u45 45) u114 114),Z461,Z461⟩,⟨(R Z1207 u20 20),Z5320,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2058,(R (R Z5793 u45 45) u107 107),Z2058,Z2058⟩,⟨Z3373,(R Z7130 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z582,(R (R Z4798 u63 63) u127 127),Z582,Z582⟩,⟨(R u84 Z1431 84),(R (R Z5442 u63 63) u127 127),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2260,(R (R u61 Z6047 61) u82 82),Z2260,Z2260⟩,⟨Z3620,Z7325,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4048 u63 63) u127 127),(R (R Z7650 u28 28) u116 116),(R u71 (R u65 Z126 65) 71)⟩,⟨Z779,(R Z4946 u114 114),Z779,Z779⟩,⟨Z1794,Z5615,Z1794,Z1794⟩,⟨Z2651,(R (R Z6796 u28 28) u82 82),Z2651,Z2651⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4392 u29 29) u45 45),(R Z7821 u116 116),(R u71 Z332 71)⟩,⟨Z1067,Z5236,Z1067,Z1067⟩,⟨Z1931,Z5715,Z1931,Z1931⟩,⟨(R u121 Z2956 121),Z6940,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z484,(R Z4683 u114 114),Z484,Z484⟩,⟨(R u121 Z1265 121),Z5349,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2080,(R (R (R Z5816 u63 63) u107 107) u127 127),Z2080,Z2080⟩,⟨Z3434,(R Z7170 u116 116),Z3434,Z3434⟩⟩,⟨⟨(R Z620 u29 29),(R Z4832 u114 114),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R (R Z5505 u53 53) u63 63) u127 127),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R Z2292 u107 107),(R u61 Z6299 61),(R Z2292 u107 107),(R Z2292 u107 107)⟩,⟨Z3692,(R Z7407 u82 82),Z3692,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3780,(R Z7464 u98 98),(R u1 Z7 1)⟩,⟨Z663,(R (R Z4867 u63 63) u127 127),Z663,Z663⟩,⟨(R Z1604 u127 127),(R Z5539 u29 29),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R (R Z2448 u107 107) u127 127),(R (R u61 Z6611 61) u98 98),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4213,(R Z7737 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u65 Z849 65),(R Z5008 u53 53),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1830,(R (R Z5646 u63 63) u127 127),Z1830,Z1830⟩,⟨Z2680,(R Z6842 u28 28),Z2680,Z2680⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4512 u63 63) u127 127),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R (R Z1128 u82 82) u94 94) u118 118),(R Z5273 u53 53),(R (R (R Z1128 u82 82) u94 94) u118 118),(R (R (R Z1128 u82 82) u94 94) u118 118)⟩,⟨(R u7 Z1996 7),(R (R Z5755 u107 107) u114 114),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u128 (R u126 Z3301 126) 128),Z7017,(R u128 (R u126 Z3301 126) 128),(R u128 (R u126 Z3301 126) 128)⟩⟩,⟨⟨Z540,(R Z4737 u29 29),Z540,Z540⟩,⟨Z1341,(R (R Z5384 u107 107) u114 114),Z1341,Z1341⟩,⟨(R (R (R Z2187 u98 98) u110 110) u122 122),(R (R Z5852 u63 63) u127 127),(R (R (R Z2187 u98 98) u110 110) u122 122),(R (R (R Z2187 u98 98) u110 110) u122 122)⟩,⟨Z3519,(R Z7225 u116 116),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3862,(R (R Z7526 u28 28) u82 82),(R u65 Z29 65)⟩,⟨(R u7 Z710 7),(R Z4889 u114 114),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u1 Z1663 1),(R (R Z5564 u29 29) u45 45),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2485,(R Z6738 u28 28),Z2485,Z2485⟩⟩,⟨⟨Z288,Z4275,(R Z7759 u28 28),Z288⟩,⟨(R Z941 u20 20),(R Z5036 u114 114),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1862,(R (R Z5671 u63 63) u127 127),Z1862,Z1862⟩,⟨(R (R Z2851 u53 53) u63 63),Z6864,(R (R Z2851 u53 53) u63 63),(R (R Z2851 u53 53) u63 63)⟩⟩,⟨⟨Z436,Z4582,Z436,Z436⟩,⟨(R u71 Z1171 71),(R (R Z5299 u53 53) u114 114),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2041,(R (R (R Z5778 u63 63) u114 114) u127 127),Z2041,Z2041⟩,⟨Z3328,Z7069,Z3328,Z3328⟩⟩,⟨⟨(R Z569 u28 28),(R Z4780 u53 53),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1391,(R (R (R Z5414 u53 53) u63 63) u127 127),Z1391,Z1391⟩,⟨Z2248,(R (R (R Z5871 u53 53) u63 63) u127 127),Z2248,Z2248⟩,⟨Z3572,(R Z7266 u98 98),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3990,Z7615,(R u1 Z45 1)⟩,⟨(R u71 Z748 71),(R Z4929 u45 45),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1732,(R Z5589 u107 107),Z1732,Z1732⟩,⟨(R Z2556 u114 114),Z6761,(R Z2556 u114 114),(R Z2556 u114 114)⟩⟩,⟨⟨(R u71 Z319 71),Z4342,(R Z7800 u98 98),(R u71 Z319 71)⟩,⟨(R (R u84 (R Z1020 u82 82) 84) u116 116),(R (R Z5055 u63 63) u127 127),(R (R u84 (R Z1020 u82 82) 84) u116 116),(R (R u84 (R Z1020 u82 82) 84) u116 116)⟩,⟨Z1908,Z5699,Z1908,Z1908⟩,⟨Z2885,(R Z6907 u28 28),Z2885,Z2885⟩⟩,⟨⟨Z469,(R (R (R Z4646 u45 45) u63 63) u127 127),Z469,Z469⟩,⟨(R u84 Z1213 84),(R Z5327 u29 29),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2067,(R Z5799 u107 107),Z2067,Z2067⟩,⟨Z3385,(R Z7136 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z586,Z4811,Z586,Z586⟩,⟨(R u84 Z1435 84),(R Z5467 u114 114),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2280,(R u61 Z6091 61),Z2280,Z2280⟩,⟨Z3645,(R (R Z7354 u28 28) u98 98),Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z163,(R Z4066 u29 29),(R (R Z7689 u28 28) u98 98),Z163⟩,⟨Z787,(R Z4960 u114 114),Z787,Z787⟩,⟨Z1814,(R (R Z5621 u53 53) u107 107),Z1814,Z1814⟩,⟨Z2657,(R Z6808 u28 28),Z2657,Z2657⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4417 u29 29) u63 63) u127 127),Z7827,(R u7 Z337 7)⟩,⟨Z1074,Z5240,Z1074,Z1074⟩,⟨(R (R Z1950 u46 46) u54 54),(R (R (R Z5724 u63 63) u107 107) u127 127),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u121 Z2963 121),Z6964,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z488,(R (R (R Z4691 u63 63) u114 114) u127 127),Z488,Z488⟩,⟨(R u121 Z1274 121),Z5361,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2117 121),(R (R (R Z5824 u45 45) u53 53) u114 114),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3443,Z7189,Z3443,Z3443⟩⟩,⟨⟨Z628,(R (R Z4837 u63 63) u127 127),Z628,Z628⟩,⟨Z1559,(R Z5510 u29 29),Z1559,Z1559⟩,⟨Z2334,(R u61 Z6331 61),Z2334,Z2334⟩,⟨Z3708,Z7420,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3821,(R Z7472 u116 116),(R u1 Z17 1)⟩,⟨(R (R Z678 u30 30) u46 46),(R Z4873 u107 107),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5544 u29 29),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2452 u107 107) u127 127),(R u61 Z6659 61),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4231 u114 114),(R (R Z7743 u28 28) u98 98),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u65 Z856 65),(R Z5017 u53 53),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1834,(R (R Z5652 u63 63) u127 127),Z1834,Z1834⟩,⟨Z2761,(R (R Z6846 u28 28) u116 116),Z2761,Z2761⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4549 u63 63) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1139 7),(R Z5278 u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2012 71),(R (R (R Z5760 u63 63) u107 107) u127 127),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u128 (R u126 Z3305 126) 128),Z7022,(R u128 (R u126 Z3305 126) 128),(R u128 (R u126 Z3305 126) 128)⟩⟩,⟨⟨(R Z545 u107 107),Z4746,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R (R (R Z1364 u25 25) u28 28) u59 59),(R Z5390 u45 45),(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R (R Z1364 u25 25) u28 28) u59 59)⟩,⟨Z2198,(R (R Z5857 u53 53) u114 114),Z2198,Z2198⟩,⟨Z3530,Z7244,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3868,(R (R Z7530 u28 28) u82 82),(R u65 Z33 65)⟩,⟨(R u7 Z719 7),(R (R (R Z4893 u63 63) u114 114) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1701 65),(R (R (R Z5571 u29 29) u63 63) u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2489,Z6744,Z2489,Z2489⟩⟩,⟨⟨Z292,(R (R Z4309 u63 63) u127 127),(R Z7763 u28 28),Z292⟩,⟨(R u84 Z947 84),Z5040,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R (R Z1868 u98 98) u116 116),(R Z5677 u107 107),(R (R Z1868 u98 98) u116 116),(R (R Z1868 u98 98) u116 116)⟩,⟨Z2857,(R Z6872 u116 116),Z2857,Z2857⟩⟩,⟨⟨Z446,(R (R Z4590 u45 45) u107 107),Z446,Z446⟩,⟨Z1182,(R (R Z5306 u63 63) u127 127),Z1182,Z1182⟩,⟨Z2046,(R (R Z5782 u63 63) u127 127),Z2046,Z2046⟩,⟨Z3339,Z7078,Z3339,Z3339⟩⟩,⟨⟨Z573,Z4786,Z573,Z573⟩,⟨(R u84 Z1422 84),(R Z5420 u29 29),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2252,(R u61 (R Z5991 u28 28) 61),Z2252,Z2252⟩,⟨Z3610,Z7275,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R (R Z87 u82 82) u98 98),(R Z4014 u107 107),(R Z7628 u116 116),(R (R Z87 u82 82) u98 98)⟩,⟨Z758,(R (R Z4936 u63 63) u127 127),Z758,Z758⟩,⟨Z1770,(R Z5600 u45 45),Z1770,Z1770⟩,⟨(R (R Z2584 u49 49) u58 58),Z6780,(R (R Z2584 u49 49) u58 58),(R (R Z2584 u49 49) u58 58)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4366 u63 63) u127 127),(R (R Z7806 u98 98) u116 116),(R u71 Z324 71)⟩,⟨(R Z1044 u29 29),(R Z5200 u45 45),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z1919,(R Z5703 u53 53),Z1919,Z1919⟩,⟨(R (R Z2900 u54 54) u64 64),Z6912,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨Z476,Z4654,Z476,Z476⟩,⟨(R u84 Z1221 84),(R Z5333 u29 29),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2071,(R (R (R Z5803 u53 53) u107 107) u114 114),Z2071,Z2071⟩,⟨Z3413,Z7154,Z3413,Z3413⟩⟩,⟨⟨Z590,(R Z4819 u29 29),Z590,Z590⟩,⟨(R u84 Z1440 84),(R (R Z5472 u63 63) u127 127),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2284,(R u61 (R Z6131 u28 28) 61),Z2284,Z2284⟩,⟨Z3658,(R Z7370 u98 98),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z4098 u114 114),(R Z7694 u28 28),(R u84 Z179 84)⟩,⟨Z797,(R (R Z4975 u29 29) u53 53),Z797,Z797⟩,⟨Z1818,(R (R Z5626 u45 45) u114 114),Z1818,Z1818⟩,⟨(R Z2661 u116 116),Z6813,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u7 Z341 7),Z4422,Z7831,(R u7 Z341 7)⟩,⟨Z1079,Z5248,Z1079,Z1079⟩,⟨(R (R Z1974 u110 110) u118 118),(R (R Z5737 u63 63) u127 127),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R u121 Z3059 121),Z6978,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z492,(R (R Z4707 u63 63) u127 127),Z492,Z492⟩,⟨(R u121 Z1280 121),(R Z5365 u45 45),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2131 u107 107),(R (R (R Z5831 u45 45) u63 63) u127 127),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3454,Z7199,Z3454,Z3454⟩⟩,⟨⟨Z635,(R Z4845 u53 53),Z635,Z635⟩,⟨(R (R Z1579 u29 29) u63 63),(R Z5514 u29 29),(R (R Z1579 u29 29) u63 63),(R (R Z1579 u29 29) u63 63)⟩,⟨(R (R Z2344 u110 110) u125 125),(R (R u61 (R Z6363 u28 28) 61) u82 82),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3716,Z7440,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3828,Z7485,(R u65 Z21 65)⟩,⟨Z689,(R Z4880 u45 45),Z689,Z689⟩,⟨Z1638,(R (R (R Z5550 u29 29) u63 63) u127 127),Z1638,Z1638⟩,⟨Z2461,(R (R u61 Z6695 61) u116 116),Z2461,Z2461⟩⟩,⟨⟨Z268,Z4246,(R (R Z7747 u28 28) u98 98),Z268⟩,⟨Z882,(R (R Z5023 u107 107) u114 114),Z882,Z882⟩,⟨Z1838,Z5661,Z1838,Z1838⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z6854 u116 116),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u65 Z418 65),Z4562,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u7 Z1148 7),(R Z5285 u45 45),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2019 71),Z5769,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3318,(R Z7032 u116 116),Z3318,Z3318⟩⟩,⟨⟨Z550,(R (R Z4750 u63 63) u127 127),Z550,Z550⟩,⟨Z1378,Z5400,Z1378,Z1378⟩,⟨(R (R Z2213 u41 41) u59 59),(R (R (R Z5861 u63 63) u114 114) u127 127),(R (R Z2213 u41 41) u59 59),(R (R Z2213 u41 41) u59 59)⟩,⟨Z3546,(R Z7252 u28 28),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3899,(R Z7592 u28 28),(R u1 Z37 1)⟩,⟨(R u7 Z725 7),(R (R (R Z4900 u53 53) u63 63) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1715,(R (R Z5577 u29 29) u53 53),Z1715,Z1715⟩,⟨(R u128 Z2499 128),Z6751,(R u128 Z2499 128),(R u128 Z2499 128)⟩⟩,⟨⟨Z296,(R Z4313 u29 29),(R Z7767 u28 28),Z296⟩,⟨Z969,(R Z5044 u114 114),Z969,Z969⟩,⟨(R Z1893 u45 45),(R Z5689 u53 53),(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R Z2872 u127 127),Z6878,(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨Z454,(R Z4602 u107 107),Z454,Z454⟩,⟨Z1197,(R (R Z5311 u63 63) u127 127),Z1197,Z1197⟩,⟨Z2053,(R (R Z5787 u63 63) u127 127),Z2053,Z2053⟩,⟨Z3355,Z7100,Z3355,Z3355⟩⟩,⟨⟨Z577,Z4792,Z577,Z577⟩,⟨Z1427,(R Z5435 u45 45),Z1427,Z1427⟩,⟨Z2256,(R (R u61 Z6023 61) u116 116),Z2256,Z2256⟩,⟨Z3616,(R Z7285 u116 116),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4038,Z7636,(R u7 (R u1 Z100 1) 7)⟩,⟨Z774,Z4941,Z774,Z774⟩,⟨Z1787,Z5610,Z1787,Z1787⟩,⟨Z2620,Z6787,Z2620,Z2620⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4386 u29 29) u107 107),(R Z7812 u98 98),(R u71 Z328 71)⟩,⟨Z1056,(R (R Z5221 u63 63) u127 127),Z1056,Z1056⟩,⟨Z1923,(R (R Z5707 u63 63) u127 127),Z1923,Z1923⟩,⟨Z2914,Z6925,Z2914,Z2914⟩⟩,⟨⟨Z480,(R (R Z4671 u63 63) u127 127),Z480,Z480⟩,⟨(R u84 Z1225 84),Z5342,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2075,(R (R (R Z5810 u63 63) u107 107) u127 127),Z2075,Z2075⟩,⟨Z3425,Z7164,Z3425,Z3425⟩⟩,⟨⟨Z596,Z4828,Z596,Z596⟩,⟨Z1487,(R (R Z5493 u63 63) u127 127),Z1487,Z1487⟩,⟨Z2288,(R u61 (R Z6195 u28 28) 61),Z2288,Z2288⟩,⟨Z3672,(R Z7390 u116 116),Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z185,Z4110,(R (R Z7710 u98 98) u116 116),Z185⟩,⟨Z806,(R Z4987 u53 53),Z806,Z806⟩,⟨Z1822,(R Z5632 u114 114),Z1822,Z1822⟩,⟨Z2667,(R Z6829 u28 28),Z2667,Z2667⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4467 u63 63) u127 127),Z7845,(R u71 Z361 71)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z5257 u63 63) u127 127),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u7 Z1981 7),(R (R (R Z5742 u63 63) u114 114) u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64),(R Z6990 u116 116),(R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64),(R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64)⟩⟩,⟨⟨Z503,(R (R (R Z4720 u53 53) u63 63) u127 127),Z503,Z503⟩,⟨(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),(R Z5373 u107 107),(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58)⟩,⟨(R (R (R Z2159 u41 41) u46 46) u58 58),(R (R (R Z5837 u45 45) u63 63) u127 127),(R (R (R Z2159 u41 41) u46 46) u58 58),(R (R (R Z2159 u41 41) u46 46) u58 58)⟩,⟨Z3472,(R (R Z7205 u28 28) u82 82),Z3472,Z3472⟩⟩,⟨⟨Z646,(R (R Z4858 u63 63) u127 127),Z646,Z646⟩,⟨Z1584,(R (R Z5523 u29 29) u107 107),Z1584,Z1584⟩,⟨Z2401,(R (R u61 Z6527 61) u116 116),Z2401,Z2401⟩,⟨Z3754,(R Z7446 u28 28),Z3754,Z3754⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3762,(R Z7452 u28 28),(R u1 Z4 1)⟩,⟨Z652,(R Z4864 u53 53),Z652,Z652⟩,⟨(R Z1601 u127 127),(R (R Z5536 u29 29) u114 114),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R (R Z2427 u45 45) u63 63),(R (R u61 (R Z6563 u28 28) 61) u116 116),(R (R Z2427 u45 45) u63 63),(R (R Z2427 u45 45) u63 63)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4194,Z7729,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u1 Z814 1),Z4999,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1827,(R (R Z5639 u53 53) u114 114),Z1827,Z1827⟩,⟨Z2674,(R Z6839 u28 28),Z2674,Z2674⟩⟩,⟨⟨(R u71 Z366 71),Z4506,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1125 u82 82) u118 118),(R Z5268 u107 107),(R (R Z1125 u82 82) u118 118),(R (R Z1125 u82 82) u118 118)⟩,⟨(R u7 Z1992 7),(R (R Z5751 u63 63) u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3107,(R Z7009 u98 98),Z3107,Z3107⟩⟩,⟨⟨Z519,(R (R Z4731 u63 63) u127 127),Z519,Z519⟩,⟨(R (R Z1337 u94 94) u122 122),Z5380,(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨(R (R (R Z2183 u98 98) u110 110) u122 122),(R (R Z5846 u63 63) u127 127),(R (R (R Z2183 u98 98) u110 110) u122 122),(R (R (R Z2183 u98 98) u110 110) u122 122)⟩,⟨Z3503,Z7220,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3859,(R (R Z7512 u28 28) u82 82),(R u65 Z26 65)⟩,⟨(R (R Z704 u94 94) u110 110),Z4886,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u128 Z1650 128),(R (R Z5559 u29 29) u45 45),(R u128 Z1650 128),(R u128 Z1650 128)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z6729 u116 116),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩⟩,⟨⟨Z285,Z4254,(R Z7753 u28 28),Z285⟩,⟨Z928,(R (R Z5032 u45 45) u53 53),Z928,Z928⟩,⟨Z1849,(R Z5668 u53 53),Z1849,Z1849⟩,⟨Z2832,(R Z6860 u98 98),Z2832,Z2832⟩⟩,⟨⟨(R u65 Z428 65),(R Z4575 u53 53),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1165 71),Z5295,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2030,(R Z5774 u114 114),Z2030,Z2030⟩,⟨Z3325,Z7049,Z3325,Z3325⟩⟩,⟨⟨Z559,(R Z4775 u107 107),Z559,Z559⟩,⟨Z1388,Z5409,Z1388,Z1388⟩,⟨Z2245,(R (R Z5868 u63 63) u127 127),Z2245,Z2245⟩,⟨Z3568,Z7258,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z3971 u63 63) u127 127),(R (R Z7610 u98 98) u116 116),(R u1 Z42 1)⟩,⟨(R u71 Z742 71),Z4924,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1726,(R (R (R Z5585 u29 29) u63 63) u127 127),Z1726,Z1726⟩,⟨(R u121 Z2548 121),Z6757,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 Z316 7),Z4330,(R Z7797 u98 98),(R u7 Z316 7)⟩,⟨(R u84 (R Z1017 u82 82) 84),(R (R Z5050 u63 63) u127 127),(R u84 (R Z1017 u82 82) 84),(R u84 (R Z1017 u82 82) 84)⟩,⟨Z1902,(R Z5695 u114 114),Z1902,Z1902⟩,⟨(R Z2877 u127 127),(R Z6903 u82 82),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨Z462,(R Z4630 u45 45),Z462,Z462⟩,⟨(R u84 Z1209 84),(R Z5321 u114 114),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2059,(R (R (R (R Z5795 u45 45) u63 63) u107 107) u127 127),Z2059,Z2059⟩,⟨Z3375,(R Z7132 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z583,(R Z4799 u29 29),Z583,Z583⟩,⟨Z1432,(R (R Z5453 u63 63) u127 127),Z1432,Z1432⟩,⟨Z2261,(R u61 (R Z6063 u28 28) 61),Z2261,Z2261⟩,⟨Z3633,Z7329,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4055,Z7668,(R u71 (R u65 Z127 65) 71)⟩,⟨Z780,Z4949,Z780,Z780⟩,⟨Z1797,(R (R Z5616 u63 63) u127 127),Z1797,Z1797⟩,⟨Z2652,(R (R Z6798 u82 82) u98 98),Z2652,Z2652⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4399 u29 29) u114 114),Z7823,(R u71 Z333 71)⟩,⟨Z1070,Z5237,Z1070,Z1070⟩,⟨Z1937,(R (R Z5716 u63 63) u127 127),Z1937,Z1937⟩,⟨(R u121 Z2957 121),Z6942,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z485,(R Z4686 u114 114),Z485,Z485⟩,⟨(R u121 Z1268 121),(R (R Z5351 u63 63) u127 127),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2081,(R (R Z5819 u45 45) u53 53),Z2081,Z2081⟩,⟨Z3437,Z7175,Z3437,Z3437⟩⟩,⟨⟨(R Z621 u45 45),(R Z4834 u53 53),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5506,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R Z2293 u107 107),(R u61 Z6307 61),(R Z2293 u107 107),(R Z2293 u107 107)⟩,⟨Z3694,(R Z7413 u28 28),Z3694,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3782,(R Z7465 u98 98),(R u1 Z13 1)⟩,⟨(R (R Z675 u30 30) u46 46),(R Z4869 u107 107),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R Z1605 u127 127),(R Z5540 u29 29),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R Z2449 u107 107),(R (R u61 Z6615 61) u98 98),(R Z2449 u107 107),(R Z2449 u107 107)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4215,(R (R Z7739 u28 28) u116 116),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u65 Z851 65),(R (R Z5011 u63 63) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1831,(R Z5648 u53 53),Z1831,Z1831⟩,⟨Z2683,(R Z6843 u28 28),Z2683,Z2683⟩⟩,⟨⟨(R u71 Z370 71),Z4515,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u7 Z1132 7),Z5274,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1997 7),(R (R Z5757 u53 53) u107 107),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u128 (R u126 Z3302 126) 128),Z7018,(R u128 (R u126 Z3302 126) 128),(R u128 (R u126 Z3302 126) 128)⟩⟩,⟨⟨(R Z541 u107 107),Z4741,(R Z541 u107 107),(R Z541 u107 107)⟩,⟨Z1358,(R Z5387 u107 107),Z1358,Z1358⟩,⟨(R (R (R Z2188 u98 98) u110 110) u122 122),(R Z5854 u114 114),(R (R (R Z2188 u98 98) u110 110) u122 122),(R (R (R Z2188 u98 98) u110 110) u122 122)⟩,⟨Z3521,(R Z7228 u28 28),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3863,(R (R Z7527 u28 28) u82 82),(R u65 Z30 65)⟩,⟨(R u7 Z713 7),(R (R Z4890 u53 53) u114 114),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u1 Z1672 1),(R (R (R (R Z5565 u29 29) u45 45) u63 63) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u128 Z2486 128),(R Z6740 u98 98),(R u128 Z2486 128),(R u128 Z2486 128)⟩⟩,⟨⟨Z289,(R Z4278 u107 107),(R Z7760 u28 28),Z289⟩,⟨(R Z942 u20 20),Z5037,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R (R Z1865 u98 98) u116 116),(R Z5673 u107 107),(R (R Z1865 u98 98) u116 116),(R (R Z1865 u98 98) u116 116)⟩,⟨Z2852,Z6865,Z2852,Z2852⟩⟩,⟨⟨Z440,(R (R Z4585 u63 63) u127 127),Z440,Z440⟩,⟨(R u71 Z1172 71),(R (R (R Z5302 u63 63) u114 114) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2042,(R Z5779 u53 53),Z2042,Z2042⟩,⟨Z3333,(R Z7072 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R Z570 u28 28),Z4782,(R Z570 u28 28),(R Z570 u28 28)⟩,⟨Z1392,Z5415,Z1392,Z1392⟩,⟨Z2249,(R (R Z5872 u63 63) u127 127),Z2249,Z2249⟩,⟨Z3575,(R Z7267 u98 98),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3994 u29 29),(R Z7616 u116 116),(R u65 Z62 65)⟩,⟨(R u71 Z749 71),Z4930,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1734,(R Z5594 u53 53),Z1734,Z1734⟩,⟨Z2576,(R Z6762 u116 116),Z2576,Z2576⟩⟩,⟨⟨(R u71 Z320 71),Z4350,(R (R Z7801 u98 98) u116 116),(R u71 Z320 71)⟩,⟨(R (R u84 Z1021 84) u116 116),(R (R Z5056 u63 63) u127 127),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1909,Z5700,Z1909,Z1909⟩,⟨Z2888,(R Z6909 u98 98),Z2888,Z2888⟩⟩,⟨⟨Z470,(R (R (R Z4647 u45 45) u63 63) u127 127),Z470,Z470⟩,⟨(R u84 Z1215 84),(R Z5329 u29 29),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2068,(R Z5800 u107 107),Z2068,Z2068⟩,⟨Z3386,(R Z7145 u98 98),Z3386,Z3386⟩⟩,⟨⟨Z587,(R Z4815 u29 29),Z587,Z587⟩,⟨Z1436,(R Z5469 u53 53),Z1436,Z1436⟩,⟨Z2281,(R (R u61 Z6095 61) u116 116),Z2281,Z2281⟩,⟨Z3649,(R Z7358 u28 28),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4067 u29 29),(R Z7690 u28 28),(R Z164 u20 20)⟩,⟨Z788,(R Z4968 u29 29),Z788,Z788⟩,⟨(R Z1815 u107 107),(R Z5623 u107 107),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2658,(R Z6810 u98 98),Z2658,Z2658⟩⟩,⟨⟨(R u7 Z338 7),(R (R (R Z4418 u29 29) u63 63) u127 127),(R Z7828 u116 116),(R u7 Z338 7)⟩,⟨Z1075,(R Z5241 u114 114),Z1075,Z1075⟩,⟨Z1954,(R (R Z5728 u45 45) u53 53),Z1954,Z1954⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z6968,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z489,(R (R (R Z4692 u63 63) u114 114) u127 127),Z489,Z489⟩,⟨(R u121 Z1276 121),(R (R Z5362 u63 63) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2119 121),(R (R Z5825 u45 45) u114 114),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3446,(R Z7192 u28 28),Z3446,Z3446⟩⟩,⟨⟨Z629,Z4839,Z629,Z629⟩,⟨(R Z1574 u29 29),(R Z5511 u29 29),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2336,(R u61 Z6335 61),Z2336,Z2336⟩,⟨Z3710,(R Z7421 u116 116),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3823,Z7482,(R u1 Z18 1)⟩,⟨Z679,(R Z4874 u107 107),Z679,Z679⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5545 u29 29) u114 114),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2453 u107 107) u127 127),(R u61 Z6675 61),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩⟩,⟨⟨Z247,(R Z4237 u53 53),(R (R Z7744 u28 28) u98 98),Z247⟩,⟨(R Z859 u82 82),Z5018,(R Z859 u82 82),(R Z859 u82 82)⟩,⟨Z1835,Z5653,Z1835,Z1835⟩,⟨Z2764,(R Z6847 u28 28),Z2764,Z2764⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4551 u63 63) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1141 7),(R (R Z5279 u107 107) u114 114),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2013 71),(R (R Z5764 u45 45) u53 53),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u128 (R u126 Z3306 126) 128),Z7024,(R u128 (R u126 Z3306 126) 128),(R u128 (R u126 Z3306 126) 128)⟩⟩,⟨⟨Z546,(R Z4747 u53 53),Z546,Z546⟩,⟨(R (R (R Z1365 u25 25) u28 28) u59 59),(R (R Z5393 u45 45) u53 53),(R (R (R Z1365 u25 25) u28 28) u59 59),(R (R (R Z1365 u25 25) u28 28) u59 59)⟩,⟨Z2207,(R (R Z5858 u53 53) u114 114),Z2207,Z2207⟩,⟨Z3531,(R Z7248 u28 28),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3875,(R Z7547 u82 82),(R u65 Z34 65)⟩,⟨(R u7 Z720 7),(R Z4894 u53 53),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1703 65),(R (R (R Z5573 u29 29) u53 53) u114 114),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u128 Z2490 128),Z6745,(R u128 Z2490 128),(R u128 Z2490 128)⟩⟩,⟨⟨Z293,(R (R Z4310 u63 63) u127 127),(R (R Z7764 u28 28) u116 116),Z293⟩,⟨(R u84 Z948 84),(R (R Z5041 u63 63) u127 127),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R Z1869 u116 116),(R Z5678 u107 107),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨Z2858,Z6874,Z2858,Z2858⟩⟩,⟨⟨Z450,(R Z4594 u107 107),Z450,Z450⟩,⟨Z1184,(R Z5308 u53 53),Z1184,Z1184⟩,⟨Z2047,(R Z5783 u53 53),Z2047,Z2047⟩,⟨Z3351,Z7079,Z3351,Z3351⟩⟩,⟨⟨Z574,Z4788,Z574,Z574⟩,⟨Z1424,(R (R (R Z5430 u29 29) u63 63) u127 127),Z1424,Z1424⟩,⟨Z2253,(R u61 Z6003 61),Z2253,Z2253⟩,⟨Z3611,(R Z7276 u116 116),Z3611,Z3611⟩⟩⟩,⟨⟨⟨Z88,Z4022,(R Z7630 u116 116),Z88⟩,⟨Z764,Z4937,Z764,Z764⟩,⟨Z1773,(R (R Z5607 u63 63) u127 127),Z1773,Z1773⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z6783 u28 28),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4379 u29 29),(R Z7808 u98 98),(R u71 Z325 71)⟩,⟨Z1051,Z5201,Z1051,Z1051⟩,⟨Z1920,(R (R (R Z5704 u53 53) u63 63) u127 127),Z1920,Z1920⟩,⟨(R (R Z2904 u54 54) u64 64),(R Z6915 u116 116),(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨Z477,(R Z4658 u53 53),Z477,Z477⟩,⟨Z1222,(R (R Z5336 u29 29) u53 53),Z1222,Z1222⟩,⟨Z2072,(R (R Z5804 u107 107) u114 114),Z2072,Z2072⟩,⟨Z3415,Z7155,Z3415,Z3415⟩⟩,⟨⟨Z591,(R (R Z4822 u29 29) u53 53),Z591,Z591⟩,⟨Z1443,(R Z5479 u107 107),Z1443,Z1443⟩,⟨Z2285,(R u61 Z6143 61),Z2285,Z2285⟩,⟨Z3663,Z7378,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z4099 u114 114),(R (R Z7695 u28 28) u116 116),(R u84 Z181 84)⟩,⟨Z798,(R (R (R Z4978 u29 29) u63 63) u127 127),Z798,Z798⟩,⟨Z1819,(R (R Z5628 u45 45) u53 53),Z1819,Z1819⟩,⟨(R Z2662 u116 116),Z6814,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u7 Z342 7),Z4450,(R Z7832 u116 116),(R u7 Z342 7)⟩,⟨Z1082,(R Z5249 u107 107),Z1082,Z1082⟩,⟨(R (R (R Z1975 u98 98) u110 110) u118 118),(R Z5738 u114 114),(R (R (R Z1975 u98 98) u110 110) u118 118),(R (R (R Z1975 u98 98) u110 110) u118 118)⟩,⟨(R (R Z3069 u107 107) u127 127),(R Z6980 u116 116),(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨Z493,(R (R Z4708 u63 63) u127 127),Z493,Z493⟩,⟨Z1282,Z5366,Z1282,Z1282⟩,⟨Z2136,(R (R Z5833 u45 45) u53 53),Z2136,Z2136⟩,⟨Z3469,(R Z7200 u116 116),Z3469,Z3469⟩⟩,⟨⟨Z638,Z4847,Z638,Z638⟩,⟨Z1580,(R (R Z5517 u29 29) u53 53),Z1580,Z1580⟩,⟨(R (R Z2345 u110 110) u125 125),(R u61 (R Z6411 u28 28) 61),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3722,Z7443,Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3829,(R Z7488 u116 116),(R u65 Z22 65)⟩,⟨(R Z700 u110 110),(R (R (R Z4882 u45 45) u63 63) u127 127),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u128 Z1639 128),(R (R (R Z5553 u29 29) u107 107) u114 114),(R u128 Z1639 128),(R u128 Z1639 128)⟩,⟨Z2463,(R u61 Z6699 61),Z2463,Z2463⟩⟩,⟨⟨Z269,Z4248,(R Z7749 u28 28),Z269⟩,⟨Z884,(R (R Z5025 u53 53) u107 107),Z884,Z884⟩,⟨Z1839,(R (R Z5662 u63 63) u127 127),Z1839,Z1839⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z6856 u98 98),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u65 Z421 65),Z4563,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u7 Z1149 7),(R (R Z5288 u45 45) u53 53),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2021 71),(R Z5770 u53 53),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3319,(R Z7034 u116 116),Z3319,Z3319⟩⟩,⟨⟨Z551,Z4768,Z551,Z551⟩,⟨Z1381,(R (R Z5402 u63 63) u127 127),Z1381,Z1381⟩,⟨(R Z2214 u59 59),(R (R (R Z5862 u63 63) u114 114) u127 127),(R Z2214 u59 59),(R Z2214 u59 59)⟩,⟨Z3547,(R Z7253 u28 28),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3919 u29 29),(R Z7593 u28 28),(R u1 Z38 1)⟩,⟨(R u71 Z733 71),Z4901,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1718,(R (R (R Z5580 u29 29) u63 63) u127 127),Z1718,Z1718⟩,⟨(R u128 Z2500 128),Z6752,(R u128 Z2500 128),(R u128 Z2500 128)⟩⟩,⟨⟨Z297,(R Z4315 u29 29),(R (R Z7768 u28 28) u116 116),Z297⟩,⟨(R u84 Z1001 84),(R Z5045 u114 114),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R (R Z1897 u45 45) u53 53),Z5691,(R (R Z1897 u45 45) u53 53),(R (R Z1897 u45 45) u53 53)⟩,⟨(R Z2873 u127 127),(R Z6879 u116 116),(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨Z456,(R Z4610 u107 107),Z456,Z456⟩,⟨Z1202,(R (R Z5312 u63 63) u127 127),Z1202,Z1202⟩,⟨Z2055,(R (R Z5788 u63 63) u127 127),Z2055,Z2055⟩,⟨Z3357,Z7104,Z3357,Z3357⟩⟩,⟨⟨Z578,(R Z4793 u114 114),Z578,Z578⟩,⟨(R u84 Z1428 84),Z5436,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2257,(R u61 Z6031 61),Z2257,Z2257⟩,⟨Z3617,Z7287,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4042,Z7639,(R u7 (R u1 Z101 1) 7)⟩,⟨Z775,Z4942,Z775,Z775⟩,⟨Z1788,(R Z5611 u114 114),Z1788,Z1788⟩,⟨Z2623,Z6789,Z2623,Z2623⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4387 u29 29) u107 107),(R (R Z7813 u98 98) u116 116),(R u71 Z329 71)⟩,⟨Z1058,(R (R Z5227 u29 29) u45 45),Z1058,Z1058⟩,⟨Z1924,Z5712,Z1924,Z1924⟩,⟨(R u128 Z2924 128),Z6926,(R u128 Z2924 128),(R u128 Z2924 128)⟩⟩,⟨⟨Z481,(R (R Z4672 u63 63) u127 127),Z481,Z481⟩,⟨(R u84 Z1226 84),(R Z5344 u45 45),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2077,(R (R (R (R Z5813 u53 53) u63 63) u107 107) u127 127),Z2077,Z2077⟩,⟨Z3427,(R Z7165 u116 116),Z3427,Z3427⟩⟩,⟨⟨Z597,(R Z4829 u107 107),Z597,Z597⟩,⟨Z1490,(R Z5496 u114 114),Z1490,Z1490⟩,⟨(R Z2289 u107 107),(R u61 Z6207 61),(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3677,Z7391,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4114,Z7713,(R u84 Z186 84)⟩,⟨Z807,Z4988,Z807,Z807⟩,⟨Z1823,(R Z5634 u53 53),Z1823,Z1823⟩,⟨Z2668,(R Z6831 u98 98),Z2668,Z2668⟩⟩,⟨⟨(R u71 Z362 71),Z4474,(R Z7846 u116 116),(R u71 Z362 71)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5258,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1984 7),Z5744,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64),(R (R Z6993 u28 28) u98 98),(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64),(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64)⟩⟩,⟨⟨Z512,(R (R Z4726 u63 63) u127 127),Z512,Z512⟩,⟨(R (R (R Z1312 u25 25) u28 28) u58 58),(R Z5374 u45 45),(R (R (R Z1312 u25 25) u28 28) u58 58),(R (R (R Z1312 u25 25) u28 28) u58 58)⟩,⟨(R (R Z2160 u41 41) u58 58),(R (R Z5839 u53 53) u114 114),(R (R Z2160 u41 41) u58 58),(R (R Z2160 u41 41) u58 58)⟩,⟨Z3491,(R Z7208 u82 82),Z3491,Z3491⟩⟩,⟨⟨Z647,(R Z4859 u107 107),Z647,Z647⟩,⟨Z1585,(R Z5530 u29 29),Z1585,Z1585⟩,⟨Z2406,(R (R u61 (R Z6539 u28 28) 61) u98 98),Z2406,Z2406⟩,⟨Z3756,(R Z7448 u28 28),Z3756,Z3756⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3763,(R Z7461 u98 98),(R u1 Z5 1)⟩,⟨Z653,Z4865,Z653,Z653⟩,⟨(R Z1602 u127 127),(R Z5537 u29 29),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2429,(R u61 Z6583 61),Z2429,Z2429⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4199 u29 29),(R (R Z7733 u28 28) u98 98),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u1 Z817 1),(R (R Z5001 u63 63) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1828,(R Z5641 u114 114),Z1828,Z1828⟩,⟨Z2677,(R (R Z6840 u28 28) u98 98),Z2677,Z2677⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4509 u63 63) u127 127),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5269 u45 45),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u7 Z1993 7),(R (R Z5752 u63 63) u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u128 Z3116 128),(R Z7012 u98 98),(R u128 Z3116 128),(R u128 Z3116 128)⟩⟩,⟨⟨Z522,Z4734,Z522,Z522⟩,⟨(R (R (R Z1339 u82 82) u94 94) u122 122),(R (R Z5381 u63 63) u127 127),(R (R (R Z1339 u82 82) u94 94) u122 122),(R (R (R Z1339 u82 82) u94 94) u122 122)⟩,⟨(R (R Z2185 u110 110) u122 122),(R (R (R Z5849 u53 53) u63 63) u127 127),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z3505,Z7222,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3860,(R Z7518 u82 82),(R u65 Z27 65)⟩,⟨Z705,Z4887,Z705,Z705⟩,⟨(R u128 Z1651 128),(R (R (R Z5562 u29 29) u45 45) u53 53),(R u128 Z1651 128),(R u128 Z1651 128)⟩,⟨(R Z2479 u64 64),Z6731,(R Z2479 u64 64),(R Z2479 u64 64)⟩⟩,⟨⟨Z286,(R Z4259 u29 29),(R Z7755 u28 28),Z286⟩,⟨(R Z938 u20 20),(R Z5033 u45 45),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1851,Z5669,Z1851,Z1851⟩,⟨(R Z2848 u53 53),(R (R Z6861 u98 98) u116 116),(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4576 u53 53),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1167 71),Z5296,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2032,(R (R Z5775 u53 53) u114 114),Z2032,Z2032⟩,⟨Z3326,Z7050,Z3326,Z3326⟩⟩,⟨⟨Z561,Z4777,Z561,Z561⟩,⟨Z1389,Z5410,Z1389,Z1389⟩,⟨Z2246,(R Z5869 u53 53),Z2246,Z2246⟩,⟨Z3569,(R Z7263 u116 116),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3974,Z7613,(R u1 Z43 1)⟩,⟨(R u71 Z745 71),Z4926,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1729,(R (R (R Z5586 u29 29) u63 63) u127 127),Z1729,Z1729⟩,⟨(R u121 Z2550 121),Z6759,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4334 u107 107),(R Z7798 u98 98),(R u7 Z317 7)⟩,⟨(R (R u84 (R Z1018 u82 82) 84) u116 116),(R Z5051 u53 53),(R (R u84 (R Z1018 u82 82) 84) u116 116),(R (R u84 (R Z1018 u82 82) 84) u116 116)⟩,⟨Z1903,(R Z5696 u114 114),Z1903,Z1903⟩,⟨Z2878,Z6904,Z2878,Z2878⟩⟩,⟨⟨Z465,(R (R Z4635 u45 45) u53 53),Z465,Z465⟩,⟨Z1210,Z5324,Z1210,Z1210⟩,⟨Z2061,(R (R Z5796 u107 107) u114 114),Z2061,Z2061⟩,⟨Z3382,(R Z7133 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z584,Z4803,Z584,Z584⟩,⟨Z1433,(R (R Z5463 u63 63) u127 127),Z1433,Z1433⟩,⟨Z2262,(R u61 Z6075 61),Z2262,Z2262⟩,⟨Z3642,Z7338,Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z141,Z4058,(R Z7680 u116 116),Z141⟩,⟨Z782,Z4950,Z782,Z782⟩,⟨Z1803,(R (R Z5617 u45 45) u107 107),Z1803,Z1803⟩,⟨Z2655,(R Z6800 u82 82),Z2655,Z2655⟩⟩,⟨⟨(R u7 Z335 7),(R Z4402 u29 29),Z7824,(R u7 Z335 7)⟩,⟨Z1072,(R Z5238 u107 107),Z1072,Z1072⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5718 u107 107),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u121 Z2961 121),(R Z6955 u82 82),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z486,(R (R (R Z4689 u63 63) u114 114) u127 127),Z486,Z486⟩,⟨(R u121 Z1270 121),(R Z5354 u107 107),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2082,(R (R (R Z5822 u45 45) u63 63) u127 127),Z2082,Z2082⟩,⟨Z3439,(R Z7178 u28 28),Z3439,Z3439⟩⟩,⟨⟨(R (R Z625 u29 29) u45 45),Z4835,(R (R Z625 u29 29) u45 45),(R (R Z625 u29 29) u45 45)⟩,⟨Z1553,(R (R Z5507 u63 63) u127 127),Z1553,Z1553⟩,⟨Z2294,(R u61 (R Z6311 u28 28) 61),Z2294,Z2294⟩,⟨Z3696,Z7416,Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3783,(R (R Z7466 u98 98) u116 116),(R u1 Z14 1)⟩,⟨(R (R Z676 u30 30) u46 46),(R (R Z4870 u107 107) u114 114),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1606,(R (R (R Z5541 u29 29) u63 63) u127 127),Z1606,Z1606⟩,⟨(R (R Z2450 u107 107) u127 127),(R u61 Z6635 61),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4223 u45 45),(R (R Z7741 u28 28) u98 98),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u65 Z853 65),Z5014,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1832,(R (R (R Z5649 u53 53) u63 63) u127 127),Z1832,Z1832⟩,⟨Z2757,(R Z6844 u28 28),Z2757,Z2757⟩⟩,⟨⟨Z386,(R Z4523 u45 45),Z386,Z386⟩,⟨(R u7 Z1135 7),Z5275,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2007 71),(R Z5758 u107 107),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u128 (R u126 Z3303 126) 128),Z7019,(R u128 (R u126 Z3303 126) 128),(R u128 (R u126 Z3303 126) 128)⟩⟩,⟨⟨(R Z543 u107 107),Z4744,(R Z543 u107 107),(R Z543 u107 107)⟩,⟨(R (R Z1362 u25 25) u28 28),(R Z5388 u107 107),(R (R Z1362 u25 25) u28 28),(R (R Z1362 u25 25) u28 28)⟩,⟨Z2194,(R Z5855 u114 114),Z2194,Z2194⟩,⟨Z3522,Z7231,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3864,(R (R Z7528 u28 28) u82 82),(R u65 Z31 65)⟩,⟨(R u7 Z714 7),(R Z4891 u114 114),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1698 65),(R (R Z5568 u29 29) u53 53),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2487,Z6741,Z2487,Z2487⟩⟩,⟨⟨Z290,Z4303,(R (R Z7761 u28 28) u116 116),Z290⟩,⟨(R u84 Z944 84),(R Z5038 u53 53),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R Z1866 u98 98),(R (R Z5674 u107 107) u114 114),(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨Z2854,Z6866,Z2854,Z2854⟩⟩,⟨⟨Z443,(R (R Z4586 u63 63) u127 127),Z443,Z443⟩,⟨(R u71 Z1174 71),Z5304,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2044,Z5780,Z2044,Z2044⟩,⟨Z3335,Z7075,Z3335,Z3335⟩⟩,⟨⟨(R Z571 u28 28),(R (R Z4783 u63 63) u127 127),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨Z1393,(R (R Z5416 u63 63) u127 127),Z1393,Z1393⟩,⟨Z2250,(R u61 Z5963 61),Z2250,Z2250⟩,⟨Z3579,(R (R Z7270 u98 98) u116 116),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4002,Z7624,(R u65 Z63 65)⟩,⟨(R u71 Z751 71),(R Z4933 u53 53),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1765,(R (R Z5597 u63 63) u127 127),Z1765,Z1765⟩,⟨(R (R (R Z2581 u49 49) u54 54) u58 58),Z6763,(R (R (R Z2581 u49 49) u54 54) u58 58),(R (R (R Z2581 u49 49) u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z321 71),Z4362,(R Z7802 u98 98),(R u71 Z321 71)⟩,⟨(R (R u84 (R Z1022 u82 82) 84) u116 116),Z5197,(R (R u84 (R Z1022 u82 82) 84) u116 116),(R (R u84 (R Z1022 u82 82) 84) u116 116)⟩,⟨Z1911,(R (R Z5701 u63 63) u127 127),Z1911,Z1911⟩,⟨Z2897,Z6910,Z2897,Z2897⟩⟩,⟨⟨Z472,(R (R (R Z4648 u45 45) u63 63) u127 127),Z472,Z472⟩,⟨(R u84 Z1219 84),(R Z5330 u29 29),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2069,(R (R (R Z5801 u63 63) u107 107) u127 127),Z2069,Z2069⟩,⟨Z3388,(R (R Z7150 u98 98) u116 116),Z3388,Z3388⟩⟩,⟨⟨Z588,(R Z4816 u29 29),Z588,Z588⟩,⟨(R u84 Z1437 84),Z5470,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2282,(R u61 Z6103 61),Z2282,Z2282⟩,⟨Z3651,(R Z7359 u28 28),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4082,(R Z7692 u28 28),(R Z165 u20 20)⟩,⟨Z795,(R Z4969 u29 29),Z795,Z795⟩,⟨(R Z1816 u107 107),(R (R (R Z5624 u63 63) u107 107) u127 127),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2659,Z6811,Z2659,Z2659⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R Z4419 u29 29) u63 63) u127 127),Z7829,(R u7 Z339 7)⟩,⟨Z1076,(R Z5243 u53 53),Z1076,Z1076⟩,⟨(R (R (R Z1971 u98 98) u110 110) u118 118),(R (R (R Z5731 u45 45) u63 63) u127 127),(R (R (R Z1971 u98 98) u110 110) u118 118),(R (R (R Z1971 u98 98) u110 110) u118 118)⟩,⟨(R u121 Z3046 121),(R Z6972 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z490,Z4702,Z490,Z490⟩,⟨(R u121 Z1277 121),Z5363,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2126 121),(R (R (R (R Z5827 u45 45) u63 63) u114 114) u127 127),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3447,Z7195,Z3447,Z3447⟩⟩,⟨⟨Z631,(R Z4840 u107 107),Z631,Z631⟩,⟨(R (R Z1577 u29 29) u63 63),(R (R Z5512 u29 29) u107 107),(R (R Z1577 u29 29) u63 63),(R (R Z1577 u29 29) u63 63)⟩,⟨Z2339,(R (R u61 Z6343 61) u116 116),Z2339,Z2339⟩,⟨Z3713,(R Z7434 u28 28),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3824,Z7483,(R u65 Z19 65)⟩,⟨Z680,(R (R (R Z4875 u63 63) u107 107) u127 127),Z680,Z680⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R Z5547 u29 29) u53 53),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2454,(R u61 Z6679 61),Z2454,Z2454⟩⟩,⟨⟨Z262,(R Z4239 u53 53),(R (R Z7745 u28 28) u98 98),Z262⟩,⟨Z871,Z5019,Z871,Z871⟩,⟨Z1836,Z5656,Z1836,Z1836⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z6848 u98 98),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4554 u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1143 7),(R Z5283 u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2016 71),(R (R (R Z5767 u45 45) u63 63) u127 127),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u128 (R Z3315 u127 127) 128),(R Z7025 u116 116),(R u128 (R Z3315 u127 127) 128),(R u128 (R Z3315 u127 127) 128)⟩⟩,⟨⟨Z547,Z4748,Z547,Z547⟩,⟨Z1374,(R Z5394 u45 45),Z1374,Z1374⟩,⟨(R (R Z2210 u41 41) u59 59),(R (R (R (R Z5859 u53 53) u63 63) u114 114) u127 127),(R (R Z2210 u41 41) u59 59),(R (R Z2210 u41 41) u59 59)⟩,⟨Z3533,(R (R Z7249 u28 28) u98 98),Z3533,Z3533⟩⟩⟩,⟨⟨⟨Z35,Z3881,(R (R Z7562 u82 82) u116 116),Z35⟩,⟨(R u7 Z722 7),Z4896,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1704 65),(R (R Z5574 u29 29) u114 114),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u128 Z2497 128),(R Z6746 u116 116),(R u128 Z2497 128),(R u128 Z2497 128)⟩⟩,⟨⟨Z294,(R (R Z4311 u63 63) u127 127),(R Z7765 u28 28),Z294⟩,⟨(R u84 Z950 84),(R Z5042 u114 114),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R (R Z1870 u98 98) u116 116),(R (R (R Z5679 u63 63) u107 107) u127 127),(R (R Z1870 u98 98) u116 116),(R (R Z1870 u98 98) u116 116)⟩,⟨Z2863,Z6875,Z2863,Z2863⟩⟩,⟨⟨Z452,(R Z4595 u107 107),Z452,Z452⟩,⟨Z1191,(R (R (R Z5309 u53 53) u63 63) u127 127),Z1191,Z1191⟩,⟨Z2048,(R (R (R Z5785 u53 53) u63 63) u127 127),Z2048,Z2048⟩,⟨Z3352,(R Z7080 u116 116),Z3352,Z3352⟩⟩,⟨⟨Z575,Z4789,Z575,Z575⟩,⟨(R u84 Z1425 84),Z5431,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2254,(R u61 Z6015 61),Z2254,Z2254⟩,⟨Z3613,Z7277,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4026 u114 114),Z7631,(R u7 (R u1 Z89 1) 7)⟩,⟨Z770,(R Z4938 u29 29),Z770,Z770⟩,⟨Z1779,(R Z5608 u107 107),Z1779,Z1779⟩,⟨Z2613,(R Z6785 u98 98),Z2613,Z2613⟩⟩,⟨⟨(R u71 Z326 71),(R Z4381 u29 29),(R Z7809 u98 98),(R u71 Z326 71)⟩,⟨Z1053,(R (R Z5207 u63 63) u127 127),Z1053,Z1053⟩,⟨Z1921,Z5705,Z1921,Z1921⟩,⟨(R u128 Z2912 128),Z6920,(R u128 Z2912 128),(R u128 Z2912 128)⟩⟩,⟨⟨Z478,Z4666,Z478,Z478⟩,⟨Z1223,(R Z5337 u29 29),Z1223,Z1223⟩,⟨Z2073,(R (R Z5805 u107 107) u114 114),Z2073,Z2073⟩,⟨Z3422,(R Z7156 u116 116),Z3422,Z3422⟩⟩,⟨⟨Z593,(R Z4823 u29 29),Z593,Z593⟩,⟨Z1484,(R (R (R Z5480 u63 63) u107 107) u127 127),Z1484,Z1484⟩,⟨Z2286,(R u61 Z6151 61),Z2286,Z2286⟩,⟨Z3668,Z7379,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4102,(R Z7696 u28 28),(R u84 Z183 84)⟩,⟨Z799,(R Z4985 u114 114),Z799,Z799⟩,⟨Z1820,(R Z5629 u45 45),Z1820,Z1820⟩,⟨(R Z2663 u116 116),Z6815,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u7 Z343 7),Z4462,(R Z7838 u116 116),(R u7 Z343 7)⟩,⟨Z1088,Z5251,Z1088,Z1088⟩,⟨(R (R (R Z1976 u98 98) u110 110) u118 118),(R Z5740 u114 114),(R (R (R Z1976 u98 98) u110 110) u118 118),(R (R (R Z1976 u98 98) u110 110) u118 118)⟩,⟨Z3071,(R Z6982 u28 28),Z3071,Z3071⟩⟩,⟨⟨Z497,(R Z4716 u53 53),Z497,Z497⟩,⟨Z1288,Z5370,Z1288,Z1288⟩,⟨Z2151,(R (R (R (R Z5834 u45 45) u53 53) u63 63) u127 127),Z2151,Z2151⟩,⟨Z3470,(R Z7202 u82 82),Z3470,Z3470⟩⟩,⟨⟨Z641,(R (R Z4848 u63 63) u127 127),Z641,Z641⟩,⟨Z1581,(R (R (R Z5520 u29 29) u63 63) u127 127),Z1581,Z1581⟩,⟨(R (R Z2346 u110 110) u125 125),(R (R u61 Z6443 61) u116 116),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3750,(R Z7444 u28 28),Z3750,Z3750⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3830,(R (R Z7502 u28 28) u82 82),(R u65 Z23 65)⟩,⟨(R (R Z701 u94 94) u110 110),(R Z4883 u114 114),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1640,(R (R (R Z5555 u29 29) u53 53) u107 107),Z1640,Z1640⟩,⟨Z2472,(R Z6721 u28 28),Z2472,Z2472⟩⟩,⟨⟨Z270,(R (R Z4249 u63 63) u127 127),(R Z7750 u28 28),Z270⟩,⟨(R Z885 u20 20),(R Z5026 u107 107),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1842,(R Z5663 u107 107),Z1842,Z1842⟩,⟨(R Z2771 u125 125),(R Z6857 u98 98),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4566 u114 114),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1158 71),(R (R (R Z5291 u45 45) u63 63) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2022 71),Z5771,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3321,Z7038,Z3321,Z3321⟩⟩,⟨⟨Z553,Z4771,Z553,Z553⟩,⟨Z1384,(R Z5403 u114 114),Z1384,Z1384⟩,⟨Z2242,(R (R (R Z5865 u53 53) u63 63) u127 127),Z2242,Z2242⟩,⟨Z3550,(R Z7254 u28 28),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3935,(R Z7594 u28 28),(R u1 Z39 1)⟩,⟨(R u71 Z736 71),(R (R Z4902 u63 63) u127 127),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1720,(R (R Z5581 u29 29) u53 53),Z1720,Z1720⟩,⟨(R Z2502 u110 110),Z6753,(R Z2502 u110 110),(R Z2502 u110 110)⟩⟩,⟨⟨Z298,Z4318,Z7777,Z298⟩,⟨(R u84 Z1002 84),(R (R (R Z5046 u63 63) u114 114) u127 127),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1898,(R (R Z5692 u63 63) u127 127),Z1898,Z1898⟩,⟨Z2874,Z6880,Z2874,Z2874⟩⟩,⟨⟨Z459,(R Z4614 u107 107),Z459,Z459⟩,⟨(R Z1203 u20 20),Z5314,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2056,(R (R (R Z5790 u45 45) u107 107) u114 114),Z2056,Z2056⟩,⟨Z3359,(R Z7105 u116 116),Z3359,Z3359⟩⟩,⟨⟨Z579,Z4796,Z579,Z579⟩,⟨(R u84 Z1429 84),(R Z5439 u53 53),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2258,(R u61 Z6035 61),Z2258,Z2258⟩,⟨Z3618,(R Z7288 u116 116),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4046 u63 63) u127 127),(R Z7641 u116 116),(R u71 (R u65 Z115 65) 71)⟩,⟨Z776,(R Z4944 u45 45),Z776,Z776⟩,⟨Z1791,(R Z5613 u53 53),Z1791,Z1791⟩,⟨Z2632,Z6790,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4389 u29 29) u45 45),(R (R Z7815 u98 98) u116 116),(R u71 Z330 71)⟩,⟨Z1062,(R (R Z5231 u29 29) u53 53),Z1062,Z1062⟩,⟨Z1925,(R Z5713 u53 53),Z1925,Z1925⟩,⟨(R (R Z2927 u116 116) u118 118),Z6927,(R (R Z2927 u116 116) u118 118),(R (R Z2927 u116 116) u118 118)⟩⟩,⟨⟨Z482,(R Z4674 u114 114),Z482,Z482⟩,⟨(R u84 Z1227 84),Z5345,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2078,(R Z5814 u107 107),Z2078,Z2078⟩,⟨Z3428,Z7167,Z3428,Z3428⟩⟩,⟨⟨Z598,(R Z4830 u45 45),Z598,Z598⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R (R Z5498 u63 63) u114 114) u127 127),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R Z2290 u107 107),(R u61 Z6215 61),(R Z2290 u107 107),(R Z2290 u107 107)⟩,⟨Z3689,(R Z7393 u116 116),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),(R (R Z4118 u63 63) u127 127),(R Z7716 u116 116),(R u84 Z187 84)⟩,⟨Z808,Z4989,Z808,Z808⟩,⟨Z1824,Z5635,Z1824,Z1824⟩,⟨Z2669,Z6833,Z2669,Z2669⟩⟩,⟨⟨(R u71 Z363 71),(R Z4478 u107 107),(R Z7849 u116 116),(R u71 Z363 71)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5261,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u7 Z1986 7),Z5745,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z6995 u28 28),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z514,(R (R Z4727 u63 63) u127 127),Z514,Z514⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5375,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R (R (R Z2161 u41 41) u46 46) u58 58),(R Z5841 u114 114),(R (R (R Z2161 u41 41) u46 46) u58 58),(R (R (R Z2161 u41 41) u46 46) u58 58)⟩,⟨Z3498,(R (R Z7213 u82 82) u116 116),Z3498,Z3498⟩⟩,⟨⟨Z649,Z4861,Z649,Z649⟩,⟨Z1590,(R (R (R Z5531 u29 29) u63 63) u127 127),Z1590,Z1590⟩,⟨Z2408,(R u61 (R Z6543 u28 28) 61),Z2408,Z2408⟩,⟨Z3759,(R Z7449 u28 28),Z3759,Z3759⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3776,(R Z7463 u98 98),(R u1 Z6 1)⟩,⟨Z654,Z4866,Z654,Z654⟩,⟨(R Z1603 u127 127),(R (R Z5538 u29 29) u53 53),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2431,(R u61 Z6599 61),Z2431,Z2431⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4211,(R Z7734 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u1 Z823 1),(R Z5004 u45 45),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1829,(R (R (R Z5642 u63 63) u114 114) u127 127),Z1829,Z1829⟩,⟨Z2678,(R Z6841 u28 28),Z2678,Z2678⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4510 u63 63) u127 127),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R (R Z1127 u82 82) u94 94) u118 118),Z5270,(R (R (R Z1127 u82 82) u94 94) u118 118),(R (R (R Z1127 u82 82) u94 94) u118 118)⟩,⟨(R u7 Z1995 7),(R Z5754 u107 107),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z3121 u116 116) u122 122),Z7016,(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨Z525,Z4735,Z525,Z525⟩,⟨(R (R (R Z1340 u82 82) u94 94) u122 122),(R Z5383 u107 107),(R (R (R Z1340 u82 82) u94 94) u122 122),(R (R (R Z1340 u82 82) u94 94) u122 122)⟩,⟨(R (R Z2186 u98 98) u122 122),(R (R Z5851 u63 63) u127 127),(R (R Z2186 u98 98) u122 122),(R (R Z2186 u98 98) u122 122)⟩,⟨Z3517,Z7224,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3861,(R (R Z7520 u82 82) u116 116),(R u65 Z28 65)⟩,⟨(R u7 Z707 7),(R (R Z4888 u63 63) u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1653 u94 94),(R (R Z5563 u29 29) u45 45),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6733,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩⟩,⟨⟨Z287,Z4274,(R (R Z7757 u28 28) u116 116),Z287⟩,⟨(R Z940 u20 20),(R (R (R Z5035 u45 45) u63 63) u127 127),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1853,Z5670,Z1853,Z1853⟩,⟨(R Z2850 u63 63),(R Z6862 u98 98),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u65 Z431 65),Z4578,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1169 71),(R (R Z5297 u63 63) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2035,(R Z5777 u114 114),Z2035,Z2035⟩,⟨Z3327,(R Z7051 u116 116),Z3327,Z3327⟩⟩,⟨⟨Z564,(R Z4778 u114 114),Z564,Z564⟩,⟨Z1390,(R (R Z5411 u63 63) u127 127),Z1390,Z1390⟩,⟨Z2247,(R (R (R Z5870 u53 53) u63 63) u127 127),Z2247,Z2247⟩,⟨Z3570,(R Z7265 u98 98),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3986,Z7614,(R u1 Z44 1)⟩,⟨(R u71 Z746 71),Z4927,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1731,Z5588,Z1731,Z1731⟩,⟨(R u121 Z2551 121),Z6760,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4339 u45 45),(R Z7799 u98 98),(R u71 Z318 71)⟩,⟨(R (R u84 (R Z1019 u82 82) 84) u116 116),(R (R (R Z5053 u53 53) u63 63) u127 127),(R (R u84 (R Z1019 u82 82) 84) u116 116),(R (R u84 (R Z1019 u82 82) 84) u116 116)⟩,⟨Z1905,(R (R (R Z5697 u63 63) u114 114) u127 127),Z1905,Z1905⟩,⟨Z2884,Z6906,Z2884,Z2884⟩⟩,⟨⟨Z467,(R (R (R Z4645 u45 45) u63 63) u127 127),Z467,Z467⟩,⟨Z1212,(R (R Z5326 u63 63) u127 127),Z1212,Z1212⟩,⟨Z2062,(R (R Z5798 u53 53) u107 107),Z2062,Z2062⟩,⟨Z3384,(R Z7134 u28 28),Z3384,Z3384⟩⟩,⟨⟨Z585,(R Z4804 u107 107),Z585,Z585⟩,⟨(R u84 Z1434 84),(R Z5464 u107 107),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2279,(R u61 Z6083 61),Z2279,Z2279⟩,⟨Z3644,Z7348,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4062,(R Z7683 u116 116),(R Z162 u20 20)⟩,⟨Z785,(R (R Z4951 u63 63) u127 127),Z785,Z785⟩,⟨(R Z1813 u107 107),(R (R Z5619 u107 107) u114 114),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2656,(R (R Z6804 u82 82) u116 116),Z2656,Z2656⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4407 u29 29) u53 53),(R Z7825 u116 116),(R u7 Z336 7)⟩,⟨Z1073,(R Z5239 u45 45),Z1073,Z1073⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R Z5721 u53 53) u107 107),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z2962 121),(R (R Z6957 u82 82) u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z487,(R (R (R Z4690 u63 63) u114 114) u127 127),Z487,Z487⟩,⟨(R u121 Z1271 121),Z5356,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2115 121),(R (R Z5823 u45 45) u114 114),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3441,Z7181,Z3441,Z3441⟩⟩,⟨⟨Z626,Z4836,Z626,Z626⟩,⟨Z1558,(R (R Z5508 u63 63) u127 127),Z1558,Z1558⟩,⟨Z2332,(R u61 Z6323 61),Z2332,Z2332⟩,⟨Z3707,Z7418,Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3789,Z7469,(R u1 Z15 1)⟩,⟨(R (R Z677 u30 30) u46 46),(R (R Z4872 u53 53) u107 107),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1614,(R (R Z5542 u29 29) u107 107),Z1614,Z1614⟩,⟨(R Z2451 u127 127),(R u61 Z6639 61),(R Z2451 u127 127),(R Z2451 u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4227,(R (R Z7742 u28 28) u98 98),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u65 Z854 65),(R Z5015 u114 114),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1833,(R (R Z5651 u63 63) u127 127),Z1833,Z1833⟩,⟨Z2758,(R Z6845 u28 28),Z2758,Z2758⟩⟩,⟨⟨Z387,(R Z4540 u53 53),Z387,Z387⟩,⟨(R u7 Z1137 7),(R (R Z5276 u63 63) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2010 71),(R Z5759 u107 107),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u128 (R u126 Z3304 126) 128),(R Z7020 u116 116),(R u128 (R u126 Z3304 126) 128),(R u128 (R u126 Z3304 126) 128)⟩⟩,⟨⟨(R Z544 u107 107),(R Z4745 u114 114),(R Z544 u107 107),(R Z544 u107 107)⟩,⟨(R (R (R Z1363 u25 25) u28 28) u59 59),(R (R (R Z5389 u63 63) u107 107) u127 127),(R (R (R Z1363 u25 25) u28 28) u59 59),(R (R (R Z1363 u25 25) u28 28) u59 59)⟩,⟨Z2196,(R (R (R Z5856 u63 63) u114 114) u127 127),Z2196,Z2196⟩,⟨Z3528,Z7241,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3866,(R (R (R Z7529 u28 28) u82 82) u116 116),(R u65 Z32 65)⟩,⟨(R u7 Z716 7),(R Z4892 u114 114),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1700 65),(R Z5569 u29 29),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u128 Z2488 128),Z6743,(R u128 Z2488 128),(R u128 Z2488 128)⟩⟩,⟨⟨Z291,Z4306,(R Z7762 u28 28),Z291⟩,⟨(R u84 Z945 84),Z5039,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R (R Z1867 u98 98) u116 116),(R (R Z5676 u53 53) u107 107),(R (R Z1867 u98 98) u116 116),(R (R Z1867 u98 98) u116 116)⟩,⟨Z2855,(R Z6867 u116 116),Z2855,Z2855⟩⟩,⟨⟨Z444,(R (R Z4587 u63 63) u127 127),Z444,Z444⟩,⟨(R u71 Z1175 71),Z5305,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2045,Z5781,Z2045,Z2045⟩,⟨Z3337,Z7077,Z3337,Z3337⟩⟩,⟨⟨(R Z572 u28 28),(R Z4785 u29 29),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1421,(R (R Z5417 u63 63) u127 127),Z1421,Z1421⟩,⟨Z2251,(R u61 Z5971 61),Z2251,Z2251⟩,⟨Z3606,Z7273,Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4010,Z7627,(R u65 Z66 65)⟩,⟨Z754,Z4935,Z754,Z754⟩,⟨Z1767,(R Z5599 u107 107),Z1767,Z1767⟩,⟨(R (R (R Z2582 u49 49) u54 54) u58 58),(R Z6769 u28 28),(R (R (R Z2582 u49 49) u54 54) u58 58),(R (R (R Z2582 u49 49) u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4365 u63 63) u127 127),(R Z7804 u98 98),(R u71 Z322 71)⟩,⟨Z1023,Z5198,Z1023,Z1023⟩,⟨Z1914,(R Z5702 u53 53),Z1914,Z1914⟩,⟨(R (R Z2899 u54 54) u64 64),Z6911,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨Z473,(R Z4651 u114 114),Z473,Z473⟩,⟨(R u84 Z1220 84),(R (R Z5332 u29 29) u45 45),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2070,(R (R Z5802 u107 107) u114 114),Z2070,Z2070⟩,⟨Z3390,Z7153,Z3390,Z3390⟩⟩,⟨⟨Z589,(R (R Z4818 u29 29) u45 45),Z589,Z589⟩,⟨(R u84 Z1438 84),Z5471,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2283,(R u61 Z6111 61),Z2283,Z2283⟩,⟨Z3656,(R (R Z7360 u28 28) u116 116),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4086 u107 107),(R Z7693 u28 28),(R Z166 u20 20)⟩,⟨Z796,(R (R Z4971 u29 29) u45 45),Z796,Z796⟩,⟨(R Z1817 u107 107),(R Z5625 u45 45),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R Z2660 u116 116),Z6812,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z4420 u29 29) u63 63) u127 127),(R Z7830 u116 116),(R u7 Z340 7)⟩,⟨Z1077,(R (R Z5246 u63 63) u127 127),Z1077,Z1077⟩,⟨(R (R Z1973 u98 98) u118 118),(R Z5734 u53 53),(R (R Z1973 u98 98) u118 118),(R (R Z1973 u98 98) u118 118)⟩,⟨(R u121 Z3048 121),Z6976,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z491,(R (R Z4706 u63 63) u127 127),Z491,Z491⟩,⟨(R u121 Z1279 121),(R Z5364 u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2128 121),(R Z5829 u45 45),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3452,Z7198,Z3452,Z3452⟩⟩,⟨⟨Z632,Z4842,Z632,Z632⟩,⟨(R Z1578 u63 63),(R (R Z5513 u29 29) u45 45),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R (R Z2342 u110 110) u125 125),(R (R u61 Z6359 61) u82 82),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3715,Z7439,Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3827,(R Z7484 u116 116),(R u65 Z20 65)⟩,⟨Z683,(R (R Z4879 u45 45) u53 53),Z683,Z683⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5548 u29 29),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2459,(R (R u61 Z6683 61) u116 116),Z2459,Z2459⟩⟩,⟨⟨Z267,Z4243,(R (R (R Z7746 u28 28) u98 98) u116 116),Z267⟩,⟨Z873,(R (R Z5020 u63 63) u127 127),Z873,Z873⟩,⟨Z1837,(R Z5657 u114 114),Z1837,Z1837⟩,⟨(R (R Z2767 u118 118) u125 125),Z6853,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4559 u45 45),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u7 Z1146 7),(R (R (R Z5284 u63 63) u107 107) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2018 71),(R Z5768 u114 114),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3317,Z7026,Z3317,Z3317⟩⟩,⟨⟨Z548,Z4749,Z548,Z548⟩,⟨Z1375,(R (R (R Z5396 u45 45) u63 63) u127 127),Z1375,Z1375⟩,⟨(R (R Z2212 u41 41) u59 59),(R Z5860 u114 114),(R (R Z2212 u41 41) u59 59),(R (R Z2212 u41 41) u59 59)⟩,⟨Z3545,(R Z7250 u28 28),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3895,(R Z7590 u28 28),(R u1 Z36 1)⟩,⟨(R u7 Z723 7),(R (R Z4897 u63 63) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1706 u98 98),(R (R (R (R Z5576 u29 29) u63 63) u114 114) u127 127),(R Z1706 u98 98),(R Z1706 u98 98)⟩,⟨Z2498,Z6749,Z2498,Z2498⟩⟩,⟨⟨Z295,(R (R Z4312 u63 63) u127 127),(R (R Z7766 u28 28) u116 116),Z295⟩,⟨(R u84 Z952 84),(R (R Z5043 u53 53) u114 114),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1871,(R (R (R Z5686 u45 45) u63 63) u127 127),Z1871,Z1871⟩,⟨Z2864,(R Z6876 u116 116),Z2864,Z2864⟩⟩,⟨⟨Z453,(R (R Z4599 u107 107) u114 114),Z453,Z453⟩,⟨Z1196,Z5310,Z1196,Z1196⟩,⟨Z2052,Z5786,Z2052,Z2052⟩,⟨Z3353,(R Z7084 u82 82),Z3353,Z3353⟩⟩,⟨⟨Z576,(R Z4790 u107 107),Z576,Z576⟩,⟨Z1426,Z5433,Z1426,Z1426⟩,⟨Z2255,(R u61 Z6019 61),Z2255,Z2255⟩,⟨Z3615,Z7278,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4030,(R Z7633 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨Z771,Z4939,Z771,Z771⟩,⟨Z1782,(R Z5609 u45 45),Z1782,Z1782⟩,⟨Z2619,Z6786,Z2619,Z2619⟩⟩,⟨⟨(R u71 Z327 71),(R Z4383 u29 29),(R (R Z7810 u98 98) u116 116),(R u71 Z327 71)⟩,⟨Z1054,Z5212,Z1054,Z1054⟩,⟨Z1922,(R (R Z5706 u63 63) u127 127),Z1922,Z1922⟩,⟨(R u128 Z2913 128),(R Z6924 u98 98),(R u128 Z2913 128),(R u128 Z2913 128)⟩⟩,⟨⟨Z479,(R (R Z4670 u63 63) u127 127),Z479,Z479⟩,⟨Z1224,(R (R (R Z5339 u29 29) u63 63) u127 127),Z1224,Z1224⟩,⟨Z2074,(R (R (R (R Z5806 u63 63) u107 107) u114 114) u127 127),Z2074,Z2074⟩,⟨Z3424,Z7163,Z3424,Z3424⟩⟩,⟨⟨Z594,(R (R (R Z4825 u29 29) u63 63) u127 127),Z594,Z594⟩,⟨Z1485,(R (R (R Z5487 u45 45) u63 63) u127 127),Z1485,Z1485⟩,⟨Z2287,(R u61 Z6175 61),Z2287,Z2287⟩,⟨Z3670,Z7383,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z4107 u53 53),Z7698,(R u84 Z184 84)⟩,⟨Z805,Z4986,Z805,Z805⟩,⟨Z1821,(R (R (R Z5631 u45 45) u63 63) u127 127),Z1821,Z1821⟩,⟨(R Z2664 u116 116),(R Z6816 u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4466 u63 63) u127 127),(R Z7844 u116 116),(R u7 Z344 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5254 u53 53),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1977,(R Z5741 u114 114),Z1977,Z1977⟩,⟨(R (R (R Z3092 u58 58) u59 59) u64 64),Z6988,(R (R (R Z3092 u58 58) u59 59) u64 64),(R (R (R Z3092 u58 58) u59 59) u64 64)⟩⟩,⟨⟨Z499,(R (R (R Z4719 u53 53) u63 63) u127 127),Z499,Z499⟩,⟨(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),(R (R Z5372 u63 63) u127 127),(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58)⟩,⟨(R (R (R Z2157 u41 41) u46 46) u58 58),(R (R (R Z5836 u45 45) u63 63) u127 127),(R (R (R Z2157 u41 41) u46 46) u58 58),(R (R (R Z2157 u41 41) u46 46) u58 58)⟩,⟨Z3471,(R Z7204 u82 82),Z3471,Z3471⟩⟩,⟨⟨Z644,(R Z4851 u45 45),Z644,Z644⟩,⟨Z1582,(R Z5522 u29 29),Z1582,Z1582⟩,⟨(R Z2347 u125 125),(R u61 Z6519 61),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3753,(R (R Z7445 u28 28) u98 98),Z3753,Z3753⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3854,(R Z7508 u82 82),(R u65 Z24 65)⟩,⟨(R (R Z702 u94 94) u110 110),Z4884,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u128 Z1641 128),(R (R Z5556 u29 29) u107 107),(R u128 Z1641 128),(R u128 Z1641 128)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6723 u98 98),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩⟩,⟨⟨Z272,(R (R Z4250 u63 63) u127 127),(R Z7751 u28 28),Z272⟩,⟨(R Z888 u20 20),(R Z5027 u107 107),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1843,Z5665,Z1843,Z1843⟩,⟨Z2825,(R Z6858 u98 98),Z2825,Z2825⟩⟩,⟨⟨(R u65 Z424 65),Z4570,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1161 71),(R Z5292 u114 114),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2023 71),Z5772,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3322,(R Z7043 u28 28),Z3322,Z3322⟩⟩,⟨⟨Z555,Z4772,Z555,Z555⟩,⟨Z1385,(R Z5405 u114 114),Z1385,Z1385⟩,⟨Z2243,Z5866,Z2243,Z2243⟩,⟨Z3564,(R (R Z7255 u28 28) u116 116),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3939 u107 107),(R Z7596 u28 28),(R u1 Z40 1)⟩,⟨(R u71 Z739 71),(R (R Z4903 u63 63) u127 127),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1723,(R (R Z5582 u29 29) u53 53),Z1723,Z1723⟩,⟨(R u121 Z2544 121),(R Z6754 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u7 Z306 7),Z4322,Z7779,(R u7 Z306 7)⟩,⟨(R u84 Z1004 84),(R Z5047 u53 53),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1899,(R Z5693 u114 114),Z1899,Z1899⟩,⟨(R Z2875 u127 127),(R Z6881 u116 116),(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨Z460,(R (R (R Z4618 u63 63) u107 107) u127 127),Z460,Z460⟩,⟨(R Z1205 u20 20),(R Z5318 u107 107),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2057,(R (R (R Z5792 u45 45) u53 53) u107 107),Z2057,Z2057⟩,⟨Z3372,(R (R Z7129 u28 28) u98 98),Z3372,Z3372⟩⟩,⟨⟨Z581,Z4797,Z581,Z581⟩,⟨Z1430,Z5440,Z1430,Z1430⟩,⟨Z2259,(R u61 Z6043 61),Z2259,Z2259⟩,⟨Z3619,Z7289,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4047 u63 63) u127 127),(R Z7648 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨Z777,Z4945,Z777,Z777⟩,⟨Z1792,Z5614,Z1792,Z1792⟩,⟨(R (R Z2634 u49 49) u59 59),(R Z6791 u116 116),(R (R Z2634 u49 49) u59 59),(R (R Z2634 u49 49) u59 59)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4391 u29 29) u45 45),(R (R Z7817 u98 98) u116 116),(R u71 Z331 71)⟩,⟨Z1064,(R (R (R Z5234 u29 29) u63 63) u127 127),Z1064,Z1064⟩,⟨Z1928,Z5714,Z1928,Z1928⟩,⟨(R u121 Z2955 121),(R Z6936 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z483,(R (R Z4680 u53 53) u114 114),Z483,Z483⟩,⟨Z1232,(R Z5346 u114 114),Z1232,Z1232⟩,⟨Z2079,(R (R (R Z5815 u63 63) u107 107) u127 127),Z2079,Z2079⟩,⟨Z3433,(R Z7168 u116 116),Z3433,Z3433⟩⟩,⟨⟨Z599,Z4831,Z599,Z599⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R Z5502 u63 63) u127 127),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R Z2291 u107 107),(R (R u61 Z6227 61) u116 116),(R Z2291 u107 107),(R Z2291 u107 107)⟩,⟨Z3691,(R (R Z7401 u28 28) u82 82),Z3691,Z3691⟩⟩⟩,⟨⟨⟨Z189,(R (R Z4119 u63 63) u127 127),Z7723,Z189⟩,⟨Z809,(R (R Z4990 u63 63) u127 127),Z809,Z809⟩,⟨Z1825,Z5636,Z1825,Z1825⟩,⟨Z2671,Z6835,Z2671,Z2671⟩⟩,⟨⟨(R u71 Z364 71),Z4486,(R Z7851 u116 116),(R u71 Z364 71)⟩,⟨Z1105,Z5265,Z1105,Z1105⟩,⟨(R u7 Z1987 7),(R (R (R Z5749 u53 53) u63 63) u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u128 Z3103 128),(R Z6997 u28 28),(R u128 Z3103 128),(R u128 Z3103 128)⟩⟩,⟨⟨Z515,(R (R Z4728 u63 63) u127 127),Z515,Z515⟩,⟨Z1317,(R Z5376 u114 114),Z1317,Z1317⟩,⟨(R (R Z2162 u46 46) u58 58),(R (R (R Z5842 u63 63) u114 114) u127 127),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3500,(R Z7217 u28 28),Z3500,Z3500⟩⟩,⟨⟨Z650,(R Z4862 u114 114),Z650,Z650⟩,⟨Z1591,(R Z5532 u29 29),Z1591,Z1591⟩,⟨(R Z2423 u45 45),(R u61 (R Z6551 u28 28) 61),(R Z2423 u45 45),(R Z2423 u45 45)⟩,⟨Z3760,(R Z7450 u28 28),Z3760,Z3760⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34280 ok34280)
