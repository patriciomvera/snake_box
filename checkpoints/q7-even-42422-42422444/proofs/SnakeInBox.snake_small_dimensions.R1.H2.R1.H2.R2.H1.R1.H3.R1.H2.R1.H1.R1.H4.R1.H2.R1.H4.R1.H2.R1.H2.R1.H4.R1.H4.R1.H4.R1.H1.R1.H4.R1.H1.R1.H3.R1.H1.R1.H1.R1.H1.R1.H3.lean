import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s29019 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 10201653374) (lf 57349) (lf 57349)) (node (lf 1515697) (lf 918834387058524214) (lf 1515697) (lf 1515697)) (node (lf 114912455598217) (lf 1103512763877933126) (lf 114912455598217) (lf 114912455598217)) (node (lf 1876169) (lf 7453367412465659838520) (lf 1876169) (lf 1876169))) (node (node (lf 7379382255801213173892) (lf 85772107989020) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 106114751766673) (lf 1008911877164236864) (lf 106114751766673) (lf 106114751766673)) (node (lf 62128917192783) (lf 6272559594774731063308) (lf 62128917192783) (lf 62128917192783)) (lf 16712130743)) (node (node (lf 10182981059645083369476) (lf 1117012564556841050) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12416622745) (lf 116556689178708) (lf 12416622745) (lf 12416622745)) (node (lf 53332287348821) (lf 828743701202665492) (lf 53332287348821) (lf 53332287348821)) (lf 3162395)) (node (node (lf 1297089473536073756) (lf 1035922480751755308) (lf 1297089473536073756) (lf 1297089473536073756)) (node (lf 46734412161093) (lf 1103489670777962516) (lf 46734412161093) (lf 46734412161093)) (node (lf 6510338081) (lf 999883785980543002) (lf 6510338081) (lf 6510338081)) (lf 3457357))) (node (node (node (lf 1597573) (lf 981884783653765174) (lf 1597573) (lf 1597573)) (node (lf 26941055082509) (lf 1026920779055136822) (lf 26941055082509) (lf 26941055082509)) (node (lf 1679437) (lf 74772696449032) (lf 1679437) (lf 1679437)) (node (lf 15906676909) (lf 8781532989073698357310) (lf 15906676909) (lf 15906676909))) (node (node (lf 112710479126669) (lf 864790094702706740) (lf 112710479126669) (lf 112710479126669)) (node (lf 1387139475112869924) (lf 918844283602698312) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 8265082710607389065360) (lf 792710503452557324) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 69826438225983)) (node (node (lf 7822230220957683957892) (lf 819740901605031964) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12684992669) (lf 119855224062042) (lf 12684992669) (lf 12684992669)) (node (lf 52232909840411) (lf 130849265942550) (lf 52232909840411) (lf 52232909840411)) (lf 3227941)) (node (node (lf 8338730055520019054755) (lf 864790092018352180) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 117111747289221) (lf 134703328296992) (lf 117111747289221) (lf 117111747289221)) (node (lf 15369789603) (lf 8781478931584518651940) (lf 15369789603) (lf 15369789603)) (lf 3227993))) (node (node (node (lf 4630618117) (lf 918844280247222279) (lf 4630618117) (lf 4630618117)) (node (lf 1433647) (lf 116556688949306) (lf 1433647) (lf 1433647)) (node (lf 130306155323533) (lf 7674593206973476683784) (lf 130306155323533) (lf 130306155323533)) (node (lf 974931) (lf 1071965570348023878) (lf 974931) (lf 974931))) (node (node (lf 1433745) (lf 123155503644730) (lf 1433745) (lf 1433745)) (node (lf 34638441930791) (lf 1026930673720262728) (lf 34638441930791) (lf 34638441930791)) (node (lf 14698569875) (lf 765688908372852748) (lf 14698569875) (lf 14698569875)) (lf 3293443)) (node (node (lf 10404224881745549475850) (lf 963856089681149980) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 105015575691422) (lf 126452293828710) (lf 105015575691422) (lf 105015575691422)) (node (lf 14832853197) (lf 891820483057057814) (lf 14832853197) (lf 14832853197)) (lf 3309873)) (node (node (lf 99517413499013) (lf 963869284760207412) (lf 99517413499013) (lf 99517413499013)) (node (lf 98531217821735768159698950) (lf 1103496269055787046) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15906676901) (lf 7305766428382346068006) (lf 15906676901) (lf 15906676901)) (lf 3391845))) (node (node (node (lf 319495) (lf 123154631475296) (lf 319495) (lf 319495)) (node (lf 12819226795) (lf 9150503900445091135552) (lf 12819226795) (lf 12819226795)) (node (lf 7449731147) (lf 882780299661443080) (lf 7449731147) (lf 7449731147)) (lf 2040053)) (node (node (lf 936845489248239752) (lf 954875281389813836) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 35737953558581) (lf 112158642667596) (lf 35737953558581) (lf 35737953558581)) (node (lf 1761367) (lf 7305604288900155785236) (lf 1761367) (lf 1761367)) (lf 3211535)) (node (node (lf 1279038238836817932) (lf 7822320301741961707564) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 106115624272048) (lf 1103496267042521096) (lf 106115624272048) (lf 106115624272048)) (node (lf 12913288357932668993614) (lf 7453232287984164061210) (lf 12913288357932668993614) (lf 12913288357932668993614)) (lf 3195205)) (node (node (lf 11879637157) (lf 1035927976698921014) (lf 11879637157) (lf 11879637157)) (node (lf 44535120453641) (lf 1103489673193881656) (lf 44535120453641) (lf 44535120453641)) (node (lf 15503777959) (lf 828759094365454384) (lf 15503777959) (lf 15503777959)) (lf 3539321)))) (node (node (node (node (lf 548869) (lf 1116978478823964700) (lf 548869) (lf 548869)) (node (lf 1400875) (lf 9150539923744552026166) (lf 1400875) (lf 1400875)) (node (lf 1663051) (lf 134705073340504) (lf 1663051) (lf 1663051)) (node (lf 16040878251) (lf 7674737348549831868472) (lf 16040878251) (lf 16040878251))) (node (node (lf 614411) (lf 981870490875019292) (lf 614411) (lf 614411)) (node (lf 3959857203) (lf 9150611986836148224064) (lf 3959857203) (lf 3959857203)) (node (lf 62128917192777) (lf 7231790286609372577804) (lf 62128917192777) (lf 62128917192777)) (lf 1117028512710705334)) (node (node (lf 117110136283283) (lf 1117015863091724384) (lf 117110136283283) (lf 117110136283283)) (node (lf 16711688377) (lf 1008923971792142422) (lf 16711688377) (lf 16711688377)) (node (lf 66526963769431) (lf 891794095985967124) (lf 66526963769431) (lf 66526963769431)) (lf 3326235)) (node (node (lf 2617548835) (lf 7527091336166825705524) (lf 2617548835) (lf 2617548835)) (node (lf 97926681115943860034904130) (lf 16441933846) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 123709958095056) (lf 891813885987192864) (lf 123709958095056) (lf 123709958095056)) (lf 3260753))) (node (node (node (lf 1597579) (lf 100064887291958) (lf 1597579) (lf 1597579)) (node (lf 97318390292621) (lf 1116992771199991862) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535388872717) (lf 6493947543058389352456) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129856897071) (lf 1071961172301512766) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 6346382602072256233604) (lf 1035926880543096884) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 103915996995749) (lf 9150539933640156676168) (lf 103915996995749) (lf 103915996995749)) (node (lf 1008921229187940496) (lf 7010456379322219577356) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 1040481)) (node (node (lf 1252047976952643590) (lf 8265006121918684200988) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 69823350956091) (lf 1026943868799320160) (lf 69823350956091) (lf 69823350956091)) (node (lf 121510733373595) (lf 828759092217905174) (lf 121510733373595) (lf 121510733373595)) (lf 3260711)) (node (node (lf 55528894341157) (lf 8265042163909842763828) (lf 55528894341157) (lf 55528894341157)) (node (lf 7822338331541218279556) (lf 1103483074781839396) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1859779) (lf 891802892078989348) (lf 1859779) (lf 1859779)) (lf 3440987))) (node (node (node (lf 10000343173) (lf 1117004867103031372) (lf 10000343173) (lf 10000343173)) (node (lf 7449485359) (lf 125352782102586) (lf 7449485359) (lf 7449485359)) (node (lf 8117504253868195217548) (lf 7453277314084833198088) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 679987) (lf 1071971067906162768) (lf 679987) (lf 679987))) (node (node (lf 1695883) (lf 954868684320047168) (lf 1695883) (lf 1695883)) (node (lf 101717107957927) (lf 1035937873914544200) (lf 101717107957927) (lf 101717107957927)) (node (lf 1531272257522516036) (lf 7674674273965792755724) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3211529)) (node (node (lf 120407060603027) (lf 9150593952646429409308) (lf 120407060603027) (lf 120407060603027)) (node (lf 35738356162593) (lf 1103463281693196296) (lf 35738356162593) (lf 35738356162593)) (node (lf 15101304989) (lf 114355115524118) (lf 15101304989) (lf 15101304989)) (lf 3473717)) (node (node (lf 56628540203047) (lf 1008905281033994292) (lf 56628540203047) (lf 56628540203047)) (node (lf 127008023044291) (lf 1103483075184492586) (lf 127008023044291) (lf 127008023044291)) (node (lf 61029808365607) (lf 7305793449980110340134) (lf 61029808365607) (lf 61029808365607)) (lf 3359079))) (node (node (node (lf 1630343) (lf 136348502524016) (lf 1630343) (lf 1630343)) (node (lf 16040583343) (lf 9150539929242110165056) (lf 16040583343) (lf 16040583343)) (node (lf 14027448523) (lf 891787498916200456) (lf 14027448523) (lf 14027448523)) (lf 2023543)) (node (node (lf 1812127763) (lf 1008922874964869204) (lf 1812127763) (lf 1812127763)) (node (lf 1405189058732695606) (lf 9150548947436481200212) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 52232641470535) (lf 828743699054985236) (lf 52232641470535) (lf 52232641470535)) (lf 3326223)) (node (node (lf 121506572181645) (lf 900814491930394668) (lf 121506572181645) (lf 121506572181645)) (node (lf 5033730115) (lf 1103473177566429196) (lf 5033730115) (lf 5033730115)) (node (lf 123710025162959) (lf 792718202718519322) (lf 123710025162959) (lf 123710025162959)) (lf 3211591)) (node (node (lf 11879637129) (lf 7379562420672666271798) (lf 11879637129) (lf 11879637129)) (node (lf 48933166948361) (lf 134702523154488) (lf 48933166948361) (lf 48933166948361)) (node (lf 135805726941383) (lf 855780692129726512) (lf 135805726941383) (lf 135805726941383)) (lf 3359103)))) (node (node (node (node (lf 548875) (lf 94567329038380) (lf 548875) (lf 548875)) (node (lf 10994520702000933650442) (lf 9150548930943806783542) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 12175202411205714526218) (lf 5682263782215928414216) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 130857723248810) (lf 936849883469054008) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 1663115) (lf 85772108431388) (lf 1663115) (lf 1663115)) (node (lf 12148170915) (lf 1035933475868033088) (lf 12148170915) (lf 12148170915)) (node (lf 12396716473473078771784) (lf 666609716570521612) (lf 12396716473473078771784) (lf 12396716473473078771784)) (lf 136905708437688)) (node (node (lf 117108257235077) (lf 125354527146084) (lf 117108257235077) (lf 117108257235077)) (node (lf 1414164371814629418) (lf 1035945569556414550) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 66526426865737) (lf 765696601867108374) (lf 66526426865737) (lf 66526426865737)) (lf 3522845)) (node (node (lf 11476967587) (lf 819754095744565300) (lf 11476967587) (lf 11476967587)) (node (lf 117111747289283) (lf 16442392598) (lf 117111747289283) (lf 117111747289283)) (node (lf 15101296848) (lf 891817184522125344) (lf 15101296848) (lf 15101296848)) (lf 3391829))) (node (node (node (lf 7158066364012550996100) (lf 900825483422728199) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 97318390243469) (lf 954868679756480570) (lf 97318390243469) (lf 97318390243469)) (node (lf 130306155323595) (lf 7453178234893030866952) (lf 130306155323595) (lf 130306155323595)) (node (lf 13503584177088541343790) (lf 8781541999571487998020) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 7527046286980775231620) (lf 864791194214334518) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 101716973625493) (lf 963880278936961096) (lf 101716973625493) (lf 101716973625493)) (node (lf 14430150867) (lf 765688905285763084) (lf 14430150867) (lf 14430150867)) (lf 991297)) (node (node (lf 101165338624136) (lf 7822320292945868685340) (lf 101165338624136) (lf 101165338624136)) (node (lf 69823216672815) (lf 123153758945376) (lf 69823216672815) (lf 69823216672815)) (node (lf 120410684874907) (lf 855785088431357974) (lf 120410684874907) (lf 120410684874907)) (lf 3195179)) (node (node (lf 12148056227) (lf 918833287546896436) (lf 12148056227) (lf 12148056227)) (node (lf 8412670172896167501956) (lf 1103496268921569316) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 195719848542276) (lf 7231952430489609371686) (lf 195719848542276) (lf 195719848542276)) (lf 3211615))) (node (node (node (lf 11074117765) (lf 117657073336406) (lf 11074117765) (lf 11074117765)) (node (lf 4228243495) (lf 136347898544186) (lf 4228243495) (lf 4228243495)) (node (lf 8707854109071898083468) (lf 828737104132898824) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 2007251)) (node (node (lf 1695919) (lf 918844285347528776) (lf 1695919) (lf 1695919)) (node (lf 105015642841255) (lf 954875278705459276) (lf 105015642841255) (lf 105015642841255)) (node (lf 121510330785941) (lf 855760900920426508) (lf 121510330785941) (lf 121510330785941)) (lf 3326217)) (node (node (lf 981870491076804746) (lf 1116978477548830748) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 4362477601) (lf 1103473177297993736) (lf 4362477601) (lf 4362477601)) (node (lf 1826911) (lf 738675003700281370) (lf 1826911) (lf 1826911)) (lf 3277113)) (node (node (lf 10847144912193109417990) (lf 9150620987438333214772) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 8486466154191170060422) (lf 1103483075587145776) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13208400242012121219142) (lf 936839987864404006) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3482023))) (node (node (node (lf 1188989884648439812) (lf 8456634379) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 62126769446957) (lf 8265123235300205346880) (lf 62126769446957) (lf 62126769446957)) (node (lf 13893198023) (lf 8191291192222633558024) (lf 13893198023) (lf 13893198023)) (lf 8121147447)) (node (node (lf 14161191059) (lf 1117009266021957716) (lf 14161191059) (lf 14161191059)) (node (lf 106115288719513) (lf 1008922873220038740) (lf 106115288719513) (lf 106115288719513)) (node (lf 122609976631495) (lf 738671708655091732) (lf 122609976631495) (lf 122609976631495)) (lf 3227925)) (node (node (lf 990895282651873420) (lf 963864885774172204) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 14161584323) (lf 1103496267310956556) (lf 14161584323) (lf 14161584323)) (node (lf 1008928926708973726) (lf 8191183115727181119514) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3342663)) (node (node (lf 1368201) (lf 8412580088802280210486) (lf 1368201) (lf 1368201)) (node (lf 12101460473106039095304) (lf 1103490773108179006) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 9076870067985174806694) (lf 1071953475720118320) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 94568201674796)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1116991672963498036) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1417261) (lf 9150593966940080570422) (lf 1417261) (lf 1417261)) (node (lf 14698520779) (lf 693629111150755848) (lf 14698520779) (lf 14698520779)) (node (lf 1941733) (lf 8781650079365475319864) (lf 1941733) (lf 1941733))) (node (node (lf 9887797112474035109892) (lf 900814493675225132) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 819754100241744018) (lf 8043699260418551283784) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 123709085556937) (lf 76967961608204) (lf 123709085556937) (lf 123709085556937)) (lf 1941725)) (node (node (lf 6641530511650192507012) (lf 136349643374704) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12953559213) (lf 1117010363788755030) (lf 12953559213) (lf 12953559213)) (node (lf 12691900403601495457864) (lf 999883785980035094) (lf 12691900403601495457864) (lf 12691900403601495457864)) (lf 3277089)) (node (node (lf 12013854883) (lf 7527136372163099492404) (lf 12013854883) (lf 12013854883)) (node (lf 125907840344261) (lf 134701314785312) (lf 125907840344261) (lf 125907840344261)) (node (lf 13060754226330580041762) (lf 765702102512386084) (lf 13060754226330580041762) (lf 13060754226330580041762)) (lf 3539285))) (node (node (node (lf 2483101701) (lf 1116998270033264704) (lf 2483101701) (lf 2483101701)) (node (lf 8707655931444491223180) (lf 1116998268757737530) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 121510062301381) (lf 6494001586253917896712) (lf 121510062301381) (lf 121510062301381)) (node (lf 7584211025) (lf 1071964470836396100) (lf 7584211025) (lf 7584211025))) (node (node (lf 1216014783430606854) (lf 100065759592502) (lf 1216014783430606854) (lf 1216014783430606854)) (node (lf 9002839869819446395028) (lf 981894678385999944) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14698602707) (lf 7231862344203410636812) (lf 14698602707) (lf 14698602707)) (lf 3162371)) (node (node (lf 12349284488) (lf 7896161312436369653788) (lf 12349284488) (lf 12349284488)) (node (lf 105565935550638) (lf 1117018059967430756) (lf 105565935550638) (lf 105565935550638)) (node (lf 990912328639266970) (lf 101160975794198) (lf 990912328639266970) (lf 990912328639266970)) (lf 3178801)) (node (node (lf 15369347237) (lf 954862084565925940) (lf 15369347237) (lf 15369347237)) (node (lf 56630687899719) (lf 1103486373450989606) (lf 56630687899719) (lf 56630687899719)) (node (lf 195719848296484) (lf 828753596807315494) (lf 195719848296484) (lf 195719848296484)) (lf 3342687))) (node (node (node (lf 13221798021) (lf 119856096591962) (lf 13221798021) (lf 13221798021)) (node (lf 11879702695) (lf 900825486107148352) (lf 11879702695) (lf 11879702695)) (node (lf 6376005711) (lf 7674701293364533772296) (lf 6376005711) (lf 6376005711)) (lf 1859795)) (node (node (lf 14026940557) (lf 1026930676404617288) (lf 14026940557) (lf 14026940557)) (node (lf 1107989974287311026) (lf 9150611993433217990732) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 1098999269653364884) (lf 6272586620770541846548) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3260685)) (node (node (lf 18143888236557) (lf 819749697698054188) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115557171377) (lf 1103486371437723656) (lf 106115557171377) (lf 106115557171377)) (node (lf 69825364451415) (lf 882790193923620890) (lf 69825364451415) (lf 69825364451415)) (lf 3522875)) (node (node (lf 12282355879) (lf 1116991672091082804) (lf 12282355879) (lf 12282355879)) (node (lf 44535120453701) (lf 1103496269726875696) (lf 44535120453701) (lf 44535120453701)) (node (lf 16577847527) (lf 891806190613872682) (lf 16577847527) (lf 16577847527)) (lf 3539315))) (node (node (node (lf 10268844169) (lf 136347898544139) (lf 10268844169) (lf 10268844169)) (node (lf 1369155863667154990) (lf 9150566950839874437184) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 16040714439) (lf 5682263784414951669772) (lf 16040714439) (lf 16040714439)) (lf 7986798679)) (node (node (lf 1220629) (lf 117657945636950) (lf 1220629) (lf 1220629)) (node (lf 136901614297241) (lf 1035944470044786772) (lf 136901614297241) (lf 136901614297241)) (node (lf 135254830145746) (lf 6789194534027151147028) (lf 135254830145746) (lf 135254830145746)) (lf 3227927)) (node (node (lf 14966841503) (lf 1008900882987483180) (lf 14966841503) (lf 14966841503)) (node (lf 15235342531) (lf 1103473178103300116) (lf 15235342531) (lf 15235342531)) (node (lf 1843297) (lf 855768597501820954) (lf 1843297) (lf 1843297)) (lf 3162443)) (node (node (lf 12416491657) (lf 864791192469504054) (lf 12416491657) (lf 12416491657)) (node (lf 14027399367) (lf 1103496271069052996) (lf 14027399367) (lf 14027399367)) (node (lf 2040039) (lf 7674701319752812838968) (lf 2040039) (lf 2040039)) (lf 109961364430920))))) (node (node (node (node (node (lf 90117) (lf 10201686142) (lf 90117) (lf 90117)) (node (lf 1450121) (lf 9150503894947532996662) (lf 1450121) (lf 1450121)) (node (lf 13490495625) (lf 134703731114058) (lf 13490495625) (lf 13490495625)) (node (lf 2040009) (lf 7674728341350577111096) (lf 2040009) (lf 2040009))) (node (node (lf 106507) (lf 864776900563173404) (lf 106507) (lf 106507)) (node (lf 12953460881) (lf 9150593972437638709312) (lf 12953460881) (lf 12953460881)) (node (lf 53331750395977) (lf 6493920523659648335884) (lf 53331750395977) (lf 53331750395977)) (lf 16577781975)) (node (node (lf 99516071190675) (lf 119856969007194) (lf 99516071190675) (lf 99516071190675)) (node (lf 16711622837) (lf 1117009264277127252) (lf 16711622837) (lf 16711622837)) (node (lf 48934106603593) (lf 8781478922788425629716) (lf 48934106603593) (lf 48934106603593)) (lf 3195163)) (node (node (lf 158336117375009) (lf 1116987273641852972) (lf 158336117375009) (lf 158336117375009)) (node (lf 55530505183301) (lf 1103490770289606676) (lf 55530505183301) (lf 55530505183301)) (node (lf 53332287299617) (lf 828753594659684384) (lf 53332287299617) (lf 53332287299617)) (lf 3178833))) (node (node (node (lf 1204359) (lf 1008906381418037302) (lf 1204359) (lf 1204359)) (node (lf 1351106279510458404) (lf 1035927977370370102) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 44535388921925) (lf 6051225685288554807304) (lf 44535388921925) (lf 44535388921925)) (node (lf 15906480301) (lf 7674737351848366751806) (lf 15906480301) (lf 15906480301))) (node (node (lf 95118293049477) (lf 900818891721736244) (lf 95118293049477) (lf 95118293049477)) (node (lf 1387139475112869908) (lf 7896161336625625464904) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 941365585509941392) (lf 6051225687487578062860) (lf 941365585509941392) (lf 941365585509941392)) (lf 14093884494345342271550)) (node (node (lf 7822230220957885309060) (lf 819740902544556060) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 864795044384964764) (lf 1117012562812010586) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 1558297154224275482) (lf 828753594659684374) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3162407)) (node (node (lf 1351717) (lf 9150449850652492824628) (lf 1351717) (lf 1351717)) (node (lf 125907840311429) (lf 16442392608) (lf 125907840311429) (lf 125907840311429)) (node (lf 1892579) (lf 7231979450987862016036) (lf 1892579) (lf 1892579)) (lf 3277145))) (node (node (node (lf 4630683653) (lf 1008916274136809479) (lf 4630683653) (lf 4630683653)) (node (lf 3288719403) (lf 117655261069370) (lf 3288719403) (lf 3288719403)) (node (lf 121509793800333) (lf 747672310840082440) (lf 121509793800333) (lf 121509793800333)) (node (lf 974899) (lf 8781587038866296668234) (lf 974899) (lf 974899))) (node (node (lf 1695889) (lf 10201464890) (lf 1695889) (lf 1695889)) (node (lf 34638441930775) (lf 9150611991234194735176) (lf 34638441930775) (lf 34638441930775)) (node (lf 1744981) (lf 792710506137124876) (lf 1744981) (lf 1744981)) (lf 3318163)) (node (node (lf 10404368996933625331722) (lf 9150548916650155622428) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 1581121) (lf 1117019159881777254) (lf 1581121) (lf 1581121)) (node (lf 14832853149) (lf 107758045659158) (lf 14832853149) (lf 14832853149)) (lf 3375413)) (node (node (lf 125905692565637) (lf 981883682330198068) (lf 125905692565637) (lf 125905692565637)) (node (lf 118211393167559) (lf 134701315194918) (lf 118211393167559) (lf 118211393167559)) (node (lf 15369543845) (lf 7453340380972290916390) (lf 15369543845) (lf 15369543845)) (lf 3457381))) (node (node (node (lf 581639) (lf 125353654616164) (lf 581639) (lf 581639)) (node (lf 16040452267) (lf 8043735284817523802176) (lf 16040452267) (lf 16040452267)) (node (lf 6375989319) (lf 8191237149027105013768) (lf 6375989319) (lf 6375989319)) (lf 2007269)) (node (node (lf 1204243) (lf 1008918476918358092) (lf 1204243) (lf 1204243)) (node (lf 66524279136309) (lf 1117004866230616140) (lf 66524279136309) (lf 66524279136309)) (node (lf 52232775721031) (lf 693635712381304852) (lf 52232775721031) (lf 52232775721031)) (lf 3244303)) (node (node (lf 86322065875085) (lf 8265042159511796252716) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115490054320) (lf 134699301928968) (lf 106115490054320) (lf 106115490054320)) (node (lf 123710025195735) (lf 747682206444732442) (lf 123710025195735) (lf 123710025195735)) (lf 3227973)) (node (node (lf 12416508069) (lf 100063074795574) (lf 12416508069) (lf 12416508069)) (node (lf 48933166964745) (lf 1103490772705525816) (lf 48933166964745) (lf 48933166964745)) (node (lf 131407143526599) (lf 8781478938181588418608) (lf 131407143526599) (lf 131407143526599)) (lf 3187075)))) (node (node (node (node (lf 548871) (lf 85771236130844) (lf 548871) (lf 548871)) (node (lf 25841543503907) (lf 954863185017077814) (lf 25841543503907) (lf 25841543503907)) (node (lf 50033081294923) (lf 134706147213400) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040681643) (lf 891813887195267128) (lf 16040681643) (lf 16040681643))) (node (node (lf 1155211) (lf 1008892088639291420) (lf 1155211) (lf 1155211)) (node (lf 3557187619) (lf 1026926276613275712) (lf 3557187619) (lf 3557187619)) (node (lf 12396644407632502292552) (lf 7305577262904345001996) (lf 12396644407632502292552) (lf 12396644407632502292552)) (lf 2039929)) (node (node (lf 99516339658901) (lf 123155503890528) (lf 99516339658901) (lf 99516339658901)) (node (lf 136902151184537) (lf 9150593984532266614870) (lf 136902151184537) (lf 136902151184537)) (node (lf 66526426882121) (lf 7674755343157132083220) (lf 66526426882121) (lf 66526426882121)) (lf 3375389)) (node (node (lf 2885984291) (lf 7822239241346715402292) (lf 2885984291) (lf 2885984291)) (node (lf 97926090784102505085681668) (lf 134701985955862) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15101313244) (lf 101160975794208) (lf 15101313244) (lf 15101313244)) (lf 3293521))) (node (node (node (lf 1335443) (lf 105562444922938) (lf 1335443) (lf 1335443)) (node (lf 103915460059301) (lf 100064014762038) (lf 103915460059301) (lf 103915460059301)) (node (lf 1495237412451287052) (lf 6789095448238279049224) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 69826572574767) (lf 7674737355146901635140) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 7526974222789667537028) (lf 98966247964724) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 103915996995733) (lf 954873080621727816) (lf 103915996995733) (lf 103915996995733)) (node (lf 5839167571) (lf 7231817308207136849932) (lf 5839167571) (lf 5839167571)) (lf 1040449)) (node (node (lf 10256777044238822162438) (lf 864776897878818844) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 35738356211759) (lf 1035951067114553440) (lf 35738356211759) (lf 35738356211759)) (node (lf 122610245066955) (lf 855780690384781334) (lf 122610245066955) (lf 122610245066955)) (lf 3309863)) (node (node (lf 10773132750418740527108) (lf 900818889037381684) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 8412634141899923931268) (lf 1103486373316771876) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1859747) (lf 6789167522324991524902) (lf 1859747) (lf 1859747)) (lf 3490139))) (node (node (node (lf 11074084997) (lf 1117009265149542484) (lf 11074084997) (lf 11074084997)) (node (lf 3154468903) (lf 126452293746746) (lf 3154468903) (lf 3154468903)) (node (lf 8707800064226900869260) (lf 7231952413996934955016) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 1666396739890462770)) (node (node (lf 1695879) (lf 105563317731392) (lf 1695879) (lf 1695879)) (node (lf 105015777091751) (lf 1117002666804641864) (lf 105015777091751) (lf 105015777091751)) (node (lf 1531272257522515988) (lf 828739303156154380) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3227913)) (node (node (lf 711654513434574986) (lf 1026906484464451612) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 4362592289) (lf 134699301388296) (lf 4362592289) (lf 4362592289)) (node (lf 14832804045) (lf 1071971067906097174) (lf 14832804045) (lf 14832804045)) (lf 3506485)) (node (node (lf 10846928735012479320070) (lf 1026919678603984948) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 127008023109831) (lf 1103490771766001706) (lf 127008023109831) (lf 127008023109831)) (node (lf 56631493189671) (lf 7674728331454972461094) (lf 56631493189671) (lf 56631493189671)) (lf 3408231))) (node (node (node (lf 1122313) (lf 136347495825419) (lf 1122313) (lf 1122313)) (node (lf 1450033) (lf 954868682575216704) (lf 1450033) (lf 1450033)) (node (lf 14027448519) (lf 8191246156226359771144) (lf 14027448519) (lf 14027448519)) (lf 8523817079)) (node (node (lf 82814444134824463330082835) (lf 1026937273474383956) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 106115288719541) (lf 963886876946251860) (lf 106115288719541) (lf 106115288719541)) (node (lf 52232641372183) (lf 855765297221861396) (lf 52232641372183) (lf 52232641372183)) (lf 3522835)) (node (node (lf 846763051944411276) (lf 8265096202707324796972) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 5033746499) (lf 1103478675124649996) (lf 5033746499) (lf 5033746499)) (node (lf 123710025162911) (lf 7305739400187512029210) (lf 123710025162911) (lf 123710025162911)) (lf 3227975)) (node (node (lf 1450151) (lf 7527136373262611120182) (lf 1450151) (lf 1450151)) (node (lf 48933703852041) (lf 1103503966845255736) (lf 48933703852041) (lf 48933703852041)) (node (lf 135805726941351) (lf 7305793455477668479024) (lf 135805726941351) (lf 135805726941351)) (lf 3383707)))) (node (node (node (node (lf 286739) (lf 1116987274916986924) (lf 286739) (lf 286739)) (node (lf 11745468587) (lf 963870384271835190) (lf 11745468587) (lf 11745468587)) (node (lf 12175256455500754599946) (lf 6789068426640514777096) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 130857723052202) (lf 8781587028970692018232) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 1155085) (lf 1116978479696379932) (lf 1155085) (lf 1155085)) (node (lf 12148170899) (lf 1116998268758130752) (lf 12148170899) (lf 12148170899)) (node (lf 114912858317001) (lf 8191020978444014092300) (lf 114912858317001) (lf 114912858317001)) (lf 2007277)) (node (node (lf 117110136316053) (lf 126454038659174) (lf 117110136316053) (lf 117110136316053)) (node (lf 1414164371814629402) (lf 1035945570495938646) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 66526963769417) (lf 792718200033984534) (lf 66526963769417) (lf 66526963769417)) (lf 3178785)) (node (node (lf 12013838499) (lf 9150404814656219037748) (lf 12013838499) (lf 12013838499)) (node (lf 125907840311491) (lf 1103478676064174106) (lf 125907840311491) (lf 125907840311491)) (node (lf 1859683) (lf 104459510726688) (lf 1859683) (lf 1859683)) (lf 3424597))) (node (node (node (lf 1089541) (lf 1008911876090232839) (lf 1089541) (lf 1089541)) (node (lf 130303739076749) (lf 1026926274868150330) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912724082829) (lf 693629115311538184) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040911055) (lf 936856480538820676) (lf 16040911055) (lf 16040911055))) (node (node (lf 385035) (lf 900819991233364022) (lf 385035) (lf 385035)) (node (lf 103915996881045) (lf 9150548940839411433544) (lf 103915996881045) (lf 103915996881045)) (node (lf 14698586323) (lf 828739301008474124) (lf 14698586323) (lf 14698586323)) (lf 925793)) (node (node (lf 10268868744) (lf 9150485866255372320796) (lf 10268868744) (lf 10268868744)) (node (lf 106115691372719) (lf 1117015861346893920) (lf 106115691372719) (lf 106115691372719)) (node (lf 999920078253867210) (lf 891813885987192854) (lf 999920078253867210) (lf 999920078253867210)) (lf 3309867)) (node (node (lf 15369281699) (lf 9150503893848021368884) (lf 15369281699) (lf 15369281699)) (node (lf 1630279) (lf 134701180977188) (lf 1630279) (lf 1630279)) (node (lf 195719848542244) (lf 7305739406784581795878) (lf 195719848542244) (lf 195719848542244)) (lf 3244383))) (node (node (node (lf 13221601413) (lf 1008926172627337306) (lf 13221601413) (lf 13221601413)) (node (lf 7449468967) (lf 7822320312737077985344) (lf 7449468967) (lf 7449468967)) (node (lf 1695823) (lf 8781478916191355863048) (lf 1695823) (lf 1695823)) (lf 2023651)) (node (node (lf 7600842271574581133446) (lf 954873082366558280) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 135802505322663) (lf 9150539935839179931724) (lf 135802505322663) (lf 135802505322663)) (node (lf 117112149942421) (lf 999876089399148556) (lf 117112149942421) (lf 117112149942421)) (lf 3178765)) (node (node (lf 981871590588432522) (lf 85770363600924) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 106115691421881) (lf 1103475376321282056) (lf 106115691421881) (lf 106115691421881)) (node (lf 53332690034775) (lf 765696601867157530) (lf 53332690034775) (lf 53332690034775)) (lf 3359035)) (node (node (lf 88859811120685952352403462) (lf 1035926878798266420) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8486466157489772093574) (lf 1103486374122078256) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 13208400238163494748198) (lf 792726998811541546) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3359091))) (node (node (node (lf 145140366778374) (lf 9329164400) (lf 145140366778374) (lf 145140366778374)) (node (lf 1369129474381430828) (lf 8412697187890150195264) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 14966972619) (lf 999873890375893000) (lf 14966972619) (lf 14966972619)) (lf 8523800679)) (node (node (lf 12013756563) (lf 116558434123860) (lf 12013756563) (lf 12013756563)) (node (lf 136902151184567) (lf 1026937270790029396) (lf 136902151184567) (lf 136902151184567)) (node (lf 135804653068487) (lf 6789149498030877360148) (lf 135804653068487) (lf 135804653068487)) (lf 3326229)) (node (node (lf 990895282651824268) (lf 9150548925446248644652) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 15235326147) (lf 134699570364428) (lf 15235326147) (lf 15235326147)) (node (lf 1008928926708908190) (lf 8781478926086960513050) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3408201)) (node (node (lf 12416589989) (lf 8486367065097252634678) (lf 12416589989) (lf 12416589989)) (node (lf 114912455614661) (lf 1103492972131467326) (lf 114912455614661) (lf 114912455614661)) (node (lf 16711999717) (lf 7231979461982978293816) (lf 16711999717) (lf 16711999717)) (lf 98966248185908)))) (node (node (node (node (lf 1138821) (lf 918834388870463542) (lf 1138821) (lf 1138821)) (node (lf 26941055131685) (lf 1008906380545622070) (lf 26941055131685) (lf 26941055131685)) (node (lf 14698537163) (lf 738665108095549448) (lf 14698537163) (lf 14698537163)) (node (lf 1941709) (lf 7305793463174249873470) (lf 1941709) (lf 1941709))) (node (node (lf 9887797121270128132100) (lf 954857689203769388) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1482805) (lf 8265060189303468556360) (lf 1482805) (lf 1482805)) (node (lf 123709085556881) (lf 738667307118805004) (lf 123709085556881) (lf 123709085556881)) (lf 1941693)) (node (node (lf 7822122132367603810436) (lf 10201579632) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12953559197) (lf 1008926170815397978) (lf 12953559197) (lf 12953559197)) (node (lf 12691900407449987498056) (lf 90162369658902) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 3293473)) (node (node (lf 15235080355) (lf 7822284277342989189172) (lf 15235080355) (lf 15235080355)) (node (lf 125908377215173) (lf 134701985955872) (lf 125908377215173) (lf 125908377215173)) (node (lf 15504023779) (lf 7305703376888051138596) (lf 15504023779) (lf 15504023779)) (lf 3359063))) (node (node (node (lf 4630585349) (lf 105562176995392) (lf 4630585349) (lf 4630585349)) (node (lf 8707709976289488486540) (lf 105561572507706) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130306155323589) (lf 6789149491433807593480) (lf 130306155323589) (lf 130306155323589)) (node (lf 62129856716849) (lf 936857580050448454) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1187979) (lf 1116992773347541046) (lf 1187979) (lf 1187979)) (node (lf 9002857884217955877012) (lf 1008916275210747976) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14430134467) (lf 738667310608580620) (lf 14430134467) (lf 14430134467)) (lf 3187075)) (node (node (lf 101165338624136) (lf 8265096193911231774748) (lf 101165338624136) (lf 101165338624136)) (node (lf 105565935550622) (lf 125352782200932) (lf 105565935550622) (lf 105565935550622)) (node (lf 999919527894007962) (lf 891817184522125334) (lf 999919527894007962) (lf 999919527894007962)) (lf 3211569)) (node (node (lf 12148056197) (lf 9150539922645040398388) (lf 12148056197) (lf 12148056197)) (node (lf 98530627489893313900199942) (lf 1103489671985922086) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15369789637) (lf 8191183122324250886182) (lf 15369789637) (lf 15369789637)) (lf 3514795))) (node (node (node (lf 7231862348606289805445) (lf 123152819290119) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12819243183) (lf 9150485886046581620800) (lf 12819243183) (lf 12819243183)) (node (lf 7449747535) (lf 855758701897170952) (lf 7449747535) (lf 7449747535)) (lf 1859763)) (node (node (lf 11879456905) (lf 109961364242504) (lf 11879456905) (lf 11879456905)) (node (lf 1107986675685277862) (lf 1035940071998275660) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 1098995421161226388) (lf 6493947549655459119124) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3293453)) (node (node (lf 15944730714125) (lf 9150404810258172526636) (lf 15944730714125) (lf 15944730714125)) (node (lf 869299194305118384) (lf 1103489669972656136) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 69825364418639) (lf 738675007189975066) (lf 69825364418639) (lf 69825364418639)) (lf 3350935)) (node (node (lf 15503581351) (lf 900819985864540214) (lf 15503581351) (lf 15503581351)) (node (lf 48933166964805) (lf 134701986283568) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040911047) (lf 8781541985277836836906) (lf 16040911047) (lf 16040911047)) (lf 3252619))) (node (node (node (lf 110511187435657) (lf 136348771008632) (lf 110511187435657) (lf 110511187435657)) (node (lf 1369155863667154988) (lf 981890280339488832) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 16040845519) (lf 666609712812425228) (lf 16040845519) (lf 16040845519)) (lf 7986667575)) (node (node (lf 46732801187861) (lf 1117010365533585494) (lf 46732801187861) (lf 46732801187861)) (node (lf 12953526453) (lf 9150621005030519259220) (lf 12953526453) (lf 12953526453)) (node (lf 135254360342726) (lf 792714904183635988) (lf 135254360342726) (lf 135254360342726)) (lf 3277079)) (node (node (lf 53330676293661) (lf 1026915280557473836) (lf 53330676293661) (lf 53330676293661)) (node (lf 14161633475) (lf 1103478675661520916) (lf 14161633475) (lf 14161633475)) (node (lf 53332690018385) (lf 891797394520850458) (lf 53332690018385) (lf 53332690018385)) (lf 3195211)) (node (node (lf 1515685) (lf 900819988549009462) (lf 1515685) (lf 1515685)) (node (lf 114912455614601) (lf 134703328460868) (lf 114912455614601) (lf 114912455614601)) (node (lf 1892553) (lf 855785090176237624) (lf 1892553) (lf 1892553)) (lf 125354527252580))))) (node (node (node (node (node (lf 155653) (lf 819740903416971292) (lf 155653) (lf 155653)) (node (lf 1515657) (lf 918834387998048310) (lf 1515657) (lf 1515657)) (node (lf 14027399305) (lf 134704133767248) (lf 14027399305) (lf 14027399305)) (node (lf 136354878750920) (lf 882806687940509752) (lf 136354878750920) (lf 136354878750920))) (node (node (lf 221195) (lf 900805697582202908) (lf 221195) (lf 221195)) (node (lf 864788446912544912) (lf 1008911878103760960) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 62127843418185) (lf 6789068428839538032652) (lf 62127843418185) (lf 62127843418185)) (lf 16577781943)) (node (node (lf 117108257235091) (lf 1035951069798908000) (lf 117108257235091) (lf 117108257235091)) (node (lf 136901614280857) (lf 981902374027870294) (lf 136901614280857) (lf 136901614280857)) (node (lf 66526426882133) (lf 882786896731209748) (lf 66526426882133) (lf 66526426882133)) (lf 3244315)) (node (node (lf 1297089473536073756) (lf 94566456623148) (lf 1297089473536073756) (lf 1297089473536073756)) (node (lf 55531042054213) (lf 1103492969312894996) (lf 55531042054213) (lf 55531042054213)) (node (lf 6510288929) (lf 891809487940616224) (lf 6510288929) (lf 6510288929)) (lf 3211601))) (node (node (node (lf 1204363) (lf 1026920779927552054) (lf 1204363) (lf 1204363)) (node (lf 97318390292645) (lf 9150620988537844842550) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535388921869) (lf 6125012661583527231496) (lf 44535388921869) (lf 44535388921869)) (node (lf 1957999) (lf 891817185730150462) (lf 1957999) (lf 1957999))) (node (node (lf 112711552835717) (lf 963869286505037876) (lf 112711552835717) (lf 112711552835717)) (node (lf 1387137825643986964) (lf 8265096218100487585864) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1008921229322190992) (lf 6272586616372495335436) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 1040505)) (node (node (lf 47832446984211) (lf 85770363158556) (lf 47832446984211) (lf 47832446984211)) (node (lf 1564735) (lf 1026943867859796064) (lf 1564735) (lf 1564735)) (node (lf 1558295504352788506) (lf 891803990382395414) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3211559)) (node (node (lf 29140078338083) (lf 864790092957876276) (lf 29140078338083) (lf 29140078338083)) (node (lf 125908377182341) (lf 1103473179177041956) (lf 125908377182341) (lf 125908377182341)) (node (lf 15504007363) (lf 855774095059959844) (lf 15504007363) (lf 15504007363)) (lf 3342681))) (node (node (node (lf 4630814725) (lf 1008916274136809483) (lf 4630814725) (lf 4630814725)) (node (lf 3288719399) (lf 117656200593466) (lf 3288719399) (lf 3288719399)) (node (lf 130305886822541) (lf 6494019600652427411464) (lf 130305886822541) (lf 130305886822541)) (node (lf 811091) (lf 999910174259609674) (lf 811091) (lf 811091))) (node (node (lf 1302667) (lf 136349643374650) (lf 1302667) (lf 1302667)) (node (lf 31339772698647) (lf 1026930674659786824) (lf 31339772698647) (lf 31339772698647)) (node (lf 48933972369477) (lf 7231952416195958210572) (lf 48933972369477) (lf 48933972369477)) (lf 3350935)) (node (node (lf 10404369013426299748362) (lf 963856090620674076) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 35738356228145) (lf 136347898544240) (lf 35738356228145) (lf 35738356228145)) (node (lf 15101305045) (lf 1071964470836232214) (lf 15101305045) (lf 15101305045)) (lf 3391797)) (node (node (lf 8412526040113556504708) (lf 1008905280094470196) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 127008023060679) (lf 1103503965637296166) (lf 127008023060679) (lf 127008023060679)) (node (lf 9003074083391570215076) (lf 855775194571587622) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3506533))) (node (node (node (lf 1122439) (lf 1117018061242564708) (lf 1122439) (lf 1122439)) (node (lf 12819226791) (lf 8265096213702441074752) (lf 12819226791) (lf 12819226791)) (node (lf 7449731143) (lf 8781532959386884407304) (lf 7449731143) (lf 7449731143)) (lf 2007253)) (node (node (lf 1543675923) (lf 112160387498060) (lf 1543675923) (lf 1543675923)) (node (lf 66524816023607) (lf 8265105231896812109908) (lf 66524816023607) (lf 66524816023607)) (node (lf 52232775720983) (lf 738671705165398036) (lf 52232775720983) (lf 52232775720983)) (lf 3260687)) (node (node (lf 103914386186389) (lf 900814490990870572) (lf 103914386186389) (lf 103914386186389)) (node (lf 1597507) (lf 1103512759717183496) (lf 1597507) (lf 1597507)) (node (lf 123710025195727) (lf 8191102050933888303130) (lf 123710025195727) (lf 123710025195727)) (lf 3342661)) (node (node (lf 1368229) (lf 1116992771199549494) (lf 1368229) (lf 1368229)) (node (lf 48933703852101) (lf 1103492971728814136) (lf 48933703852101) (lf 48933703852101)) (node (lf 131407143526567) (lf 7231979457584931782704) (lf 131407143526567) (lf 131407143526567)) (lf 3219847)))) (node (node (node (node (lf 155659) (lf 819749699509993516) (lf 155659) (lf 155659)) (node (lf 90067113590792198824411146) (lf 8486466144289054965814) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 50032947060803) (lf 5460866824533992112136) (lf 50032947060803) (lf 50032947060803)) (node (lf 15235375275) (lf 8191246182614638837816) (lf 15235375275) (lf 15235375275))) (node (node (lf 1269899) (lf 1026906487148806172) (lf 1269899) (lf 1269899)) (node (lf 3959873587) (lf 1035933474928508992) (lf 3959873587) (lf 3959873587)) (node (lf 12396716465226540220488) (lf 7453151215494289850380) (lf 12396716465226540220488) (lf 12396716465226540220488)) (lf 8120901689)) (node (node (lf 117108525703317) (lf 125354527031396) (lf 117108525703317) (lf 117108525703317)) (node (lf 16711622809) (lf 1008923972731666518) (lf 16711622809) (lf 16711622809)) (node (lf 53332287332425) (lf 936830092259754004) (lf 53332287332425) (lf 53332287332425)) (lf 3440925)) (node (node (lf 2886000675) (lf 8264961099116549947444) (lf 2886000675) (lf 2886000675)) (node (lf 97926681115943860034904068) (lf 134702522892310) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 123709958095056) (lf 1071957873766367264) (lf 123709958095056) (lf 123709958095056)) (lf 3342673))) (node (node (node (lf 1597587) (lf 9329049658) (lf 1597587) (lf 1597587)) (node (lf 95119232770189) (lf 1116992771602710582) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912724082885) (lf 7010456377123196321800) (lf 114912724082885) (lf 114912724082885)) (node (lf 69826438291503) (lf 891820484265033796) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 7527046280383705464964) (lf 1116991673835913268) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 99517816152213) (lf 8043744296414825070664) (lf 99517816152213) (lf 99517816152213)) (node (lf 6107603027) (lf 8191048000041778364428) (lf 6107603027) (lf 6107603027)) (lf 991345)) (node (node (lf 1252047979033059334) (lf 9150449837458353291292) (lf 1252047979033059334) (lf 1252047979033059334)) (node (lf 69823350956087) (lf 1035951068054077536) (lf 69823350956087) (lf 69823350956087)) (node (lf 122610245066907) (lf 891809487940616214) (lf 122610245066907) (lf 122610245066907)) (lf 3326247)) (node (node (lf 10773348923200854310916) (lf 9150485879449511854132) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8412670170696942895236) (lf 1103489671851704356) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1876069) (lf 6789194543922755797030) (lf 1876069) (lf 1876069)) (lf 3539291))) (node (node (node (lf 13221568645) (lf 1008923973604081750) (lf 13221568645) (lf 13221568645)) (node (lf 4228243499) (lf 136347495825466) (lf 4228243499) (lf 4228243499)) (node (lf 8707854109071898132620) (lf 7305739390291907379208) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 2023669)) (node (node (lf 1433759) (lf 1116998270905679936) (lf 1433759) (lf 1433759)) (node (lf 135802505339063) (lf 109959619412040) (lf 135802505339063) (lf 135802505339063)) (node (lf 1531270608053633044) (lf 8781478918390379118604) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3260681)) (node (node (lf 8043492070650799079562) (lf 9150611967044938924060) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 35737953509409) (lf 134699301470216) (lf 35737953509409) (lf 35737953509409)) (node (lf 14832803997) (lf 122052099637270) (lf 14832803997) (lf 14832803997)) (lf 3522869)) (node (node (lf 10847144907794593103878) (lf 1026919679543509044) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 7896134315035445444742) (lf 1103496269324222506) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 61029808136231) (lf 882796792335859750) (lf 61029808136231) (lf 61029808136231)) (lf 3285391))) (node (node (node (lf 145136138895364) (lf 136348770959472) (lf 145136138895364) (lf 145136138895364)) (node (lf 35737416622125) (lf 963875880890449984) (lf 35737416622125) (lf 35737416622125)) (node (lf 14966989007) (lf 8781541966586139164680) (lf 14966989007) (lf 14966989007)) (lf 8121147495)) (node (node (lf 10403094675) (lf 1035944472729141332) (lf 10403094675) (lf 10403094675)) (node (lf 12416639157) (lf 1008922872280514644) (lf 12416639157) (lf 12416639157)) (node (lf 103367511432038939215151174) (lf 882786895388737556) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3178773)) (node (node (lf 990878240020267148) (lf 954857686519414828) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 13356277955) (lf 1103489670241091596) (lf 13356277955) (lf 13356277955)) (node (lf 1008928926708973774) (lf 7453313352777456877594) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3260743)) (node (node (lf 12416508041) (lf 7822284278442500816950) (lf 12416508041) (lf 12416508041)) (node (lf 12101460473106039095364) (lf 1103512762938409016) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 131407143297191) (lf 882802289893998640) (lf 131407143297191) (lf 131407143297191)) (lf 85771235328007)))) (node (node (node (node (lf 548883) (lf 918833289358835764) (lf 548883) (lf 548883)) (node (lf 11611234467) (lf 981884782781349942) (lf 11611234467) (lf 11611234467)) (node (lf 13893214411) (lf 7305577260705321746440) (lf 13893214411) (lf 13893214411)) (node (lf 129757540335786) (lf 999900278654959672) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 42334217805837) (lf 85772108546076) (lf 42334217805837) (lf 42334217805837)) (node (lf 12282388643) (lf 105561572900928) (lf 12282388643) (lf 12282388643)) (node (lf 123709085573325) (lf 8781316788803793485836) (lf 123709085573325) (lf 123709085573325)) (lf 2007261)) (node (node (lf 117108525670533) (lf 1117019161626607718) (lf 117108525670533) (lf 117108525670533)) (node (lf 1414162721943142426) (lf 1117010363386036310) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 12691792317210438565960) (lf 891797393312530454) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 3211553)) (node (node (lf 15235063971) (lf 819754096684089396) (lf 15235063971) (lf 15235063971)) (node (lf 125908377182403) (lf 1103486372645683226) (lf 125908377182403) (lf 125908377182403)) (node (lf 6913040483) (lf 6789149506826970382372) (lf 6913040483) (lf 6913040483)) (lf 3473749))) (node (node (node (lf 872488965) (lf 105562176880704) (lf 872488965) (lf 872488965)) (node (lf 6936768500368374268044) (lf 1035933474257109050) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 121509793849541) (lf 6272631650169745866760) (lf 121509793849541) (lf 121509793849541)) (node (lf 16040911023) (lf 8191291225207982391364) (lf 16040911023) (lf 16040911023))) (node (node (lf 385031) (lf 1008906382290452534) (lf 385031) (lf 385031)) (node (lf 9002857885867424759972) (lf 963880279876485192) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14295916739) (lf 855760899175350284) (lf 14295916739) (lf 14295916739)) (lf 925761)) (node (node (lf 12349284500) (lf 900805695837372444) (lf 12349284500) (lf 12349284500)) (node (lf 106115691372703) (lf 1035953266137808996) (lf 106115691372703) (lf 106115691372703)) (node (lf 999920078253867162) (lf 909828284765110294) (lf 999920078253867162) (lf 999920078253867162)) (lf 3326251)) (node (node (lf 12148121765) (lf 918833288486420532) (lf 12148121765) (lf 12148121765)) (node (lf 47833655337027) (lf 1103478676869480486) (lf 47833655337027) (lf 47833655337027)) (node (lf 1603336999258325028) (lf 7453313359374526644262) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3277151))) (node (node (node (lf 11074183301) (lf 119856096477274) (lf 11074183301) (lf 11074183301)) (node (lf 7449600047) (lf 8043681241621995257920) (lf 7449600047) (lf 7449600047)) (node (lf 5436465227) (lf 7231979435594699227144) (lf 5436465227) (lf 5436465227)) (lf 2023635)) (node (node (lf 9731940489) (lf 963880281621315656) (lf 9731940489) (lf 9731940489)) (node (lf 855785096552530086) (lf 9150593979034708475980) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 121510330671253) (lf 891794094777614356) (lf 121510330671253) (lf 121510330671253)) (lf 3195149)) (node (node (lf 1286173) (lf 1116978477951549468) (lf 1286173) (lf 1286173)) (node (lf 106115691421873) (lf 1103478674856214536) (lf 106115691421873) (lf 106115691421873)) (node (lf 69825498701915) (lf 792718200034033690) (lf 69825498701915) (lf 69825498701915)) (lf 3440955)) (node (node (lf 11745419427) (lf 1116991671688364084) (lf 11745419427) (lf 11745419427)) (node (lf 8486466157489704943750) (lf 1103489672657010736) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040911075) (lf 828755795830571050) (lf 16040911075) (lf 16040911075)) (lf 3391859))) (node (node (node (lf 10268778629) (lf 136347898544135) (lf 10268778629) (lf 10268778629)) (node (lf 1369155862660497452) (lf 8486484164185122619456) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 16040714443) (lf 1071931485487562760) (lf 16040714443) (lf 16040714443)) (lf 8523800663)) (node (node (lf 14161240211) (lf 981902376712224854) (lf 14161240211) (lf 14161240211)) (node (lf 12416639129) (lf 9150611997831264501844) (lf 12416639129) (lf 12416639129)) (node (lf 1108007568553951430) (lf 747678907909849108) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3162391)) (node (node (lf 12819095707) (lf 1008900882047959084) (lf 12819095707) (lf 12819095707)) (node (lf 13624729795) (lf 134700106776596) (lf 13624729795) (lf 13624729795)) (node (lf 1008928926440472734) (lf 7231979445490303877146) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3457353)) (node (node (lf 11879620745) (lf 864791191529979958) (lf 11879620745) (lf 11879620745)) (node (lf 13490512069) (lf 134702925807678) (lf 13490512069) (lf 13490512069)) (node (lf 15504023753) (lf 7305766438277950718008) (lf 15504023753) (lf 15504023753)) (lf 10201686074)))) (node (node (node (node (lf 1204357) (lf 954863185889493046) (lf 1204357) (lf 1204357)) (node (lf 26941055131661) (lf 1026920778115612726) (lf 26941055131661) (lf 26941055131661)) (node (lf 14698504387) (lf 792708304429301768) (lf 14698504387) (lf 14698504387)) (node (lf 1941677) (lf 7674728344649111994430) (lf 1941677) (lf 1941677))) (node (node (lf 9887797121271134789642) (lf 94568201453612) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 31339638579237) (lf 918844282663174216) (lf 31339638579237) (lf 31339638579237)) (node (lf 123709085524113) (lf 747674506507763724) (lf 123709085524113) (lf 123709085524113)) (lf 1810621)) (node (node (lf 7822230220957885309074) (lf 136349643423864) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12685058221) (lf 9150593986731289870426) (lf 12685058221) (lf 12685058221)) (node (lf 12691900407449987481672) (lf 96760244731926) (lf 12691900407449987481672) (lf 12691900407449987481672)) (lf 3326241)) (node (node (lf 12013887651) (lf 8265006135112823734324) (lf 12013887651) (lf 12013887651)) (node (lf 117111478853765) (lf 134702522892320) (lf 117111478853765) (lf 117111478853765)) (node (lf 1876195) (lf 792723700276658212) (lf 1876195) (lf 1876195)) (lf 3178841))) (node (node (node (lf 1409392645) (lf 105561572507659) (lf 1409392645) (lf 1409392645)) (node (lf 8707709974640019669132) (lf 109959619084346) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912724033677) (lf 7231871349203642138632) (lf 114912724033677) (lf 114912724033677)) (node (lf 7583965233) (lf 8191291226307494019142) (lf 7583965233) (lf 7583965233))) (node (node (lf 1187975) (lf 100065759707190) (lf 1187975) (lf 1187975)) (node (lf 9002857885867424645268) (lf 9150593976835685220424) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14430134419) (lf 6789149493632830849036) (lf 14430134419) (lf 14430134419)) (lf 3227907)) (node (node (lf 1269787) (lf 9150539909450900865052) (lf 1269787) (lf 1269787)) (node (lf 105565935485086) (lf 1117018060370149476) (lf 105565935485086) (lf 105565935485086)) (node (lf 15101305051) (lf 909831583300042774) (lf 15101305051) (lf 15101305051)) (lf 3244337)) (node (node (lf 15369412773) (lf 954862085505450036) (lf 15369412773) (lf 15369412773)) (node (lf 98531217785703672605851654) (lf 1103490771497566246) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15369789605) (lf 8781478932684030279718) (lf 15369789605) (lf 15369789605)) (lf 3309923))) (node (node (node (lf 73735) (lf 123154631360608) (lf 73735) (lf 73735)) (node (lf 16040468655) (lf 900825487046672448) (lf 16040468655) (lf 16040468655)) (node (lf 5302214727) (lf 7305793433487435923464) (lf 5302214727) (lf 5302214727)) (lf 1728691)) (node (node (lf 14026940553) (lf 1117002668952191048) (lf 14026940553) (lf 14026940553)) (node (lf 1107989974287311014) (lf 1035940072937799756) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 9003002017000365523092) (lf 6789095454835348815892) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3326221)) (node (node (lf 18143888187405) (lf 819749698637578284) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115624304824) (lf 1103490769484300296) (lf 106115624304824) (lf 106115624304824)) (node (lf 12913153249393756520526) (lf 6789149501329412243482) (lf 12913153249393756520526) (lf 12913153249393756520526)) (lf 3547567)) (node (node (lf 15503646887) (lf 954863182198292534) (lf 15503646887) (lf 15503646887)) (node (lf 40136939708425) (lf 1103512762401538096) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040911015) (lf 7305739412282139934768) (lf 16040911015) (lf 16040911015)) (lf 3408249))) (node (node (node (lf 13490069641) (lf 774704908015599644) (lf 13490069641) (lf 13490069641)) (node (lf 12953460911) (lf 8412724209487914467392) (lf 12953460911) (lf 12953460911)) (node (lf 1712209) (lf 6051198665889813790732) (lf 1712209) (lf 1712209)) (lf 16712130791)) (node (node (lf 10182836931262867980292) (lf 117657945751638) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 106115288703129) (lf 1035944470984310868) (lf 106115288703129) (lf 106115288703129)) (node (lf 135254830145734) (lf 7231952420594004721684) (lf 135254830145734) (lf 135254830145734)) (lf 3293463)) (node (node (lf 158333969637404) (lf 1035922479812231212) (lf 158333969637404) (lf 158333969637404)) (node (lf 8338874188302428700867) (lf 1103483073708097556) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 53332690018337) (lf 8191246166121964421146) (lf 53332690018337) (lf 53332690018337)) (lf 3342667)) (node (node (lf 1351817) (lf 900819989488533558) (lf 1351817) (lf 1351817)) (node (lf 13490512009) (lf 1103496271203270726) (lf 13490512009) (lf 13490512009)) (node (lf 16711983305) (lf 8191210153817619808312) (lf 16711983305) (lf 16711983305)) (lf 10201653360))))) (node (node (node (node (node (lf 286725) (lf 85771236016156) (lf 286725) (lf 286725)) (node (lf 828759099600830600) (lf 954863184077553718) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 936859236700815496) (lf 1103512764549021776) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16040878283) (lf 8781532985775163473976) (lf 16040878283) (lf 16040878283))) (node (node (lf 352267) (lf 963856092365504540) (lf 352267) (lf 352267)) (node (lf 3691421747) (lf 1026926275673751616) (lf 3691421747) (lf 3691421747)) (node (lf 62128917192781) (lf 7010429357724455305228) (lf 62128917192781) (lf 62128917192781)) (lf 16577650871)) (node (node (lf 117108525670547) (lf 123155503775840) (lf 117108525670547) (lf 117108525670547)) (node (lf 12953526425) (lf 9150566962934502342742) (lf 12953526425) (lf 12953526425)) (node (lf 53332287348809) (lf 7453376399873705295892) (lf 53332287348809) (lf 53332287348809)) (lf 3277083)) (node (node (lf 1335331) (lf 1116987274044571692) (lf 1335331) (lf 1335331)) (node (lf 55531042086981) (lf 134700107235348) (lf 55531042086981) (lf 55531042086981)) (node (lf 123710025212113) (lf 96762929217568) (lf 123710025212113) (lf 123710025212113)) (lf 3244369))) (node (node (node (lf 1335435) (lf 1116992772475125814) (lf 1335435) (lf 1335435)) (node (lf 103915728511147) (lf 1035927978309894198) (lf 103915728511147) (lf 103915728511147)) (node (lf 42336231399437) (lf 6272586614173472079880) (lf 42336231399437) (lf 42336231399437)) (node (lf 69826572574823) (lf 936853182003937342) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 112711552966797) (lf 1026919681288339508) (lf 112711552966797) (lf 112711552966797)) (node (lf 1387139475112755220) (lf 954873079682203720) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 1008921229322158224) (lf 6789095450437302304780) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 1040497)) (node (node (lf 1252030384766599174) (lf 8043645193033766928412) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 35738356244535) (lf 9150612004428334268512) (lf 35738356244535) (lf 35738356244535)) (node (lf 122610379350219) (lf 909818389160312854) (lf 122610379350219) (lf 122610379350219)) (lf 3227943)) (node (node (lf 29140078338053) (lf 7822320306140008218676) (lf 29140078338053) (lf 29140078338053)) (node (lf 8412670172896167502018) (lf 1103478676735262756) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15504007331) (lf 7305793448880598712356) (lf 15504007331) (lf 15504007331)) (lf 3359067))) (node (node (node (lf 9463472261) (lf 1026932874555457612) (lf 9463472261) (lf 9463472261)) (node (lf 4228259887) (lf 1117015860944044090) (lf 4228259887) (lf 4228259887)) (node (lf 8707854109071898132676) (lf 7305703361494888349704) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 811059) (lf 999913472794493008) (lf 811059) (lf 811059))) (node (node (lf 1433739) (lf 10201579578) (lf 1433739) (lf 1433739)) (node (lf 34638307581975) (lf 1035937872975020104) (lf 34638307581975) (lf 34638307581975)) (node (lf 48933972254741) (lf 7453313345080875483148) (lf 48933972254741) (lf 48933972254741)) (lf 3178761)) (node (node (lf 120407194837147) (lf 1008892085954936860) (lf 120407194837147) (lf 120407194837147)) (node (lf 35738356228129) (lf 1103458883646619656) (lf 35738356228129) (lf 35738356228129)) (node (lf 15101305037) (lf 108857557303318) (lf 15101305037) (lf 15101305037)) (lf 3424565)) (node (node (lf 1368103) (lf 9150593965840568942644) (lf 1368103) (lf 1368103)) (node (lf 118211393151171) (lf 1103512761730449446) (lf 118211393151171) (lf 118211393151171)) (node (lf 1892455) (lf 8191210143922015158310) (lf 1892455) (lf 1892455)) (lf 3539301))) (node (node (node (lf 1368199) (lf 125353654730852) (lf 1368199) (lf 1368199)) (node (lf 16040452263) (lf 954868681635692608) (lf 16040452263) (lf 16040452263)) (node (lf 7449862223) (lf 7674737322161552801800) (lf 7449862223) (lf 7449862223)) (lf 2007221)) (node (node (lf 1812111379) (lf 963886878691082324) (lf 1812111379) (lf 1812111379)) (node (lf 66524816023605) (lf 963886876006727764) (lf 66524816023605) (lf 66524816023605)) (node (lf 48934106488855) (lf 765693303332274196) (lf 48934106488855) (lf 48934106488855)) (lf 3293455)) (node (node (lf 103914386137229) (lf 9150485875051465343020) (lf 103914386137229) (lf 103914386137229)) (node (lf 4765294659) (lf 1103463281961631756) (lf 4765294659) (lf 4765294659)) (node (lf 123710025195679) (lf 8781397861293667696666) (lf 123710025195679) (lf 123710025195679)) (lf 3162439)) (node (node (lf 12416589991) (lf 100064014319670) (lf 12416589991) (lf 12416589991)) (node (lf 44535120437257) (lf 1103496270263746616) (lf 44535120437257) (lf 44535120437257)) (node (lf 127008828350631) (lf 7305766433879904206896) (lf 127008828350631) (lf 127008828350631)) (lf 3416479)))) (node (node (node (node (lf 286731) (lf 918828891312324652) (lf 286731) (lf 286731)) (node (lf 10994466657705893576714) (lf 963870383332311094) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 99739700883462732043010058) (lf 666607513118081032) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 130857723248842) (lf 7674755362948341383224) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 1400971) (lf 1035913686403563548) (lf 1400971) (lf 1400971)) (node (lf 12282405043) (lf 9150620994035402981440) (lf 12282405043) (lf 12282405043)) (node (lf 12396716473473078771788) (lf 7674512144379207122956) (lf 12396716473473078771788) (lf 12396716473473078771788)) (lf 1693419988264353848)) (node (node (lf 99516071190661) (lf 1117018062114979940) (lf 99516071190661) (lf 99516071190661)) (node (lf 34638576050203) (lf 1026938370301657174) (lf 34638576050203) (lf 34638576050203)) (node (lf 66526963769429) (lf 738675003700232214) (lf 66526963769429) (lf 66526963769429)) (lf 3490077)) (node (node (lf 11208532131) (lf 8486322028001467220020) (lf 11208532131) (lf 11208532131)) (node (lf 117111478853827) (lf 134702925594646) (lf 117111478853827) (lf 117111478853827)) (node (lf 15101313232) (lf 882809985133166624) (lf 15101313232) (lf 15101313232)) (lf 3375445))) (node (node (node (lf 1597603) (lf 136348770959418) (lf 1597603) (lf 1597603)) (node (lf 130303739125901) (lf 900825483422728250) (lf 130303739125901) (lf 130303739125901)) (node (lf 121510062301387) (lf 7305604282303086018568) (lf 121510062301387) (lf 121510062301387)) (node (lf 13503521126143398363182) (lf 8191246189211708604484) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 7527046286980976582794) (lf 98966248079412) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 103916265447573) (lf 8265105225299742343240) (lf 103916265447573) (lf 103916265447573)) (node (lf 6107619411) (lf 738667307118886924) (lf 6107619411) (lf 6107619411)) (lf 991329)) (node (node (lf 10256777044238822162438) (lf 864776898818342940) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 69823216705591) (lf 1117015860944175200) (lf 69823216705591) (lf 69823216705591)) (node (lf 122610245001371) (lf 96762929217558) (lf 122610245001371) (lf 122610245001371)) (lf 3162411)) (node (node (lf 11611185315) (lf 900818889976905780) (lf 11611185315) (lf 11611185315)) (node (lf 8412670172895966150788) (lf 1103490771363348516) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 55531981545509) (lf 7010591501604692099110) (lf 55531981545509) (lf 55531981545509)) (lf 3162463))) (node (node (node (lf 10000375941) (lf 117656200593419) (lf 10000375941) (lf 10000375941)) (node (lf 7449468971) (lf 8456634426) (lf 7449468971) (lf 7449468971)) (node (lf 8707854107422429315212) (lf 7674674271766769500168) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 2007267)) (node (node (lf 1695903) (lf 105563317846080) (lf 1695903) (lf 1695903)) (node (lf 135802102669479) (lf 1117002667207360584) (lf 135802102669479) (lf 135802102669479)) (node (lf 1531272257522401300) (lf 7231979437793722482700) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3293449)) (node (node (lf 981871590655615114) (lf 1026906485403975708) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 4362543153) (lf 1103472077786349576) (lf 4362543153) (lf 4362543153)) (node (lf 14832738461) (lf 130849266401302) (lf 14832738461) (lf 14832738461)) (lf 3211577)) (node (node (lf 10847144912192639614982) (lf 1035926877858742324) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8486430125394151096454) (lf 134701583630378) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 65427854647335) (lf 891803991590617126) (lf 65427854647335) (lf 65427854647335)) (lf 3309935))) (node (node (node (lf 1188989884648439812) (lf 9060728944) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 62126769446959) (lf 963875881829974080) (lf 62126769446959) (lf 62126769446959)) (node (lf 16040730831) (lf 936823495189987336) (lf 16040730831) (lf 16040730831)) (lf 8121147479)) (node (node (lf 12013707411) (lf 116558434009172) (lf 12013707411) (lf 12013707411)) (node (lf 12953526455) (lf 9150593983432754987092) (lf 12953526455) (lf 12953526455)) (node (lf 103367511432038939215151126) (lf 6789140490831622602772) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3195157)) (node (node (lf 990895282651873428) (lf 9150539918246993887276) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 13624713411) (lf 1103490769752735756) (lf 13624713411) (lf 13624713411)) (node (lf 8265145767599913156766) (lf 828746999737548826) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3293511)) (node (node (lf 1515687) (lf 8265006136212335362102) (lf 1515687) (lf 1515687)) (node (lf 12101424440460528091144) (lf 1103489673596534846) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 135805189808295) (lf 891809489148756016) (lf 135805189808295) (lf 135805189808295)) (lf 85772108652572)))) (node (node (node (node (lf 548899) (lf 98965375549492) (lf 548899) (lf 548899)) (node (lf 783720904639398026) (lf 1008906379606097974) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 13758980291) (lf 666607517547266056) (lf 13758980291) (lf 13758980291)) (node (lf 130857051963562) (lf 1071957873766629432) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 9887652997285959254020) (lf 810742501127651372) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 12282388627) (lf 1116998269160849472) (lf 12282388627) (lf 12282388627)) (node (lf 123709085573321) (lf 693631310174011404) (lf 123709085573321) (lf 123709085573321)) (lf 2007229)) (node (node (lf 117110136283269) (lf 126454038773862) (lf 117110136283269) (lf 117110136283269)) (node (lf 12953559221) (lf 117656200806486) (lf 12953559221) (lf 12953559221)) (node (lf 12691900407449987498068) (lf 84668301131798) (lf 12691900407449987498068) (lf 12691900407449987498068)) (lf 3244321)) (node (node (lf 11476983971) (lf 98964502691892) (lf 11476983971) (lf 11476983971)) (node (lf 117111747322053) (lf 134701180551200) (lf 117111747322053) (lf 117111747322053)) (node (lf 6913024067) (lf 7305676355290286866468) (lf 6913024067) (lf 6913024067)) (lf 3490133))) (node (node (node (lf 1409359877) (lf 105560632983563) (lf 1409359877) (lf 1409359877)) (node (lf 8707709976289488486564) (lf 105560632983610) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 112713566560397) (lf 6493992579054663139336) (lf 112713566560397) (lf 112713566560397)) (node (lf 131407076245678) (lf 999906875724726340) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 647215) (lf 1026920780799967286) (lf 647215) (lf 647215)) (node (lf 9002857885867424759956) (lf 8265123239698251857992) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14295916691) (lf 882782497342226444) (lf 14295916691) (lf 14295916691)) (lf 794689)) (node (node (lf 101165338624136) (lf 9150503880653881835548) (lf 101165338624136) (lf 101165338624136)) (node (lf 864796144030826654) (lf 1035953267077333092) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 999920078253801626) (lf 936849882931986454) (lf 999920078253801626) (lf 999920078253801626)) (lf 3522861)) (node (node (lf 11611185285) (lf 8265096207105371308084) (lf 11611185285) (lf 11611185285)) (node (lf 47834058006599) (lf 1103483074916057126) (lf 47834058006599) (lf 47834058006599)) (node (lf 1603336999258325028) (lf 7674674288259443916838) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3318163))) (node (node (node (lf 13221666949) (lf 1117012563684425818) (lf 13221666949) (lf 13221666949)) (node (lf 11879702699) (lf 8265042170506912530496) (lf 11879702699) (lf 11879702699)) (node (lf 5436465223) (lf 7305766411889671651336) (lf 5436465223) (lf 5436465223)) (lf 2023603)) (node (node (lf 11879456909) (lf 1008916277895102536) (lf 11879456909) (lf 11879456909)) (node (lf 9076653869361651925158) (lf 1026932872743518284) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1098999269653364932) (lf 6051225691885624573972) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3244301)) (node (node (lf 18143888236565) (lf 9150395803058917769260) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115691389105) (lf 1103483072902791176) (lf 106115691389105) (lf 106115691389105)) (node (lf 69825498701911) (lf 828746997589868570) (lf 69825498701911) (lf 69825498701911)) (lf 3506491)) (node (node (lf 12282290339) (lf 98964503134260) (lf 12282290339) (lf 12282290339)) (node (lf 1646665) (lf 1103490772168654896) (lf 1646665) (lf 1646665)) (node (lf 15504007367) (lf 7305793452179133595690) (lf 15504007367) (lf 15504007367)) (lf 3506547))) (node (node (node (lf 13490004101) (lf 136348502573176) (lf 13490004101) (lf 13490004101)) (node (lf 11216124835161333678124) (lf 981890279399964736) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 14966972615) (lf 666609712141336588) (lf 14966972615) (lf 14966972615)) (lf 8523800631)) (node (node (lf 945853788618653843) (lf 1008923974476496982) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 16711622839) (lf 1026937271729553492) (lf 16711622839) (lf 16711622839)) (node (lf 122060220809414) (lf 7305676346494193844244) (lf 122060220809414) (lf 122060220809414)) (lf 3211543)) (node (node (lf 14966579355) (lf 9150593961442522431532) (lf 14966579355) (lf 14966579355)) (node (lf 14161600707) (lf 1103472078591655956) (lf 14161600707) (lf 14161600707)) (node (lf 1004422578034032798) (lf 7305766421785276301338) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3490121)) (node (node (lf 1450149) (lf 9150449851752004452406) (lf 1450149) (lf 1450149)) (node (lf 110514274869385) (lf 1103490773510832196) (lf 110514274869385) (lf 110514274869385)) (node (lf 1892581) (lf 7453340390867895566392) (lf 1892581) (lf 1892581)) (lf 105563317338119)))) (node (node (node (node (lf 1335429) (lf 963870385144250422) (lf 1335429) (lf 1335429)) (node (lf 24741897609229) (lf 9150611981338590085174) (lf 24741897609229) (lf 24741897609229)) (node (lf 8043708269824413548682) (lf 891787497707847688) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 15906676941) (lf 882809986475393086) (lf 15906676941) (lf 15906676941))) (node (node (lf 95118293082253) (lf 819754098428919860) (lf 95118293082253) (lf 95118293082253)) (node (lf 31339638464533) (lf 9150503904843137646664) (lf 31339638464533) (lf 31339638464533)) (node (lf 1008921229322191048) (lf 765688905285681164) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 134156258083004)) (node (node (lf 7822230218758660702340) (lf 810733702350274588) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12685058205) (lf 1117012562409291866) (lf 12685058205) (lf 12685058205)) (node (lf 1794139) (lf 104457765650454) (lf 1794139) (lf 1794139)) (lf 3195173)) (node (node (lf 15235113123) (lf 8486367063997741006900) (lf 15235113123) (lf 15235113123)) (node (lf 125908377247941) (lf 134702925594656) (lf 125908377247941) (lf 125908377247941)) (node (lf 15369789635) (lf 7674674287159932289060) (lf 15369789635) (lf 15369789635)) (lf 3211609))) (node (node (node (lf 2483134469) (lf 105562445430848) (lf 2483134469) (lf 2483134469)) (node (lf 8707709976289488437388) (lf 954875276826345530) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 121510062301325) (lf 7305658325498614562824) (lf 121510062301325) (lf 121510062301325)) (node (lf 974947) (lf 999907975236354118) (lf 974947) (lf 974947))) (node (node (lf 1302673) (lf 105563317338170) (lf 1302673) (lf 1302673)) (node (lf 1499191) (lf 1008916276150272072) (lf 1499191) (lf 1499191)) (node (lf 14698569923) (lf 7453232280287582666764) (lf 14698569923) (lf 14698569923)) (lf 3260675)) (node (node (lf 50031738724379) (lf 8265105201110486532124) (lf 50031738724379) (lf 50031738724379)) (node (lf 864796144030826654) (lf 1117019159479058534) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 14832853205) (lf 999903577189629974) (lf 14832853205) (lf 14832853205)) (lf 3260721)) (node (node (lf 15369281669) (lf 963869283820683316) (lf 15369281669) (lf 15369281669)) (node (lf 98531217821735768226848774) (lf 1103492970520854566) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15906676933) (lf 7231979452087373643814) (lf 15906676933) (lf 15906676933)) (lf 3375461))) (node (node (node (lf 188423) (lf 1117015862219309152) (lf 188423) (lf 188423)) (node (lf 11745452199) (lf 7822338327135587500096) (lf 11745452199) (lf 11745452199)) (node (lf 6375989323) (lf 7674728314962298044424) (lf 6375989323) (lf 6375989323)) (lf 1108019663920054450)) (node (node (lf 14027202705) (lf 109961364357192) (lf 14027202705) (lf 14027202705)) (node (lf 1515577) (lf 1117004865827897420) (lf 1515577) (lf 1515577)) (node (lf 1098999269653250196) (lf 7231817312605183361044) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3162383)) (node (node (lf 1279039888305635348) (lf 9150449846254446313516) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 106115624304816) (lf 1103492968507588616) (lf 106115624304816) (lf 106115624304816)) (node (lf 12913288357932669026382) (lf 7305658335394219212826) (lf 12913288357932669026382) (lf 12913288357932669026382)) (lf 3178821)) (node (node (lf 8486322024707295297670) (lf 1026920777309962294) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48933703852103) (lf 1103486374658949176) (lf 48933703852103) (lf 48933703852103)) (node (lf 16577781959) (lf 7674674293757002055728) (lf 16577781959) (lf 16577781959)) (lf 3449251))) (node (node (node (lf 13490135177) (lf 810733705034629148) (lf 13490135177) (lf 13490135177)) (node (lf 12953460909) (lf 8486511185782886891584) (lf 12953460909) (lf 12953460909)) (node (lf 53331750412361) (lf 6124985642184786214924) (lf 53331750412361) (lf 53331750412361)) (lf 16712130775)) (node (node (lf 10182981046450943836164) (lf 1008926173499752538) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 136902151184565) (lf 1117009263874408532) (lf 136902151184565) (lf 136902151184565)) (node (lf 1108007568553951430) (lf 7674674278363839266836) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3326231)) (node (node (lf 158336117121052) (lf 9150620983040286703660) (lf 158336117121052) (lf 158336117121052)) (node (lf 1613893) (lf 1103486372243030036) (lf 1613893) (lf 1613893)) (node (lf 53332689952801) (lf 8781559990880253329434) (lf 53332689952801) (lf 53332689952801)) (lf 3391821)) (node (node (lf 12416589961) (lf 7822338321638029361206) (lf 12416589961) (lf 12416589961)) (node (lf 14027399365) (lf 134703462678598) (lf 14027399365) (lf 14027399365)) (node (lf 2040037) (lf 7305793459875714990136) (lf 2040037) (lf 2040037)) (lf 136349643530360))))))
set_option maxRecDepth 524288 in
private def p29019 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x199426f44db8cca136a26bc66509ad137633284dc856f199c15b42bd8cce0af215ac66705691a4633086909cab023472a414d811a05320a5c08d02950546046815087a301a41e843d380d20f4a1e6c06907993a061ba8e809ca3019c728472f8e5e083a036cf3300d901ce2c183eb00e53e562d480309f2710f42514f918c361a7a0b6c61f0d3d05ae0b6869d02d53e3e123834904e53e0e3118446824f018416381268dbf1acc0c142719f0611642bf86df0fc61c4c3c1818304e2123a1eac06907a934d6162872a9a4f34d469382c31b6934d616382c11a691df63ad877c8e031f8c3804f818106088401f80969dbb02247c085831dba1b7a7c6c02d075d3e2e04681771ef13e26016801d08020eb27c3c6b503053aee01783ae9cd3013473440b9817218ec75d4f858af2060a0e6c06103993bfe0328efe9f07116405c4f8188aa02e27bfc061058e3c427bec0df1ef711ac0694f7981be3dde23680d29ddf3bbc04d4f7584fa034a7b9c05d1dd53dc61a4817c9edf1d9c3634f6d89c215da7b5c06707f217841e94f698842128a3eac5d10faa1f2a7b3cf2b03053d961b584129d7f092c75f4f6381be3d627b0c7690ef71f943bd4f59811e095c069407180ba02e436f87e30d8e01c40038ec09de701747ac480390061a943ff476b81723bcc09446e381721b7c37187e30fb61b1c3b58f599eb20eea12cc06704b2034a7afc3e7091501ce0398f5d9e2a060a7adc05d1eb300240384f5788da15da7aac2c70e553d4e15f83409ea300d404d4f4d88aa01741b58f4c9e9f01747a6c3e107791ba637480b89e9701740944e718afe39c27a4c6cb0f0d3d1e10d82729e8b1b7c05c4ebb9d7609e2760cec103991f563f387d50c953b9e02e8ee69e871a9451c4f418d961cf279fcee900e53cf602e80729e7709143954f3980ba01b279bc34904f13b4e2bf84908e57017477e87b70e56072c00980071da53bf602e86cf0dfa3bf276bc0b91dae060a79ac6f90e091cce3db87328ec71f6c3b147718eb61dc2777ceef017139c605c84911ce21b7a799cf1502f93cc63528b3a9e5f017404b806f1e5b1b2c36b412781d2049a106c08704193cae37c87169e531e343ad86dc9e4f1ccc3db86da8d871b0c3c64eb981723ae403746e78dce02e23c8c7e70f213c9614482a29d230a24189472f8e5e3a441394f238d5205fa77acef502591b9637280b89e430a241504f1f82ea0d0278ec28d065e0c4a377c6ef0fca1b2278dc46f01a53c6623d85728d8b03543624f178fc61cba393c7db0e4d3c5638b86cb8fb61b2a786c0611e1904be02f80b91de604ba3a9c7eb0ea53c4e17783409e233b040e84f0f819e0d02786c03700d91b563f286d49d7b3af413a4f0b8b663b263258ec90f7d1cc63f287309e0301847804f0982b202e404c8eef8dbe1f8c3694723844209d2362c08b008e02a2361c0b90d8a1ba235dc7230e561aec36186c70ede3bba783c6e301713bbe77780709e0b1f6c3b54f038e561edc3b74f01831a073277fc40501013bf60368005024d3bee04b82731df31b543f2873a9def024423480d29deb3bcc05c4ef19de202e237cc7db0df13bce37c87db0dc53bc63728e87024d1d0636187409ddf00241de46f58fc61bd2776c05f00723bae0368ee981723ae675c86c68e0f1f343834ee7807201b2772c7670e253b3e76787229dc7099416d4ee1869a09ca76fc7e30e451c0e3f287028ecf1f8c3b34edd8d763b6e389817e9db302e476bceb90e25053e046814e9dab0d0412d83628df71bec3e687289da7049c0368ed18dea3b3e3f186c69d9b1c54765c7e50ddd3b263f587d29d8f017c0934ec58d861caa761c4690b193b0639580b90d861b9a75fc18d03953af605c8ebb8e723ae63f186de9d6f07dc1b146e18dc202e275ac0bf01820d02759c3390677261c353898282a702340a943398d4a1ab44c240cd8676033419c4ea98cca0e5c2a584d683373aa43a941998332066c32f4eb180f204e2757c13f02bd1d163f3874485e71a0433082f30d213ab60c980309d571994258854d021a1362754c7eb0e851f7e25684ca8f271f7c3c94ea781e6197a752c7ab0f761d5a3d3c7eb0f4d3a8e276878f0f371fac3cd4ea186120d8a74fc70d0e8f1f7c3a34e9d86361a7a254c261042d127e24f80c309513a6e2818e998956132274bc01d005a0ea2115c1910456085a736c3751cd93a5633382fb062e0ad2749c7231d231f8c39c4e8f817e030c2b94e8d86321a7a745c069079e1a0c1e64e898eda3a1e3e686fa9d0b0f3c741c5d70bbe197a0cac0c9019600c20c9c193032a197a27bc68309ee01a423883ce9d0301a423883cc9cff11ec0694e7d8a8e113273dc6530cb213e273cc455091d1ebe3f187ae9cef151c2284e7588da129a739c48b0ece39c63f187829cdf097431b4e6d812211c420f44fd89fa195427b45878b0e1a7a735c4f909ee1a0c2b84e6781220dbc733457188d601a41f9836d079d15b62b880cf0ad9398e2358e629cd3019406e84010101399e2168469083d399623583fb0799398e1fd84a69cc3153c190869e9cbf065c10b47c18fce1f0272ec5470d3d396e32e865505ea39660ee82da9caf125c24e80d28fd31fac3f44e5581ea0532729c4b5096e00c2728c19704be077a727c5070906392a726c48509122b52725c3b907d9) (q (ReplayFast.packedGroup 6 0x427635686a50d622a5284dc4bb09e60de432f5099884a108c64450979bda0eea84ac6170c36107a849c51b0f4a1b42848c06909f9423e22b83e11bda0efa6a1c3eb07ce350a846c055023d422e79680969f5b010c7d65089811e098406946ef87d2131c377806ea10f03940748c788ddf1bbc07f508581e6054a3b5c05f0ed5420e121818b0436083a840c63b04f141fe23b83d2a0cf11c4833433782ea098419b507d81ae02b283dc25b068141e683c8362860b0c1415b50658a8a419283ccfeb0b2141de2ca85b2a0eb1edc3df4f0b8b2a3c2a839c5490b1541c608982fd056d41be2a284d6a0db12e429a412381da052a08ec123003a0472835c4b309ad41a61858690a0cf0dd41e750658b22162c1b18feb06b90ec632385b6874f0e9c01083b0a0c70364056506180a610dc1b783a8a0bf1d34150505d8ac6162a82dc53f0966136282cc68709fd415e34382d8a0ab12c426d505389621362828c3170d3d413e18b82b6a09b0e7c2e2419b83363c92825c59d0c1d41262a084190a65411e34384f8a08b098419e459f8b42167c0185043896614ca820c10d09b137de07d81609b870984115431585120c5269ec27f06b5349e69e8d271bee370a81fc4ad0a493c7e1308f1ea07b01843b78f051d8a3c1c00781cca07702242308778a073150429c503780a602aa81ad0191a3140ce36a8768a063057404b502f8b46183a816c54902e540ae01d83dd1bdf0ef46f6cf6f00dd37ae6f68def07d237aa6f6c3dd07c637b2814c53d0a8e053400e80aaa04f011c0554d3d9a4e34f26fbc2c7058a37da812c623089d408e2968e54a0430b0c7634fd9812e3f640bf501f81e6052a80ec34900d9406e25c853d0ac614ca7e7c6191f9d40660a5814f01ea14ca80bc6c700dd405601c806e9f2b16ac7ca5013805a03bc07883d50bd3178c2f4865ea023153434f500f86f20ddc32f500d9d9e0732805c46b079d402608f854d02e1401e25884d6a00b06247738ecf0395400e14782b4a0030fd41e74fff88b21de27fec6b310d93fee1ac869e9ff300d41f384291fef01bc79680989feb1e342484ff38c3618526b6c2c51ad93fc637a8eda9da7092c0c6808700c23c1c3938ed29fdf00d479c4fed849e3c1a7f5c25b02f23de27f4c1791cfd3f9e08d812301de0ad27f2c6370b461852754c4b11d513f8e2c1848a9fc30d9c1dd4fdf88060ea27eec5c7079d3f6e0bf80991fb31b5438a4fd786e60eb27eac2c51ed53f4e23d8faa9fa30db41fa83cc9cff09a473f4fcf8b3a18527e6c6f10dad3f2e37d81d09f933cf47a4848a9f8f0fac2c18f3d1f8b3c540bf4fc38b8e3eaa77dc6cb0de21be477d806e9e07057401e8f029f8310a404c4fbf8a961362781c21d1e053df62558f7c9f7b11ac1e64fbb8b0605fa35fc1291d0e1afa21fc46b094105a606c8169087e02aa7dcc02f07553ede1f58f3c9f6b198434f4f2b8afa13940bf8f2b02513ece275812a9f631de476d4faf805607127d6c4c701fd3eae13486369e6b04a479a81429f5318542ce85ab03893e9e15f812e9f4b063476f8ed39da6072a7d1c54b0d3d3e860c981c49f3f01bc7678ebe9f3b1b2c0374f9b88f23e661b683ce9f2f0fac3f54f7d8d821d0a11cc367077908d611c869b04693d961b683f507593d463c1848a9e9f09a419f4f4587ea1f5a79bc343066d3cbe3658f389e4f036421e80ac9e230db41d6423b8c3a08ea781c0971e4e083a397c0870436062c3974efb81fe140c0944eef84ea1ad41394ed3857e0cfa760ced11e710dce1b983710cbd3a1679c8ed11ed51fae31d845b09191f9612282dd807e08843f242d585aa195c16e47e79e060ef2039c05d00e51cbe121872e8fcb020c77d47e381063bba3edc0611d811f660308f108faf01a474246bb80c61aea27bc4f709f11f4e22c8ed28fa3091c79b47cf81123d923e6c0831e5d1f260348f7c8f87115c7a747bb81063d42037c05d00dd05060428140839701840e5409b8106026a107c087041d050e0428142828b02140a243bd80c60ef204bc083012d104604484108777018c1dd43c180c60f021dfc063077d073e03081ce83a701840e941d180c20742094c05f025104ae02f812a825b017c096440f8112103a04cc08301310276041809c8423021c10844138112104a3bfc7e70efd1af63ed86bc8f431f6c3d047218fb61c82378c7db0de11de63f18f448d731f8c35c475d8fc61de2075c75d01d51d663ae87588e9b1d743a647378eba1cda388c75d0e211eae3dd87aa8f2f1eec3cb47778f761dda387c7bb0e1d1e063e887808eeb1f443ba47b98fa21f0a360c7eb0d811ede3f587c88eb71d6c3dc47a58eb61e923c6c75b0f191d963ad87648b331edc2cc47bd8f6e1f3a3dac7cd0f691e8e3e687a28ea31f343a847198f9a1c623b0c7e50ec11c7e3f2871e8c971f6432546eb8fae192a360c7d30c9516663de859881d71bac07540198d82006235fc6bf00311af635e80188d731ae400c406d80ba01b275fc0611d7d3dae0748ec69e6711ac7b544a9811e12a2115c08f045539960348e649cc70374731441f8122107a058c08b016102b604580ac8573199c15c42bb8cce0aea0efc06703bd085e04782169cbf023c72f44d98cca13621e7c069079d020603280808157022c05540a9811602a2057c08b015d171633185c489bf) (ReplayFast.packedGroup 6 0x20282fc5cd20bd44e60ae91388e431b5c39081aca293152c26e514787b231c28a2c1552159450e297814ca2830afc19b4cbf8106022465f513f89d604a289ec42d1cce44ee82d83a8a273088404b5137870a140c7164ddb84a6092c6ed513582ba0262899c54d20a544c601e815b01fd3f3601e8fcca25f196426e512d8c3e1812895c2c71e7544a67e28f38a24f088404d51258d86123a6ffc1890395313631385d089ff197432b84fe9897312c62683e91bfd312e1f183db1895448e12287790ed61b1c0028f38a24315442c5511f831a1f6a88ec1a9054e446e65a85b89e5f00d404d8f2f0dad446630d84a29e03092c78050c38d0e430a88bc0351d091cee38f873aa22b088475e5113860e0462888c74104e530d610e82211869311610f8c44855f0abc34f510f8bee0eb2886c76d1e0a3a1c783800d02513c262328253010a00fc784510b8cb2194c27d5109810a3c22883c2511ea943b634190eca20b152c82951038c463a327e6c15d1f99440637a8ec6a1ff106430750fd858e094477a50fb8c46029c22850e78312439a87cc36b081d43de0d485b8a1eb16fc1d54fcd81323f3407f4def802e001c6f75033a0660262879c6210d3d43c634082f90d2140ae1b3902aa1df208483b42759e8209d2876c06921d712c427d50e983a61bec0954ef38d9a1db41f08ef2a1cf09143ed46bb8d760732870c36707b60eea848c18920bf094c0e65035823e0464806c54d09ad3ff61de80b703993e362458e7d9f3a1e1a6fec04701aa02026e3c195079d35f623c83ce9ae310dc6b2c36f083d34fe1248f068a5b14b40a94d1981de007c1488118817b02f405d836f00ae00c2675c52f1cd9337612581d2995b0e9402a85c49953181c32f48eb8b12424472b486181da054a3f0c74d0fc21a3a42fc8a7111a03ec475485989621a1c32f48538d020bdc34846418c82190c87048518a921632426c3830b61212e34d835e90531a6c34c817102de013c0564827803a3e32412c0530161208e359885e9043417c3e3481f8116023c13f81b50469206e806806e8dd71bac3f880c7018a0d043fa8805903a0d82375c7f10dd61a4406480c70122023c329867d19b91bae4028cb10dd621cc3f888131012206c048808b011e3f3c30d8e7d0c2a12642d186049037031c06280910116023c0468849012a3f3c40f881b10ad207e4328849018e031404580290036437442583af068221ec1c3832f199d206e09f8c97194e0b0c1a08ca8900b21cc4028ffc901b0c5c15a48058fe24324402884d0d522142402c80506361fc406380c506820d72402c4e10dd61fc406480c7018a009c04688050ade206c33e81df0682207c4068821065e33ac09f880a904337f469f82c51b8d207e40f88530aae216240fc5530ab2218240ec2030271206e3f88690901b35c468c82c51ac920163f884e10d2203240628091011a19542ba853a8dd71bac41186a910511bae43988270fe2032406280910052023465888051042147c09f90c9103e1bac2a286910cfa0f5441485770ab240d46c084e71af91bae6588805027e2034048808b0052006c047808d103a32b42a3881b012a3f3c41283af0dd532b68648cb1100a2034414813f0a3e0324062808b011a207c2bb8559195a0254804881a90431fc4048808d104214f429c90e58caa1a42439c6a510e5434624c8590a01302440478fcf011600a400d861b20111bae1c38caa89931bac3cb84c89aab1e5c3754ce98a9e113266ec6370c2d1fce6748cdd02b232123f8c7f31aaa0c1c3f85009889e113424c83ac9aab09fc18c823b8116023c11d4cdb8b6632d63dc87488fff0a1c15147f38fe61ffa658c31b21a11ffe18387f48ff7151482947f3860e0bec3f9831b20111fce18487ff21b60094183801b05f6046410c80910116023c013808d194a32d46588cdb0fe63f3c0e287fb0352328a65ac30705f6009400d8119194a031c062808b1969339e672815918f932d618783411969336e10e821f02ba35540f98d509963022c0468c79043a087c66d81f319ad32960478ca5196205640ad8ce699633294045808f1902055c65850e38d5a218a7a2c661096219fc82a8f4509f54376048808d0a7e4372870c4cb0546437e3a68798a013022c012801b011a40240b550dd896614e23ffc3070ffd17562ea865e907320e4355887aa1970c348644d538616432266cc7b90b613296045808f011a32946a9815d19b133ae42c832f1041217635786ad10b932d68658ceb02b632d286dc6a5101521ce3568872a0a3199c82850d98306435e7978716a1ab129c2264f2d9af2364c0ac8cd08f7700d40378f2d0f75434e18d835ca1a3022c046854902e120fe35886a5107d3ff67fe885ea19f1a741b150cd905e1ab441650cb82ae056464350c98cfe1a42863ced11d8d431602980aca18712c426b84f909f611dc80050c1833a067c32f50bf810e090c37350bda0c60c8405545f586e212c41d785f507511ae603081890d7140061b69000a17711841b585cd078142e6074876aa16f022422f8778a16b06240d550b3821e0af2858c57b0ac142be06b8229015942b60ba814aa15738141f38e1099fb33fc1f38cfca15311e41e950a788d6128a112c257044a42960c88216a147012c04050a18d5a1a94566509fa13a427c35386ab1525427e5a286b5152d))) (q (q (ReplayFast.packedGroup 6 0x1a2c171898a886310c434f52658d4e237a931c8dd0a0623ea930d11b0541497e3568a2aa4bb19ac3378b16a4b719ac3388a2aa117088484552598c76449292bc5390aed495635589d8867f030405f833ea4a7108c7c6525186da0f4291dd23b056922de1c388b6a49f1a9c4d7524d959a1aac52c524b930606a44ea5249959e1a9c56542f785ee432284dc65f09f6426c2eb900aa48f1a9c58a4a118cea19dc50852458a921642921c77b0f0949060618576a47f1aac35a8b2094ef29ec3538a76916f0e1454f48a7893612540694643916e229a2d3c6430b651696341865f0b4a169a324c6490a4548f63c6871ca47706c40dd8030a4730f2c2f852379e52122a91ac7a71565465e8cb86a90d662cea919c6a7142d48c686f84cca45f2c2c3a14a9d870e0e1454e45938b2616da6aacd55099948b637287b50ab948a62a69228a4571ddc3e24faf80aa3eba914d0690caa4102913c54d200d2c162aa8557160923d62aa855711e94896239856ea447403c1ea5221a37e16e290fc5ff2395486627c84fb08ee15ca264c679095613228c3c0c30ae9435625d865e8ed33b2c3b44b0b8f4e148a578c3811d352b96183813a956712b42914aa5803e00bc1d44a5385ce27b24cec50f0a22235a4c6c99d05ca26322d0c5a1036617124dbcaf10a262aaa458c8b114c926b658e84ad15dd269e4d389ad138e14344dd49a7936e461c28989a6936f26a428889b69163144c52948a19212237428688f0913f22c444f88a105ca22b250cc4730ae9266e04580910176032486a498b9376266c172898a93df27bc50c4aa3954a2acc551921e954b2a9490c8b0a954b2b94577850b154948662828511155d22c6458921911992c2e55e85031615487e574850715512356284851311a9487646b850b11ed486e061856ea4330b9c17088ba91630b8c17388b0943328641708a82a42f03fc766817e93df0b8c17389ee904311e41e646438c86208290ac04f0151484e71a8e3d07ba31c2835c53f20d548461cf84d6a41f191c152520d809e035c054520b8ab2155458548b785c622da904c53f0966135c82d836f240f015c1d552058d6e2522901c2e112b54806341865ea3ff077c10351fd8d5e2ca28fdc0f9054947e656786a9157947de02c83aca3eb0c1c1b151f3850e0a828f8c68505b547be1c284ce89eb1a0c1e284f4a3db0144058442b812a10aa8f5c74d054947a614382a4a3cf2cf43548b26a3cb014405551dd996a0a928d8d1dd0d6246c28f0c7c50f8e1d343cb91e10549478e0dc8236a3c3192426651df870e16c28eec9550d5624b28d0c7452341476e7138e2507b2387a49fc505127d471618c91c4a3b3033c19f51d785c628728eac2ef05a93ed618c8fb4a3a7474c35586a514f1474e53d86b1164547468e786a70d4a2bfa8e7cb010d5a2c0a8e6d1cd0d4e1aa457651cd96021acc57851cba396473435386a5165d47368e58b310d5a2cca8e5c6a90d661abc5a249c9a396271435389c8a3971aa435989d6a3934724542c6af0d621a9454251c9a3921aac35b8b32a3932a5c3548a82a30b47243589184a393276435589a2a38f471c35786b11339471e4e386b71345471613f823ea38712ec01851c1899a46fe3cb87c4a37b196432984f4a3771f743a28791054646e632484caa36f09fc0dc823e99fb33f460951b581f62252551c5090a262a8a8d9c4bd0cbd46c6352892ea15742ac62851af8e8e1ea28d6c661213d46568ca8a6b0d4e299a8cac6ab0d6a2c0254ac9bd0d4e26e2521c32914852a0654086b50d6e4652540ca950d521a9c5404a95952a1acc54251ab870a3a6a8d4c6b50d6e27128d3c99d0d6626828d2c2df0d21468e17087fea3430b8c3ff41c38746070c2e2487792a203ec57f486990d21a9c356887690d321bc3528868a33f467c35386b51349467e4eb86ab1341467635286ad13ad466e8c591998d4e1ab44ec519796521a9c592519596621aac5404ef580be3bd28c9c50d0a1e24ca8c8c50d0a1e2b0a8c7c17b02bd46363528a68a317275c35289d4a31303b40904ab38a1a143c2808ab2a30f143428789aca30b1a944d24101808604028b7c3dd22dd31363398c4ca307020c69f50b188b242c2809c47920253c0e1218f029cff022c73f513181ce44c2893c03f224d21663328858a16b00e485a518181be429a814c549205140c601e90308f9f11743e747cd806a1f328aac45522a945460bb9150a2ff05dc8a15135807a44d287dc54f21f540262a39008a0e30c5c8384f4f82f23d3a85ec0d92179412e30c904a8a5b05dc296502382ee408a0b4c04f02d1397e12f8e5ea2fb01440e2517b8b9a1aea8bcc58102fd45de34c8588a2eb11ec8b9c26301a520f635386b51079040626381008dc71b8c0018011212d45c61628dfea12b4254308516f86ce00ec162806f0d8e1d9c76f83bd016e07428b6c65d05b545ae768806ea2d303640574def84363e3a35dcdef0d7533760c68cdca2cf015409051658a8a1362845c035211514b607a852c9cff019406a8e7ea2c70fac2c18490a2c31bec096515f831209440e5502781aa409a8aec4b30a69456e0bb8122a2b3197c1b985a78b4e00c28abc36d1f7945561b48423081d454e2ed8d7c9dff037477f508ba1163ce28a8c4730a5e15ca8a7c61b0b52105c307514d80a602a28a5c04d0806) (ReplayFast.packedGroup 6 0x2545704d11851a0c4a687c177029505062a2814101ba1642650c7030e2902e612480b88e5f320c63e872f1901326e0728c9a993f00b41d54c97805e00b464b4c9d91261ab44484c9b82ba00f46ce8182992f0a641b9491f9ece3b1a0a0c0650a8a4bdc2c5830702820234832831b22b64bd20a0c54525ee349c2c883070b1611b403283430af2357c755856b1a26060c38d8741028207c40fe8203193a326c1b08ca1048a4224139821b193d05062a292f7068615e464b81830e2a1b5438185910b16357c829811301f23aac6a9840106fe05646b08421073e02746b18099000a050448f86ad0d4e255248fc91f12960a248ee90f6992f15142c8858b08da1004251854525ee357c69385911d56344c64b858b0ad611b41a18579084234440fe8d0e9a23019468886d91adb1c640c14d13887a409a688d127007e344c04d8f59043e34426afc54525ee16442c582031abd358e0ac803f0131357e183846d08020d840bc8d6d096615da693c54525ee164497a83070b1611b42008065068615e40c187170e2a1c4c37c87271a4e3dac0968ec709c20034009925706c20d740f4827f04fa1a6c2518f8b072210b47de8d5f039e358c2e38e6e9ac7357c02f819f1afe376c129825109ce38a26afcd5f09ce358a6bfc1cb0ef235fc6af525789a604340bc81231adb05e42368d61085a495a6b0c46d0945349e2a292f70b224bd4269810d060e162c236840100ca0afc693836306c20c640bc86eb22b63ddc7f4824104ca35846b3c42d0945358602f85390aee138409480e91ac240ec6b382c51ae535866b68d609aff11742328d7e9a4f0afc3bd830708da100403281e904fe09f42518421072210b43758f7701a6349c2b58fbd1b820dac22e84109b8337046d982c71be9370616282c31b814bde7348590a5eb0c1c09a52f38eca1b72964c6031bf940e6024811e9fc711c41ba83d4802f004400b87da9d870f7c7f14d8b8c324b2269ec3191a7935be6fe820693d7106481c49998aca3b0c2994989933227ac173898893330b9417189988c7f332c6c5815d02b234048ad8d6e8b4f18fc2d3427584ea01ba75dc0591d760712246c45509194bc602c81c4a5df0a4c0188103056d4bb6239841ea5d7197432b84f88f6315740a187030f614ba619a836085d70c5c17552e7862e06f417552e5883a14ca752c4bd09f5390e178836085d70bac8014a8f9d4a148a512c45f08b2119c72146bb848a1aea4e8ca25151e0b844e852e389e613c486052e182c6053296fc05d1d714b762f09000a53b00dc073815702864a7403752db858a3afa96cc4e52519438623190e0a5af115c27390e09eef037403281791eed4b56047825f01a54b4e22e836b07754b460738142833f085c0cf860ea59f15f40bf46ef806e1bba966c36707b64b2e263838aa5931674308515d8a7e45723b9c7910ee54b1e7438128a58b11940c487e6a58705f478acf1500dd4b0601c86b9202d46de18c91b6a27300f489c4ef388ae3bca840c249210143462a390d0a083153482041c38c46070a826c61f209939fe0bc8e7ea3030fe48c04dd38a7a374a938c54324e143f603090fc9de3017c778510d84ba0a127d2c24b1f49112e02f910c8893112c34c8448a57f0b048af47e78b9a1f9c82f52bd87ce4aee01d806ea5731ca43668f39000e073284bcef307c23a1c7a58015000a425a85cc08521714ade0258eaca56b15142c852b380920202958c31d036a0ad2957c0fb1e494ab602b83a8a55730cc6bc8d63220e345a954c08b0122113a953c4fb251613e293fd27d24fd4a7e94f89f905c62692952c6550cae03da951ca2d152e0b844ec52a181aa02b26c9cb19159e140c5814aed95da37a41a68d92931b27bc4c6529f85ca0b9c4ca4a5394a6262a16cc65b0ca60b6294ec7030d91498e93186a524d517ae2f5865ea05b0c6c816529b895a1332949c1790679482e12586baa36705cc0b880ed21192c1e9058b0716390df625d837ca1ab1a1c86a506d821a162c0b5852d09b1374e2b1906c9b3b3b3407f4d9987722c62661c683236533060489292997732ec6e98cc3043e367265dccbb043608846604cbb997608746cc529988da15d2938c14924e14a5e12b825d0c214a5612b82169f8301047e0529386de00c2948c0d1042d4a3e094800d0ef14a36072812886f70dec20f5241817e490250cca190a714a2e23b83cea51313ac85c528789fa2a8a942c1470a6934e669c8c511bc23cec6dc52838d0a49f432f49db8652276a940c0e50ed548761b6829291ab235490e527f8d0e46ca4b0c9630a1e2582149c291052600c293ec29524f93c9e0298f2692ef259c4bb850d12dd49f614b8030a4f711b4250527791a6143c46b512380c2448a583c557160d37ee34384bd052e197a4dbd2771bf626da93cc68705b5296e0538ce8916322c452d8a690a1a2a0a458c8b10a22143c52b5277959e2c0c2868b329bf714442878abe9b0f37ec6f083491b152bb61a283471b0d23d647a88ff0ab223da481c9030aa623f2518caed1612140c55d46e380c61b8a4f6ca31065e27b293aca790aaa2a0a939c0ef01e2197a508c61d0d3d19ae3358a10a4e3130429a526f9e2e1c4a936c61d0a923a32935c8f311be140c47e5269962e142c5665267a4ce1ad4355891aa4cf232c35388cea4c7498c4784a5394a6)) (q (ReplayFast.packedGroup 6 0xd66356891a832730ac2a2820b0b22162c04991570ad6158c0c988611131064e3328c1b18560db42a2820b0b22162c2368e8b09a615c402b8353068615e40c287150daa00d404c84210756166c32f927300d2064c08c87ef0525064e3328c1b18560db42a2820b0b22162c2368e8b09a615c402b8353068615e40c287150daa00d404c84210756166c939809722ae01a40a08093027241a41ac8517032600c486d880883274b8c0c98cba8a2f455c2708343030a1c5c3d084c30a2e308e35286ad12a5306e2a285911856455c27083430af20d4c0c287170f421be40a084c318360234658880b18661a9428b4c1b8a8a082c2c585911856455c2b1856b06da11b474583430af20d4c0c287150daa1c5c37c84d3028219944308c1b01de426a60dc0931132455c1b6846d1d1601a402b803118460db403480570062455c2b8846d1d16456497181931a32306c09c8359181d308e2708129000a03a404b92e30326309c10f8c22986730846198c2f81d204a2499c1411a4e24cc6158d9c92670d4c6158545041616442c5846d02821994499888511ba0c6c6128ea0926704e4086830b126530662ce8619183122562a2858b0b22399c1a980930a5e22646178c451129326e9398118988b1a9c4484c2f8282349a616c03f1e71306694b8f78981f00fc7c08c45012d226618d81709113430410b46bd88e614bc6b2420b82820d4c049902d0416130c2bc834319361af40c287170de244c46898c188d7b15e41a1820b007a0d4c86b8184841715141058590881b11cc6b2420b828204cc049902d06a6082c206803506864b0a206c7fb181e30541f988848417024c8168d130ff60f5c8ab81410266024c816835301060d0c2a285791132060438b87150e261b546168c15006a026404b858b0432108402e854508da136482d8cd506f603a46838889081a102c35e8779030e082c120821719ed30b61a981410ff604cc049902d181e0d4c2bc80352251303e60b8c0f09ce221a608c5450b1522661eb915718590d4e0aa815902ba4ad444c83d706a61fec8ab8c111a26338c1f18ce098230d4c0a0815502b205746898c108c7f1a943568b16876f0874121827286a719942a292b511320f5c0a083b70b1611b431f83430af230bc18b831906a634526b5c5c325e135a686084a89a2b05548ad805702b204e408c802b095235a468a4d179e8209ca68acc29184e060c6e1824322221c6a617c5450b1605548ad8665256a22641eb814102b20edc236817900ae0d0c2bc869f087634540c187170d961be46b591571fde30bc61984e71a2d35ae21d817908da0f5c2708d17825a0afc1a080c1094534561eb8d1506da43d231fc35518490ede44c83d7256a05041a18545076e0d741b083170632345c2c5846d0c7e43242b580df09460e7c302827d03d643b406982d50dd518fe0aa805707ae15e48ab863f0272046231fc15522b605640718d15030618fc38b8d6b1aee1be4810463f82b2055404981830e2e1be409484e70c7e40846bc4d1782ba05640a083430af2345c6088d69806a436268bc1551a2715142c5902309b10ede2a2858b11320f5c95a815d02b205540a08545076e1fec26c9157204630b66708c1107c6338a1dbc15522b6130c2bc8343028205540ac8899256a19942a283d708da0d641af83171ad2376c1db8c2d1af64b749554c2d86be0c6495a889907ae05640a083430af23e2c1ca857909861b2c3d08d171f7a138428b86a50d5a344a1dbc3b30b8634541db800503061c5c38d86cb0f421d0475583e309ce30a46118c2d0a2e088492b4eab9e7230ca6edc05707ae0eac01691129ad3134c02b86650a8a4ad444c83d7028205540ac846d06b20d7c18b83430722444c1eb857901c603bc1db846d1d1615c42d1865e876f020c68a805f03061c5c38c86cb0df204a468b84e7076e35e46b482470dc9345e7f78c2e9a2b306468b83e31a290d661ac8c258d3e10ec7b348999bb6309408992b5113210ec34d85450b1611b46158d9d1ece3aac1b14f6781be128a755c2ff11b9367635288de98570ffc95a4c2591321a6c95a85451bb6162c2698159028215e42618c251b3a0d7c7558c191a2e3d7436687a30a3a145427083ff02f210ec23685771856482429c4eab91321a6c6ce83631bb6015c0aa80ed2225367695a8899087615142c5846d01be0ffc2514c25a56a376c02b815502820d0c2bc84c3184a03b408c8d27860e04e2618c4e70a2930ae31086a51a4d30960ac8eab03061c5c36587a11eba145427084e7185e22ce1f9915691334ad41ff83430af236747b38545028205646ed858b02aa19948ad8e8d0d3e4ad423683430af2130c6198c2b064a060c38b871b1e0a1e843a0851509c222646188361185208746138e5f184a30648ea8307058e22ca618c68b01be128c1c8839f085a3ef43028c31185e171c97ac36b08ba0ef244cc89925ea3fec09c52f5868630a492bc2470d5a09da615cc33185a0d4c3468c2a9ecf15140a081591bb6162c0aa915b068615e42618f670a3a1e847c5c7170305370e10e8221184e370c6114f6786863aaa7aec03500dd3aae6ce8c329bb7376c8b24e29817e033c2514ddb828205740ac8155068615142bc858b204630446cec0351aff3d740374d63923a357e35389189a4f25a404a8aa0993f007464f4d13930a) (ReplayFast.packedGroup 6 0x1cc438f8e87025a04a416282c7000a03a48438c85190e02340fc8175211231f40698c8104b6066c64141ab89c21f9c06e82530b9a11943b790bb03560f046468c8906ca11a4216804d07521fec250476f8eda1dbc7438ec502524b1e00981cc8fcf0f5c1fd8401191632241b3846503561f9c3b68013258d4a3e3c387830df24a3a971c5c70c6d4b3603280db01a54b0e0aa814aa557091c3bc52a1810e0934783528583ca1cba7b1c2450496320c7b18c80a4ff403c732527788ae115422d8c8b191a32542ed8fe2a4af0fe47de437386ea39920c7c06716ce3b9c79c8c7d0066063c01d803106e6322290bc1fd18f945661229158a4230d340c151b7949200e403786c70ece292c64a847b08ea324c8dacc8d225e4b4a75ec4631d7a324a8c8c1f1181945ee1018c82a2b307c463f513189ce3242897c4e31921447e043911ea253320419b8c789d27021c0448c81191a11a484441d19d26074288dc25322330f844254f5582f211b403280dd211209a47f48091080a44647f24ebd88ba115c6468c8f01223dda3edc24500c21f6c75e8187031a08642548c809037000c007881a98df3d5463b4c618692321a525cc8304920f844258c7f0c76115c0f28c7d007201bc36786d10e821e34607827894930f7c6484a33981a08361f18c90835717341b384650781066e0c5821b035608340cd8e908bb308c479345d58bb21752513c3f522a52676190809f02e522864508c6107c238ca450c3d907ba31ba3f9c8a124ee267428988e8859b0b343f9487f90fe292c1938a2693e3288454583271491277e4ef89f1065e28ca4efc32d0652277a4f0c87f065a0ca44f0419989e213cc0cc511396aa0d245ac4a6994d224b407d89a29f733ee44794897a4fa415a43ec89b10fa03ec44b4d878a864a12576caed1b0d342e8898d0b084e323a889c4290846323273ece7d09194446273812ca1eb115c2c183df092143b622d9032a1b701641d750d9809e048268ac0530cc6199468a50d78846123484dc7850ef61042831c057024134561b78d14891b108c246503387d6408e73e8490a02304845a44ce380a6338a801c01507753ee68da88ae9cc3037495949db865a276a6a8ca0b14820c9c5354a45948a284c1938a6e8a4f10d4293840c99cf12c49004ce5895614142654cd78c3e152c1cf92a8995f0e6c80347f18c4246da062c0c7018a0d043f847ef811602340b587ee994b188c730481f903e1baa3f7cca50fdd266e6738cd682b732bc6a8815b19c90e6630f899b07324aa243dc86d0d4e21ea3f8c7f11f71219e35388669ff705640bf4fb99a7a1baa3f8c2ef0fe13e2e833900b08993dbe2a5839f225e41327b3c08f01223f3a50bc6af0d5a285a789c57f03053bbe23a8faa9d930f845d74eab8ac61622751c1dd0c093a862f886049bb7191c1504d798ece1e721accd791bb61a946bc83591bb53a667b792d29bb719846b14dc38866036423484a29b3b22ac35388ae9b373b242d84d97835243ba6bdc661239535e68d683070d2e35ac8d6830701f204ea6b5c20306c535661f483eb17f1355e0c48d2f848a0732696c6d5226934663b3875e9a2f16448e44d15886e0eba529c43d206d282696984252065262e529898b14120b845344d138d2a162a683c69519ef05e42c54ced8266081409a49a78cce198433289a70cc625dc0d48af523222c9a671c6630cca3c42473cb390d4e2cf2452c50f120d221e452888701f6239a481c043259923d647a890312153386076917e99bf1994190901099ab007c7dc4cb7809e02c2659c54b242132ae93f8030994f12e41bd4c498afe0602623c05d04861b92622cd171dcd30e62588c378d0e13ea61ac6650a7e1a7a619c0e5242d30b602392a0985701448314c298962411a613c7fb0a8a307602b84d6912b3a642558ea286230cbc1468310859b2254166815b1aad303e35b849094870884393873d1ddd28d6027906285db0bb480149338932472244ac15d0599220612881d090ff2a4451a832f13e5212e232917a9027139c946480b88d60f4a39fc54b09bd1c865368a43162d1ae635c815b02ae32da35cccab02ba35622c9c80b0d4e201a1a9ccdf02b233b2166ccb302ae329a105c865102606a440c4193807e08843909126830b1c6439f414182820d4c10583430af2061438b87150daa225461589330326212c16686650a8a16442c5846d0e261b2c8ad86b9181e015c8288e8d0b26349c08c887d005635ac0498cbb10fe30dc1f18d9a90ff087461a83e31b2d164e16685450cca3a34828814106a6082c1a18579030a1c5c38a86d5112a30ac4998193109616442c5846d0e261b2c8ad86b9181e015c1bf8c1d05be0c1c08c888110fe00ac79082170e92098c825860f0f72164c4464c1d82720d8408c802b0951306e0158118981f15142c880df0cca162c23680f906fe128c1cf90511ff604e4440887f111a0a2488d82a48d7300fc04c84211ece00fc04b82191f02020c60d8c2d181e30a46248c471cbe03a41b586b918710b36425819318562254166820a983734bc60e83e31a590b362a2858b0d3619942c8846d184a0d7c1b184d322b614e41664861806a025a166c43b08da128c060817924820d0416684fa909715142c58093113219942c88c2b08da0c6c612869f10960d8c21d84a3018205dc78945178d4a)))) (q (q (q (ReplayFast.packedGroup 6 0x1ca439387190e7a09e47c28edc824f049c01081ab040a04d477f41ab8406320c8ac8c7b06ea3234044836d1912323c2248d0b08aa32442c183e5091621043614127a516049c0cdc5e118fd049e9458c7b024e323c0e785db192a094c94585c708ee0f342708c770336321c88f90b9190206ac63c41cf824e323c23b83cd18ee138494585c7016602dc22d8c950336321c1348f531f95066e16391611101049e23b83cd024e454c64a4127833631da059cf4718fe049c6478a99260a303463d80b3192605e40bb8c77190e31e48438251058e0214778847f1efd02ce63b8127191e116454c83d722be322c7a38c7f019e073c0ba8c8704a20b1c05985c707a6419c2708c8d01123bd20e7d305181a3d1c63f92fb048a320c0ff8f4718fe2a641eb9305181a4bec1228c8303ea31f40c48c79024e323c63d857f08b2457c64580cf058a3f5437e86ff1d8a1d6c0e785c707a6419c2708c8d0a42157297dcc79024e323c22c92faa60b2a640938c8f25ff0fac6484a99824e323c54c845919264bfc9898c0ca5ff32447a38c7f024e323c54c8459192605e46438c77058e31ec0bb90870b063dfe7bf891e9533049c6478c7b1532321c0ba817918ee421c649857f1922139409486ff0f1a1e943e986ad0a352a6654c80b318ed43f601080809eff0d241a381ff190502ce7a38c7f016609447bf40b39e8e31fc04280b318f205d40bb8c77190e324c97c81d29533171c8af8c8b25fe30341fe915f1916049c6478f4718fe033c1e783d320ce0db41bb84e1191a1124044909918ee43f4643817502f231e429d8c930a422a6297fd3051e8e31fc12881c9190e3b4497f53058b8e457c64580cf260a4c3e8008c88a60b00ec988516b87b23f828afcc77192231ec0938c8f0b06457c37f86f90f1a1c5c7c390f4a2bf3d1c63f9111262a4c3a0ffc1ff19091bee163915e824f45ac6068f4718fe080c641824522d630342028f4718fe049c6499321260a02140068c7902ea31dc6439317058e1bea093cc7702ee31e40bc8c871e8e31fc16381270df71bec98e532188c64c84645531d990e3d1c63f916b181a07f48af8c7ca60b3d1c63f80610dca3a1c63b916b181a07f463e8f4718fe018498b908702ea321c39d9304a62f45ac6068f4718fe3b1c1629304a2d73d1c63f8061263a321c0ba817918ee31e48438c93010a45ac9928c8b26424c5c7438fd51e963214270820122ae320c644824500763baa98bd31d190e05e46498c7702ea421c8b5932519164c8463c80851e8e31fc03086cd1dce31f498b86e4a643119c22f8c952642323298bcf4718fe091498b5325a63a321c0ba8c79010a05e46498c77210e3d1c63f846309d644fc8918e8719061b34773931aa2d70f5c1ff83f91912322c01d916b227d4c7698e8c76a6470fe4990c37522a54c7e1008c84a63b3d1c98ccc7f058e0944895900526314c6e0fb8c7ca63331f498bc1f719053b467688f3ca6233d1c63f80611dd6021463c817526214c4e7a38c7f02f231dc883d107190d4c466378c86a61f0b1c6434f47a2e24c347a3930b869a31ea7a3cf470e7a1b2c9884f47a61e4c2c64581e518fa17847288c8104863d1a985c1f126261bd498a8c8703ca30349858c7ca62b05d40bc8c77210e44fc64953138d8e4c4698891909dc3090c10d8ee0a62307947738c7ca61f079463e917103e2303401c82bf1e721b1c37a92ff190e4c2c986c1ef19094bfe0ba92ff18ed4c2e1a28247188a086410d8e5f19014c260f28c7ca60f00e463e5305840a3212981c1ef18fd4c062a284dc877f13ac1df52ff9ed631e297ec1e719094bee85c92f989ca3242738c24f192a090c64185dd1ce14bde0f08c7ca36f07c40f581e50bba30346418c7d25e2322c8db82670c6d4bc601c85dd08fa11e48008c8907ce01bc3638f170eba420c640860b191a342c941c45524470da4208517183d6320a39dc2c3031209440e587290e4e3a1c783800d1d8d07a60f4836083db07b464241ad8e7606b27e5cfcb025943a664a863b08b6171c12084e118ee017c0e98c7f04be320485f87bd0c5d074e02f82c7212a3c1c09787270026074a84ac00d001e43a279bcc9501a2030422d846508ce323c6458c9307920f142d190950ac6129a76ec63b191e10142534ea78316092c0e64e7181b6303401c80df191e03047388c7f1dba115422b8ea7191a322c0ef8fe3057e138479c8ed102593b7606d8c0d01be323c7388c7f0072021c06180c116ce3cdc6458edd03be0afc79c8eed0d8e093437a8c87025a0b4416984e124453cde06d8c0d010e017406f8c8f07c2425c275901519261b1c36587792542093c6438fd319293b7606d8c0d01be323c63d802f00ba030c1e783d507ae138464890150b061b1c36686cb0dea1c64950812d0306321c15f8343067d3a9e5b3845508ae11646468c8b192606647f14e71810e092c8028eed1a6a441c15f845908b632146438c93192a1f9e1ab8f4e8edf090c10d8f3718890cde22c8e7083f3116c64741ab80d214b40bc8b6703563234740852f09e6054c3068ea6835706ac2968b671922017c22a80890dca1c6404785831dba060c0aa8343215a0cdc00e802d0b464a0a0d5c05f20ce4a2c646802d192242b40aa8edc8337138412980dd0356322c235819b03fa081463e91711909066e03287250e52) (ReplayFast.packedGroup 6 0x3dc63c801108a61194231845d08ae32546498c8d191e14bc20f9151114e1264133825d04d231fc6418c8703560512008c011192a07cc0cd8c77050204f2008c1271916004463f85cd03360a0400b40118022324c07a825f1902021c1408c7700be1ba43be812f01a2038c0598f6d0ed504be07b8c79024e322c28f852f0f9e323207ac0f718f203d40798c770502038c0158b67033604bc64a85e503e63e9c0ef412f825e07c460681270c12322a0cdc127191644c463b412f8022324c0938c8b18ee008c01280b3191e11b406980dd181a44c40088c9301ee31e40938c8b18ee0a04071876b0dc602241ee8c8d191214bc733401181ee31e40cd8011057e3c7c640808703b500460fc8c7f0336099463b8127191613ac07b8c7901ea03cc14080e300562d9c7d986ff0ee204bc04380890022320464683c10b8e077c30682d30cbd066e6438a49024e322c0718c7703363ecc37f87710df207e463f84eb01ee31e4079805f050200ac09792a1002232041e0825f0b8e07cc0ef8c9520ae1a844274a4983f24c0a0cdc1f9033631fa0fccc77024e322c2758281002e173464a81db03e7021c0448c8103db182c64641db98ee0a040938c8b09d604f6071876a802f40f400b83c081ef04f40ed8c9501ee31fc63b8085024e322c14080e300460094059825d03da034c96680df181a323c69a8457190a4a247788c93057e0b1c3f38c8683db076c64a8c77010a049c645805f0502114c23a847b08de1ba46468c93191e1dc41b584eb14920eea09ecc7701ee31fc0f682c7190e0afc09e81f883db320c09e80f718fe049c6458c7703e6321c0f68ebd1e7630320f9c13d01ee31fc0f68127191631dc01180250166114c22b80d3191e03740a2d12b181904f60ed8c9501ee31fc09e92a518ee049c645828101c602cc068826904c6321c64082c7061e3e140f6814508c6147c6498ea50aed076e0938c8b08ca03dc63f8c77010a017c14086e71d8a076c6418f6320be30340038eea83b731dc07b8c7f03b60b14642812719161194140808500be1b9c76285cd03e6424463e41db824e322c2328281010a03dc63f85cd0fb103de09e8a9901ee31dc0ed8265190e04ac0f641db810a31dc140813d153203dc0938c8b01c600ac0ef82bf03b503de0938c8b0046009401580b308a611942318c951926099c0ef80d3052e03dc26084bd24812a6663b8085024e322c02f82810bba32540f8846503ca30343bc8c7d04c31b1c77341ed824e322c63b808501c60a040edd131025d066e63b812b85864c32093c1db03360a0409381db0b8e31dc09582c7190e07b409582bf03f302cc1a041ed84c2447c6404127953230340958c77024e321c16382c303da31fa093ca99181a114c0ed802d00460094059812701a642241348f37192a39940fc412780fa03740938c8f08b2324a54cced108a6076c2e38c770502038c0168f3d07ae0f342708a9902513b4663b80e30d8e1bd409484e11da249dc6474ed1805a114c0718c770d8e1bd409484e107f20f322f3cc87211232020edc02d03b60f542f38c0d079e0f5c2708c7701c6220676881288bcf00b47bd81db98ee0a04071845308e23234044876b18ee11dc97c8c92825731dc14080e30256114c23b84711926323404492f9025d04ae63b8281005a02cc44083cd079e13842e385e7191e04ac6068f4703b63f2c63f412b805a22041e785c7079a0a040958a999d0e4ae40cd45e79102179c6498127181a00b444083cd192204ac74383eb0d9a3cf22f3c02d11020f3c2e383cd097a138463b828101c62d9c22c812f010a425463c8c7f01e6179a440c3d721723a1c36688811e7a3032440d0b90dfe1e341eb83fb07ee31ec6478c891922160c4408a9922f504ae63b80e309c204aa85ccc7701c63b1a7c2c7050e4e06347bfc2c703953dee1fe83ce9ec71734873921680e301c496f85c700764c3a7aac20d109517be353855e8bcf179c2f7865e8c1307ac52545eb9ea63baa140c2410bd6325401582810c1217740ef4609852e0afc2f58c9505022d9c0f58c830486091c6408c870c120b4c32f8c7701ea31e48c88e851ea700e49844ec180723b047634f478046009406e8f7a8bd70a0412491708bcb17942f5428198fe091464180b3004a09047a38251190e008c069824b190200ac254828120893d1e0118c7f1e8e323c1288c8704a6325412080e3016611ec6498341067a0afc63d83430afe247c63b4f4784a63254059846f1ec53c6e22d846508c2323c6458c8d01221f2277fc0e3000a421c961806c867f32148108ec7190e0afc19f4ef580be1b1c006877904a2091c8b88c7e9dbb00e497b4ed988b609547834c6180c232040438ee895331d6c3b88c891532322c96b8c7695330f5c2c18a99192611643e9848b0c76108464a8e6d0bb6147c7f184e10ab92a66644858307fa2a646068c95007618ec8764a9987ae160c23e847900d209ac1fe85db200230340708c89257a1b3436887190f1a22040488fe918c2060a440c47d191a342c22a848a9083097478d46fd868631ec76c8f1288ff093c10741cf839e07fe0f58c7e839f080c60685c70b9a32547e98c8704a231dc69a931e835745ec0fe8c7d01ba11b40938c8b18f645640f8820518fe32141a681ab192a3d5464384a7257e15e46b68728835731ec1a6818920be)) (q (ReplayFast.packedGroup 6 0x30340308c9504923d4c96f41ff83fe322c065826b0356303452591b7192907fe06581ab181a17840f2813d18fa324c01c845903fe325431d82ca83ff032c0d58c0d03ca4bc463e40eb80760f9c73e40cb83fe323c64180cb00d203ac05981f703d631f463f82390d8e3b7c75390911902325423c8f58847306ac606803925fe01ba0ffcc8303d607fc63f42278bf2427a0ffc0cb08d6018464a80b300d23d64640824f01d606340d58c0d03ee073463e81cf9dbe0982065c1ff039e032c64581ab181a089c646825919120f7464580cb039e089c646825919120d9c0308239192909661ff8d66844f322c0e78061192a0dac1138239a58a4c6a113c1ab1465073e64580eb191e073c64681ab181a3d343b886d107c23cf20e7cc8f019602cc048825918fe322c07581cf192a089c3058c80844f115c0d58c0d07c2482a0e7c253039d032e64580eb0195073e0d591191819032e06880cb019206ac60680b303ee07ac63e8c7f0072073c64a90910e5a3b7c3b886c703b6323c7bc84691926323489790ba83b70f8403741cf8356303401c806108f6323c649912f211d03ae0d58c0d03d631fc10081f7190a31f401c80eb03b6322c2e681cf192a01848868c8f07c201bc3638edf257e321c2e68c9504ba02cc5b3861d1f4a1a7c1138c8083b703ac10085c703b6323c1fc91810ae2202c833844f219244b20edc1ab181a07dc63e803903d631fc0ed845308e211e46468c9504a64bfc04481ab25be30320edc069035630340fb8c7d007207ac63f8201190a171c05990011eb2322464083e700de1b1c76f83c081d707dc63e820103d631fc2e380b30d3a0af4075827d04fe08e464781cf19160a04034900103b6034c64486010122342c224880f108e06a440a42818356303402e845308ee11c423c8c93191a325404482530df9073e0f58c7f04fa08e46478343035630340fb8c7d00720f840e7806f19261b3438c8f1318f503ae0d58c0d03ee31f401c8201190a07ac63f82c901a2114c11c8c8f050a08641408c8b0b9a173c2e583e1039e32540378c9308ea1b1c3648c8d0ece1d7438f808906d64b4c85a92c109d213ac14e864b01d614842094281991e114c0d58c0d08ee11e46498c95192200e431c828085970a0464842c98592323c34e8699035630340fb8c7d007207ac63f85c701660b2c645806920023d646448c81047a0f9c125910d00de325422d8c6085970b24647869d0d3206ac60681f718fa00e40f58c7f0b9a0f840e78c9500de324c88686c7047a1d9c30591b4859307ac63f8061192a066c2e683f919150a061f5857b2045076e03481db01a508e62e380b300c232542e68c8b08d61f241fc81db80520f3a0d5cc7b18ee017c0d58c8f040607c40fe8205190631fc63e8c8522b20d341628dff0e521c9c7628e870e321cf4763921104f2003424086e6835745ec0308c95080a31dc06e81ab1926119c0fe8c7d00be0194059915903e2081463f8c85058a37fc39d8727190e3a4c783419988ae0f6411c413d99220fac23b805d16ce04f41ea84e1033231dc79e86c70d961bd40ed81df057e04b20edc26504be099c6438c81192a021c76c413d86da322401d8375191a32441f58477027a01ba0c7cc81057e320c00880b30502321c1a482cb03b60b3c1648c77031e3bfc86341db99060a04643834900d600440598c8506c204c445f830f18f2052c0aa817d0e361d040ed42cb990e32040468c79061e1fd4721882a85030b2c14045859906075c0ec8c85069a0a046438247042e08646229308850332141a682bf00d6004416982d118ee04c477e874103b61fbc0c786c70d9a1bd438c8f6b02fa451463c41db9dc24c220a2c6cb1e7904f6363875d08aa400464490992445049e1f183e9191615c464440f78b3a1712030c0f72606051464180f718f602cc0308245040a07ec6068c7d031232448028ee7057e1b1c3668edf0e32073409e81270b8e321c7e9876f1926320485b81ec827b09a46438127869216140c140f7990a0514641846f18f60d340938c7f01ee076a093c127080a32140a28c83181a04f463b4127828a049a09ec2c51e75049e2378c85024e03dc63f8c8318f60d34648813d19020a041e0d2db18ed04f609380dd192211bc60680f718fe320c06086370b8e176c64583e30d7611740f640f7818203da093cc85190611bc0598c9107821794069808f190204f409345e5992201940348c0d026e322c1f187f8827b321464883c108de04f49858281848a0a021e0c24104d2098c1338c87190231fc16083451d7e0a063938edf0e7a1b1c139821b18fa07f46068f3d07d20f8c6448c8b03f30db451341db8166019c96a9284828b11bc06f81450b8e080c2ee85db181a31fc64585fb094608046428c9107c6076c644842d191a11741b583bd0ee21b4403781f383ee4c1a0edd16f18ed066e2518547094d05162378e6e827b4b8c780412f8692060a07ac0df1081005e60680b701ea019c00b8c7f190634d4642812f190e1f9c15f872a825f019c98c40f5804602cc07a825d1ef1008e0088027003600a40488c8d08ba322c2ed83f91b8d005e00b80b300ce008c63f40f5981a320c00b845301ea049e63f80f78bba18da07ac0170166008e79d912b057e0d04643401784ce09a463f912b190d00460598025004600b463b81271916) (ReplayFast.packedGroup 6 0x126473b41e38aa62c5a0f0cb1b160a2c820e9c1772449070633190f2835722841f38c68832f0c6c0a5418f8b461674302418d8c46128a0a2c24b223d04f62588cb2825718842e241278c36183a065c0e91e6902e60bc8574816710647f940af8382045c15d40678c46296a030c65b0ca60b5a011c0ed25c1005e18d835e802318dc23a8614801f10cc057400d8c3640ba003cc77000e003463f8017001e321c12382c325fa320a007c00d18fe31dc0d58c0d000e008c00880b300c2078463e80391ce23ce464086c7032e1bd400781e70506421c19f40618356001c0308022802f06ac0038023002e018664180e10492018200bc00d18fe001c63b8023002e320473892f6802f005c643800d18fe31dc0d58c0d004600440598197001e31e476e8e84802f003463f8c770356303400380b71dba3ce43638ef52201003e85684a902a6150c4ce400d800e008c0608011016609141288c83190e003463c90ad02a6150c0b983550679003663b800d190a0b140038245190606ac60681f31d09003600382450402320a003c007035602e401180e1001a323463d8017191631dc606806718fe003c36386f51dbe0fe4740906709c2171c9638f4a801b31dc0d5846108be0032007cc7b00ce31fc63b81ab181a02e401180e1000e005c6458f39001e0fe40028c890ae2455c2e384e125723a1c7a54067a61206ac60680b91906019c01180c101663b9c3678741019632046f7876f190d032e0338007002e322c2f08e508173019c0038c77004603040d58c0d0166037c78d8c8f192a116405c8c9318fe34d464287e7220d019e00382bf00ce31fc63b81ab0e563032033c2bf002e322c63b81ab181a019c63e80b9191e3b9c36386f5025a138479940b9802e322c0d58c0d08b2116c6498c950bda04f2033c1e103c631ec0d58c0d0b0a063a00bcc770356115c2328463191e003664a80171925001e006800718fe019c0d58c0d00ba17aa033c023002202cc0438089010a32046468c79032e42b425481530a522672003c067190602e41a180070d9a1b3c38c874118f61b7c13c40078356303479c8003000d02e600680b9000f019c6418c770046030c0d58c0d00ba1de47838eeb22461b1c393800709c23cf40e683d70772171c1e98c8a817331dc0d58c0d010e02146408c7922821caa033c00d18ee06ac6068d350e56321415f835700ce021c042912880cf008c06f8c8f0356303402e877900cd003663b81ab181a321c98c81ab181a3d4c0d58c0d00ba0034775400f8356303401d80ca801b321c63b8003001a003c05c8c7d01961b1c37a8edf1efe31fc0f190211909032e0d58f39181902e664381ab181a02e46378c7e8173321c0d58c0d001a31dc0958ec080e315fc2b040678d8e3edc648402380e2323c01181ed191601a4065806718fe09140d58c0d016602e46408127191200ec1f392bd25be1b1c044800f1dbe32340e58471211207fc6434127817232040478071191e008c0f68c8b00d2032c0338c7f048a06ac606805d01660db40938f0701123234238908901a6321c13181450b8e43a440d83d71d0105160f68c8b011232342389000824f02e4640808f00e2323c0f68c8b00d2032c0598127028a0f3c84480d3079a321c13190e8828b049c0388c8f004607b464580cb00ce31fc23c8471192a323431d8089028a0f442e382390fb6321a0a2c1ab181a0174065806718fe09140f68c8b08e2323423b8c93216e1ce40388c8f08f2325431d8279068602e464080b309c205148228c86828b032c0338c7f048a06ac606805d004607b46458471191a0224374875b08ee324c0388c8f08f2325435090b1192102e60388c8f004607b464580cb00ce31fc12281ab181a01740598087031a447c85f8f070b8e1ccc3de86cb257a32241b681271afa0f3c64a80d10c7602e4108863106860ca47698c86824f06ac60683d7028901c60e98c8d011207b4645846b004601a4065806718fe09140598071223e08e42f340718196019c63f824503a6323404481ab181a008c0f68c8b08d601c42e38127192108e601180cb00ce31fc12281ff0fb1074e0f68c8b04d607b464585c707f208e464381ed19163a0401180cb00ce31fc12284e103a631da11cc1ed191611ac03481ab181a019c63f80b3211232041fc90670b8e09647808c891dbe00ec363806f07d23242011c1ed191608e4647802304c232542308c8d04d70fe483342398472324c065806718fe09140d58c0d18de321c0f68c8b00d2116c22a8c95191a02447f44261816607b46458069004632542308c8d1dee114c065806718fe09140d58c0d18de321c8448f3704bf0fe474040238472324c065806718fe09140d58c0d18de321c0f68c8b00d2008c7f442398196019c63f8245035630346378c8703da322c03480b308b2119c22f8c8f192a32341348ef683db07b4647823900c3018464a423983563034065806718fe09147aa41ed8196019c63f82450356303488d83e108ae325412f8c81047202240f6425f80ce31fc0438457035630341f080cb048a08e602e8f3e841b1b1c79e41ff858e31da033c06704ca321c12f80cb04d607bc0f28c85068a1cba033c067016607fc6478ef7191a08e41068c8a847307fc6478067016611ac06980290bc20fe4805420d83563034106845d011207fc64780cb0356))) (q (q (ReplayFast.packedGroup 6 0x1c4451b813f1d5e160455948b18d66262419083191162432416f892b146e04fc46492af0afa48d43a148b1898622a40db8a0306420c7418c8a39125a22c4466813f14d62acc3d4874714d20b7c4574989836e0c7418c91a7063a06dc8d442f9952e0be433f84b1200e26245428c97151d2a5e2589053200e262454281f3151f0fd49454a858cfe29ee25884f894d749d454b4a41863217e451ec1b72391285669a918f166526768298aee932f1ad44a348bf8962135c61c8841185122be03f813891530c640db8a848e47449c77c872290830db494546498962414c61c8cd906da135a189c9db147906de190831d063206dc18986490d62210223ac475083d210607c87fb230a1aac58180fb12a9192632481b7133a0c9c146831314060c8418e884124aa0b8415187430ea622a468848418d6206da324c1b710820c4c35586b114590c4e42081b714060c8418e869d132e22bc4f386490626162a324c0f90ff637b2189c551132a0a244918a15027e432416f8f250c921d0c3a9834b062522be4cb90c905be06dc5018321063a267418688af064e290479287430ea6344435a88be948303e43fd8fb8947715ac8234841908206dc4cb86b5123526760db89970d6a293a4cbc6ab036d175e0168021024106de0db86970d3a0c6418e83211406175c84f492fa516442a2ebc70d0ff6309c258867f13120fd41b684f9251617cc2eb8847153249cc08c82f9053216448608e671fe506de0db8d78919304fc9578e9f1339220e31a902e836f280c190831d063215440db8a771192220c467892f0d4e28da497c4ad027e148c3d48747125e1a94466492fa1920b7c95786a7134106de0db884185f20c6484f41b794061544190831d0632210486581b6912f04fc256922f1e491eb609f84ad112d06de19083190f5a46c48c681b723a51eb618c8f428eb3376c38b41b7895a04fc29187ad0eb23c740db484193f224bc51d89a514f629ac42084ad027e148c3d487470ffe0b7c8648868912f2a3c68840c7818e49f444b4925932e249407d8a409bdb265449180fb141527de02c85c31ec922a635588a8836f1a944fb41af835e06dc018418584e606140c14ddb8df230ba64ace9720c5225e3438ee3112d211e2588c950bae211a386c4b120dd1c2e91f8a7a8c93057c386870b0e8e1e9c32482a29b8f12c4735906e9af31a742c54d6791e2224c07d88ac94070c64501909e94d329a479289a29407280c33f84b90ac613e2501c319150113de25c84f70a6526ce16f90c8931319fc27d4251931226cc53082e114050936128824d1b5513de25c84f693e3437c15249df93be27c269ac3291d211c7e38f85389a1719ac33d8a2c99cf2c1c5914cd9820a04440184cb5860e3ac22e7c03b0b9d0efe23183be84b311a412c4c958cca339a623c087188d324e29e89989923117487c4c8f88464a0a164c64f0591213e06f884e8497151c1254c8d88ae45aa057c31d015d322e06f910c9913138c8704c8782ae4b42642c53f2085309e2588c2694a703645294c838a8a137a640c065256d31fe0728efa98fb0a5c16d4ab98a9241b255bcaad1572155c55b4c7b9d02455c2264c798c1e185423c917298ef0fcc21f41d38a5e074a637c0551d5931a608c811d00ae41aa633c45f084615fc8aa92431ebd31862a3859090c308744304c5f80be1b9a62ec2031bc130362348d6696cf05d48444b1b86aa1a7a450c65522d906ae0d588a107c60f7c1ed8c5e835706ac58d83e907ca319a58dce2b07d631720d5c1ab1c590b26329865b05912b469158e4e953b0c6c3b54a998a8a1f62549ca272355296e2a4831b20f2434a525c1dd23a9292633e9068946705d40a74a2799b21e520d5c1ab1c75271e310831904fe478a4cec0fb02bd26362448e4a91db16cc65a87f8917f2c8409f895291532c8c09f8954911f223c4d089d505ca2642447c88f13ea0b9c514488f85c20b8c5494869a53e4a8a427c46f094d211e34184fa908329ac07d892e90571854307881b84c618da40ac54b09ad203e2cd92008ff30a2415247f5840e1fbe13281de8fcf0c5c17f87db856a134632b8690855f198432a84d1055e1a423ecc4b120a6135c02b83ab0f9f0db427d40f78c3203da3e4c4b920911e86020838b25e602623b8c1a90f821d1490785b28e7306a43e087451bb616ca17cc2f921911cce1788362867b1ce419e8733063605e4134834105de1daa3b7ca9d154e0e0c568476b85060d8a39dc68b23951ce643485f91fa51cce13492928e5f43c484f472d88ae425a19ec17904d23fa4046833d113232c42a18f188c97165433c864a8e570a24930406980d2487238fc14b02a205dc299471b88c2488a37ed00f07991b8e00f802b02351aee158908c8c63223c47680fb1151183628a87a10e2e05fa304c4630afa138c1dd8d790a2917b673685e7080d17ae193832f14b9179e234841e8bcb0fe421f45cf87d2172e78a92ce8b0b3eec7668fac8aeb039c37744e987ba0f52224c171009e05ba1eacded25a50f0607891c283d307a48ea433f85ea0764187c33305a90b5e2b4858f08d613f2167c0ed02990b2e02780aa8593403c1e84281931a0a0214ecb0716650a064f789c684d7159c6c342618c3643fa125c64d220508e6017821704c6453a0ffc3a1229107ce0168021023107b634d835a83cf) (ReplayFast.packedGroup 6 0x41475e4ee1851227c276ec53d0e3d339695780fb19ca1d2a56bc38115ad2a1e3558a869db3475c4e54ed3a4e6046a768c4bd1d593b3625b8ebc9d8f1a2c8e84e9d8a923a72760d19b25ce427a452c8a511dd3af60df81b3006137ee6ed8dfa9d630d8c1ae858b1bee16422d2c3930b4937ee66c91649b0311ec2c44a3b896228ea29fd0070a7e3ac427c4d4d8cc616746fd4cd391ea334c6398d4d222e3602758c17924313abe178893f866a0b5249dc93f12753ab634392a69d4f14f434f4ea1803a02b274fc31b0a86051c224c449015a226274dc19f0c253a4e259853f0e3e03b429c4e899bb6197a742c0bf230d39f602484dc9cf7013c11f4e71813608f2707c1171c1d137e1b688208743152c1d084d909ae0e4466c43a18a9612d46ed8cd90742137a60ecc1d09b1395e47e850511e538ae6f6859082a303b40a84a6b94d63c92707c1090061380629e85910b16159c6f64d798d5a3cc26b7c9cd05ce2a2a523c33501a527c625580fb13e2132a2d2ce4f148d12ee25d85a49a2303b408d4cc7860e18d255dc3071c55057e3fd870d01f2057a0b0c4ad24623c920afc15f02820582557c0fb2239155655b85550ab22aba454c8a909f9296e19080a70a9e05c2517c6a9157527a613f8d6f2389276e85092488c6b32c452d90728bd718cc31a80d286270c4c4f483130bd628ba189c313064e276c4fe4cc59af240ba55cc30706c129ae09f922e9147344430b485190a2228c21284231989228e7008429198d21466648e0f084e380a296c52d10a122160a9889882df153455c9041021a29ac2c8858b00a610f4296816e8dc7228c44242bb8dc60aea53eca7d23f129561418e5680cb019452a499780ca265a25fc065097d291e0328a468c9301943244c6f80ca31ba0d7c065035d33660328cd8818f01940634c7980ca31e25b3c06516cd296e0328a5a878301941e045a580ca1692735c0651ded03d603280f48b3f01942cf4e5780ca3dd260cc0651831394e03292ee99830194660429380ca0a4a453c065114d393e032927c9c9701948444e2b80ca419270bc0651fd137de0328fea81a701940694ded80ca395a018c0650061376e0328e52914703ec4514dc1870e2342672c79719c935e674085f09a6b406429b4a7d8d5a29f2698c6231f6934ae3a6864a995b04fc04a8160955b14845564ac3874a32b426e48258162209402880f6916f2aa445b8ac29a53019425f92e50061349632f8d1180ca3e52655c0652475328e30f8e76992f0e4440a4c4d86ce0e2a599c36725892c7618b835c95df186c2a390509567382c6dc85cd1c2d2a4e18d83628ffb1874308406580ca1ff241ac3850b2a2a4a032c83500ca349a54cc65d22c92a5e76f9016900303a44004a8f88ae0eea400c51f02851ff63fe86a7100105be0b790bd02d52a1619080a70c4608fa541c65d056d21be25586790b2a0e146cd4835906a1aac41a86b510dd29fe2ca83b90b6241d4626483b9b8234ea160cdc11a760b04692483590761a9c41a4a7d8d5e2aea53cc31706c529d608990710cba459432b9069239529ce0f28ea094e3183c30a8263111129ae2a684de93371a948fe415b82b6266a534d0270d8a151c7c1415b82b605740ab8ca294cf1a5c1b146a18d42389a532c095000d298e3528aca94af20fc41c4a559ca61372523d0d5195529065208347069234a2520cd31069a34aa260c6a50d5a2b8225fc4c1097e00c251ece170c76378251cc6ab162d28de22d863b0921247e074891e944f0c641b14a158b3a280e441882a93df459c83185c49367110c81b412b8b3a04aa4d6cb25161e155c59d499d8c3a16ac10a8610932f023c8ba4989810a1de24b1c0391f1924be2728c2e925b05d480f492b817e033c25349298aaa154c55a49278cca3e8a47fc92f1cf523a6288850f12c5233635389209123224407d88aa91932554353895091832c543538b189163180c84f48a9a0ce1a0c27c484d89ce4b4a3d5ce89185d1e4e01b8f388ee70c740da82bc8eab021c1218f068e23037c25346b791aa23722c0cc911ec24b4a2b0c44d229a111a267c5031d361dcc1f6412b837204aa1a5c59510990be603c8206836f32cc32c904c81370c840db88a9099e026c90281b71152280c04d84cf1312290418c869d05f2291c58e813f069627bc8618aef135a03ec2b087550eae1e4c38787ab099a37dc81f837f084e024c204902515a9158609f8d3516650d2e34e8561069603e44ce434b963a04fc79287430e961d4c3878e9106963aba2b0cb1d027e03ec95787430e961d4c3878a1485f31adc267409b899e1adc50181b706420c7452084cf1312086404d90cb11fd026e34b869d05f2026c86588c08137265c04d90cb11d1026e09f84e1095a03ec4d992af0e861d2c3d387530e1e1e5c81f85231a6a37dc266845f084e010404d85610f5e1b4a267c989148222a40db8a0306420c7418c869d0d2e133c5388929150629fc17c8a65095a03ec2c085ff14f916062ca860314ae0e1451384cc899f280c18c832113122904454831d0d3a1a5c2c08a79124e29d417c8a630e2229cc267860314a9133e2ca80fb0a1a0e1451384ce8e2316045018319115217fc53c4581863228f435986970d3a0c6418e83211482160417c8a668b03262419083190d6622c449586b301f61f7c3c787990f4e)) (q (ReplayFast.packedGroup 6 0xcb44ee422780ee089a15bc113056d0af60dd90b2856b0c9c189410f857a0ad4087865d0cae196c54c42638c363fcc131860e95a70e041c28ad895370e0c1c28ad2831f39340c74a998cce208430d8a709507126430d8e7694f301dc45847e595da36946688dc51bd23cb43f24a5f81ba4ad251fc6b50d562b324ffc07724cd0c9e4ef866d14f216542d8834b070a28fc4ff832714bd29e63e2879723de465215bca99056d278e03b909e914738a425180d1042e228a480c3cf1afa419c0688e9a9177316c1ee8e2491270a148ff482980ee2a0217dc3d3252230fa03bc00d05f622bc03b4317842e3d4a03bc2fb00ee0c5c75b82bc8d6f107476e42ed88ee163a148c4710c2d01de17d8a7903ee2c7418b800d05f6199c74a82ed0cba195c32d8291018a278c4148ed300ee1adc18b82ed001a0bec2fd8a828d6f00343338e95163a197414882fb062e0bb406289e31052180c13e8a9b06ba0c94700851711261adc48088bb11e21eb44624a9b9d2a195c32e831705f61dac00684fb0786034c54d8a4290531dac549827f21a62a4c2a48e9d20f605d40bc8171105211042c6440783fa101a20bc4171fe5286650c8534960f0e1c57f45538d52245a14ecb07053a339c2a98b18963b003456bc60323952a6e32b83f91df9203656b8af285ff00b4768400d862e0bec1b181f705f629e458e827d1536003417d880d05fe15ac9754b1d85f62c7254fcd371bf20b1c6db4a9b85f6472c864800c9507203410382910fde0d8253acc41188527ce2c8858b11c7037c6b048d5921a0e14477406991aa01a41ee83e71c45235670e8c5507c2386a25dc5a3097523462118a9a8977330c25d8030903f419c6be904a890b35944154483805a0eb21a0c1351bf90bfe1758340801b0bfc00642ad9a92350c610400d801a0bec0e6c6352395063e5658a9f090e2af2075ce371c8a03ac723400d85f6003208bd091039a09146f8410991b6234424388d680d3315c1ec8c58801b003453a831700d21dac08b4069801a0c5c333810919560bfc79982eb101a0af440f865700d2135477a83630c0a063c0f585f10c6630942c891ca851f177410341958906241c24288e28213003417f819505d6203407b881f0cba276c302810920de135c24f869903563a042ed902e832b0bfc00683170cce06f40dd81b1051e181440f88d513e600b4541810920de0ab424f81951b9530fe7408dd0987b3c6c51446b791f624042ac891c851f18140f2828e87230e4435b48e5902a335c6ed48d58526383a241c483091223921c8c8d507212a0e54184da95df152c2274ab78a8a3a32006c00d05f63cfa427c27f06c52086048841706011f9e3538ae685fb30fc1ed8c3c857718748e2400d862e003417d8362801b0bec17e831704fe07dc17582bb1e2a203415e80f70cae196c94a8fe70042208400687e70c09003640f827d050617e44ed81ab03d6003455b8aef1c51208674088210c2d003624f892b109e39ac00648a3894611bc73580c91145374685486169b9706ac53e4c419ba231041f48dca9ba30fac1f28c3c9b9b373c6e683d91ba13d4e008861098d7318c8a38c6a84c7098c10b4f4780ae0eb2621cc431b9a0f9c6e8421f9b2a32f410f8daa9e873d0c6214f4184f23d0479c4f439b9a0f746e74f3f862e35aa17ec2fd02713cee7bb858a9e6f11ac3884ab781ea3ef42f8428f851e47c2494c31723e906562ef900f032a1bf22aac555156e24a455f4aa18d662afa3fac6a715410d6e3fa835a9957015c02c82bc933f11b42c549098d4e2b8a08bd0a30102045c15e43919212141c47d41098a960c5c4f9881509b20e44084899f19553cd60c489d11a5d3cce18b8eb69e631acc58641e38d66286a0f0c1e303c12c2658486a9162d383e70782b69e371a9c5164e598d0a3962702cf1b1c093c7e35389fc96631a9c4884b0589062b7a0f0cb09166215640f041e3960a078c0f04f1d8d4e2afa787c0d11e1d3c6e62883dd1c153c661c2922123550bfe17f83171d6e1f9a78acf150579133e2428381099d3b0e054849b0b2108f6047808b0479394e04d8c349a17086c6224caf8a8a32ba660ce5311b531fe3538a5c80cf43ec660806691232244477437787a20ddc26b499f8cba267a337c66f1a15306629e905c80e31164038499b9336479a521c56b0b1d27461228a4292ef115486b496b861a04d24b0c05f251d24ee01b8c7e89d300ec27441e985de07a2425c253109524e622b8ec285cb0b944e845138a2625da474cf671831144e4b088e90a2625aa284c93b0a1e142449c4f1580ae3f9a470c385070623823b9c7732562045c32e8c970525278e4f1906e9caf1a9472b4a3f870a0e0c51f4f138106445277fc8a70b193a7e352891a9ca714444774a0d8d4a14165068ab50a0a2aaa506c50b0a222baa4cfc2911c1e07fc149430186020a4c4cf49f385f60c5c32e84b7096a32aa4f1c39d071e383c6ed91649133152481680ed1131278605f8e9e933f394c0158caa846308c483e44f58972158c27a498f863209fc8fa487f850e278a336c9e110fd0b9e3368a0c85cb0b9c17182e5133d0b9e4f982e7131d3bf632e84fa85770a4415d4efb8c8a16da506c66f0ce2283277cc5631821005e06080169def3a4c82d40178682005a77ac3950522383a778c56b18213bae66c90529dc7) (ReplayFast.packedGroup 6 0x20820ddccb10a9226640dd48298cca187455b48219e422494153477fa2d24ad22c4c94f139a2bdc2c489110a221dfc56247f5870e16e23f9c24924b1038628891d080f7127403d80e08fcb023404885368fbf1ab444847db933e16423c8c545117d005e00b909c8eff0bc44574733a48a238c83946b9866a0d7235bc7330d3a16442c5846d196a128a0b9c54d022a05ca135cea104d511262a4831b0891197e352868b0cbd19e660888e3256919b634c89f28cbf1ab48cd91d10b12254a320c2ef06c1174660892b51dee3d5a15cc4b10572414a242c7fb09620ae60f98eac84d7152444c888482630bbc09840178e76167407b8619002e198c15c854507362adc2fb82ef090a12cc64982b30b16159c2c888e904d6128a242c6190bee121407b42b9802e0ae413f82ef144d0ae630c86631d3a167407b8f67002e18042fb8aa505de0acc15c83170ba209f40268206835b0b7c31a40178d16472c0d6909d20e6491423685490c0227cc71480170945162607d864123761a3a173c6ad0d1647444ed919b0a220b9a14cc58b06c205e42bb41ada13a0d0c03485ad0d160a6410c8621238a271c2fb827f204e394410383070c02162408e865f0fe61ab44488c1719ea33ec6788039031209140d682788cbf162484e82990c424714813827f0bee271c7288601040e0c1c16f831900d2198c75386ad1122330492d868f0fba1d143c8865f0ffe0a8c8dc8a068cbf26e43ef89c28b13427414c873b0c42198c55b42e78d4a0b9c4a98a2b0fba03ec8d0452b80d2467220dcec70a22276a173c6a50d1e28ac17189d685331cec14c85f70c02186407b909d0cc60b9c74b841b1d4e14f46e98eab1c52065a20dc601053203dc2fb841b05cf3be42c442998d16472c2fb868b0d12180407b859d1ece4274034829905ce14ac64a92630ba20134572452b8cc60e9482d8ef724e6046495a8cb504b10b9e2fb8589192a33b493142998bee1a2c34486010c3203dc2ce80690cc60b9c5528e970cda14f418b82990182034432f84a3142a14ac2c6466d8bee180407b82e708372a9430c859d05710b9e84e85f70d161a2430c80f70b3a198c2c484b314e2106c17382df0cda362c7778e6f06c119b68608d69252a0d82173c5f705ce1a3c3ee877f0d1603dc2c486630d1218642ce84b314e210241bf86a50d5a0ce4260842b12a5162630c84858a8a0e542ce84850cda412c73392ed0b1119b62378d808c271abc3568a1705c62712303c41904c21504415847b019e34d20c2c247069206122e8ce97154a0ea425f86b686270ca418983b90cd9134620c826110560adc2378560882f06244e8905e878f02fc90d43c19caa13e21bcc5a3198908c6028823086a7127c708431f88123f3a18ecb27129a05ec5444303929224f4280894280d301a442989e2860319e417c42fb9b322b3a17cc3b90601043e08788b685730c5c06884848567075c0ec8316855f2c1c56f42ab8d720d4c0034195878213e2084c1950211076e01c81da855315b4669426b81ba081a11cc2f901a5089e23d882a83bf186c493406980d20c0c4f141d5870e47048ef41bd80ae013c54141bb84d6034a0d8d0671f36183a0d0c0d103bd042e4698dc111b101de026808080d329e403b80690207493435380b18d6a2972034c103016201a415481bb037a06c41138077019a0c7434d86670216068484f90c9104207f40cfc19f0ba222ea0d0cfd705f60e9a081c069037a02c4159822710521814872916480d3278c081882913c6089c03480b10bfe0c740d087f5074d06862ff86910ca61a7434d85910b1611b44158e67085a48220cfce1b18aa0f8c70f406993c601a4081c4d1057101a641489e3219217fc11380770162033418e831f0d3a1a6c15581d5104201a43628103089e1f6c2c841038d8a15e483381030b22037423484a30b1610840f8820322b61f940cf83db1aee34ec41d8d91069a247a0cfce1b1c42368c6678d751b7e363c0318f088207419c0488049056e181c0d0808102060de40188239114501a68648821019a01a415783c70c26397c0cf8257040d0f1e20b846f0b5620aa157c0cd2192208403482af08d20f1c3298690878f18441e38e5f0946037c10343c78c22397c1e382069043277c3368327106a0ca2157c6070342105a0eac69b055e41ba0d0c60b002207540d047f5857a3d1a3edc0dd0e4335842c545d187d20f6c62b434d9b22379c1a68df489ef168c44190a50c290bee1d686530471042e480810b0b520bea1e3d297241a0a1406f845080d301a41e983d101a2030c017889286f3476c1bc8e1d07be386a1bcc3db07ca388a085d06712020de41e3882a816302c44ff810b0269105e15b910d1126099c103430581a24762180c5950ba241d42d942bd8b5208e611c8416856f03040618636836b07f40d540b1816206d43ed89e2821f2a6c5698af4816327fc41480b1056e0af44109009021e0c040d885a904c50ad62b184f6816301dc05885ff213d02c603b80b1056a2cec35a8a8a856b1a9c54340b180ee22c411389ff057a02c441482b700ee03341d389e321921f6c34881b103fa07940fb86570ca60c1417d80f9232a0ad43908e1f199e37cc62a8e1b1bca36fc01a83e3069e091463f8f408e431dbc1c283870fe90ad618982b50a060ca652286a70e410c9e6a889ed0652))))) (q (q (q (q (ReplayFast.packedGroup 6 0x151c30f86350b3a35341bd82bd1056168421685908993104c16f90c911c50c3e08c802b061d104e20986010826180c08782df167222bc0878b30882720b41a182df057e2384174874f0ef6239433184130857186474e4413a1e207a42fb82ab099e2b2c4c18b1513aa25445a28b3f15be2bfc526867507720e042818af10512225426487950ab2156c2cb8781082610aa267c6a7159e2c645818ae305f6133a155c61f0a8e16741bd84d105663abc15548e591c243c4471c10f11cd07a62a281e891c323842ff891d0bfe357a470c10f05e62cc459c45eb8d8a17aa187c2b3061e0c5a43fc59d1ea521b6087899a87471a946b742bd857a00c475e83a301ed215e44c81b71d9a32ca42ac6a7128105b62a7816c909f2a9418b45f1929e273407d8af685cf187420e822705cd17ae65b813a8523168c2f580d3052217c2346c13f1d21162652886a71499043e2c4810f0d1a358a41cc319109d09861308632905f477483b48238d4e3cc22a9c5531209202631b8e9b083e00bc2d483168ff71a6c1b146b98ada0a7424f818f0722391a2b0c5eb2471031e03480c70ff6309c0ad811886f7186c0618415092a15820efc8290636077c1bd448586361ae21bdca9321a62a7413e833506f609aa063c635018e121217cc1a905f1201e47e88df11e620d448b4681870a155a319d09f0b131a048d2438387062b441a543019f7e0eac26d415b852e3962087c10f0122022c012801b004e0234034868d0b5a0c042c490f11962263c40c882f1012082c0e2815b051203e40908e9311da0a9460888570c8a1d0c2a8813f1615162618085890d0241a22c4c68d021e21b4087868d10450c06087868d21e220e2087c82d100e1a3416f872f021e0c041e5c069116218d4493430185be1a34403882d0e5e043c4c790f1115e1a3403483012336276c43f81a910aa3c64923430196062bec57f8aa90c4e0c02087c10f06f307747578685067e0f2a087d0f123a2043c2a381e88557151c52a85771c86163419988a6821f1a140ee8c7d1d5e17ec878898f00d218d40a5810f0556168c31985f106f211dc235917685573abc52a8e43040e0ccc2c4410f8b5a043c1d381a322ce47b415589db1e32250a180cafb137625bc1808ae890ff259c4b9883512fd21762ca88ec90ab2b3c78c8b18907f20d4586482d84c22a0240bc6a716190c060d483008ce725a40d489ae8aaf143433983b90aae2252227ce8118f6113a408c5a911fd201e16f88070a8a07a43974807900e098617991ca831f063c5978b05159502ce8248261016627ac7428177132d0bee17d8b42900f43c48e4468d90ba184c43f883f0d1a16b400d802700d2071465882eb201201a465890dd0d5a16b400d8027038a0234408881710aa201c41681a9027e356a42ec85d10fd20fe41f887f8a2e0b7c84e887f0e7607a434e854706c60bac0fa813883d3162c2c8833f02723ddc0f443cb9cb60f2a46cd1d112a62c5c7708a4e90ff427416f86350e75208614a81d724f11f9668c8c4c8e673ee4353889082e7028c0b943cb996a13ec1e580d283a307441394671803600a41d692a885b70a540eb82da8c27236484e45a78a5a4272113c2270c1d14b603481ac85cf150c93887e4835b06f429681ad05cd14b630982e688373b541ae42e7883606f4173831b03bd106e39d81bd05ce153c20d80a70c460c6c4c791b32389106e17381bd0d1614b49228499083514b68ce852d0fba1ce419c452d8d4a1a3c33885a712b9112618d91f485cf1a2c8e588d9037a152439982e7050609f4224852d04d605dc2c5452d889232c44f081bb1bda14b2399c1bd0e660b9a1bdc4b3037509ae224826b02a50b9e0de831b23ea145a0f3c68b00d221a20dec0690d4a0b8c84e806905ce06f41bd831903bd06f639d82e7233a1a941bd83390c36152c39c81a90b4e1ab43ee8a4f0d1e1cac1bf870d0e7e49a40de8ec303cd169e0d485a685cf1cec356925b06f6434417347b98eba3d421bdc06909824274352837b05c74674171925e86f71a948ce837b0e751ade144887e86f71adc2a282eb03461ab45158873050e47cc877874916821ee474f88290b72304495a8abb06fe11b434d84d720d60dec27b46b785d6068c34588208647026c1914679870e13322c4c07901a50bae84e81318e76145c00b858905be22bc6bc88e50b120b7c28b891f05d604c44c78017074e1a9435684c10672254c3b781a9012a32e2098c98f196e409c09842eb91ca0bac8ce410b91c2042a2c4c8e50a2e0bac00b82ef0cf2247c2c4467991ca145c17788af11ca145c4c782eb11c619e435b48e38d16238c8cd40c78a8a1c347788c2720a60e3c08c8025018e38aa49ecea3040d16263528588924f0bbc09a813905fe01d40904925860e22ba472c8e50a2e2486183891fa56a3044236813911d301fc45f48e580d2239400b88e911ca14ac1718517131e1ab45038a01124225641c3890181f606a48f090f691d31ab476c48e5802e35e428b852b131e238e35686a516022b844a98985070e2aba46cc98f0a2d22fe06e84a2917737b42c748b789b2307426b8c9f023122c617a88ae91470e7c472483b8c3220ea337c4e10cdd226625a8c968a7f12c429f489380d23e82442c53d0b21220e1b489768fcb1f94694483b81a22852410d1d105360e1c2dc87c70e9a) (ReplayFast.packedGroup 6 0x19ec25586a7001a2b2446f85ff131e2b143398f0a8953043c78f44858d4e2aaa241c1791c9510c65668a63159a28bc2ff8ac1159a28fc52c800d10a626ac4fd82870cee236c6a99069149210bc32a8ac7131e25940d48f0b20ee12ac3e38aa70e9a47ec8b2442f956a1a9c55843038a120c0a209c6a911690f2e1228dfe876f171c79a43a5879e177c3eb84f10df90e7e087889e85cb043c1724391832201a40e243798c36181a1a9cfcf1076429219dc0fb027e1fe48d7903e861f06a418743178956192a0e6c66303990c3e034899285cf026c388823e8467014485e8c2b0466161a0ccc4291ce6066216dc5db21510b4e2828d9285a311542118f5e855717dc94542a98dea1d9c2758463200644fa0f6c42f0861077e25581d483b32b043538ac483af007424141d19bb6136a0e6c61f1cb9056e477850311f1048e1e983d1018643f2059cc4b1c09028e46f8917077223f2030c46f0c6d016e091860105de043c051815b00b618d4059405b85de056c09180a300b622840e6854503a2005c0308e61073e37f465141cd8b8641ba030c66305de081c00b861f209a2c6c030415ba43e048a059c11d0551028e177812300b62284059810f0bfe028c0ad419794be428a0add2630c6a04746b38d0081470bbc091805b114202cc051854514be0522059c5ff05de043c1c881cd032e167405940a385de048c02d81d70a8a09ac2fb81df014606cc0df85bd0b82170c187806481470bbc2fb81df0a8a2284103827d0146167430c83171586306a051c5450cc6228498085bf16360b5202dc1f10246180402d81230bfe0bbc0ad811d0c6a028c0ee859d0c320aca0adc12303b2215c0ad41d982460bbc0eb81df0246016c17781d70a8a09ac0ee81e501ee0e942df85bb061d075e2ff82ef021e0e4442b81cd831e0d4a02dc1230c02048c2ff82ef021e016c9318d0103ae07343ef41d78bfe07740ec81d705de359c31a859d0c320c5c051c0a304fe06e454241d19ede005a02dc2ef024607440ef812303a2151413581d703d6190416882d30a8a198c0f28f6f0efe016c2dd83a51d11016e02d806483a317fc177810f0722215c82d819702b7079400b412385de056c0e882db0246074415581ed04060bbc301810f15260aa41778343021e0afc6b38cf319f2091414e821904e61cf43938dff03fa33ba14ec2ef021e33e467986c5000e091408782bf03fa33bc4e88dfe83db0bbc0ad86350246056c0e882ab23aa0cd414e8a5508a60ccc6f682ef0af2180c1eb810f03da1f7c6098cff03ee33bc098842112c507b608785fb03d90a760e882ef021e2a4c399829d03a20bbc091860302b60aac8ea8a930e66043c19983351bda33fc67c863d12310aae0e8815b02460bbc15582db8c6a0472155c1dd05de180c087863503da0aa63ef829d9cae34020f6cd67122a23c4462890f115a23ec25582891a563c920e8c2ef02b6048c0e882d5066607b20e8c15b024607640e881ed866a104a0e8c1eb05de34f40ee81d903da397c16c8f52832f15b414e8e1482b72b5c091c1970406065c0ad82ef02460ccc1b1869d1e7616420cbc15b05de074434282db107212a40ee833506660bcc0cb82830521085e61188c8832f0bbc41c868505b6077408783631526081c0e2917d003a01540cb82cd19390746179860482b70bcc0ad41459b66118c6dd412385e60bbc1c8812302b60cd430285c70d0a077416d810f05de36e4549827f252a29546ea84530289048e179839105de0d0c08782bf024637f4665815b066618142e3868503ba0b6c6dc8217043209fc6f0824503a1085e1778343021e0afc10b8dd519ba1c9c39e83b718b9056e525860482470bcc1c88605021e0bbc15f868503ba0b6c52581231baa12a413f8d388247292c19a82ef021e07746dc8c51057e3afc76f86c70f2634040ad8123023231a402782a8838722447dc86270c610526040914b1cf9043e034863303860aac2fb8149055617e408790e310c90aae0a48f670556263c0a48cb105e6006c013810f10ca071409890d10c090aae90f82f310d9070e0a481c30bfe200a0e1c149021e219c431414980d20522052c0a5242504ae3ef8d66814b31ac1f083e71c5d01d619d81b90c02188413f87f1014a04ac4f48261040e20842cf80748257075c331859d0256070c2d242618d0e31f20ddca890d5609820a4c1490376263c39742619ade2cf20a4c261037605242ff82e70a920aaa173c1bb02920b9c2ff82df213e0cee18c87f10ed640dc09542e784c205242ff81bb0a8e0aae84f826b8c42198c7464149821e2cc448640a38372005c31085f704fe1fc44f486b925d2028c0eb8543097e28640a4859d05ce00c20f4c5451bf6376c1ca84d6837706ec84e833a8377132441682df037618d4458882106f20f2c49341bb899e1804267882d05be0cec0f48a93153a121413e82ab002e09ac0df81b3097e06ea155c31b02db198c0b641e9905a132419d82df099e07a41558a0d002e068c0f4868b1d821a9435688d8855720b426484cf0bee0aaa267c10f1af20cea264c5170675104e2a28e2a8727167442780f680eb187c03a8031072607f42e2433b867618ca1e5c5450c910cee41682df0826132430080958c6a43242fb87910796359c08e84cf119202544128006812b0cec04a84d192122b7a267c5f7057b)) (q (ReplayFast.packedGroup 6 0x36f42f48db90a624b3c18fc1591ab9064601a846700dd01f606f8db708b2119c03e87870f0a1b2c3bd86d5032236b406b80db09ee32f20c8c46701be36dc5db82470492090c6d78dbd1b56142465e8425224e36540c885251b6201647ae8c3b079e0c7c6c14525a2aa3f0428f852102aa28cc6ae43cf818602ec1b683f700620f3c74585e324e5142606a8c3b1b7a037c6db81f9257a36c203ec46701be36dc2458425084632f46d880d71b5a092403e400b9b76002c65e80d501ae36b419a8c3b01be36dc233800380ba1e1c3c186cb1ffe000c037433588ce037c6db8a37066910ae2728db880fb07e46de400b8106037c6db8dbb08b210ac27085090eba3ffc005807d1b6a1094208407d80ba30ec03e8e808a13119c06f8db70d8e1e0c2458429084a36c46da8e8107ee13de7ae8c3a885736ec04180df1b6e116423384f70ef248b43c1851f09161084212842a89ef119c06f805d187601f42c7884288cf037c6db80c307ae36e41f583e507be30ec6d88db301b603541b681f91b5a32f46c183cd1b7a18ec2c184e1049213dc6dd84670a0b017c69144f781be36dc6dc83eb1876036c6d683df1b660f946d881f91b7a092422d83d701860db41e684e11b06160c06a8cbd010618ec05f8d2300be44941ae8fb1084a133e67984c9878236d2233c0df1b6e11640419125245a1084212851f085739b46da435d82ba3fc494642d986de182c1d58dab0b86420c6ca40df81b2037465e8c3b1fde0b646de80dd1876037c1a88db886ab42b46ae435187d20f8c6d8833d83f236ca06fc6c90daa037461d8d8301b232f406f8dad01820cf4679815d227240c443083551b290cf66dc86c90daa1b1c3b382d91b7a037461d80d9197a360c06f8dad017e0cf41ae8db306a20ffc6d88c891b760f044308370878305540ac8d5d01da450a1a8c0df1b5a036465e80dd18760b646de833d07821b3438c8d830842127c2bc83510305101e8bf8d5c87831eec1c9c21d06e3182c6d5435d85b24c8c6de433d9b6a0d7419e8db286bb36e4363876705b236f406e8c3b00ba036465e808301be36b422e92d325ea4aac27185c71b5e3f4c6dd433d85b20cd66de85db056d0b666dc82d91b62037c6d6824901ba30ec02e80d9197a00d404183e900de1b1c19a8dbb08ce1de219ac0df01ba036465e8d8305b236c461d803507d201bc19a86c90daa36b4060833d1aba0564430809706ab36ac10c90a4867b1b1c06f8dad0492037461d805d01b232f40418779017e030405d846508c236cc6da8ceb0a5e229c74743358d921b543658dad187601746ca9139224e3e04679842702aa05646da8d5d01da460c8bf84671b750b6606f8dad0492037461d805d01b232f401a808305b236cc2328db907c63ae218fd13519e50b6645983f301860db474580df1b5a092406e8c3b01b232f401a808305b23dcc2308db5085a399c2b1849e85b3037461d8d831b72138406f8dad0492017406c8cbd010602fc6dd857d08ce3ec4916815502b2147c1e08d5c857b1b8c46942b387d63e3214ec6631949057e387815e8523198c215428f84120c7c2924283967e1a9c5a140bd885a399c6068cd5074e327c05e905a8473099c7288f528457043c4c541dd89c60772112c8ab05c2232a0eec3db19121db43d1851a839b14bc9764087810e3fb2098c10f1db22ce2095ce7f0679031e0358138812b1c5438187170df203a4617814309c2147c2b6407594aa08e202dc2ef00d20acc1998335051e0b6402d90c900ea0a0c52a856903ba025445d8604812b0acc19a82d900d20a3c02d8075050629540ee82ef04fe18d41aa83330c32180404a81cd10fe0894098407580d20a3c16c805b05660ccc1778a93018e04ac2ce86190c0217dc03a8f53057a42941c9412b85de20e409541dd8d0e0772095c069051e0b6402d868705660cd4199822b01a604ac0eec5a303ba1582095c2ef05660ccc19a828f05b201a402d8a93018e08ac14880d321920474095860506ba397c14e820686bb15a447583c30d3246f47a9429181a615a434390c9214a0a443028ded11d60f0c203854720b20dc486d429183ba0a42115c069051e0bbc54982d900b60acc19a83330ed61a742c880c30d0e432403488a71bda037449e86970d3608ac1ae8fa9194e224a1aec01d0042052c6e988090bce13da16cccb1003601a414780250232022c04682ef021e0b342c9428f85660ccc177806921e2263c1478027003602446588f67038a0b641ae8e9b0c360bac43d435d9ece032405d8091011600a400d808f021e39bc7f285fb0c360eac25182eb10a2212216cc0c90122023c3fd8fe51d350a3e4c782b3066a0ccc17782d906ba1fec86785911d3611bc0698079056e13dc147435d85b2263c159833506660d7407a88a71bda19b474d435d85660cd452a82d9131e0ccc1ae8e9b08f6163a1aec2ef05660d5434c8eb085b30acc19a82d905de433c1998591196a39aa16cc2b3066a0ccc1418a551cd611cc2c742b385de34f41ae869b05de475416c8a4b056512fe17790568207040c4ed448599ae215a081c103090a10c4006924e8953433c2c8448585be1214864842e890b17e421886b308621384242926505be040c2188f1d24521a4432a854520de4ad4608846d0272080c06e8299181a3bda242c431090a10c408184a9050e) (ReplayFast.packedGroup 6 0x37c6db807381b603546d68cbd008210a47e080730db21b6c36e87190e821e343f58dbd025636bc1a48247030209dc24085050fc504be6dc812f1876035465e80031b0602fc0cc8155043b056480f8d5c833304bc61d80d5197a360c06f8db71f761c743c6821d03320db41b78db31b6a109449c421d81be36dc6c18583025e30ec06a8cbd01b636b40398fd88333035465e80030cae197405d8bb7007e00f46ca8cf301de3202097c00901be36dc0618d231b7204bc7e88db280fb057403e412f89ce1cb205cc51f033101ce00186570cba03045db8219043a01ca004c00301be36dc27080091b6202e461d92bd0d8e1b3436886f50e321e346dc8d23185e3574079812f1b0506668aa8db4825f160c0bf82d102aa45fc6da40b9801236c4270800301be36dc05f80d5197a360c6dc8d230b060d7467980b90dae1b6437c8719185e05fc6ae8155203d02e606f8db71f8205540ac915b1ab9002606f8db70012116c22b833d1b7901ce4448daa801336e403980090006195c32e80bb009a13ec1b68e4f1d6900260398c3b0012348a03dc0690241002606f8db71b06160c00486ff0df21e3438b8f8722c500266c184e108ce037c6db812d1e960afc00280cd06860022039cd831b5e02e461d80db06c236e405c8c3b01b636b41a4824700e632f423380df1b6e160c0418ed7106620c403d87f6817301cc65e808309c2119c06f8db700ba00d46dc800900de1b1c37a8779065604b4691407381be36dc06a80d7187636b46c1834900e636e2004c5831afd000e23380df1b6e000c6dc80091876066465e80d71b5a360c2c180b9072204bc19a806f1b5e1b341a48d6c87232edc22d845708aa36f46d98db509e213cc65443358172066465e83351b62014c6dc80091876360c06f8db70b06035c6d6800308ce2edc097806f20661b4431d878d1b7a122c7e984210bea1752097c005017213840048c3b08ce220469140b9801230ec2338f3d01be36dc0cc8cbd1b72360c2c180d71b5a000c3668719017204bc6d740b98186490444280b8866b36e40048c3b033232f46c180df1b6e160c06b8dad0006119c00592bb0da21e3419a41db88aa36d20cccd83001230ec01a8db90006119c06f8db70b0601bc36486cd0da21b5438c878d1ff635740ed8db10722108421281988723119c06f8db7017e44d404c848b19e6115426441db801230ec6dc803508ce01bc368878d0d921b5406f8db70b06000c05f84291f820b4489a84ce80fb0f0467940099b72000c23380df1b6e02fc06a8cbd1b06160c0048db1085201f40aa815d02b233cc6ae83c1059e36d428f84550f72455203ec0d5197a037c6db80091b6236e46c18fc10db21c647dd4009801236cc00180c3176e0db41fb83a48013035465e80831b06036c6d68db90006037c6db81db1b62002421084251b6a0dbc20681cd0a3e35740ac807d06e3050c0748d2280fb115c03185830e121c1c380878d0dca1c4c87a826f0301002606f8db708ae360c6dc800308ce24e43c387851e0a1dec36a807d00120eec19bc4e71a4501f606a8cbd1b0644d467980bf013201f40aa81590a3e0b661678d5c83b7360c06a8cbd01be36dc214893903a71e1c78292d71a45066635e8db480fb02fc89a80991922133a005c0d71b5a035461d80df1b6e36cc22b806308ce00ec815806f0b8e1b1c36886cb0eba1e34005863b1b7a3f4c6d792a1191e0cdc6d5400b81be36dc3b38c8d09c2035c6d6845700c6119c24684911b6a15e40e98d5d010a34fc3aa83708007037c6db8dbb000615ec6dc40039b76002c6d98003197a01f4041806301be36dc22c846703b63ffc78386e10f060664398848b18761084212842901b636d46d88dad009a100c16c41db80fa037c6db845908ce076c61d80db1b5a090c6d583910f0e3c143058db503224b4a1c8c46701be36dc2458425066f182c6da41db81be36dc22c8467018606643c387b3091612442108425085236d46d88d650a3e17ba0ccc03508ce3e7203ec0df1b6e1164233807d1b6a0dac212909b091501f66de807d1b5a036c61d8d8300c6119c06f8db703b606643e987870d963d720ccc0df1b6e116423380c30c5218ac0cc8db1066e1e1c3d9848b0abe108428f8d64866f119c78283bf1a45076e61d80350106037c6db84671ffe405a03ec08300c6037c6db8467049218ec19b8d828007002c6d980631b76119c06f8db701ae36b46c180031b6a022403e8dbd049218ec19b407d9b6a035461d80df1b6e36ec23381db00fa36c20edc4590076494a03ecdb506d6035c6d6806301be36dc22c846700fa36ac3aa8f05077606462718db880fb014c6da80d51876037c6db807d032208b42e18390832330ec0ed8d9480fb037c6db86c70ece01f47a6400381ae36b403180df1b6e116423380030da21b2c3c68755146e0dc2001c0d71b5a018c06f8db708b2119c0018a371b7a182c6d58755079e3c140c843cf81aa30ec2338f5a8323119c06f8db701ae36b451b8dbd01aa30ec3e1807d8b8e0ada001c0d51876037c6db8467079e000a005cdbb001601f46da8191197a0f3e06b83ce832336ec005807d1b6a064461d80db079f36b4124824306e30dc46de419180fa36d406f8db708b2119c5db8d8303221b1c36686d10f5e1c643c6848b09221084736851f0aba157c270862b1fc6))) (q (q (ReplayFast.packedGroup 6 0x3eea097c0011ce904ae0428db3013a03c40768e971a463574210812b09c230bc37f86f90f1a1c5c6dc84fb0cfe26dc6c189391b6e10f465e81591e4504ae04e81d71b7217fc551408580ae02745db8f11010a0354077812b0b36330c939867d154636e2095c36d103d03560349062810b027402b836d07523c442a78399010a027402b8f110b76015c788836d0752187c5db92730bbe06c2042c09d00ae3c441b683a9053a03546ae8085084200c46dc81f91b7a04ac1018d830bfe0aac6918dad0a26398c6dd805f049209c46db412b825607e46de8d951b72061c1b684210b5a30ec01c812f0bee0aac79b90671b7636dc512857b056504be61d8d95084236b477381930da232f43c6843d1f2e36da095c36d1d79035604e80b980ae3c4404680ed0b3e0db41d4861f0172153c0b185f71f1502e602b8f1106da0ea430f806913dd027604e8db71b7202e406a8db31a4603cc095812f0272235a0a4c4e109ca0f3423b8dba825f02746db80df1b7104ae04e8db71b7202e406a8db31a4603cc02f8d830b0621140978db102560dd444c88d11b6904be04e8db71b7202e406a8db31a4603cc6c18583108a017c1b6812b8406454c6d68dbd146e116c12486c281e7017c00083e507d636c461d84d309aa07f410181f9029236546d68dbd021a360c22d82490c76160c7898cbd206e108421b9125011236d206ac0d5096236e404e8db707be0ecc05c84fb0cfe29f206acdb9013a36dc1ef80a1017336e404e8db7017204ac6d8906b01e636cc19b80d481e70ff461d92bd0da21e3406f82d11b6a3f8c73685db084236f422d8f5e81ab04ac6d883d71b7202746db84c301e636cc1fe8c3b01aa4af2079c12b1b620f5c6dc809d1b6e130c64680f30ed904ae05c83d71b7202746db84c300020e5c269838f08060fd461d8db3025632f41658d832082160c19b88f682573d7436686d10e321e3409584e31b76360c2c18ffb1272357421281cd1b6904ae7ae80d581e61b3205cc3d71b7202746db84c30002138425880b91b6603548209227229604aa06ac09d017236cc75484e107ae36e46db84c300020b2c65e80d51b62100c095cc3b1de603ce3d1851501bf160c6c140d5991a010421487e481733aa41eb8db7098600041fe83f5187636c4835922700764af473682cb0d9236d4428876101710276000809d01aa36c406f8db506d203cc21f927b1b7636cc2618db907b618246c140f381aa36c406f8db506d20274261800107ae36e4079810d059632f4020842707161d7c3b287670da23d7461d83fb1b66213469140f381aa037c6da812b20d603ca095c3d71b620da426184e1200e05a465e8041084e0e2c3af87650ece1b449698f5d1b6604161fd8c3a81e715b447a8dba81bf027406dc00108d2129206ac3ff093e0276000809d1b6611ac06a8397094d035644c88150962495a05cc3690715027644c8db90842130c6c1809d1b62205483583db06ce12c430480b91b76124c2b7817902ee0b546ae8d2301d2139c09486f70dfe1d843d283890b4e1462060c3e3018102762168db508ba10f465f8cbd1b06018c6dc84210986000469184e701aa035c1f1809c81af348c082810d027207f41018d951b5a449c36b86d30df24aac61783551b5d0356273836b0c124b4c2c08dbb0eda147c23685731d0e05dc061cc2f1ab9030674c8f5c81733ef46d983db01430cdc217409da29630ea03ec8a5123101ce61d83eb1b71002621487a0800701a408e4001800232f406a8c3b00ba035c6d680091b76360c06f8db70afe01cc22c800308ce02fc79e86c70d9a1b4438c878d210a060c3e98d5d04de2622000c0091b76360c06f8db70afe1164233808300fa122c3c287830f121b5438c80a118920264000803f006a3ffc6ca8c3b03ea36b4136809c814302846798d8300e602fc0aa815905b101f606f8db7085201f46d840a181be36dc0048dbb1b0615fc22c8467007a05740058db100fa48dc04c407d80e6037c6db80c3084210946b28db480e7147c039807d1aba028465e81591b05028600480030cba147c03e915d0a76357403981550176360c0ab8cf301de013c86c841d052501f60398155000602fc80f40739b06037c6db80091b7611642bf8d2300e615743ad871d02fd01ce004842b1b75002e21492371f81002623380091b0604bc6d880c118764aec36386cd0e021c6405c8d5d01420024920807d197a360c05c8d5d02ae33cc027800301de04bc6d880c10016119c06f8c3b25761b1c3ae80731b6e02ec28f91551b6a0dd4149906b21b102e60978db108ce037c0608c3b25761b1c3ae8073000636dc05f80f3029a45fc05c407d825e36c423380df018230ec95d86c70eba01cc6c180031b6e02fc0ac807d1aba36d4079814d0a3e4552060c0731b06000c05f80d5197a08740978db101be36dc06a8cbd00e6000c0048fc10da61c04060892d2482348c4008d5c8183037c6db80d5197a04bc6d88fc10db21c6406d8dad1b06027e7b88dae80e704bc6d88d8308ce037c6db815500e6027c6ae8155025e36c40048d8308ce30ec95d86c70d9a1c0438c80a182fe15e41e3851f06e1027e0aa812f1b62000c32b865d08ce037c6db80c1176e04ac61d805d25763fe43658cbd01ae002c04f80a11b5a22246758dab1b6a11543aa412b82aa04bc6d88d8308ce) (ReplayFast.packedGroup 6 0x36dc5298cbd0106018c02b8db9001615e41f18c3b1cd207f41018d2300d2360c6ca8dad09ce00fc11081851fb236bc0ac8d5d231205d416780d7190a159421088e881ab030c6db80851b6636e400080d518760f8c00080c31b6e035461d836f085a00145298cbd010a36cc7ae86cd0f46036c26183ff2559036e6dc800b0af230c469140d588023032061c47d01b50276201842e810b36e4002800b0af20db404e808518760fdc06a84c31a4605240748db70b1e03cc28a842f0f3a290c2b186f5059e030a074c08518760fdc1b680570002020404e800501aa002c0748cbd1b0605040898bb71cca04146e3843b0646161a042c0e9197a02741b68057000a2edc0428db7116615c434180d509a604142108cb31e5e0864449821f1d06023c0ce8030820b0fcc2358001094502160748cbd013a0db40058085084210946da84711cda0fd415a83cc810b36e41f58f5d0da21e343668719000a002c2bc848b08b211546dd8db522fe02146ae40e9800a294c06dc591001502761b680571b7200140058579000200ac01280e31a46027465e82cb14a636dc065814902521bfc3c680db187602041d0858f05560eb206dc00514a636dc00082cb1b72002c2bc83eb0081032e1eb83f7030230ea04ec36d07ea348c0768d5d01c636e40058579029204a437c8717010902566db846b0fad01c6002800b0af2028495e8f491ebd0016005924500e236c46c1800b02aa15e40028c3b007605fc38b86cb00de0fa46dc4005800a32f40b18d5d02ce055400580011b72025423583fb1a46128c0748579176e10cc2208db50b0e36ec29084e508be1ec204acdb900e236c40028cbd02c635740b3800b0a922edc6d983db012a10cc24c84411b6a161c6dd853709fa138c556409580e236c46dc8d8302aa002c2bc800102fe1c5c7828c891b7611b420284a280e3001465e8d8302c635740aa800b000201c421e80b9012a30ec2008db90946348c23680e91e5636ea04acdb30af205fc38b87190d9602546ca901507c636e204acf27087a2edc2ec822d046636b46d58145188d0106210843703b6122a002c00b248a02546ae81651b06001461d80411b62002c6dc81550af2000404e80b91b660f8c7e28f5c81730fcc853409d806a2edc210843b0132161c36c8dbb0e324b3a04acd83000a30ec01a800b0a9205542bc80011ff61c5c38a86cb0daa3d7404c83d708421c84922407380e636da002c00500e34914005405f82fe139c0388712800b002c0208db11b7205542bc84011cd2348c0868d8302fe1c5c37c80051b660db405c8149018500160208db11a46055400585790802360c0bf87150daa1c5c37c871300be39a408680010c6a36e404184e7025200147ec809904321084956836f1b6a128c22e80d108de1de41428dbd049236b2020cdb90082348a042cffb1b05010604284e109ce36cc005804102aa15e404e8099012a1b6204ec429084e36dc12f8db4810b002c31a804102aa02743b686d9010a3f0404c8db31b6e10842138db51cda147c06d80cb1ab9036e2358155000233ac6dd8d830b9e0414251409d82aa002c2bc80958e3205fc6c1408586ce0f6c020857925ae0eec9698db708ca36d46de8d831fb2086464583931b59002e5db808507ae002c04a8db1025e02740aa80db084210cc65e80411fee30ec1fd8db91b66348c27380990dae1be46178d5d02ca07b206dc00b01b604ba0a6c06922cd04be6da80951b62002c04283d71a460fe42028db91b6630ec273803b07a9037e0378c3a812b002c1ff8084801736dc6dc80df025e36ec0428d830016025469140718ece1bd41dd80150251002e6db8d83001636c402b808507ae30ec0a68193197a04e4038419380020b2c0c0c421086e36d422a8fc8829b360c0aa8c3b1b723f1c6db412f9a4602740aa8db9010a0f5c272812f1876053437a81291b0600142e5412f813a05546db800b1b6202141eb83f71b6604bc6c1414d87ae083204ec085013a22bc0014071813a344418f888a801736e46db808507ae064c6dd8d831a4611642bd84e5030201c42ae851f00163574074892f1e561bfc0aa878d0142122a005c0ed001602840a6848b02ea1e1c4b08daf0df20cc4096400b82aa058c0058cbc83031ed43ad87890e3a122c0c0817e8327360c6918085032630ec04ac07f1b7236dc04e8069023a40e40aa80ed1f7602546ae41939b6e36e42c1809d00d64af409c86cd0e3205fc0aa80028303055405041698f563232097c57f05523b6a050c001084210a41658cbc810b02146d88db9014204bc61d83e914f904be0978db7000202740508e751b72398c943412f9b72027405080851b0636c41f28583136e1a9455e40a19b7202146d880010142432473a8db707ca10bc19b8db30bf241fa050cdbb21920282095c57d212601ba050c68b1b72360c0428db1000215f40ee8db31d0236d41b4845f014230ec01d83e900de1554363851f0eba319c2078db7084210fa050c0851b62398c6918db709ca0f942174085813a02146d9812b1b7202846dd84e31b0615f440b8a30814304ac6dc80851b66000473a8db707be0282095cdb909c204ac0428db300ae02740008d8300d213f40908155025e4ab493d836f1b6e36d41ef8fbb1dca4b4a097c057013a04ac034812102aa36e40428db3084204bc6db8939247a)) (q (ReplayFast.packedGroup 6 0x36e40018cf3187600dc79c86c70d9a1d9c3d180db1b620fa42638c890a2a36cc270825e81b7000412c409982ba360a049c545074d00260018cf3001203946914009801236dc0018cf3007a024c0008db901be01cc04c8c3b1fee3d743e684210d92086476580ff01fa130c14d80e91b66115c0778d9501b6087c0d4860b04ae36f414280f1074e180c07986af0c7240ca079cae5121d03c600b85ff0c0204ec46e40ef8b863aea074c00319e600f46db80091b72037c039809918763d743648ecb01fe130c36687a31fee0fd4210843101aa0e9c740848700b2138400b851a8133002406f8003009a02641fb8e8120ce035488285f71e2103561b7913b1cd902666db80091b72037c039800319e600f46d980990842035407f86ed0de61c043d280e91b76138c2bd851481d30dbc0018cf3039a10346ae851f190e360a06ac0990842002402680df06de130c7ef40999b6e002406f800319e600f404c86d70de203fc261840301a901ce1ef80731b65037e6dc80091b6e000c679803d1b6a109404c86d70dba1bc43c680ff01be30ec07483df0a1a36cc73c820303f236b431d8dbc81d300240018cf3007a36dc6dc8db5084a037c61d804d0986026436e878d08aa024c245857b0a0236ec5048db306da0fdc94583ad075217e430f8ce92325037e1f58ff6801336dc6d88009002b0f946dc40099b6e36c40018cf31b723f0436b86f1098e3eb400a800881b730ec6ca908b1b59035e21b8001206e000c89980010006035c029843706de18041d740d7886e40dc899906081ab418465e836f1b66000c679804d075210846dc8d83226a3ca449c40c387be36e2039c3d706de000c740906700e6149c061905301b630ea039c3d71d02419c1b7800300e6035406b843501bd01ce1eb836f1d0200040748e6d0a5201cc6068db680e711f41eb800300e6414c02683a881d30f5c740906706de000c216843500e6037e82980db809a443a06bcc3b01860f5c06a842d00e50356833836f1d0200047368dd322ba31dc1d483a71b6e01642f98017031d030e1eb8e81000236e41f58db71cce10b42978dd324f503060018cf302ba0004946835d0dee1be42bc86d50e2e44d421084271b62100493d91791b750286001879319e502160428db8813f0974134809f1b5902561b7804d080244f2042c00319e6039c6918085187624ec2ba87051b62050c28f8e66810b000c09a8d2319e6039c7348db11f5a1bb437a8813185e36cc2708372810732243b48fac80e300040478e171b76000c679846f1b062d9c6ae81570a4205fc6508c86801701c4005407b884210941d48053197901c61b683f505da0f3202fc00319e605dc6c18d5d02ae05fa011d2bd1e920b42005c00319e636c46db80011b72348c0728d830b1e16140ae8157197a35740bb90290b2100161fe89308007348c0118db300be36c46dc8005001615e4000807b005a03b46ae8083000630ec01d80711b6e037c36386cd0dea1c64617814909320b2c6c18ffb197901c60018c3b00f603b46ae80231b66017c6d88bb700e24af422d86c71b7a1bd480984e1185d000e03d800b00be03c483780050006021403f80231b66002c2c7847701de00b400e802500562edc94584bb0799021603d80f101de00b40118db3176e11ac1fd87d6810703c4077802d004636cc02f8db11b722edc1eb83e5012901ee0118db300be36c46dc8005001601ec1f283e91b6e30ec02480690242151438684d7096a495a03dc0231b66017c002800b176e01ec6ae80831876012403481210a8a1c3426b86550cba49fc95a40839b06017c6d88005001615e4000806b257604e436687191ff632f4045804f242a0b2c08d8773023101ee0418dbb1b7213940118db300be36c4002800b0af2360c2c7807b187600ec95d812b0d9a1c640c18343213901ee02483fb085e1c3403d4083800a456a011c05f1b6236e4002800b0af20f6c01184c30a8a135c0788d2309ce30c43ce87670dea0aa49698c2f1b76101c6da40239a4602140008005010632f490a86230016151c6dc805f1b620f6c2738023085e12646db844702d23574076917f0b1d008e6dc84e7010a00040028083197a485431183b300be36c40058bb709fa158c2b5809b0046161c6ae81691b6d020e0428db900be36c41ed83b3000a002c2bc80831b6e126469184e7085e13f42b1856b059e360c0508d5c810b348c0428db508ba000400282cb197a017c6d884271b720f6c2738fe10b021db428f8e87185e05446ae4085800200141658cbd076636e400585791a46139c04281451b0602846708d5c81431d647fd4085800a36e402f8db107b6002c2bc84e71fc21db474387a3185e146c6ae82eb01da0532041cdb900be36c41ed8005001615e422b80a103a6122a02fc00b010614f40428db30182017c6da8e670a4e163a060c00b0106151c26a800507ae01a464a40858016020c2a384d506da0fd4956405f800a000404189b3197a002c29e8db90af211741b58d2309ce360c1dd805f0eda112c0ac8e870e3235748888183059e0cac0ba8dae810736e400280851b66030c6db8a53197a03546da808318760cdc0604083810602146d980d51b6a117400280c31b6e294c65e8db9001615e42008d231b06139c02f842f02b2406c27e856b05b1020e0428db301aa36d422e80050186) (ReplayFast.packedGroup 6 0x357410c817701a609747c78dac810b00146da80890ef21c4c7b880de807b000c679815d001240c47b8817d043236b41a18c8a802701446d780051b6a02240018cf304aa004c6d88085197a00f4004808725be025661d808d826a39a2043c00319e6021465e815d00a236bc12a8db9000a36d4044808718760174783893b1a45021e1eb8003002636c4000804d010304d40404085802636c46dc8085010e002c61d408780020fac1f18db71b6610f405c408580a236bc12a80051b6a02240018cf3010a30ec02e80371d7102160098db100a236bc12a8db91b76000c0008bb7010a36cc03180871b6e11b47938a53087a1004190818d0b0e1282043c0051b6a022400085830dd23ec43c6804182aa010481b408587ee0d02009c5050025020e2138fcc802700146da80891b7201446d7825500e630ec0018cf30026002c65e84271a5a1b82009cdb900a236bc0028db5011209540398c3b06d2000c67984c700863c1c370903b0de21d8c3988713071610842138cbd008e409c616815504323dc47d68dad002642bc23f8daa80e701741f48ee9257501466dc8dbb000a36d40018cf3000205e4028846d1c9636ac0418db10086131c1b48085187601741f492bb0d921b2c3b0838b084e01cc65e4085800633cc6dc80831b62131c6dd80051b6a00040428dbd1cfe385c65e808d084e3f340738d5c810b000c67980831b62010c6dd8179000201442368e4b1b5600146da824f010a37dc046808b1aba05ac1668cbd0fda109c8844085800a36d46d58db1000236b420281fd1b2a420c39a877d1ed21c6a041cdbb00a2020c61d840102f200042368e4b1b5607f41018d951b5a062c0018cf300023c0c7c98cbc810736ec0bc800100a211b47258dab1b7200146da8089000633cc04183e306a236cc6de88b3049e13849408d228107000c67980371b7605e4000805108da392c6d5806f0d921b540418cbd02ba025c430821f03ee36b2041c6cb00ba05e4000846d1c9636ac039c08b1c2e021c6de40519b7236ec0028db5000633cc0008db70012160c65e808b1c2e36f40288c3b006e008c1f5806f206636c436386d10c76014c78b878d1b5a010405690af046208646d58d95031611fa028c009197a36e46db85831b7600146da800319e6002c0288db300e636c421180f1010501ce20180728107108c48140738406002465e8dbb1b6e002c000808b1c2e36f46d6863b08610146000808b1c2e36f40bc80051b6a11dc069824104b636b451b863b0f16220c3de8db10c5e0db41fb8fdc8017000c1eb83408013000c679815d0011001600180e9197a01440238073000a36c421b83f701a90016042807301d232f40288047000a36ec06d8d5d1b72000c6798001015610cc21b873f1b6e36c41f2857b098e020c28a851d09c21a2c00580f30605020e0018cf301ce1e7c76580f31f5901ce0748cbd00a2011c0028dbb1b72000c67980011b66138c03980ab084210cc21b8db71b62323468c890280e700146dd8db91b66138c028800319e6036c6ae80e701d232f40aa80831b62035c04a8db700e60272028c0051b76102404c4005800633cc06d8d5d01ce03a465e8db901de10dc6d88005187603cc377400581de03a465e84371b6210cc6db84211b72000c67980051b66240c3b187871272360a002c0ef01d232f402880a7000633cc6dc84371b62131c2198db707ca1cfc06d8d5d000a000c67980f382ae360a028c00319e603a465e80ef086e36c42198db70e7e108406d8d5d01ce00040288085015101460018cf31b72131c02183e5008e014461d8d95257a1b243b08ecb071a04040d48137113503be0018cf301de36c423980db1aba03a465e8db901e60084023841f1876147c1f4929d1b0503ce0778db101d232f400080ab010b05546c1800319e636e406d8d5d01ce16140428db681df03a465e8001176e431429390370642284206dc0db1b7614bc0bb80ef02aa053a077c0ef1b6e36e40748cbd01b636ec239852f1ae236c40018cf3098e010c6918d830b0630ca078c7630f0e24e206dc0ef1b6e36e40018cf30af603c46c1817f01b61c5a078c0e9197a10240778db7013236e42bd8459000633cc0aa9027084210dc6d883e509161e1c06dc6f901b503be0748cbd081210cc0778dbb01e20554813809881e303c429880e9197a03bc6dd84331b7203cc6c3902714a6360c61d85cf1b6103ce00080e9197a10cc73580f3015600740a540f381e203a465e80ef1b7610cc6dc8091081249c46c180f3013209040238c2d006208641098187133a36ac107926f013d03ce2be800319e60dbc1ba8db11b66131c1ed84e30c1903c60748cbd01de36ec21984691b72000c6798d711cda107c6d88db306ca360c26383db0c1103be219852f02ee0734016815281d336e40018cf3007a360c0ae80e9001236ec0778d5d0a5e399c6d884c71a4630cc2bc915081df360c0018cf302ba021400440e9881202640018cf3007a36e4000815d0afa3f6c004817f0842025438b8db11e0a32246d983fb08e2128a06fc2031b5902666dc8db5000633cc61d8037013236dc1f5806f0d8e1bd406dd2d91a4502666dc800319e630ec01b800108d2036c04c84a107ae01bc363876707fe00046dc8db1191217946d94099800633cc01b8421086610b465e8db107d202647fb40db8af2)))) (q (q (q (ReplayFast.packedGroup 6 0x4d46ce4003807a12ac02386350986000c348865701f2413c33485f921920a1c07d86030bfe04d444681c3010216543ea403d808e18d401e80fb2192215201ec6910cae03e482790c90079011e348865701f2413c4e48047219203ec353894101da23e2023c6a7008e03ec07786030bfe03b421889470d02252a077c4c30c06035c2ff890711aa155a023c6910cae03e482789c8800703bc17980f30006011c07d88cc808f03c407782f3008d03ce31a80ed01de0bcc20940f18d22195407c82f322ca03bc354923280070bcc348865701f2413c00180ef8d22195c07c904f05e6265432a8a2b01de248c07d8a0b22ca078a077c2f3117a03b618d8d6b027101fe28b909d060e18fc2858517027201fc85040e989364ad2073ca230772283a072c4290e45037e01580250742075a06dc8c70d4e230a06bc08d11bd03560db80168197217c1eb810a81870c2c25440c1864205ca05cc5a3102102d62a3837a815b043c12840ab821e21a2007c0d9001d009e345802681530fa495d40a785ea2082050c10f03cd027e66385d0813b062408b4099809e3b0a04bc70d0a7d025601c8a97079502363538430811320d48e64087821e14b4140408585be0b02041c31b028e106a038c07112b5010e8d591bf0695009e021802681030af431883b9110d01ee331880e80e30c3c50f405f8cea12ac6aa405180d22642023c6a7140d010e087852d0c8501064038910807b1a9c4df402780d20e7a011c2251171006e345810f035a223a00ac10f111d004e02780ed02c60462005c027011e006c04881c50c3a1852004c02f00420712002c6b51455000e35389908003360c000800b002636dc004857f197a00546d88003084240dc0aa817f0e2e008c0098db7001232f400a8db10002000c210903700a602b4190803d000a36d41b6807b075615340e04003802600546d8800b1b6e15fc2a8800300ba018c61d8db30b1e080c0fc8dad1b7a18ec42d40038016004c6db857f000a36d422f808900063ffc89287131f0d000e0018d228047004c6db8db3018600146da836b1e0a004c6db8081151d000e009800b1b6e15fc0118dad0086011c6de80030df21c5c7c34003800633cc07280151b6200f4020800a808f09040098009197a00546d8805300022edc12a824f1b5e36ac8578229088a110c58d82848087000c6798013001636dc2bf80051b6a117c24787870df24b646dc4023800633cc07280151b6200f400580131b6e15fc0028db508be02243f98dbd0046123c3c386f900834a3489f84e109be36ca011c00319e6039400a8db10016004c6db857f04de060c0fc87171b661be489f4015807a004c0048cbd001636dc2bf80051b6a117c0018cf306d2108c0118c3b002a01a4021837f09161e1c3c487630e320e2c0bf80fb02aa29a44d4403d8016004c6db857f000a36d422f800319e60f5c01e8db100860da4211848b0f0e1d8c9658db8807b01046d983d70026002465e800b1b6e15fc0018cf300020fdc61d8051019600f2020c3d70026002465e800b1b6e15fc0028db500020dac0238db11b72138c547876d1e0a1c643c380411f75011e0028db506d6002c0098db70afe117c211848b0f0e02047828a8e807b055481b4013808e00146da80131b62002c22f80891b7201cc61d803d000a36d404480131b62002c22f804700e630ec0018cf3098e0da41eb83fb0c1236ca023c0131b62002c023805f187601c401e40818322002a038c3fb00e1017e023800b00be0fe4038c1911b65017e009806b187636c4005800319e636e409d857d098e0fa446b8c8311a5011e69180b5000a36d40098db106d2000c67980430016117c04480e5251a1afc37b877b00be30ec0608cbd008e01c46d64047808e00146da81f51b2a062c6d590af08421042038c00b000a36d41238243049236bc6d58dbd00e215f46dc405f9d0e1b3405040138016000c6798d2301024a3474386cd00261e4c61d40139a46000c679800b01024a3437c8717002605fc2bc805f07ae00146da80c1197a10f424f408189c213ac4598db280bf36e40018cf30016004c2be809500a300dc7e2806e8027000c679815502ba294c65e400b800a36d40018cf31b72002c22e845508c236cc6db8dbd0026014461d803700de1b1c37a805f1b620fcc1b68d2302924a3202fcdbb000a36d4005845d1b6611546db84611b7a004c6dc800319e6014461d803700de1b3438c86c90ec21b1c78b84530002131c1b4838b0842109c2058cbd253a022c6ae8177132e034c07a8dab013e36b40aa908323ca3652028c0051b6a002c22e8db308aa36dc00183fb011a36c401ec00319e636e426380051b6a348c09a80e51bfa020c65e40139b72000c00083d706a230ec8a980210101002e6dc80131b7a00f41a88c3b00a200240058cbc80a3004c6de8db9007a0d4461d800300a202346d84051802636f46dc803d06a230ec1eb80051b6a0f6c6d9800b05b632f427080c11a4500f60098dbd00a236bc6dc8dbb000a36d4044800319e600040428c3b006e01bc96f86c90d9a091c12686d50e3236b44cb803d00be05dc65e85831aba08a46db81570aea3c9c6d8408580a236bc2828085048e037a042cdbb002636f423d80511b5e00146da8089000633cc00086e10dce1de436a87410e2600f465e808b008e02140aa81570152) (ReplayFast.packedGroup 6 0x1360168603086217fc020829b00061a4432a85f921920bcc026808300be028e46a8d048107180c2188e8520fe39d40da81ab040607c496492b319f637340038d051a1a33c412280e480bf04742a180830a69013621881e10ada235471b4041808200b414d803d000617e486486030bfe49440ec8b0f16760ee448680b3009a342402f80898d522c9202fc6350196418a026d0c9161e141c2818b2501962bca020c37f005a00f400186910cd217e486482f3068616540208a2b107225643b881a921ee23b43e587c70e9a0a9414590f70f8e1cdc0d48a0f0b2a180c21880e705f2174c31681cb0e4a1c9c398873d042209e41114041850e00f42ca837f000601048ee85b4808300b4143803d0b2a0dfc00190c9035220e44b88985113a017c4b680cb0d5225d2016c6a70c060134020890b219217e40169251009a010406b803d0d22195424488fd0772141c71d849f125610b494c84390a6623d471f40418112080c0268041050e00f400186b3017a1fec7da89790bfe028a05ec203219d02263598041005a01348648003007a0a1c55085f905e602242ff8b29027620bc0d484d5034625e418c827f1a6233541ad40b381be327a051cb29035220ba026d0c90bf200b492880030d22195431a804d0146080c059808101962ae4061807902f23d5c86785ff1f12096438f40b3853602cc73092b50239028e0268635219217e4016925100820a6c00182f3027202cc02b81190056028c6a38e0b05860b1471287ef1b9d013631a802d053617fc05e80cb0272075c026812112d502f634886530caa0a6c01685ff0c6a43242fc926b0a8a22dc2c58591017a10ec11340418bfe43241798a13005a0dfc01e8a210b2a16c43e287770c0627f40208a1b0a0e2632020c03d05e628842ca802d06fe16c43df87b70d2219a48648a130c0627f41dc85d3038e010417980ed1179010601e82f314421654001804111da279a020c1a30352081c13f895c805b00f4348865521920bcc01686a7142617fc51080410c0627f2020c041143641bc41a8a0a80830e0c5028835102a282a016c6b30c060a6c02086a7005a040c01e80030d2219542fc90c9008e022431a80ed023a048c93580b381463422044cb0d011217fc5944047840603ba016c103007a000c34886550bf2432417980f1016618a431380f507a2202c023802d004229d416282ad01e6136c09b926a81eb040c0598103068603f407a8e51021204140808dd903ca07ac07f8da88213349c05141058206307c60a82c3033e1fbc00f802b1a4e40d2080ce5107d20f8c6eb81e503d6369c07fcd0b1bd503f616285cd1a8e307c1f48d4081eb3d0c17e83e907c63722078c1030bf2432416d81ab00c209a412e8360816702cc0788e411c720f7463a40f181e238c41f18c6481e30f6c1f48c6c8167202c0238a75058a35146a783e51a9501062fc90c9008203c407a80b3101642a48558c5307d2381a07ac6910caa00f42ff80030cd243240ec842f0b2a1a9c14380fc81e3010417985f90d22194c01e85ff050e0a6c00186690caa432431380f10002172407a842f01fb2afc8378aab1efa1ffa07ac0030d2219542fc90c901660f44405802d004233f4079c139206903c631386251ca2011c05981d90ffa365c4b4404787a20f4c01781a080831a4432a803d0536000c10181f103fa00040e480ef01e2011c07780411a0601e454e811c81e317e417983611e1e3eaa077d0cf09ad011e2ff828700060a8c01e862721921d243a68775008e076421783171555011e01e81f1000217343138625040601ac864804724d603b4594883f239903b610180b50186020423688e8808f28f41f840418686340c6f18da100924acc41c90cf1b1a112436284d7231233346b9815905b900f601e85f9008203b201ec03d008e032e2a286910caa41bc31a90c9256a349c30185ff0fb602f41018ef70531011e2fc8046807b17e40778af901de17e401e898f122500f6077803d000617e48648b1112fa12ac48980b515b617fc59a81a9019503be2ff803d000617e486486a716262bf459b84ab122e02d456e80cb0352263c4c040b5a19204e431a86910ca617e4125854706f202d4101829881db2cb43538b2a807b01a401e40cb870e488433c40418d52010201ec5f9007902062c5881d219d00f604089d28007000c07c8134800700f400186910cae03e482785f90c6218d42a940818d4e273a023c9170d4e244a01ec0f90d22195400185f922ca00f459680418d662d0201ec0f90d22195400185f922ca1a9c3548b2a8007432401e80030d2203e432a804122ca208c58440418fce2baa01ec00301f200f43488657209e195454a9165139100f600180f90d22195401e80411f7e4732020c0f9219217e434886550006180c01e8135093e473482d84db0ada494406b83b9021223d471e403d8bfe180c348865701f2413c32a863522ca010401e8891057a217c0658a7f1f71010607c86910caa459431a85ff0c06195c82786690bf2092c09a81c3057a217c17c887c807b180c09d80790406433c39080c28007000c01e80fb008243244a280ed11f90106261803d01f6000c348865701f2413c2fc90c90c0617fc02380ed0081011e2618935106a17c201ec0030d22195c07c904f2192270430185ff135e20d44e6400380061a4432b80f9209e)) (q (ReplayFast.packedGroup 6 0x2b45e881ef176a1bec5c540b58cc224ca022c11116b601145a740ab83f602d408a80aa822f198c33083ff0c09044e331866507e63c4205ac0b517c22d5c33283ff13ee02345f183e317d102d633186610cca199c08a80b5022e02b205acb57016a0794000811307f202341f48be882272fb4331864f0c9a19845398be307ae212a05ac0b5022a044a05ac1e5016a2d5c0008be300760f74046806f0bf61b1c5f4876719122fac7e98bdf0232182c5e48f9f058e2e3208ccbe916ae2f9427484e71719044e33186610cca199c0898117811208ac1c28933011904560218a668227010c34b8363015b198c33086650cce02241158387015902d6331866107f202d2088c03b00722eb2084cbfd07c63012021c2030212010a086c3e516c5042e2d38d788213080409c40ab8cce198400a86a7015504163568d628087010c08186610402080c0fb8b57175200e46b1810316ae2e740aa86b100d9010e3328667023a040c34a86970cc21a4c6b181050402010a082c6650cce1f7a081c6670cc61984013c0271ac504061ac8b7681ff198433389572406257a07ec6610cce043c00d852d0c4e02aa058cb5116ba17345b2408d88620234058800313b503d67408c790b460b22079c22104e503c628891cc81df2ce44a8924b13e103b659c918b149a492c42e4047869a011c1a283471b0903ae2e68e0c8147151c1354075a13a1a2c8e5851705e2028c09c887305ae07c419f81fd127e01d2051c6ad021e497403f868e80e7028c03940e78146317a072c0a31ffd037e05192de81af028c96040cb81463c1a00cc0a30031030e0518eec80c30adc030846f181a280a060c7530f4e04fc1478314817b1a9c05c40af815e376a05ccb2101721ab459140b980061c2a05ac5db0c0902ce35d82b11f5d0296356918b24ba1f8415340a381461a94356887081470294051883d10e1029635580a3106e20f4051c00310d61a9c43c409b8d4e2a32018c4b7096612d401280c10061021e34580690d5e021a04cc333148d025e49b8a6102f62b52048c36d240d02261d181ba810342746b1404f8e1a472a012c02f0c3a16ac0124049811e020a012c215010500862a291ca803b007408c400b804a0a5414b80210016024401883751871002e005809b0cca012426a8a1080931874012865b0c2a023c0108295052e00c4614837d0792089a010c00b0c3a015c02a804f184e0084754854b15de114420a82e68043002c012805700aa187432d804f010239c40248021096202242f6860f186e0f141e1881a8113009400580570cb604440408c270092008406b80971cda022204bc49f0c3a183c8a981aa8017187404d8c3518720094005865b096207fc30e8e6d0c1e07e482a4089a5da13fa041c61108ea1852040c61d1ca5017e30e8cde8017009414a829701361874005823d0062017c012829501361874005823d03a1002e012865b00d202047b3800a8103009414a81d1004a0a5414b803100bf1a1c25887ce809b0a844e44025809a12c402f905510b216a4343866509f602e41e18025073a3d1452b8d2480bf013442c85a90b3a026c258905500be016418080250101017e026905509621874343809b0cca08f402f8025073a349202fc84705fe017a040c27f047606ba02fc04d0c3a1a1c04d84b10cca08f469282ef04fe0aec02990cf09b90136026868700d221642d585a9010209fc04d84b10cca08ec66c8d25022a017a040c107003a013425f8687012d017e30e823b03e631bc73d8118809b0bdc84f401d804a0074034811d09aa0a5c034811d0cca0ae43438ea5097a3a0a012c68707ea3a9200ec2f504c2007401580250d0e3a940ca847725b9011e6ee8df506923622021cb7d0d3d00f6335866f1631000e1848002805b00f401640418962415427d884109f100f60f9811d251629ea016d0eb0239000e034802d139200f401680430bfa01044e68595219227046ce8003019643444de81df13690106353804080870104353802d1b3a17fc01689af139200b44e690c9138200f40658835152901060348041005a3672020c02d008201a42ff89ca808301a4020802d1391010601e8595008200b400180cb016a26e40ef89b0808300b48648069137d00b6864802d009a011c30185ff008210c45878ae7070a010c31a898f128224044b84043a19200b45848041808e013401686030862010428191cd01da04e2020c603008e01342fc90c90086010483f80812399010601680470bfe010c579803d0c0610c41dc804d008238b43b780b52399010e01e802d0c0610c41dc85ff00860a1c023804d000621bc02f880d010634248cb8635027202044c785470132080c0fe807906c225ec3ed84831975020e01685ff1676180c02685f9219241fc040808880bf0134020802d0bf24324716907f010226b471b4043808e0104016803d0d22194c2fc90c905e6283c50386030bfe10c450e80e70a060e140218e2d1402419c8548126808f010401686910caa17e486480470c0610c2023d06f20d615b40f0881507ae011c24f80a520ce017c0758c7280bf017c1f483e518e1017e71a83eb18c50136020802d05361a4432a85f92192180c218804d20de136c40a906b201a011c24f81e10ada07cc1e880a4809b00b430184312192056c0168603086217fc020829b0006013431a811d0145) (ReplayFast.packedGroup 6 0x1134033822d0bae2f2c5c18f011d9e3c3201fc01b07d60f5c33186610c0a2ecc2e383e107d60f9c1eb8d570e4a1b545fd86630cca0e9c210912717fe338c5b9401b800e010c5ec8b5500361b3438c803f02aa010c5ed8fbb173500fe01f800700862f645aa8011176a006c36386f50cca199c03182df040e01548c48b931faa2e2a031c6650cce047402186950cc22f44029c3071a2d00fe021835916f5006e79e804307d62f6a008c01b000e004401f804317b2198c34b86610d2618140f781e507ae2f9c5d89015021e1b3c7288741179a08dc121821b04e60d0c029403f83de00fa029c6630cc2199c04480ff008b06f49228086807f079400d8011007e394432786930472184201fc6630cc218141eb8043021e2f445d4803f008a086410d8e5f1791011680a86cf0e82010c5e880450d6209ea01fc6630cc218140878ba900862f441eb803f021e0116021863d17a100fe80a86d10f1a1b3c3a080390cc61984333918b167206a413a827b016e303a008c00716c2010c5aa801b0c9e1a5c34981ef03ca2d5c5a7810f1ca22d4c11b821b007e2d941338010807f198c330863b130625ec07e897c8037001c02186630d2e198433286930cce00fc00d804516c217842ee85fb03de07945ae8b65011a2d5c11f8b4f07b218ec0818b5b231600540eb8053053e112480840458036086401f80070bc217742fd81ef03ca02340318045180e2f9c124834f18890116330866707c230045f182490c7631141a18014803717840038045007e17742fd81ef03ca0234031801b18020f8460340639d922ec200dc08d0cc6193c332869300362ff41ee8bf91dce0e9c36484210daa449c5b88d150c1d006e33186610cce0f8431d801b17c5011601f80070cc619843338b610bba07bc0f28b6516ae2d3c31d801b8262006c925403f800e010c5ec8b550bc22f5c1f0800f8bf60232003c00f000e125c6bd400f807e001c1eb800f015601145d983ff07f22fec039806d178607bc5f48063020501b601c804317b601bc5ff86cb00ba09145998c0b1fa6302423180ca808b001c022806d0c9a198432885fb09f601fc141406d87f2001a031c1ef027101166bd800f000e3f0c3278693093a344c0bc8e4b0c2100fe0078045007e171c7d5800707f2011401f85c70c9e1a4c05881ef16ae043c7288610808b193c349846908de183a01fc00707f20ffc055800f07ae010c34b86610cce17ec7d58b65008a07bc5ab836305c9001e00780ab0086198c330808d0c0a171c0038b5516c62d3c01f8b5b07b62d7423585db0bc22d945a88d571e6a1c945a3877b01b2370c2518b5f08421c6a01fcb4f16c6010c5aa86950cc61a5c3328693074e10f42108671047e2d1c0369127092a126c36b8d070e4e034c6ab826516a1001e055808d007e001c5d983e9175a044c02b8100800f198c33080ab008618142e3803f0bc2018c0898ce300ae0d640038b7a80c702343318661015618142e3803f0bb6178403183e901522eec0e78d5680c701740218bdb18162f0c124809d1e6a1c9c5b98dc318061184065403f811a010c3318665012a02b4031400f801e17ec01f407387ae171c5b18bff07fe00e45fd806f06ce1b1c3b38edf077a119460585dd178606247fe403f80e602ac02186630cca023404a803f16c6018e5ed8bff07ba2fec1d3843d0842025c5b9403f811a010c3318665015a2d545ac8b5d048e018c1ed8b5b074e10b421e842116be2d1c22e803f04421f8a056c08d0086198c33283e907c62fdc5eb83a7087a10845b7809784423cba04acb4f175e0f8c5d940738156198c33283f9011a01cc5a78bb307d22eb41b68f47020101ce007866307f202342f085db08d6171c3328073012a128c1d380d9012e02a60218b5507d22f5204ac08d001e171c021809516aa2f745da83e921222f5476f843d0d8e3fbc5b540958842003c04685c70d2a198c3328693012a113c1e48359000e3d1c04bc09707d22d4479a8b46800f2de479a8006812f2eec79a8b6c812b02346e18ce3012a2eec1f48b50812b171c0c48d2f0e4a3b7c3bd86c71dce2d6c5b2871b16bd01ce021800f07f2176c2f085c717b62fd46058bc3048e424479a8ec516e6370c601846101ce2e42036c08d0cca03c44d3400f801e344c6bd404596b62d745a78b3316a1003e08b80430cc61a5c330860506be24cc05580450cc6198430283d707f202a403980430d2e0d7c1ac800f00da2d6c5a68b59169e02b48898b5703de2d4404a873d0e4e1bec5a54095848e3e3c0798219146a2d1a036c6610cc618141eb806f0d9a1b3c38c874100da2eac5cb83490dbe1f42036c6630cc218141eb806f0d8e3b7c021869706be01b45d08b9f015a2e740f78b990df62e22036c6630cc218141eb806f0d9e1d0436687190d8e1bd41fc806d17de2fc4056836717be07bc5dc8095048a035c0718b8f01860494617845d172a2fcc297817702a501b633186610cca091c1a4901d0306465407981550af2143c036831d012e13142d781d480e72ecc5b18bf517fe2e8c123806f01be1b3c232845d0e82302c6018def0c162f3a036cbef16da40747c78155043245a2007c04516ee2e045c18b7f16ea2d245c38247069201cc622806d08ba08641108155170a003c00340a980861a5c1af80ab17aa2d545ed8bd3174e02a43638edf016a))) (q (q (ReplayFast.packedGroup 6 0x33b449092b51822456c24d906f181a0042006c093065e003406f80b1224200de01e801b0d4e466c02984ab0d6e013426580a50f1e1fa43a986a3062218941048d8a803300f403f806d00be473c14684ab0142427c06f8069124a00dc02984cb13e21e3c0d481a7034a1e6c36084ef09da049405e80d70b320062073c74b0f2e19e48e840718c02001a025c1a919b6012a024c00700e223b402440db84fa29542b480da81cb00dc07d802481c702cc2c540e18006028206fc0f9000633b4050403981d63862015c0b70072098c00880630056343a06dc5471dfd02361f7808c81b30fb404640d7876a023206ac3d90119034e1ef808c81970f8c04640c987d20232061c3db011902f61dc808c8177147c2bb40b98a3e054a008c539002102de20c8010816b159c00840b38ac60042058c53d0021015e25c8010803b015c00e4023821e008a057c08d06520c4c193913713bd02b68f0929b0b6e1e6432391ea800f001c47340ab800e03b2054c0071879029600380ee8143001c6b1403d800e00f2038c00700e102760038282812f001c2684095800e0bea049c0070b11023e003924a8113001c43b4087800e0aba041c00704150206003881880ff001c43a407d800e2c5203ac00715bd01ce003895080df001c4c1406d800e261a033c0071689017e0038a5080bb001c58c4055800e28b2026c0071499012600389e4806f001c4ec4031800e28a2012c00712a9006e00388c0802f12cc0084007a13a1cec00b92b5002e001c00d84851af1006e00d82ef0c6a01d43ee874500d20bac0d1803100360bbc00b80250a8a1f6c01ac8bf0271006e00b801b004b180401a40178c261cec35286ad006a293c01b801703463b1c295802506a6102484e829112a60cec672801118322c5a01bc52b004a01d43ee87450d5a293c79280f912360bd409a40178c02005a01ac0071af100c601280db1e423672017c7c9002100960878036800f001c08785a6800f0174345802f006a001c32c865d096a12cc2d380750fba1f043a2803105d6068c2dc85b306fe191c024861d004a020c04780af1bb601541508c83238d012603485a700ea1f743e0802f00620bac0d185b30c8e1d1401a805d10520132018c035000e00bc02e84b3096a196430e8049006100968358024800f00d4017805f05d6153402e8321000d017e02e803500be068c01a81bd00ea1f743e085b906fe41bc0de80750fba1f042d986470e8a01a402640358b4e3b1c03a87dd0f8200bc02e868b213a019c3fa81a305d600d48e54067898200be345909f00ba00bc39d406589ea004201fc31b0a9e00fa02ec05d0671018e299801080bb4274296810f00ea1f7439c852a80b30e0404640538a06023201dc2df0c6a427a007c385001d00562818014805f188c2a3802e803f007c01d404b83520a9a022cc6101261642021ca6d0d4e29ba003c007142100fe0038f908077001c7eb402f800e3a32014c0031501006e39d8017021606cc08580170036012c01d80291bf6228c05d80c909464ad2014c02f005207a201dc01b032e005a00dc68b2396001c00b810b036606e40df909d007e00ec034868b0a8a170c2de85f70e1a1a24375801a807f42740858017007e0e540dc81330dd63b8a01fc017034600dc034868b0e76320c38680f900fe029201dd09d0d16472c6638516802f4274085803b063605b400b403b8216035401b8069011a1a2c070865e80731504008403780d21a941714035800e49b2019c3850119006e64d8064802348fc53b80bd00210056868808c80270e1c77d86788023000c58f86a50171001e0198205000d00261f2808c800f001c00880530011004600986610209002601b86c7000e004400d8009002a004c0218207011a17ec01a810317ce18ec5f68001048a01740728beb1fa62f7c8958b8c806f002479e8014806b3cf401a80430d2e47d201ac6cd0ea2068c33186610cce1ad401a808905ca41dc3e3874d006e00e4174828706b20a9201cc10f008900de333866113461a9c05040358c7a2f9a009c0130067010c53391ac8027006c00380110012005400982451e7a1b3c3a082790d561ac43308b4480272f045cc8013006600ec01a8bbb16d2345479e8bc3177e1b442c184551fe900ce03786cf0da21d043c687d10fa62ee45e2803305ea3d3c5e3824908b6037a019c6610101004e5cc808d00861a5c1a1830706be004c03786cf0da21d043c690810fa62f1c5e285fb1fa5004e33186650cce00cc01b803b006a00e45bc8bbb16d22e9408f811d002602cc52d8826802b00fc02186610cce016400a8b5680b3016400380538d2a19840294059800e00fc1ac8b490cca199c08e866116c6491403e401594ce005201fc007003618f45b040098036004400386630cc20f5c0048b6116a200fc5ad8063169e18142e38f35168e338c02c406387ae198c3328009007e2d6c0038b6123ee0db402ccb5d07be2d8a01fc007001204345b04009800e002401f8d59180900fe003800907ae04243318665074e001c0088bc100361a54349836d19c647dc7c58b71076e2ec2004c3d700360044331866507ce0f840048bbb177a0e9c67189f703f210845b48ba5178e092431d872280130f841f583e707ae001c3318661007e18142e38bfb0d2a198c33286930cce0e9c0eb91f700b227dc017836f0012) (ReplayFast.packedGroup 6 0x3c3c0064045803211f4022800e802f02140f880168097014c00e4009807a283c17089be8007000c0048e251c4e035470f40098012388c0618e1c801300240698e1a808700fc09c4003800602ba011c003004501060019266800f214c003403f861a001a01ec003008500ee00180cc8073000c46540378006233a01ac003134100c600189a4805f000c546402d800627d2015c00313f100a60018a8a8017000c54840058d562d02000c00300160014034800105c2467a002c00b0002043c00286ab0015009630d805a8017001c2fc80072192000c005801b004a00040878043005238ec05e8003013500a600190a920fe0f4c7248e47060a1a82005c0070006006c0128a910bfe2a2c0138043017a38ec928800b1c6600cc8ca4027a192001a012c01b000e4324001804300a646540088591001d00060038603000e17e40038e11005200040128c4e8003000c01481f1000207f46cf802b057e009c1e98305153d00ae014802b005e384c1298dff0e523a1c01880cf0406377c01689d11991009e00390cb004d00c61e984e1025a34da017c4790c6d00b6045802700f2419c01683d10592453c07a8617045e30b2016d0cb000d00ae003802701a2432c1e94029800e38242ff80031c22030c70180451501009e7088013004e382406580c3189e380c6fe8077040633240f881fd056e377c0008d9f082e384a013c0070026009c62790c90245009e00380131c2200960648e0321924942005c011001649441bb40218006467a00fc691000d007600191948037180c00340198bfe001a00bcc1f0586315a001c003000d00560008ab3007213942718d32802717e40034011800e000c2a28a80801f00a4003400d82f202ea003d09f0022001c007801723960034070906f256a331c01e8921085a007a007c00723961514005804101c2004c402400d801a1804012400d800e00342428604801b001c07089212395001e034800723320032003c093001a1a9c015829b213e474410b802100223acc00a802d000e00940d4800f01590056006909f2396005435380111d66043c02a802b0536008410b91d1051202c400e803d00ba006416984ab0aa227c4265858d034606a43ca847d000e1dd407b85f706fe025406c4015801a1a9c015829b213e018c8e891cb042e008475992af0e961c3c3cb8015012e32b400e801b095600dc0738034802b151c00a805d0b16154444b80b2802733dc024400da396004c84f80270522427c02680a300d2462c2a380df23a201cc017810f21a20034016c02d0e861e3c3fc929b03460dfc07b400da13e00c48e8806701c60032017c61f009a028c06f8f250e86005403e802f005b12b4060401581be3c943a58797095600542654027802601a484f91d1005a013401f807d000e462c144803b004e00444928053014900ee25580df1e4a1d2c3cb90d100661332016c00700d2462c84f80df23a201340169073007602cc0b090d1006500b684f8547004a00b403280b3009d00b684f91d10a8e013403484ad224201cc09f918b01be148c53587a9021e1d1c008802c802701a484f80110142427c8e5806d0c8e19148c5801301be474403a804b03460a943a58797099a249402c406d8026472c03681a30097427c0708041231618d42f5804b0c02325407b406da31601b4144804c80db01d48e8806f2316004c84f91cb01be019c15287430e961c3c036807d003a01346568291042d01b625586750d81004e84f80df23a201d4003808700c601a48c5808f002647841d840638022427a02bc053017a382a01bc0fb006d013e02b88a900c500be2ce80b7005e3f3c1318227033a013a02fc7770e95016e05b882a809f015c03d4013870e0a948f0874b0f2e004a020c30701c100d60388058804303948e7401d8162038a008c98f01c1002e01a801d0042013c84f800b093e151401286830fb1002e005801d0141002e2a5801d213e002c8e5858b1de203a44c780c501b6004455c4035a56a0102010c13d003a427c00e80a1060e007402780a10042472c2c882d70069008600e8020809f00740208caf0bf6009484f402d805a001a020c01d239500b6047918b23d200c200ec02d0c0617e400e402d8bfe19fc30190eb005a0104048402da196180c034867f244e17e40164041896219fc27c88990cfe43ac30185f92515007633f80408017002c2ff800b185230e423b804f073617dc7cc400b80d20bdc01082f720a60074083800b213e0c6c8e5870d1476304492280b31e4e02e40b8401da0a6016c00e900680b7002c087900718720dfc1b6805b014e3baa02dc007219a020c3958080809701d4039808914ca01ba015c02b23950126024858a805700ac84f40498fb602ea01bc4ab09990096070898f00d2027406f80ab00d20274012919a8057331c070402581be001c070898f0b2a00940258eb2804b03844c780070b2a037c087804901c2263c06f82870d4e20bc0d4806c8023385c0bc801108e600948fa835700b6106a012c0d10d363a6a008c179013241ec224817920f624a41928551002202cc8cd80a9042e024c09f868d0f5a1d5c0af91d080231544192817920f624a405d80a90022009402e8019256a005c04f906f085a2482008c0a9007a037c008803723a1007e2d1802b04c617dc32a865d002e007a01ec92501c1004600b80b101c2)) (q (ReplayFast.packedGroup 4 0xa401580310b2a0a1c6cd837f0066135c00e400d801200f400580bd0019002e004800500261a9c005400d801a07c4001800101ba007c3298009007a004c40580050d4e00ac0088f0f08de11b404280148023066c251804900490036004800502721a9c01b40098d6a0016034800d000a008c01380090022012c01d8aed0406010a008c069000a008c007801f0ca61954013800900060004009880b001a00440b784d70fb604e41018a53117e07f4210843b00c200ec576804709ce29046908c991a3e347468d82550e4500160078013002e00140064017804e0034010802700060004009880b002e00b40068e0b00962c5c196803b1be900b65078057140d005e00f86550006000400980271016003400c801109ae13642c587db06fe03e400b8a1d00a2283c88e80bd12b222e4820813914a601e40fe8203046a120c0234017804e003400b8021817a28e200bc0690042004400f865509b203e426b837f001a000c8d187490d561dd448d80c7011900360018001002601a4017802d006a0034013801f101600f432a80bd1c16014c00e80390022135c26c813906fe03e403587ff00be0232006c0690046004c016802f00060004013880b001202f409c806b0076005a001c0270036001c23e801900260114007858f0b2241fc00880b10006) (ReplayFast.packedGroup 1 0x8200fc00d8007004e003c004803d000a000c000801900d2007c32a8669001a02fc067819b0b1602d4257800b0d4e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29019 : (runProg 6 (evenMask 217) (s29019,get4 s29019 0) p29019).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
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
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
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
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h8 h12 h15 h64 h75 h80 h84 h93 h108 h116 h117 h120 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u52 := (R u116 Z2666 116)
  have u53 := (R u117 Z2719 117)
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
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s29019 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4046 u12 12) u127 127),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u116 (R u84 Z1014 84) 116),(R Z5461 u120 120),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z1857,Z6650,Z1857,Z1857⟩,⟨(R u116 (R u84 Z2708 84) 116),Z7742,(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩⟩,⟨⟨Z189,(R (R Z4737 u12 12) u93 93),Z189,Z189⟩,⟨Z1222,(R Z5635 u120 120),Z1222,Z1222⟩,⟨Z2038,Z6889,Z2038,Z2038⟩,(R u121 Z3048 121)⟩,⟨⟨(R Z464 u12 12),(R Z4881 u12 12),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R u84 Z1434 84),(R (R Z5787 u120 120) u127 127),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2243,(R Z7133 u108 108),Z2243,Z2243⟩,Z3441⟩,⟨⟨(R (R Z782 u8 8) u15 15),(R Z5306 u127 127),(R (R Z782 u8 8) u15 15),(R (R Z782 u8 8) u15 15)⟩,⟨Z1723,Z6138,Z1723,Z1723⟩,⟨(R u64 Z2464 64),(R Z7392 u108 108),(R u64 Z2464 64),(R u64 Z2464 64)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4340,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1088,(R Z5498 u127 127),Z1088,Z1088⟩,⟨Z1924,(R (R Z6760 u75 75) u108 108),Z1924,Z1924⟩,⟨(R u126 Z2816 126),Z7775,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z288,(R Z4786 u12 12),Z288,Z288⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5662 u127 127),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2078,(R Z6906 u75 75),Z2078,Z2078⟩,Z3231⟩,⟨⟨Z491,(R Z4963 u120 120),Z491,Z491⟩,⟨(R u126 Z1546 126),(R (R Z5836 u120 120) u127 127),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2310,(R (R Z7201 u75 75) u80 80),Z2310,Z2310⟩,Z3491⟩,⟨⟨Z859,(R Z5349 u120 120),Z859,Z859⟩,⟨Z1756,(R Z6318 u80 80),Z1756,Z1756⟩,⟨(R u121 Z2542 121),Z7530,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3727⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4469,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1129,(R (R Z5550 u93 93) u127 127),Z1129,Z1129⟩,⟨Z1966,Z6813,Z1966,Z1966⟩,⟨(R u57 Z2940 57),(R Z7829 u108 108),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4819 u12 12) u93 93),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1346,(R Z5695 u120 120),Z1346,Z1346⟩,⟨(R u121 Z2128 121),(R Z6978 u108 108),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3325⟩,⟨⟨(R Z620 u15 15),(R Z5026 u120 120),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R (R Z1605 u93 93) u127 127),(R (R Z5867 u120 120) u127 127),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u126 Z2382 126),(R Z7265 u75 75),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3550⟩,⟨⟨Z907,(R Z5389 u127 127),Z907,Z907⟩,⟨Z1791,Z6430,Z1791,Z1791⟩,⟨(R u116 Z2599 116),Z7598,(R u116 Z2599 116),(R u116 Z2599 116)⟩,Z3776⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4672 u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1169 71),Z5606,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1993 7),(R Z6859 u108 108),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R Z386 u80 80),(R Z4849 u12 12),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨Z1395,(R (R Z5751 u120 120) u127 127),Z1395,Z1395⟩,⟨Z2189,Z7061,Z2189,Z2189⟩,Z3384⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5248,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R Z1657 u80 80) u128 128),Z6010,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R Z2426 u15 15),Z7326,(R Z2426 u15 15),(R Z2426 u15 15)⟩,Z3633⟩,⟨⟨(R u84 Z997 84),(R Z5426 u93 93),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1825,Z6538,Z1825,Z1825⟩,⟨(R u116 Z2649 116),(R Z7693 u108 108),(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4116,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1023,Z5471,Z1023,Z1023⟩,⟨Z1871,(R Z6690 u108 108),Z1871,Z1871⟩,⟨(R u117 Z2758 117),Z7749,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4743 u12 12),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u57 Z1242 57),Z5641,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2047,Z6893,Z2047,Z2047⟩,(R Z3069 u127 127)⟩,⟨⟨Z476,(R Z4887 u12 12),Z476,Z476⟩,⟨(R u84 Z1438 84),(R Z5799 u120 120),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2248,(R Z7154 u108 108),Z2248,Z2248⟩,Z3449⟩,⟨⟨(R u1 Z814 1),Z5316,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1733,(R (R Z6174 u75 75) u80 80),Z1733,Z1733⟩,⟨(R (R Z2501 u108 108) u128 128),(R Z7446 u80 80),(R (R Z2501 u108 108) u128 128),(R (R Z2501 u108 108) u128 128)⟩,Z3692⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4368 u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1105,(R Z5506 u120 120),Z1105,Z1105⟩,⟨Z1937,Z6768,Z1937,Z1937⟩,⟨Z2832,(R Z7793 u108 108),Z2832,Z2832⟩⟩,⟨⟨Z294,(R Z4794 u12 12),Z294,Z294⟩,⟨Z1319,Z5670,Z1319,Z1319⟩,⟨(R Z2082 u120 120),Z6923,(R Z2082 u120 120),(R Z2082 u120 120)⟩,(R u64 (R u62 Z3267 62) 64)⟩,⟨⟨(R (R Z515 u12 12) u15 15),Z4984,(R (R Z515 u12 12) u15 15),(R (R Z515 u12 12) u15 15)⟩,⟨Z1557,(R Z5842 u127 127),Z1557,Z1557⟩,⟨Z2330,(R Z7238 u75 75),Z2330,Z2330⟩,Z3503⟩,⟨⟨Z882,Z5356,Z882,Z882⟩,⟨Z1760,Z6362,Z1760,Z1760⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7548 u108 108),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4548,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u7 Z1139 7),(R (R Z5576 u93 93) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1972,Z6833,Z1972,Z1972⟩,⟨(R u57 Z2947 57),(R Z7845 u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4828 u12 12),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1369,(R Z5701 u127 127),Z1369,Z1369⟩,⟨(R (R Z2157 u46 46) u58 58),Z6996,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3352⟩,⟨⟨Z632,Z5040,Z632,Z632⟩,⟨Z1614,Z5958,Z1614,Z1614⟩,⟨(R u126 Z2390 126),(R (R Z7283 u75 75) u108 108),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3568⟩,⟨⟨Z935,(R Z5402 u127 127),Z935,Z935⟩,⟨Z1805,Z6454,Z1805,Z1805⟩,⟨Z2626,Z7605,Z2626,Z2626⟩,Z3784⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4722 u120 120),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1175 71),Z5615,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2007 71),(R Z6865 u108 108),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3018⟩,⟨⟨(R u1 Z398 1),(R Z4861 u12 12),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1419 u12 12) u20 20),Z5759,(R (R Z1419 u12 12) u20 20),(R (R Z1419 u12 12) u20 20)⟩,⟨Z2200,(R Z7072 u80 80),Z2200,Z2200⟩,Z3390⟩,⟨⟨Z696,(R Z5257 u127 127),Z696,Z696⟩,⟨(R u1 Z1666 1),Z6050,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2432,(R Z7349 u108 108),Z2432,Z2432⟩,Z3644⟩,⟨⟨(R u84 Z1002 84),Z5431,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1833,(R Z6554 u108 108),Z1833,Z1833⟩,⟨Z2656,(R Z7701 u108 108),Z2656,Z2656⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4244 u120 120),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z1049 u53 53),Z5479,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R Z1894 u53 53),Z6732,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R (R u117 Z2767 117) u125 125),(R Z7759 u108 108),(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4748 u12 12) u120 120),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u121 Z1270 121),(R Z5646 u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2055 u8 8),(R Z6897 u108 108),(R Z2055 u8 8),(R Z2055 u8 8)⟩,(R (R Z3120 u108 108) u128 128)⟩,⟨⟨Z481,(R (R Z4893 u12 12) u127 127),Z481,Z481⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5808 u120 120),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2256,(R Z7176 u75 75),Z2256,Z2256⟩,Z3458⟩,⟨⟨(R u65 Z843 65),(R Z5324 u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1743,(R (R Z6218 u75 75) u108 108),Z1743,Z1743⟩,⟨(R (R (R Z2506 u80 80) u108 108) u128 128),(R Z7454 u80 80),(R (R (R Z2506 u80 80) u108 108) u128 128),(R (R (R Z2506 u80 80) u108 108) u128 128)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4421,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1114,(R Z5511 u93 93),Z1114,Z1114⟩,⟨Z1953,Z6773,Z1953,Z1953⟩,⟨(R Z2849 u53 53),Z7802,(R Z2849 u53 53),(R Z2849 u53 53)⟩⟩,⟨⟨Z298,(R Z4800 u12 12),Z298,Z298⟩,⟨Z1328,(R Z5677 u120 120),Z1328,Z1328⟩,⟨(R u121 Z2112 121),(R Z6934 u80 80),(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u64 (R u62 Z3277 62) 64)⟩,⟨⟨(R (R Z593 u75 75) u80 80),Z4992,(R (R Z593 u75 75) u80 80),(R (R Z593 u75 75) u80 80)⟩,⟨Z1571,(R (R Z5851 u120 120) u127 127),Z1571,Z1571⟩,⟨Z2339,(R Z7248 u75 75),Z2339,Z2339⟩,Z3519⟩,⟨⟨(R u84 Z892 84),(R Z5370 u120 120),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1764,Z6382,Z1764,Z1764⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z7589,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3752⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4620 u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1146 7),(R (R Z5586 u93 93) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1976,(R Z6844 u108 108),Z1976,Z1976⟩,(R u121 Z2952 121)⟩,⟨⟨(R u71 Z332 71),(R Z4838 u12 12),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1378,(R Z5714 u120 120),Z1378,Z1378⟩,⟨Z2169,(R Z7005 u108 108),Z2169,Z2169⟩,Z3359⟩,⟨⟨(R Z650 u93 93),(R Z5054 u120 120),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u64 Z1626 64),Z5978,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨Z2401,(R Z7293 u80 80),Z2401,Z2401⟩,Z3585⟩,⟨⟨(R Z942 u20 20),Z5410,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1815,Z6494,Z1815,Z1815⟩,⟨(R Z2634 u52 52),(R Z7623 u108 108),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3830⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),(R (R Z4727 u120 120) u127 127),(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨Z1197,Z5625,Z1197,Z1197⟩,⟨(R u71 Z2016 71),Z6875,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u65 Z422 65),(R Z4866 u12 12),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1426,(R Z5773 u127 127),Z1426,Z1426⟩,⟨Z2226,(R Z7091 u108 108),Z2226,Z2226⟩,Z3415⟩,⟨⟨(R Z702 u80 80),(R Z5282 u120 120),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R u65 Z1694 65),Z6082,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2450 u127 127),Z7359,(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3651⟩,⟨⟨(R u116 (R u84 Z1006 84) 116),Z5437,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R Z1843 u52 52),Z6574,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨Z2665,(R Z7729 u108 108),Z2665,Z2665⟩,(R Z3984 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4308,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1076,Z5492,Z1076,Z1076⟩,⟨(R u117 Z1905 117),(R Z6748 u75 75),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u126 (R u117 Z2803 117) 126),Z7767,(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨(R Z269 u8 8),(R Z4772 u12 12),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R Z1282 u93 93),Z5655,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2067,(R (R Z6902 u75 75) u80 80),Z2067,Z2067⟩,(R u126 Z3207 126)⟩,⟨⟨Z487,(R (R Z4901 u12 12) u120 120),Z487,Z487⟩,⟨(R u126 Z1541 126),(R Z5816 u127 127),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2266 u12 12),(R Z7185 u75 75),(R Z2266 u12 12),(R Z2266 u12 12)⟩,Z3472⟩,⟨⟨(R u65 Z851 65),Z5341,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1750,(R Z6298 u80 80),Z1750,Z1750⟩,⟨(R Z2530 u53 53),(R Z7508 u108 108),(R Z2530 u53 53),(R Z2530 u53 53)⟩,Z3715⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4464,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1125,(R Z5519 u93 93),Z1125,Z1125⟩,⟨Z1961,Z6807,Z1961,Z1961⟩,⟨(R u64 Z2886 64),(R Z7814 u108 108),(R u64 Z2886 64),(R u64 Z2886 64)⟩⟩,⟨⟨(R (R (R u7 Z317 7) u8 8) u15 15),(R (R Z4810 u12 12) u120 120),(R (R (R u7 Z317 7) u8 8) u15 15),(R (R (R u7 Z317 7) u8 8) u15 15)⟩,⟨Z1338,(R Z5686 u127 127),Z1338,Z1338⟩,⟨(R u121 Z2121 121),Z6951,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3317⟩,⟨⟨(R (R (R Z597 u75 75) u80 80) u108 108),Z5012,(R (R (R Z597 u75 75) u80 80) u108 108),(R (R (R Z597 u75 75) u80 80) u108 108)⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z5860 u120 120),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R Z2346 u125 125),(R (R Z7253 u75 75) u108 108),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3545⟩,⟨⟨(R u84 Z903 84),(R Z5379 u120 120),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1773,Z6414,Z1773,Z1773⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z7593 u108 108),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3757⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4648 u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z1161 71),(R Z5595 u120 120),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1986 7),Z6851,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u71 Z364 71),(R Z4843 u12 12),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1390 u75 75),Z5741,(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨(R Z2185 u108 108),Z7056,(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3376⟩,⟨⟨Z654,(R Z5219 u120 120),Z654,Z654⟩,⟨Z1643,Z5994,Z1643,Z1643⟩,⟨Z2413,(R Z7299 u80 80),Z2413,Z2413⟩,Z3596⟩,⟨⟨(R u84 Z948 84),(R Z5417 u127 127),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1819,Z6514,Z1819,Z1819⟩,⟨(R u116 Z2644 116),(R Z7669 u108 108),(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3841⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z4731 u127 127),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R (R Z1207 u8 8) u20 20),Z5630,(R (R Z1207 u8 8) u20 20),(R (R Z1207 u8 8) u20 20)⟩,⟨(R u71 Z2022 71),Z6885,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u57 Z3032 57)⟩,⟨⟨Z440,(R (R Z4873 u12 12) u120 120),Z440,Z440⟩,⟨Z1430,(R Z5780 u120 120),Z1430,Z1430⟩,⟨(R (R Z2238 u75 75) u108 108),Z7118,(R (R Z2238 u75 75) u108 108),(R (R Z2238 u75 75) u108 108)⟩,Z3425⟩,⟨⟨(R u71 Z751 71),(R Z5297 u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1701 65),Z6118,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2454,(R Z7366 u108 108),Z2454,Z2454⟩,Z3661⟩,⟨⟨(R u84 Z1010 84),(R Z5442 u127 127),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u116 Z1850 116),Z6610,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u116 (R u84 Z2701 84) 116),Z7736,(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩,(R Z4002 u12 12)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4048 u12 12) u127 127),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u116 (R u84 Z1015 84) 116),Z5462,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R u116 Z1860 116),(R Z6658 u108 108),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u116 (R u84 Z2712 84) 116),Z7743,(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4738 u12 12),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1225 84),Z5636,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2041,Z6890,Z2041,Z2041⟩,(R u121 Z3058 121)⟩,⟨⟨Z469,(R (R Z4882 u12 12) u127 127),Z469,Z469⟩,⟨(R u84 Z1435 84),(R Z5788 u127 127),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2244,Z7136,Z2244,Z2244⟩,Z3443⟩,⟨⟨(R (R (R Z783 u8 8) u12 12) u15 15),(R Z5310 u120 120),(R (R (R Z783 u8 8) u12 12) u15 15),(R (R (R Z783 u8 8) u12 12) u15 15)⟩,⟨Z1724,Z6142,Z1724,Z1724⟩,⟨Z2472,(R Z7413 u80 80),Z2472,Z2472⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4344,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5500 u120 120),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1925,Z6765,Z1925,Z1925⟩,⟨(R u126 Z2818 126),Z7777,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z290,(R Z4787 u12 12),Z290,Z290⟩,⟨(R (R Z1311 u30 30) u58 58),Z5663,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R Z2079 u120 120),Z6918,(R Z2079 u120 120),(R Z2079 u120 120)⟩,(R Z3237 u61 61)⟩,⟨⟨Z492,(R Z4965 u127 127),Z492,Z492⟩,⟨(R Z1547 u93 93),(R Z5837 u127 127),(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z7217 u75 75),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3498⟩,⟨⟨Z864,Z5350,Z864,Z864⟩,⟨Z1757,(R (R Z6334 u80 80) u108 108),Z1757,Z1757⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7531,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3729⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4485,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u7 Z1132 7),(R (R Z5556 u93 93) u120 120),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1968,(R Z6814 u108 108),Z1968,Z1968⟩,⟨(R u57 Z2941 57),Z7836,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4823 u12 12) u93 93) u120 120),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1347,Z5696,Z1347,Z1347⟩,⟨Z2136,(R Z6988 u108 108),Z2136,Z2136⟩,Z3326⟩,⟨⟨(R Z621 u15 15),Z5027,(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1606,(R Z5868 u127 127),Z1606,Z1606⟩,⟨(R u126 Z2384 126),(R (R Z7268 u75 75) u108 108),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3563⟩,⟨⟨Z909,(R Z5394 u120 120),Z909,Z909⟩,⟨Z1796,(R Z6434 u108 108),Z1796,Z1796⟩,⟨(R u116 Z2602 116),Z7599,(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3780⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4684 u120 120),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1171 71),Z5609,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1995 7),Z6860,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨Z387,(R Z4852 u12 12),Z387,Z387⟩,⟨Z1398,(R Z5752 u127 127),Z1398,Z1398⟩,⟨Z2194,(R Z7064 u108 108),Z2194,Z2194⟩,Z3385⟩,⟨⟨Z683,Z5251,Z683,Z683⟩,⟨(R (R Z1658 u80 80) u128 128),(R Z6014 u108 108),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨Z2428,(R Z7328 u108 108),Z2428,Z2428⟩,Z3635⟩,⟨⟨(R u84 Z998 84),(R (R Z5428 u93 93) u120 120),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1827,Z6542,Z1827,Z1827⟩,⟨Z2651,Z7696,Z2651,Z2651⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4120 u127 127),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1024,(R Z5472 u127 127),Z1024,Z1024⟩,⟨Z1873,(R Z6698 u108 108),Z1873,Z1873⟩,⟨(R u117 Z2761 117),(R Z7750 u108 108),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4744 u12 12),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u57 Z1244 57),(R Z5642 u127 127),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2052 u8 8),Z6894,(R Z2052 u8 8),(R Z2052 u8 8)⟩,Z3071⟩,⟨⟨Z478,(R (R Z4888 u12 12) u127 127),Z478,Z478⟩,⟨Z1439,Z5800,Z1439,Z1439⟩,⟨Z2250,Z7158,Z2250,Z2250⟩,Z3451⟩,⟨⟨(R u1 Z817 1),Z5317,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1734,(R Z6190 u75 75),Z1734,Z1734⟩,⟨(R (R (R Z2503 u80 80) u108 108) u128 128),(R (R Z7449 u80 80) u108 108),(R (R (R Z2503 u80 80) u108 108) u128 128),(R (R (R Z2503 u80 80) u108 108) u128 128)⟩,Z3694⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4372 u93 93),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1107,(R (R Z5507 u120 120) u127 127),Z1107,Z1107⟩,⟨(R (R Z1949 u46 46) u54 54),Z6769,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2834,Z7798,Z2834,Z2834⟩⟩,⟨⟨Z295,(R (R Z4796 u12 12) u120 120),Z295,Z295⟩,⟨Z1320,(R Z5671 u127 127),Z1320,Z1320⟩,⟨(R u57 Z2086 57),Z6924,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u64 (R u62 Z3268 62) 64)⟩,⟨⟨(R Z517 u12 12),(R Z4988 u120 120),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1558,(R Z5844 u120 120),Z1558,Z1558⟩,⟨Z2332,(R Z7239 u75 75),Z2332,Z2332⟩,Z3505⟩,⟨⟨(R Z885 u20 20),(R Z5360 u120 120),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1761,Z6366,Z1761,Z1761⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7568,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4584,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u7 Z1141 7),(R (R Z5580 u93 93) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1973,Z6840,Z1973,Z1973⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R u71 Z329 71),(R (R Z4835 u12 12) u120 120),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1372,(R Z5705 u120 120),Z1372,Z1372⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z6997 u108 108),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3353⟩,⟨⟨(R Z646 u93 93),(R Z5044 u120 120),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u64 Z1616 64),(R Z5962 u75 75),(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R u126 Z2391 126),(R Z7286 u75 75),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3569⟩,⟨⟨(R Z938 u20 20),(R Z5405 u120 120),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1808,Z6466,Z1808,Z1808⟩,⟨Z2629,Z7607,Z2629,Z2629⟩,Z3786⟩⟩,⟨⟨⟨Z141,(R Z4723 u120 120),Z141,Z141⟩,⟨Z1182,(R Z5616 u127 127),Z1182,Z1182⟩,⟨(R u71 Z2010 71),Z6866,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u57 Z3019 57)⟩,⟨⟨Z410,(R Z4862 u12 12),Z410,Z410⟩,⟨Z1421,(R Z5760 u127 127),Z1421,Z1421⟩,⟨Z2207,(R Z7073 u80 80),Z2207,Z2207⟩,Z3410⟩,⟨⟨(R Z699 u80 80),Z5270,(R Z699 u80 80),(R Z699 u80 80)⟩,⟨(R u1 Z1672 1),Z6058,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2434,Z7355,Z2434,Z2434⟩,Z3645⟩,⟨⟨(R u116 (R u84 Z1003 84) 116),Z5432,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1836,Z6558,Z1836,Z1836⟩,⟨Z2657,Z7705,Z2657,Z2657⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4248,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u117 Z1053 117),(R Z5480 u127 127),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R Z1897 u53 53),Z6738,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R (R u117 Z2769 117) u125 125),Z7762,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨Z247,(R Z4749 u12 12),Z247,Z247⟩,⟨(R u121 Z1271 121),(R Z5650 u120 120),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2057,Z6898,Z2057,Z2057⟩,(R u126 Z3204 126)⟩,⟨⟨Z482,(R (R Z4895 u12 12) u120 120),Z482,Z482⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5810 u127 127),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2259,(R Z7177 u75 75),Z2259,Z2259⟩,Z3469⟩,⟨⟨(R u65 Z845 65),Z5325,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1744,Z6250,Z1744,Z1744⟩,⟨Z2507,(R (R Z7457 u80 80) u108 108),Z2507,Z2507⟩,Z3710⟩⟩,⟨⟨⟨Z35,Z4441,Z35,Z35⟩,⟨Z1121,(R Z5515 u93 93),Z1121,Z1121⟩,⟨Z1954,(R Z6775 u108 108),Z1954,Z1954⟩,⟨(R u117 Z2863 117),(R Z7808 u108 108),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4801 u12 12),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1331,Z5678,Z1331,Z1331⟩,⟨(R u121 Z2115 121),(R Z6936 u80 80),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u64 (R u62 Z3278 62) 64)⟩,⟨⟨(R (R (R Z594 u75 75) u80 80) u108 108),Z5000,(R (R (R Z594 u75 75) u80 80) u108 108),(R (R (R Z594 u75 75) u80 80) u108 108)⟩,⟨Z1584,(R Z5852 u127 127),Z1584,Z1584⟩,⟨(R Z2342 u125 125),(R Z7250 u75 75),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3524⟩,⟨⟨(R u84 Z894 84),Z5371,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1765,(R Z6386 u108 108),Z1765,Z1765⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z7590,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3753⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4624,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1148 7),Z5588,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1977,Z6847,Z1977,Z1977⟩,(R u121 Z2955 121)⟩,⟨⟨(R u71 Z333 71),(R Z4839 u12 12),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1385,Z5715,Z1385,Z1385⟩,⟨Z2171,(R Z7031 u108 108),Z2171,Z2171⟩,Z3372⟩,⟨⟨(R Z651 u93 93),(R (R Z5055 u120 120) u127 127),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1633,Z5982,Z1633,Z1633⟩,⟨Z2402,(R Z7295 u80 80),Z2402,Z2402⟩,Z3589⟩,⟨⟨Z943,(R Z5411 u127 127),Z943,Z943⟩,⟨Z1816,Z6498,Z1816,Z1816⟩,⟨(R Z2637 u52 52),(R Z7639 u108 108),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3833⟩⟩,⟨⟨⟨(R (R (R Z166 u8 8) u12 12) u20 20),(R (R Z4728 u120 120) u127 127),(R (R (R Z166 u8 8) u12 12) u20 20),(R (R (R Z166 u8 8) u12 12) u20 20)⟩,⟨(R (R Z1203 u8 8) u20 20),Z5626,(R (R Z1203 u8 8) u20 20),(R (R Z1203 u8 8) u20 20)⟩,⟨(R u71 Z2018 71),(R Z6878 u108 108),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u57 Z3029 57)⟩,⟨⟨(R u65 Z430 65),(R (R Z4867 u12 12) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1427,(R Z5776 u120 120),Z1427,Z1427⟩,⟨Z2232,Z7097,Z2232,Z2232⟩,Z3420⟩,⟨⟨(R Z704 u80 80),Z5283,(R Z704 u80 80),(R Z704 u80 80)⟩,⟨(R u65 Z1695 65),(R Z6086 u108 108),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2451 u127 127),Z7361,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3653⟩,⟨⟨(R u84 Z1007 84),Z5438,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1845,Z6578,Z1845,Z1845⟩,⟨(R u116 Z2694 116),Z7733,(R u116 Z2694 116),(R u116 Z2694 116)⟩,(R Z3988 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4328,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1077,(R Z5493 u127 127),Z1077,Z1077⟩,⟨(R u117 Z1911 117),(R Z6750 u75 75),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u126 (R u117 Z2806 117) 126),Z7769,(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨(R Z270 u8 8),(R Z4774 u12 12),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1288,Z5656,Z1288,Z1288⟩,⟨Z2071,(R Z6903 u75 75),Z2071,Z2071⟩,(R u126 Z3208 126)⟩,⟨⟨Z488,(R (R (R Z4902 u12 12) u120 120) u127 127),Z488,Z488⟩,⟨(R u126 Z1542 126),(R Z5820 u120 120),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2267 u12 12),(R (R Z7188 u75 75) u80 80),(R Z2267 u12 12),(R Z2267 u12 12)⟩,Z3473⟩,⟨⟨(R u65 Z853 65),Z5342,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1752,(R Z6306 u80 80),Z1752,Z1752⟩,⟨(R u121 Z2535 121),Z7515,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4466 u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1126,(R (R Z5520 u93 93) u127 127),Z1126,Z1126⟩,⟨Z1962,Z6808,Z1962,Z1962⟩,⟨Z2888,(R Z7823 u108 108),Z2888,Z2888⟩⟩,⟨⟨(R u71 Z318 71),(R Z4811 u12 12),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1339,(R Z5690 u120 120),Z1339,Z1339⟩,⟨(R u121 Z2123 121),(R Z6955 u108 108),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3318⟩,⟨⟨(R (R Z598 u80 80) u108 108),Z5014,(R (R Z598 u80 80) u108 108),(R (R Z598 u80 80) u108 108)⟩,⟨(R (R Z1602 u93 93) u127 127),(R (R Z5861 u120 120) u127 127),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R Z2347 u125 125),(R Z7258 u75 75),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3546⟩,⟨⟨(R u84 Z904 84),Z5380,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1787,Z6418,Z1787,Z1787⟩,⟨(R u116 Z2589 116),Z7594,(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3763⟩⟩,⟨⟨⟨Z87,(R Z4661 u120 120),Z87,Z87⟩,⟨(R u71 Z1163 71),Z5596,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1987 7),(R Z6852 u108 108),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u71 Z366 71),(R (R Z4846 u12 12) u120 120),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1391 u75 75),(R Z5744 u120 120),(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨(R Z2186 u108 108),Z7057,(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3378⟩,⟨⟨Z657,Z5220,Z657,Z657⟩,⟨(R Z1654 u128 128),Z5998,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2418,(R Z7316 u108 108),Z2418,Z2418⟩,Z3613⟩,⟨⟨(R u84 Z950 84),(R Z5419 u93 93),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1820,(R Z6518 u108 108),Z1820,Z1820⟩,⟨(R u116 Z2645 116),Z7672,(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3854⟩⟩,⟨⟨⟨Z185,(R Z4732 u127 127),Z185,Z185⟩,⟨(R (R Z1208 u8 8) u20 20),(R Z5631 u127 127),(R (R Z1208 u8 8) u20 20),(R (R Z1208 u8 8) u20 20)⟩,⟨(R u71 Z2023 71),(R Z6886 u80 80),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u57 Z3034 57)⟩,⟨⟨Z459,(R Z4874 u12 12),Z459,Z459⟩,⟨(R u84 Z1431 84),Z5781,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R (R Z2239 u75 75) u108 108),(R Z7124 u108 108),(R (R Z2239 u75 75) u108 108),(R (R Z2239 u75 75) u108 108)⟩,Z3427⟩,⟨⟨Z774,(R Z5300 u120 120),Z774,Z774⟩,⟨(R u65 Z1703 65),Z6126,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2459,(R Z7379 u108 108),Z2459,Z2459⟩,Z3663⟩,⟨⟨(R u116 (R u84 Z1011 84) 116),(R Z5451 u120 120),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1851,(R Z6614 u108 108),Z1851,Z1851⟩,⟨(R u116 (R u84 Z2702 84) 116),(R Z7737 u108 108),(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩,(R Z4028 u12 12)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4064,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R Z5463 u127 127),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R u116 Z1863 116),(R Z6674 u108 108),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R (R u116 Z2713 116) u120 120),(R Z7744 u108 108),(R (R u116 Z2713 116) u120 120),(R (R u116 Z2713 116) u120 120)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4739 u12 12),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1232 u120 120),(R Z5637 u127 127),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2042,Z6891,Z2042,Z2042⟩,(R u121 Z3059 121)⟩,⟨⟨Z470,(R Z4884 u12 12),Z470,Z470⟩,⟨Z1436,(R Z5793 u120 120),Z1436,Z1436⟩,⟨Z2245,(R Z7148 u108 108),Z2245,Z2245⟩,Z3445⟩,⟨⟨(R (R Z784 u8 8) u12 12),(R (R Z5311 u120 120) u127 127),(R (R Z784 u8 8) u12 12),(R (R Z784 u8 8) u12 12)⟩,⟨Z1726,Z6146,Z1726,Z1726⟩,⟨(R u64 Z2473 64),(R Z7437 u80 80),(R u64 Z2473 64),(R u64 Z2473 64)⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4348,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1103,Z5501,Z1103,Z1103⟩,⟨Z1928,Z6766,Z1928,Z1928⟩,⟨Z2825,(R Z7778 u108 108),Z2825,Z2825⟩⟩,⟨⟨Z292,(R Z4790 u12 12),Z292,Z292⟩,⟨(R (R Z1313 u30 30) u58 58),Z5665,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R Z2080 u120 120),Z6920,(R Z2080 u120 120),(R Z2080 u120 120)⟩,(R u64 (R u62 Z3265 62) 64)⟩,⟨⟨Z509,(R (R Z4978 u93 93) u127 127),Z509,Z509⟩,⟨Z1553,(R Z5840 u120 120),Z1553,Z1553⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z7220 u75 75),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3500⟩,⟨⟨Z869,(R Z5351 u127 127),Z869,Z869⟩,⟨Z1758,Z6350,Z1758,Z1758⟩,⟨(R u121 Z2547 121),(R Z7535 u108 108),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3732⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4487,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u7 Z1135 7),(R (R Z5558 u93 93) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1969,Z6818,Z1969,Z1969⟩,⟨(R u57 Z2945 57),(R Z7837 u108 108),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4824 u12 12) u93 93),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1349,(R Z5697 u127 127),Z1349,Z1349⟩,⟨Z2138,Z6993,Z2138,Z2138⟩,Z3328⟩,⟨⟨(R Z625 u15 15),(R Z5028 u127 127),(R Z625 u15 15),(R Z625 u15 15)⟩,⟨Z1611,(R (R Z5872 u120 120) u127 127),Z1611,Z1611⟩,⟨(R u126 Z2386 126),(R Z7271 u75 75),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3564⟩,⟨⟨Z915,(R Z5400 u120 120),Z915,Z915⟩,⟨Z1799,Z6438,Z1799,Z1799⟩,⟨Z2611,(R Z7601 u108 108),Z2611,Z2611⟩,Z3782⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4688,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1172 71),Z5610,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1996 7),Z6862,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u1 Z389 1),(R (R Z4856 u12 12) u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1401,Z5754,Z1401,Z1401⟩,⟨Z2196,(R Z7068 u80 80),Z2196,Z2196⟩,Z3386⟩,⟨⟨Z684,(R Z5255 u120 120),Z684,Z684⟩,⟨Z1659,Z6026,Z1659,Z1659⟩,⟨Z2429,Z7329,Z2429,Z2429⟩,Z3641⟩,⟨⟨(R u116 (R u84 Z1000 84) 116),(R Z5429 u93 93),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1829,Z6546,Z1829,Z1829⟩,⟨Z2652,Z7697,Z2652,Z2652⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4196,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1044,Z5476,Z1044,Z1044⟩,⟨Z1876,Z6713,Z1876,Z1876⟩,⟨(R u117 Z2764 117),Z7751,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4745 u12 12),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u57 Z1248 57),(R Z5644 u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2053 u8 8),Z6895,(R Z2053 u8 8),(R Z2053 u8 8)⟩,(R u64 Z3090 64)⟩,⟨⟨Z479,(R (R Z4891 u12 12) u120 120),Z479,Z479⟩,⟨(R u84 Z1440 84),(R Z5801 u127 127),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2253,(R Z7163 u108 108),Z2253,Z2253⟩,Z3454⟩,⟨⟨(R u1 Z823 1),Z5320,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1738,(R Z6194 u75 75),Z1738,Z1738⟩,⟨(R (R Z2504 u80 80) u128 128),(R Z7452 u80 80),(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4412 u93 93) u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1108,(R Z5508 u127 127),Z1108,Z1108⟩,⟨Z1951,Z6770,Z1951,Z1951⟩,⟨Z2843,(R Z7799 u108 108),Z2843,Z2843⟩⟩,⟨⟨Z296,(R Z4797 u12 12),Z296,Z296⟩,⟨Z1322,Z5672,Z1322,Z1322⟩,⟨(R u57 Z2089 57),Z6929,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u64 (R u62 Z3275 62) 64)⟩,⟨⟨(R (R Z518 u12 12) u15 15),Z4989,(R (R Z518 u12 12) u15 15),(R (R Z518 u12 12) u15 15)⟩,⟨Z1560,(R Z5846 u127 127),Z1560,Z1560⟩,⟨Z2334,(R Z7241 u75 75),Z2334,Z2334⟩,Z3506⟩,⟨⟨(R Z887 u20 20),Z5361,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1762,Z6370,Z1762,Z1762⟩,⟨Z2560,Z7578,Z2560,Z2560⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4596,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u7 Z1143 7),(R (R Z5584 u93 93) u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1974,Z6841,Z1974,Z1974⟩,(R u121 Z2949 121)⟩,⟨⟨(R u71 Z330 71),(R Z4836 u12 12),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1374,(R (R Z5706 u120 120) u127 127),Z1374,Z1374⟩,⟨(R (R Z2161 u46 46) u58 58),Z7000,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3355⟩,⟨⟨Z647,Z5045,Z647,Z647⟩,⟨Z1623,(R Z5970 u80 80),Z1623,Z1623⟩,⟨(R u126 Z2393 126),(R (R Z7287 u75 75) u108 108),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3570⟩,⟨⟨(R Z940 u20 20),(R Z5407 u127 127),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1813,Z6474,Z1813,Z1813⟩,⟨Z2632,(R Z7608 u108 108),Z2632,Z2632⟩,Z3823⟩⟩,⟨⟨⟨(R (R (R Z162 u8 8) u12 12) u20 20),(R Z4724 u120 120),(R (R (R Z162 u8 8) u12 12) u20 20),(R (R (R Z162 u8 8) u12 12) u20 20)⟩,⟨Z1184,(R Z5622 u120 120),Z1184,Z1184⟩,⟨(R u71 Z2012 71),Z6868,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u65 Z418 65),(R Z4863 u12 12),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u84 Z1422 84),(R Z5771 u120 120),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2210,(R Z7074 u80 80),Z2210,Z2210⟩,Z3412⟩,⟨⟨(R Z700 u80 80),(R Z5274 u120 120),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨(R u65 Z1689 65),Z6070,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2448 u127 127),Z7356,(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3647⟩,⟨⟨(R u84 Z1004 84),Z5433,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R Z1839 u52 52),Z6566,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨Z2658,(R Z7708 u108 108),Z2658,Z2658⟩,Z3898⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4272,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u117 Z1056 117),(R Z5487 u127 127),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u117 Z1900 117),Z6741,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R (R u117 Z2770 117) u125 125),(R Z7763 u108 108),(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨Z267,(R (R Z4750 u12 12) u127 127),Z267,Z267⟩,⟨(R u121 Z1276 121),(R (R Z5651 u120 120) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2058,Z6900,Z2058,Z2058⟩,(R u126 Z3205 126)⟩,⟨⟨Z484,(R Z4896 u12 12),Z484,Z484⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5814 u120 120),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2264 u12 12),(R Z7181 u75 75),(R Z2264 u12 12),(R Z2264 u12 12)⟩,Z3470⟩,⟨⟨(R u65 Z847 65),(R Z5326 u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1746,Z6258,Z1746,Z1746⟩,⟨(R u57 Z2509 57),Z7491,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3712⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4458 u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1123,(R Z5516 u93 93),Z1123,Z1123⟩,⟨Z1955,Z6794,Z1955,Z1955⟩,⟨(R u117 Z2864 117),Z7809,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u7 Z312 7),(R Z4806 u12 12),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1336,(R Z5679 u127 127),Z1336,Z1336⟩,⟨(R u121 Z2117 121),(R Z6937 u80 80),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u64 (R u62 Z3279 62) 64)⟩,⟨⟨(R (R (R Z595 u75 75) u80 80) u108 108),(R Z5001 u127 127),(R (R (R Z595 u75 75) u80 80) u108 108),(R (R (R Z595 u75 75) u80 80) u108 108)⟩,⟨Z1585,(R Z5854 u120 120),Z1585,Z1585⟩,⟨(R Z2344 u125 125),(R Z7251 u75 75),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3525⟩,⟨⟨(R u84 Z901 84),(R Z5372 u127 127),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1767,Z6406,Z1767,Z1767⟩,⟨(R (R Z2584 u52 52) u58 58),Z7591,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3754⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4640 u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1149 7),Z5590,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1981 7),Z6848,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u71 Z361 71),(R Z4840 u12 12),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1388 u75 75),Z5736,(R Z1388 u75 75),(R Z1388 u75 75)⟩,⟨Z2180,(R Z7046 u75 75),Z2180,Z2180⟩,Z3373⟩,⟨⟨Z652,(R Z5056 u127 127),Z652,Z652⟩,⟨Z1634,Z5986,Z1634,Z1634⟩,⟨Z2404,(R Z7296 u80 80),Z2404,Z2404⟩,Z3593⟩,⟨⟨(R u84 Z944 84),(R Z5415 u120 120),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1817,Z6502,Z1817,Z1817⟩,⟨(R u116 Z2640 116),(R Z7648 u108 108),(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3835⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z4729 u127 127),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R (R Z1205 u8 8) u20 20),Z5627,(R (R Z1205 u8 8) u20 20),(R (R Z1205 u8 8) u20 20)⟩,⟨(R u71 Z2019 71),(R Z6880 u108 108),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u57 Z3030 57)⟩,⟨⟨(R u65 Z431 65),(R Z4868 u12 12),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u84 Z1428 84),Z5777,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R Z2236 u108 108),(R Z7103 u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3422⟩,⟨⟨(R u71 Z745 71),(R Z5295 u120 120),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1698 65),(R Z6110 u80 80),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2452 u127 127),Z7362,(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3656⟩,⟨⟨(R u84 Z1008 84),(R Z5440 u120 120),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u116 Z1847 116),(R Z6586 u108 108),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u116 Z2695 116),Z7734,(R u116 Z2695 116),(R u116 Z2695 116)⟩,(R (R Z3996 u12 12) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4332,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1079,(R Z5496 u120 120),Z1079,Z1079⟩,⟨(R u117 Z1914 117),(R Z6753 u75 75),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u126 (R u117 Z2807 117) 126),Z7771,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R Z271 u8 8),(R (R Z4781 u12 12) u120 120),(R Z271 u8 8),(R Z271 u8 8)⟩,⟨Z1290,(R Z5660 u120 120),Z1290,Z1290⟩,⟨Z2074,(R Z6904 u75 75),Z2074,Z2074⟩,(R u126 Z3209 126)⟩,⟨⟨Z489,(R (R Z4903 u12 12) u127 127),Z489,Z489⟩,⟨(R u126 Z1544 126),Z5821,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R Z2268 u12 12),(R (R Z7191 u75 75) u80 80),(R Z2268 u12 12),(R Z2268 u12 12)⟩,Z3475⟩,⟨⟨(R u65 Z854 65),Z5345,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1753,(R Z6310 u80 80),Z1753,Z1753⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7518 u108 108),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3725⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4467 u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1127,(R (R Z5531 u93 93) u127 127),Z1127,Z1127⟩,⟨Z1963,Z6810,Z1963,Z1963⟩,⟨(R u64 Z2898 64),Z7824,(R u64 Z2898 64),(R u64 Z2898 64)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4812 u12 12) u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1340,Z5691,Z1340,Z1340⟩,⟨(R u121 Z2125 121),Z6961,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3321⟩,⟨⟨Z599,Z5019,Z599,Z599⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z5862 u127 127),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R u126 Z2377 126),(R Z7259 u75 75),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3547⟩,⟨⟨(R u84 Z905 84),(R Z5381 u127 127),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1788,Z6422,Z1788,Z1788⟩,⟨(R u116 Z2590 116),Z7596,(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3773⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4664 u120 120),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1165 71),(R Z5597 u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1990 7),Z6856,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u71 Z367 71),(R Z4847 u12 12),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1392 u75 75),(R Z5746 u127 127),(R Z1392 u75 75),(R Z1392 u75 75)⟩,⟨Z2187,Z7058,Z2187,Z2187⟩,Z3380⟩,⟨⟨Z663,(R Z5221 u127 127),Z663,Z663⟩,⟨(R (R Z1655 u80 80) u128 128),Z6002,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R Z2423 u15 15),Z7322,(R Z2423 u15 15),(R Z2423 u15 15)⟩,Z3620⟩,⟨⟨(R u84 Z952 84),(R Z5421 u93 93),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1822,Z6530,Z1822,Z1822⟩,⟨(R u116 Z2646 116),Z7690,(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3859⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z4734 u12 12),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u84 Z1213 84),Z5632,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2030,Z6887,Z2030,Z2030⟩,(R u121 Z3046 121)⟩,⟨⟨(R Z461 u12 12),(R (R Z4875 u12 12) u127 127),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1432,(R Z5782 u127 127),Z1432,Z1432⟩,⟨(R (R Z2240 u75 75) u108 108),Z7129,(R (R Z2240 u75 75) u108 108),(R (R Z2240 u75 75) u108 108)⟩,Z3428⟩,⟨⟨(R (R (R Z779 u8 8) u12 12) u15 15),(R Z5304 u120 120),(R (R (R Z779 u8 8) u12 12) u15 15),(R (R (R Z779 u8 8) u12 12) u15 15)⟩,⟨Z1706,Z6130,Z1706,Z1706⟩,⟨Z2461,Z7380,Z2461,Z2461⟩,Z3670⟩,⟨⟨(R u116 (R u84 Z1012 84) 116),(R Z5453 u127 127),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R u116 Z1854 116),Z6634,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u116 Z2706 116),Z7738,(R u116 Z2706 116),(R u116 Z2706 116)⟩,(R (R Z4038 u12 12) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4112 u120 120),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z1017 84),(R Z5470 u120 120),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1866 u108 108),Z6686,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u117 Z2757 117),Z7747,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4742 u12 12),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u57 Z1239 57),(R Z5640 u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2044,Z6892,Z2044,Z2044⟩,(R u121 Z3060 121)⟩,⟨⟨Z473,(R (R Z4886 u12 12) u120 120),Z473,Z473⟩,⟨(R u84 Z1437 84),Z5794,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2247,Z7152,Z2247,Z2247⟩,Z3446⟩,⟨⟨Z811,(R Z5312 u127 127),Z811,Z811⟩,⟨Z1729,(R Z6154 u108 108),Z1729,Z1729⟩,⟨Z2482,(R (R Z7440 u80 80) u108 108),Z2482,Z2482⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4364,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1104,(R Z5502 u127 127),Z1104,Z1104⟩,⟨Z1931,Z6767,Z1931,Z1931⟩,⟨Z2830,(R Z7787 u108 108),Z2830,Z2830⟩⟩,⟨⟨Z293,(R Z4793 u12 12),Z293,Z293⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5669 u120 120),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R Z2081 u120 120),Z6922,(R Z2081 u120 120),(R Z2081 u120 120)⟩,(R u64 (R u62 Z3266 62) 64)⟩,⟨⟨(R (R Z514 u12 12) u15 15),Z4983,(R (R Z514 u12 12) u15 15),(R (R Z514 u12 12) u15 15)⟩,⟨Z1554,Z5841,Z1554,Z1554⟩,⟨Z2323,(R Z7221 u75 75),Z2323,Z2323⟩,Z3501⟩,⟨⟨Z881,Z5353,Z881,Z881⟩,⟨Z1759,Z6358,Z1759,Z1759⟩,⟨(R u121 Z2548 121),Z7539,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4532,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u7 Z1137 7),(R Z5570 u93 93),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1971,Z6832,Z1971,Z1971⟩,⟨(R u57 Z2946 57),(R Z7843 u108 108),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z325 71),(R (R (R Z4825 u12 12) u93 93) u127 127),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1358,(R Z5699 u120 120),Z1358,Z1358⟩,⟨Z2151,Z6995,Z2151,Z2151⟩,Z3351⟩,⟨⟨Z629,(R Z5039 u120 120),Z629,Z629⟩,⟨Z1612,Z5954,Z1612,Z1612⟩,⟨(R u126 Z2388 126),(R (R Z7274 u75 75) u108 108),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3566⟩,⟨⟨Z917,Z5401,Z917,Z917⟩,⟨Z1802,Z6446,Z1802,Z1802⟩,⟨Z2613,Z7602,Z2613,Z2613⟩,Z3783⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4692 u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1174 71),(R Z5614 u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1997 7),Z6864,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R u1 Z392 1),(R Z4859 u12 12),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1407,(R Z5758 u120 120),Z1407,Z1407⟩,⟨Z2198,(R Z7070 u80 80),Z2198,Z2198⟩,Z3388⟩,⟨⟨Z695,Z5256,Z695,Z695⟩,⟨(R u1 Z1663 1),Z6030,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2431,Z7331,Z2431,Z2431⟩,Z3642⟩,⟨⟨(R u84 Z1001 84),(R (R Z5430 u93 93) u127 127),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1831,Z6550,Z1831,Z1831⟩,⟨Z2655,Z7698,Z2655,Z2655⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4212,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z1046 u53 53),(R Z5478 u120 120),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1893,(R Z6731 u75 75),Z1893,Z1893⟩,⟨(R (R u117 Z2766 117) u125 125),Z7754,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4746 u12 12),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u121 Z1265 121),Z5645,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2054 u8 8),Z6896,(R Z2054 u8 8),(R Z2054 u8 8)⟩,(R (R Z3095 u52 52) u58 58)⟩,⟨⟨Z480,(R Z4892 u12 12),Z480,Z480⟩,⟨Z1461,(R Z5804 u120 120),Z1461,Z1461⟩,⟨Z2254,(R Z7174 u75 75),Z2254,Z2254⟩,Z3456⟩,⟨⟨(R u65 Z840 65),Z5322,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1740,(R Z6198 u75 75),Z1740,Z1740⟩,⟨(R (R (R Z2505 u80 80) u108 108) u128 128),(R Z7453 u80 80),(R (R (R Z2505 u80 80) u108 108) u128 128),(R (R (R Z2505 u80 80) u108 108) u128 128)⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4416 u93 93),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1112,(R Z5509 u93 93),Z1112,Z1112⟩,⟨Z1952,Z6772,Z1952,Z1952⟩,⟨(R Z2848 u53 53),Z7800,(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨Z297,(R (R Z4798 u12 12) u127 127),Z297,Z297⟩,⟨Z1326,Z5673,Z1326,Z1326⟩,⟨(R u57 Z2095 57),(R Z6932 u80 80),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u64 (R u62 Z3276 62) 64)⟩,⟨⟨(R Z519 u15 15),(R Z4990 u127 127),(R Z519 u15 15),(R Z519 u15 15)⟩,⟨Z1566,(R Z5850 u120 120),Z1566,Z1566⟩,⟨Z2336,(R (R Z7244 u75 75) u108 108),Z2336,Z2336⟩,Z3517⟩,⟨⟨(R u84 Z891 84),(R Z5362 u127 127),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1763,Z6374,Z1763,Z1763⟩,⟨Z2570,Z7588,Z2570,Z2570⟩,Z3750⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4619 u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1145 7),(R (R (R Z5585 u93 93) u120 120) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1975,Z6843,Z1975,Z1975⟩,(R u121 Z2951 121)⟩,⟨⟨(R u71 Z331 71),(R (R Z4837 u12 12) u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1376,(R Z5707 u127 127),Z1376,Z1376⟩,⟨(R (R Z2162 u46 46) u58 58),Z7001,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3357⟩,⟨⟨(R Z649 u93 93),(R Z5046 u127 127),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R u64 Z1624 64),Z5974,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u126 Z2394 126),(R (R Z7289 u75 75) u108 108),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3582⟩,⟨⟨(R Z941 u20 20),(R Z5409 u120 120),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1814,(R Z6478 u108 108),Z1814,Z1814⟩,⟨Z2633,(R Z7614 u108 108),Z2633,Z2633⟩,Z3824⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),(R (R Z4726 u120 120) u127 127),(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨Z1191,(R Z5624 u127 127),Z1191,Z1191⟩,⟨(R u71 Z2013 71),(R Z6874 u108 108),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u57 Z3021 57)⟩,⟨⟨(R u65 Z421 65),(R (R Z4865 u12 12) u120 120),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u84 Z1425 84),Z5772,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2212,Z7085,Z2212,Z2212⟩,Z3413⟩,⟨⟨(R Z701 u80 80),Z5275,(R Z701 u80 80),(R Z701 u80 80)⟩,⟨(R u65 Z1692 65),Z6074,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2449,(R Z7358 u108 108),Z2449,Z2449⟩,Z3649⟩,⟨⟨(R u116 (R u84 Z1005 84) 116),Z5436,(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R Z1841 u52 52),Z6570,(R Z1841 u52 52),(R Z1841 u52 52)⟩,⟨Z2659,(R Z7714 u108 108),Z2659,Z2659⟩,(R Z3976 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4304 u120 120),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1070 u93 93),(R Z5491 u120 120),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u117 Z1903 117),(R Z6744 u108 108),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z7765 u108 108),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R Z268 u8 8),(R Z4768 u12 12),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R u121 Z1277 121),(R Z5652 u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2061,(R Z6901 u75 75),Z2061,Z2061⟩,(R u126 Z3206 126)⟩,⟨⟨Z486,(R (R Z4897 u12 12) u127 127),Z486,Z486⟩,⟨(R u126 Z1539 126),(R (R Z5815 u120 120) u127 127),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R Z2265 u12 12),(R (R Z7184 u75 75) u108 108),(R Z2265 u12 12),(R Z2265 u12 12)⟩,Z3471⟩,⟨⟨(R u65 Z849 65),(R (R Z5339 u93 93) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1749,(R Z6294 u80 80),Z1749,Z1749⟩,⟨(R u57 Z2521 57),Z7505,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3713⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4459 u120 120),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1124,(R (R Z5518 u93 93) u120 120),Z1124,Z1124⟩,⟨Z1957,Z6795,Z1957,Z1957⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z7812 u108 108),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4807 u12 12),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1337,Z5680,Z1337,Z1337⟩,⟨(R u121 Z2119 121),(R Z6938 u80 80),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u64 (R u62 Z3280 62) 64)⟩,⟨⟨(R (R Z596 u75 75) u108 108),Z5010,(R (R Z596 u75 75) u108 108),(R (R Z596 u75 75) u108 108)⟩,⟨(R Z1600 u93 93),(R Z5856 u127 127),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R Z2345 u125 125),(R Z7252 u75 75),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3534⟩,⟨⟨(R u84 Z902 84),Z5375,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1770,Z6410,Z1770,Z1770⟩,⟨(R (R Z2585 u54 54) u58 58),Z7592,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4644,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u71 Z1158 71),Z5591,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1984 7),Z6849,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u71 Z363 71),(R Z4842 u12 12),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1389,(R Z5740 u120 120),Z1389,Z1389⟩,⟨(R Z2183 u108 108),Z7054,(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3375⟩,⟨⟨Z653,Z5206,Z653,Z653⟩,⟨Z1637,Z5990,Z1637,Z1637⟩,⟨Z2407,(R Z7297 u80 80),Z2407,Z2407⟩,Z3595⟩,⟨⟨(R u84 Z945 84),(R (R Z5416 u120 120) u127 127),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1818,Z6506,Z1818,Z1818⟩,⟨(R u116 Z2642 116),Z7660,(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3840⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4730 u127 127),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R Z1206 u8 8),(R Z5629 u120 120),(R Z1206 u8 8),(R Z1206 u8 8)⟩,⟨(R u71 Z2021 71),(R Z6884 u75 75),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u57 Z3031 57)⟩,⟨⟨(R Z436 u75 75),(R Z4869 u12 12),(R Z436 u75 75),(R Z436 u75 75)⟩,⟨(R u84 Z1429 84),(R Z5778 u127 127),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R (R Z2237 u75 75) u108 108),Z7111,(R (R Z2237 u75 75) u108 108),(R (R Z2237 u75 75) u108 108)⟩,Z3424⟩,⟨⟨(R u71 Z746 71),Z5296,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1700 65),Z6114,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2453 u127 127),Z7363,(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3658⟩,⟨⟨(R u116 (R u84 Z1009 84) 116),Z5441,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1848,Z6602,Z1848,Z1848⟩,⟨(R u116 (R u84 Z2696 84) 116),Z7735,(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,(R Z3997 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4336,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1082,Z5497,Z1082,Z1082⟩,⟨Z1919,(R Z6757 u75 75),Z1919,Z1919⟩,⟨(R u126 Z2815 126),(R Z7772 u108 108),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z287,(R Z4784 u12 12),Z287,Z287⟩,⟨Z1302,Z5661,Z1302,Z1302⟩,⟨(R Z2077 u120 120),(R Z6905 u75 75),(R Z2077 u120 120),(R Z2077 u120 120)⟩,(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩,⟨⟨Z490,(R Z4949 u120 120),Z490,Z490⟩,⟨(R u126 Z1545 126),(R Z5835 u120 120),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2295,(R (R Z7193 u75 75) u80 80),Z2295,Z2295⟩,Z3489⟩,⟨⟨(R u65 Z856 65),Z5347,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1755,(R Z6314 u80 80),Z1755,Z1755⟩,⟨(R u121 Z2541 121),Z7526,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3726⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4468 u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1128,(R Z5532 u93 93),Z1128,Z1128⟩,⟨Z1965,Z6811,Z1965,Z1965⟩,⟨(R u57 Z2939 57),(R Z7827 u108 108),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4813 u12 12) u93 93),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1341,(R Z5692 u127 127),Z1341,Z1341⟩,⟨(R u121 Z2126 121),Z6965,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3323⟩,⟨⟨Z609,Z5022,Z609,Z609⟩,⟨(R Z1604 u127 127),(R Z5866 u120 120),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u126 Z2380 126),(R Z7262 u75 75),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3548⟩,⟨⟨(R u84 Z906 84),(R Z5387 u120 120),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1790,Z6426,Z1790,Z1790⟩,⟨(R u116 Z2598 116),Z7597,(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z3775⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4668,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1167 71),Z5598,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1992 7),Z6858,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨(R u71 Z370 71),(R (R Z4848 u12 12) u127 127),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1394,(R Z5750 u120 120),Z1394,Z1394⟩,⟨(R Z2188 u108 108),Z7060,(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3382⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z5245,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R Z1656 u80 80) u128 128),Z6006,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R Z2425 u15 15),Z7325,(R Z2425 u15 15),(R Z2425 u15 15)⟩,Z3632⟩,⟨⟨Z969,(R Z5425 u93 93),Z969,Z969⟩,⟨Z1823,Z6534,Z1823,Z1823⟩,⟨(R u116 Z2647 116),Z7692,(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3861⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z4735 u12 12),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u84 Z1219 84),Z5633,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2035,Z6888,Z2035,Z2035⟩,(R u121 Z3047 121)⟩,⟨⟨(R Z462 u12 12),(R Z4876 u12 12),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1433,(R Z5786 u120 120),Z1433,Z1433⟩,⟨(R Z2241 u75 75),Z7132,(R Z2241 u75 75),(R Z2241 u75 75)⟩,Z3430⟩,⟨⟨(R (R (R Z780 u8 8) u12 12) u15 15),Z5305,(R (R (R Z780 u8 8) u12 12) u15 15),(R (R (R Z780 u8 8) u12 12) u15 15)⟩,⟨Z1712,Z6134,Z1712,Z1712⟩,⟨Z2463,Z7387,Z2463,Z2463⟩,Z3672⟩,⟨⟨(R u84 Z1013 84),Z5454,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u116 Z1856 116),(R Z6638 u108 108),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u116 (R u84 Z2707 84) 116),Z7741,(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩,(R Z4044 u12 12)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29019 ok29019)
