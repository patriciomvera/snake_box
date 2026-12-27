import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1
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
private def s26324 : Store4 := (node (node (node (node (node (node (lf 1161964990027153412) (lf 9150449837458353291292) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 3288702989) (lf 1008908578226700346) (lf 3288702989) (lf 3288702989)) (node (lf 6107603027) (lf 7305577262904345001996) (lf 6107603027) (lf 6107603027)) (lf 2105569)) (node (node (lf 1543675923) (lf 8043645201829859950636) (lf 1543675923) (lf 1543675923)) (node (lf 105015642742935) (lf 125351842578504) (lf 105015642742935) (lf 105015642742935)) (node (lf 14832853197) (lf 7231844335302459260950) (lf 14832853197) (lf 14832853197)) (lf 3195211)) (node (node (lf 1270064574820999186) (lf 9150422829054728552500) (lf 1270064574820999186) (lf 1270064574820999186)) (node (lf 35738356162593) (lf 1035945569153761366) (lf 35738356162593) (lf 35738356162593)) (node (lf 128108474425541) (lf 1071971072872398928) (lf 128108474425541) (lf 128108474425541)) (lf 1035913685531148316)) (node (node (lf 11476967587) (lf 8412580088802280210486) (lf 11476967587) (lf 11476967587)) (node (lf 40136939708425) (lf 909808493555515400) (lf 40136939708425) (lf 40136939708425)) (lf 7583965233) (lf 117657073221718))) (node (node (node (lf 1409359877) (lf 8412670146501176623132) (lf 1409359877) (lf 1409359877)) (node (lf 16040468655) (lf 918839884616663104) (lf 16040468655) (lf 16040468655)) (node (lf 186922681647124) (lf 8781370831999322030092) (lf 186922681647124) (lf 186922681647124)) (lf 3195157)) (node (node (lf 29139004465157) (lf 918828889500385324) (lf 29139004465157) (lf 29139004465157)) (node (lf 12953526453) (lf 8412697194487219961932) (lf 12953526453) (lf 12953526453)) (node (lf 15101321423) (lf 828755800662294560) (lf 15101321423) (lf 15101321423)) (lf 3440987)) (node (node (lf 18143888187405) (lf 1026919677798449204) (lf 18143888187405) (lf 18143888187405)) (node (lf 9445602264933595545760) (lf 1117012562409242714) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 131407277777095) (lf 94567328989228)) (node (node (lf 11611185285) (lf 9150539923744552026166) (lf 11611185285) (lf 11611185285)) (node (lf 120410282221763) (lf 101165807435784) (lf 120410282221763) (lf 120410282221763)) (lf 1108019663920054450) (lf 9329049706))) (node (node (node (lf 1269899) (lf 8412724189696705167388) (lf 1269899) (lf 1269899)) (node (lf 3959857203) (lf 8486511185782886891584) (lf 3959857203) (lf 3959857203)) (node (lf 14430134423) (lf 828747003763834900) (lf 14430134423) (lf 14430134423)) (lf 3260709)) (node (node (lf 14295670933) (lf 981879283881033772) (lf 14295670933) (lf 14295670933)) (node (lf 102816351084699) (lf 963886875604074580) (lf 102816351084699) (lf 102816351084699)) (node (lf 193520556703776) (lf 8560226086891635212320) (lf 193520556703776) (lf 193520556703776)) (lf 3482023)) (node (node (lf 8117414157133615939732) (lf 8486457135990288580660) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 8338874188302428700867) (lf 1117019159479009382) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 66527500755017) (lf 981884783653765174)) (node (node (lf 127005875298467) (lf 9150611981338590085174) (lf 127005875298467) (lf 127005875298467)) (node (lf 121510062301381) (lf 882802288551657480) (lf 121510062301381) (lf 121510062301381)) (lf 2023639) (lf 7084360458003596869660))) (node (node (node (lf 1433735) (lf 8486313016404165951532) (lf 1433735) (lf 1433735)) (node (lf 1387137825643986964) (lf 1008922871206674504) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1794139) (lf 7231916391796985692180) (lf 1794139) (lf 1794139)) (lf 3391803)) (node (node (lf 118209782210711) (lf 7822239241346715402292) (lf 118209782210711) (lf 118209782210711)) (node (lf 7084401006900703232156) (lf 1035944470044786772) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 7181459523) (lf 891813893100847152) (lf 7181459523) (lf 7181459523)) (lf 3219847)) (node (node (lf 6510092321) (lf 1008905279691817012) (lf 6510092321) (lf 6510092321)) (node (lf 954875284410613892) (lf 693631310173929480) (lf 954875284410613892) (lf 954875284410613892)) (lf 876621) (lf 9060614216)) (node (node (lf 1400875) (lf 918836585679126586) (lf 1400875) (lf 1400875)) (node (lf 16040714439) (lf 1044939574134423560) (lf 16040714439) (lf 16040714439)) (lf 2105533) (lf 7084387479601361141788)))) (node (node (node (node (lf 1335429) (lf 1035913683047874588) (lf 1335429) (lf 1335429)) (node (lf 103915460059277) (lf 1026922976736215098) (lf 103915460059277) (lf 103915460059277)) (node (lf 14698586323) (lf 828747003226963980) (lf 14698586323) (lf 14698586323)) (lf 17248821441)) (node (node (lf 10403094675) (lf 9150449846254446313516) (lf 10403094675) (lf 10403094675)) (node (lf 9076653869361651925142) (lf 1117019159478976584) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101304989) (lf 936849887629803542) (lf 15101304989) (lf 15101304989)) (lf 3391829)) (node (node (lf 120409073885339) (lf 8043645206227906461748) (lf 120409073885339) (lf 120409073885339)) (node (lf 106115691421881) (lf 1117010363385987158) (lf 106115691421881) (lf 106115691421881)) (node (lf 1099005867797004484) (lf 7674737355146901635140) (lf 1099005867797004484) (lf 1099005867797004484)) (lf 1116978478555529244)) (node (node (lf 12013887651) (lf 1035927976699035702) (lf 12013887651) (lf 12013887651)) (node (lf 57729796874309) (lf 693636807732150280) (lf 57729796874309) (lf 57729796874309)) (lf 811059) (lf 1035947770123173978))) (node (node (node (lf 10000375941) (lf 9150539909450900865052) (lf 10000375941) (lf 10000375941)) (node (lf 12819226791) (lf 954868681233039424) (lf 12819226791) (lf 12819226791)) (node (lf 14295916741) (lf 855785093665898508) (lf 14295916741) (lf 14295916741)) (lf 3227927)) (node (node (lf 10182981059645083369476) (lf 8412670155297269645356) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1581241) (lf 8412724216084984234060) (lf 1581241) (lf 1581241)) (node (lf 122610245099679) (lf 7674638256163890004000) (lf 122610245099679) (lf 122610245099679)) (lf 3375457)) (node (node (lf 1279039888305586188) (lf 1116991671688036404) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 4765294659) (lf 1026943867859796064) (lf 4765294659) (lf 4765294659)) (lf 135805726941383) (lf 819754097556504628)) (node (node (lf 15369281669) (lf 963870383332311094) (lf 15369281669) (lf 15369281669)) (node (lf 981897982089117834) (lf 909815090625380360) (lf 981897982089117834) (lf 981897982089117834)) (lf 2007221) (lf 774704902646890524))) (node (node (node (lf 42334217805837) (lf 1026906484061798428) (lf 42334217805837) (lf 42334217805837)) (node (lf 12550840499) (lf 8486529200181396406336) (lf 12550840499) (lf 12550840499)) (node (lf 16577650887) (lf 6125039689778361270292) (lf 16577650887) (lf 16577650887)) (lf 3309863)) (node (node (lf 117110136283269) (lf 1008900881645305900) (lf 117110136283269) (lf 117110136283269)) (node (lf 846779546229620890) (lf 8412697198885266473044) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 123710025113761) (lf 828755801064947750) (lf 123710025113761) (lf 123710025113761)) (lf 3473779)) (node (node (lf 10805829787) (lf 8265105214304626065460) (lf 10805829787) (lf 10805829787)) (node (lf 55530505183301) (lf 134700912082952) (lf 55530505183301) (lf 55530505183301)) (lf 66528037642313) (lf 954865384912748602)) (node (node (lf 15637815463) (lf 100063075188790) (lf 15637815463) (lf 15637815463)) (node (lf 936861435992506508) (lf 1044931877552914440) (lf 936861435992506508) (lf 936861435992506508)) (lf 16577650871) (lf 8264952078723155656732))) (node (node (node (lf 1695919) (lf 7527091331768779194412) (lf 1695919) (lf 1695919)) (node (lf 9002857885867424759956) (lf 116555749425224) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1558297154224209946) (lf 936849887495585812) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3350935)) (node (node (lf 1237141) (lf 8412535051706494795828) (lf 1237141) (lf 1237141)) (node (lf 12953575611) (lf 1117009263874408532) (lf 12953575611) (lf 12953575611)) (node (lf 15369789635) (lf 936853188446388286) (lf 15369789635) (lf 15369789635)) (lf 819740903416971292)) (node (node (lf 123708011454623) (lf 1026919678201331764) (lf 123708011454623) (lf 123708011454623)) (node (lf 56630687899719) (lf 101164465094664) (lf 56630687899719) (lf 56630687899719)) (lf 925741) (lf 112159515033676)) (node (node (lf 102815948431523) (lf 8412670162993851039802) (lf 102815948431523) (lf 102815948431523)) (node (lf 53331750395977) (lf 936857579513495560) (lf 53331750395977) (lf 53331750395977)) (lf 140753864720572) (lf 8412553052910864777244)))) (node (node (node (node (lf 1597575) (lf 7822338307344378200092) (lf 1597575) (lf 1597575)) (node (lf 846773498580123812) (lf 102262098444346) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 14430134467) (lf 8781343810401557757964) (lf 14430134467) (lf 14430134467)) (lf 3260675)) (node (node (lf 12013723795) (lf 94565114118188) (lf 12013723795) (lf 12013723795)) (node (lf 106115288719541) (lf 8265096220299510841420) (lf 106115288719541) (lf 106115288719541)) (node (lf 1826911) (lf 7010483408616565243930) (lf 1826911) (lf 1826911)) (lf 3539285)) (node (node (lf 8043492070650799079562) (lf 864790091615698996) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 106115691323553) (lf 1008926170815397978) (lf 106115691323553) (lf 106115691323553)) (node (lf 1099005867796758692) (lf 8560199086184591867974) (lf 1099005867796758692) (lf 1099005867796758692)) (lf 864785695783780396)) (node (node (lf 55528894341157) (lf 8412634131997808754742) (lf 55528894341157) (lf 55528894341157)) (node (lf 12101532530700077023300) (lf 909809593067159560) (lf 12101532530700077023300) (lf 12101532530700077023300)) (lf 2007251) (lf 123154362876000))) (node (node (node (lf 13221666949) (lf 963856089278496796) (lf 13221666949) (lf 13221666949)) (node (lf 62126769446957) (lf 8412679173491640680512) (lf 62126769446957) (lf 62126769446957)) (node (lf 121510330671253) (lf 936849886958714892) (lf 121510330671253) (lf 121510330671253)) (lf 3277083)) (node (node (lf 99516339626131) (lf 9150539918246993887276) (lf 99516339626131) (lf 99516339626131)) (node (lf 1531963) (lf 1026932872340865100) (lf 1531963) (lf 1531963)) (node (lf 14967038111) (lf 891813892027105312) (lf 14967038111) (lf 14967038111)) (lf 3514795)) (node (node (lf 103914386186389) (lf 8412634130898297126964) (lf 103914386186389) (lf 103914386186389)) (node (lf 13624713411) (lf 1117015860944126048) (lf 13624713411) (lf 13624713411)) (lf 9076870068535266164902) (lf 1026919680415924276)) (node (node (lf 125906229436549) (lf 981884781841825846) (lf 125906229436549) (lf 125906229436549)) (node (lf 42336231399437) (lf 101166075904008) (lf 42336231399437) (lf 42336231399437)) (lf 8121147447) (lf 8043555121041219354652))) (node (node (node (lf 112711552966797) (lf 85769424027676) (lf 112711552966797) (lf 112711552966797)) (node (lf 12282388643) (lf 1035933474928508992) (lf 12282388643) (lf 12282388643)) (node (lf 16711868629) (lf 7305631310497920057364) (lf 16711868629) (lf 16711868629)) (lf 3424565)) (node (node (lf 152837887811602) (lf 1026915280557473836) (lf 152837887811602) (lf 152837887811602)) (node (lf 12685107373) (lf 9150566961834990714964) (lf 12685107373) (lf 12685107373)) (node (lf 15101206689) (lf 909828290939273254) (lf 15101206689) (lf 15101206689)) (lf 3375481)) (node (node (lf 12819095707) (lf 9150548929844295155764) (lf 12819095707) (lf 12819095707)) (node (lf 117111747289283) (lf 134703462531080) (lf 117111747289283) (lf 117111747289283)) (lf 136355080093924) (lf 1116994971498381370)) (node (node (lf 15637880997) (lf 8043645209526441345082) (lf 15637880997) (lf 15637880997)) (node (lf 14027448523) (lf 111063023042568) (lf 14027448523) (lf 14027448523)) (lf 25233924214) (lf 810733702350274588))) (node (node (node (lf 401421) (lf 819749697698054188) (lf 401421) (lf 401421)) (node (lf 1499191) (lf 119853881704520) (lf 1499191) (lf 1499191)) (node (lf 120410684874907) (lf 7674737328758622568468) (lf 120410684874907) (lf 120410684874907)) (lf 3506497)) (node (node (lf 1319061) (lf 7084387492795500675124) (lf 1319061) (lf 1319061)) (node (lf 12953575583) (lf 981902374027870294) (lf 12953575583) (lf 12953575583)) (node (lf 1035953273856082082) (lf 1044942878038360132) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 918820094950866972)) (node (node (lf 15101075617) (lf 1035926877858742324) (lf 15101075617) (lf 15101075617)) (node (lf 127008023044291) (lf 675621309442588680) (lf 127008023044291) (lf 127008023044291)) (lf 1957999) (lf 1008922873824018516)) (node (node (lf 837765199679471754) (lf 9150539925943575281722) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 6510223433) (lf 1044949469739221000) (lf 6510223433) (lf 6510223433)) (lf 16577716415) (lf 864776895194464284)))) (node (node (node (node (lf 1335443) (lf 9150503880653881835548) (lf 1335443) (lf 1335443)) (node (lf 846773498580074636) (lf 1008911876090298432) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 8043744303020015894674) (lf 7010483400919983849484) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3547567)) (node (node (lf 7748434236364146507923) (lf 8043699245025388494892) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953526455) (lf 9150539935839179931724) (lf 12953526455) (lf 12953526455)) (node (lf 123710025195727) (lf 891813891624452122) (lf 123710025195727) (lf 123710025195727)) (lf 3490135)) (node (node (lf 1286173) (lf 954862082686779444) (lf 1286173) (lf 1286173)) (node (lf 141300197695665) (lf 1026940569324912730) (lf 141300197695665) (lf 141300197695665)) (lf 108203214782563847118798886) (lf 981879286095626284)) (node (node (lf 15369281699) (lf 8265096208204882935862) (lf 15369281699) (lf 15369281699)) (node (lf 1486237360156401730) (lf 101165404733448) (lf 1486237360156401730) (lf 1486237360156401730)) (lf 2023603) (lf 125353386180708))) (node (node (node (lf 1368199) (lf 8412697168098940895260) (lf 1368199) (lf 1368199)) (node (lf 12953460909) (lf 8412697187890150195264) (lf 12953460909) (lf 12953460909)) (node (lf 12618104422856248672326) (lf 8560181039900245147660) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3490077)) (node (node (lf 12147990677) (lf 963864885774172204) (lf 12147990677) (lf 12147990677)) (node (lf 1414162721943142426) (lf 112157703094348) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 193520556818512) (lf 7305793446681575456800) (lf 193520556818512) (lf 193520556818512)) (lf 3359079)) (node (node (lf 121506840682637) (lf 7896161325630509187124) (lf 121506840682637) (lf 121506840682637)) (node (lf 14161600707) (lf 125351842627684) (lf 14161600707) (lf 14161600707)) (lf 66527500755045) (lf 98965375549492)) (node (node (lf 161635054706722) (lf 9150593966940080570422) (lf 161635054706722) (lf 161635054706722)) (node (lf 121510062301387) (lf 936839987327189000) (lf 121510062301387) (lf 121510062301387)) (lf 2040055) (lf 774704905331245084))) (node (node (node (lf 1302667) (lf 810742495758942252) (lf 1302667) (lf 1302667)) (node (lf 6863008549520194945170) (lf 112157300195400) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1843413) (lf 6493992585651732906004) (lf 1843413) (lf 1843413)) (lf 3408183)) (node (node (lf 12282224791) (lf 94565517049900) (lf 12282224791) (lf 12282224791)) (node (lf 12953559197) (lf 8486529211176512684116) (lf 12953559197) (lf 12953559197)) (node (lf 1859683) (lf 909828291207708714) (lf 1859683) (lf 1859683)) (lf 3473785)) (node (node (lf 14966841503) (lf 981883681927544884) (lf 14966841503) (lf 14966841503)) (node (lf 117111747289221) (lf 134704134553680) (lf 117111747289221) (lf 117111747289221)) (lf 7181262891) (lf 125353386082376)) (node (node (lf 127555161342116) (lf 102262098165818) (lf 127555161342116) (lf 127555161342116)) (node (lf 13893198023) (lf 130854232637448) (lf 13893198023) (lf 13893198023)) (lf 16712016057) (lf 8412535038512355262492))) (node (node (node (lf 663561) (lf 8412553061706957799468) (lf 663561) (lf 663561)) (node (lf 11437512784544503578646) (lf 123152819290184) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 990912328639266970) (lf 8560226080294565445652) (lf 990912328639266970) (lf 990912328639266970)) (lf 3260743)) (node (node (lf 1269787) (lf 8412553066105004310580) (lf 1269787) (lf 1269787)) (node (lf 12819292335) (lf 8486529212276024311894) (lf 12819292335) (lf 12819292335)) (node (lf 6778806309) (lf 1044943977549987910) (lf 6778806309) (lf 6778806309)) (lf 963856091493089308)) (node (node (lf 2885984291) (lf 8412553067204515938358) (lf 2885984291) (lf 2885984291)) (node (lf 1035945575865442438) (lf 792714901499052040) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 131407076245678) (lf 981902375571374166)) (node (node (lf 3288703019) (lf 9150548933142830039098) (lf 3288703019) (lf 3288703019)) (node (lf 15034097870) (lf 6124985642184786214924) (lf 15034097870) (lf 15034097870)) (lf 140753998954686) (lf 8412580074508629049372))))) (node (node (node (node (node (lf 1106053) (lf 954848888547246108) (lf 1106053) (lf 1106053)) (node (lf 3020201997) (lf 1008908578629353530) (lf 3020201997) (lf 3020201997)) (node (lf 6107619411) (lf 8559955859918876213260) (lf 6107619411) (lf 6107619411)) (lf 2105537)) (node (node (lf 1812111379) (lf 8412580083304722071596) (lf 1812111379) (lf 1812111379)) (node (lf 135802505322647) (lf 1117018059967332424) (lf 135802505322647) (lf 135802505322647)) (node (lf 14832853149) (lf 7674566193072293806102) (lf 14832853149) (lf 14832853149)) (lf 3244363)) (node (node (lf 120407194837147) (lf 864790089333997620) (lf 120407194837147) (lf 120407194837147)) (node (lf 175926223028272) (lf 1035945569556414550) (lf 175926223028272) (lf 175926223028272)) (node (lf 128108474425509) (lf 7305793463174249873470) (lf 128108474425509) (lf 128108474425509)) (lf 85771235967004)) (node (node (lf 12013838499) (lf 864791191127326774) (lf 12013838499) (lf 12013838499)) (node (lf 57729796874311) (lf 936830091722391560) (lf 57729796874311) (lf 57729796874311)) (lf 13577312605488242360368) (lf 1117010364392734806))) (node (node (node (lf 2483200005) (lf 8486457122796149047324) (lf 2483200005) (lf 2483200005)) (node (lf 11745452199) (lf 8043735284817523802176) (lf 11745452199) (lf 11745452199)) (node (lf 1531270608053633044) (lf 828753600296828940) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3277077)) (node (node (lf 46732801187861) (lf 7896161321232462676012) (lf 46732801187861) (lf 46732801187861)) (node (lf 12953526453) (lf 981896876067078220) (lf 12953526453) (lf 12953526453)) (node (lf 15101321375) (lf 828759099197227040) (lf 15101321375) (lf 15101321375)) (lf 3490139)) (node (node (lf 1279039888305635348) (lf 1035926877187407924) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 9445602264933595480224) (lf 1117012562409291866) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 131407277777063) (lf 94567060602924)) (node (node (lf 15369347237) (lf 8412679167994082541622) (lf 15369347237) (lf 15369347237)) (node (lf 120410416439491) (lf 855771894291628040) (lf 120410416439491) (lf 120410416439491)) (lf 2040053) (lf 136348770959466))) (node (node (node (lf 1400971) (lf 8486511165991677591580) (lf 1400971) (lf 1400971)) (node (lf 3557187619) (lf 1008911876761583680) (lf 3557187619) (lf 3557187619)) (node (lf 14967038151) (lf 7010456383720266088468) (lf 14967038151) (lf 14967038151)) (lf 3309861)) (node (node (lf 99516339626117) (lf 981879284283686956) (lf 99516339626117) (lf 99516339626117)) (node (lf 855787295844221098) (lf 963886876006727764) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 15101321425) (lf 936849888569327652) (lf 15101321425) (lf 15101321425)) (lf 3506545)) (node (node (lf 8117414157133615939724) (lf 954862084163272756) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1613893) (lf 1117019159479058534) (lf 1613893) (lf 1613893)) (lf 66528037642341) (lf 1008906381149601846)) (node (node (lf 8486322024707295297670) (lf 1035927976967716918) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 114912724033677) (lf 891809487940616200) (lf 114912724033677) (lf 114912724033677)) (lf 2023607) (lf 810733699665920028))) (node (node (node (lf 1695879) (lf 810742498040643628) (lf 1695879) (lf 1695879)) (node (lf 169328347742228) (lf 1026937269984591944) (lf 169328347742228) (lf 169328347742228)) (node (lf 52232909840411) (lf 7674638249566820237332) (lf 52232909840411) (lf 52232909840411)) (lf 3440955)) (node (node (lf 7896026205551422750854) (lf 7896026217641687826484) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1564735) (lf 9150621005030519259220) (lf 1564735) (lf 1564735)) (node (lf 7181459491) (lf 936849889374634032) (lf 7181459491) (lf 7181459491)) (lf 3416479)) (node (node (lf 10805829789) (lf 1008905280094470196) (lf 10805829789) (lf 10805829789)) (node (lf 1026932878448541828) (lf 720652908340805640) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 876589) (lf 9329049672)) (node (node (lf 58827831877675) (lf 918836586081779770) (lf 58827831877675) (lf 58827831877675)) (node (lf 16040845519) (lf 891820483057057800) (lf 16040845519) (lf 16040845519)) (lf 2007261) (lf 7527109337371195686940)))) (node (node (node (node (lf 1597573) (lf 85769021095964) (lf 1597573) (lf 1597573)) (node (lf 97318390243469) (lf 1026922977138868282) (lf 97318390243469) (lf 97318390243469)) (node (lf 14295916739) (lf 7010456379322219577356) (lf 14295916739) (lf 14295916739)) (lf 3162371)) (node (node (lf 12013707411) (lf 918828887084433452) (lf 12013707411) (lf 12013707411)) (node (lf 9076626847213796245654) (lf 7517061192) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14832804045) (lf 1044936278686892054) (lf 14832804045) (lf 14832804045)) (lf 3424597)) (node (node (lf 120409073901723) (lf 8265006135112823734324) (lf 120409073901723) (lf 120409073901723)) (node (lf 106115691421857) (lf 1117010363386036310) (lf 106115691421857) (lf 106115691421857)) (node (lf 1099005867797004452) (lf 8560181070686570725444) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 1116978478823964700)) (node (node (lf 15235113123) (lf 100062672257078) (lf 15235113123) (lf 15235113123)) (node (lf 44535120437257) (lf 720658405899026440) (lf 44535120437257) (lf 44535120437257)) (lf 679987) (lf 119856096477274))) (node (node (node (lf 11074117765) (lf 8043744272225569259548) (lf 11074117765) (lf 11074117765)) (node (lf 16040452263) (lf 954868681635692608) (lf 16040452263) (lf 16040452263)) (node (lf 14295916693) (lf 882806691430170636) (lf 14295916693) (lf 14295916693)) (lf 3277079)) (node (node (lf 10537312403) (lf 8486457131592242069548) (lf 10537312403) (lf 10537312403)) (node (lf 16711688377) (lf 1008918473831350348) (lf 16711688377) (lf 16711688377)) (node (lf 14967070927) (lf 8560081971703559094304) (lf 14967070927) (lf 14967070927)) (lf 3408225)) (node (node (lf 88521223397517) (lf 7822338320538517733428) (lf 88521223397517) (lf 88521223397517)) (node (lf 6644342851) (lf 9150612004428334268512) (lf 6644342851) (lf 6644342851)) (lf 9076870068535266394278) (lf 837768496066019380)) (node (node (lf 99517413499013) (lf 9150548930943806783542) (lf 99517413499013) (lf 99517413499013)) (node (lf 1679437) (lf 936836688792256520) (lf 1679437) (lf 1679437)) (lf 2023543) (lf 7527046286976412385308))) (node (node (node (lf 95118293049477) (lf 1026906484464451612) (lf 95118293049477) (lf 95118293049477)) (node (lf 12148170915) (lf 1026926275271098432) (lf 12148170915) (lf 12148170915)) (node (lf 16577650839) (lf 828750302298767380) (lf 16577650839) (lf 16577650839)) (lf 3244331)) (node (node (lf 7822230220957683957892) (lf 1008900882047959084) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 855786745484361882) (lf 8486484175180238897236) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15101305041) (lf 828759099599880230) (lf 15101305041) (lf 15101305041)) (lf 3506547)) (node (node (lf 12819112095) (lf 8412679166894570913844) (lf 12819112095) (lf 12819112095)) (node (lf 55531042054213) (lf 134701985955848) (lf 55531042054213) (lf 55531042054213)) (lf 15638257893) (lf 981886982677020730)) (node (node (lf 15637880999) (lf 1116992771199942710) (lf 15637880999) (lf 15637880999)) (node (lf 990906280989769868) (lf 104465953177608) (lf 990906280989769868) (lf 990906280989769868)) (lf 2039929) (lf 8412526031313100505116))) (node (node (node (lf 927837191354269830) (lf 8043600165833586163756) (lf 927837191354269830) (lf 927837191354269830)) (node (lf 9002839869819446395028) (lf 1117009263874179144) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1558295504352788506) (lf 1044936278552674324) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3375425)) (node (node (lf 1319063) (lf 8486322028001467220020) (lf 1319063) (lf 1319063)) (node (lf 106115691372703) (lf 8265123247394833252438) (lf 106115691372703) (lf 106115691372703)) (node (lf 15369789603) (lf 891820490707484740) (lf 15369789603) (lf 15369789603)) (lf 837755301926486044)) (node (node (lf 12953329821) (lf 1026919678603984948) (lf 12953329821) (lf 12953329821)) (node (lf 1468220762355195970) (lf 891789696731021320) (lf 1468220762355195970) (lf 1468220762355195970)) (lf 827469) (lf 112159515082828)) (node (node (lf 6862972516324592599178) (lf 8486457139288823463994) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 62127843418185) (lf 1044943972181000200) (lf 62127843418185) (lf 62127843418185)) (lf 17249001695) (lf 837755299711893532)))) (node (node (node (node (lf 1204363) (lf 8486421093999130017820) (lf 1204363) (lf 1204363)) (node (lf 792728653582860428) (lf 1116994970223198266) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14430134419) (lf 6125039685380314759180) (lf 14430134419) (lf 14430134419)) (lf 3293443)) (node (node (lf 14161207443) (lf 94565516771372) (lf 14161207443) (lf 14161207443)) (node (lf 12416639157) (lf 8412670172889455689804) (lf 12416639157) (lf 12416639157)) (node (lf 53332690034775) (lf 7231844337501482516506) (lf 53332690034775) (lf 53332690034775)) (lf 3359063)) (node (node (lf 8043618172539944263818) (lf 864790092018352180) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 141300197744801) (lf 9150593986731289870426) (lf 141300197744801) (lf 141300197744801)) (node (lf 57731273252903) (lf 8560226107782356140102) (lf 57731273252903) (lf 57731273252903)) (lf 918828891312324652)) (node (node (lf 10773348923200854310916) (lf 918834386655871030) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12101532526851584983048) (lf 936831191234035720) (lf 12101532526851584983048) (lf 12101532526851584983048)) (lf 2007219) (lf 123154362925152))) (node (node (node (lf 13221798021) (lf 963856089681149980) (lf 13221798021) (lf 13221798021)) (node (lf 11879702701) (lf 963875880487796800) (lf 11879702701) (lf 11879702701)) (node (lf 9003002017000365523092) (lf 999900281742016524) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3375389)) (node (node (lf 117108525670547) (lf 8043744281021662281772) (lf 117108525670547) (lf 117108525670547)) (node (lf 1414164371814629418) (lf 1026932872743518284) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 8265145767599913156766) (lf 936849888300892192) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3539297)) (node (node (lf 103914386186381) (lf 8486421107193269551156) (lf 103914386186381) (lf 103914386186381)) (node (lf 14161584323) (lf 1117015860944175200) (lf 14161584323) (lf 14161584323)) (lf 9076870067985174806694) (lf 98965107064884)) (node (node (lf 8412526040113556504708) (lf 8412724203990356328502) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5167996941) (lf 936838887815544840) (lf 5167996941) (lf 5167996941)) (lf 7986798679) (lf 8412490002516081475612))) (node (node (node (lf 774704907278172292) (lf 1116978477548781596) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 12282388627) (lf 105560633327680) (lf 12282388627) (lf 12282388627)) (node (lf 1761493) (lf 7674566191972782178324) (lf 1761493) (lf 1761493)) (lf 3506485)) (node (node (lf 1252047979033059346) (lf 9150611975841031946284) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 12685107357) (lf 1008922871877861460) (lf 12685107357) (lf 12685107357)) (node (lf 17248821409) (lf 936849888703545382) (lf 17248821409) (lf 17248821409)) (lf 3408249)) (node (node (lf 14966579355) (lf 8265123228703135580212) (lf 14966579355) (lf 14966579355)) (node (lf 125907840311491) (lf 134705744510984) (lf 125907840311491) (lf 125907840311491)) (lf 7449960523) (lf 981890281211904064)) (node (node (lf 15637881009) (lf 8265006138411358617658) (lf 15637881009) (lf 15637881009)) (node (lf 14027448519) (lf 114361557975048) (lf 14027448519) (lf 14027448519)) (lf 25233924200) (lf 9150395794262824747036))) (node (node (node (lf 663565) (lf 7527109346167288709164) (lf 663565) (lf 663565)) (node (lf 30239992635415) (lf 119854284357704) (lf 30239992635415) (lf 30239992635415)) (node (lf 999920078253867210) (lf 8191246162823429537812) (lf 999920078253867210) (lf 999920078253867210)) (lf 3522881)) (node (node (lf 1515669) (lf 7822257255745224917044) (lf 1515669) (lf 1515669)) (node (lf 12819325111) (lf 9150566962934502342742) (lf 12819325111) (lf 12819325111)) (node (lf 1876069) (lf 909835988728627270) (lf 1876069) (lf 1876069)) (lf 954848891969896476)) (node (node (lf 1008911880453079196) (lf 98963563561012) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 963883583311200390) (lf 693635708220506120) (lf 963883583311200390) (lf 963883583311200390)) (lf 62129856929895) (lf 1008922874092453972)) (node (node (lf 1417261) (lf 8412679170193105797178) (lf 1417261) (lf 1417261)) (node (lf 123709085573325) (lf 1044957166320730120) (lf 123709085573325) (lf 123709085573325)) (lf 16040845503) (lf 7822284264148849655836)))) (node (node (node (node (lf 1597587) (lf 7896161312436369653788) (lf 1597587) (lf 1597587)) (node (lf 11879702699) (lf 105560633049152) (lf 11879702699) (lf 11879702699)) (node (lf 1744981) (lf 7231844329804901122060) (lf 1744981) (lf 1744981)) (lf 3383707)) (node (node (lf 1220629) (lf 8265060173910305767468) (lf 1220629) (lf 1220629)) (node (lf 136902151184567) (lf 963882477557563468) (lf 136902151184567) (lf 136902151184567)) (node (lf 15101321435) (lf 936849887898239002) (lf 15101321435) (lf 15101321435)) (lf 3539287)) (node (node (lf 18143888236565) (lf 963869282075738164) (lf 18143888236565) (lf 18143888236565)) (node (lf 141300197630113) (lf 9150612001129799385178) (lf 141300197630113) (lf 141300197630113)) (lf 108202919607636519910162470) (lf 1008900883859898412)) (node (node (lf 125905692565667) (lf 8412670160794827784246) (lf 125905692565667) (lf 125905692565667)) (node (lf 1486246156249423938) (lf 738678302235164680) (lf 1486246156249423938) (lf 1486246156249423938)) (lf 1859795) (lf 125353654616164))) (node (node (node (lf 1630343) (lf 981870487788011548) (lf 1630343) (lf 1630343)) (node (lf 105564995961004) (lf 981890278997311552) (lf 105564995961004) (lf 105564995961004)) (node (lf 12618104422856248672278) (lf 8781695091172493295628) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3522845)) (node (node (lf 14295474325) (lf 9150548925446248644652) (lf 14295474325) (lf 14295474325)) (node (lf 105016045559963) (lf 1117004865827848268) (lf 105016045559963) (lf 105016045559963)) (node (lf 193520556818464) (lf 8560172043696106668064) (lf 193520556818464) (lf 193520556818464)) (lf 3457383)) (node (node (lf 103914386137229) (lf 8043735278220454035508) (lf 103914386137229) (lf 103914386137229)) (node (lf 15235342531) (lf 1117018059967381604) (lf 15235342531) (lf 15235342531)) (lf 57731273498697) (lf 837769595577647158)) (node (node (lf 12282290339) (lf 8486529194683838267446) (lf 12282290339) (lf 12282290339)) (node (lf 114912724082829) (lf 936842186350477320) (lf 114912724082829) (lf 114912724082829)) (lf 16712130791) (lf 9150359765465805717532))) (node (node (node (lf 1433739) (lf 7527082324569524437036) (lf 1433739) (lf 1433739)) (node (lf 1482805) (lf 112157702848584) (lf 1482805) (lf 1482805)) (node (lf 2040021) (lf 828753600833699860) (lf 2040021) (lf 2040021)) (lf 3424567)) (node (node (lf 14429708439) (lf 1116987273641803820) (lf 14429708439) (lf 14429708439)) (node (lf 12685058221) (lf 1026937270387376212) (lf 12685058221) (lf 12685058221)) (node (lf 6913040483) (lf 999900283755282474) (lf 6913040483) (lf 6913040483)) (lf 3506553)) (node (node (lf 1318945) (lf 981883682330198068) (lf 1318945) (lf 1318945)) (node (lf 125907840311429) (lf 134705745166440) (lf 125907840311429) (lf 125907840311429)) (lf 61030076604459) (lf 126452897726536)) (node (node (lf 127555698213028) (lf 1116994970222919738) (lf 127555698213028) (lf 127555698213028)) (node (lf 14966972619) (lf 882809985133166600) (lf 14966972619) (lf 14966972619)) (lf 9445854497302812360888) (lf 8486322014807327686684))) (node (node (node (lf 401441) (lf 837764095804915756) (lf 401441) (lf 401441)) (node (lf 105015642841255) (lf 1117015860944044104) (lf 105015642841255) (lf 105015642841255)) (node (lf 999919527894007962) (lf 8560289130689348747284) (lf 999919527894007962) (lf 999919527894007962)) (lf 3342663)) (node (node (lf 32437539397651) (lf 8486340042399976734772) (lf 32437539397651) (lf 32437539397651)) (node (lf 12819292319) (lf 1026938369899003990) (lf 12819292319) (lf 12819292319)) (node (lf 7047258181) (lf 936859785516154954) (lf 7047258181) (lf 7047258181)) (lf 981870490002604060)) (node (node (lf 6644080675) (lf 837769593363054646) (lf 6644080675) (lf 6644080675)) (node (lf 8486466157489704943750) (lf 101165002031112) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 7584210993) (lf 1008923973335646294)) (node (node (lf 24741897609229) (lf 8412697184591615311930) (lf 24741897609229) (lf 24741897609229)) (node (lf 15034097868) (lf 6493920523659648335884) (lf 15034097868) (lf 15034097868)) (lf 140753462083774) (lf 8486367050803601473564))))) (node (node (node (node (node (lf 1138821) (lf 1008892084880998428) (lf 1138821) (lf 1138821)) (node (lf 103915728511147) (lf 9150593969139103825978) (lf 103915728511147) (lf 103915728511147)) (node (lf 6107586627) (lf 5903633720499123699724) (lf 6107586627) (lf 6107586627)) (lf 17249018081)) (node (node (lf 1812127763) (lf 864785693569187884) (lf 1812127763) (lf 1812127763)) (node (lf 7010591510958326464662) (lf 126450951569480) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101305045) (lf 828753600967917590) (lf 15101305045) (lf 15101305045)) (lf 3260747)) (node (node (lf 102814874558611) (lf 7822284277342989189172) (lf 102814874558611) (lf 102814874558611)) (node (lf 175926223028256) (lf 9150621006130030886998) (lf 175926223028256) (lf 175926223028256)) (node (lf 125909316706469) (lf 8560172060188781084734) (lf 125909316706469) (lf 125909316706469)) (lf 85770967580700)) (node (node (lf 15235063971) (lf 864791191529979958) (lf 15235063971) (lf 15235063971)) (node (lf 44535120453641) (lf 999880487445102600) (lf 44535120453641) (lf 44535120453641)) (lf 974931) (lf 1008926172358901850))) (node (node (node (lf 4630683653) (lf 954848890023739420) (lf 4630683653) (lf 4630683653)) (node (lf 12819226795) (lf 8265096213702441074752) (lf 12819226795) (lf 12819226795)) (node (lf 1531270608053633044) (lf 8560036924712169029644) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3293461)) (node (node (lf 46732801122309) (lf 8043735273822407524396) (lf 46732801122309) (lf 46732801122309)) (node (lf 1515701) (lf 981896876469731404) (lf 1515701) (lf 1515701)) (node (lf 122610245099727) (lf 7231916398394055458848) (lf 122610245099727) (lf 122610245099727)) (lf 3277151)) (node (node (lf 1279039888305635340) (lf 98963160629300) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 9445602264933327044768) (lf 8486529217773582450784) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 131407143526599) (lf 94567329038380)) (node (node (lf 12148056197) (lf 8486466144289054965814) (lf 12148056197) (lf 12148056197)) (node (lf 927853687049044106) (lf 882793492458504200) (lf 927853687049044106) (lf 927853687049044106)) (lf 2007269) (lf 136348770959472))) (node (node (node (lf 1663115) (lf 1008892085552283676) (lf 1663115) (lf 1663115)) (node (lf 3959873587) (lf 1008911877164236864) (lf 3959873587) (lf 3959873587)) (node (lf 16577716439) (lf 7231817312605183361044) (lf 16577716439) (lf 16577716439)) (lf 3162407)) (node (node (lf 117108525670533) (lf 9150566939844758159404) (lf 117108525670533) (lf 117108525670533)) (node (lf 855787295844221082) (lf 9150548947436481200212) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 17248821471) (lf 999900283352629284) (lf 17248821471) (lf 17248821471)) (lf 3359091)) (node (node (lf 8117414155484147122316) (lf 954862084565925940) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 46734143692867) (lf 136347495825514) (lf 46734143692867) (lf 46734143692867)) (lf 62129454227529) (lf 100064887128118)) (node (node (lf 12416508069) (lf 1035927977370370102) (lf 12416508069) (lf 12416508069)) (node (lf 121509793800333) (lf 909823886718533640) (lf 121509793800333) (lf 121509793800333)) (lf 16577781975) (lf 7822230220953321111580))) (node (node (node (lf 1433759) (lf 810742498443296812) (lf 1433759) (lf 1433759)) (node (lf 99517816152213) (lf 1035944469373550664) (lf 99517816152213) (lf 99517816152213)) (node (lf 1558297154224275530) (lf 882806691967041556) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3506491)) (node (node (lf 10805764245) (lf 8043600170231632674868) (lf 10805764245) (lf 10805764245)) (node (lf 35738356244535) (lf 116555749605460) (lf 35738356244535) (lf 35738356244535)) (node (lf 106993846205060452603936802) (lf 999900284157935664) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (lf 3383707)) (node (node (lf 123705863954589) (lf 9150593965840568942644) (lf 123705863954589) (lf 123705863954589)) (node (lf 1026937276495052932) (lf 747674506507681800) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 925797) (lf 1008918476045942860)) (node (node (lf 1342130966025822242) (lf 7896161328929044070458) (lf 1342130966025822242) (lf 1342130966025822242)) (node (lf 8781650092566125297862) (lf 936856480001851400) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 2007229) (lf 7822257242551085383708)))) (node (node (node (node (lf 1204359) (lf 85769423749148) (lf 1204359) (lf 1204359)) (node (lf 103915728511117) (lf 9150611983537613340730) (lf 103915728511117) (lf 103915728511117)) (node (lf 14295916691) (lf 7231817308207136849932) (lf 14295916691) (lf 14295916691)) (lf 3195139)) (node (node (lf 14161191059) (lf 1026915279751938092) (lf 14161191059) (lf 14161191059)) (node (lf 9076653869361651826838) (lf 136347495776328) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14832803997) (lf 6125039693076896153626) (lf 14832803997) (lf 14832803997)) (lf 3473749)) (node (node (lf 120409073868947) (lf 8412580087702768582708) (lf 120409073868947) (lf 120409073868947)) (node (lf 106115691389105) (lf 8412724223781565628506) (lf 106115691389105) (lf 106115691389105)) (node (lf 9003056068993060733092) (lf 8781541999571487998020) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 819749699509993516)) (node (node (lf 8338730055520019054755) (lf 100063074910262) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 57729259970569) (lf 101165136265224) (lf 57729259970569) (lf 57729259970569)) (lf 1666396739890462770) (lf 1026943869403299936))) (node (node (node (lf 13221601413) (lf 8412679153700431380508) (lf 13221601413) (lf 13221601413)) (node (lf 16040583343) (lf 9150539929242110165056) (lf 16040583343) (lf 16040583343)) (node (lf 14832804037) (lf 891813890684928012) (lf 14832804037) (lf 14832804037)) (lf 3326231)) (node (node (lf 12147925139) (lf 954857686116761644) (lf 12147925139) (lf 12147925139)) (node (lf 16711688377) (lf 1008918474234003532) (lf 16711688377) (lf 16711688377)) (node (lf 14967070879) (lf 855785095008075808) (lf 14967070879) (lf 14967070879)) (lf 3440993)) (node (node (lf 103914654638235) (lf 7896125296833490157620) (lf 103914654638235) (lf 103914654638235)) (node (lf 5033746499) (lf 1035951067114553440) (lf 5033746499) (lf 5033746499)) (lf 8781695141208057757862) (lf 864790093830291508)) (node (node (lf 125906229502117) (lf 8412697182392592056374) (lf 125906229502117) (lf 125906229502117)) (node (lf 44535388921925) (lf 1044923081459761160) (lf 44535388921925) (lf 44535388921925)) (lf 8121147495) (lf 7822194192156302082076))) (node (node (node (lf 112710479093893) (lf 9150611967044938924060) (lf 112710479093893) (lf 112710479093893)) (node (lf 12148170899) (lf 1026926275673751616) (lf 12148170899) (lf 12148170899)) (node (lf 122609976533143) (lf 7010483405318030360596) (lf 122609976533143) (lf 122609976533143)) (lf 3375413)) (node (node (lf 1237015) (lf 8486529189186280128556) (lf 1237015) (lf 1237015)) (node (lf 12953559227) (lf 981901274113589332) (lf 12953559227) (lf 12953559227)) (node (lf 123709890896033) (lf 882806693175001126) (lf 123709890896033) (lf 123709890896033)) (lf 3539315)) (node (node (lf 14966595743) (lf 963869283418030132) (lf 14966595743) (lf 14966595743)) (node (lf 55531042086981) (lf 16443179016) (lf 55531042086981) (lf 55531042086981)) (lf 16712016103) (lf 1008908580441292858)) (node (node (lf 12416589989) (lf 1116992771199991862) (lf 12416589989) (lf 12416589989)) (node (lf 990904631520952460) (lf 107764488110088) (lf 990904631520952460) (lf 990904631520952460)) (lf 206716307161192) (lf 8486313007608072929308))) (node (node (node (lf 106505) (lf 8264961094718503436332) (lf 106505) (lf 106505)) (node (lf 9002857884217955877012) (lf 117654858416200) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 122610245066907) (lf 7305793440084505690132) (lf 122610245066907) (lf 122610245066907)) (lf 3408193)) (node (node (lf 1515671) (lf 819754095341912116) (lf 1515671) (lf 1515671)) (node (lf 12953575607) (lf 8412697199984778100822) (lf 12953575607) (lf 12953575607)) (node (lf 15504007363) (lf 909834889216999492) (lf 15504007363) (lf 15504007363)) (lf 864776899690758172)) (node (node (lf 15100813469) (lf 9150611980239078457396) (lf 15100813469) (lf 15100813469)) (node (lf 1468229559387742274) (lf 936825693675814920) (lf 1468229559387742274) (lf 1468229559387742274)) (lf 827437) (lf 963886877550231636)) (node (node (lf 783720904639398026) (lf 954865382698156090) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 62128917192781) (lf 936859778536783880) (lf 62128917192781) (lf 62128917192781)) (lf 17248805055) (lf 837755300114546716)))) (node (node (node (node (lf 1335435) (lf 918820093004709916) (lf 1335435) (lf 1335435)) (node (lf 846773498580123788) (lf 1116994970223247418) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 14698569923) (lf 6493974566855176880140) (lf 14698569923) (lf 14698569923)) (lf 3449251)) (node (node (lf 12013756563) (lf 1116987273641525292) (lf 12013756563) (lf 12013756563)) (node (lf 12416639157) (lf 954875278302806092) (lf 12416639157) (lf 12416639157)) (node (lf 192420978090070) (lf 7305631313796454940698) (lf 192420978090070) (lf 192420978090070)) (lf 3408215)) (node (node (lf 8043618171440365453450) (lf 9150449850652492824628) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 106115557171377) (lf 8486529214475047567450) (lf 106115557171377) (lf 106115557171377)) (lf 61029808136231) (lf 954857688331354156)) (node (node (lf 11611185315) (lf 918834387058524214) (lf 11611185315) (lf 11611185315)) (node (lf 1663051) (lf 999881586956746760) (lf 1663051) (lf 1663051)) (lf 2023651) (lf 1117015861950873696))) (node (node (node (lf 882795696851353733) (lf 9150548916650155622428) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 106114751783085) (lf 963875880890449984) (lf 106114751783085) (lf 106114751783085)) (node (lf 1761367) (lf 1044936278015803404) (lf 1761367) (lf 1761367)) (lf 3391773)) (node (node (lf 117110136283283) (lf 8265105209906579554348) (lf 117110136283283) (lf 117110136283283)) (node (lf 1414164371814629402) (lf 1035940071595622476) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1843297) (lf 999900283084193824) (lf 1843297) (lf 1843297)) (lf 3309923)) (node (node (lf 88521223348365) (lf 918833287144243252) (lf 88521223348365) (lf 88521223348365)) (node (lf 15235326147) (lf 1035953266137808996) (lf 15235326147) (lf 15235326147)) (lf 1908841) (lf 98965375500340)) (node (node (lf 1368103) (lf 1008906379203444790) (lf 1368103) (lf 1368103)) (node (lf 44535388872717) (lf 792724797103849480) (lf 44535388872717) (lf 44535388872717)) (lf 7986798647) (lf 8486276978811053899804))) (node (node (node (lf 918820095354028164) (lf 1116978477548830748) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 12550824099) (lf 1116998268758081600) (lf 12550824099) (lf 12550824099)) (node (lf 1843415) (lf 8191075026037589147668) (lf 1843415) (lf 1843415)) (lf 3522869)) (node (node (lf 12282159251) (lf 1035922479409578028) (lf 12282159251) (lf 12282159251)) (node (lf 12953559221) (lf 1008922872280514644) (lf 12953559221) (lf 12953559221)) (node (lf 141302345375905) (lf 999900283486847014) (lf 141302345375905) (lf 141302345375905)) (lf 3424633)) (node (node (lf 12819095703) (lf 8412697181293080428596) (lf 12819095703) (lf 12819095703)) (node (lf 125908377182403) (lf 134702523744288) (lf 125908377182403) (lf 125908377182403)) (lf 7181459531) (lf 105562445267008)) (node (node (lf 101166882275492) (lf 9150449853951027707962) (lf 101166882275492) (lf 101166882275492)) (node (lf 14966989007) (lf 122058139484168) (lf 14966989007) (lf 14966989007)) (lf 17249018089) (lf 7822239228152575868956))) (node (node (node (lf 270345) (lf 7822257251347178405932) (lf 270345) (lf 270345)) (node (lf 34638307581975) (lf 1026943867054456904) (lf 34638307581975) (lf 34638307581975)) (node (lf 999920078253867162) (lf 8560181044298291658772) (lf 999920078253867162) (lf 999920078253867162)) (lf 3547567)) (node (node (lf 1515681) (lf 8043618184630142189620) (lf 1515681) (lf 1515681)) (node (lf 12819325103) (lf 8412724221582542372950) (lf 12819325103) (lf 12819325103)) (node (lf 7047258211) (lf 936857586492899398) (lf 7047258211) (lf 7047258211)) (lf 954848892238331932)) (node (node (lf 1335331) (lf 1116991671688314932) (lf 1335331) (lf 1335331)) (node (lf 1035941177349128326) (lf 720657306387382280) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 16040911055) (lf 116557561544788)) (node (node (lf 26941055131685) (lf 963872581952913466) (lf 26941055131685) (lf 26941055131685)) (node (lf 123159329751244) (lf 5534689831825006821388) (lf 123159329751244) (lf 123159329751244)) (lf 140753999085790) (lf 8043645193033766928412)))) (node (node (node (node (lf 1597603) (lf 8043735265026314502172) (lf 1597603) (lf 1597603)) (node (lf 11879702695) (lf 8265060184905422045248) (lf 11879702695) (lf 11879702695)) (node (lf 46734814781461) (lf 7305631306099873546252) (lf 46734814781461) (lf 46734814781461)) (lf 3227913)) (node (node (lf 29139004465171) (lf 8412634126500250615852) (lf 29139004465171) (lf 29139004465171)) (node (lf 1515703) (lf 963882477960216652) (lf 1515703) (lf 1515703)) (node (lf 123710025195679) (lf 999900282681540634) (lf 123710025195679) (lf 123710025195679)) (lf 3359067)) (node (node (lf 18143888236557) (lf 981883680853655604) (lf 18143888236557) (lf 18143888236557)) (node (lf 7121298999747529801888) (lf 1035947768579670106) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 108203214755541699262988326) (lf 1026915282100977708)) (node (node (lf 125906229436579) (lf 954863183674900534) (lf 125906229436579) (lf 125906229436579)) (node (lf 113813212455107) (lf 747685501624123400) (lf 113813212455107) (lf 113813212455107)) (lf 1859763) (lf 126453166243942))) (node (node (node (lf 145140366778372) (lf 981870488190664732) (lf 145140366778372) (lf 145140366778372)) (node (lf 1466419) (lf 981890279399964736) (lf 1466419) (lf 1466419)) (node (lf 12618104419007622332438) (lf 7674521155976508391444) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3178789)) (node (node (lf 12147925125) (lf 8265123224305089069100) (lf 12147925125) (lf 12147925125)) (node (lf 105015911276699) (lf 1117004865827897420) (lf 105015911276699) (lf 105015911276699)) (node (lf 1585320401457250336) (lf 7674737335355692335136) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3506535)) (node (node (lf 6936696433977169445004) (lf 8265096207105371308084) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 14161633475) (lf 1117018059967430756) (lf 14161633475) (lf 14161633475)) (lf 66528037642343) (lf 864791193341919286)) (node (node (lf 12282355879) (lf 1026920777712959542) (lf 12282355879) (lf 12282355879)) (node (lf 121509793849541) (lf 101166881308680) (lf 121509793849541) (lf 121509793849541)) (lf 16712130743) (lf 6715425576528734748700))) (node (node (node (lf 1695883) (lf 7896017206044386557996) (lf 1695883) (lf 1695883)) (node (lf 169328347856932) (lf 1117004865827602504) (lf 169328347856932) (lf 169328347856932)) (node (lf 2040033) (lf 6494019607249497178132) (lf 2040033) (lf 2040033)) (lf 3522871)) (node (node (lf 14429905047) (lf 1116987273641852972) (lf 14429905047) (lf 14429905047)) (node (lf 12685058205) (lf 1026937270790029396) (lf 12685058205) (lf 12685058205)) (node (lf 7181492323) (lf 8781541985277836836906) (lf 7181492323) (lf 7181492323)) (lf 3539321)) (node (node (lf 6509830173) (lf 9150566944242804670516) (lf 6509830173) (lf 6509830173)) (node (lf 125908377182341) (lf 666609712007053320) (lf 125908377182341) (lf 125908377182341)) (lf 925803) (lf 126453166161992)) (node (node (lf 127555698294950) (lf 8265060181606887161914) (lf 127555698294950) (lf 127555698294950)) (node (lf 16040714443) (lf 891817184522125320) (lf 16040714443) (lf 16040714443)) (lf 2105589) (lf 819740901202378780))) (node (node (node (lf 663585) (lf 837764096207568940) (lf 663585) (lf 663585)) (node (lf 105015642841239) (lf 1035953265466703944) (lf 105015642841239) (lf 105015642841239)) (node (lf 15101305051) (lf 828747003898052630) (lf 15101305051) (lf 15101305051)) (lf 3408201)) (node (node (lf 50031738724379) (lf 837768493851426868) (lf 50031738724379) (lf 50031738724379)) (node (lf 7084410014100092207262) (lf 1026938370301657174) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 6778560549) (lf 999913478834339920) (lf 6778560549) (lf 6778560549)) (lf 1008892087766876188)) (node (node (lf 2886000675) (lf 837769593765707830) (lf 2886000675) (lf 2886000675)) (node (lf 44535120453701) (lf 882786895388639240) (lf 44535120453701) (lf 44535120453701)) (lf 7584161873) (lf 117657073172566)) (node (node (lf 26941055082509) (lf 981886980865081402) (lf 26941055082509) (lf 26941055082509)) (node (lf 1728595) (lf 828743704692031500) (lf 1728595) (lf 1728595)) (lf 135255903944894) (lf 864776897476165660))))) (node (node (node (node (node (lf 1204357) (lf 1026906483658915868) (lf 1204357) (lf 1204357)) (node (lf 97318390292621) (lf 8486529196882861523002) (lf 97318390292621) (lf 97318390292621)) (node (lf 14430150867) (lf 6125012663782550487052) (lf 14430150867) (lf 14430150867)) (lf 17249018049)) (node (node (lf 5570256915) (lf 864785693971841068) (lf 5570256915) (lf 5570256915)) (node (lf 9076653869361651925158) (lf 126451354222664) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101305037) (lf 909828289865531414) (lf 15101305037) (lf 15101305037)) (lf 3375445)) (node (node (lf 120407060603027) (lf 7896071253637961613364) (lf 120407060603027) (lf 120407060603027)) (node (lf 175926222913568) (lf 117655261233238) (lf 175926222913568) (lf 175926222913568)) (node (lf 128108474179749) (lf 8560181067388035842110) (lf 128108474179749) (lf 128108474179749)) (lf 85771236016156)) (node (node (lf 11476983971) (lf 954863182198407222) (lf 11476983971) (lf 11476983971)) (node (lf 57729259986953) (lf 1044916484389896200) (lf 57729259986953) (lf 57729259986953)) (lf 974899) (lf 1008926172627337306))) (node (node (node (lf 4630814725) (lf 954848890426392604) (lf 4630814725) (lf 4630814725)) (node (lf 16040452267) (lf 8412670166292385923136) (lf 16040452267) (lf 16040452267)) (node (lf 186922681532436) (lf 828759097855049740) (lf 186922681532436) (lf 186922681532436)) (lf 3211543)) (node (node (lf 10182981046450943836164) (lf 8265096202707324796972) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 16711622837) (lf 9150566957436944203852) (lf 16711622837) (lf 16711622837)) (node (lf 14967070935) (lf 7305703374689027883040) (lf 14967070935) (lf 14967070935)) (lf 3318163)) (node (node (lf 1279038238836817932) (lf 98963563282484) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 9445602263833815416992) (lf 1026943867457142880) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 131407143526567) (lf 1116987274916986924)) (node (node (lf 15369412773) (lf 963870382929657910) (lf 15369412773) (lf 15369412773)) (node (lf 981897982156300426) (lf 891800691847462920) (lf 981897982156300426) (lf 981897982156300426)) (lf 2007253) (lf 6862963500321660567580))) (node (node (node (lf 1155085) (lf 8486529180390187106332) (lf 1155085) (lf 1155085)) (node (lf 12282405043) (lf 9150593972437638709312) (lf 12282405043) (lf 12282405043)) (node (lf 14967038103) (lf 7305604288900155785236) (lf 14967038103) (lf 14967038103)) (lf 3260711)) (node (node (lf 117110136348821) (lf 8412724198492798189612) (lf 117110136348821) (lf 117110136348821)) (node (lf 855787295844155546) (lf 8265123246295321624660) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 15101321377) (lf 8781541981979301953572) (lf 15101321377) (lf 15101321377)) (lf 3391859)) (node (node (lf 8117414157133615890572) (lf 9150539922645040398388) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 46734412161093) (lf 134700240912392) (lf 46734412161093) (lf 46734412161093)) (lf 66527500738633) (lf 864793392365174842)) (node (node (lf 15637733541) (lf 9150620988537844842550) (lf 15637733541) (lf 15637733541)) (node (lf 990906280989769924) (lf 936845484885409800) (lf 990906280989769924) (lf 990906280989769924)) (lf 16577781943) (lf 8043591149838238384156))) (node (node (node (lf 1695903) (lf 9150395803058917769260) (lf 1695903) (lf 1695903)) (node (lf 9002857885867424759972) (lf 116555346772040) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1558297154224275482) (lf 891813891221798932) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3522875)) (node (node (lf 12416376981) (lf 8264961099116549947444) (lf 12416376981) (lf 12416376981)) (node (lf 106115691405495) (lf 1117009263874359380) (lf 106115691405495) (lf 106115691405495)) (node (lf 15504023779) (lf 891817192172601406) (lf 15504023779) (lf 15504023779)) (lf 774704907143184412)) (node (node (lf 15100813471) (lf 8486529193584326639668) (lf 15100813471) (lf 15100813471)) (node (lf 1026937276964839556) (lf 792710503452475400) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 925773) (lf 1026932874555457612)) (node (node (lf 102816082665643) (lf 8265096210403906191418) (lf 102816082665643) (lf 102816082665643)) (node (lf 1712209) (lf 1044942872669356040) (lf 1712209) (lf 1712209)) (lf 1810621) (lf 8043618171436002656284)))) (node (node (node (node (lf 1335431) (lf 1116978477548503068) (lf 1335431) (lf 1335431)) (node (lf 103915460010125) (lf 1035930176393625658) (lf 103915460010125) (lf 103915460010125)) (node (lf 14698602707) (lf 7305604284502109274124) (lf 14698602707) (lf 14698602707)) (lf 3227907)) (node (node (lf 10403111059) (lf 1035922479140896812) (lf 10403111059) (lf 10403111059)) (node (lf 9076653868811560468630) (lf 136347495825480) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14832738461) (lf 828750302701420570) (lf 14832738461) (lf 14832738461)) (lf 3490133)) (node (node (lf 6862900449933387776138) (lf 8486367063997741006900) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 106115691389089) (lf 1008926170412744794) (lf 106115691389089) (lf 106115691389089)) (node (lf 1099004218327990436) (lf 8560226106682844512324) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 837764098019508268)) (node (node (lf 1351717) (lf 8043699250522946633782) (lf 1351717) (lf 1351717)) (node (lf 57729796874249) (lf 882787994900283400) (lf 57729796874249) (lf 57729796874249)) (lf 2023669) (lf 1035951068658057312))) (node (node (node (lf 11074183301) (lf 8486466129995403804700) (lf 11074183301) (lf 11074183301)) (node (lf 1450033) (lf 8265105220901695832128) (lf 1450033) (lf 1450033)) (node (lf 14295802005) (lf 909828289194442764) (lf 14295802005) (lf 14295802005)) (lf 3244315)) (node (node (lf 14295408787) (lf 954857686519414828) (lf 14295408787) (lf 14295408787)) (node (lf 2039993) (lf 9150593979034708475980) (lf 2039993) (lf 2039993)) (node (lf 14967038159) (lf 882806692772347936) (lf 14967038159) (lf 14967038159)) (lf 3490145)) (node (node (lf 86322065875085) (lf 8265060178308352278580) (lf 86322065875085) (lf 86322065875085)) (node (lf 13356277955) (lf 123152819372128) (lf 13356277955) (lf 13356277955)) (lf 9076843046387410583718) (lf 981883683873701940)) (node (node (lf 125905692565637) (lf 981884781439172662) (lf 125905692565637) (lf 125905692565637)) (node (lf 44535388921869) (lf 792723697592205320) (lf 44535388921869) (lf 44535388921869)) (lf 8121147479) (lf 7895981168451274506268))) (node (node (node (lf 112711552835717) (lf 1035913683719208988) (lf 112711552835717) (lf 112711552835717)) (node (lf 12550856883) (lf 9150611986836148224064) (lf 12550856883) (lf 12550856883)) (node (lf 9076798001593970114710) (lf 7231844334202947633172) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3391797)) (node (node (lf 152835740327954) (lf 1026915280154820652) (lf 152835740327954) (lf 152835740327954)) (node (lf 12685107381) (lf 981901274516242516) (lf 12685107381) (lf 12685107381)) (node (lf 17248821457) (lf 891813892429758502) (lf 17248821457) (lf 17248821457)) (lf 3252619)) (node (node (lf 10671579287) (lf 963869283820683316) (lf 10671579287) (lf 10671579287)) (node (lf 97926681079912863791333380) (lf 134703328296968) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 16712016101) (lf 102263910432826)) (node (node (lf 15637815461) (lf 7822284280641524072506) (lf 15637815461) (lf 15637815461)) (node (lf 990906280989720716) (lf 108863999754248) (lf 990906280989720716) (lf 990906280989720716)) (lf 206716307161192) (lf 810733701947621404))) (node (node (node (lf 270349) (lf 819749697295401004) (lf 270349) (lf 270349)) (node (lf 9002857885867424645268) (lf 117655261069384) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 122610245001371) (lf 8560172037099036901396) (lf 122610245001371) (lf 122610245001371)) (lf 3440961)) (node (node (lf 12416458901) (lf 819754095744565300) (lf 12416458901) (lf 12416458901)) (node (lf 12953575599) (lf 981902373625217110) (lf 12953575599) (lf 12953575599)) (node (lf 15504007331) (lf 936856486981271620) (lf 15504007331) (lf 15504007331)) (lf 85770967253020)) (node (node (lf 123708011454621) (lf 1035926877456089140) (lf 123708011454621) (lf 123708011454621)) (node (lf 127007486173379) (lf 1044912086343319560) (lf 127007486173379) (lf 127007486173379)) (lf 630829) (lf 981901276328181844)) (node (node (lf 837765199746654346) (lf 954865383100809274) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 62128917192777) (lf 999913472794427400) (lf 62128917192777) (lf 62128917192777)) (lf 16577847487) (lf 9150422815860589019164)))) (node (node (node (node (lf 1597579) (lf 918820093407363100) (lf 1597579) (lf 1597579)) (node (lf 846771849111306380) (lf 981890277923422272) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14698569875) (lf 828750301761896460) (lf 14698569875) (lf 14698569875)) (lf 3514795)) (node (node (lf 14161240211) (lf 7822338316140471222316) (lf 14161240211) (lf 14161240211)) (node (lf 12953526455) (lf 954875278705459276) (lf 12953526455) (lf 12953526455)) (node (lf 123710025195735) (lf 855785094605422618) (lf 123710025195735) (lf 123710025195735)) (lf 3424599)) (node (node (lf 8043618172539877081226) (lf 918833285130944564) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 106115557105825) (lf 1026940568922259546) (lf 106115557105825) (lf 106115557105825)) (lf 108203214782563847118798918) (lf 963864887586111532)) (node (node (lf 12148056227) (lf 8043735279319965663286) (lf 12148056227) (lf 12148056227)) (node (lf 58829979623499) (lf 720660604922314760) (lf 58829979623499) (lf 58829979623499)) (lf 2023635) (lf 125353654567012))) (node (node (node (lf 1237127) (lf 8265123215508996046876) (lf 1237127) (lf 1237127)) (node (lf 12953460911) (lf 8265123235300205346880) (lf 12953460911) (lf 12953460911)) (node (lf 52232641372183) (lf 1071957875780075532) (lf 52232641372183) (lf 52232641372183)) (lf 3440925)) (node (node (lf 10537312389) (lf 963864885371519020) (lf 10537312389) (lf 10537312389)) (node (lf 1414164371814563866) (lf 1035940071998275660) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 53332689952801) (lf 1044936279357980704) (lf 53332689952801) (lf 53332689952801)) (lf 3391845)) (node (node (lf 103914654638221) (lf 918833287546896436) (lf 103914654638221) (lf 103914654638221)) (node (lf 13624729795) (lf 9150621013826612281444) (lf 13624729795) (lf 13624729795)) (lf 62129454243941) (lf 98965107114036)) (node (node (lf 161631833481250) (lf 1008906379606097974) (lf 161631833481250) (lf 161631833481250)) (node (lf 114912724082885) (lf 101166210138120) (lf 114912724082885) (lf 114912724082885)) (lf 7986667575) (lf 774704904928591900))) (node (node (node (lf 918828891447050372) (lf 7084360466799689891884) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12550824083) (lf 1116998268758130752) (lf 12550824083) (lf 12550824083)) (node (lf 2040023) (lf 6272631656766815633428) (lf 2040023) (lf 2040023)) (lf 3359031)) (node (node (lf 14429642899) (lf 1035922479812231212) (lf 14429642899) (lf 14429642899)) (node (lf 12953559213) (lf 9150593983432754987092) (lf 12953559213) (lf 12953559213)) (node (lf 9445746397716005126304) (lf 1071957877524906022) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3449251)) (node (node (lf 14966579351) (lf 8486484157588052852788) (lf 14966579351) (lf 14966579351)) (node (lf 125908377247941) (lf 1103490771094913056) (lf 125908377247941) (lf 125908377247941)) (lf 7181459499) (lf 119855827861576)) (node (node (lf 1044936280432230564) (lf 954865381221662778) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 16040730831) (lf 127555697704968) (lf 16040730831) (lf 16040730831)) (lf 141303956185273) (lf 8264961085922410414108))) (node (node (node (lf 401417) (lf 8264979109117012951084) (lf 401417) (lf 401417)) (node (lf 11437512784544503578662) (lf 123152416637000) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 999920078253801626) (lf 8191291198819703324692) (lf 999920078253801626) (lf 999920078253801626)) (lf 3178821)) (node (node (lf 101165808402580) (lf 8264979113515059462196) (lf 101165808402580) (lf 101165808402580)) (node (lf 12819325087) (lf 1008923971792142422) (lf 12819325087) (lf 12819325087)) (node (lf 6778806341) (lf 999907981276201030) (lf 6778806341) (lf 6778806341)) (lf 963856091224653852)) (node (node (lf 2617548835) (lf 1116991671688364084) (lf 2617548835) (lf 2617548835)) (node (lf 1035945575395639430) (lf 747678904554258440) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 16040911023) (lf 116557561593940)) (node (node (lf 26941055131661) (lf 963872582355566650) (lf 26941055131661) (lf 26941055131661)) (node (lf 14027440332) (lf 5903624713299868942348) (lf 14027440332) (lf 14027440332)) (lf 140753999085758) (lf 8265006121918684200988)))) (node (node (node (node (lf 7158066364012550996100) (lf 8265096193911231774748) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12819243183) (lf 918839884214009920) (lf 12819243183) (lf 12819243183)) (node (lf 186922681647172) (lf 8560009903114404757516) (lf 186922681647172) (lf 186922681647172)) (lf 3260681)) (node (node (lf 46732801122323) (lf 918828889097732140) (lf 46732801122323) (lf 46732801122323)) (node (lf 16711622839) (lf 9150548943038434689100) (lf 16711622839) (lf 16711622839)) (node (lf 15101321431) (lf 828753601639006240) (lf 15101321431) (lf 15101321431)) (lf 3391835)) (node (node (lf 15944730714125) (lf 1008905279020531764) (lf 15944730714125) (lf 15944730714125)) (node (lf 9445602264933595545776) (lf 119854284488794) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 131407277777123) (lf 94567060553772)) (node (node (lf 12148121765) (lf 954863184077553718) (lf 12148121765) (lf 12148121765)) (node (lf 120410416455883) (lf 792721498568917000) (lf 120410416455883) (lf 120410416455883)) (lf 1728691) (lf 9060614250))) (node (node (node (lf 1155211) (lf 9150566931048665137180) (lf 1155211) (lf 1155211)) (node (lf 3691421747) (lf 9150566950839874437184) (lf 3691421747) (lf 3691421747)) (node (lf 14430134471) (lf 6125012668180596998164) (lf 14430134471) (lf 14430134471)) (lf 3227941)) (node (node (lf 14295408773) (lf 8412697176895033917484) (lf 14295408773) (lf 14295408773)) (node (lf 105015911211163) (lf 8412679184486756958292) (lf 105015911211163) (lf 105015911211163)) (node (lf 1585320401457250336) (lf 8560181050895361425440) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3285391)) (node (node (lf 8117288054694580748428) (lf 8412670159695316156468) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 15235375299) (lf 126451354255462) (lf 15235375299) (lf 15235375299)) (lf 62129454243913) (lf 963870384875814966)) (node (node (lf 15503646887) (lf 1026920778115612726) (lf 15503646887) (lf 15503646887)) (node (lf 112713566560397) (lf 855780690384781320) (lf 112713566560397) (lf 112713566560397)) (lf 2023655) (lf 6862999529118679597084))) (node (node (node (lf 1302663) (lf 8412526040109193527340) (lf 1302663) (lf 1302663)) (node (lf 169328347856916) (lf 981901273039798344) (lf 169328347856916) (lf 169328347856916)) (node (lf 136354475983060) (lf 828759098391920660) (lf 136354475983060) (lf 136354475983060)) (lf 3359035)) (node (node (lf 118209782145171) (lf 7084369478396991160372) (lf 118209782145171) (lf 118209782145171)) (node (lf 12684992669) (lf 9150611997831264501844) (lf 12684992669) (lf 12684992669)) (node (lf 6913024035) (lf 882806693846089776) (lf 6913024035) (lf 6913024035)) (lf 3187075)) (node (node (lf 53330676293661) (lf 8412724202890844700724) (lf 53330676293661) (lf 53330676293661)) (node (lf 1026937276964839618) (lf 675616911396012040) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 876645) (lf 9060565064)) (node (node (lf 127555698294948) (lf 8412634134196832010298) (lf 127555698294948) (lf 127555698294948)) (node (lf 14966972615) (lf 936853181466918920) (lf 14966972615) (lf 14966972615)) (lf 2105565) (lf 819740901605031964))) (node (node (node (lf 663601) (lf 7527136367765052981292) (lf 663601) (lf 663601)) (node (lf 100617327796375) (lf 125351439925320) (lf 100617327796375) (lf 100617327796375)) (node (lf 14832853205) (lf 828750302432985110) (lf 14832853205) (lf 14832853205)) (lf 3457353)) (node (node (lf 1270046982634954770) (lf 837768494254080052) (lf 1270046982634954770) (lf 1270046982634954770)) (node (lf 1581121) (lf 9150611998930776129622) (lf 1581121) (lf 1581121)) (node (lf 13134550210374361710628) (lf 1044949475108126800) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 1026906486276390940)) (node (node (lf 11208532131) (lf 7822284278442500816950) (lf 11208532131) (lf 11208532131)) (node (lf 57729259987013) (lf 891794094777597960) (lf 57729259987013) (lf 57729259987013)) (lf 7584161841) (lf 117656804786262)) (node (node (lf 3288703013) (lf 9150566947541339553850) (lf 3288703013) (lf 3288703013)) (node (lf 5839167571) (lf 7010429357724455305228) (lf 5839167571) (lf 5839167571)) (lf 2105593) (lf 864776897878818844))))))
set_option maxRecDepth 524288 in
private def p26324 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x388601f806a9c3f179c1e34e1d890211e270dc32f06e51ad635c86b49c3300b402a4e17874e0ea41988d3e9c2b12240a34e13844238461eb8578894b1294707c40f08e538360a7808f021d34862368d209c1709d40674649881e11f424b8472812f043c089809708e506e632481b8826f04dc2f445298a4a14a42d04e09841a17a2703c21f047538162e185f49c070cec19c85a09c030b741334dff89a20fea6dbc275010236dc31580ce86371ac41b0431786360c5c2f44dfd87a60dd26fdc5950bb537e61238266862b0c542f44df78b82180424f85f89beb088411d4df3841a08ea264c4c902e537c630185f69bdf122c2f44de5843e05646f244cd82f2079426681929bdb0ca41b54de782aa00dc6f64ddb8d620d922c6c4010b191b961ef83728ccf0f4c1b9461181a23544308420f841e17a22c6c6670b191b8e26183f88dc303446ed81008daf1b5c17e44d389a617a236fc6130c991b5e11685f48d9f01a417e46cd8b8217d2365c13700a51b266db862b1bdd1b0628383648d7f1a6436246bb865e0d92358c3350666168231fc6010b82127c2fa44cd8c7e192a146c4cd07f10a16142859905191a5e01d8de68ceb1b5c34b465b8dae196a31ac6e30c69183e367860e8c7f1b3c31f460b8dbe182a339c6750ce5199e33a86668cab19d432a463b8cea18ea357c6b10d5d1a8e35886a28d331ac434c468f8d621a3a31cc6b10c711ae636086ba8cff1b0433f46138dca184a353c6e50d71139635384e48c871a9c32146a58d7e1a92306c6e10c191636366858c8d8b1b2c2c646b58d921632309c6c50b19139635a84e48003184c00046118c220002307c60f0001183630680008c17182c0004def810a033a6b7c0431add35962d18d6480af00fc02b450b8b4a142a135c5a904d509b62d4826c874b01141d241c38072070a0f8c04303e107ae02181ea83db010c0f641ef808607ba694c0431a510dd601d837481c700dc0714055807e0152029c03f00a514462d285108a1b1694286450f8b4a143a219c5a7086509a62d4826884df16a413742678b52099a2edc5a30bb534860208d2082230104088410f8082043a08ac04102290dde01d837686f300ec1bc437380760dca6a7c5a91a9d352e19b8d4a9a2f00e468b4ded845a370a09fc3c307ed04f609f85e70279374e16d82109a8713246a1437b80760dea192c5df0bce0c7a18ec3250bc20c72324c0011ba619226f5c04102a637926f4c0d5013134ae0218d2a9bcf0f4c0354de587aa01aa6f1c23700d5188e35f86228d031b843404de18086086c03543a7808a0e9a1d4c0450751377e1d4801100d51b1e37186c70b19377626883f89bb718a4317467b80d20fe2334c6690cf537666ea83069baf100c24984668cc31b8c3304dbd807e082c6de4dd58daa19ba6e9c6a70c25185e30b868e9ba3359c25d469f8dc61a7a335c6290c95197e335865e8dab1b5c36a46898dc61a226e7c24104bd373614e82869b97368c12e4dc9848209726e3c6550cea1b7468f4dc58caa19d436e85d09b870f5c035461d8d9e18726e0c6e50cbd36fe6d185ce9b4b36942e74dbd8056014a6ddc32d086e0db2342c0450c8f0f4403546298d9e18a2322c6df0c8918c631886bf0d09044e02081128c5718ac35f86468c431b843104db9808636e26a4c0451a9136e611281ee822f010408b4db782fa06da08bc08f022d36d62ae88dc9b67010408b465d87de15246b446198c3219726c5cd8b0cbd36c62108daf8d1e174430bc6170db536b606e828a9b5716b42a085cc9b5303f40914da78d1e090430b865304bd36066c0865e9b4b097c6d1c6d30c9f1b8c3274d9d8da61742349c5a91b39185636a86150cde0c0a30dc6930c361b442e84da187fe10826cfc5b306d210e26cec24704d1366e2c5825e9b33061400f4d9782be12ea6cac6af0c2e19c41824d938802119a335c61b0cd60c126c8c30504f219ac32bc6e50cad363e0af83049b1b100c2334d87859e361a328c651060a18543374d8b8dca19326c3c2a51b0d362611f825e9b0f169c12480c104d11a2e36b868a9b0b16e42fb4d838d0e1a76372869c9b031b943684d7f8c2a196c13c4d7d88721a1c6bdc6e50d2535e616282c704aa07b26bbcd710b4135d631b8d738dae19426b8c019003613c26b7c18b044e07b26b6c2d90bd135ae2458357078d35a62e684b91acf1b5436b86ac8a1316942844d658bfe176a6b1c3ff083d3586003801b06c1357e0c181810591357616282c90086060411281ec9ab70ba41624d598b520a8416a82669aaf0b44164444d87be055c22684b29aab180c6a9c2d70bd1354635f862a9a9f0b3c12482669a9b0174031801e830b060c0c285a09a9700ec1ec83729a930f6c1d44d4791ba0b4450a4d45890e0f2a6a1c3d51a8305342594d3f890e0f3a69ec05f02e5222644482d113a934ee2648d3987aa0fe226ac06502e5133626a84cd0bd134de2d481a70a2134d601d832f06e934ce0d8819d003d34c62c88d2f891e0b7c2f44d2d891e17a2695c22703dd34a60c381ea8d6f1b8c35b4d278b22349624385e89a4716bc2e84d21812e044268fc5b10ba13476205840d003d346e2e8858704b9346668c8563034e25ca68cc1a3034e2192159c24505ca0aca68bc1870446070a557c493080611921f5c3eb07de2aba68ac3690721) (q (ReplayFast.packedGroup 6 0x196437a8773189a1dba32cc2a90dda310437386070bb610d402e805909660914022803f07fe1c6432c86fd0f0e03f438685f905c61c6c15a83c90cc60d0c73546598926196238dc05d07f11c6601f8c330086336c0fb81fb19ca073c66246e7886a017402c84b300821c6c3738719189b03f42498c9c988331043a68c970e1a1d3602e8045007e1d32620c481192e1204386476982e20c9a38ac6c50d1e107a389c48f07951c362b7876881db03b4154870d1afe1c5412285b10e2530a66258c41023a2ff2390c47d18511c4e02280430ba21b4c62687131b8e1b1c39085550aae33626e3c04500820ff42008e1d0e3135fe6bf870c9b231b4c3278dce9aff35fc01f80411b221b9c16c80bb028936463d2871901fa347c369869f08b2114c38d8dd70e2d35fe2458c97989a1c4a648cdc504bd31362b0872098330b6401f80411831310e6e3825e98530114020849b08ed3066244816f0285302e29a850a8ed3158c3b44bff880210823d2c045008211fc3a047a18ca61a3c6d0479b88421d4e12f874b8caa1a423a2c03f008608523a0c40908f11cf601f8043042d039602c80e50026038c22b873b8f4615743d2472b8c0617e2394c49108cd186616d86188c930b5c01f80430c911c962b487a48cb315a43c540ed8cb215a43d040e581da039417180590026038c2ef85c1088e17e237dc043007e179c32446ed8e8a1c32375c55d0ace1da2374c40f094e11ea072c0ed01ca1ba411c865a8dd3179c01f8043042a196e32c87a10ad21c8232cc55d0ac61c92324c2390429039e07385650abe1e82073c7970aba1e6a072c0ed0dd60394073873c8c33067c10b40e78bce00fc02187450e1a085410b822f031e0c0c336864f1b92067c39440e581da179c39d86eb019a00fc02182450b62039437682790cb2196c330866f05660c0c11781f9042a1b9a072c05900b60bf439d86eb0026038c022803f0c32039432481730dd2039c6148041192d1ba601f80410e56302a072c0e50df518662d88245019a310a076c74101da03ac074873b0dd618646bf86e88c331bac02c801301c618643a080ed01d603a4229873b019a35fc648461980260164071844701da112c074873b0dd60334301874b0ea6186437447538dd603a4076874101d635fa3a5c23d048a090473087288e83004c02c80e3089603a4223874b0dd603343a086fb0c06091430cc61905c617e230cc5b10c311cae5ff8c4d023e306237dc6eb0e761bec3a085b1048a033402d8059007e0bf43a982e50e5609e45ff82b50cc21962648c5b1048a1bd4376840105ca09e432c86610d8e0acc2ab87029817302c6484d7f81fa00fc0208c8f18120484620461984f2174430c86dc988703f415a8d7f0cc51d462d48e648e8b158c3a2474d87f20f2a072c0e500260164073873b01c61d0437d874d0ea51d2e0228041081e11e23a4c03f008212240b681428e5716c412282e51b211bae395873b0dd51d1e30b84208e7700fc02080e901d604f2395c73b0026016407180cd008a0104621874708ae1d442d886030882111c22980e901d611ec3a4874b0802174436986d10d12195c2108e95014609e439582e31c513a5611e823f1cc21caa656c2d71d291c3e38785690e9d310e1548cac9817310c0908c0a97ff046c08e8bfe995b03b43a3c7470e76004c02c80e300b60bf43a6811900b2004c071805b05fa37dc0b9474d807e3b5461482e50e9930a6614811d19591d3676a803f1bee1d340af8c17023e03a46254ed58082323c64b815f05ca37dc3a64ed3805a015a101c64f0406098a0c4c189031616822eec5e10bba09542d0818b05913b46249869f0d5612ea767c05705be0152766c07100f62d8a765c0bd04dd3b2610380569d8f052c0354ec5829a01aa761c3e106f13b060a5821f06220bf275fc5470a862a1a75ec53d0a8214e45404e53881e394a75dce3f1a3d3ae61f085f49d6f110c19d85f50a4a0dd275ac6050bd13ace10f82fc9d63010c112806a9d5f02546d94ead8cda0c12755c033003d3aa630085f49d4f13b4752c5c70b413a8e0a7808f01c53a861ef83789d070f647414e9f848e0b7413442bf82a20afc11282fc9d3b35cc3374e9b85ce093c1614e99891e01440a34e9787ee135a74ac239064d3a4e05c82689d23067c1334e8f81820a8c1344e8d8c0e17a2745c40f08e93a26044810e9d0f18d43554e858686107a741c33706e90d9e028821886bf0d7c00583669d0300b41df833106c139fe2ce850e9cfb09241644e7b881210ca73cc1ad04d939de151826e9ceb04240a24e7381ba39c62e4844e9cdf17241444e6d85aa069c1374e6b8d16107a734c59b0a161424019833306c1399e0cc801e9ccb0b542f44e63848e09aa730c2d504d1397e1ab850e9cbb198c6b98dce9cb7172406e82889cb3124423a4e578906394a72ac6ab0971394e08484749ca313ac00f4e4f8d561ab434486d5084216142e84e4d89d613a400f4e4b8b0e1742724c421083e026c1a18147079e056c1f384c09c8f10242394e458b2e11ca721c5a50bd1390616885e89c7f3754182416582ca01aa71ec0c704d938ee11685789c73028c0934e3785c60c1271acdc10c6538ce12082b89c6308e418f4e2f8be20b12716c15f024938ae6eb8e270d4138a616a83209c4f1b542e84e2587ba15e2711c40108d5) (ReplayFast.packedGroup 6 0xdc76d84cf0eda17a41b48437192a321c63e847708c6152c3c4476d8686115422e876d18e61e0a63bc78500c600dc1fc84d101ed312e3c28063085e31dc6ee8c4a98ef00dc77b47858f0a31a45e980f11e0d1e163c2838516f603c463b47858076319c078803b179e01d465844b78dc614c401d80110006177c2168361090e0f0424083bd1a023c947918c6719ea33cc64c846301e21e1425b8cb09e4b0044001842d06c2177c37184811a020ef41e0848717a62dec5e88b9908c603c43c284b717413c8e0088003085a0d842ef86e3090234041de848f0782179c2988491007600dc0068385070e31a46448cfb193633fc065843708c61b0413387790b3e16642274f098c2e107a6e2c15f09811dee25b84370ef535fe168810e996b000c6bf4b858b621dc66df8d888dc7004400185a70b4a0d92298c5310dc61dc45c284c319692e163b886e3170a32d60798bd4970b1b8c2988771098e2e140798c7780fa2e825c2c6e30ee23c223c9c109049e0b123b8c5310dc61dc426184c700ea1e4a3cacdc51b9d1e4e01d80f30f1b32cc1c28cb08ee301d407980f1196914c629887590f2a2e143c6878f06d215042d6877b0b9a1b4c34487930702114c3b847938dc603cc29887590f2a1e343c785410b5a17343698689170a1b8c76d8bd306fa2f342178771884e1dc23c6c6e30a622e143c9854b0f191e4e63b87590f2a03cc3c98bd698ef018c1c2838718ee03cc1fc8cfe98ef00440018f23085e31da791c38500c600ec1fc80f31e1931ce63985d28f2715243c94b858dc62e1401d80f300f22f3a5c2c6e31db62e1263dc6d30c9e36225c2c03b01e633d2371c6e300762dfc5c2807918e131ce3698c638d12109a629c45906c12e1601d86e318e6130c76d46e380c62e141c2838718a631e43718c7a98a72e146298edb070a3c446344c5580ee318a629cb85070a315426184c700ea314a63bc54b06c9315663b84d100ea315278fc1d316f13c562e686130da12e165bd8b8501ea2dd25c2cb851e3e130c78a4f218c2e173278fcedb1e2b01f45c147918a021e363c6855f0f2114c603184b507e214c478a8f1d87f22e0a78ac4b51e292f961bf8be49e2b14c403183f91e293c6e273850a9dcf16a47734f1587e23c260798bd28a6314c40798f088a630fc40318f150a620e1c78cc3f918f13c5e32782628a630fc4031803b1e2d14b629885950a593c5e1fc8c709e2b3c241f88f139db63c4603b81d318c53c261f880631e120fe46344f0981e23c22787cf0f071a0e0467c4f0f99d60e1c6784f0d99ea3c2e1c08cee9e130fc476d8f0780ea32ca360c01100061b026bfc13b00a5325602f800d000604c46bf82cf0195303e6078c95023e3072607c1210236303a782c58b0b0e10e2704c3c51c113c0e02883ce9de700dc07b47998f3215b43914d91865a0e62680c05f001a04447308db2972f193c12e4b739b22174a5b0c75b16ea2d7408e8b728eb71d6c5b1811f172d1d6e090811b16c11d663ad8ef90bb21d6422d803b0022000c7798bcf1a023bba779c01100060e141be8ef29e033bbc5e747599df2153c3ac4eff80762f3c1c18bd69dfb00ec5c3838316fd3bee01d8bad07062e9a77cc2af1acb16e46b24ef782b603da776c2d31dd93bd61ff8d9e9de734045e64ef180763bc41c2838b18d93bc601d8b7f06fa2df23acc7590aca1d82777c385071633aa387c5bd05361c3a74cc2df1d313bb6241810902813bae327825e9dd3097c6b986ac9dcf0b746964ee5835a3b8e73f82668eb7116c157875a9dc300ec01c8edf89ce14ba3adc0630b7200440018d651dbe0fe43ad8d018a9e0d923adcbd3007633d4031806119de0e042a6875b0a2a15e46804edf80c600e41fc8cd28d7f16cc35f8d9e9dbb0ffc6cf86a9897235ec3544edb80c60fe276cc59b0b3e063276bc2d105893b5624181469d3f35341ba4e9b87c20dd274ac5c30bed39ae307864b03c9399602980571cc30b4c696433f867e1682252c481073e1292714c08502361b826e3ce3f0ba535fe0988e889aa715844ca4ce5957215bc46c4ab78ac22ada66dc561152d335e2b088168eff11543bf4781956e15ac59a477f8b5a16bc58185b11352335c17c82fb19b612843c0877f00d5336e3c0877f0c0216ac2fa857500d533660b28786998b33143324cd78b5e16ac2d68b030f021dfc30085f90bee128c250857700d533261668e9a998b1a8c2334c9d859a17a264bc5bf0be931362d685cc988318246a94c3381ba17243b7479b8b0a161c3cd47878912135a3b9c2951d3d1cae2e182ed0e551dbe20784731d06113a393c2ab0e1d1c9612680b504d91c6e16f805104291c665db8ccd0702333a2adccc919a2156c66b47178b761c3e30385da8e1b0da467a46f58dea03b237ec03f008606b410b46f5807e010c11c819f04251bb60cf826e8a3f124425e40ed8e1e147c22e80ed0dd9147e076851f0ddb1c9439346e785aa099a32cc4810e99147e28f865908ae1df2331c71b079119662b184570e2d147e32c866309220b6421a82a90c0e168c02e805b007e005c0098015008205ac09e8143017202ec2418259083216e42fa85a10bb6147c2bc46638cb210d4154805d00b200fc33184b3186605ac0378cb48cc70b6401f8041090605ac0a146598b72116c154843500ba016462084b30082))) (q (q (ReplayFast.packedGroup 6 0x190c09d806100be1c1418486f10d821c262f285e100060b4473246f18bce03d403183cd07ea116437886f3978201ec5d246f18bce0f3418486f1053a2de2378c09b0eb604f437983470de11c1613a86250d4a190c07a8edb16a22d2403d8b4a8def2d441fc46a58632189432186a504ea03d403d87848d830a7417e46438c4a09d418c813b0c86074c3b6464383a6190c006c1d301ea018c1fc84cb0986133c22a845d0019190e5a9837f169d0036030805f001a0c542f4823b05be0834168810f0eb61c2437b8705086e15245f946298b4a3102312c27501ea0c641c0838706c601d4312813f197601dc0e98ca48c4b01d418c82750c4a0e1c07a81d300da307a312c07504ea03d40368077182910b603180110006314c1fa4363863209d41c280f500ee0d8c1c2838703a601d4660436380ea32a218bc4190b410c4635784c0851b0c1c26086af0ce109d609d828d17062f4c77f807f177a189418b828d027600dc5c6808117062f4c18c837d179a18a421b807f177a190c313862116ea3bfc01c8bb704ea1b045d881770c1a0cb45e883bf00e62da213ac037171a020401c8bb700be106c053811908b205cc1888453050a2f2c13a873e862f0a3409d8037171a02045c18bd306320df45e6807f177a190c313862116ea3bfc5a6801100060d841b1841b085a141c18b8bb10046029c08c84591a7918a65ba828d06322e0c5e9837d179a3bfc01c8bb7007600dc5ea84c707e218a43a182850be617c45ec828b0a2a1674299878e8c532f5401b8b8d00722edc01d82750c522f2a321cb75051a0c645c18bd306fa2f3477f813b006e2e340408039176e00ec7058bcb16ae2f5426383f10c5317cc2f88bd90a2a1e3c3c885328c4b008c0e78bb089a718a4068413f80c604fa146c31900c600ec1c2838700da01d41468f0f19fe30d465b83c3092b13441fa428d80ea01dc0368319070a0e0424a8ce319be309c1468ca2892b01d403683190702018c26983f707f218941e184948c4b134460b44d380760c641c28f0d00da30c45be813b006e322404080750f1a00e46698b59004201840e78cc302ee189418b823b00a208342698d3c8c4b0044001836300ae2dfc27981f30c4a190c0c94b7d8022000c1e28b7c97072e0c5ba4b57886e034218cc03b170e0c645ab8b8300f233d25d3c54f08bd2dfe008800300aa0d8408c8b7e851b1b8c0318003051a0f0c7674b8781ea2d5a118c231060d2e0e0318ddc97032e041c5838d1a252e06684838f1a152d5e18c803b170232c45c38ca7174e2f941068b83178600ec5ab8063071e32f45a883f4970700ec5c14be58076000c02b8b8397062f0e0e98cbe974f00ec0368c1c970f01dc18c4b83871e0e3465e83c319712e0603a831896ff106c0534b7d885a0d8230dc5af0c3610e25bcc06100be0aec17e4b758276026c7794b6b80be003400181331afe014a5a8c4cb16f10c6601d806116a22f3c07a8ba7063201f45f484cb00de01ec5b58bc316f20c546f9431980c60fe418c477b8a1212d62cd8432863300ec5f48bcf01ea01f45d3413b80c604ec1fc84b5063200ec3bd8bcf179a0df45e9477b863212d43bd478580762e945d5837d174d1db601d876d17c62fa41c48bea8edb1e245f3837d17e11a965e0837d178d04ee25a8319007604ec352876d174e03bc5bf476d8eda2df40778ba48edb1db426880f316e91db61be876d01de2eaa352c13b096a0c6401d8bcf179a2e841be84d117a504ee25a831900761a945a68b7b179e2f341be8bd3099601bc5b48b79196a04ec16d87848d4b12d401d86a501e62dfa5bcc4cf0bd12dde01d80390b8a14ba5b8c037171e0df45c9478987062f92352c319096a1a923bdc0f30edb3bc45c146a58eda0dfc352476d8eda03cc5c3476d80f6074c0798b788d4b03cc5be44b5896a1a943b684d100ea1dea3c2c00d00061164065477b807631440798cb08edb3b6c352c6a5071612d401d8cf501e631c2352c03b063212d467580f318d914c62738508896b0e141c0831900c600ec25a8f0d07f2134425bc075195d12d618c8381070e03cc63781d300ee318224ac4d1195d0c66031801100061db418c8361085e125425b8385070e12d463c44b78022000c1b0842f00c63bf45c184b588b20fd224ac01100060c641b0842f0eda12dc2988063006e116422980f507ea12545b88b750ef62e0a24ac3851e210c6625b80f30a621db43c283190f122fd424a838718f20f0c0368c02892b10dc25a803917062ddc5c383b70a262e046dd86790d4a12525fac78506322fd45c183c309a22d740378b7497eb12dc3c281d300da2fd41e18c5497eb01dc5fd4789806e30f41e18bf5006e01b45b843198f0a1db425b8789070e3c4c625431586320c52625c0631e311e260318f1c8f0b1db425b838507062e1c03f8f1e8edb00ec3b6878518e200ec03c8b7e8f0b03cc25b478383c60aca30bc6170ba51db625b8edb01e600ec268876d18a11de616981108edb00ec03a8b7e896f00ec00880030f0a312c1b083c3096e30b401d806d179d12de3c280110006312c1b083b7096e1b8c2988491006e1db45bd8b8d17a210dc76d84cf0bd2325422a8b9908ee118c3bc476d8a621e146258063006e0e1c3c18c8b086e1db41fc478398ee0e1c3c280110006312c1b083b706ca12dc37185310922) (ReplayFast.packedGroup 6 0x8426e5c23f1b9539962e085a09cab1b4c34f8aae9ca70f441fc49799b9e097c11f89789c9330142e84e1b820a05122bdc57b0605368e6d185d29c17150c2a3880c9c0b0ea41e883ce9be702bc6f44d678976359c2e64df18a8615145464dd98aca294a6eac2d7178d36ee6dd855f0aba2a026ddca8b0aca29fa6dbc15f1b630fbc2604b8997122d2a6c2c15f1aff0b9475d4d5b8bfe2dba3afc55d00061d7a641c06500ce320a69ec69f1ca934a607c8e329a431004685c05105be342665385d29a03157c58c4ceb99022ba2661c55d164532a616f8051170500460088ca89983168c75a4cbd8822007a65dc565163d32e66ec85d0996b157c58d4ca980c60ea2644c2f31911329e24786d30db61a243578e48994b180464b4ca38c0617d264ac4dd0b5a3c52645c55d159d32262e185fc990f0f741138c828317062c0c0850a990707c400e83a8990315745734c7b8a7a313236fc23f0dbe362263bc5490b9931c61448c6f829e023c0884c6d8ba23186369864f0d122d4a62ac74b0841314e1a1850e9897063c61ecdcb0ba5307e2a58508983b057c0944b8b8a9e2e2a5c1c239170530562af896a980b3c5c3694bf581462fd2601c4130b412fee20980df1ce12fd60af8d8917e73a741834bef860e37542e74bb187fe2ec25f6c58f0bd12eb61ff8bac97cb36bc2134bdf8aba282a5e4c00f00c207c25e3c5a31d192f162608d670ba52f0e7198d8b1b912f062ae8a2a977f0da428b4bbb8696358a5dcca110aca28225dac56514212ece030801e9763028c5d64baf8a96142a5c4c55f17112dd65ba8a52975b16bc6d84bab8aca2c1a5d4cc7b1a3d2e961ad8ba3835e143a5cfc85501462ba25cec35b079d280e2ae8a02973715744a24b958aba2c2a5c9c55d14692e460d1850e971f15744894b8d85320a125c5c1a30a212e262ae8b3c970f068c2854b8383460862377c0030ddd2dfe2b28ae496fb057c0914b7982be1304743812296e32d94428422396e2294a0c3c187044607c25bac56514952dc62af8a4c96df16e42fc4b6d82be295a5b5cb65169d2d9e2af855d14992d962ae855f10952d8e2ae855f16512d7e2af884096b315742af8adc96a7366c2104b4f909215944284b4b968a159459d496d92da157c4ba4b49969225a42ae896a969315942af8972968f112475b436d8b5e0db2194c3e706511e261c387888a7314e475f4b37843e3b1a3a1c4830e851c1623f870495630b747494a89891e3c0a541c0771d9929f616a8e8e94c7120c72944c9829a13223c8c2a11cd91e3e1668d5a8dc7180c37146fd85b61bf23b9c0b90ee51e160a98d208edb17fc6c2475b844634a21d3c3a7074a102419884328e87042423b473f821211d42cf82c888870f7c2218e1a8e1305bc3c34705821207aa379c54f0de51bde12782868de70aac6b246e385da3a52360c5c11be11a962ce852e8c87167c145463187ba089c2bc4625894e3a2a30ac6010bf1144e01780ca898b10b426285670aca2ac2262c42d167215ac55c442d8aba15842af8ab2873322b42b48ae486db0ffc21e43638a8a14fc2a48b3686530e145c043199242298c0518806861314dc2a28543151109d65418ebd14f907ae2048474839b168435881b989de007a0bfc5211d3504fe70282fc82770b6c772410182fe070a041c16b05b2180c190400d891e051a001c003001a0c64031808306860e041fc8b70810709d400180f5006e003418c808317162e3c03e8b93027e01bc5af408381ea00dc1c28edb0371000e0068319039a000c1c084d1006e01d4640813f00da3012001c1cd0986134401b800d063204ec5a38b8b172a2d4400181eb16bd000e01b8003027e3b3c5b58b8f07560eec5c483291722020c08d8463073218c408041eb806e00340e684d100de2e2a0e6c037001a0d8c5c98275006e03d403e8b8a837301d46414177891610ca01cc401083d003618c813b04ea1894184842d001a03d403e803880bf18542e940399df6074c352400d81ea02040088003001a0d9422c805f007207ac5f68bab065a01ec5e381d3039a2fc45d98513004605dc0dc41eb81ea0034008800306ca116402f81ea807300e45dc813f16c9017e031806f07f22eaa006c0f500be1bdc02f86e301ea0034023806f1d9a2e7a02fc0f500be07ae09f8b6303d601ec5b3431588c212ca0f5c6e30019017e07a808100722fb45dc8bab16da0cb403d8bc700be0344316866906da144c0e98bf080bf00e45dc8003086a10dc5f7805f0eb2190c22f8bdf06ae3b246db8bba80bf2df401c8bb90dc6018402f800f098a17a418a820d0e120a740f582fd177636dc5ef464396fa1b8c031805f09661d6422f85ed085211e45b585e8885b1bcc184842d0c4a09d407a83bf0c861b0403986f780de2eaa360c62504ea0c645b6838303a62dba321c309085a189413a80f50c862eac352c07f173d190e18483bf085a1894037807d16d910b61db842c8613189413a86430d4a0c2407a86c10de60eec03d806f16cd1bce031801107491b060018b49173e1b0476686f187763b3a360c0630ded0c2618c86250c8609d407a813b06121b0419686f3010200e4012837f0de22e745d68ba31c16189c306817703a22e6a378c37f004a020401c807b177e2ed45e48e0b0c4e18340bb81d1175d1b065d4807b17890c2613a86250d4a)) (q (ReplayFast.packedGroup 6 0x3d3a391c24904da143c04d8f08825f0b4c6728f510bfe00441248f8d1f3e36d42ae85630e46226c3978535025e357405c826c825f0b4c39184010492169407c81051c5622e42088d3304da04bc6844e2b8b5e38aa787cf0f10b510462088e6495630a8c5584f338822168244dc2d30492226c0828f331f1a1cbc284850b06a634ca7bcc69d08cd3cce06181b104d93c3e12d8f0e8d871abc3614f0f80221d662a78ef88bb70abc2ed47278a9e1c9a031c7590a9e123c1698f0f06b61d340314f0986863e6a5d9c2e917653b861a38d628cef103c7a9434f8c1619dc1a74ecd8532396a752c4671b5f12442fc4d1b8b823da263dc4651ef211aa5bbc5b11b5e00e242dc85b1d99298e004801d06c1226e7cc8d5d0a151d5e2d284e71d4900460088ce48e6f226c799472f89d613a47ba45ed894e298a008cdb50bda0e642478f89002218947cf82d31f321d342d287570a6a1424031834306a62ddc39787368eaf17b41cc848f1f1200443128f9f05a63e643a685a50eae0d0c1a9872f1e111d5e00882d31f32143c6ae823d1f0517b63ab85350bda36d23abc399091e3e2400886251f3e0b4c7cc874d0a120d4c3ab45ed87323e24008848f0c4a3e7c1698f990e9a169463d850f06860d4c2f64c7b831e357411e8c3c80c70b4c7cc85090a160d4c6af8f74806f0d4c2874011891e1d347a88f890b8216940848f9f00220d0c1a980370732018c3ab872f1b6a1cde20f868f0db63c2429a850b18f6066439b8f748e5f0ff42008e650e5e3dca3abcdb5068616942f685350a16063c0cc8f750006346c200875680c7152c77080630a1517b678483fd080239947b980030ead0e662ee8061873215742b188ae806f1704169859b0b3a13ac273803700c217b41614d1b883e1a4434786550db6346a008c1091f3e123c3a68f890b4a00447c58f7509d210442878e65047a142429a8db51f07063c61e8f82973b123c0268b9c9f3f123c005804d06b638127cec55d14cd3c2678485d29f37185c2114f998b3a13ac7954f979626100456b4037820a01047b18e9f006e3dd27cacb111f2715745874f919ee60b0a030c0611ee93e3e56a855d15a53e3602080151e55018e0cc8f748023018c00883f9078d3e2e27581990a1d3e2622f85dd9ec217727c3c3ed07de245a69ecdd7092634f27c2c3db07ba3bc22eec48d0bb93de607c8f789f0734642ae8f818ad2218a030c06103d931ee63d8f7f8a92248a7bec9730a92249248fc91f0a92258a7bdc1d101ed0b1616282c700863dca7bcc4910f1d3dde0208043058d3dd61698f73003e04147954f7384aa095c00f4e67808200fc0a2470589d606322eece6708121e943828109086611e405980c50bba33925d9c2c7058a010c2cc8bb28f1f1e3c7b44f7185d20c82733c48d1cce3dbe05d84329ccf33942cf859b05a6397c7338d5c9c0b38141e64f3787a20ea2733c40b1cce0ea41fc8d6a9ccf1234020859b1cbe018c73383cd009a3cda6bcc21b03d92ece30182e91af20b1c2f5c2270bed177608482d31ea20e842f585ed0bba2ecc6bc4f6d80d212ca7b5c2c31ade16827b4c60305d217e27b3c59f0b2e0bcc1444e678082123405d84330b36397c206840b07520f447968e669ecb0cc41d24f638b4a095427585a09ec30d5c672cce50ac2158c2ae88a09ebf0fb41f48a8a918323047aecb1f0ac6230a460c55d118136d679d85631b693d6e2ae8aa49eb3158c2ae88709eaf15a44374ef78b8e3bda7aacf4f1e693c3e2848f0f0a21307e2738c1e9137158c2b0889a9ea714bc29583e106e53d462d28e609e9f158c2ae88ca9e9b03e42354f4b8a9a176a7a4c54d0e2d3d1e12782f305893d1612782f305853d0e33683069e83294c2b488849e7f15a44284f3d8a9e3592672cce50ace15a444f4f3b968a15a446d4ef18bfe3bc253fcf3b0a86152453f4f3b9672151c54548c18ad2230279ccf390aca15a44674f39967215b446c4da39b46098a79bc1991a393cd64648569165d3cce555856f11913cc62e384ef0b413cbe01480529e5b122c0268359079d3cae16482c5044a07b25f7c15f17dd3ca627581990a151bde14e86f6932315844c84f278b8e0732451c40311453c9612782ca9dfb08bc77e4af387fe2bca72ace550b993c8e1a5841e9e3f00cc1b24d9d847e1b1c6ce46f7837e1bda78ec01903d91d4e3a984269e3316f414d82869e2b0da42a08f1485ef042c17b84750b2e17e278acf150ba11a9e35386d09e2b1b6435c85169e2708fc2da86129ca31444285835b1ca13c467888f130ada2b6a789c5631e2322a42af88ac9e1f16746ae4f0d8b8e0a2a62ac3ff18aa36223d9c7b31e07157c78147b38f6621226e5cdcb1a3d3c0e2b687b68f67158c3d94eff808e04a2463c563118d3bce77988630ada25a277ec15b060d3bee14f85da9def06fc6e64ef38abe158c42f4ef18b7217d239fc23f04b90cfe24182d30e7d0cf619e833e90b7158c2b0885a9dcb0b3412782e705891bde2e386f69db7026c6364ecf8b2e11d2766c8630ade24d2764c0a318d900de01b844e9d6f08fc75b4ebf8ac2157c5494ebd845e0842636c79b18d92aa62b0855f15513a1e7438a4a9d6f063c12e4eb5882e043423a478f8b321e3a74ec3d107493a4e02382189d1f0bcc746c5c30bf1366e6cd84249d0f15ac50f4e6d8346) (ReplayFast.packedGroup 6 0x3122604cc1702363022834c11f191d31e616c814298eb31e41c28c74a0cf1184088506587a20fda446c5690aca2232049c09301c53d961e88f64a0c7091415a506182a6043a82fc01d0036096435843d99b7a081c0c6437b87b20cdc1bd4baf89ce2eba82ec47d093611d282dc0c104dd4166829844b1b5937ee15381a720b2099c2f08dfb0a1541662ce850aa0a30a9482850579f72007c0568268a0ab0b3c136505389da0dc42975051834e3ca469b850b04d60cd401880ad003d1ad635a8516a09f0b54827429185221a4a827c2911bf141360198fcea097129c7d246478292010432341398292043a09bc139026d0dae196836a86270c4c18585e8a09340ec33641eb88fe07aa823cdaf097519f6344867ca08b180c64e50438f42373a820c2e31b5d37466e88d22a07f14d40ed4d759b1235d40914e2f8b32165c0848e5705a638ba81ec2e5206d40ee3309036a073028c6c44d6d890635b281bc241056910e61ff84389a1f0e0468750358146109a819c40f094e113a818c18f1b4540be1208612a05b2edc28a8bce8e8f1d1c2e64fd3848a0b9413b4fad896a143a5c1c2d717053dc63018f709f4f01447d34fa385ba3eb2384c6090e112dbe2ff8b6e892f11f424b4f4389063e8a5f9c2cf1fa5080e5f98dce840308041018f42846b08d403550118c0211f4808502989da0dca5b7c5b90bea08b45b7502783463c6a748c2db1d21407e2df85770bed25ee0c781e1042519be70985fa899711744e5866f0c02132c22c8455133a262c4d385af204e1b4c32789c9203e15a4437902916a2390416f897b0fba40ae0518dcea05316942b289bca03f272447685a90ad221bc4e1c2db0bd119be3378601138618fc4d3901f09ae126c22c845d135e26744e5898b080616bc81549c3938640a46fb89a70b5e11644ce898b07fe40ae81586d3204d40ae33786010d121a7c81584d70922126c4d7803908ca0d0c1a38395078e264a815c487083e0d1c4c950298cde18042f9901f09ad409e2e68549139119be33789c388ba272a337c9c3098e18540b882e31392260c0ad83050cde1b542e98549131540966ba8dcea04717dc11385eb058e025408849c3939216e44e58171130616fc4e185ab0b1e407c0ad86010a7a173c36986dd0c9e19cc118886f0bd20b7c72082db0fba25ec4768dcf014611644ce4e3f9c7e173a810c6010bd1407e243901d9326406e2b389c8a0330e7c2395017863e40561108ec4a0270bc4177806aa023126c26b4f71859a3dc2807d00f168a159c55d500f8aba158455e500d8432085c11a81f0a01700fc02283cca01301040228478a00f3a0c6fe83c6a00b037c14541c5851207141474c038896300a801c0d5051540061ab85089fbb3dcc00f80ab020a104c7ee4fff89ce3ff62e381bf1ea53fee27483550a113fe6288850b09d20d827fbc4eb033206ec128818c9feb16742ca82889fe713ac0cc8ff1837606327f7c0f503b53fb616c816f1c293fae2e3852e9f8b3dcc7e24fe9891a02ec7334fc5891a34747e2801e9fcf13ac0cd850a8317062c0f84fe5829236ca7f1c107015605127f0c14b02793f7e00f810505893f7606b80989e6717247994497892e3a2a43fc56110fd07d60fa83029fb70d5420584329fb315bc2b18a1e9faf010402182c89fab17840a34fcf808a3f3a33bc5970ced3e8e0838fa29fa709241344fd182a236ca7e7c331003d3f3604080d09f9708940f846518ca209727e4c3df06e93d3e6d981408f1b1e345d04af39e9e2bcc5684fc7820611d27e2c0b305a63f0e082809901d605027e0c5c7089616827dfc32f1f713ef614580930b413eee1c1838f179d300e2e48c02816302c400f4fb98496093400f444b84a23ee2220c44b088216827d2c40f1f493ee6129801e87eb0f541fa4fb787d213027dac72504da092c00f412b8256023c07b4fb38b92104c12985a09b5b17246d64fb180a21c4a7d7c0dd05093eb605c826e9ce739cc22f4fab84b216827d4c0e11ce1022e045808d0b413e9e24783cc9f4b120c2394fa3882e11d27d0c93707d2249a7cdc2df00a2068c10b4f99882a0e9270bcd451c2e0e746a44f8d865e0dda397c3dd0e5d3e2629d8b429f0710041ff8af08ea318243a84f799bbe099a7bac49b1cad2efe2b98bbe914710044514f4f8802100c56245eb85ea17ac1614f4987e601aa79cc555118d3cd62e285a1037313b40dc4f2b86a210ca787c2a906413c262b28ace9bbf065c0d2801e91a7234c2b18b3a9b3b15b42b2855f11b131ce2b6855f11b5231e2d88d9c91373de432646c58b6e08fc362479f918e2c9a3a0c5ff16de175c259472f808a377a391c2ab1e91003e007871f9e7215742b1855f11a117761a580388baf17fc3b683e316dd10461ee833d07510e6624681090e8104be29a8ef880c7124c25d400f801e0e62008c8630ad225ca007c12f0212003c00880631e1e003e672812f02120b4c1248d5d1a9e3cac00784111ea2226c2eb8db488230b4c09781091f32172c00882491aba3cac0078ce505a60924136809b1136143c29a834318e504be2ee8061118204bc79a841119ca3d442ff8db4882304bc208871f0ad21e7a208c401025e0b4c6728f510bfe00441248f8d1f3e169444d872f0a6a1c8c6ae819d01f23dd471584111a132c1c2b488b6825f177403088c1025e)))) (q (q (q (ReplayFast.packedGroup 6 0x2d242d2856910c60b5c6aa848112b2100488d8491096212bc23380fd11fa0ba4811806aa237180c3958f690bf223b447e82e321e144664b985a7222a122c88bcd551f0131de2d88c771249441e0e0818c802300448834c71837a06fc2bc4969890e40823a3c5c31e8e093c1798c70802300443a3849b12b2127c4a684030b5e18044b9849112d2173c369869f08ce159c5a489350b4a121c7208d2f11fa03f43e75115a20624d285dc4e71cbd25a64b990bb0a8625a23a3c6010e8d444e0df8b8ca2233f8442d510f8b4a3492886c4871c81442e0b68786a207159c4b94747a2061d1c883c45d12e91d1e3a388ed0e56170c48885f90bea0b8c11682fb12e61ccc39a8f7d1b8e056c26b8f49220125be4b7856916923f8443147478b6225cc22a8459124a3df44a6894318ee0ffc36986610d123b8449a85691692441c3a388630b4a24447208d2f11fa1f3c884c2e520c6046c75d510792e615a45a4862910c544161eb8ec6a20725cc24391018ace24d24b4cfe112d114360cc850ca1ff0be474a50fd89b614ec28b4e6d85ae08e473641238146048a87dc35f06ca00b46a250f989020e841a983cc9f8f0f5c1fc44a989523f1a84cc031213143de8488e02a1eb153c38750f383aa330611481c2890b121466050f181fa418a863d0c70bf143be17490c71ed143b612286c6a1d7129c2408c32a1d30ffc2d78746a1cf16fc25090e58aea17d2863c60306420c7c80a85f69f7f0f6c863403b80763efa871c10f022a054c23950e19c060dca490c019003a298c7288364922f24841a6c917069a246286fc54d1df543761e7848107520f2264ec60919391b5e2df85f882831b5c2fc4029828600a40a04cbd80b205ca046c08d1979436e1538e909f1339340d6850e9cff00a402a49499c060dda218c1ad0bce10c435bce7f04d90d8e35b894884eb09d41b18f890a8e150459a4f8986c63e2459e50d9893a3f1a86bc58f18813e2627983631f1143561528fa28a1b393428650d39afa4082868c1b117ed023e1738ee5011e0a5c1444407880e102c7fe50cf85b63ee413650cd86b205da73bc2d51ced0a4616a904f005e0a4214ac247052a02f413550cb848e0a546d64e7985b639e2862c2db033e41aa643c2130432179c1688c870795430e86190c51f2543261e783cb218f0cc41d450c58b5e157422a8aee8ef31de41614a718aba29c2861c77f16213ea62588fa8a18301141ed8ec4a17f2a942b58b18a17b181c3878f1903920c7a85dc96f0a7a25ca7dac0a31b4e109a218c35506ba10c47da4e3d8902270e2d489c285bb0b7471e4a03940628027b7c48d1edd42e60c78e5ea16f06ac064826ca16b177c02983cca0ab16742ca82869fc3068c5d74ec7845a3b1a7eac2d9064514e62ef8fd4861305447f0427584ea14e41848a8e97ef092482a4b5d97ee2d725fec3d71bb92fde03a8bf701ea2ff2859c3db08de0ea2858c3a9074a120423a4dc38442370a0c4c18903e142be0aa80e2a15b08b40bf83e1002e01aa755c6b11d553d961db8f649cbb397481b4c2981763a22224cc09185110fe224843f0b41040608081de9aaf0b446ab4a2d945a20040518914a157112c7374fc789063f1a3bac48f078d1906381877501461cd2311c6230c8142a601880ca9aaf355c0a882c2a13b02540874be7870a0df45f35027801200741b24e6782be36a2394c4030e511e760638e668ebb039c32d909d0a6a1e743b1853d204e1d723ced09d0a6a15042a490270f39399e16e848d1ccd429e0d38baea14b01140218041058e0b2c2f3859f08f1360668f8d810565186601f80430c31428e2458357201542860c78baea13f122481046eb8dd61daa62cc045007e0f2a0fdc03f0086178410b41f783f607dc62c46f59cfa1bd284ec12f0e75304e0c78212970314d41c38b80981f010c020824f1aad047e08f8c129803303c600509b80b6016407682fc8d4b16643524f25808601041798f24a13310bc1b2452f8b8e14ba718c2d71c6114be0df852f0b3a0a1a84bc04300820b441635095898634e273ec04300820b3c73e5093881e11ea848c01d00360962847c19f1f4512d62458357096a397a5e4c21704322f246f04e1d8036105470e906108e5423605d8e98a1170b4484481e91f21422600f810d0589421e1cf849908e52e8e1ae8ba2a10b015410b508389d6066c72f4b9785821682366c4a70d99246e0da85188d6f253c1f7891a89ff1adc5cb858909fd36fe2d88dbf0e7d420607e88f2a0cb0eec832507f8aca2b0a560c55d1581298653080a3100941f61e18e18a0f7070c0ea4e3f8b6238fa83cc55f15cd41de14b8286a02f0ba42eb8d5b0eda0b343019016a0eb0b043c28f6aa02f405c7b84ebd85ca0acc18181e11d7941ce04d8b72a0e3180c16b82ed1c61300e601801ea02b0f8c80a4efb8b7a3bea834c5c1096217e2793c44b1e4d2efe29f8bbe9be71024127810d1be537967788de50ed935a62d784931ad135f623e8489022108562f382149893358c1ff8d7c981331248348c08a0df02240468474a0db1234219506b852637e2649c043044e370a624c1211811301e090811b180d311e2bc83e30bf130fe11381f086f30f4c1bc4c1b8c06404c2fc4c0d981a047c08d8c1a981b30340908c929803311c6004bf9987e2fe2623cc51023a311a61fcc3f023a) (ReplayFast.packedGroup 6 0x114c3df809d0faa17240b080a18ba61b6c35785e11b8e410425d409d80f6149422987bf0bc2057c04e899714be172405085d31b8e1b6c17186af208d02862a48ace813b1f8403d815f013a028422987bf0bc207cc07e8e8505c6101435089870b9217e424890490c660c1c4bd8e2c8d43057c07e85470d423724329864f0c7219b42bf46a182be03f474282e30482178435085d10b0a16ac35186ab208d1a8e330869f0572449423546a182be1b4c36e86350ce615fe7168071060d10160af82410ba630f436986dd031e18d433086731c5a0ae4183804721cd01ee22987e108aa149416f807b080a2b1c07e881e880b115422982df14c214943f08241014620dc20084050ba61b4c3448039187a0d0c0c784fd1082143c42284e7192a210a202c5470a8221047f0884280f7115422982df14c214943f087bf0bc201ec171840501461f5c41b85c9080217e424884670d4235cc36a8dc90ba636ac0c78535139e201a202c7e108aa026c22982df00f60b8c3df85e1103e2664050809d0b923a54202815b01ba0a7407b407ba06e3a14330866d00f510160f9852508aa0b7c563881f01fa17842fc84910c66090409280470afe0c1c336864f0cc21a7c202457f845e17842fc849105be115440f8525158e03f416885e50afe38cc5e18665031e1a8c1098467044e0ff40c4457f845e0784109818f1b92193432a869d0dba119c2c285cf0afe2b52319c2410c6e18cc6b9869d1b8210166e4846708d20ae4202855902f239aa892c559099925ee117849105be200c2928a5f01fa09040239125097a1aac32786611b9225ec15c51258b0229a2824c15f0cda19c431a86af1c5a01cc25e4e85a0920c12403ce0b100e15247954bc58b9217e24e7cf1b10851f8622987e08ff30fbc2a48bc48fcf38dc2fc47e185b60b4416f90b705b60b4416f855d210d1efe74282d705a20b6c16f87f90fc211542f087bf0146273c47b47bf8836149416882df0b960b6c3f387bf16ee10046e5834309fa231c0c78f7d1d7713642874e8585a20b7c3fc8e8508a61f92742c2d705a20b6c16f87f90fc211542f0845313ce273e0af82711a3e3aec36d82e30d5e41a42e08d97092205023f0c7e111e2028c22989ce8ff30b5c16d8455224a3a143fc85b10ba2157436d86af224e028c485890307de0574260512785be0b5c3fe4e858ff20b5c8928453222d1fe629282d705be44942d882db224e44a43fa87c10802372c46385d1031e13e426c86d30ff21a24742850ea253028c489512785ae44942298a2aa24b0b9468f8ebb0dba19cc03dc07b0605448e01f8212a243157442950e783c2439a88fc55d0ac224da88ec55d0021446e00d800b019544662ce859b01be026288bc55d1451418e07e90258146409244dc0fd1136373a662ccc520c544560ca81a1003d392e5ff80fd0d0e1a3c6e086db1c960ad26d3cda717fd440e63689cea20327bc29e89eaa1cf08bc10950e385ca418a50eca1d068e286286bc565126d431e54a855d152d414e1a58fb492bf257c3e5815f12193ef62b2855d1f79149682982df05a21492738c55f176914962e4840f0bce17942f084a70d9a18942fc8e8b05f211cc1ee8e0d0a4a39c2829c2d105ae179c2f084a720a61892812d025024542de84789eea10f421c008508f8fda028c47f49b78aba26da843c7eb014627b2292c5250af141c64df855f1391414e2e085f902a20502811c1c9030e084a5b6cb3316da215280bc3431f693a2e20784a70c4a17042fc8e6502a242723b7c4a70b823a2c3b7500d8ff2028c5134fdf909625ac56e8ec916793a2e2238e0d1d153ef6424801116763e067648ada9cb303e472c4f7d91f227a43f48ec914193cc62cc85930b3e0622795ce0b10953ae62578eb89e4f02448574f15a1c611e208ac095022932d665a8b2094df15745374d019a022c7a780c06700d201747b9844b05f9391e05780bf003d2c3e2af8b0e9c3b0354793408f84a6023a5f3c38317cd37ee1d08e1c8cef166c33b4d99890e435a626c2db216d2ece2458f2a92eb11f48434973854a423a4b7c29720e125862e2905292b31804873414f88fe391a09ac1351cfd045e0a78116929b153c6fd493585ea408a492c2d31fbd24461298fbc91fb0b5c80648638b5e3c5233bc4150ced04ae044812a8f9f0b345d942f7895a0bda397c2511e61040608081dc805f00bc6cc46438b2e190a32ecf0119e90046008897288cb12e423283e7072a1dd2008c96f0cba2444008896102c21cba39ac3ff194d1cbe00889610cba244439789750e6a313436d86af098216b42c08cb8851b057c14647358e5e3df44ba472f8bfe1cba399c35717151cbe5a4854f0b72176a32ed1150cba25d42d187330e6a249424784810f9e256439788fd055a405a397c72f129a00444b0897301fa446469e465d90c61972492d11712e51976397894d0b5e00444b0897312b2124c32e892490c725cc881893509022d242b485a510c531de14b8bc691db12046aa48639aaa218a397c2a90b82180c88a88ed0f9e0b644b987330e6a2f1c17782f100d612bc25285f50e5e0f5c7d88f80978f180c8634943891e0b645e348ed92e644044b989430da6446c248872b11da31dc22b8974a237250c355801112c225cc25c911987de24924a1d11912861704301811912e61ccc39a86610d3e)) (q (ReplayFast.packedGroup 6 0x27450280a9162603f42f0841b014640ac101864d0ca626e434e8dc10c721724069409d813a01ec22b8525014b330c590409d814a05740af807b08ae0b440f980fd013a1a2435589db09820fbc6a3409d813a0ad4228c0a317fd029615a809d014605740af807b0a4a115c16881230c6e35cc3458bff205627fa04ec15d02be01ec292845705a2114c56889f101fa0b4416f852500f6115c16b815d13e2029414e811508aa1784647809d02e5029605289a0884b161412f415d856a01ec22a852505be0b4416b85e702ba274c51b87f7148e03f42288a252056028c200864d0ca61a7431c868f1c4638e42128395008e0d0c1e68a1c82bb149416b82df056a01ec168815d147e1fd44e884511446161c51c9053142d161e0ae852505ae0b4416f807b147e114451189d10fea0ad480b8b8a82bb01ec16b815d14ae0b5c03d834502bb057416b8451222e0b5c0ae84511455057615a807b05be0b6c16b81f302ba115c44480fd1001057622b841b100228b45ff86910c76057409145858e962ffa15ac457056911ae07e90e2856b115429282db05be01ec16882d7056a11ac4bb457d8bce4322235c7d3122a25940af846b0d5612f41f7892888d724043e9895d01fa1a7c6c98453128d0ad616d82d708aa12442f0807b0a4a25744b285c10bf20b8c16f87d3122a057c75682db05a2240416f87d301fa198434f82b5056e162c2358559002111a60a98112880b1a2c5ff43458aba2952101cd891b16438a069d03716fa0b8c5898f971d4902a62298ad6814b0b9432f90e280f701ec05240a18b820cbc75c837480f70284054824100f614942f08dcf0c9a1a746e08203068a034c6d285850b56430c07e82b52082119a069c0d30a921784292807b014202a410183451b9e19346e0869d08aa1e542c290c301fa38cc2358559165d0d166e7864f0cda194c3578d8f0f2a365c17185ab1b5d080e050807b0152373c32a86dd01a6172c16f845318da174c6d5854710463f8430540d388a6028403d80a9014a373c329863901a6149416f83451cce080a1a2c07b01420b7c6368344840717846368dcf0c9e19b432986af103a057c6c7820305c617042fc8491097a160456743b3808e304a052c52505ae0b7c05080a900f617842298c6d1b9e19346e0869d0482288c3f983b301fa172405243b39b9e194c347824117fe310c4bf40d3814202a4120807b0a4a034c20280fd0765101622a82df1009034e06980a100f602a412085250767430c648412981ba0a7473740d3814201ec0548dcf0c9a370412082b505c638cc34e84550bc217042fc849108d2156453b40a985a2115450180d308a601ec05082df05a231b405487e481a7114c16880a100f60b5c88140a982be02a41838cb90cda161c77540a982be034c2e8858704be194c31c80a881a71b4c31a80a980e204a2050c07b08aa149416d82d105ae178405480a111ee23c447a80d308a623ca093c5f90d5e0ae2069c15f17fe393c6cb8691092219cc2e087e68143115429282db00f602844a98453127a034c3438bfe81a7179c16d852508aa01ec05480a108a610144a9893d01fa1a74711839501a61b4c31a8127008e0ecc1e6892e880b254c49e84010686109434786db01a7247c2e940a188a602a429282db05ae1014484815f00f624ec72784c10b82034c050440581520b6c16b807b0bc203f4202815f0afa114c4828bff1b06364a2bec15f092217042fc82e31c9615f2202cda90c6e18ec31c868b0d6619c45ff84050afb114c4824405860a0b8c17282b908a62f1447042b98922365a069c57d12b502a616d82df0fa20b6c88e409d829641a203dc2b901ba115416d807b0b92149416f87e10f7e10d416882d7053a0454202815b013a1b1c36a80fd18fa2e64351808101a6008431b86271aa21a2c310861f015200f41c680388dab24742a3854112aa3f844ab46c78ba61b4c31a86a301fa242405089528d472e640368124813b01ec16d84550572172416f82d70f821f0c3e4809d0141101615c829d01ba026c07b4115822a044c0a88e5a85730b6c03d87bf057223a42b288ee857301ec3df82db05be1ef416b845511be239c0af85c101423f84475853d11dd01ee229807a814b40dc15c82e3080a36bc234407b85ae01ec0528633978228a2202c5591451029616b852505be01ec05187f5080202943f08241080a063c31985350ba61b4c34480390686143c27387fd192a1fea319c5111e36142c1a187fb09b216b438a440581461f846e486550dba10142e940a580f6149416f82d70c66106c051900d0fea100405287f08c67114c16b807b144e1594515461799b62b921a2c8270aba20920bdc56516e102962a386171e4501ee03d80a3014a149416f883b0a4a0b7c0bd4319907605ee2ae883c814b0b7c03d80a30dde029404f809b08a61f8412087bf0b96100420285d3187a1b4c0c7868900720d0c27e8319068a0d1c0bd86330c161a86273850e8c170b7c16d8fbd1fbd05ee2e986d303e616b4363817b0c1618f40c946338a4a0b7c16885e70fb61c0442388130a1e166c27484eb200e38147d4804f0226446400f431985be0b6c18c850f1016139c64a8808880b114c04e82df05b6382c40683190a7a3f84404409d85be15242a0884f1fc23caa03dc45305be0274401807b0a92209a03dc07b05be) (ReplayFast.packedGroup 6 0x2b746d3809b0e3e3a642624677880e18042e3853509361854747867705c6282c691905d0da603e481d46bf8aba2b6a1d1c49908e625d438483a31d39187e1798760880f101c3b9861e8d4b041c35f461f8b9609d471c896b1c72101c0df875d0a6a0a747228afd19263ebc6d6861f0d4a0f8461f4e45853a06fc29a8d230da6193c37b8a0b1b92063c0ed4e338166007a649c1bf0b8e1d7429a80dd192602dc07b4d138166000a203c4070dee32de2e58274880f101c219cb651091101e2e582751c722ca47198deb098a0a7424585a70a6a101c39781bf0b8e1d742298cb71bf634747fe8433219a1674689828a9c7315246dd4e33a18a1c7a14ac1a5052929d653a8549165137ae4258add1d9225aa466c569119932de5058afd1bd62c62046c08d015a32da718c2a90ed113de24784f69c4f36240084cc588063312470c17111c13886028848f028538763398d2a9c1718240b78fd49be3028c6d247698c121da26f7c487138524be247892e98df31bc1474cc985d20b342e1872b0dc641d46644deb81fa38aa6f2c5c1094e17e26f1c2ed0dc60a64621831c9bc30aa47184ddf988e17da3a0c5bf0e391a4e06086928be71d042f9876c8e8305647b682fc8be716e42ff85f3188e01943a04ced846601aa617c48b0b4e16842088429078d0ed62fd814b027d0ec622c8172875f12bc03543ad87620ed41d783ad18550ed667683b5185d0ec66188cfb076233ba6e1c2ed21362cda6dcc4a30af217ea6d7c5c1095e43926d5c2d9122d200e6d98c78874f063c6954399891a04241cc8803074d36a639f8d89031e365604d8d2a9b2716e42ff8ef116de360c0a047c185f21f02695ce991dfa0d9a48acd2b1b7217f229cc2df12290c2629c8141061217e26c5d09121c1101e2cd84069b07019c2bc47c98f0a044412b8f6a8217126c085400380061f223fdc0030ff51efe00187be8e3b000c38e47c380061f0a017c003005d04f6001813c9a67000c88a4d1d8006391a689c0031c39343e0018f0099c7000c8824bc780062f1a218c0030861336e00190ce99b3000c7c44cd780064302490c00312410236001808c9987000c66c41b9800606e265bc0031e69324e001905898fb000c856468580061a1263bc0031d5531ce001904c9887000c6e14c3f80063b1a613c0032155306e001908a9827000c7e04c03800642225f8c0031c992f9e0018de2978b000c60d4bc3800637925dfc00319252e2e0018f90846b000c11a4b378006404a56bc00320a12b1e0019056924b000c4924ab380063f72546c0031f892a1e0018fce94ff000c7dc4a7d80063d22225c003089529de0018dde94c3000c7b942c580060b1252fc0031ca1073600181cc948f000c6f04a3780063b12513c0031d61288e0018b36943b000c71041658006059250bc0031bd528160018d3280d7000c035401f8006007a4edc0031a3927461798df6939f09241528e908253093c17981289333018c4cc86ac9373157c2b28a8a933316bc7134997853a1d1a4c3c49b20ba3e6423b497f8146410a4bdce450f1d191e2ff8ee689f7025c23b44f78006014474c8a891f4e191c0a244f58b5e0ffc12284f709ea13ec38a44f78b5e0ffc2e686d30d1243b427b8d62922f170c48b4965800616fc4ac8c1a92af02e474c49538b52091c870494785c640da49dc1f1187e08942fb492f85be01447d38145072a3d3248fc2d704721bb40788326911b22342b2856d112522364468a80922f000c48b491d854208e40cf81de8d9700b4365491785da31da48ac051042d241616b83269203095c06b86c691ef0a946a748f381362fda478c58f204123ae1698e748def0bcc37b478f89363aa2086c0031ef1042e7b4858f059a1e3c086810b21a52386154831c8a1b3654260433f80061432061c003067e395c0f487be8163000c06180b091bf00640f48fe491a713745df48d185460b543048171064122260d682188ea3121c3a8484385520752400c2d501e2200240fc16b1003180c19342dd818e0b742cf906c8f2711fc73d476185a61e4a3afc5790be907d617281f50565000e001875f0ec10d9e16f83668f330b94182471d859a0ba47bb90ee8d270aa453e8e770d261bb412688011bbe1e642b285690e39201e468856f1565201607e8d3c900712ac0f5480194fa167c5d984c48ff7404c5e3432986522fc46878d128d270b5406082a30d261bd2194c32917ce2faa3fbc0c10feb0a8c376477b86ae122c3bd47f3830e08423f8ca7f167637c45a247e7922e24fc1a3893080e701cc618807f184d01ce038807319c5048661a8121196d1f8604e82188fb7328c17e47d7950e157454247d58aba2a323e9c2d105851f2668e84328f873ccc60147c18c02407a3dfc417082a007a3cac9cd14ae0b9450a477999ae21423adc5132152143a3a5c54f1df507961e28e1882fb05f40f246ed85b61bb2165c77905951bbe3ad8db9050d1b561ee83a48d8f043435fc41701311a8e0a882bd2139197e03383f88c43169c6f741f783ee2d7209ec5f7202a17e208bc13d1daa045a30fc5990b3a14aa305c0511c09161e63988d28a4b358c33e8390856b0b7c42a82df2241080e2e1849b0c29057617c901e81a7100c24986be8153094c6f4409d88ae0b7c03d809d10aa01ec22b82df2242027622a807b0a4a115c0ae82b505a2))) (q (q (ReplayFast.packedGroup 6 0x2641478dbb0a7a068c28585108faf0b7c7e1453d8a620a3e04685410a92151c59a80990a6a29940d1851106ae045204cc08d0a6a2e0404c8dbb1e6a270c0d1851106862cb44048be9045e08e43eb853d143602346dd81a30a6a14441a18b2d101226242d88cb91752056c04d8e99051d1f5e04687d697d30b7c5f44b2d811a262411f8ab281332e04046807b0a6a151c2a48541166a25c44e28ae10b4a3f9c0d18b87047e144426c84e906860264559884f05be427a559c0a30ea5026603d89c5047e16c4570875d137e2cb438a85d107fe10043698b03163a1a24241842701362fec04c8ab3009623aa5fdc1611aaa29425f4c3670432012c7fc4b818a6229962a0808d0f852026404853d1019262603d89890a7a26324e1ca650a7a29a24dfcefb15c102365c08fe1011a36ea448c19d13b5222e2068a048fef1fdc445856111211fde2b1856f14b1023604684590fed25e64df8d1f0da619843278601138639044b58a0b12f235fc08d903c8d47126c3514be38022219448981e311fd1a8e351861497032e0467247c982a61f225c0c535011a1c7c56bc4e720011fde3fb8fe10a6a1fdc04684e72002339255bc1a721a929d60d3905a8fef15242a3807b137e29d438f87f7149a05845058d1f0dba19cc369864f139e25ac39f8d89031e026c4b0884b156b34ac26249619a3e1b6c357891d82be23ce1f884c082c305846bf47f7811a15242a3823900f626fc2d887f712d61744369864f1d6e0aa429a81de8f132e043c48be307122fa2282cfbb17a60e1c67a408d811a3f8428285308fe316944b446a5966e37da298ceeb0aba15a444845058a0a15240c7808d00f634646e589c90ac621c2282cea5011b01ec2e5808d1b76151c2a487f115fa2b744df8505149a347c36986dd0cc21a24339871f051225ac16d819f1d7a282c4798da08a0b36ec2a485470a6a180c154871f123a0b5c11c832702d637aa203c0a30f41078e0f18d80811b36ec2a4854700f6172c3ae871f0fe22b742038dbb0a92151c03d89bf0eba02340e28973141629347958d7f02be11545944407937e25ac14481c514990a2611f85b11a3e3b246e58c910dba212c0c7809b0ce634ac21641c58c0637846d78b36811b0a942d482491a9e2fcc0cb81a501190266507854113b101ee203807b0eba14d40e28ffb035206644ed85c30b4a3b542258d1d01310716203807b1d620d5c752828e813303542d081c50132141417d82f30f263dbc089407b880e2b5c03d428185be390a04bc4d70f0e179c0f2821680f7101c03d8097050214c414742818352068c14e85c30b4a1d744b482810a0a0d4c2258ed50b4203540458f67051203dc176816d05c10a0624385a512d21804727829d0b861d7429a85090b3a13a45f880d50ec20a240de82ed05e629f417083c7221602ac3528d48812f101c03d86011c9e14c42e1875d1816166c2ce8961037a377c179828100d612842fa83d707ba0a3c300910b090e39ac26b809701e202624b0c29d207d01ee2e5807b08bd14c620385350b8606fc03d89610a61185e86385670c2d25862738edf065e3d4a491c01f17e23cca447d11f002101ee4b0840700f62b5c79a47c391aa3aa2285c357051f04542a0853d1e29045655a8ab7167d037e2e1828f037a377a03dc45301be101c2d2875d00f6068c0d481990a0a1f0c773844a80f7037414e80df080e258412d85c30eba14d403d835b06a643ac735850b184e1d841798187111e14e408a9119013631b48808241192216b45708549124501ee203853501ba0a742e185a50a163fe47348ff5005a0bb417c82f303be062411d807b042d037e20385350a22068c67284070a6a1444284859d12c213a43ae8ed50b86037c0e282fb05f20ebc2e18bfb1d36401c2ef85f492c3101c2d284e71f6614d40df89611d8d383e2538e0e9e6b3cd429e8f7e9e6b249c2a089708a63101c29a85309e2b3c545454f23881a3b5278dc56310c92c062ae8b009e2b158452d4f018f7e11ca77ec1a720d523562ae856911a92ad62ae856715690e5e49b8011072e256a77dcec9109d223e77d853d0a92223a77dcea90a823bae545856311253b9e1a98ce49dab06a40cc801e9d8f1d7429a8baf1e5206a400f4ec587e6135a758c5350a213ab627484eb01693aae86e8ee700a53aa659f856311ad3a962738c0a893b127426b4a85837a01aa447ca850ac6223a742c0b320d90bae14c82eb01b303641424e7b82be3eda409c7b50ade204a491c80914ca3b244914ad78eba14d41238ad69ceb10a42d04e6f86a61422735c75d0a6a297e288835314bd1dee7fd83570ef614242758d1c9bfb37f41e44e5780ce05ca728cd710115393e2e182fb094617e2726c3ff205d392e6cb90411b1d391e23e85e89c8b001c02b40298052015c63c44a9881e12a271ccf15011211e26d3cfa51c1a424a609c5a708121682296c5a713b6304a295c2f900d5032604e8216816b032405a41478a5a14ac1ef9028816302c40a34cb787a64382203c4070a8e36ea649c55f15c9254e39583e30dc519de2af8b06880f101c22a85cb0cee09d205ac0b5003d19de71c8677080e172c4ac895308b23f7a4a9c5c7053a06fc3b0875d0a6a0a544a981b91fd51d8612990028cef32dc3ae84071c722bf40df877312d619dc58c87c112b2059437b84591416) (ReplayFast.packedGroup 6 0x3b244e14909904e2b544b08a6883c7078c285808d1212242c007855d17c5242e2ae8963129e25141ff8d0a9213078c28585b1016a02342e786dd0ce61b4c3278da9001e1e0e2d8808d0b9e1b4c330855d0ac601843c1887d07fe36042ab88c683c7142c0f18907a23e205e2ae85610c2e3b2440b41e399ca0b7c14485b1016a02342e786dd0ce61b4c33081a31d7a078c88f450b88b2142c14485b1016a02342e786db0d5e1b4c31a911f09160d5c483855d0fa2258c4a78d970926256c20487930136240a483d11f06ae428c05d8f6f096a2ecc79149039b2e39645be450b88b216c405a808d0b9e1b4c3278d8901360a246df818f096a142c04685b10b9e1b6c357855d0ac2205c556888b97de057c311c07f0981142e2d880b5011a173c369864f1b12026c1448dbf031e12d420d84f30232029c0f1c5b1011a173c369864f1b12026c36d86af0d3e15742b08ce50eba2ab43b589e301862a942018f39155d029e6df85b10b9e1b4c3278d89004608fc36886570cc2078c17290e31b0209e404281790326188c05342899206222c2af855d0512142a481cb490b6202d404685cf0dba19cc369864f1b7e36240c7809b156a1c7a445c4590e3e2d2405a808d111636ec5b1896116c9222e2d885cf0da6193c36e86731b5210b242bcda10686026c445850e8e5b126c65240b5910e02d45c941ab835a06ac5fb809b0e2302b4213834318c502d642b80b50b6202342e686d30e221a242ae8a2b1b42026c396488b8b3a39e2388c0c10e2121fe1ab87928e2310c42b1887f0e221c961ab8dc31766222c0bb443188621bf40d687251cf23f6c1ae8a7e90af02342d880b50b9a28c436c86b91b76088c469816118991ffe060872d854a1bb205ac0b5011a2d9c23285b10b9a1b6435c872d1206244c71d85691fc2215a396c5b10b9a1b4c3278d890e7e026c0c784b505b911965c785b10b9e1b4c327855d0ffe40e451540b596ce2adc05a442386a629fa05ac0b516ce02342328423110e05b474c82dc884716c42e686d11af61b6435c86d30d12193c04d80b701563624483872d12060ffc5f88423068609cc284854b121d119622c8bc0816b02d42d8808d0b9a1b4c3278b6708ca289451783ff1212003c4e990ed09ba29047378ab71215242651785b10b9a28643688d7b0db21ae41398fe11481119604680b51782157416e8a3507fe342c44340b596ce02ec23282dd06ae12d4063818f0169119604685b10b9a1b6c35786d30d3e02ec16e8357096a3dbc0638793031e0ff46e58909120e124c23247718022026c3b849918abe2642752c18f013612d2062c4b51cbe02ce06280b317e13a165448a871f6139de26e90ec9c5338a413c489f91923edc44f487f8ac621fa737d0a10e7d221e2ae8563110d0ebe25883ae9cd70e045eb4d5396fe2b6a139c3ff0b6209ca1b6c55d1aa5087610e81c284e7137464a83690a3a09cc1b642dd8aba0b72437c86f0ad22722719c48d0a1e3eb47c584e9018a38ca3c1c8b90f0627da734c5691671393e2b38a589463157c5184e3b920e243c46989129b87397c8518ead096931362af8a488e4b0b6c3928c630a1e16746264b479c762d1a5fdc72117f5026623e809892430ba46e140a181423e323cec0151241152616a85488d47166435140c78f3a031a71dc5c11d7137ee2408dfa9c6318047274deb89d239ba6e9c27d1e4d2ece2058bb299b30a6c85e493580ca24d2490c0091241300e8528c0288631bf42184c638dfa336260dd09718352e2e7bb8b8a91a716cc4694a75a0e21594631469399e233e41be8cfe8a930a8453a869282c316a46488fe105b6067c8628973054a273c376809b0a92341c4b48dd316e2088c83885b102c22fa42af815f165d374e2b2855d1412212452589bd1b0a2c9a683c2a5139e067c11c8dd31a0b061c0ea4be19a0e2f841c08d049a6f013c10bc219042e346611981f092f325e442546a38b3e1a8c82e45498a923246853871e991b15d43fd4c07895e301a497c1a5006209ba086c2a514fe0432360c6c1095e2cda475c16f09123fb40448c7889770d0c49740c389063bb4475815b009612ec24880c285132ce45268add051225aa0b0cb29149a05845054c638aba26f2605c23919c9043656380190219301e2e087fa83b30b5438f89cf033e08e40ec48918bc2084216ec5611441031e06382dd20da06c44484bfb893625643008ca50aee330a105c20b00ad2fe62df89590ff52fa62e88cb90da608bc31a8eff04312f963ef88510f721ffc3c187ec9703069405e8e76965b2a942b08b1e94cb3f8467249c387fe20ca4d2c9a50ac61ee24d2c0610ac6028c5d488708fe71fcc4cf466f8cde0c8a4c4c2d7047238c24bec3d507ae1f6a404cdf71c7618fa3f9cec90fbd1ece2d785b113451d7654e8561160d1b1e11f897c8a933f84262415582ae05542fc41d98fe607620d5c1ab017a2fda08fcbf9180e047c646453d89020bda285c7b31e223b24779428f8b5a0a3a24ec59b1d0a2fc212bc2570d8d02d66e5890a813305a424e408d8b961d7429a808d013209d428589890b622e047f38b871a6e167427483431cf2026c05a8be51385142e04685cb04ea026403d875d0a6a15242a089c514ca3f9c5c38d370b3a13a41a18e791a3e026c05a86d318c62b82147c5af0b62269204cc08d0a6a)) (q (ReplayFast.packedGroup 6 0x234519819d148605b412b82cf818e1dc474c4257810e28cc0ce8a4305be095c144c5a5213d095e0438e86833b021c529875505be16c404685cd0ace287c24780510e6a28a405d80a7024b12d41ab908301ff06bc00140a796ea021e0538455010e049407f85b1033a02342e786dd0ce61b4c33082570fca158c2ae8be510fa06c44654257810e03fc05384530aba158c4858864810f029c22a80a708a603fc0ce843500c2157400781190b6202342e786d10cae1b4c2b1808710f9049638f80ff81fe029c04e842d059e0234053819d085a03fc218825708a60274092855d0512138c4b187d11b0a23fa271c5b10b9e1b7433986d30cc2193c6df8d89031e3af484742898b62173c36e86730512209c0d889ee824b157409285b10b9e1b7433986db0d5e138c4b187d102be142e311830689c716c42e786d30c9e36fc6c49039031e026c38384e1066220f2270c40116ee12ee46383431d750cc62e0840f090224047078f630742007c027835b00690496229809d0aba16c42e786dd0ce61b4c31a8ad5104e25140af8dbf1b1e2fbc0c782e3045e0864023804f024a0b1607c8ed706620b12218c42d014e027407f8431095302e41364431833a03fc04680a7085a114c04e84310bda123c2d885cf0dba19cc369864f1b52198431280f921c6157447f4431811a1fc42d885cf0dba19cc369864f1b522e6c2ae843088cb2ffc01c809b097510c64b18d2112b510b607f80a7013a06742188465085a16a44b4850a885b1194218819d011a029c22a842c88cb11944e784310b6202342e786d30c9e2d9481c8b4888cb029c2298b58886303fc0ce8973011a16c42e786dd0ce61b4c3278da9169106c60af8798810f0b9433085b1048a438c0d88279010e100437042898b62173c36e86730da6198449e89e7051236fa216c09d0b62173c36e86730da619842e584530abe3df41728ebd1c7e063c6df895e833b221c05380ff033a02745b382cf8dfa09b405e80ad18c60d4c086426d835a09b416783318b3a00da16ec09b017a1c42167c1ad0dfa09b466d859d174909ce5ff803901360d0c35b419d910e029c046845308ca029c07f8b67033a095e04e87f0833b029c07f8b6708a602345e081070aba0672083c48f0952041c312419d948a348451e410780a2027425285ed020e0fe45e48b9d03363a1207fc0a708aa339416e8d1f0dba19cc36986890cc2029c2d8809d01fe067421681ad016a3af42ae856104ae09cc0af8be901362fdc4f1427395221eac4ee42578fc61eac408419d81fe241c22980a681ff25cc88f808d014e0b7407f8453013a347c36e86730da61a2433086d11b7e063c75e86170ac206742e284e70a1e0d0c6b08a6300723d6c2d2840f0bda3eaa0cec55d022a278c26e8f130bda100455240ff814e114c04e82dd1a3e1b7433986d30cc2193c0468ebf0ac2157c5548931047e36fc6c4818f0046026c04f8ebd0abe1d9c08c8d1f0db61abc369869f0da216c40ce80c31542100430984e109c615543078e230c5e03fa058c1ad013a02e4136859d0a1e092c7d186fd08a6120c70783311d0203d405840c782da255a05ac0c10861029e42b87a704e6155c06380a70b5216c405a808d0b9e1b4c344866119ca121c2b1855d00c2196c45c87b91ac636841a1809b221221f416782490f5643442f48d5d216a03e475183950f06095c1d08a0490af1e9c38f47ada21236823d3c557018e029c05a87a70b6202342e786d30cc20b6c36e8673035a3af434487ad0fe2185a3d6c1ad03c61eac2ae89f68f4f029c13985570b5202d426284870abe15744bc47838b6202342e786d30d3e018471188c0833b157c0ce4557818e029c05a808d04e6155c3c188570b62173c36d86af0da6158c3d687a7121e158c45a887510ed1e9e2b187a70f5e21d61ff81b08f5b21d43d68d85114d215e05a80a704e6155c3f2c1a711ed1eae73e8bf7013602f4056842717e2314a3c1c5b10b9e1b7433986d30d12198416d81ad1d7a273c2ae89ef13ee078e0d681e28aaf1c7c4e7850b8abe15745b28b631b0a282a144c18f1d7906c62d881b084e7029c55b80a712e61c7a0f1c8571ac506c66c0855721d906762b089de818f116405380c103c6031c6e190a309160d5c0ce81b10005031e05a80a703c6031c060843104e6158c2b087370f56361443942739b0e029a063c0c108623d8406341e3814e1ffc38f40a7814e26fc14480a70a163f842d8808d0b9e1b6435c81e30aba274a0f1c939128a25044698918814f1e0c14487e503c6142c05a808d1b7e063c0538061175e3b2413940a7814e3b247f082738aba16c42e786d11af61b6435c8833101a09cc42740a79fc213cc05389c385a21fc2053c5b10b9e1b4c3278d890db21ae433080a7221242dc4f589d711a627923c1c7e503c60a243c189c30aba205c5f149d38b62173c3688d7b0db21ae44a7892704e625c24e1c28903c61f944d2c2df0fe11e0e0f182890fca142c05a85b1011a173c369864f0dba19cc6d48783102f0b4c3f847e5a23e26942858816814f029c3f249a583c60a24484cce50912169416f902083c702d404681e3121226924dfc55d1e3526962ae85b10b9e1b6c35787d112c6243e0af8623197124260f1850b051202d40468909121715744d249098b62173c368855d1fc226fc26e8f131212) (ReplayFast.packedGroup 6 0x21404380b100463d6416d87f106d902160118107010a15743ef899f13522ec44774085816202140438023134a3d62083c459016103fe11585f681a3115405840c1a14612d472f80af017e2fc205ac2db04da1bf40d6813b04ce02f421140b18046023404280b1010e3d6406082db04da026c05680bd18c60d0c2e986d30aba1a24213899e8163008c4db80d100461574477808d00460214058855d130a1fcc2e986dd0ce61b4c327899f016a23ba068c0231eb102d66858c6d0b16026c1d3825c8163008c042808721460d5c245808d0ac602c4473886d2106034404d80af017e368c5f890b88163008c043855d1eb2023401185d30db61abc3698635010a428c1ab84530916420c05380b101a2026c05780bf016a2fc447190311cbd034607f8fac816b16bc851848b013602bc05f842b17e2397c0c78e490f7a057c481899911c902c60118984814f0d5c24580bb1f4e2a247ed87931e6d021e0118a74810b0db4011c087010a029c0588023020e02d4068817d0fca030422a85b1011a173c36986890cc215a4030885114221eb4583417d818216c404685cf0dba19cc36986890cc21edc45687e510f60b94871830501f203f408d88c11b42125c45b40d181a2008e0538085010e16c40468011047e008c05a8dbf0b9e36940c786d3013612d432780fb0ad2018481c885081f71edc05188ac8047021c00880850162029c279808d016a3d040118817018502d60428ce48163021404380fb016a029c2d8808d020e173c36986dd0cc219cc3f2817d140202c4464417d8b6202342e786dd0ce605f42b4885102be35fc508417d90f606c43db40c1a1460302083c085010e3d02060c0c10e4903ee05a80d1956e029a05ac0b5010e0214008808d014e13cc7a08023018721ec2b48a10804716c42e786d30c9e1cfc36e86730cc207d401140b5810e021405380110b6202342e7823f1b4a026c369864f0e7e063c00780b50db61abc061856f03fe15a406884b510a240e45f78ad281a3023439b8bef1029030e46487b71d92057c45684b5113e1fda05ac8850ffa3b2451484b51fb102c617282b303f20c0a053c71f010b021c2d8808d0186041c16d8085035a02d413689cf013602b405e8c630686029c2e786d30dba198434486731d7a109c4f640a7816a02345148f2105b902160618107010a0b6c2d48968810b041c05881f3010e029c0ce87ff010a16c404685cf0dba19cc36886570da61a2433080d115a6280412282e521c60acc7e98279060a03ec0be811b0c96368426940d1811a057c71f82e5177102162d8808d0b9e1b4432b86d30cc2212441287eb048a0b9487182b31fa613d413c808502fa19ac068419d939e041e06180b103e6021c2d8808d002208fc0ce84f30356041c6d281e30046270c84340238b62173c36986611b7e08fc6d28023099a0aca0f1c5b1010e023408385cf0dba19cc3698635002236fc0c7823f1b4a030c0ce81ab03c6028c5698d8f17de0b8c172822f13da0b4410c8047009e0b1471641e38b62021c04681070b9e1b4432b86d30d1219840088dbf031e08fc0588da5018606740d5882504ae1fac17290e31afe078c2708e2884af021c05880c3002206740d58825047e02342d88da50b9e1b4c3448641013636fc0c781e309c220c4198883a820f021c0618011016206740d5823f0b62023408387fc835708fc2d8808d1b4a3a946e5419d810e004411f80b10b6202345ba8da5033a2d3c0518d52833b2d3c22c85b1011a173c36d86af033a2c9c0af8bef0982160459c419d8aca36ec4b08b2e820f37c451440c3810e16c4046819d0b9e1b4c36e86610d1219cc06182db0ffe13140d68ebd020e2a543d589e0820f021c2d8819d011a173c36980c3098a198416d86dd0ce606b475e85671422273c061c5b1011a173c369864f010e004408381ab010e02c408385b1011a173c369864f01860042083c459020d06ae81c86168187030c2b38850820f067404380b10b6202342e786db0d5e041c40a8aab02be2fbc26085811571041e2b38851165e16c404685cf0db61abc0af8fb71515030e40a9039152902c604385b1011a0b7c08385cf0da61b7432786610ce60b3c058848f00a236a40a2801101f209b48718bb91d3203d45f940b181620b7c14484c48163021c08385b1011a173c36986dd0ce61a2433082df0186114c26281ab152a02c40088dbf031e3af427089e10bda2a8a058c453152a0b7c0d680b104e62a8a0d5c9730ace13140618087020e16c404685cf0da61b74339866105be00446df818f1d7a06ac2708a110bda2c7a0d5c4530c2d030e043810704ae13140d580c3155506ae2628257020e021c2b38b2f018716c404685cf0da6193c16786dd0ce61b6c35786890cc20b7c0d580111b7e063c75e84e103c627d4577877d0185078e1ff84bb1ac506ae2d8808d0b9e1b7433986d30d1219840d681ab03c63af44fa42cf813602e47134257820e021c26286170b6202342e786dd0ce61b6c35786d30cc20b7c05d80b5002236fc0c78ebd04ae2aac54d8ab914b227841f783991ad22a8a12bc2df1fd202342b3875d165e28447af80c31ad22c7a083c0870b620234083816d059e06760438a1f0ace294a083c087011a294c0ce84531452290c2d885cd0ace287c16f8051194e15945258401020e28ea0cec0870b62))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12ac26a8a36834f0f742fa40ff8386330407f416185fa377a056c03b015a431401140ad82c21c7c0d38ce504ca3bf42f382931cc6091c2878f8b201613a414a80ad003d091e38f81a704ca0a4c7318ce51a9e091c2e186ef015a0d4c0188dc31dfa179c70085a906fa0dfc32d8bf086ff170c2d0841906761d347f8801e86fb069c1498e63015a3bf42f390cb0376007c6a688090e990dc60fb8c56862f1ac418b436d87ba13ea143c5c305f206f414343418b5e16b457c433b840638c424d80a708fa0be471284fa866f21e42b48a0a85870b8c2ef85f883db01940f682c286631594524432980462e22164d0d900d50b0e161815105910c6e027801e86071f5454742a385462f8216acf2904390b3e4168369108d03960728cbd01ed0a8e1518bdb070e340a151c38d06fe2f72150ce5707f109a672983cc842b2e8410a8cae820325cc55b810080ab099c0cf80b5210a3a441258d1900a9099e0d28eca843b077c10e81da83b30fac0ec42658076008a0f1c06503c508de2b58565132908561c08cb0841701a411d41e3847641ea08bc7e5139e040608085690ace159444e4101900e15ac2b688a081730e741a0403b81721dcc01d40b99a0e02e401d82a105aa207a06dc3ef097d02e605c8ab1007502e61be810104ca0924126803b054202e416a8237034a05ac07b80db022e01ac10584a5091e3d3a080c2a11f4600ee01d8455017100ee05c84570076431408041dd807e0114331410180760b5477e871e8077078c2a4810105420b540ee821504ce3a0c18182cf04de09a401d83c900560b54150826904961e443fa855105450b3e74182a105aa10ac0d3819f032e06942a886bb054742d41674267820207741338215808600fc73e80ed042a1d320eec1e30a92040415082d506060a8c0ee826f04d236f4126803b07920cdc53b41dd820215240f183030546099c0ee42a3800a00fc0228e7d01da0f2437e86ba83bb3a0c11b82391e5e07740d381a50d760f2432f869683bb3a0c15082d50dce077401d8dfc84cf078c05c82a105aa0a8c1338197034a0cea151c0b903c60dc45c08a7e83c7040437a81e317020b5408681dd033e069c38f42918aa20ca20eec2a105aa09bc215836d046e15440ee41e383c6067c64841e38172171415082d504de1b9c2cf8c070661040605c845702020a841518247017217242d48e030522413c16a819703c63a7c009833a8547040405c85c9048e0a441fd82d50b523bf486281e30aa2152418d82a283c702e40df90ca8203078c080433b8b5210fc19d8ac68203302c080433181d2113a0eec6e703b6092c0e141b186be0cc2080c3fb0542152421181010f2236ec1af855103610406150842b034e154408081dd0452109a215c2a10dce07541258cc1084f03c418e44238dea15241fd82a101720b54211826f04d21e440d2835f1b7629fc1b8825688470a84400403b925e00ea1d3cc0116c20e046068b5d074e047462243a7989e0e04628413b80360d9205cc13b074e181c05c43a782760e9c30480b8874f152422f439987c2328a0ecca8f14ba0fb453d40b982d602e40ec4389966e19ba09dc549027509ce1398bb686fb39f4076433184ae36ea194c2891b750b7624583cc85470b144464273999e0e14669425b80620d920ecc2a305aa0b7419041ad99c2337c1c08bbc82fb253438f413b82760a840be845d11a226240ec904f1ab2076c12581ad1981076609d81a703b106b60b08db482fb117c09d894d03b104ee15082d50276413c37a8b81021a09cc4c4817d06da33920bec329035904ee17f825b0276069c194817c835b096c09d82ff02f904ee15181ad05aa0cc43738df9049604ec0b081df03b608dc0e1436d86a63b8a09dc1ad06520d1c3048751027633921a3c5cb08bd0cc60d381ad03b20ca62e581610aa10c0e1e983f880ab09bc05e80b500aa222216ec2691ba603da167c1dd19820c7a162c78906510ace879831e836306c4159838f07122f32159cbd7071633c2144c5050511095e32e82571e162f4a144cbd719fe0e1467c42799d423b0c77841e588fa261a0d6c2730aba11742af8b3d0c1204ec2b188dc82770a8c16a813b035a02d472181e514c6353c47e427383c6117a136c3e91579095e777837d1799091601f8045079105f60be801083eb08842bc417d82fa0a8c0f181f503f336d405a900e83eb2d2c0f1c94d0546181c48f871e836333fc5e9838d19dd06ae1a3852482fb05f452a419d8b760a9c7a5417d9bb22534525410786d21492068d0a306ae1272063c6a70b9d02c625a90a306ae122c7ed8e050056000c8418052814f170c3c740879c6225643e0806a810b093c6fd844a8047021401180d11326029c04380b110dd029e0118085014e1f74063801108b23b244ce40c7804602144da80a70fba260c0af808d0ba61b6c36e86af0ce6142a03fc07f060d029e0118085014e2724083817d018e3d5a0bec023010a029c4e48459133a041c0b680111eae3b6c74c4107810a008c80e40a7804602144e48f57010e021401180a7134e03444c9809d0952021401180d1132626d405389a708a626744c1808d0022174c6858c6d0dba162c04d8673074e30f2053c023010a26d404685af0b9a03444c989c9010e3d5c16f8051014e1cd44ce40d18046406c042c0d1010902c615280b4810b) (ReplayFast.packedGroup 6 0x170c3008e310b060a1c24b8ddf01be3f42149ce310b860a4a2c1c5931a5d1606002801706ca402a05fc4f30aca088a01ac04f017e0d6401a42fb85f603622b0c487201225d403540438086448a2abc30d004515260ca81a11a2634ca041cbd700da30d2006c16b091e014463c804105b2180c0418f7105e234c4193800d030a08d21d1c597074506162559018801b123c16c800d18f202ac7e8402f830a00bc12c833c834f335c0d344318c0608e4218430d846e05ac2a4823703da155c1868603091e0b642f48b5500ea2d322abc603086208da2a4c23705b2180c787443185b20aa421841ed89e61312014c02903da36ca265c55f0995150e6128515187108de011803b0abe08dc6ce85430916169c6aa4543802213cc2b2852b96e23b24572450b8f6e108c4564505915e108c3dc44fd8aca15b4432423789e600ec11b44f78036044211bc4e10ad6138c0c782370a86372c4ca423789c2138c0c78dbf046d13d612086c680bf0b8c02f44ef8146098c27e8d9a89c7094426244e186ba25ac2b38930897f0b7c27b4015801200520e5c4ef0395026630480988977304c61744838b7e323219fccc91dc9005600a833e88d7071c811437f8b8212bc65143619d9e328a164cc1909120e8c164435d8ad6435a197d09106790c96020804508ed0946532804a830f16543b08bf08257120c2354115950e3c02025c37f022a339402582df1fd238cc1ae8355030e112c2e185a5085216842758bf1042e10a42178de9053a04aa0c3c2df1e8a07a4215404b822a339416f837f065e143c7c5859b0b3a012c192821704a20a74055812b1bd1012e28784e91f16144416f82f31e4a2494025818704310cbe08a8ce505be12ec1bf85cb14c612fc192821700960d84197833308be39cc14e83af05f206f47d744bf849e0bcc14e8e5b08bd12ee4848114895318042fa8e110f0d125e053820320220be47084325802a00fc10b425185be143c2758bf10096085a0c3c1d304a1037e2e1824f05e63a5406f8ddf01aa089c1654115895202342e986db0d5e0dfc2e18497026a045428784eb09d2061c37584bb1a3a0c920c3c5670ac21de45978a5302be10b4260411589520454672808d0ba61b6433f84bf06fe170c24b81350b4a0d0c1ae835509a61384375844b0976178484281870852373417c818889771b7433986db0d5e12ec2ae87791442392c55644e18ace15843ae842d1a2a2a2a269c2f305a2306c4cb44cd86ba0d542258e74897f114c24b44bb8dba19cc36d86af1556287c7258814897334743c944a988b2125a252c2d105e6300c3a344978076023424b449d880640ba20ec41d205d125e30b888f079b108c1e6877888d7129c619443182d60c9a059c59b016641b2192c5df1f5907b672281ec805305bc24482d900510b6e045875a826b302c09a42518a1e14440e4905481bb03dc06e845e8397094488341358b4a072c09a848d1aaa339209ac1cb06fe339416b821108620b5c10c82e7052e0c9418e8e19026a3eb20e5c1cb0b96117c1bf82db19ca0b5c1088431830e0a5c0ea431f894e1caa16dc24f05ce3b320e5c37f08d6072a0f6c16f091223ac40141cb88620dfc2d285110a1e16742ca84eb0396339416b8211030e3f2c83b41cb8c120b34173808f03da0b6c18b81cb063d10c61bf843108d70b64235443188623392235c2990ed107b612782cd193a3b940f68d7c88630b5c70c8218873b0bb42e18bc683f30e740fc442d9ebe2cba215ca61091a276c00f842f0fad109e01d885a84cf09246d782668847028c3cd8c610b990fae2538d1a879b15742b38814873b15a42b38868871b22bc81c87b886ff008c6728e6d1fc208e468b884286fb2b84561836914d10c5e6378ed685b7182472342a79eb221ba024ca99009222c2125c24b10e6159c43e42a58b86019417d8dde852b0bec2954293898629f417c861484df0f5c1ea85fa84d7355c0884267875e2f12132c265152e15bc45742658ad2159c44b424b8ade15a44f142498c060bbc80f41f990e215bc4ca41a5834a206c201881c834b10041ff882a833b06744d585b3138d06762da85b7160902c643f80b0832f22ec0248a9e82fb2ffc03040e581ea404205ec2f1021d02d6301806500ce0bc46dc40ad891e182a01dc03b015a17fc0ce40ad807602b40fc8fe1171101563908086807702d422b80b50076092486d817c8077015401d8647016900ee05a803b218a05f201dc0b5129a015401d85ff0b72364c12582651bf6196425581971c7a039484c80bd1a723aaa0cbc0b5129a16a40cb81a50f7e13c453f85a081cb02d4153824b00760394132c5f31b25092e05a894d00aa17fc6f7871e848f0fbc25c86c30b05067e53e8d44821b103c73240b5816a273c05685870fca02d605a897303f102d61528055015a00ec2d481f9218a0b6c74886ed047a026c30c8969033e02d4133810d1bf6091c2b28b4315d22734591824b09b616d42c64247949e28344268b1b1656091c71a8e66849b0c5c28741f9815a07e42c3424b90aa28543ca89cd21e22c8a123ca0d138211ac58d41f9854a02b40fc41e3845e3a4a08bce070bf504065b7857880ab040408b805483872b14571836914d501561528ce5098a0b6c02a419f85b6067c82d40e580760394376826b04de1664125824d0bc2078c071814101ee)) (q (ReplayFast.packedGroup 6 0xa94011877d01de121c26b83c30f3103be22f809d0bd20f143cc40c5814202ac05681d3046608e40d18e5f0a9e14d40448fe1007616945138ced0082004c01f873d0eb603242f382d107961d34759813f0b861c84264824d089208f43858703034a325438040a1815a02ac0e481d30472068c28783531cbe2e942a78fe10b4a343c06280a10b860a2a050c06700ba08cc11c80a0818b019c02e80ad015607240e981a30a1e08cc11c8e5f0a9e3f842d280ef01430bf405080c51c820f041f284af08bd03be5d281a30a1e0d4c11c8d0f00ce01741198e5f007602242d2828312221d6c6a683d9033e05cc06e40ad8346143c1a980ab03a608cc11c8e5f174a153c01d80890b4a02b42f780ef00ba019c68780c50b4205cc22f841308821d6c07b40ef84663f842bc40ad834602ac1198e5f0a9e3f842d280ad03ea311c02e85c108be03162439021041a067a056c2331fc2360a055cfe101560f740fa40ab8b4a068c28783bd1c820d4c0558045046608e405685fb1f7e0f6c2568cec815b165c2f8813f00ce054485840ab808a08cc7f08ddf0bea0f6c0ac8cec811316946978f9b01de02ac74c82df1c42022402080510b4a02b43a8835321f23e9c19e82c119063aba056c0ab1d320b7c7108089008203147cf8bf1015903161b3821b05be02ac71080411d32022452f80c501de01442d28109020606242078471033e2e9a077c0ab05be388402085971f36068c1b3821b01de040c082839f19d904162478fb1142e11ca077cf9b05be02ac71080411d3202242ca8ba5034602b62878353003e07a46d9806719063ec426787888157058c0558b9d01e2068c16f848f00a20514389853906ce291c1cf88df042e041474240ab8f4e02b4028848f05be068c2a7873d1fce1adc10b80ab1c3502b63d380ad02da123c02882df01de0514247874d195201440d1829d0a720d9c0fe82bf0436074c1ad818b1fce2492056c16d091e1d343d380510f5602b434b8367039207f43118dad09991eae0b6848f0e9a014416f8fe70d6e02ac0a281050346085a34bcca9004605b4247874d0f4e058c02880ad0a720d9c10d869703923f843be8bbf0f331e645ec806d186d1e66816806d0f3102b6028848f05be141c3a88fe301591e9e1a984e917211e66616851518451e460118a5513960b94509478987f23ec2338c40101461b7a0f1c15f0ce618ec18381e3183915be31b86391ae619c42b782628f07063c3398d948efb2d042ae8b428ee70f741e447718a0e0d7a3b3c55d1c9d1d8e24d84870c0216442c784750f1e17e40a8822d0ac110a64b3856512e10dc6214836483ef07dc1b847558aa209d463545f38be6219a2b5c5c1194504d616c85a50c0634b201bc0370ed2023454740378ed22a3c01d8927006e27641208c4b0ed200ec09a8a1b124e36ec2b5880d151e1d8c1288531018a29a463685d30136387436e456f83fe0c1a01bc1351b7615ac4068769151e1d8c2b7825100460b4c3f882f31e8e3d1430f81051f3e00dc0f4800e8adf15ac40682d31b76169484f856b101a1da401d8927151e063c6df898d0c3e29cc1698f4503023d1c08280f9049e36ec3b18a791c561d540d485a5124504d66dd85a50ed200ec493856b101a2a3c30182d91a5a04d40c787730ad620343b18daa806f2fc401b89248ad71d9c3b48a8f0ee2138c52d856b0ade2a040d188928ee31da4547877d14d2108c3b48a8f0efa01ec3b8898c8efb1da4547808d023226e45408769151e02c404d8da30ef3063c06047739b7e26323b8ca6901461da45d48a8e8ed31d646dd47678076249a277c6890c9e13ba3aec5ff0e951d565378a6c8ea306bc0cd801e819f02040674747949a212c0af8b2883df003c0f7473797a22f542318b988e4b0aa465643799a960de47c683c686e7362c1b942bd8a423b0a12cc2bd04b10ee61dc85e8829b052c0a68d5a8d87438465b86c28e230cf474e413b800e04ea10fc21f0ed91c1e6168b69070230aa37ec5ff21bd1bd67e38bc28ddf3a8476185f48ddb2e840368c168dd72dec03b8c5e84a7094c6bb404b80961b9e1ab85108dc312d402546c78032001c0d946c387be135a0e5c1e903951336266845e8203040477846bb87de3b72281cbf10a0634da35bcfe7003e06bc52f40b986de02e2353c59b1746276a337c4811ba9177e0fe8a888b9317242ef40df8b863f840d185a50a1e16742438e310c02408406f828700d629f47208e1f0676128420885f48cd70da449444cd8b86169428084cc8cbb168c32e4663900a2b2232ec5ff1a5d00ae02980070056297a19ccea106f60ddc19c8472838307043df46598056014a325c54b1ffd191e06082508c83152c2738deb1ff902ce28080b28c5f221c7a0462386a60d6c225461985a23d1a307c85301462b9a305ced11bad182607c89468be722c405187ba873b2564035426985ae0e720fec26907f507de5ae81f703fa31722f6c0fd206d177e129900485cf093c17382cd19b112ce4a984b30e5503860708c26893312641cf84fa82870d2c0a145c5869624aa2ddc35f0589050e1b485b31ac6312434684910d72050c2fa45a9849e0b442f582f31bbd09b61ff85b30e2907660ec8b3304da2a3a2c6c1bf1e19160e17689531c622f9c47044978236375a0a1c57121f9037e0b68e9901560b7c24480510286) (ReplayFast.packedGroup 6 0xfd20a2cded01df19e46a88fcc81b3038466983ab01ae37fc64f40ad81b202b461180ef07a20eec24a411f96ae10dc31686691bd903261f480c8821301e46694105878601b461140ef99a6038603c8bb681bf03c406ccc9f01af01d45db40c987da00da056c06d176d02ae2d185ff1cc102862d28d2c812f05140f08d28811f09042e98b73187a1e0c36e408b83460942021cdeb1daa297a013c08f0346009c2888fe1011602747c682d10b4a010c1ad8343170e165426c86e7011200ec2ed8097011a008c14e85d319f21b4c34480a1006e0df4055883306d2213a055cd63206a253a050c0230ba61b6435c86d30d121b4426c80a10b5e358c05589eb128240bc201833b159502ae1b48f9c8143136405086f9106220bc0c385730b5a246a050c689158240d488e4097813a3e3416885e7068607cc3be82b50606025c070834319020da42d9853f07fe312420f852509221a341f3867f0d72135c1c988d301e2032463a40979a8e2ba44bb8b0b048209b2047c1a3004e022c04e8b870b2a1b9c2ed845e8117068c01385110b4a17a41e28fe7042e0284117910f00860d6c5c385950dce37ac044803b0116176c269808f068a15740088b3113962b9c5fa8852811f2ba452b8977139a21545fa8b3281170234011829d0105010e16b82390141009e0d18fe100261654275802705ae2e0c11c873d009e022c5f8808f05520aca013c0ab002613ac2ca893b0346030402184d90a9e14d47f080270ae202b42fc8ddf092208cc1088303013a025a056c5011fc208b42bc806707ba0f5c70f80d8812f1df405680970b66035c28b40278156004c27585951276068c0608fe10a9e010c3be8089007617dc2fa82e30922056406c85e7013a0c0c01380df15ce15cc57440df812e3bd41ff86950d361a243398421145a15ec06240d989d616540d1873d0a0608440e981c90ec23aca013c01309d23f842ca85f51f92124405584eb1276068c06080430a9e1df428084d90a6a07cc2d284f30bd2027418180ad1a1a331c66e802702f2064c31e864501ae145c28d85b5036d035e35e8699012e3bd467540ad8efa0da404b40ab834603047f0854f0026140427484eb0b4a0b44720910f0902117c168859d1fae16542cd85eb168e377c1d785f5089e379c20880d706360f2204bcb951611022e2758e6d1f963782021c043013a004c2ca859d1fc2022c2f58ddf05d20bcc011408b8346010c04e873d002613ac2ca8503127639b4108802303a607242e440438346030400985010a9e117c24389892016008c14e80de8027153c0d185a5174a397c28783530026010c05082d7015602b410480970046112c7f9801f01420b5c011809d0086117c06c80d5053a03dc2e1808a81b30a740b38a8503a9025e0d1850f0b4a004c0508e5f01560274021854f012e117c07a84c702ce0754035822b045217ea04bc5a50346143c00980a10a9e3f843be80ad0786397c04e8f8d0076025c07982b505a202741a183030f1a03841b48075179d025e2d281a30a1e004c050854f056a3f843be80ad07860efc1048e5f01560b4404e85e700860d0c01d808901b2117c04b849101de04240ea80f7019a055c03581bd033a041434a843b01c104262f3809d01de0ad43be82d100760a740ce8303020a1a546cf80e0820b1a2420f8ae7134239dc4f840ef87fa11e457940e183162b1206cc45f012e404423440ad8156068c2878fe10b4a004c050809d1f1a0b5c2f383531cbe153c01d8213015a036407780f301ea0384011816302120edc26184730b2e0412084c3cb2166135a070c5a50346143c00980a1015602b407080ef0346143c7f085a50026028404e8f8d01b2153c05580f501e60424032811e831727e47da895082c702743be82b516c2300403681c316ba028c3358950823f084c68b82d105ae008c0f885790efa0ad400c85fb1fa22d84600811f00da14545ae8c1102363082084c2130086289c03582270bf504162fc82250ebd03be7f081a30026084c06c8d1703a90386261857c81b3068c00982130a1e169405082d1053a3412056c1a30a1e169400980a1013a397c5d340ab8b4a068c287801301420b4404e8e5f0a9e0224055846b015a117c05082d100ce01a416b82fd0bce010c53e84991c2e321c2fd40ad853a0752055c1a30a1e0f0c1df85a5002602841048e5f1fc202747c6835306862e942a785350112117c05583e3012e056c07a80f100d20b5c01d80ad05c6343c2f785a107fa1bac06c85d31b8e1b4c344841f0c650366062855d0193183c00840c5973e25da056c2d105ae311c2e18023015a1e442ae8794815b2f2c03c8ce8815712841f240a18bd20f1410c40138346143c1a98e5f174a153c01d80890b4a08e411981d3015602b4009805d00ce02840b98e0908be027406485e907820314220843f01ee0f9422282da818b298479840a18b4a067c1068d24802702b40e481d30346143c1a9803b1cbe02247f08375014233b4009873d0eb6179c62c874d007e0104268879908921c02050cfe10346143c1a98375014202b40e481d30472397c5d2854f0b4a031422f809d0bd20f1406c80230f321df206cc05901c103162d28d25041a028405681c903a608e42a78fe10f321df406c8022814302b40e481d30346143c11c83531cbe153c7f085a501420dd4062814b02b2))) (q (q (ReplayFast.packedGroup 6 0x165c23985950b1e00ec80880990c023a5c7b2801316a104b624d86010bf61e3c2cb905d08fa0aec5f64115832e20d204cc49b08fa0f441eb897a80e7026400d90110936180408a83f300ee165c2c7905d16a201cc2fd815105763a22039c01b2022045423e849b07e600ec04c906f1c2615e4115845901e601ca08ac0990036404408a81178f1e0f5c03b4115a022126c23e859708e600ec085c1031d3901de03b85790f1d040e22c911a8133180423e80990b2e41740988bec8133126c00d8077095101ce28981d48037006c10180a7093618047478e310e4211f40b6836d187d006e00d80730936356c014832880e7006c3908073187e338c1f0845d01ca0a42039c14b003601cc17a863f0f1e165c82e847d093611cc1bd8ef1003611640b6813909a2026205ac0c50ad217ca04ccdbb0aa204ec16240738c7e11f424d878f0b2e11cc1bd8ef1005218041da85610d0a38bc1d88dbb0aa216ea00dc0290936180423e801b0132390c1688ec10bf6088424d860108fa05b40b38e2500e502666fa811680e711dc23984fb0b2e17e415d8e4280371694014849b0c0211f400d847708e605242cb85f902820aec723401b8052126c30080731de21e3c2fd859702964174011801b0ac2403a00dc16d0076180403482f50272006c1d281630fe1004e284801305c101ce1ee85790c620f74300847d00ee08b42cb859920ba01cc14087d30272006c01383a480e70f7403b859720ba16542cc822b0c6202641d2800b00ae0fdc0728072813300ec0148721093611f41d087f1025a0b8475a80b501323d9405eced50a1d02d632c86cb0a1d0266390849b08fa34fc1ad811503321c12014c1710052026424d8601016a24842fd40b5816a00a404c892111c102d6808849b0e42310c4b280b48053026424d872b0216180423e806900ce02f480883d107e609bc1eb802909f502f6300806700d2126c085847d02de13ec1ee81a70bf6163c18940998936042c300847d030e040c05e847301320f440b890108133040c390818b0131040e0c3849b0e56042c3908709020605e4177806b08fa0e8c4be418b88fa1d8c6aa409988fa126c300810b030e02f423982d7074a006c0878139013225941c440bd8b2e105c05e85f8830f0b5c24d860108fa417423b8361082a349c36a41798c02382c137823482eb0464300849b08fa0ad46988bed12ea436403b8a7d198505a672f825082cb0f7c1cc4163804e0b820acc3b31c59055e2db8670828b093c18b412789d2143a012c829106a206401281aa823f32fc03a8bea823717942d0410985a20864448804f03d2007a082c16904920e72014c7db0052165c16440ef80de01c4655407f811a004408288ff01be2514077895b0802447c070807f0fa203f408485cf0da6198434f8e2308ce15642aa8491056e43b41718e8d11dd04264df87390b5e16c43bf894f11de042404e8916811702240454105802204145a4811b137e180c013411b81be02342e986d30d3e04144a280ef12b610041cb8c7a820b0414084c08d0046244c4b1911f01c21f442e1807f01b104164df82d1169216944b4911e81df2d24077810504a103be0778023002212045a485a51aaa26fa077c08d002212045a485a501c21f444df80ef12c601fc2e18d5501b2244a077c011011a174c07089bf0dba19cc2408b490b4a3104489820301de38da082c1a310b5037e06f885b020a25ac06f808a820b0d7406fcb4901c2116405880110fa2037c4b1809b011a122c2d387390b5e173436986db0c6a158c357886521061a9c082895b1206355448941058b5e02346b48e5507ce0e546b540ef81de25143e882ff00fe1ce40ad815f12c6121c22a877f129e0ffc2e886d30d121a7c6d0811b020a135c1498022820b124424d846712b503be077845912c503be3e8807f02be03bc4a785c1124e03642a385410a6a25ac56b897081df0bfc03f8d231ba21b742488673060a0b8c746802280ff01fc070c011169202244df407f8c0618044b189130fa2057c011807b0ba61b6c36e86af0ce601fc6e240df88a6253a06cc15f1b8e174c17181270db5035e179824f0595009641a8369101d00362b286bf0aca1c7c006803b01b201ec06b85650aba2bec01d855d01be0042000c02506561834000834f09ca189c1b480e081bf159438f800d0076036404d855d1762037c42440e1819e10f206fc07b0b5e173c2ae856505be014439a8e9902da2c9a06cc8e91336268c5d88bad0fb2348c04d82df00a21cd474c816d1365035e63680d6801b00341388022801b1c7c2ae85650076003406c8f8100210036154800c81b3159421940d7a1d2252a063c40108c9025e24782df00a2025c29c40ad8b5a031c28c401d803a002c0d9408180ee059203cc14105f217e203bc49b0f1e08b430a403d8d8215aa010c0e119a6008406b8ddd193d00865db802107a60422010c0d7193e03ac6428ccf015a334406f8c5b007a0084077836a804300f406f8c5b176e008406c8c85010202b46688ccf065a035c64f827317fa425466a8b570c22189c0ba86810736156c03b806d1996308c1038d78807b00f45db8c85199e10dc66a8109020a055a01ec0df18b62edc01080d9190a02040568cd1199e035c64f8ccd0e32047c0a28cd5086a01e46698d4308c23644341861d0079055e06b8c9f098e) (ReplayFast.packedGroup 6 0x2be2e58061030e02bc81a85631e7d02be2e58061030e40d4285855d0f7101562e581871b960a9a017c47f0f4a10242d286030076191c12c826100aa141c3c980f301e202bc71c826905e20bb461481eb0be200ba134c1cf0639098623f85a52089015623f8055023e339212cc5a51ad909362d98e4c8297052c032424b8182117a06cc5c300f60362119d06d1fb610aa059cb011605012e02580b302d1049e1aa8126845b1e9425c421f89fa217c2b4807e8397087c12785a50b8e152c0df864b1c063b7a0cdc6a70336072a114c3cd0c2d087e320821e8443158c508421f843e02f4369864f044209440c78dc913c615744f04221843e02f4369864f04a2063c6e482210d12159c4f789f71dc200da113c4870c51088610f84e702d23f84113848b0441089e05e86d30c9e063c112cdc90495088610f80bd0da6193c2738169031e098c04d84e71fb6152c7fe421f8076190488840078c0617041668d1b0f9e0ba41f5800f126a12c40888f1d000d086e6788e6b19f1085e7c38fa0842b028c2c2826082a70d341a485c482a305440a98d5a8427310c5e1420d880e40e2104c1330eb22c62099c5650266117458841338aca00ec4ad820308b62b3c279856d118642fc32e883d0266115c57842038aca080c2b688c28407159451e803b12b61e2c04c89b1047e07f422d8acf06961c8c58e84db0b6a115c7c1871483fb29c401b41f79d922b3a0fac8c30ada2c620f8c55f163d079630080b483c715940e141e185d2074e3018de083a3188400641c38aba2c5a0e0c569118906f62b28569117d06b60d1864681a309447cf80d102d1069e3038cac8327372c0fc41138f42098a003c1130222001c0c940978136025a0cec5cb0339069601d8186833f0c1417182b91ab506762b2811480a301442ef419783461f8204ec5c1013a180c68d82e9094e3ddc49a83ae83272e2c27b82c68317098c0c3417582ea007a0c3d11d022906166708ce7060232c20c1c4a71b4e40ca0c0c2ed052e14ba0bccb89201e02246da4175830606041358d5e82df0d940168218827b288c09e41678a6e14ec01b41638a421b94778414f8442087a0a5cdc9140505262ae8b20827f125c031413985ae1882099c15f0146368434886730c760c1c0388c1c826316146c4412d86660dc2092c09504b102e627680b8820f019c083401ba146006a08fd0a30ef5045e2408184802b006400a411580fe25da085c7c908d1041e034897c81df028c20080fd1136410472e40e583c61a42063ca671d92202a05ec07b0ba502de0c7809b175e1b8205ac1a3004e0942053c4231f1d026614d826881031a2434f80c680ef17fc2dc85a880e70bb478c4065a23a258a02ac5a51aa901263c28b968053447403f40258bb231a200dc48b0249004e009802900360154011401b8092004c39685770936180436b89590e42009482e815114fa006a012c45d0052012401280130e5a126c30086d712b216fc390847d0b2201940398e411a4e0ad461f8055202205040a8847707761122039c45d1b690196207859100920194351802508ba00ec009872d0aee126c30086d70b7e00a4390847d01ea03943618a7d05ee054423b83bb1eca0ee41708303074e0ad2032c025002616fc390895901023bb45fd802909360194024829307760c22024c0130e5a15dc24d86010dae2564390804903c90196009872112b2126c39685770c021b5c23e84770093054403540258076004c24d86010dae16fc014872108fa41bc0248065029e11dc239815100e61d0c0a080f301d202dc0124073a152144c3504065802603c48088f65183e0126024847d0936004c30086d70b7e00a4078901100ca11dc23981510b22050415d8b5080cb004c07890111b7603cc390845500521804024802308ba00ec39685770b7e352c8328f6500ca16442cf84710e2229f429e83b900e605d46fa8a83035901ce01182e1056a0854383811d00da2e62032c03b00261cb42bb849b0c021b5c2df80290e4241740a8814114fa3dd4085404980aa004a012c1c10c85006e61f901080271174009801b2022026401280650af1009605387210026006c808847d08aa0ce40398459013200a424d860100ee045c2cb858f0b8617bc239905d1d4600946dd82750aa23a5c5a883b7004603bc151877d023e0b4405e8790804b310c22a803b004a2e1c07740258c6203dc0e8850f0a6a41941f38343076e138c3be8049004a203a024c4e3042602d4271821316ba07dc08a8049020e225208bc01b022e404203bc01b2022026403b40a78036404404c80a700ef165403b40a7893601cc00d8f43202211f422a83390052029c101861501c6165c239812d0aa203dc0e88f650a1d04b68328e1505be03be22a8f6500461df42848dbb04ea3cec08f80bd8abe0da457f40a780261c8400d9011013208b40354013893618043c7859708fa11cc2ca801b2022026439080131e86029c74b8f65074202f2053c49b0c0217ec014878f0b2e41740a880730036004c776813f0452029c759863f08fa11cc1bd8ef101de18043c7859720ba11f40998bec8027006c24d86010bf6029c014878f0b2e41740a8863f08fa11cc1bd8ef1202204b409f810f1d6608a4003801302621bc4077413188fa23c2077c0230efa154413a80ef0a8630ea009c029025a006c23e849b0f1e)) (q (ReplayFast.packedGroup 6 0x1c7c00e8079817a1b4c3278251031e043200ec71f0b4a38c40068601003a37dc24f863f05f2196c53e8cc30f0e0f7409b8712803b0074110887c803b1c7c009877f017a1b4c3278dc9031e1b4c34486d100c200e47c183431d7640ba006c00d026a180401580790076007488782e11d1e124422a81cb017a1b446bd807b015a15a406680d710b2218477a885c81af108c3da87af1dea1ea2066c0ad0ad2157403c88ac815b01e401d845500fe02b42b18ae5007604d4300802b00f20074006910f05c23a3c2488455039602f43688d7b016a213c4198ef5006d02d601d8ec900fd02b645788b917621ee2006c455026a02f4369801d007601e4006821f015a3c0c2b684ef115d02b62e58104803b007403c8426803b138c0c780790c02004c02980b5019a02f471889d105e61b4c2fb864f04c6007405680a304c90076127805300761b1c00e80d7022210646b7811b1e8d02b603c84e3031e033405e86d30c9e09742c480530c0202d417985f70ae2093c4e8807b0396204c05681b51b99033603c80ed09c502d603c84e3016a01ec07640b589c6063c01d80b50da602f406640b589c6063c327810c80f3115430080b5098a05a409a8157010e121c71886010b96014c377807900d6128426b80f5052101e609a8157010e172c2a8860100a605a4243802b028e004c718807921fe0be470b822b1b9a164c107829d03b505a609a829302af121c2c04147826a1804009805305a20bcc12789350bee3bdc6234105801a3f7a076c18f032503366df81f88187070459140538b72170c09a85bf0efa033406181050026170457980530b56163c076814702d225a415a80a302ae1b7c265415793822bfc0ab8b1a82d316e42e18135019a161a0a3c135007625b2076c5c3026a03b2066c5b90b7e1df40a38b4509ba16e408280130b822c2c01d811500a616fc3be8af30b86273478986870d8a1a6411f85ab0b2a00dc1b4826d1b4210f41a1809b018a0334284850f02da3dea0a3c1050ad203b42ae86010b72009c46d40538b72051c57480530ad222c2029c10502d2180405a85b9020a18040b48ae9004e014a0b4c5b9028e41e456f41478b8604d60158022820b16e42e0845e81db16e480740c389b6137459d40af93962c243078c5480ab00f4015900e80a7159c54c403d8b721c9c262402f8e1e148c371402b820a180c05a80c30056254c176872b0dc631c42238b8c8057030c0578ce5020a03b4017802a8073230401c8060805f180c88784870d4a127c6fb830b1d8900ae0a3810519ca030c05780ed005e04d401d80550b4a180c01e81691ad600ac1a18267011a07ac2d687c2805733940828135028e00bc2d28055015e03b4061803d02d200ac1e48053001605fc15482570a6105a61ee8224805737ac015877321b9051e06180af01da3f1c01e40c3815e04146728135028e060c06080c2828f0154082860305da072c0a381688187023401d80c3214209620b4c02f0c060a9425940af820a339409a80ae8217108c01c883c815f015430182e90bee3da42d282cd005e042c3e74055807600bc2e1808d0b56173436986890b2a041402a88c1015e063c04d816902f902be3698689011a170c2ca810500760154672818f026a12d42878343015d0416082871e82df17e41f185f6820b10c408241178d7e2b72082c10503c21c7a082c71f02de1b8c186803b0c060b5c08285cb04ea045c31081d102e206040e241d182de180c38f82d70c4207441a3837f07f1074630183f31b32192413441c5807a07420b8c84b00fe108c56e416f8e3e05bc4b781c482df1c7c11c871f04920b5c3a2816f1a760f5c1fc8d99178905be38f896f020a00ec0b78ec307c23a0c74d8d350b820f1c2f190f682df041438f860305ae188412485cb04ea05c40e982d71b7600ec2f7830f16b605bc34942498e3e180c392416fa0be3c7c0b741818df631620a3c58300b6377a082c71f01ce0b5c0a389590b7e180c0828181166e0c8a0c0c26f0469051e12481710302098417182f1028e15d4073806a828f180c64b82490b7e172c01d80e714ea061c2d8823f0ba21b4432b8277036a0ebc0a342618c06378438f418182e200bc39582ed222611340c041c5861a045e01d811682e309ac130853502e2039c262871f061a0aa430182d7038a32b431087b302b6120c64b800d0922359c594417184c20aa43a0826b0b7e00bc01d898912b205c422a80ed17f217942f3822504e6138c22c81cf0d8e2384857851301ed09ce2df827308b20f1c01d905f21f509ce4ac82490b7e29f4137c4a3178909ae130802f05da1cac37182990a460bac7d784b311c2160c0e7803f09c6130c70b42618b961542112c03b065e0ea208bc4e3031e0982017c02f022e192438f4117822e12ac11282a90c060b5c6f085f10ff509a659b85f684c313846e58260822f089408b802f098909864c889bc822f180c2408d55064a16442c78117166e17e2112c02f0e3d060e0c78258821b089442d402f805e004c2e5845f0b4a180c18f83eb0d9a3794178810d04c2120409a876f09ce3a2a086c5c120961ba40c1909d168e0432130c5c10b4a00ec19786d484b300ec02a40c38b960a3c2e686d30da2193c0f5834300aa01840c387c304b2063c75d80c284b3158c2ae838d1eb1030e061824d1a1107ae2e686d30d12) (ReplayFast.packedGroup 6 0x8c00e80490c0a0292024c023009232d40118b230ace009c553404988ba0072014c34b006d008e18c8029013e008a014c4590039008e6458acc803b00a401d801d1f2a008c51e895b107a27f40af820916463b245678049031e138c0468b19046e02f436d86af11e607f2046c08d20e612d2024c2411b92194432a82e50dba02f44d84023805203b47ca803b00461f1c0af801d11ea07f43fc83ef12ba04cc2ff895500920b943a588e4809300ec3e3815f0a19008e00e8f95018e057c2b281fd07de1fe401184c10d56193c3ac89fb2056116c08b4023963627fc2b488c50ace2a9c05683ef02be373c1888652803b008c00e80490eb22c32024cb0f003b00ec06e8011063201240118029041203840af80d70c9e40e422d87590039037606e802281c3080c3ac8a38816b04cc05a40d78cda1aac06b830481bb157410440d785c607f41048d5b07de147a024c049136215744d740cd85a21f4c163823d01f2056412e40238052012401180a4809303340248209164501260668049162617fc099874b1619012606680d701ba057c0a4807f03fa0fbc2e182f3049e17fc099876d1ab6124425e86b30ce608c407086190fa6051403b8527009103863a588be81bb20fc2ff81330e9620e206bc029147e17fc099874b1471033601480bd0da61b6c357800103fa033430c80f901ae038406e80ed8aba28ea070c0bd0da61b6c357800103fa033430c80f91f26035a06ec1fd017a1b6c35783ef0aba13040af883a81af18d40148a3d162220f458f8b7d1cf6157c04d8aa500362c62066cf5d03fa02f436d86af005215a444088bd1b6e1ec2063c55d1075018603f910c805300a401580a48053018401d829b0e1e14d422e8457006e00a403280c712b500a603082e708ba033422b802915e227f482180a31079033622e845700c20b9c01480cd106e280c4bf8aea819b117401b845700c21c3c29a829b018f254c39586e305da35042488571063a08bc12340b780a61c72056c09b0146006c568406180c202b4015814880c302b40308b23046e2c62030c0ad164602dc4d8883d011a01840fb40b78076256a056c45d05fe00ec0568203016b1d644aa40ad88ae00a40568af11362083441e40ad815a15743ac8b168053116c0148ace815b116c78480370696159441e8ab3047e26c2053c55f197500362af800c80ff16942d185a700022e2203cc09b097d00de3b48303006e36ec0f2853080c336fc05b8b84806f14c46dd8303007600dc2ae8061131602f4369864f0ece0224405807914ce114c00d809b0316063c1254061807600440468dbf170a1d9c0c7809b011212d4405807914cd00a630385a30de615a42b3856500522a4c4548d2f104100a622b85b9055a1c747c786f31b7615941f785690ace27a455f88a9152619bc331401d8aca1afa006c00d16fe13cc6dd801d00a615943918603167e050c22b8b06803b00042b28b44801b2dfc27980011712159401d801109e62dc41118b2f09de057c33686ab033d000609a80bd0db61abc030800d000200ac00e8f8f0c6600a42ae882502be36c453340299f1e023457088270b5a222a00ec5cb000204d40468061001a00ec04f801d00fe21444278c6d09ba08a422f884f0b5a00ec03f80bd0da61a24368812921d61fb420e810a803b027c000800d0aba211409a85cb000200ec00680bd013e00a42ae829d0db61abc636809b003a202a04fc03b016a01e6764911c80c3172c01d8187001a018401b855d018d0186000802b026a018405e86db0d5e02340068079014e3b2448e863280f3023403c8851104a31b42b48fe101f501e62ae85631fc21412030c00d1b7604d404680bd0db61abc030809f086600ac000803b001a172c0538ec900f218ca04fc03b0051021e2b28c9280c3003401d8060810300ec0ce407982be13041f78fde80c3172c2b2855f0a56061a006c00d026900e6457856d15b9003601c808b001900e6262803b0056003401c861f017a1b4c6dd80610aca324c34485dd03e1018601d802b001a00e430f80bd0da601842ae8b5901022c62030cadb01022c5a01cc07b0b96131401c818700c21574504808f1495018603d8a4d011e282a01cc4c500f6172c0c380bf0abe15940478a10801b1c7c000800f0b9602f436981a50db61abc3278f5500c231b404d800d1b92063c01c8baf00f20a74298801d87de0074260407991b2090405e86d100f61f0c26e8c95049a100445c812b118500e605e86d30c9e172c0158001001e06940068dc90c5e0184636809b0dba19cc0ff8307053a00760ad80dc801b00342b48220801b21f42ae887a80030034000813500f6122430082810b9636ec14e82df0e921224300828100a600745ad8d2f06be180422a80870dde086a00ece3109121804140855102ba0e72000c135001a180400980bd0da61a2434f800113a23a3c1698f47092203e400e85690072119c6c68401158500e600089d1001a0b4c7a386011d1e124400980bd0da61a2434f80f9003a15a40fe81f5159e2bc47708f511549007600e81fd114a22cc7708bbb1132028445f401d9146119a000c03b001a0004070885a80031c7c279803b017a1b446bd86d30d12193c138801300f20eac00e80ad0aba15a443d80611b9e027c2008455039622dc46a80390b5e093426f8000815b004c460401d8076)))) (q (q (q (ReplayFast.packedGroup 6 0x114c0268379003e02fc03d8037009e172c2a8801b19f23fbc2178145059e04843aa404d800202fc09a80bd0da6193c03d802b0076013c0df80e7009a08f4028844b17660a7404d80e903aa097c142822f00be2432028c035000101360008035000204d4245801f037e171c14e84591e1a1d843a680e903722ecc0ea852d031a0814310401f817e000409a81fb003e0d641a8844b009a171c0df812d018e0a743b0404d8002122c2298379003e02fc2e58551009704d403d8037001e0a74144907d0105007e007800108a6122c01d801f1a960f1c33383d31766040c1fc401f803e17840258001026a03840bb81bf03f60a7468e82fb03aa02e4676404b800204d40df85c70b36167c29984bb07ae021a00fc0bf0002114c24585cb06f2154400dc13500f600dc14e821a801f000422c800f0ac6012c0458135017a1b4c330864f005600ec027801b003e243404b8882803f012c00d871f001e022c000813500f600ec047855d01bd006e025804f0102003c025804f17be000409a841b009e006a007c02b0096013c0458001001e0d441ac813500f600ec52580110f2e0134467808f14122a340ca801e809b012c0278e68801f02ec0458001026a12340678f6f00a201341228f2d13b606ec76c808b0eea00047b7840b0812165c0078d491229013606780bb01160004246900b00a23dbc09a80d1009a276c0dd8ed907f201a40f740d180023dbc246808b0816102470240bb819e022c000848d201602ec2a4840b1edd02ee0c7804b009e04d405e86d30c9e00ec00780d080970004045804b035206641ab80bb0005022e262808b19c9035e12780a681a30cdc6e48ef2819f116400040bf835a0002042cdc9216e098a040c00f10f1012e068825121761e940254079817a1b446bd86d90d7201ec13883690a3a10f40db862b019d013e0f68001010a36742ab8c0f05a201ec05e86d30102013c1a184ff031e01e41a886210212103427986f70b8604da03cc22f1b3a02142ab8c0f00f602f43698081009e0d0c27f818f003e157c22984f30aca2dc4583896f0b5e02fc22c8bef165d007e245801e809f122c6ce80850aae035c04280810aae02f43698d9d009e0d9c38d818f03ce01e478b404f8916367404282d10aae303c04080bd0da604640c78f1701362ecc3c981771c0a103402781748233367404282d10916155c229824f181e01ec27985cb0432084402781e913b6000c061cd1d006e030c079837901b3154410d40d785a2035c1038f4481af0b741e783d1010f035c1fc401f85a214e40f4801f1512035c028401f86a2007a042c0810aae02f436986610c9e36742af8085012e2ed2042c08509e605ea042c55f0102155c05e86d3010a114c2778b7e810b157c5d580850aae02f436980810cc2193c6ce84f30abe2ed404b817a810b1594042855f142102162af8557017a1b4c32780811b9e026c6e4818f00f609042b281190b5e021c24086d11b3a13e430983fd201200ac05f80010b86004c8668085165e0a745f780d9050e08bc08d8890810f02042ab80bd0da6193c368801d1ce2372404384f90265021e043856508a619da043c557017a1b4c00e8689006e177404340038916402c001413f88e60072099c5af0939034e077801c80ef08042b78c1c80c7028c72e401b8aba006a00fc3590855006e00d801f15ba114c57e803708b22ca42628133166a13741b48077003a124c06984031e0a186c33a8b3d0d5a0b9c09f806280ef114c57e803702662cd41b484dd098a122c1bc8077167a154413a88630ae2154c644861908de3442099c4c508b2116c099413f82b642343a341339652114c57e8b3d0266007471580f90c3104ce127840901c2030c116835905e6306a00fc01f022a3f8403b411580022ba200fc1a3024e05b4229845b06ee00dc32380c108b20a74585877d03b20fec386401b96722b9400d81e91fed006e00f801b0e66026c01d8b45022a1de40b8401f82da114c168801f090a2cfc583803706d2093c2de813315720fec216829f19e9007e2298b07181e2d1401d811504a202f40c781af0da61b6c34f86af02e2026c0be885108b22cbc09f801d08fe37cc7ed801e82fb1a9c246823282e3301405e416d981e093c0cd875681cb063c07241698ada045a0aec865014622ba0a1c5b9007609e486f814282b328d42ae8a32812f37246e7818f012d055e009801c80ff01fc476414980fe39420a3c07f21ed051603f8e08828701fc1b9413780fe094a099c07f129104ae03f833e823701fc0c4411180fe31da086c07f0a51042e03f843e820b01fc82f40fb80fe34ba07ac07f026d03b603f8dda81c301fc39740dd80fe390206bc07f16a1031e03f81cc818701fc75340b580fe1ac2056c07f1aa9029e03f85a08143002400584f0813f120400e408d81fa3972044c85f0ad225aa024c257006d008e30382d90141007601d801d016a008a00ec0a7003a116c011401d8046082402481fd004600743ac845d1df2115c5868ac90a6a153457683ef162a31541b486bb013614940d5849106862a845b784bf03790126024809f136200742b4886b01120232052c53f006d027e02489ac811b159c4c74049811a2c64046801d0092230c0448b2c811b070c3ae8022809307cc4604023814a0074460808b03c6340200ec01d0092117401180c28093) (ReplayFast.packedGroup 6 0x3c07c86190262004a007cb7d080a18da000c0010056020c003800300ee013404f800f0082010c034801d01f235d40948012801f0ac40074007805600ec0c380830006013408a800100a602b4301809d01de0102000c051000e158c041811500aa012c0018047009a018402f8079009e00ec0c380011b42039408940798106000c08a80070ac6012c4b780130076061c0008c5480c3020c00180550106045401d81870002410a028c0070ac6020c0258003009a010c02081570106045401d80530c0203bc0c340438c02018200fcd630cfa0292007c45500f2014c01a809f00f6021c00e813f000e03e4706844f1d06003c02186650c721574023804d00ee2df4027400f803e01040078a0300a202fc5bc404380f600d404f8087003a03e481b82e30bfa148408680950086006a06cc07b003a18242fc40a5817a029401b40ad813e02b2068c16f0629031e06d8737018e33dc64c846319e5030606c80c101a22f4a06cc0d917ad03a606f8c6481cf027c1e540e1831e0852066ccef17a6033467a401f801e028c00f40b98172029a06dc0db19f5037e5bd80cd18cd036e67e8463193503660638cfe81ab0f5418a40d38c2a1164029401d810e01ec00e4037872200da068c383006d033e1f88036819b0e0401b40c7870a00da062c38b006d030e1c7803681830e1c01b40bf87de00da05ec369006d02ee2a280368173118420c40b188c236ca00ec475003902be23b801c815311e400e409788f60072047c4ab0039022e236801c810f103c00e40838aba001a040c03b020a0d9203fc1471d3501ee253801c80030004062407980021cea03bc001173d01a60008b6c80bf00046a3405580022c2a028c00113a9013e0008a56809b000442a404b80022372023c001166501060008a14803f00044f8401380022732007c0010fdd001e000803b0022000c00f8a55001e004c509804115ce011c003812b015d011e000801f14aa004c509804115ce0b3401d801100061e8c04e8917015d010600080131426007c52a8603059a188402a40138026114c00080130b82007c52a860300760044001885315ce034c000802b003e295403f900e805700046da401380022d140008013003e295430185690ace236c09c8aba80270004009803b0022000c0578ae68027000400f8a550f46245c16b8db4801f000400188530026007401d80110056284c07e845516121164573860f00a63684343869d1b82251c007402b800200aa00fc0011712000401d8011003e011c179824f00963b5c07c800310a60104598815f009a2b9c30781230c6e35cc3458b52809b000400f804705e6093c0258ed701f2000c42980411662057c2298b09009a182c00e404d8002012c5a280410099011e000801f008e2cc4015c601168a159c0158aba808f0004001885300760044027860f02be011c03b88da808f000401d80110006214c0278b890c1e272c57390390ca618e460e804717ea08bc0cb80ae809f000401d8011139608fc001885300822cc40af804b08a62c245a2801b009a00742498567157602c401b809b1dd2036a026c0010076004400f82d10006214c598815f0f4600dc1f7828d0a1a130411782e30d5618d432781a3019a049c10c81e9097200b460d404b80023cea020c0010c02007c8078001005701846da401f8002006c00f8b310c0236d4013900e803f0004509803b0022000c429815f003e2b9c30780532056418c81290430c9e007407c8b090cda189425382c30609007e000801b0006214c50982ff0076004400f8791000200ec008800310a6284c00d801f05c600ac01ac001201d00ae05880c1023e03a40e380f30509007e000815f048219443bc900e803700045c4400f800237dc30a87291611000e0bc8001826a003c00180010c8e006a001c01b00020d5c7c580bd0da6193c01d85cb031e06a4001809b0315003e0078ce480371c7c007c00f09c6068c262400f803606840ca81a3000204d403d84530916172c00f89db0056093c020800f01f200d421780c28083000409a802b049e007c22c829d0036068c0c780bd0da6193c22980370076013c0328af504c609742d7809b0b12162c1218bb300f234cc59280d50b19003e020802b0036068c000800f026a065414e81a1031e02f4369864f0c6a012c04d8bb309490106015801f0002116400d81a3031e04d405e86d30d3e193c00784530076013c3e58841105a098c6eb809b003a2ecc6f98d328057007c0008459001e04d4229801b0346065414e81a1031e02f4369864f006e00ec027814b00822ecc01a844b01f238342c6802b0f9637243f4402b809e0d0401d80bd0da6193c0a586dd0ce618d4025802b1b9209744f98a070b12162c1218078805700ac027800f007624344af857e809700ac01d804f04c62df44864041800204d405e86d30c9e18d4007802b0076013c04d8d1d04c637ec48687cb11f2399c00e4035803606840ca8001003e276c09a8bb3015234ca00fc00108b204d414e801b0346063c05e86d30c9e003c015803b009e010401f86ff0e62098c65e8c088037000401a8001091604d4229804d06f202fc00d81bb00a2000c00f81c9009501460008135053a01ec01b85cb085e036200fc135017e0a7402685cb0aa2077a00dc135053a013405f85cb003615440eb401b800204d414e848b001e)) (q (ReplayFast.packedGroup 6 0x2b44664011804e00a457085690021009e11f856d00221d4c04d802680233e3c57088ab017e007c1fd80fb0021009e2b6823f1ac62acc34886730caa1cfc0c78565109e235c6958780804b00940258060804b00e40618027004a010a013c035009e14d401d805f07fe00f402c804d047e009c031403d87fe00ec26d80290aca358c0298f130d0d00e601e85650071030e007804e8063037438f40118022208a009c0310276032c1af80ab0101001e00380128003050c00040c1829e000205dc151000102de0b18000815f001c15040ab81560002056c65d000102a60808000814b0534000409d800e058204cc6fd0001025613c8000811b001c72b4089800e1352042c0070281020e2eb800080f33e1400040779de20002039cd5b000101be3b6800080db17fc00040698b7a0002032c5b90001018e0038a4a80c3001c0ac405f800e18ca02dc00702e501660038a4c80af001c11d4055800e0bf2029c00712250136003890c8087001c528403d800e260201cc007130900de003820a805f0abc0004025800e0cc200fc001000e11740128cb3029a007c0b9402580ea2f4a00fc00117a6013c2ea80f500da30c2008c007000218cc0288f8f02be004421a8025022e159477c82af0a9a007a012c7590001007e13c837d1962135472b814d143a2f3c00cc06d1859004600080110eb2000422b8abe8023012c83f400780020aac003400d8aca26ea005c0ff03a9001e0008723000235942a7800108ae00dc01e8007001a002c00c400d802200ec01a80a302d20572005c035000e002c01d800d0d8e144a00cc00104f2002c0088037007a00d405b803b00320214329868f18ce0df406f90348033000422b8037007a001c00c818f001a007a00cc011007600d4051815d0322045a006c00104f2117401a800d001600ec88d80f104b603341fd865f03ba084c6f1804300120064065401f8002117413c800d18d22dec07483fb078601b45ae400d800235942a7800d0192007c0128035007a001c01c4025800200f400880371aca14d401a80b701461e6c01285890b1608f412084f508421b8c039868d0ae206d401786b90a32283a012c001002200dc051803d006a02dc6b28ab304be00a432686531b821a3c5ff8da1013e153c00085b90022181c50580d915f9007e0008011006e00f401a8a97014602dc4f1904308ae2a72003c00d000e0324012400780a600f401b8035016e004400f803f008a016402d805d0eee1dac3a780e7000e0904070401f8002007c00085b905ae2f1c1718055007a004401a80b7013213d4026842480ab013401e8037006a02dc00889ef152e0234056404d80020b5c01e8011006e003401a80b70b72002c01d90b70146115c3bb8ac3152e02645e380ad133e0b8c07e84931989009600082d7007a00dc0068035016e16e400580110076009485b80a30eee2f1c171804d034e0002012c00100a60b5c01b8035016e35942dc800b0c0e0154482832105e200946598e8919360474618803f1cfe051411a81650199015602980f118d100f60008011006e003401a85b90c0e1c9c05f8055195a056c01e84c1015a1aac344856508a2045a02ac0010b721c9c38f4053800211741fd8dd50782077404c80010b720b5c5e38035016e117408383f8809b0004008815b007a130405686ab0cc217b201bc02300162daa011cf3d00010036000845d0016008c00688448047003401140278b6a15cc26e80bd0d69008e000845d0b72002c3938b5e801b0004006845d006a02dc50180111f1e16e430380ef003f02b401e400d800211740058d65001a153c3cf400d800200d422e800c801705ac00540158a9e0002005c00105b2181c193800b039e013a005c00105b2181c1938239000200d4391800b0a9e43d410e879d0029002e00f805107f6002c01a835f004e12dc0628022804f2e840378b6880473c1c5e9400b8002015c769800b0e4601441fd804908ae0dda00fc94300010046008804b0076007c4968567129d007e000803b08ba019400882170e4600d40118027126e24ac00f8932804f000401d845d00ca03240118723006a159c4a289711ac602f4346867f025e00da011c0010eb2004401d803502a61f9a008c03b00221574000803b004e00440118c14804f0004391800100a6013401d860700aa009c4b54055800200d4025845d055a02dc01d806500a602b402a804d017e017c3e680b3100a23ea02fc0010096117401d8065015a181c02f80271295017e05f84930b6602f4354843880ab0004029804d009600ec01a87c5127224fc11389451baa019404f80bf055a34f405b908080a7000402685b90e4e00ec044405188ba0002026c56500020ab4027854d000200ec156845d00ca00d44a280290096253c1ff841f0d1a19fc0268971017a033c01b404f9aca0002026c001007614d40b380bb0e2e25c2025c4570001011e37a8000808743cc18e40419a723a84024401d81822f3c060801d19f100d622d80008057027c054401d818633d200dcaf50aca2bda009c14101a21b3c18a400f8a9a000600d802b0002114c00780350346092a007c4590001001e16b873d00d5000e04f80ae800300d40d28083000e000c026811500ee0004200800f008203f4831889b00c601a424882e301a5003e0418115000200ac003800300ee013c0268043008e) (ReplayFast.packedGroup 4 0x36025804f00de0af4061804900a201b400380690cf6377a005c3d700ed002601d8049003a1dc42838033204e3a140d94007809e003c003806d00ca0554004804b01c6024c0488d71014d002600481a3175e005416a4009809e005438f4007804600d40048051000e030c025800b003e197c33d80d50031002e006801a801301b403280c300a2004400f865f0cf602740288011003e0fec04f867b018601b4032803b01560374057805701ee052406585130012002a008c0c30026014400380110035004e03680650076021c03d807300ee113c7418b47021601fc04b82550249004600380510096003606480bf00760d8c4d48ac315fa2a7411f856d005222e455980ad1065001e0618435012a003405e806d00ca0094028803b006a001c00883fb0cbe19ec07b801303ba011c0c28055004e035404f8030804f030c00880510cf6006670880768023030c21a8095000e00d4032803b01ee004c0244007806a030c21a809500a2001c1fd81b0800f10d401a80070186025400680bd179e029402880ab0112023450e8018800f0294061809500da01940288085000e34ec0478049204e020407f8005006604f40ea400d804a030c0288027009602cc008800d1389009e01d8428802300d40368011164a2b6459a8c55014602fc423801f07f6))) (q (q (ReplayFast.packedGroup 3 0x3b405a80a10171000e03c800b000200d41af800300ee0f5c027808300ce31f403c80c6801b001c1388c7f19421b24647400b800200d409d835f00da001c05d800d01060bcc005810e801b0034003809901510036000803506be04ec008808b0019004605d80b10156419a006c00d018600d40008335204e13c2007c00f00ea2ef2007c07500e22da2006c03500020d7c09d806d000e01a406b9061001703ec38f40058002001400b8023006a0d92000c051000200fc022805d03ba0fe400f83ad0eca02fc3b540018096013c0368007001a0bcc0058095016e0dbc000400b8186001c024800d0096014414a80410015) (ReplayFast.packedGroup 2 0x1cc22380d0800701b40038069001205540018005018201aa004c0050006001c14a8007000601bc63882848007001c04c803500a2000c25783d5003e0004221808305e6019c005813b204e0d7c03680691276004413d8dd3004201f4006805b01f6002401b81d48023000c04784af000200d409d800700d2)) (q (ReplayFast.packedGroup 1 0x40048035000e01a400181d504fe03b401680eb001e1bb2002c06d000e01a400481550016000401a813b204e0d7c0028051022231cc2cf827d0056) (ReplayFast.packedGroup 0 0xbc0278015000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26324 : (runProg 6 (evenMask 217) (s26324,get4 s26324 0) p26324).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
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
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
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
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  intro h8 h28 h30 h46 h54 h64 h68 h76 h84 h100 h108 h117 h120 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u5 := (R u8 (R u7 Z302 7) 8)
  have u3 := (R u8 (R u7 Z303 7) 8)
  have u15 := (R u8 (R u7 Z304 7) 8)
  have u23 := (R u8 (R u7 Z305 7) 8)
  have u39 := (R u8 (R u7 Z306 7) 8)
  have u72 := (R u8 Z334 8)
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u44 := (R u108 Z2242 108)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s26324 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z4989,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R u54 Z1092 54),(R Z5568 u117 117),(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨(R u57 Z2089 57),Z6894,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u127 (R u126 Z3293 126) 127)⟩,⟨⟨(R u1 Z389 1),Z5239,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1384,(R (R Z5695 u100 100) u120 120),Z1384,Z1384⟩,⟨(R u126 Z2382 126),Z7194,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3663⟩,⟨⟨(R (R Z621 u5 5) u15 15),Z5338,(R (R Z621 u5 5) u15 15),(R (R Z621 u5 5) u15 15)⟩,⟨Z1614,(R Z5807 u117 117),Z1614,Z1614⟩,⟨Z2589,(R Z7762 u28 28),Z2589,Z2589⟩,Z4104⟩,⟨⟨(R u65 Z843 65),Z5437,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1822,(R Z6742 u68 68),Z1822,Z1822⟩,(R u54 Z2894 54),(R Z4612 u120 120)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5015,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u71 Z1165 71),(R Z5605 u120 120),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z6945,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,Z3413⟩,⟨⟨Z457,(R Z5265 u120 120),Z457,Z457⟩,⟨(R u84 Z1431 84),Z5726,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u127 Z2435 127),(R Z7424 u28 28),(R u127 Z2435 127),(R u127 Z2435 127)⟩,Z3737⟩,⟨⟨Z663,(R Z5357 u100 100),Z663,Z663⟩,⟨Z1655,(R Z5833 u117 117),Z1655,Z1655⟩,Z2645,(R Z4240 u117 117)⟩,⟨⟨(R u84 Z902 84),Z5471,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1902,(R (R Z6783 u28 28) u68 68),Z1902,Z1902⟩,(R (R u121 Z2964 121) u125 125),(R (R Z4712 u117 117) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z5036,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u57 Z1242 57),Z5633,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u108 Z2219 108),(R Z7058 u28 28),(R u108 Z2219 108),(R u108 Z2219 108)⟩,Z3493⟩,⟨⟨(R u76 Z482 76),(R Z5288 u117 117),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z1490,(R Z5757 u117 117),Z1490,Z1490⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z7481,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,Z3830⟩,⟨⟨Z701,Z5377,Z701,Z701⟩,⟨Z1706,(R Z5864 u117 117),Z1706,Z1706⟩,Z2674,Z4340⟩,⟨⟨Z958,Z5497,Z958,Z958⟩,⟨Z1961,(R Z6831 u68 68),Z1961,Z1961⟩,(R u127 (R u121 Z3056 121) 127),Z4939⟩⟩,⟨⟨⟨(R u71 Z328 71),Z5203,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5665 u100 100),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2295,Z7120,Z2295,Z2295⟩,Z3591⟩,⟨⟨Z538,Z5317,Z538,Z538⟩,⟨Z1547,(R Z5780 u120 120),Z1547,Z1547⟩,⟨(R u57 Z2524 57),(R Z7690 u28 28),(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3868⟩,⟨⟨(R u8 Z778 8),(R Z5399 u117 117),(R u8 Z778 8),(R u8 Z778 8)⟩,⟨(R Z1760 u100 100),(R Z6715 u68 68),(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R u62 (R u54 Z2780 54) 62),(R (R Z4502 u100 100) u120 120)⟩,⟨⟨Z1023,(R Z5538 u117 117),Z1023,Z1023⟩,⟨(R u71 Z2022 71),(R Z6854 u68 68),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u126 Z3203 126),Z4966⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4997 u100 100),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1110,(R Z5573 u117 117),Z1110,Z1110⟩,⟨(R u121 Z2115 121),(R Z6922 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u126 Z3306 126)⟩,⟨⟨(R u65 Z418 65),Z5245,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1390,(R Z5700 u100 100),Z1390,Z1390⟩,⟨(R u126 Z2390 126),(R Z7252 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3708⟩,⟨⟨Z635,Z5344,Z635,Z635⟩,⟨Z1633,(R Z5812 u117 117),Z1633,Z1633⟩,⟨(R Z2607 u118 118),Z7798,(R Z2607 u118 118),(R Z2607 u118 118)⟩,Z4114⟩,⟨⟨(R u65 Z854 65),(R Z5449 u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1830,(R Z6748 u68 68),Z1830,Z1830⟩,(R u57 Z2946 57),Z4630⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5019,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u71 Z1172 71),(R Z5613 u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u108 Z2164 108),(R Z6992 u28 28),(R u108 Z2164 108),(R u108 Z2164 108)⟩,Z3425⟩,⟨⟨(R Z464 u12 12),Z5271,(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R u84 (R u76 Z1437 76) 84),Z5732,(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨Z2440,Z7439,Z2440,Z2440⟩,Z3758⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5361 u100 100),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u1 Z1663 1),(R Z5840 u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2656,Z4256⟩,⟨⟨(R u84 Z906 84),(R Z5478 u120 120),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R Z1923 u117 117),(R Z6787 u68 68),(R Z1923 u117 117),(R Z1923 u117 117)⟩,(R u126 (R u121 Z2998 121) 126),(R Z4925 u100 100)⟩⟩,⟨⟨⟨Z267,(R Z5043 u117 117),Z267,Z267⟩,⟨(R u121 Z1268 121),Z5638,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u108 Z2223 108),Z7069,(R u108 Z2223 108),(R u108 Z2223 108)⟩,Z3505⟩,⟨⟨Z486,(R Z5294 u117 117),Z486,Z486⟩,⟨(R Z1498 u125 125),Z5762,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2489,(R Z7568 u28 28),Z2489,Z2489⟩,Z3839⟩,⟨⟨(R u71 Z733 71),Z5383,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1724,(R Z5970 u68 68),Z1724,Z1724⟩,Z2683,Z4384⟩,⟨⟨(R u84 Z1003 84),(R (R Z5503 u117 117) u120 120),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R Z1973 u118 118),(R Z6837 u68 68),(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R u121 Z3060 121),Z4945⟩⟩,⟨⟨⟨(R u71 Z332 71),Z5211,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1337,(R (R Z5669 u100 100) u120 120),Z1337,Z1337⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z7132 u28 28),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3613⟩,⟨⟨(R u108 (R u76 Z576 76) 108),Z5321,(R u108 (R u76 Z576 76) 108),(R u108 (R u76 Z576 76) 108)⟩,⟨(R u127 Z1583 127),(R Z5786 u120 120),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R u121 Z2541 121),(R Z7736 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z4064⟩,⟨⟨Z794,(R Z5404 u117 117),Z794,Z794⟩,⟨Z1773,(R (R Z6721 u28 28) u68 68),Z1773,Z1773⟩,(R u62 (R u54 Z2787 54) 62),(R Z4540 u117 117)⟩,⟨⟨Z1054,Z5545,Z1054,Z1054⟩,⟨Z2041,(R Z6864 u68 68),Z2041,Z2041⟩,(R u126 (R (R Z3210 u118 118) u125 125) 126),Z4973⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5002,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1124 u118 118),(R (R Z5581 u117 117) u120 120),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u121 Z2123 121),Z6931,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3323⟩,⟨⟨(R u65 Z427 65),(R (R Z5254 u100 100) u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1421,Z5710,Z1421,Z1421⟩,⟨Z2401,Z7298,Z2401,Z2401⟩,Z3715⟩,⟨⟨Z647,(R Z5348 u117 117),Z647,Z647⟩,⟨Z1640,(R Z5820 u120 120),Z1640,Z1640⟩,⟨(R Z2612 u118 118),Z7821,(R Z2612 u118 118),(R Z2612 u118 118)⟩,Z4204⟩,⟨⟨Z882,Z5458,Z882,Z882⟩,⟨(R Z1839 u44 44),(R Z6758 u68 68),(R Z1839 u44 44),(R Z1839 u44 44)⟩,(R u121 Z2952 121),(R Z4658 u117 117)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5025 u117 117),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1197,Z5619,Z1197,Z1197⟩,⟨Z2180,(R Z6996 u28 28),Z2180,Z2180⟩,Z3446⟩,⟨⟨Z472,Z5275,Z472,Z472⟩,⟨Z1447,(R Z5739 u117 117),Z1447,Z1447⟩,⟨(R u127 Z2446 127),(R Z7446 u28 28),(R u127 Z2446 127),(R u127 Z2446 127)⟩,Z3763⟩,⟨⟨Z684,Z5367,Z684,Z684⟩,⟨(R u65 Z1692 65),(R Z5848 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2664,Z4292⟩,⟨⟨Z910,(R Z5485 u120 120),Z910,Z910⟩,⟨Z1931,(R (R Z6796 u28 28) u68 68),Z1931,Z1931⟩,(R u57 Z3022 57),Z4929⟩⟩,⟨⟨⟨Z293,(R (R Z5051 u117 117) u120 120),Z293,Z293⟩,⟨(R u121 Z1276 121),(R Z5644 u120 120),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 Z2271 108),Z7075,(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3566⟩,⟨⟨(R (R (R Z515 u3 3) u12 12) u15 15),(R Z5300 u120 120),(R (R (R Z515 u3 3) u12 12) u15 15),(R (R (R Z515 u3 3) u12 12) u15 15)⟩,⟨(R u126 Z1535 126),Z5766,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u108 Z2498 108),(R Z7591 u28 28),(R u108 Z2498 108),(R u108 Z2498 108)⟩,Z3858⟩,⟨⟨(R u71 Z745 71),Z5388,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1743,(R Z6002 u68 68),Z1743,Z1743⟩,(R (R Z2713 u100 100) u120 120),Z4416⟩,⟨⟨(R u84 Z1011 84),Z5513,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R u71 Z2007 71),(R (R Z6842 u28 28) u68 68),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z4949 u120 120)⟩⟩,⟨⟨⟨(R u8 (R u7 Z337 7) 8),(R Z5219 u120 120),(R u8 (R u7 Z337 7) 8),(R u8 (R u7 Z337 7) 8)⟩,⟨Z1341,(R (R Z5683 u100 100) u117 117),Z1341,Z1341⟩,⟨Z2339,Z7153,Z2339,Z2339⟩,Z3618⟩,⟨⟨(R u108 (R u76 Z585 76) 108),Z5327,(R u108 (R u76 Z585 76) 108),(R u108 (R u76 Z585 76) 108)⟩,⟨(R u127 Z1589 127),(R Z5793 u120 120),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R Z2556 u117 117),(R Z7746 u28 28),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z4078⟩,⟨⟨(R u76 Z803 76),(R Z5409 u120 120),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1805,(R Z6731 u68 68),Z1805,Z1805⟩,Z2825,Z4562⟩,⟨⟨(R Z1075 u117 117),Z5549,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u8 Z2048 8),(R Z6876 u68 68),(R u8 Z2048 8),(R u8 Z2048 8)⟩,(R u127 Z3256 127),(R Z4979 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5010,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1128 u118 118),(R Z5591 u100 100),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2131,Z6937,Z2131,Z2131⟩,Z3339⟩,⟨⟨Z436,Z5260,Z436,Z436⟩,⟨(R u76 Z1426 76),Z5715,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2429,(R Z7355 u28 28),Z2429,Z2429⟩,Z3722⟩,⟨⟨Z652,(R Z5353 u100 100),Z652,Z652⟩,⟨Z1650,(R Z5825 u120 120),Z1650,Z1650⟩,Z2635,Z4224⟩,⟨⟨(R u84 Z894 84),Z5466,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R (R Z1893 u5 5) u39 39),(R (R Z6769 u28 28) u68 68),(R (R Z1893 u5 5) u39 39),(R (R Z1893 u5 5) u39 39)⟩,(R u121 Z2957 121),(R Z4682 u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5030,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1219 84),Z5626,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R Z2210 u44 44),Z7020,(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3456⟩,⟨⟨(R u76 Z478 76),(R Z5282 u120 120),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5747 u117 117) u120 120),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z7461,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3784⟩,⟨⟨Z693,Z5373,Z693,Z693⟩,⟨(R u65 Z1700 65),(R (R Z5857 u117 117) u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2668,(R Z4304 u120 120)⟩,⟨⟨(R (R (R Z940 u3 3) u20 20) u23 23),Z5492,(R (R (R Z940 u3 3) u20 20) u23 23),(R (R (R Z940 u3 3) u20 20) u23 23)⟩,⟨Z1952,(R Z6813 u68 68),Z1952,Z1952⟩,(R u127 (R u121 Z3045 121) 127),(R Z4934 u120 120)⟩⟩,⟨⟨⟨(R u71 Z324 71),(R Z5196 u100 100),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1282,(R (R Z5659 u100 100) u117 117),Z1282,Z1282⟩,⟨(R u108 (R u76 Z2281 76) 108),Z7084,(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,Z3574⟩,⟨⟨(R u76 Z525 76),(R (R Z5307 u117 117) u120 120),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u126 Z1542 126),Z5774,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2507,(R Z7646 u28 28),Z2507,Z2507⟩,Z3862⟩,⟨⟨(R u71 Z751 71),(R Z5393 u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1756,(R Z6550 u28 28),Z1756,Z1756⟩,(R u54 Z2729 54),(R Z4490 u100 100)⟩,⟨⟨(R u84 (R Z1019 u68 68) 84),(R (R Z5529 u100 100) u120 120),(R u84 (R Z1019 u68 68) 84),(R u84 (R Z1019 u68 68) 84)⟩,⟨(R u71 Z2016 71),(R (R Z6847 u28 28) u68 68),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u108 Z3117 108),Z4960⟩⟩,⟨⟨⟨(R u8 (R u7 Z341 7) 8),Z5229,(R u8 (R u7 Z341 7) 8),(R u8 (R u7 Z341 7) 8)⟩,⟨(R Z1364 u28 28),(R (R Z5690 u100 100) u120 120),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2346 u125 125),Z7165,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3647⟩,⟨⟨Z599,Z5334,Z599,Z599⟩,⟨(R u127 Z1597 127),Z5802,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u54 Z2567 54),(R Z7752 u28 28),(R u54 Z2567 54),(R u54 Z2567 54)⟩,Z4088⟩,⟨⟨(R u1 Z817 1),Z5425,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1816 u100 100),(R Z6737 u68 68),(R Z1816 u100 100),(R Z1816 u100 100)⟩,(R (R Z2874 u117 117) u120 120),Z4590⟩,⟨⟨(R u54 Z1080 54),Z5557,(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨(R (R (R Z2081 u72 72) u100 100) u120 120),Z6888,(R (R (R Z2081 u72 72) u100 100) u120 120),(R (R (R Z2081 u72 72) u100 100) u120 120)⟩,(R u127 (R Z3260 u125 125) 127),Z4985⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4992 u100 100),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u54 Z1095 54),(R Z5569 u120 120),(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨(R u57 Z2095 57),Z6899,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u127 (R u126 Z3294 126) 127)⟩,⟨⟨(R u1 Z392 1),Z5241,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1386,(R Z5696 u100 100),Z1386,Z1386⟩,⟨(R u126 Z2384 126),Z7197,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3665⟩,⟨⟨Z629,(R Z5340 u100 100),Z629,Z629⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5808 u120 120),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2590,Z7769,Z2590,Z2590⟩,(R Z4108 u117 117)⟩,⟨⟨(R u65 Z845 65),(R Z5439 u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1824,(R Z6743 u68 68),Z1824,Z1824⟩,(R Z2903 u64 64),Z4614⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5016,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u71 Z1167 71),Z5609,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2160 u44 44) u58 58),(R Z6961 u28 28),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,Z3417⟩,⟨⟨Z459,Z5268,Z459,Z459⟩,⟨(R u76 Z1432 76),(R Z5728 u117 117),(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R u127 Z2437 127),(R Z7434 u28 28),(R u127 Z2437 127),(R u127 Z2437 127)⟩,Z3739⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5358 u100 100),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1656,(R Z5835 u120 120),Z1656,Z1656⟩,Z2646,(R Z4242 u120 120)⟩,⟨⟨(R u84 Z903 84),Z5475,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1908,(R Z6784 u68 68),Z1908,Z1908⟩,(R u126 (R u121 Z2992 121) 126),(R Z4716 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z5037,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u57 Z1244 57),(R Z5634 u117 117),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u108 Z2220 108),Z7059,(R u108 Z2220 108),(R u108 Z2220 108)⟩,Z3495⟩,⟨⟨Z483,(R Z5289 u120 120),Z483,Z483⟩,⟨(R Z1495 u125 125),(R Z5758 u120 120),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u108 Z2485 108),(R Z7526 u28 28),(R u108 Z2485 108),(R u108 Z2485 108)⟩,Z3831⟩,⟨⟨Z702,(R Z5378 u117 117),Z702,Z702⟩,⟨Z1712,(R Z5866 u120 120),Z1712,Z1712⟩,Z2677,Z4342⟩,⟨⟨Z969,(R Z5499 u117 117),Z969,Z969⟩,⟨Z1963,(R Z6832 u68 68),Z1963,Z1963⟩,(R u127 (R u121 Z3057 121) 127),(R Z4940 u100 100)⟩⟩,⟨⟨⟨(R u71 Z329 71),(R Z5204 u117 117),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5666 u100 100),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2310,Z7123,Z2310,Z2310⟩,Z3593⟩,⟨⟨Z545,Z5318,Z545,Z545⟩,⟨Z1553,Z5781,Z1553,Z1553⟩,⟨(R u57 Z2525 57),(R Z7692 u28 28),(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3875⟩,⟨⟨(R u76 Z785 76),(R Z5400 u120 120),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R Z1761 u100 100),(R Z6716 u68 68),(R Z1761 u100 100),(R Z1761 u100 100)⟩,(R u62 (R u54 Z2781 54) 62),(R (R Z4504 u100 100) u120 120)⟩,⟨⟨Z1032,(R Z5539 u120 120),Z1032,Z1032⟩,⟨(R u71 Z2023 71),(R Z6856 u68 68),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u126 Z3205 126),Z4968⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4998 u100 100) u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1114,(R Z5574 u120 120),Z1114,Z1114⟩,⟨(R u121 Z2117 121),Z6923,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3317⟩,⟨⟨(R u65 Z421 65),(R Z5247 u100 100),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1391,(R (R (R Z5702 u100 100) u117 117) u120 120),Z1391,Z1391⟩,⟨(R u126 Z2391 126),(R Z7255 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3710⟩,⟨⟨Z641,Z5345,Z641,Z641⟩,⟨Z1635,(R Z5814 u120 120),Z1635,Z1635⟩,⟨(R Z2608 u118 118),Z7801,(R Z2608 u118 118),(R Z2608 u118 118)⟩,Z4116⟩,⟨⟨(R u65 Z856 65),(R (R Z5450 u100 100) u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1831,(R Z6749 u68 68),Z1831,Z1831⟩,(R u57 Z2947 57),(R Z4640 u120 120)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5021,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u71 Z1174 71),(R Z5614 u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u108 Z2166 108),(R Z6993 u28 28),(R u108 Z2166 108),(R u108 Z2166 108)⟩,Z3427⟩,⟨⟨(R u76 Z467 76),Z5272,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u84 Z1438 84),(R Z5734 u117 117),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u127 Z2441 127),Z7442,(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3759⟩,⟨⟨Z680,Z5363,Z680,Z680⟩,⟨(R u1 Z1669 1),Z5841,(R u1 Z1669 1),(R u1 Z1669 1)⟩,Z2661,Z4260⟩,⟨⟨Z907,Z5479,Z907,Z907⟩,⟨Z1924,(R Z6788 u68 68),Z1924,Z1924⟩,Z3018,Z4926⟩⟩,⟨⟨⟨Z290,(R Z5044 u120 120),Z290,Z290⟩,⟨(R u121 Z1270 121),(R Z5639 u117 117),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u108 Z2225 108),(R Z7072 u28 28),(R u108 Z2225 108),(R u108 Z2225 108)⟩,Z3521⟩,⟨⟨Z491,(R Z5295 u120 120),Z491,Z491⟩,⟨(R Z1499 u125 125),Z5763,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u108 Z2491 108),(R Z7578 u28 28),(R u108 Z2491 108),(R u108 Z2491 108)⟩,Z3840⟩,⟨⟨(R u71 Z739 71),Z5384,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1726,(R Z5986 u68 68),Z1726,Z1726⟩,(R u84 Z2696 84),Z4392⟩,⟨⟨(R u84 Z1005 84),(R Z5504 u117 117),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R Z1974 u118 118),(R (R Z6839 u28 28) u68 68),(R Z1974 u118 118),(R Z1974 u118 118)⟩,Z3071,Z4946⟩⟩,⟨⟨⟨(R (R u71 Z333 71) u72 72),Z5214,(R (R u71 Z333 71) u72 72),(R (R u71 Z333 71) u72 72)⟩,⟨Z1338,(R Z5670 u100 100),Z1338,Z1338⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z7135 u28 28),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3614⟩,⟨⟨(R u108 (R u76 Z579 76) 108),Z5322,(R u108 (R u76 Z579 76) 108),(R u108 (R u76 Z579 76) 108)⟩,⟨Z1585,Z5789,Z1585,Z1585⟩,⟨(R u121 Z2542 121),(R Z7741 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z4068⟩,⟨⟨(R u76 Z796 76),(R Z5405 u120 120),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R (R Z1787 u3 3) u39 39),(R Z6724 u68 68),(R (R Z1787 u3 3) u39 39),(R (R Z1787 u3 3) u39 39)⟩,(R u62 (R u54 Z2789 54) 62),(R Z4544 u120 120)⟩,⟨⟨Z1070,Z5546,Z1070,Z1070⟩,⟨Z2042,(R Z6867 u68 68),Z2042,Z2042⟩,(R u127 Z3243 127),(R Z4975 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5007,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1125 u118 118),(R Z5582 u117 117),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u121 Z2125 121),Z6933,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3325⟩,⟨⟨(R u65 Z428 65),(R (R Z5255 u100 100) u120 120),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u84 Z1422 84),Z5711,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2402,Z7299,Z2402,Z2402⟩,Z3716⟩,⟨⟨Z649,(R Z5349 u120 120),Z649,Z649⟩,⟨Z1642,Z5821,Z1642,Z1642⟩,⟨Z2623,Z7825,Z2623,Z2623⟩,Z4212⟩,⟨⟨(R Z887 u20 20),(R Z5460 u117 117),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1842 u44 44),(R Z6759 u68 68),(R Z1842 u44 44),(R Z1842 u44 44)⟩,(R u121 Z2953 121),(R Z4662 u120 120)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5026 u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1209 84),(R Z5621 u117 117),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2187,(R Z6998 u28 28),Z2187,Z2187⟩,Z3451⟩,⟨⟨Z473,Z5277,Z473,Z473⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5740 u120 120),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2449,(R Z7448 u28 28),Z2449,Z2449⟩,Z3764⟩,⟨⟨Z686,Z5368,Z686,Z686⟩,⟨(R u65 Z1694 65),(R Z5850 u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2665,(R Z4298 u117 117)⟩,⟨⟨Z915,Z5488,Z915,Z915⟩,⟨(R u54 Z1934 54),(R Z6801 u68 68),(R u54 Z1934 54),(R u54 Z1934 54)⟩,(R u57 Z3032 57),Z4931⟩⟩,⟨⟨⟨(R Z294 u72 72),(R Z5052 u117 117),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u121 Z1277 121),(R (R Z5647 u117 117) u120 120),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 (R u76 Z2272 76) 108),Z7077,(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,Z3569⟩,⟨⟨(R (R Z517 u3 3) u12 12),Z5301,(R (R Z517 u3 3) u12 12),(R (R Z517 u3 3) u12 12)⟩,⟨(R u126 Z1536 126),(R Z5770 u117 117),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u108 Z2499 108),(R Z7592 u28 28),(R u108 Z2499 108),(R u108 Z2499 108)⟩,Z3859⟩,⟨⟨(R u71 Z746 71),Z5390,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1744,(R Z6022 u68 68),Z1744,Z1744⟩,(R u54 Z2722 54),Z4440⟩,⟨⟨(R u84 Z1014 84),Z5514,(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R u71 Z2010 71),(R (R Z6843 u28 28) u68 68),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z4950⟩⟩,⟨⟨⟨(R u8 (R u7 Z338 7) 8),Z5224,(R u8 (R u7 Z338 7) 8),(R u8 (R u7 Z338 7) 8)⟩,⟨Z1355,(R (R Z5684 u100 100) u120 120),Z1355,Z1355⟩,⟨(R Z2342 u125 125),Z7155,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3619⟩,⟨⟨(R u108 (R u76 Z588 76) 108),Z5330,(R u108 (R u76 Z588 76) 108),(R u108 (R u76 Z588 76) 108)⟩,⟨(R u127 Z1592 127),Z5794,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨Z2560,(R Z7748 u28 28),Z2560,Z2560⟩,Z4082⟩,⟨⟨(R Z808 u72 72),(R (R Z5412 u117 117) u120 120),(R Z808 u72 72),(R Z808 u72 72)⟩,⟨(R Z1813 u100 100),(R Z6732 u68 68),(R Z1813 u100 100),(R Z1813 u100 100)⟩,Z2826,Z4564⟩,⟨⟨Z1076,Z5553,Z1076,Z1076⟩,⟨Z2058,(R Z6881 u68 68),Z2058,Z2058⟩,(R u127 Z3257 127),Z4981⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5012,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u71 Z1158 71),(R (R Z5595 u100 100) u120 120),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2136,Z6938,Z2136,Z2136⟩,Z3341⟩,⟨⟨Z440,Z5261,Z440,Z440⟩,⟨Z1427,(R Z5721 u117 117),Z1427,Z1427⟩,⟨(R u127 Z2430 127),(R Z7357 u28 28),(R u127 Z2430 127),(R u127 Z2430 127)⟩,Z3724⟩,⟨⟨Z653,(R Z5354 u100 100),Z653,Z653⟩,⟨Z1652,Z5826,Z1652,Z1652⟩,Z2636,Z4228⟩,⟨⟨Z897,Z5467,Z897,Z897⟩,⟨(R (R Z1894 u5 5) u39 39),(R Z6779 u68 68),(R (R Z1894 u5 5) u39 39),(R (R Z1894 u5 5) u39 39)⟩,(R u121 Z2961 121),(R Z4684 u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5032 u117 117),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1232 u72 72) u120 120),(R Z5628 u117 117),(R (R Z1232 u72 72) u120 120),(R (R Z1232 u72 72) u120 120)⟩,⟨(R Z2212 u44 44),Z7036,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3458⟩,⟨⟨(R u76 Z479 76),Z5283,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1476,(R Z5748 u117 117),Z1476,Z1476⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z7466,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3789⟩,⟨⟨Z695,Z5374,Z695,Z695⟩,⟨(R u65 Z1701 65),(R Z5858 u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2669,Z4316⟩,⟨⟨(R u84 Z945 84),Z5494,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1954,(R Z6824 u68 68),Z1954,Z1954⟩,(R u121 Z3046 121),Z4935⟩⟩,⟨⟨⟨(R u71 Z325 71),Z5197,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1288,(R (R Z5660 u100 100) u120 120),Z1288,Z1288⟩,⟨(R u108 (R u76 Z2284 76) 108),(R Z7097 u28 28),(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,Z3575⟩,⟨⟨(R u76 Z526 76),(R Z5308 u117 117),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R u126 Z1544 126),(R Z5775 u117 117),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u57 Z2509 57),(R Z7649 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3863⟩,⟨⟨Z758,(R Z5394 u120 120),Z758,Z758⟩,⟨Z1757,(R Z6562 u28 28),Z1757,Z1757⟩,Z2735,(R Z4494 u100 100)⟩,⟨⟨(R u84 (R Z1020 u68 68) 84),(R Z5530 u100 100),(R u84 (R Z1020 u68 68) 84),(R u84 (R Z1020 u68 68) 84)⟩,⟨(R u71 Z2018 71),(R Z6848 u68 68),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3119,Z4961⟩⟩,⟨⟨⟨(R u8 (R u7 Z342 7) 8),(R Z5231 u117 117),(R u8 (R u7 Z342 7) 8),(R u8 (R u7 Z342 7) 8)⟩,⟨Z1378,(R Z5691 u100 100),Z1378,Z1378⟩,⟨(R Z2347 u125 125),Z7170,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3651⟩,⟨⟨Z605,Z5335,Z605,Z605⟩,⟨(R u127 Z1598 127),(R Z5803 u117 117),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R u54 Z2572 54),(R Z7754 u28 28),(R u54 Z2572 54),(R u54 Z2572 54)⟩,Z4092⟩,⟨⟨(R u1 Z821 1),(R Z5427 u117 117),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1817,(R (R Z6738 u28 28) u68 68),Z1817,Z1817⟩,(R u54 Z2882 54),Z4594⟩,⟨⟨Z1082,Z5560,Z1082,Z1082⟩,⟨(R (R (R Z2082 u72 72) u100 100) u120 120),Z6890,(R (R (R Z2082 u72 72) u100 100) u120 120),(R (R (R Z2082 u72 72) u100 100) u120 120)⟩,(R u127 (R Z3261 u125 125) 127),Z4986⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z4995 u100 100),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1104,Z5570,Z1104,Z1104⟩,⟨(R u57 Z2100 57),Z6902,(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R u126 Z3302 126)⟩,⟨⟨(R u1 Z398 1),(R Z5243 u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1388,(R (R Z5698 u100 100) u117 117),Z1388,Z1388⟩,⟨(R u126 Z2386 126),(R Z7217 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3666⟩,⟨⟨Z631,Z5342,Z631,Z631⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5809,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2596,Z7774,Z2596,Z2596⟩,(R Z4110 u120 120)⟩,⟨⟨(R u65 Z847 65),(R Z5440 u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1825,(R Z6745 u68 68),Z1825,Z1825⟩,(R u57 Z2940 57),Z4622⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5017 u117 117),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u71 Z1169 71),Z5610,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6969,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3418⟩,⟨⟨Z460,Z5269,Z460,Z460⟩,⟨(R u84 (R u76 Z1434 76) 84),(R Z5729 u120 120),(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨Z2438,Z7436,Z2438,Z2438⟩,Z3754⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z5359 u100 100) u117 117),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1657,Z5838,Z1657,Z1657⟩,Z2651,(R Z4244 u120 120)⟩,⟨⟨(R u84 Z904 84),Z5476,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z1920 u117 117),(R Z6785 u68 68),(R Z1920 u117 117),(R Z1920 u117 117)⟩,(R u126 (R u121 Z2996 121) 126),(R Z4724 u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5038 u117 117),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u57 Z1248 57),(R Z5635 u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u108 Z2221 108),Z7060,(R u108 Z2221 108),(R u108 Z2221 108)⟩,Z3498⟩,⟨⟨Z484,Z5290,Z484,Z484⟩,⟨(R Z1496 u125 125),Z5759,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u108 Z2486 108),(R Z7528 u28 28),(R u108 Z2486 108),(R u108 Z2486 108)⟩,Z3833⟩,⟨⟨Z703,(R Z5379 u120 120),Z703,Z703⟩,⟨Z1714,(R (R Z5869 u117 117) u120 120),Z1714,Z1714⟩,Z2678,(R Z4356 u117 117)⟩,⟨⟨(R u84 Z998 84),(R Z5500 u120 120),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1968,(R Z6833 u68 68),Z1968,Z1968⟩,(R u121 Z3058 121),Z4942⟩⟩,⟨⟨⟨(R u71 Z330 71),(R Z5205 u120 120),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1322,(R Z5667 u100 100),Z1322,Z1322⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z7129 u28 28),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3595⟩,⟨⟨(R u76 Z573 76),Z5319,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1554,(R (R Z5783 u117 117) u120 120),Z1554,Z1554⟩,⟨Z2530,(R Z7694 u28 28),Z2530,Z2530⟩,Z3881⟩,⟨⟨Z788,Z5401,Z788,Z788⟩,⟨(R Z1762 u100 100),(R Z6718 u68 68),(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R u62 (R u54 Z2783 54) 62),Z4528⟩,⟨⟨(R (R Z1046 u5 5) u23 23),Z5542,(R (R Z1046 u5 5) u23 23),(R (R Z1046 u5 5) u23 23)⟩,⟨Z2024,(R Z6858 u68 68),Z2024,Z2024⟩,(R u126 Z3206 126),Z4969⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4999 u100 100) u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1116,Z5575,Z1116,Z1116⟩,⟨(R u121 Z2119 121),Z6924,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3319⟩,⟨⟨(R u65 Z422 65),(R Z5252 u100 100),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1392,(R (R Z5703 u100 100) u117 117),Z1392,Z1392⟩,⟨(R u126 Z2393 126),Z7294,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3712⟩,⟨⟨Z644,Z5346,Z644,Z644⟩,⟨Z1637,Z5817,Z1637,Z1637⟩,⟨Z2610,Z7802,Z2610,Z2610⟩,Z4196⟩,⟨⟨Z859,(R (R Z5451 u100 100) u120 120),Z859,Z859⟩,⟨Z1834,(R (R Z6754 u28 28) u68 68),Z1834,Z1834⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),Z4650⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5023,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u71 Z1175 71),Z5615,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u108 Z2173 108),(R Z6994 u28 28),(R u108 Z2173 108),(R u108 Z2173 108)⟩,Z3430⟩,⟨⟨(R u76 Z469 76),(R Z5273 u117 117),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u76 Z1439 76),(R Z5735 u120 120),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u127 Z2443 127),(R Z7444 u28 28),(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z3760⟩,⟨⟨Z681,Z5364,Z681,Z681⟩,⟨(R u1 Z1672 1),(R Z5844 u120 120),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2662,Z4264⟩,⟨⟨Z908,Z5482,Z908,Z908⟩,⟨Z1925,(R Z6791 u68 68),Z1925,Z1925⟩,(R u57 Z3020 57),Z4927⟩⟩,⟨⟨⟨Z291,Z5045,Z291,Z291⟩,⟨(R u121 Z1271 121),(R Z5640 u120 120),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2233,Z7073,Z2233,Z2233⟩,Z3563⟩,⟨⟨Z493,Z5298,Z493,Z493⟩,⟨(R u126 Z1530 126),(R Z5764 u117 117),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2495,(R Z7589 u28 28),Z2495,Z2495⟩,Z3841⟩,⟨⟨(R u71 Z740 71),(R Z5386 u117 117),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1729,(R (R Z5990 u28 28) u68 68),Z1729,Z1729⟩,(R u84 Z2701 84),Z4396⟩,⟨⟨(R u84 Z1007 84),(R Z5506 u120 120),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R Z1975 u118 118),(R (R Z6840 u28 28) u68 68),(R Z1975 u118 118),(R Z1975 u118 118)⟩,(R (R (R Z3092 u44 44) u58 58) u64 64),Z4947⟩⟩,⟨⟨⟨(R u8 (R u7 Z335 7) 8),Z5215,(R u8 (R u7 Z335 7) 8),(R u8 (R u7 Z335 7) 8)⟩,⟨Z1339,(R (R Z5676 u100 100) u117 117),Z1339,Z1339⟩,⟨Z2334,Z7145,Z2334,Z2334⟩,Z3615⟩,⟨⟨(R u108 (R u76 Z582 76) 108),(R Z5323 u117 117),(R u108 (R u76 Z582 76) 108),(R u108 (R u76 Z582 76) 108)⟩,⟨(R u127 Z1586 127),Z5790,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R u121 Z2547 121),(R Z7742 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z4072⟩,⟨⟨(R u76 Z797 76),Z5406,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R (R Z1791 u3 3) u39 39),(R Z6726 u68 68),(R (R Z1791 u3 3) u39 39),(R (R Z1791 u3 3) u39 39)⟩,(R u62 (R u54 Z2790 54) 62),Z4554⟩,⟨⟨(R Z1072 u117 117),(R Z5547 u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2044,(R Z6869 u68 68),Z2044,Z2044⟩,(R u127 Z3247 127),(R Z4976 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5008 u117 117),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1126 u118 118),(R Z5584 u120 120),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u121 Z2126 121),Z6935,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3333⟩,⟨⟨(R u65 Z430 65),(R Z5256 u100 100),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u76 Z1423 76),(R Z5713 u117 117),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R (R (R Z2426 u15 15) u39 39) u63 63),Z7300,(R (R (R Z2426 u15 15) u39 39) u63 63),(R (R (R Z2426 u15 15) u39 39) u63 63)⟩,Z3718⟩,⟨⟨Z650,Z5350,Z650,Z650⟩,⟨Z1643,Z5823,Z1643,Z1643⟩,Z2632,Z4216⟩,⟨⟨(R u84 Z891 84),(R Z5461 u120 120),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1871,(R Z6761 u68 68),Z1871,Z1871⟩,(R u121 Z2955 121),Z4666⟩⟩,⟨⟨⟨(R Z87 u68 68),Z5027,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨Z1210,(R Z5622 u120 120),Z1210,Z1210⟩,⟨Z2189,(R Z6999 u28 28),Z2189,Z2189⟩,Z3452⟩,⟨⟨Z476,Z5278,Z476,Z476⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5743 u117 117),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2454,(R Z7450 u28 28),Z2454,Z2454⟩,Z3773⟩,⟨⟨Z689,(R Z5369 u117 117),Z689,Z689⟩,⟨(R u65 Z1695 65),(R Z5854 u120 120),(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2666,(R Z4300 u117 117)⟩,⟨⟨Z917,(R Z5490 u117 117),Z917,Z917⟩,⟨Z1937,(R Z6807 u68 68),Z1937,Z1937⟩,(R u57 Z3033 57),Z4932⟩⟩,⟨⟨⟨(R Z295 u72 72),(R Z5054 u120 120),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u121 Z1279 121),(R Z5648 u117 117),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u108 (R u76 Z2275 76) 108),Z7079,(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,Z3570⟩,⟨⟨(R u76 Z522 76),(R Z5303 u117 117),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u126 Z1539 126),(R Z5771 u120 120),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2500,(R Z7594 u28 28),Z2500,Z2500⟩,Z3860⟩,⟨⟨(R u71 Z748 71),Z5391,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1746,(R Z6310 u28 28),Z1746,Z1746⟩,(R u54 Z2725 54),(R Z4456 u117 117)⟩,⟨⟨(R u84 (R Z1017 u68 68) 84),Z5519,(R u84 (R Z1017 u68 68) 84),(R u84 (R Z1017 u68 68) 84)⟩,⟨(R u71 Z2012 71),(R (R Z6845 u28 28) u68 68),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u108 Z3114 108),Z4956⟩⟩,⟨⟨⟨(R u8 (R u7 Z339 7) 8),Z5225,(R u8 (R u7 Z339 7) 8),(R u8 (R u7 Z339 7) 8)⟩,⟨Z1358,(R Z5687 u100 100),Z1358,Z1358⟩,⟨(R Z2344 u125 125),Z7156,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3620⟩,⟨⟨(R u108 (R u76 Z591 76) 108),Z5332,(R u108 (R u76 Z591 76) 108),(R u108 (R u76 Z591 76) 108)⟩,⟨(R u127 Z1594 127),Z5796,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u54 Z2561 54),(R Z7749 u28 28),(R u54 Z2561 54),(R u54 Z2561 54)⟩,Z4084⟩,⟨⟨Z811,(R Z5413 u117 117),Z811,Z811⟩,⟨(R Z1814 u100 100),(R Z6733 u68 68),(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u127 Z2868 127),(R Z4576 u117 117)⟩,⟨⟨Z1077,(R Z5555 u117 117),Z1077,Z1077⟩,⟨(R (R Z2078 u72 72) u100 100),Z6884,(R (R Z2078 u72 72) u100 100),(R (R Z2078 u72 72) u100 100)⟩,(R u127 (R Z3258 u125 125) 127),Z4983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5013,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u71 Z1161 71),Z5601,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2145,Z6939,Z2145,Z2145⟩,Z3353⟩,⟨⟨Z446,Z5262,Z446,Z446⟩,⟨(R u84 (R u76 Z1428 76) 84),(R Z5722 u120 120),(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨Z2431,(R Z7359 u28 28),Z2431,Z2431⟩,Z3733⟩,⟨⟨Z654,(R Z5355 u100 100),Z654,Z654⟩,⟨Z1653,(R Z5829 u120 120),Z1653,Z1653⟩,Z2637,Z4230⟩,⟨⟨Z899,(R Z5469 u117 117),Z899,Z899⟩,⟨Z1898,(R Z6780 u68 68),Z1898,Z1898⟩,(R u121 Z2962 121),(R Z4700 u120 120)⟩⟩,⟨⟨⟨(R (R (R Z165 u3 3) u12 12) u20 20),(R Z5033 u120 120),(R (R (R Z165 u3 3) u12 12) u20 20),(R (R (R Z165 u3 3) u12 12) u20 20)⟩,⟨Z1235,(R Z5629 u120 120),Z1235,Z1235⟩,⟨(R Z2213 u44 44),Z7048,(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3488⟩,⟨⟨(R u76 Z480 76),Z5285,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1485,(R Z5750 u120 120),Z1485,Z1485⟩,⟨(R (R Z2478 u46 46) u64 64),Z7469,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3791⟩,⟨⟨Z699,Z5375,Z699,Z699⟩,⟨(R u65 Z1703 65),(R Z5860 u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2671,Z4320⟩,⟨⟨(R u84 Z948 84),(R Z5495 u117 117),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1955,(R (R Z6829 u28 28) u68 68),Z1955,Z1955⟩,(R u121 Z3048 121),Z4937⟩⟩,⟨⟨⟨(R u71 Z326 71),Z5199,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5661 u100 100),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u108 (R u76 Z2287 76) 108),Z7107,(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,Z3579⟩,⟨⟨(R u76 Z529 76),(R Z5310 u120 120),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u126 Z1545 126),(R Z5776 u120 120),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u57 Z2518 57),Z7672,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3864⟩,⟨⟨(R u8 Z773 8),Z5395,(R u8 Z773 8),(R u8 Z773 8)⟩,⟨Z1758,(R Z6713 u68 68),Z1758,Z1758⟩,(R u62 (R u54 Z2774 54) 62),(R Z4496 u100 100)⟩,⟨⟨(R u84 (R Z1021 u68 68) 84),Z5535,(R u84 (R Z1021 u68 68) 84),(R u84 (R Z1021 u68 68) 84)⟩,⟨(R u71 Z2019 71),(R Z6849 u68 68),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u126 Z3200 126),(R Z4962 u117 117)⟩⟩,⟨⟨⟨(R u8 (R u7 Z343 7) 8),(R Z5232 u120 120),(R u8 (R u7 Z343 7) 8),(R u8 (R u7 Z343 7) 8)⟩,⟨Z1379,(R Z5693 u100 100),Z1379,Z1379⟩,⟨(R u126 Z2377 126),(R Z7178 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3653⟩,⟨⟨Z609,(R Z5336 u117 117),Z609,Z609⟩,⟨Z1600,(R Z5804 u120 120),Z1600,Z1600⟩,⟨(R u54 Z2579 54),(R Z7760 u28 28),(R u54 Z2579 54),(R u54 Z2579 54)⟩,Z4096⟩,⟨⟨(R u1 Z823 1),(R Z5428 u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1819,(R Z6740 u68 68),Z1819,Z1819⟩,(R u54 Z2890 54),(R Z4608 u117 117)⟩,⟨⟨Z1088,(R Z5563 u120 120),Z1088,Z1088⟩,⟨Z2083,(R Z6891 u28 28),Z2083,Z2083⟩,(R u127 (R Z3263 u125 125) 127),(R Z4987 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z4996 u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1105,Z5572,Z1105,Z1105⟩,⟨(R u121 Z2112 121),Z6919,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u126 Z3303 126)⟩,⟨⟨(R u1 Z405 1),(R Z5244 u120 120),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1389,(R (R Z5699 u100 100) u120 120),Z1389,Z1389⟩,⟨(R u126 Z2388 126),(R Z7251 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3707⟩,⟨⟨Z632,Z5343,Z632,Z632⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5811 u117 117) u120 120),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2602,Z7780,Z2602,Z2602⟩,(R Z4112 u120 120)⟩,⟨⟨(R u65 Z849 65),(R Z5444 u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1828,(R Z6746 u68 68),Z1828,Z1828⟩,(R u57 Z2941 57),Z4624⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5018 u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u71 Z1171 71),Z5611,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z6982 u28 28),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,Z3424⟩,⟨⟨(R Z462 u12 12),Z5270,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u84 Z1435 84),Z5730,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u127 Z2439 127),Z7437,(R u127 Z2439 127),(R u127 Z2439 127)⟩,Z3756⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5360 u100 100) u120 120),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1658,(R Z5839 u117 117),Z1658,Z1658⟩,Z2652,Z4248⟩,⟨⟨(R u84 Z905 84),(R Z5477 u117 117),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R Z1921 u117 117),(R Z6786 u68 68),(R Z1921 u117 117),(R Z1921 u117 117)⟩,(R u126 (R u121 Z2997 121) 126),Z4923⟩⟩,⟨⟨⟨Z247,Z5042,Z247,Z247⟩,⟨(R u121 Z1265 121),Z5636,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u108 Z2222 108),Z7061,(R u108 Z2222 108),(R u108 Z2222 108)⟩,Z3503⟩,⟨⟨Z485,Z5292,Z485,Z485⟩,⟨(R Z1497 u125 125),Z5761,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u108 Z2487 108),Z7551,(R u108 Z2487 108),(R u108 Z2487 108)⟩,Z3835⟩,⟨⟨Z704,Z5380,Z704,Z704⟩,⟨Z1723,(R Z5962 u68 68),Z1723,Z1723⟩,Z2680,Z4372⟩,⟨⟨(R u84 Z1000 84),Z5501,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R Z1971 u118 118),(R Z6834 u68 68),(R Z1971 u118 118),(R Z1971 u118 118)⟩,(R u121 Z3059 121),Z4944⟩⟩,⟨⟨⟨(R u71 Z331 71),Z5206,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1336,(R (R Z5668 u100 100) u117 117),Z1336,Z1336⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z7130 u28 28),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3596⟩,⟨⟨(R u76 Z575 76),Z5320,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1580,(R Z5784 u117 117),Z1580,Z1580⟩,⟨(R u121 Z2535 121),(R Z7734 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z4056⟩,⟨⟨(R u76 Z791 76),Z5403,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R Z1764 u100 100),(R Z6720 u68 68),(R Z1764 u100 100),(R Z1764 u100 100)⟩,(R u62 (R u54 Z2786 54) 62),Z4532⟩,⟨⟨Z1051,Z5544,Z1051,Z1051⟩,⟨Z2030,(R Z6861 u68 68),Z2030,Z2030⟩,(R u126 Z3209 126),Z4971⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5000 u100 100),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1119,(R Z5578 u120 120),Z1119,Z1119⟩,⟨(R u121 Z2121 121),Z6925,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3321⟩,⟨⟨(R u65 Z424 65),(R Z5253 u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1393,(R (R Z5705 u100 100) u120 120),Z1393,Z1393⟩,⟨(R u126 Z2394 126),(R Z7297 u28 28),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3713⟩,⟨⟨Z646,Z5347,Z646,Z646⟩,⟨Z1638,(R Z5819 u117 117),Z1638,Z1638⟩,⟨(R Z2611 u118 118),Z7810,(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z4200⟩,⟨⟨Z864,Z5456,Z864,Z864⟩,⟨Z1837,(R Z6756 u68 68),Z1837,Z1837⟩,(R u121 Z2949 121),Z4654⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5024,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1182,Z5618,Z1182,Z1182⟩,⟨(R u108 Z2177 108),(R Z6995 u28 28),(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3445⟩,⟨⟨(R u76 Z470 76),(R Z5274 u120 120),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u84 (R u76 Z1440 76) 84),Z5736,(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨(R u127 Z2444 127),(R Z7445 u28 28),(R u127 Z2444 127),(R u127 Z2444 127)⟩,Z3762⟩,⟨⟨Z683,Z5366,Z683,Z683⟩,⟨(R u65 Z1689 65),(R (R Z5847 u117 117) u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2663,Z4282⟩,⟨⟨Z909,(R Z5484 u117 117),Z909,Z909⟩,⟨Z1928,(R Z6795 u68 68),Z1928,Z1928⟩,(R u57 Z3021 57),Z4928⟩⟩,⟨⟨⟨Z292,(R Z5048 u120 120),Z292,Z292⟩,⟨(R u121 Z1274 121),Z5641,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2241,Z7074,Z2241,Z2241⟩,Z3564⟩,⟨⟨(R (R (R Z514 u3 3) u12 12) u15 15),(R Z5299 u117 117),(R (R (R Z514 u3 3) u12 12) u15 15),(R (R (R Z514 u3 3) u12 12) u15 15)⟩,⟨(R u126 Z1533 126),(R Z5765 u120 120),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u108 Z2497 108),(R Z7590 u28 28),(R u108 Z2497 108),(R u108 Z2497 108)⟩,Z3854⟩,⟨⟨(R u71 Z742 71),(R Z5387 u120 120),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1735,(R Z5998 u68 68),Z1735,Z1735⟩,(R u84 Z2707 84),(R Z4412 u120 120)⟩,⟨⟨(R u84 Z1009 84),Z5511,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R Z1976 u118 118),(R (R Z6841 u28 28) u68 68),(R Z1976 u118 118),(R Z1976 u118 118)⟩,(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z4948 u117 117)⟩⟩,⟨⟨⟨(R u8 (R u7 Z336 7) 8),(R Z5218 u117 117),(R u8 (R u7 Z336 7) 8),(R u8 (R u7 Z336 7) 8)⟩,⟨Z1340,(R (R Z5677 u100 100) u120 120),Z1340,Z1340⟩,⟨Z2336,Z7150,Z2336,Z2336⟩,Z3616⟩,⟨⟨(R u76 Z584 76),(R Z5324 u120 120),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u127 Z1588 127),(R Z5792 u117 117),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R u121 Z2548 121),(R Z7743 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,(R Z4074 u100 100)⟩,⟨⟨Z800,(R Z5408 u117 117),Z800,Z800⟩,⟨Z1803,(R Z6729 u68 68),Z1803,Z1803⟩,(R u62 (R u54 Z2792 54) 62),Z4560⟩,⟨⟨(R Z1073 u117 117),(R Z5548 u120 120),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z2047,(R Z6875 u68 68),Z2047,Z2047⟩,(R u127 Z3255 127),Z4977⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5009 u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1127 u118 118),(R Z5590 u100 100),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u121 Z2128 121),(R Z6936 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3337⟩,⟨⟨(R u65 Z431 65),Z5258,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u84 Z1425 84),(R Z5714 u120 120),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2428,(R Z7353 u28 28),Z2428,Z2428⟩,Z3719⟩,⟨⟨Z651,(R Z5352 u100 100),Z651,Z651⟩,⟨Z1646,(R Z5824 u117 117),Z1646,Z1646⟩,Z2634,Z4220⟩,⟨⟨(R u84 Z892 84),Z5465,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1879,(R Z6764 u68 68),Z1879,Z1879⟩,(R u121 Z2956 121),(R Z4680 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5029,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1213 84),Z5625,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2207,(R Z7000 u28 28),Z2207,Z2207⟩,Z3454⟩,⟨⟨(R u76 Z477 76),(R Z5281 u117 117),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5744 u120 120),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2463,(R Z7451 u28 28),Z2463,Z2463⟩,Z3776⟩,⟨⟨Z692,(R Z5370 u120 120),Z692,Z692⟩,⟨(R u65 Z1698 65),Z5855,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2667,(R Z4302 u120 120)⟩,⟨⟨(R (R (R Z938 u3 3) u20 20) u23 23),(R Z5491 u120 120),(R (R (R Z938 u3 3) u20 20) u23 23),(R (R (R Z938 u3 3) u20 20) u23 23)⟩,⟨Z1951,(R (R Z6808 u28 28) u68 68),Z1951,Z1951⟩,(R u57 Z3034 57),(R Z4933 u117 117)⟩⟩,⟨⟨⟨(R Z296 u72 72),Z5195,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u121 Z1280 121),(R Z5650 u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u108 (R u76 Z2278 76) 108),Z7083,(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,Z3572⟩,⟨⟨(R u76 Z523 76),(R Z5304 u120 120),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R u126 Z1541 126),Z5772,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2504,(R Z7596 u28 28),Z2504,Z2504⟩,Z3861⟩,⟨⟨(R u71 Z749 71),Z5392,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1755,Z6322,Z1755,Z1755⟩,(R u54 Z2726 54),(R Z4482 u100 100)⟩,⟨⟨(R u84 Z1018 84),(R Z5522 u100 100),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u71 Z2013 71),(R (R Z6846 u28 28) u68 68),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3115,Z4959⟩⟩,⟨⟨⟨(R u8 (R u7 Z340 7) 8),Z5228,(R u8 (R u7 Z340 7) 8),(R u8 (R u7 Z340 7) 8)⟩,⟨(R Z1363 u28 28),(R (R Z5689 u100 100) u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2345 u125 125),Z7164,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3632⟩,⟨⟨(R u76 (R Z593 u68 68) 76),Z5333,(R u76 (R Z593 u68 68) 76),(R u76 (R Z593 u68 68) 76)⟩,⟨(R u127 Z1595 127),(R Z5799 u120 120),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u54 Z2566 54),(R Z7751 u28 28),(R u54 Z2566 54),(R u54 Z2566 54)⟩,Z4086⟩,⟨⟨(R u1 Z814 1),(R Z5415 u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1815 u100 100),(R Z6735 u68 68),(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R u127 Z2869 127),(R Z4580 u120 120)⟩,⟨⟨Z1079,(R Z5556 u120 120),Z1079,Z1079⟩,⟨(R (R (R Z2079 u72 72) u100 100) u120 120),Z6886,(R (R (R Z2079 u72 72) u100 100) u120 120),(R (R (R Z2079 u72 72) u100 100) u120 120)⟩,(R u127 (R Z3259 u125 125) 127),Z4984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z5014,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u71 Z1163 71),(R Z5604 u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z6944,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,Z3355⟩,⟨⟨Z450,(R Z5264 u117 117),Z450,Z450⟩,⟨(R u84 Z1429 84),Z5723,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u127 Z2433 127),(R Z7413 u28 28),(R u127 Z2433 127),(R u127 Z2433 127)⟩,Z3735⟩,⟨⟨Z657,(R Z5356 u100 100),Z657,Z657⟩,⟨Z1654,(R (R Z5832 u117 117) u120 120),Z1654,Z1654⟩,Z2640,(R Z4238 u117 117)⟩,⟨⟨(R u84 Z901 84),(R Z5470 u120 120),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1899,(R Z6782 u68 68),Z1899,Z1899⟩,(R u121 Z2963 121),(R (R Z4710 u117 117) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z5034,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u57 Z1239 57),Z5630,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u108 Z2217 108),Z7055,(R u108 Z2217 108),(R u108 Z2217 108)⟩,Z3491⟩,⟨⟨(R u76 Z481 76),Z5286,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1487,Z5755,Z1487,Z1487⟩,⟨(R (R Z2479 u44 44) u64 64),Z7472,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,Z3823⟩,⟨⟨Z700,Z5376,Z700,Z700⟩,⟨(R u65 Z1704 65),(R (R Z5863 u117 117) u120 120),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2672,Z4334⟩,⟨⟨(R u84 Z952 84),(R Z5496 u120 120),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1957,(R Z6830 u68 68),Z1957,Z1957⟩,(R u127 (R u121 Z3055 121) 127),Z4938⟩⟩,⟨⟨⟨(R u71 Z327 71),Z5202,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5664 u100 100),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u108 (R Z2289 u100 100) 108),(R Z7118 u28 28),(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,Z3589⟩,⟨⟨Z535,Z5314,Z535,Z535⟩,⟨(R u126 Z1546 126),Z5777,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u57 Z2522 57),(R Z7689 u28 28),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3866⟩,⟨⟨Z774,Z5397,Z774,Z774⟩,⟨(R Z1759 u100 100),(R Z6714 u68 68),(R Z1759 u100 100),(R Z1759 u100 100)⟩,(R u62 (R u54 Z2777 54) 62),(R (R Z4498 u100 100) u117 117)⟩,⟨⟨(R u84 (R Z1022 u68 68) 84),Z5536,(R u84 (R Z1022 u68 68) 84),(R u84 (R Z1022 u68 68) 84)⟩,⟨(R u71 Z2021 71),(R Z6851 u68 68),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u126 Z3202 126),(R Z4963 u120 120)⟩⟩,⟨⟨⟨(R u8 (R u7 Z344 7) 8),Z5236,(R u8 (R u7 Z344 7) 8),(R u8 (R u7 Z344 7) 8)⟩,⟨Z1381,(R (R Z5694 u100 100) u117 117),Z1381,Z1381⟩,⟨(R u126 Z2380 126),(R Z7192 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3656⟩,⟨⟨(R (R Z620 u5 5) u15 15),(R Z5337 u120 120),(R (R Z620 u5 5) u15 15),(R (R Z620 u5 5) u15 15)⟩,⟨Z1606,Z5805,Z1606,Z1606⟩,⟨(R Z2584 u58 58),(R Z7761 u28 28),(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z4100⟩,⟨⟨(R u65 Z840 65),Z5433,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1821,(R Z6741 u68 68),Z1821,Z1821⟩,(R u54 Z2891 54),(R Z4610 u120 120)⟩,⟨⟨(R u54 Z1089 54),Z5564,(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R u57 Z2086 57),Z6892,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u127 (R u126 Z3291 126) 127),(R Z4988 u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26324 ok26324)
