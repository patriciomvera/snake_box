import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1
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
private def s32417 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342661) (lf 936839987864404006) (lf 57349)) (node (lf 1008911880453062800) (lf 126452897923174) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 12819292335) (lf 12214845494) (lf 12819292335) (lf 12819292335)) (node (lf 1603336999258325028) (lf 7305586267904576503816) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 614411) (lf 3449251) (lf 614411) (lf 614411)) (node (lf 1368229) (lf 126454307012636) (lf 1368229) (lf 1368229)) (node (lf 1646665) (lf 9150566950839874437184) (lf 1646665) (lf 1646665)) (node (lf 15906726117) (lf 909801897425715208) (lf 15906726117) (lf 15906726117))) (node (node (lf 5570224147) (lf 1008905281637974068) (lf 5570224147) (lf 5570224147)) (node (lf 16040452267) (lf 8043681230626878980140) (lf 16040452267) (lf 16040452267)) (node (lf 101553901350691461298454544) (lf 1032278) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2023543) (lf 675621313871790100) (lf 2023543) (lf 2023543))) (node (node (lf 1286173) (lf 14630838362) (lf 1286173) (lf 1286173)) (node (lf 11437512784544503578662) (lf 8486403092794760036404) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 794653) (lf 1026940570264436826) (lf 794653) (lf 794653)) (node (lf 3260687) (lf 738675007189975066) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1335431) (lf 3342673) (lf 999895880608448560) (lf 1335431)) (node (lf 12013887651) (lf 8633850931400998748188) (lf 12013887651) (lf 12013887651)) (node (lf 106115288670369) (lf 8634085132875273601078) (lf 106115288670369) (lf 106115288670369)) (node (lf 15504007367) (lf 8191075019440519381000) (lf 15504007367) (lf 15504007367))) (node (node (lf 774704907278172292) (lf 123154362793995) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 90068884478223274941366282) (lf 9150566931048665137180) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14027399367) (lf 9150639008433912496192) (lf 14027399367) (lf 14027399367)) (node (lf 69826438324327) (lf 7305577262904345001996) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 3556941829) (lf 100061329932299) (lf 3556941829) (lf 3556941829)) (node (lf 106114751783085) (lf 981879282807259180) (lf 106114751783085) (lf 106114751783085)) (node (lf 1794259) (lf 131956697071716) (lf 1794259) (lf 1794259)) (node (lf 206716307161176) (lf 855765298966937620) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 720662262378037388) (lf 16107266160) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 9076653869361651925142) (lf 1035926877187522612) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123710025195679) (lf 1080987064327864416) (lf 123710025195679) (lf 123710025195679)) (node (lf 3522845) (lf 747685504979615776) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2483200005) (lf 3391845) (lf 936859785516154954) (lf 2483200005)) (node (lf 15369281699) (lf 100066027552796) (lf 15369281699) (lf 15369281699)) (node (lf 15235326147) (lf 1116992771602710582) (lf 15235326147) (lf 15235326147)) (node (lf 1892553) (lf 8191102041038283653128) (lf 1892553) (lf 1892553))) (node (node (lf 1302663) (lf 1035913685262712860) (lf 1302663) (lf 1302663)) (node (lf 1351104630041640972) (lf 9150638988642703196188) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1053955576127045770) (lf 1035937872303800392) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1080995317913796782) (lf 720652912099065868) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 86871553228934) (lf 100064618856502) (lf 86871553228934) (lf 86871553228934)) (node (lf 3557187619) (lf 8855464070661142249516) (lf 3557187619) (lf 3557187619)) (node (lf 52232641372183) (lf 1053962166686400598) (lf 52232641372183) (lf 52232641372183)) (node (lf 17249018097) (lf 738672808166719510) (lf 17249018097) (lf 17249018097))) (node (node (lf 10805829787) (lf 136348502523990) (lf 10805829787) (lf 10805829787)) (node (lf 12819259547) (lf 8855491096656953032756) (lf 12819259547) (lf 12819259547)) (node (lf 53332287299617) (lf 1117021358905032810) (lf 53332287299617) (lf 53332287299617)) (node (lf 3309867) (lf 999887084515426336) (lf 3309867) (lf 3309867)))) (node (node (node (lf 319495) (lf 3309935) (lf 891820484265033796) (lf 319495)) (node (lf 56628540137507) (lf 8633941003393546321948) (lf 56628540137507) (lf 56628540137507)) (node (lf 1026930679425286276) (lf 128655746220096) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1630363545428901930) (lf 1071957875511640072) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 5436088337) (lf 981879286095626284) (lf 5436088337) (lf 5436088337)) (node (lf 8707709976289488437388) (lf 8043600165833586163756) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14027448519) (lf 8634112164368642523208) (lf 14027448519) (lf 14027448519)) (node (lf 16174948529) (lf 7453340366678639755276) (lf 16174948529) (lf 16174948529))) (node (node (lf 1261056275651919880) (lf 13422362631) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 169328347856916) (lf 819754096684089396) (lf 169328347856916) (lf 169328347856916)) (node (lf 1794139) (lf 126452293746774) (lf 1794139) (lf 1794139)) (node (lf 3514795) (lf 7305766419586253045782) (lf 3514795) (lf 3514795))) (node (node (lf 53330676293661) (lf 1080987063388209163) (lf 53330676293661) (lf 53330676293661)) (node (lf 12684992669) (lf 900819986804178998) (lf 12684992669) (lf 12684992669)) (node (lf 6913024067) (lf 6493920521460625080328) (lf 6913024067) (lf 6913024067)) (node (lf 3359031) (lf 828759099599880230) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 548871) (lf 3260743) (lf 101166478983210) (lf 548871)) (node (lf 3422855203) (lf 128651921178730) (lf 3422855203) (lf 3422855203)) (node (lf 35738356162593) (lf 1053942375477067830) (lf 35738356162593) (lf 35738356162593)) (node (lf 15906676933) (lf 8191029983444245594120) (lf 15906676933) (lf 15906676933))) (node (node (lf 1663115) (lf 3187075) (lf 1663115) (lf 1663115)) (node (lf 1368201) (lf 10470015004) (lf 1368201) (lf 1368201)) (node (lf 48933703852103) (lf 8855446067257749012544) (lf 48933703852103) (lf 48933703852103)) (node (lf 15906676909) (lf 999873890375893000) (lf 15906676909) (lf 15906676909))) (node (node (lf 12013707411) (lf 1035926877187244039) (lf 12013707411) (lf 12013707411)) (node (lf 1450033) (lf 8633977040986658373676) (lf 1450033) (lf 1450033)) (node (lf 123709085524113) (lf 128657491050586) (lf 123709085524113) (lf 123709085524113)) (node (lf 8121147447) (lf 7674584206371291693076) (lf 8121147447) (lf 8121147447))) (node (node (lf 18143888187405) (lf 15033491552) (lf 18143888187405) (lf 18143888187405)) (node (lf 105015777091763) (lf 12080300084) (lf 105015777091763) (lf 105015777091763)) (node (lf 69825498701915) (lf 1053962168028708954) (lf 69825498701915) (lf 69825498701915)) (node (lf 3227927) (lf 7010555466210603302938) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1597579) (lf 3539291) (lf 104465953390654) (lf 1597579)) (node (lf 29140078338083) (lf 6715425576528734748700) (lf 29140078338083) (lf 29140078338083)) (node (lf 9445602264933595545760) (lf 8634103147273783115830) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16577781959) (lf 7453223270889304653832) (lf 16577781959) (lf 16577781959))) (node (node (lf 385031) (lf 774704900767711243) (lf 385031) (lf 385031)) (node (lf 129204227498147) (lf 8855446047466539712540) (lf 129204227498147) (lf 129204227498147)) (node (lf 13490495625) (lf 13422477384) (lf 13490495625) (lf 13490495625)) (node (lf 69826438324271) (lf 8191020978444014092300) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 10537312389) (lf 1026920777309929479) (lf 10537312389) (lf 10537312389)) (node (lf 12953460909) (lf 1080958476085805100) (lf 12953460909) (lf 12953460909)) (node (lf 14698569875) (lf 131956831289446) (lf 14698569875) (lf 14698569875)) (node (lf 16712130745) (lf 891794095985967124) (lf 16712130745) (lf 16712130745))) (node (node (lf 846764701413179532) (lf 1032199) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 106115288719541) (lf 8412697181293080428596) (lf 106115288719541) (lf 106115288719541)) (node (lf 1008928926708908190) (lf 1035953267077333092) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3227941) (lf 855785095008075808) (lf 3227941) (lf 3227941)))) (node (node (node (lf 11074084997) (lf 3539301) (lf 999913478834339920) (lf 11074084997)) (node (lf 12148121765) (lf 8412535038512355262492) (lf 12148121765) (lf 12148121765)) (node (lf 14161633475) (lf 8265042170506912530496) (lf 14161633475) (lf 14161633475)) (node (lf 16711983305) (lf 7305703361494888349704) (lf 16711983305) (lf 16711983305))) (node (node (lf 1695903) (lf 1116978478555529244) (lf 1695903) (lf 1695903)) (node (lf 130304007577771) (lf 7379508371979579588652) (lf 130304007577771) (lf 130304007577771)) (node (lf 1695823) (lf 109959619199048) (lf 1695823) (lf 1695823)) (node (lf 1076488969238724782) (lf 828753600296828940) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 2214780949) (lf 12885426187) (lf 2214780949) (lf 2214780949)) (node (lf 12282405043) (lf 8855491092258906521644) (lf 12282405043) (lf 12282405043)) (node (lf 103367511432038939215052822) (lf 1026943867054456918) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 17248952513) (lf 8191102048734865047574) (lf 17248952513) (lf 17248952513))) (node (node (lf 10671579287) (lf 1026940571136852058) (lf 10671579287) (lf 10671579287)) (node (lf 104466222497946) (lf 7379562420672666271798) (lf 104466222497946) (lf 104466222497946)) (node (lf 141302345490593) (lf 5682227753418909384712) (lf 141302345490593) (lf 141302345490593)) (node (lf 3457325) (lf 765702102512386084) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1368199) (lf 3441009) (lf 936857580050448454) (lf 1368199)) (node (lf 10847144912192639614982) (lf 109961632350236) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 56630151028807) (lf 981890277923536960) (lf 56630151028807) (lf 56630151028807)) (node (lf 130307900334283) (lf 855758701897170952) (lf 130307900334283) (lf 130307900334283))) (node (node (lf 11879456909) (lf 1035922481355735084) (lf 11879456909) (lf 11879456909)) (node (lf 4228259887) (lf 8855256905078282829868) (lf 4228259887) (lf 4228259887)) (node (lf 14966972619) (lf 9150639012831959007304) (lf 14966972619) (lf 14966972619)) (node (lf 974899) (lf 8781541968785162420236) (lf 974899) (lf 974899))) (node (node (lf 10404098780955983101962) (lf 1008916276754251848) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 99517816152213) (lf 8043645206227906461748) (lf 99517816152213) (lf 99517816152213)) (node (lf 52232909840411) (lf 1117024657037197398) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211529) (lf 882787996242837526) (lf 3211529) (lf 3211529))) (node (node (lf 106113677910173) (lf 123153758814219) (lf 106113677910173) (lf 106113677910173)) (node (lf 69823350956087) (lf 8633977046484216512566) (lf 69823350956087) (lf 69823350956087)) (node (lf 15772459235) (lf 7305577260705321746440) (lf 15772459235) (lf 15772459235)) (node (lf 3277119) (lf 882806693175001126) (lf 3277119) (lf 3277119))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490121) (lf 101166881636400) (lf 77978150488493595035746308)) (node (lf 3422904355) (lf 6715389547731715719196) (lf 3422904355) (lf 3422904355)) (node (lf 175926222913568) (lf 8265123229802647207990) (lf 175926222913568) (lf 175926222913568)) (node (lf 1062975421309026468) (lf 7305604282303086018568) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 9887652990688889487364) (lf 3383707) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1351817) (lf 1035913683047989276) (lf 1351817) (lf 1351817)) (node (lf 44535120437257) (lf 8634103152771341254720) (lf 44535120437257) (lf 44535120437257)) (node (lf 69826572574827) (lf 5903624713299868942348) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 14161207443) (lf 1116991672695062580) (lf 14161207443) (lf 14161207443)) (node (lf 35737416605713) (lf 119858310889516) (lf 35737416605713) (lf 35737416605713)) (node (lf 1080978823360086160) (lf 125359358771296) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 7986798679) (lf 747678907909849108) (lf 7986798679) (lf 7986798679))) (node (node (lf 10477894764999764770828) (lf 15301927012) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 101717107859607) (lf 126455917625396) (lf 101717107859607) (lf 101717107859607)) (node (lf 69825364451415) (lf 8486529217773582450784) (lf 69825364451415) (lf 69825364451415)) (node (lf 3162395) (lf 101165405241370) (lf 3162395) (lf 3162395)))) (node (node (node (lf 7158066364012550996100) (lf 3162463) (lf 107764488273988) (lf 7158066364012550996100)) (node (lf 55528894341157) (lf 810733700605444124) (lf 55528894341157) (lf 55528894341157)) (node (lf 1597507) (lf 8855473083357955145782) (lf 1597507) (lf 1597507)) (node (lf 9076870067985174806694) (lf 8781388844198808289288) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1187979) (lf 10469212167) (lf 1187979) (lf 1187979)) (node (lf 8633859947400709554314) (lf 8634103132980131954716) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 58829979639883) (lf 126457259802696) (lf 58829979639883) (lf 58829979639883)) (node (lf 110621361578709332299202606) (lf 6493929530858903093260) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1237015) (lf 1053942375476805639) (lf 1237015) (lf 1237015)) (node (lf 132504104607917) (lf 8486484153190006341676) (lf 132504104607917) (lf 132504104607917)) (node (lf 14094467220) (lf 136355146301546) (lf 14094467220) (lf 14094467220)) (node (lf 2105533) (lf 7305604289999667413014) (lf 2105533) (lf 2105533))) (node (node (lf 4228128799) (lf 119855827861590) (lf 4228128799) (lf 4228128799)) (node (lf 16711622839) (lf 8412724202890844700724) (lf 16711622839) (lf 16711622839)) (node (lf 6510338137) (lf 8855491124144743727206) (lf 6510338137) (lf 6510338137)) (node (lf 3227943) (lf 999900283084193824) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13221601413) (lf 3457383) (lf 1071978769453793374) (lf 13221601413)) (node (lf 15369412773) (lf 9150404801462079504412) (lf 15369412773) (lf 15369412773)) (node (lf 55530236715075) (lf 8855337980866691924032) (lf 55530236715075) (lf 55530236715075)) (node (lf 2040049) (lf 8781442887394336833544) (lf 2040049) (lf 2040049))) (node (node (lf 1140957193) (lf 900814492534374444) (lf 1140957193) (lf 1140957193)) (node (lf 130304007577741) (lf 8412526040109193527340) (lf 130304007577741) (lf 130304007577741)) (node (lf 7449747535) (lf 981894678385999944) (lf 7449747535) (lf 7449747535)) (node (lf 202317723713584) (lf 765688908372852748) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 5972959255) (lf 1008911878707740736) (lf 5972959255) (lf 5972959255)) (node (lf 1499315) (lf 1116987274044571692) (lf 1499315) (lf 1499315)) (node (lf 6510288983) (lf 1117015860944044118) (lf 6510288983) (lf 6510288983)) (node (lf 3187075) (lf 8191147084731138834454) (lf 3187075) (lf 3187075))) (node (node (lf 14966579351) (lf 1117012563415990362) (lf 14966579351) (lf 14966579351)) (node (lf 1548469) (lf 8265006136212335362102) (lf 1548469) (lf 1548469)) (node (lf 140752589668512) (lf 7305541231908302716936) (lf 140752589668512) (lf 140752589668512)) (node (lf 3244337) (lf 101166076330020) (lf 3244337) (lf 3244337)))) (node (node (node (lf 9740205138888510980100) (lf 3359091) (lf 1071965570348023878) (lf 9740205138888510980100)) (node (lf 15503515811) (lf 8486403079600620503068) (lf 15503515811) (lf 15503515811)) (node (lf 98530627489893313900199942) (lf 1053947873035206720) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407411765419) (lf 7674728314962298044424) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 14026940553) (lf 819754097288069172) (lf 14026940553) (lf 14026940553)) (node (lf 4228243495) (lf 105564659515436) (lf 4228243495) (lf 4228243495)) (node (lf 16040845519) (lf 1117002667207360584) (lf 16040845519) (lf 16040845519)) (node (lf 1666396739890462770) (lf 936825694213242892) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 10671595675) (lf 1080973869248479239) (lf 10671595675) (lf 10671595675)) (node (lf 846777897163571364) (lf 8633941016587685855284) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 122610245001371) (lf 8486511200076538052698) (lf 122610245001371) (lf 122610245001371)) (node (lf 3195149) (lf 8191246163922941165590) (lf 3195149) (lf 3195149))) (node (node (lf 123705863938193) (lf 1080989262411497483) (lf 123705863938193) (lf 123705863938193)) (node (lf 69823216672799) (lf 12214517814) (lf 69823216672799) (lf 69823216672799)) (node (lf 15504007363) (lf 8781316786604770230280) (lf 15504007363) (lf 15504007363)) (node (lf 3408193) (lf 101166210547750) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1335429) (lf 3342667) (lf 8191246178216592326704) (lf 1335429)) (node (lf 12013838499) (lf 774704903586414620) (lf 12013838499) (lf 12013838499)) (node (lf 141300197744817) (lf 8855419040162426601526) (lf 141300197744817) (lf 141300197744817)) (node (lf 13208400242012121219110) (lf 7231844327605877866504) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 6346382602072256233604) (lf 3539327) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1515657) (lf 8412697168098940895260) (lf 1515657) (lf 1515657)) (node (lf 12101460469257547055112) (lf 8855473088855513284672) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 62129856897103) (lf 6493920523659648335884) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 1946329107) (lf 12214919222) (lf 1946329107) (lf 1946329107)) (node (lf 11215908654132681342992) (lf 128654404042796) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1728595) (lf 136354475212896) (lf 1728595) (lf 1728595)) (node (lf 16712130743) (lf 891813891221798932) (lf 16712130743) (lf 16712130743))) (node (node (lf 86322065875085) (lf 15704342539) (lf 86322065875085) (lf 86322065875085)) (node (lf 135802505322647) (lf 12080627764) (lf 135802505322647) (lf 135802505322647)) (node (lf 105784551419033653416149022) (lf 8855473106447699329120) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3293467) (lf 999883785980543002) (lf 3293467) (lf 3293467)))) (node (node (node (lf 4630585349) (lf 3342687) (lf 936857586492899398) (lf 4630585349)) (node (lf 10773348923200854310916) (lf 8486313007608072929308) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 5033746499) (lf 9150639002936354357302) (lf 5033746499) (lf 5033746499)) (node (lf 16712081639) (lf 7305658325498614562824) (lf 16712081639) (lf 16712081639))) (node (node (lf 1695889) (lf 981870489734168604) (lf 1695889) (lf 1695889)) (node (lf 24741897609229) (lf 8855473069064303984668) (lf 24741897609229) (lf 24741897609229)) (node (lf 120410416439491) (lf 13422805064) (lf 120410416439491) (lf 120410416439491)) (node (lf 132507192090799) (lf 6272586616372495335436) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 5838725143) (lf 1080963973643681803) (lf 5838725143) (lf 5838725143)) (node (lf 132504104607889) (lf 8634085127377715462188) (lf 132504104607889) (lf 132504104607889)) (node (lf 52232775720983) (lf 16644030584) (lf 52232775720983) (lf 52232775720983)) (node (lf 1720444884563640414) (lf 720658409657204758) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 6375596059) (lf 126452897726550) (lf 6375596059) (lf 6375596059)) (node (lf 16711688377) (lf 1008905281033994292) (lf 16711688377) (lf 16711688377)) (node (lf 53332690018337) (lf 1080990362862747750) (lf 53332690018337) (lf 53332690018337)) (node (lf 3162411) (lf 882793493800976416) (lf 3162411) (lf 3162411)))) (node (node (node (lf 7231862348606289805445) (lf 3441003) (lf 909831584239665214) (lf 7231862348606289805445)) (node (lf 125905692565637) (lf 8043645193033766928412) (lf 125905692565637) (lf 125905692565637)) (node (lf 15369543875) (lf 119859653066816) (lf 15369543875) (lf 15369543875)) (node (lf 1925227) (lf 909828288926007304) (lf 1925227) (lf 1925227))) (node (node (lf 2214731785) (lf 11543085067) (lf 2214731785) (lf 2214731785)) (node (lf 8707709976289488486564) (lf 7084369473998944649260) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6375989319) (lf 9150593976835685220424) (lf 6375989319) (lf 6375989319)) (node (lf 16175194321) (lf 792710506137124876) (lf 16175194321) (lf 16175194321))) (node (node (lf 5972860937) (lf 1053947873035026439) (lf 5972860937) (lf 5972860937)) (node (lf 1466515) (lf 8043600170231632674868) (lf 1466515) (lf 1466515)) (node (lf 66526963769417) (lf 1080989262411497558) (lf 66526963769417) (lf 66526963769417)) (node (lf 3318163) (lf 936849887629803542) (lf 3318163) (lf 3318163))) (node (node (lf 4362346527) (lf 1035951068658057312) (lf 4362346527) (lf 4362346527)) (node (lf 12953559213) (lf 8855301946572114755638) (lf 12953559213) (lf 12953559213)) (node (lf 6913040483) (lf 8190984947447971807240) (lf 6913040483) (lf 6913040483)) (node (lf 3391797) (lf 909817290588504100) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1138699) (lf 3252619) (lf 1071971067906162768) (lf 1138699)) (node (lf 127005875298467) (lf 10469687324) (lf 127005875298467) (lf 127005875298467)) (node (lf 8486430125394151096454) (lf 8412697187890150195264) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1071986469458493610) (lf 891787498916200456) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1204243) (lf 12080021515) (lf 1204243) (lf 1204243)) (node (lf 12819243183) (lf 9150449846254446313516) (lf 12819243183) (lf 12819243183)) (node (lf 62127843385361) (lf 15435874390) (lf 62127843385361) (lf 62127843385361)) (node (lf 1859795) (lf 6124994653782087483412) (lf 1859795) (lf 1859795))) (node (node (lf 14698127515) (lf 109960223506504) (lf 14698127515) (lf 14698127515)) (node (lf 1499191) (lf 900818887292551220) (lf 1499191) (lf 1499191)) (node (lf 122060489179290) (lf 1008926171754922074) (lf 122060489179290) (lf 122060489179290)) (node (lf 3326221) (lf 8781587010278994346006) (lf 3326221) (lf 3326221))) (node (node (lf 1008894837821505680) (lf 1053968765702455398) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 12953575599) (lf 126456051843126) (lf 12953575599) (lf 12953575599)) (node (lf 1876069) (lf 6493929528659879837704) (lf 1876069) (lf 1876069)) (node (lf 3547567) (lf 7674728331454972461094) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 155653) (lf 3162439) (lf 999890383050309670) (lf 155653)) (node (lf 1335331) (lf 1080992560946429963) (lf 1335331) (lf 1335331)) (node (lf 12819292319) (lf 981884780365398070) (lf 12819292319) (lf 12819292319)) (node (lf 1603336999258325028) (lf 7453160220494521352200) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 1155211) (lf 3473785) (lf 1155211) (lf 1155211)) (node (lf 12416589991) (lf 128653330300956) (lf 12416589991) (lf 12416589991)) (node (lf 44535120453701) (lf 8412724209487914467392) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906726061) (lf 936823495189987336) (lf 15906726061) (lf 15906726061))) (node (node (lf 82814444134824463330082835) (lf 1008905279020367883) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 12819226791) (lf 8265042159511796252716) (lf 12819226791) (lf 12819226791)) (node (lf 123709085573321) (lf 123159932829786) (lf 123709085573321) (lf 123709085573321)) (node (lf 8523817079) (lf 828750302298767380) (lf 8523817079) (lf 8523817079))) (node (node (lf 18143888236557) (lf 14630469643) (lf 18143888236557) (lf 18143888236557)) (node (lf 11437512784544503578646) (lf 8855337974269622157364) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 191321466421276) (lf 8855473103149164445786) (lf 191321466421276) (lf 191321466421276)) (node (lf 3293455) (lf 828753601236353050) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1597575) (lf 3359063) (lf 1071953475720118320) (lf 1597575)) (node (lf 15235113123) (lf 8855211860285916020764) (lf 15235113123) (lf 15235113123)) (node (lf 141300197695649) (lf 8855446061760190873654) (lf 141300197695649) (lf 141300197695649)) (node (lf 16577847527) (lf 6272631650169745866760) (lf 16577847527) (lf 16577847527))) (node (node (lf 139271) (lf 131950455947275) (lf 139271) (lf 139271)) (node (lf 10994736874783047434250) (lf 8412724189696705167388) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 13490512009) (lf 1053947874377547840) (lf 13490512009) (lf 13490512009)) (node (lf 61030076833871) (lf 7453151215494289850380) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 10537312403) (lf 981884783385329718) (lf 10537312403) (lf 10537312403)) (node (lf 132503030849709) (lf 1026915279752052780) (lf 132503030849709) (lf 132503030849709)) (node (lf 1728707) (lf 136354743648356) (lf 1728707) (lf 1728707)) (node (lf 25233924214) (lf 7674728321559367811092) (lf 25233924214) (lf 25233924214))) (node (node (lf 846764701413228692) (lf 16643981319) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 9076626847213796245654) (lf 1080962874132316212) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123160269373646) (lf 1117015861346893920) (lf 123160269373646) (lf 123160269373646)) (node (lf 3277089) (lf 7453250305681208459296) (lf 3277089) (lf 3277089)))) (node (node (node (lf 4630814725) (lf 3424613) (lf 111063023157322) (lf 4630814725)) (node (lf 99517413499043) (lf 819740899860201500) (lf 99517413499043) (lf 99517413499043)) (node (lf 13624729795) (lf 109964048269376) (lf 13624729795) (lf 13624729795)) (node (lf 16712081637) (lf 6494019600652427411464) (lf 16712081637) (lf 16712081637))) (node (node (lf 1433735) (lf 1053928081825431559) (lf 1433735) (lf 1433735)) (node (lf 1351106279510409228) (lf 1053928083168247836) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1053962173398212746) (lf 1053952271081717832) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 8855513644349823500462) (lf 7305649320498383061004) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 100065692762246) (lf 100064014286859) (lf 100065692762246) (lf 100065692762246)) (node (lf 3557187603) (lf 1026915281496997932) (lf 3557187603) (lf 3557187603)) (node (lf 103367511432038939215151174) (lf 1080983764853276758) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 17249018081) (lf 828753600967917590) (lf 17249018081) (lf 17249018081))) (node (node (lf 10805829783) (lf 9060728918) (lf 10805829783) (lf 10805829783)) (node (lf 12819194011) (lf 9150639001836842729524) (lf 12819194011) (lf 12819194011)) (node (lf 12986944728738332016672) (lf 1117024657439916144) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3375405) (lf 828753601907441700) (lf 3375405) (lf 3375405)))) (node (node (node (lf 581639) (lf 3342703) (lf 936856480538820676) (lf 581639)) (node (lf 56628540203047) (lf 8855301932278463594524) (lf 56628540203047) (lf 56628540203047)) (node (lf 1630279) (lf 131954281152576) (lf 1630279) (lf 1630279)) (node (lf 1630361895557480490) (lf 7305766411889671651336) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 5436219409) (lf 1008900883591462956) (lf 5436219409) (lf 5436219409)) (node (lf 1433647) (lf 8412535047308448284716) (lf 1433647) (lf 1433647)) (node (lf 14966989007) (lf 8855473093253559795784) (lf 14966989007) (lf 14966989007)) (node (lf 141303419117745) (lf 7453376395475658784780) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1261056276323024904) (lf 13422878792) (lf 1261056276323024904) (lf 1261056276323024904)) (node (lf 1387137825643986964) (lf 7379562419573154644020) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 6376087635) (lf 1080992560946430038) (lf 6376087635) (lf 6376087635)) (node (lf 3547567) (lf 855766398478565398) (lf 3547567) (lf 3547567))) (node (node (lf 4362346513) (lf 1080987065200279648) (lf 4362346513) (lf 4362346513)) (node (lf 1564735) (lf 8265042165009354391606) (lf 1564735) (lf 1564735)) (node (lf 6913024035) (lf 828743704423596040) (lf 6913024035) (lf 6913024035)) (node (lf 3408183) (lf 792724799788285990) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 286731) (lf 3293511) (lf 909820589123387434) (lf 286731)) (node (lf 2886000675) (lf 128651317035019) (lf 2886000675) (lf 2886000675)) (node (lf 175926223028272) (lf 1080963973643943990) (lf 175926223028272) (lf 175926223028272)) (node (lf 15906676901) (lf 8781325793804024987656) (lf 15906676901) (lf 15906676901))) (node (node (lf 1155085) (lf 3219847) (lf 1155085) (lf 1155085)) (node (lf 1450149) (lf 981870486714236956) (lf 1450149) (lf 1450149)) (node (lf 44535120453641) (lf 9150593972437638709312) (lf 44535120453641) (lf 44535120453641)) (node (lf 1080994218402152620) (lf 1071931485487562760) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 14161191059) (lf 1035926879402246196) (lf 14161191059) (lf 14161191059)) (node (lf 35737416622125) (lf 8855337969871575646252) (lf 35737416622125) (lf 35737416622125)) (node (lf 132506252353681) (lf 131956025983066) (lf 132506252353681) (lf 132506252353681)) (node (lf 8523800679) (lf 738671708655091732) (lf 8523800679) (lf 8523800679))) (node (node (lf 2214830101) (lf 15033171979) (lf 2214830101) (lf 2214830101)) (node (lf 105015777091751) (lf 119858847760436) (lf 105015777091751) (lf 105015777091751)) (node (lf 69825498701911) (lf 9150666044325327929434) (lf 69825498701911) (lf 69825498701911)) (node (lf 3408153) (lf 792718202718519322) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1335443) (lf 3178845) (lf 999903583229689918) (lf 1335443)) (node (lf 55528357404707) (lf 7084360458003596869660) (lf 55528357404707) (lf 55528357404707)) (node (lf 9445602264933595480224) (lf 8855464076158700388406) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 15503777959) (lf 7674584199774221926408) (lf 15503777959) (lf 15503777959))) (node (node (lf 385055) (lf 864776894657298439) (lf 385055) (lf 385055)) (node (lf 15772000427) (lf 9150593952646429409308) (lf 15772000427) (lf 15772000427)) (node (lf 14027399305) (lf 119860189937736) (lf 14027399305) (lf 14027399305)) (node (lf 69826438291535) (lf 8781316788803793485836) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 12147990677) (lf 1026920779659116598) (lf 12147990677) (lf 12147990677)) (node (lf 11879686289) (lf 94566456410156) (lf 11879686289) (lf 11879686289)) (node (lf 14161584277) (lf 136354877866086) (lf 14161584277) (lf 14161584277)) (node (lf 17249018041) (lf 936830092259754004) (lf 17249018041) (lf 17249018041))) (node (node (lf 1302559) (lf 1106046) (lf 1302559) (lf 1302559)) (node (lf 12416639157) (lf 8486484157588052852788) (lf 12416639157) (lf 12416639157)) (node (lf 123160269275294) (lf 8855491123045232099428) (lf 123160269275294) (lf 123160269275294)) (node (lf 3309861) (lf 891813892027105312) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13221568645) (lf 3359079) (lf 1071971072872398928) (lf 13221568645)) (node (lf 11611185285) (lf 8486322014807327686684) (lf 11611185285) (lf 11611185285)) (node (lf 15235375299) (lf 8412616123096857378880) (lf 15235375299) (lf 15235375299)) (node (lf 2040037) (lf 7453277314084833198088) (lf 2040037) (lf 2040037))) (node (node (lf 1695919) (lf 810742494416699403) (lf 1695919) (lf 1695919)) (node (lf 95119232770189) (lf 98967589650476) (lf 95119232770189) (lf 95119232770189)) (node (lf 5436465227) (lf 8265123239698251857992) (lf 5436465227) (lf 5436465227)) (node (lf 1974385) (lf 747674509863337996) (lf 1974385) (lf 1974385))) (node (node (lf 1543675913) (lf 12886040640) (lf 1543675913) (lf 1543675913)) (node (lf 1482931) (lf 9150638997438796218412) (lf 1482931) (lf 1482931)) (node (lf 103367511432038389123694614) (lf 1035951066443415638) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 17248821441) (lf 6494019608349008805910) (lf 17248821441) (lf 17248821441))) (node (node (lf 12819095707) (lf 1035947770123173978) (lf 12819095707) (lf 12819095707)) (node (lf 103366039781530) (lf 105565330604086) (lf 103366039781530) (lf 103366039781530)) (node (lf 141302345375905) (lf 6051162634893771505672) (lf 141302345375905) (lf 141302345375905)) (node (lf 3522861) (lf 7305703376888051138596) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1630343) (lf 3457393) (lf 8191291226307494019142) (lf 1630343)) (node (lf 10847144912193109417990) (lf 900805693153017884) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 56630687899719) (lf 1008911876090413120) (lf 56630687899719) (lf 56630687899719)) (node (lf 130307900137643) (lf 8191210127429340741640) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 14026940557) (lf 1053936877918584843) (lf 14026940557) (lf 14026940557)) (node (lf 7449485359) (lf 9150404810258172526636) (lf 7449485359) (lf 7449485359)) (node (lf 16040714443) (lf 1053952272424058952) (lf 16040714443) (lf 16040714443)) (node (lf 811091) (lf 909804096448970764) (lf 811091) (lf 811091))) (node (node (lf 85232590831888008332066826) (lf 1026930675263766600) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 103916265447573) (lf 8265006135112823734324) (lf 103916265447573) (lf 103916265447573)) (node (lf 12765570287405265141786) (lf 131949851967574) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3227913) (lf 7453376400973216923670) (lf 3227913) (lf 3227913))) (node (node (lf 123705863954589) (lf 1035953267681312868) (lf 123705863954589) (lf 123705863954589)) (node (lf 69823350956079) (lf 8855337975369133785142) (lf 69823350956079) (lf 69823350956079)) (node (lf 15369789635) (lf 7674512142180183867400) (lf 15369789635) (lf 15369789635)) (node (lf 3309887) (lf 891813892429758502) (lf 3309887) (lf 3309887))))) (node (node (node (node (lf 1106053) (lf 3162443) (lf 7453340386469849055280) (lf 1106053)) (node (lf 6644129827) (lf 7084324429206577840156) (lf 6644129827) (lf 6644129827)) (node (lf 106115691389089) (lf 8412697182392592056374) (lf 106115691389089) (lf 106115691389089)) (node (lf 1892455) (lf 7674539163777948139528) (lf 1892455) (lf 1892455))) (node (node (lf 9887652997286160605194) (lf 3408255) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 12416589961) (lf 1053928081825906716) (lf 12416589961) (lf 12416589961)) (node (lf 48933166948361) (lf 8855464081656258527296) (lf 48933166948361) (lf 48933166948361)) (node (lf 62129856929871) (lf 6051198665889813790732) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 14161240211) (lf 900819985864507399) (lf 14161240211) (lf 14161240211)) (node (lf 62126769446957) (lf 123156845821996) (lf 62126769446957) (lf 62126769446957)) (node (lf 1080987069898670224) (lf 126458870415456) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 7986798647) (lf 7453250299084138692628) (lf 7986798647) (lf 7986798647))) (node (node (lf 88521223397525) (lf 15301640203) (lf 88521223397525) (lf 88521223397525)) (node (lf 100617327796375) (lf 128654940913716) (lf 100617327796375) (lf 100617327796375)) (node (lf 69825364451359) (lf 8855464099248444571744) (lf 69825364451359) (lf 69825364451359)) (node (lf 3195163) (lf 8191210137324945391642) (lf 3195163) (lf 3195163)))) (node (node (node (lf 872488965) (lf 3211615) (lf 999906881764573252) (lf 872488965)) (node (lf 55528357404677) (lf 8043591149838238384156) (lf 55528357404677) (lf 55528357404677)) (node (lf 4765294659) (lf 9150620988537844842550) (lf 4765294659) (lf 4765294659)) (node (lf 16175128805) (lf 6494001586253917896712) (lf 16175128805) (lf 16175128805))) (node (node (lf 1187975) (lf 10470088732) (lf 1187975) (lf 1187975)) (node (lf 1417261) (lf 8855464061865049227292) (lf 1417261) (lf 1417261)) (node (lf 12175256455500754599946) (lf 128656283091016) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 110621361574202983892762670) (lf 828744804203675660) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 3691175955) (lf 1053942375476805643) (lf 3691175955) (lf 3691175955)) (node (lf 132503030833297) (lf 8634058105779951190060) (lf 132503030833297) (lf 132503030833297)) (node (lf 1605780) (lf 15704506474) (lf 1605780) (lf 1605780)) (node (lf 1941693) (lf 693636811892932630) (lf 1941693) (lf 1941693))) (node (node (lf 6375612447) (lf 123154362794070) (lf 6375612447) (lf 6375612447)) (node (lf 12953526453) (lf 8486511179185817124916) (lf 12953526453) (lf 12953526453)) (node (lf 6510338129) (lf 9150639029324633423974) (lf 6510338129) (lf 6510338129)) (node (lf 3260711) (lf 855771896036704288) (lf 3260711) (lf 3260711)))) (node (node (node (lf 11074183301) (lf 3539303) (lf 7674737351848366751806) (lf 11074183301)) (node (lf 15369281669) (lf 7379562406379015110684) (lf 15369281669) (lf 15369281669)) (node (lf 55530236715013) (lf 9150485886046581620800) (lf 55530236715013) (lf 55530236715013)) (node (lf 1974473) (lf 855785093397463048) (lf 1974473) (lf 1974473))) (node (node (lf 2214731789) (lf 900814488306286603) (lf 2214731789) (lf 2214731789)) (node (lf 103915460010125) (lf 8633886968994110799916) (lf 103915460010125) (lf 103915460010125)) (node (lf 5302214727) (lf 8412724213885960978504) (lf 5302214727) (lf 5302214727)) (node (lf 1657386792661942320) (lf 7305703363693911605260) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 5972877321) (lf 1008911876090232843) (lf 5972877321) (lf 5972877321)) (node (lf 12282388643) (lf 7379517383576880857140) (lf 12282388643) (lf 12282388643)) (node (lf 66526426882121) (lf 123153758814294) (lf 66526426882121) (lf 66526426882121)) (node (lf 3195139) (lf 855785094336987158) (lf 3195139) (lf 3195139))) (node (node (lf 14966841503) (lf 119855828156506) (lf 14966841503) (lf 14966841503)) (node (lf 1548461) (lf 8412580088802280210486) (lf 1548461) (lf 1548461)) (node (lf 1153045214564843680) (lf 7453115184498247565320) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3260721) (lf 7674737337554715590692) (lf 3260721) (lf 3260721)))) (node (node (node (lf 13490004101) (lf 3391859) (lf 8781650087062056714310) (lf 13490004101)) (node (lf 12282355879) (lf 8633977032190565351452) (lf 12282355879) (lf 12282355879)) (node (lf 98531217785703672605851654) (lf 1080969471202082880) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 129207851638955) (lf 882780299661443080) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 11879587985) (lf 900818886352863239) (lf 11879587985) (lf 11879587985)) (node (lf 7449468967) (lf 8043645201829859950636) (lf 7449468967) (lf 7449468967)) (node (lf 1712209) (lf 14630469718) (lf 1712209) (lf 1712209)) (node (lf 2023651) (lf 999876089399148556) (lf 2023651) (lf 2023651))) (node (node (lf 120407194837147) (lf 1080973870792310856) (lf 120407194837147) (lf 120407194837147)) (node (lf 846777897163571348) (lf 8855301945472603127860) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 120410684874907) (lf 8634085152666482901082) (lf 120410684874907) (lf 120410684874907)) (node (lf 3244301) (lf 8781541974282720559126) (lf 3244301) (lf 3244301))) (node (node (lf 123708011454621) (lf 1117018060974129252) (lf 123708011454621) (lf 123708011454621)) (node (lf 11732417495893667069982) (lf 119858981978166) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 15504007331) (lf 5903633718300100444168) (lf 15504007331) (lf 15504007331)) (node (lf 3440961) (lf 999900283486847014) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1597573) (lf 3178833) (lf 8781541988576371720240) (lf 1597573)) (node (lf 15235063971) (lf 8043555121041219354652) (lf 15235063971) (lf 15235063971)) (node (lf 141300197744801) (lf 9150566945342316298294) (lf 141300197744801) (lf 141300197744801)) (node (lf 13208400238163494748198) (lf 7305631303900850290696) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 702640716170477700) (lf 105562176487435) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 828759099600830600) (lf 8486484144393913319452) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 12101460473106039078920) (lf 9150620994035402981440) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 62129856897071) (lf 828743704692031500) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 3556941843) (lf 12214255627) (lf 3556941843) (lf 3556941843)) (node (lf 11216124826914795126800) (lf 131952938975276) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 6107619411) (lf 15033417824) (lf 6107619411) (lf 6107619411)) (node (lf 16577781943) (lf 936849887495585812) (lf 16577781943) (lf 16577781943))) (node (node (lf 88521223348365) (lf 15704612970) (lf 88521223348365) (lf 88521223348365)) (node (lf 135801968320663) (lf 981883680853770292) (lf 135801968320663) (lf 135801968320663)) (node (lf 105785658228184424664121374) (lf 1035951068054077536) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3326235) (lf 1071941381092212762) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1409392645) (lf 3490145) (lf 108863999901766) (lf 1409392645)) (node (lf 10773348927598900822020) (lf 8855247889082935050268) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 13356277955) (lf 1053942376819408950) (lf 13356277955) (lf 13356277955)) (node (lf 16175128777) (lf 7453232278088559411208) (lf 16175128777) (lf 16175128777))) (node (node (lf 1302667) (lf 1008892087498440732) (lf 1302667) (lf 1302667)) (node (lf 26941055082509) (lf 9150620974244193681436) (lf 26941055082509) (lf 26941055082509)) (node (lf 129207314800843) (lf 981894675970048072) (lf 129207314800843) (lf 129207314800843)) (node (lf 131407411994831) (lf 7453178237092054122508) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 5838921751) (lf 1080963975456096310) (lf 5838921751) (lf 5838921751)) (node (lf 8855301943827497320592) (lf 1008900882987483180) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 48934106488855) (lf 1008926169741606998) (lf 48934106488855) (lf 48934106488855)) (node (lf 1720444884563640382) (lf 8191075027137100775446) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 4228112407) (lf 131948912230407) (lf 4228112407) (lf 4228112407)) (node (lf 1116998273120780468) (lf 1026919679543509044) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 53332689952801) (lf 1117019159881777254) (lf 53332689952801) (lf 53332689952801)) (node (lf 3195179) (lf 7674737335355692335136) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1105927) (lf 3457387) (lf 936853182003937342) (lf 1105927)) (node (lf 125906229436549) (lf 8265006121918684200988) (lf 125906229436549) (lf 125906229436549)) (node (lf 15369576645) (lf 123158187999296) (lf 15369576645) (lf 15369576645)) (node (lf 61030076604459) (lf 936849886690279432) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 3288473609) (lf 11543863340) (lf 3288473609) (lf 3288473609)) (node (lf 8707655931444491223180) (lf 7379517379178834346028) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 7449731143) (lf 1008916276150272072) (lf 7449731143) (lf 7449731143)) (node (lf 16175177937) (lf 936849886958714892) (lf 16175177937) (lf 16175177937))) (node (node (lf 5972959241) (lf 1053947873035026443) (lf 5972959241) (lf 5972959241)) (node (lf 1482805) (lf 8412535051706494795828) (lf 1482805) (lf 1482805)) (node (lf 6510288969) (lf 125352782102614) (lf 6510288969) (lf 6510288969)) (node (lf 3326211) (lf 101165136805910) (lf 3326211) (lf 3326211))) (node (node (lf 2214830097) (lf 1053965467167572064) (lf 2214830097) (lf 2214830097)) (node (lf 12953559197) (lf 9150449851752004452406) (lf 12953559197) (lf 12953559197)) (node (lf 7181475939) (lf 5534689829625983565832) (lf 7181475939) (lf 7181475939)) (node (lf 3424565) (lf 936838888352776228) (lf 3424565) (lf 3424565)))) (node (node (node (lf 106507) (lf 3375481) (lf 106507) (lf 106507)) (node (lf 8486322024707295297670) (lf 119857237147676) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1035937878814244998) (lf 8486484164185122619456) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1062978719843958954) (lf 8191246156226359771144) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 1543675923) (lf 98965106901044) (lf 1543675923) (lf 1543675923)) (node (lf 16040468655) (lf 864785694911365164) (lf 16040468655) (lf 16040468655)) (node (lf 12396644407632502259728) (lf 15704342614) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1859763) (lf 828744804740546580) (lf 1859763) (lf 1859763))) (node (node (lf 14698143899) (lf 704523) (lf 14698143899) (lf 14698143899)) (node (lf 34638307680295) (lf 8043681235024925491252) (lf 34638307680295) (lf 34638307680295)) (node (lf 120410617757850) (lf 8486529214475047567450) (lf 120410617757850) (lf 120410617757850)) (node (lf 3162383) (lf 999881586957287446) (lf 3162383) (lf 3162383))) (node (node (lf 1008911880453079196) (lf 1053968765970890854) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 12953575583) (lf 128655075131446) (lf 12953575583) (lf 12953575583)) (node (lf 55531981545509) (lf 828744803935240200) (lf 55531981545509) (lf 55531981545509)) (node (lf 3178821) (lf 7674737338654227218470) (lf 3178821) (lf 3178821)))))) (node (node (node (node (node (lf 286725) (lf 3211591) (lf 7305703380186586021930) (lf 286725)) (node (lf 2617548835) (lf 1117021359509012586) (lf 2617548835) (lf 2617548835)) (node (lf 864796144030826654) (lf 1008906378532274230) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 195719848296484) (lf 7674521149379438624776) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 1269899) (lf 3506553) (lf 1269899) (lf 1269899)) (node (lf 1450151) (lf 131951865233436) (lf 1450151) (lf 1450151)) (node (lf 48933166964805) (lf 8486511185782886891584) (lf 48933166964805) (lf 48933166964805)) (node (lf 16175177957) (lf 8191291192222633558024) (lf 16175177957) (lf 16175177957))) (node (node (lf 10134659219) (lf 1008905281906409524) (lf 10134659219) (lf 10134659219)) (node (lf 16040452263) (lf 8412616112101741101100) (lf 16040452263) (lf 16040452263)) (node (lf 132506252353743) (lf 125358956118106) (lf 132506252353743) (lf 132506252353743)) (node (lf 8121147495) (lf 7674566191972782178324) (lf 8121147495) (lf 8121147495))) (node (node (lf 2214830107) (lf 14630871130) (lf 2214830107) (lf 2214830107)) (node (lf 11437512780695877238806) (lf 9150485879449511854132) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1826911) (lf 1035947769519194202) (lf 1826911) (lf 1826911)) (node (lf 3326223) (lf 747682206444732442) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1204363) (lf 3424599) (lf 882809992917844030) (lf 1204363)) (node (lf 8338730055520019054755) (lf 9150359765465805717532) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7121298999747529801888) (lf 1008906380545622070) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 16040911047) (lf 6493992579054663139336) (lf 16040911047) (lf 16040911047))) (node (node (lf 253969) (lf 136348502523915) (lf 253969) (lf 253969)) (node (lf 11745468587) (lf 8486511165991677591580) (lf 11745468587) (lf 11745468587)) (node (lf 14027399365) (lf 9150666030031676768320) (lf 14027399365) (lf 14027399365)) (node (lf 61030076833839) (lf 7674512144379207122956) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 12147925139) (lf 1008906381149601846) (lf 12147925139) (lf 12147925139)) (node (lf 12953460911) (lf 1035922479141011500) (lf 12953460911) (lf 12953460911)) (node (lf 1728659) (lf 15301853284) (lf 1728659) (lf 1728659)) (node (lf 206716307161176) (lf 882786896731209748) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 846764701413228684) (lf 16644104312) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 9076653869361651826838) (lf 98964502921268) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1008928926708908190) (lf 8634112179761805312100) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3178789) (lf 765699903489130528) (lf 3178789) (lf 3178789)))) (node (node (node (lf 9463472261) (lf 3457381) (lf 1071967774337515594) (lf 9463472261)) (node (lf 125905692565667) (lf 8043600157037493141532) (lf 125905692565667) (lf 125905692565667)) (node (lf 14161600707) (lf 900825484362317888) (lf 14161600707) (lf 14161600707)) (node (lf 16175112393) (lf 828759097586614280) (lf 16175112393) (lf 16175112393))) (node (node (lf 1695879) (lf 1053928081825431563) (lf 1695879) (lf 1695879)) (node (lf 97318390292645) (lf 9150666010240467468316) (lf 97318390292645) (lf 97318390292645)) (node (lf 1053962173196812426) (lf 1080973869248593992) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1080995317913600174) (lf 738667310608580620) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 100066162565254) (lf 900825487650652224) (lf 100066162565254) (lf 100066162565254)) (node (lf 3691405347) (lf 8634112148975479734316) (lf 3691405347) (lf 3691405347)) (node (lf 103367511432038939215151126) (lf 1117012562409111638) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17249018049) (lf 7674593214670058078230) (lf 17249018049) (lf 17249018049))) (node (node (lf 12819112095) (lf 8456421387) (lf 12819112095) (lf 12819112095)) (node (lf 104466222563498) (lf 1053941277307781172) (lf 104466222563498) (lf 104466222563498)) (node (lf 141302345490641) (lf 5460866824533992112136) (lf 141302345490641) (lf 141302345490641)) (node (lf 3391789) (lf 747687704002871332) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1122439) (lf 3375473) (lf 7674755370644922777670) (lf 1122439)) (node (lf 10846928735012479320070) (lf 9150449837458353291292) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 56629748359235) (lf 136352327729216) (lf 56629748359235) (lf 56629748359235)) (node (lf 131407546245347) (lf 7453340364479616499720) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 9731940489) (lf 1008900880973791243) (lf 9731940489) (lf 9731940489)) (node (lf 3288719403) (lf 8486322023603420708908) (lf 3288719403) (lf 3288719403)) (node (lf 16040730831) (lf 1035937873914544200) (lf 16040730831) (lf 16040730831)) (node (lf 9445818464107209818288) (lf 7674737324360576057356) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1261056276323008520) (lf 109960223178824) (lf 1261056276323008520) (lf 1261056276323008520)) (node (lf 169328347742228) (lf 105565196386356) (lf 169328347742228) (lf 169328347742228)) (node (lf 6376087627) (lf 1117021358502264918) (lf 6376087627) (lf 6376087627)) (node (lf 3383707) (lf 8191210135125922136086) (lf 3383707) (lf 3383707))) (node (node (lf 6510092321) (lf 1117015861950873696) (lf 6510092321) (lf 6510092321)) (node (lf 35738356211759) (lf 8412616117599299239990) (lf 35738356211759) (lf 35738356211759)) (node (lf 7181459523) (lf 7010429355525432049672) (lf 7181459523) (lf 7181459523)) (node (lf 3424567) (lf 8191147093527231856678) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 548875) (lf 3342663) (lf 891813893100847152) (lf 548875)) (node (lf 3422871587) (lf 1117024658043895920) (lf 3422871587) (lf 3422871587)) (node (lf 175926223028256) (lf 1116992771199778870) (lf 175926223028256) (lf 175926223028256)) (node (lf 15369543845) (lf 6125012661583527231496) (lf 15369543845) (lf 15369543845))) (node (node (lf 80999653353768227677749252) (lf 3416479) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12416491657) (lf 1008892084881113116) (lf 12416491657) (lf 12416491657)) (node (lf 48933166964745) (lf 1008911878103760960) (lf 48933166964745) (lf 48933166964745)) (node (lf 1957999) (lf 5534689831825006821388) (lf 1957999) (lf 1957999))) (node (node (lf 10403111059) (lf 1080962874132037639) (lf 10403111059) (lf 10403111059)) (node (lf 62125695688749) (lf 900814491930394668) (lf 62125695688749) (lf 62125695688749)) (node (lf 1080987069898670280) (lf 136354072559706) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 8523800663) (lf 828753600833699860) (lf 8523800663) (lf 8523800663))) (node (node (lf 2214830093) (lf 15033524320) (lf 2214830093) (lf 2214830093)) (node (lf 105015777091735) (lf 123157382692916) (lf 105015777091735) (lf 105015777091735)) (node (lf 69825498701903) (lf 1080983765792981082) (lf 69825498701903) (lf 69825498701903)) (node (lf 3490073) (lf 891813891624452122) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1597587) (lf 3195229) (lf 891820490707484740) (lf 1597587)) (node (lf 55528894275619) (lf 7379508363183486566428) (lf 55528894275619) (lf 55528894275619)) (node (lf 9445602264933327044768) (lf 1026920779055136822) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 131407143526599) (lf 738665111585325064) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 647215) (lf 864776894657298443) (lf 647215) (lf 647215)) (node (lf 15772016811) (lf 1008892086894460956) (lf 15772016811) (lf 15772016811)) (node (lf 936859236700815496) (lf 123158724870216) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 69826438291503) (lf 6051207673089068548108) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 12147925125) (lf 1026920777309929483) (lf 12147925125) (lf 12147925125)) (node (lf 16174686381) (lf 8265123224305089069100) (lf 16174686381) (lf 16174686381)) (node (lf 1720516) (lf 15436071014) (lf 1720516) (lf 1720516)) (node (lf 140754200477880) (lf 999880487445659668) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 2214846491) (lf 1032203) (lf 2214846491) (lf 2214846491)) (node (lf 12953526455) (lf 8855419039062914973748) (lf 12953526455) (lf 12953526455)) (node (lf 122610177917086) (lf 1053967665586847844) (lf 122610177917086) (lf 122610177917086)) (node (lf 3162407) (lf 936849888300892192) (lf 3162407) (lf 3162407)))) (node (node (node (lf 10000375941) (lf 3408231) (lf 122058139484248) (lf 10000375941)) (node (lf 15369347237) (lf 8633895967397272535068) (lf 15369347237) (lf 15369347237)) (node (lf 8338874188302428700867) (lf 8486403099391829803072) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1876169) (lf 7674638242969750470664) (lf 1876169) (lf 1876169))) (node (node (lf 7600842271574581133446) (lf 819749693805658123) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 130303739125925) (lf 810742496698466348) (lf 130303739125925) (lf 130303739125925)) (node (lf 5436465223) (lf 8486484168583169130568) (lf 5436465223) (lf 5436465223)) (node (lf 62129856716849) (lf 7305676342096147333132) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 5972877333) (lf 105562176667712) (lf 5972877333) (lf 5972877333)) (node (lf 12148170915) (lf 1053936879261270060) (lf 12148170915) (lf 12148170915)) (node (lf 53332287348809) (lf 1053965465221333078) (lf 53332287348809) (lf 53332287348809)) (node (lf 1157561459784024256) (lf 7305703369191469744150) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 14966579355) (lf 1053962168632688730) (lf 14966579355) (lf 14966579355)) (node (lf 104465551409306) (lf 864791189785149494) (lf 104465551409306) (lf 104465551409306)) (node (lf 140752589668560) (lf 6272523563778688778248) (lf 140752589668560) (lf 140752589668560)) (node (lf 3178801) (lf 792723700276658212) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1122313) (lf 3482023) (lf 8781587036667273412678) (lf 1122313)) (node (lf 11745419427) (lf 8265042150715703230492) (lf 11745419427) (lf 11745419427)) (node (lf 56630687883331) (lf 1026926274868330560) (lf 56630687883331) (lf 56630687883331)) (node (lf 131407411962059) (lf 8781505937789120135176) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 10805715081) (lf 1116987274648551468) (lf 10805715081) (lf 10805715081)) (node (lf 3154468903) (lf 819749698637578284) (lf 3154468903) (lf 3154468903)) (node (lf 14966972615) (lf 9150666034429723279432) (lf 14966972615) (lf 14966972615)) (node (lf 811059) (lf 8191264172823892541452) (lf 811059) (lf 811059))) (node (node (lf 10404368998033136959498) (lf 1035937874518523976) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 101716973625493) (lf 8412580087702768582708) (lf 101716973625493) (lf 101716973625493)) (node (lf 122610245066955) (lf 136347898544214) (lf 122610245066955) (lf 122610245066955)) (node (lf 3326217) (lf 7674737329858134196246) (lf 3326217) (lf 3326217))) (node (node (lf 123708011454623) (lf 1053967664244621323) (lf 123708011454623) (lf 123708011454623)) (node (lf 69823350956063) (lf 9150485880549023481910) (lf 69823350956063) (lf 69823350956063)) (node (lf 15369789603) (lf 666607517547266056) (lf 15369789603) (lf 15369789603)) (node (lf 3350935) (lf 909828290939273254) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1138821) (lf 3195211) (lf 8191210149419573297200) (lf 1138821)) (node (lf 11208532131) (lf 7379472334386467536924) (lf 11208532131) (lf 11208532131)) (node (lf 141300197744825) (lf 8486484158687564480566) (lf 141300197744825) (lf 141300197744825)) (node (lf 61029808136231) (lf 693629115311538184) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 95118293082253) (lf 3441023) (lf 95118293082253) (lf 95118293082253)) (node (lf 1515697) (lf 1080949679992782876) (lf 1515697) (lf 1515697)) (node (lf 48933703852041) (lf 1026926276613275712) (lf 48933703852041) (lf 48933703852041)) (node (lf 62129856929839) (lf 6124985642184786214924) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 7748434236364146507923) (lf 900819990092513334) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 62125695672337) (lf 125355869110316) (lf 62125695672337) (lf 62125695672337)) (node (lf 8855446076609906933904) (lf 128657893703776) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 7986667575) (lf 7674638249566820237332) (lf 7986667575) (lf 7986667575))) (node (node (lf 88521223397517) (lf 15301959780) (lf 88521223397517) (lf 88521223397517)) (node (lf 105015642742935) (lf 131953475846196) (lf 105015642742935) (lf 105015642742935)) (node (lf 69825364418639) (lf 1026943868799320160) (lf 69825364418639) (lf 69825364418639)) (node (lf 3244315) (lf 7674737332057157451802) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1409359877) (lf 3277151) (lf 1071964475802632260) (lf 1409359877)) (node (lf 55528894275589) (lf 8264952078723155656732) (lf 55528894275589) (lf 55528894275589)) (node (lf 5033730115) (lf 1035927978309894198) (lf 5033730115) (lf 5033730115)) (node (lf 16711999717) (lf 828753600028393480) (lf 16711999717) (lf 16711999717))) (node (node (lf 1302673) (lf 10469212171) (lf 1302673) (lf 1302673)) (node (lf 26941055131685) (lf 1026906485403975708) (lf 26941055131685) (lf 26941055131685)) (node (lf 12175328513094792527882) (lf 131954818023496) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 132507192090855) (lf 7453160222693544607756) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 5838659603) (lf 1053942377691824182) (lf 5838659603) (lf 5838659603)) (node (lf 12953460881) (lf 8855419034664868462636) (lf 12953460881) (lf 12953460881)) (node (lf 52232775721043) (lf 136355548954736) (lf 52232775721043) (lf 52232775721043)) (node (lf 17181802684) (lf 8191048005539336503318) (lf 17181802684) (lf 17181802684))) (node (node (lf 2080595991) (lf 125353386082390) (lf 2080595991) (lf 2080595991)) (node (lf 136902151184565) (lf 8634085131775761973300) (lf 136902151184565) (lf 136902151184565)) (node (lf 6510338081) (lf 1053968765098475622) (lf 6510338081) (lf 6510338081)) (node (lf 3309863) (lf 7305793446681575456800) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13221666949) (lf 3359083) (lf 891817185730150462) (lf 13221666949)) (node (lf 99517413499013) (lf 105563585773596) (lf 99517413499013) (lf 99517413499013)) (node (lf 1459205866317692932) (lf 900825487046672448) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 2040009) (lf 882806691161735176) (lf 2040009) (lf 2040009))) (node (node (lf 3288473613) (lf 11543085063) (lf 3288473613) (lf 3288473613)) (node (lf 130303739076749) (lf 8855247897879028072492) (lf 130303739076749) (lf 130303739076749)) (node (lf 6375989323) (lf 8486511190180933402696) (lf 6375989323) (lf 6375989323)) (node (lf 202317723467824) (lf 7453277316283856453644) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 2214764553) (lf 1026926274868150283) (lf 2214764553) (lf 2214764553)) (node (lf 12282388627) (lf 100067638165556) (lf 12282388627) (lf 12282388627)) (node (lf 5973401673) (lf 1035953265466703958) (lf 5973401673) (lf 5973401673)) (node (lf 3227907) (lf 882806692101259286) (lf 3227907) (lf 3227907))) (node (node (lf 1318945) (lf 1026943867054456839) (lf 1318945) (lf 1318945)) (node (lf 1548445) (lf 8486367065097252634678) (lf 1548445) (lf 1548445)) (node (lf 140752589553824) (lf 7674476113383164837896) (lf 140752589553824) (lf 140752589553824)) (node (lf 3309873) (lf 891802892078989348) (lf 3309873) (lf 3309873)))) (node (node (node (lf 13490069641) (lf 3424627) (lf 999910174259609674) (lf 13490069641)) (node (lf 15503581351) (lf 8855337961075482624028) (lf 15503581351) (lf 15503581351)) (node (lf 98531217821735768159698950) (lf 105561572687936) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1071986469458690250) (lf 7453376393276635529224) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 14027071633) (lf 900818890580885556) (lf 14027071633) (lf 14027071633)) (node (lf 7449600047) (lf 8633941012189639344172) (lf 7449600047) (lf 7449600047)) (node (lf 62127843434569) (lf 15033172054) (lf 62127843434569) (lf 62127843434569)) (node (lf 2023635) (lf 1071933684510818316) (lf 2023635) (lf 2023635))) (node (node (lf 10537361555) (lf 1080973869248479243) (lf 10537361555) (lf 10537361555)) (node (lf 846776247694688404) (lf 864790092957876276) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 122060489244874) (lf 8855446081551400173658) (lf 122060489244874) (lf 122060489244874)) (node (lf 3260685) (lf 909809594007109654) (lf 3260685) (lf 3260685))) (node (node (lf 123708011454609) (lf 125353386295396) (lf 123708011454609) (lf 123708011454609)) (node (lf 11732696719070564040734) (lf 123157516910646) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 15772442819) (lf 6051207670890045292552) (lf 15772442819) (lf 15772442819)) (node (lf 3473729) (lf 1071957877524906022) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1138823) (lf 3211601) (lf 909823887658270768) (lf 1138823)) (node (lf 11476983971) (lf 8412490002516081475612) (lf 11476983971) (lf 11476983971)) (node (lf 106115557171361) (lf 8412724203990356328502) (lf 106115557171361) (lf 106115557171361)) (node (lf 13208400242012120989734) (lf 7674566185375712411656) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 774698310208405636) (lf 1138695) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1400875) (lf 8634058096983858167836) (lf 1400875) (lf 1400875)) (node (lf 13490512069) (lf 1035933475868033088) (lf 13490512069) (lf 13490512069)) (node (lf 69826572574799) (lf 7010429357724455305228) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 29139004465171) (lf 12214951990) (lf 29139004465171) (lf 29139004465171)) (node (lf 11216124835161333678096) (lf 136350985551916) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 5839151171) (lf 126459138850916) (lf 5839151171) (lf 5839151171)) (node (lf 136356019617974) (lf 101165002588180) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 103914654638229) (lf 16107233392) (lf 103914654638229) (lf 103914654638229)) (node (lf 7010591510958326464662) (lf 1008905279020646452) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 105785658223678075989245982) (lf 8855491120846208843872) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3391773) (lf 738678305724858400) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2483134469) (lf 3514795) (lf 999907981276201030) (lf 2483134469)) (node (lf 11611185315) (lf 7084369465202851627036) (lf 11611185315) (lf 11611185315)) (node (lf 13624713411) (lf 9150666024534118629430) (lf 13624713411) (lf 13624713411)) (node (lf 1974503) (lf 7674593206973476683784) (lf 1974503) (lf 1974503))) (node (node (lf 1433739) (lf 1026906486007955484) (lf 1433739) (lf 1433739)) (node (lf 1351106279510458404) (lf 1035913684658733084) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 129207314768067) (lf 1008916274136924232) (lf 129207314768067) (lf 129207314768067)) (node (lf 131407411994799) (lf 693631314334793740) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 84023517546408279781031942) (lf 1116992772206690358) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1466419) (lf 8486529189186280128556) (lf 1466419) (lf 1466419)) (node (lf 52232641470535) (lf 1026940568519524438) (lf 52232641470535) (lf 52232641470535)) (node (lf 1720444884563509310) (lf 6272631657866327261206) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 6375596055) (lf 131950455947350) (lf 6375596055) (lf 6375596055)) (node (lf 12819341483) (lf 8855473082258443518004) (lf 12819341483) (lf 12819341483)) (node (lf 6510288929) (lf 9150666053121420951658) (lf 6510288929) (lf 6510288929)) (node (lf 3244331) (lf 891800693055733792) (lf 3244331) (lf 3244331)))) (node (node (node (lf 73735) (lf 3539307) (lf 999903577189843006) (lf 73735)) (node (lf 8412526040113556504708) (lf 8412580074508629049372) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13490495621) (lf 125357211287616) (lf 13490495621) (lf 13490495621)) (node (lf 1630363545429098570) (lf 101164197281800) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 5435957257) (lf 94567060389932) (lf 5435957257) (lf 5435957257)) (node (lf 8707709976289488486540) (lf 100067101294636) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 7449862223) (lf 9150611991234194735176) (lf 7449862223) (lf 7449862223)) (node (lf 132507057660081) (lf 101164465717260) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1261025489326342152) (lf 1080969471201902599) (lf 1261025489326342152) (lf 1261025489326342152)) (node (lf 29140480991253) (lf 8633895980591412068404) (lf 29140480991253) (lf 29140480991253)) (node (lf 8120967257) (lf 1053968763756265558) (lf 8120967257) (lf 8120967257)) (node (lf 3449251) (lf 999900282413105174) (lf 3449251) (lf 3449251))) (node (node (lf 4362346525) (lf 1053965465221333003) (lf 4362346525) (lf 4362346525)) (node (lf 12685058221) (lf 864791192469504054) (lf 12685058221) (lf 12685058221)) (node (lf 6778806339) (lf 5903624711100845686792) (lf 6778806339) (lf 6778806339)) (node (lf 3473717) (lf 999889283538681892) (lf 3473717) (lf 3473717)))) (node (node (node (lf 221195) (lf 3408249) (lf 221195) (lf 221195)) (node (lf 11879637157) (lf 123155772080156) (lf 11879637157) (lf 11879637157)) (node (lf 1035941177416278150) (lf 8634058116775067467840) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1071985919098699946) (lf 8781541966586139164680) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1812127763) (lf 981883684142137396) (lf 1812127763) (lf 1812127763)) (node (lf 11745452199) (lf 109962706092076) (lf 11745452199) (lf 11745452199)) (node (lf 12396716465226540187664) (lf 16107044950) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 1728691) (lf 7010438369321756573716) (lf 1728691) (lf 1728691))) (node (node (lf 14698111123) (lf 1138774) (lf 14698111123) (lf 14698111123)) (node (lf 34638307581975) (lf 8265042163909842763828) (lf 34638307581975) (lf 34638307581975)) (node (lf 794715) (lf 8634103167064992415834) (lf 794715) (lf 794715)) (node (lf 3211535) (lf 1071939182068957206) (lf 3211535) (lf 3211535))) (node (node (lf 8265006124671624773776) (lf 1080990363466727526) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 106115691372719) (lf 131953610063926) (lf 106115691372719) (lf 106115691372719)) (node (lf 195719848542276) (lf 7010438362724686807048) (lf 195719848542276) (lf 195719848542276)) (node (lf 3195205) (lf 891803991590617126) (lf 3195205) (lf 3195205)))))) (node (node (node (node (node (lf 548869) (lf 3227975) (lf 792726998811541546) (lf 548869)) (node (lf 2885984291) (lf 1117021359777448042) (lf 2885984291) (lf 2885984291)) (node (lf 1581121) (lf 1026920777310191670) (lf 1581121) (lf 1581121)) (node (lf 15369789637) (lf 675614716802023432) (lf 15369789637) (lf 15369789637))) (node (node (lf 1400971) (lf 3539321) (lf 1400971) (lf 1400971)) (node (lf 1515687) (lf 136349911810076) (lf 1515687) (lf 1515687)) (node (lf 40136939708425) (lf 8634085138372831739968) (lf 40136939708425) (lf 40136939708425)) (node (lf 16175177901) (lf 8781587002582412951560) (lf 16175177901) (lf 16175177901))) (node (node (lf 10403094675) (lf 1026919680147488820) (lf 10403094675) (lf 10403094675)) (node (lf 16040583343) (lf 8486403088396713525292) (lf 16040583343) (lf 16040583343)) (node (lf 132506252353737) (lf 126458467762266) (lf 132506252353737) (lf 132506252353737)) (node (lf 8121147479) (lf 720657310145576980) (lf 8121147479) (lf 8121147479))) (node (node (lf 1946378253) (lf 15033171975) (lf 1946378253) (lf 1946378253)) (node (lf 11437512784544503480342) (lf 900818889976905780) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 53332690034775) (lf 8855491117547673960538) (lf 53332690034775) (lf 53332690034775)) (node (lf 3522835) (lf 7453250302382673575962) (lf 3522835) (lf 3522835)))) (node (node (node (lf 1335435) (lf 3359067) (lf 891817192172601406) (lf 1335435)) (node (lf 1351717) (lf 774704906270769180) (lf 1351717) (lf 1351717)) (node (lf 9445602264933595545776) (lf 8486529194683838267446) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 16040911015) (lf 7305649318299359805448) (lf 16040911015) (lf 16040911015))) (node (node (lf 385035) (lf 9060728843) (lf 385035) (lf 385035)) (node (lf 11611234467) (lf 8634085118581622439964) (lf 11611234467) (lf 11611234467)) (node (lf 114912455598217) (lf 1080969472141819968) (lf 114912455598217) (lf 114912455598217)) (node (lf 69826438324303) (lf 666609716570521612) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 99516339626117) (lf 1008906378532012043) (lf 99516339626117) (lf 99516339626117)) (node (lf 132504104607919) (lf 1053936877918928940) (lf 132504104607919) (lf 132504104607919)) (node (lf 14698569923) (lf 128658296356966) (lf 14698569923) (lf 14698569923)) (node (lf 25233924184) (lf 7674737328758622568468) (lf 25233924184) (lf 25233924184))) (node (node (lf 846763051944411276) (lf 16643981323) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 9076653868811560468630) (lf 8265123228703135580212) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123160269373598) (lf 8855473108646722584676) (lf 123160269373598) (lf 123160269373598)) (node (lf 3195173) (lf 792721501253402656) (lf 3195173) (lf 3195173)))) (node (node (node (lf 10000343173) (lf 3506533) (lf 114361558040656) (lf 10000343173)) (node (lf 125906229436579) (lf 8264961085922410414108) (lf 125906229436579) (lf 125906229436579)) (node (lf 15235342531) (lf 8043681241621995257920) (lf 15235342531) (lf 15235342531)) (node (lf 1974501) (lf 7010555456314998652936) (lf 1974501) (lf 1974501))) (node (node (lf 1433759) (lf 1080949679992307723) (lf 1433759) (lf 1433759)) (node (lf 97318390292621) (lf 1080949680932519964) (lf 97318390292621) (lf 97318390292621)) (node (lf 8634058124478159274122) (lf 1117002666804428872) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1080995317645164718) (lf 8781388846397831544844) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 819742003734659206) (lf 12886007872) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 3691405331) (lf 9150620983040286703660) (lf 3691405331) (lf 3691405331)) (node (lf 103367511405016791359471638) (lf 119855223881814) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 17248952545) (lf 747680007421476886) (lf 17248952545) (lf 17248952545))) (node (node (lf 14966595743) (lf 1008926169741606919) (lf 14966595743) (lf 14966595743)) (node (lf 104466222563482) (lf 1080962875072053300) (lf 104466222563482) (lf 104466222563482)) (node (lf 123710025113761) (lf 5534653800828964536328) (lf 123710025113761) (lf 123710025113761)) (node (lf 3440941) (lf 7305676355290286866468) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1237127) (lf 3408241) (lf 909835982286176326) (lf 1237127)) (node (lf 10847144907794593103878) (lf 864776898818342940) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 47834058006599) (lf 12885934144) (lf 47834058006599) (lf 47834058006599)) (node (lf 131407546245291) (lf 7674701293364533772296) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 10805715085) (lf 1008900883859898412) (lf 10805715085) (lf 10805715085)) (node (lf 3288719399) (lf 8633895976193365557292) (lf 3288719399) (lf 3288719399)) (node (lf 13893198023) (lf 8855491107652069310536) (lf 13893198023) (lf 13893198023)) (node (lf 974947) (lf 891789697939456012) (lf 974947) (lf 974947))) (node (node (lf 1269787) (lf 1008916274136809479) (lf 1269787) (lf 1269787)) (node (lf 101716973740181) (lf 864790090273521716) (lf 101716973740181) (lf 101716973740181)) (node (lf 6107521051) (lf 128651317035094) (lf 6107521051) (lf 6107521051)) (node (lf 3178761) (lf 7305793441184017317910) (lf 3178761) (lf 3178761))) (node (node (lf 87046201075363972919820304) (lf 123154363039840) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 35738356211743) (lf 8486403093894271664182) (lf 35738356211743) (lf 35738356211743)) (node (lf 15504023779) (lf 7231790284410349322248) (lf 15504023779) (lf 15504023779)) (node (lf 3522871) (lf 855785095410728998) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 548899) (lf 3457353) (lf 936849889374634032) (lf 548899)) (node (lf 6644097059) (lf 136348502573176) (lf 6644097059) (lf 6644097059)) (node (lf 1441187619047604256) (lf 100064014549046) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 130307497435301) (lf 828747002958528520) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 9887580933094851559428) (lf 3359103) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1515685) (lf 1026906483659030556) (lf 1515685) (lf 1515685)) (node (lf 48933703852101) (lf 8486529200181396406336) (lf 48933703852101) (lf 48933703852101)) (node (lf 62129856929895) (lf 5682263784414951669772) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 12013723795) (lf 1080962874132037643) (lf 12013723795) (lf 12013723795)) (node (lf 62126769446959) (lf 11543429164) (lf 62126769446959) (lf 62126769446959)) (node (lf 1008921229322158224) (lf 14630764634) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 8523800631) (lf 7674593213570546450452) (lf 8523800631) (lf 8523800631))) (node (node (lf 1946329101) (lf 15301640199) (lf 1946329101) (lf 1946329101)) (node (lf 135802505339063) (lf 125356405981236) (lf 135802505339063) (lf 135802505339063)) (node (lf 69825498701855) (lf 1117012562812010586) (lf 69825498701855) (lf 69825498701855)) (node (lf 3522841) (lf 936849887898239002) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1597603) (lf 3277149) (lf 936856486981271620) (lf 1597603)) (node (lf 29140078338053) (lf 98966515908636) (lf 29140078338053) (lf 29140078338053)) (node (lf 9445602263833815416992) (lf 8634112154473037873206) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 135805726941383) (lf 8191093033839028895752) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 81605370723245044590002182) (lf 900805696441352220) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 15771984035) (lf 8486529180390187106332) (lf 15771984035) (lf 15771984035)) (node (lf 1663051) (lf 125357748158536) (lf 1663051) (lf 1663051)) (node (lf 110620845065368920025317422) (lf 6272568601973985820684) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 810733704834072708) (lf 1035927978913873974) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 106114751766673) (lf 8412697176895033917484) (lf 106114751766673) (lf 106114751766673)) (node (lf 1720468) (lf 131957099724906) (lf 1720468) (lf 1720468)) (node (lf 2105581) (lf 7010456384819777716246) (lf 2105581) (lf 2105581))) (node (node (lf 2214846487) (lf 1138814) (lf 2214846487) (lf 2214846487)) (node (lf 136902151184567) (lf 981883683269722164) (lf 136902151184567) (lf 136902151184567)) (node (lf 1843297) (lf 1080989263351119972) (lf 1843297) (lf 1843297)) (node (lf 3211559) (lf 101165807894560) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11074117765) (lf 3424615) (lf 130854232637528) (lf 11074117765)) (node (lf 12148056197) (lf 8855256896282189807644) (lf 12148056197) (lf 12148056197)) (node (lf 1613893) (lf 8633977051981774651456) (lf 1613893) (lf 1613893)) (node (lf 16712081609) (lf 792708307113869320) (lf 16712081609) (lf 16712081609))) (node (node (lf 1187857) (lf 900814488306286599) (lf 1187857) (lf 1187857)) (node (lf 130303739125901) (lf 8043591158634331406380) (lf 130303739125901) (lf 130303739125901)) (node (lf 6376005711) (lf 8855419050058031251528) (lf 6376005711) (lf 6376005711)) (node (lf 202317723713616) (lf 7453250294686092181516) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 2214780937) (lf 981890281211904064) (lf 2214780937) (lf 2214780937)) (node (lf 12148170899) (lf 9150666019036560490540) (lf 12148170899) (lf 12148170899)) (node (lf 66526963769431) (lf 1080987063388209238) (lf 66526963769431) (lf 66526963769431)) (node (lf 3162371) (lf 792716003695263766) (lf 3162371) (lf 3162371))) (node (node (lf 12819095703) (lf 1080983766665396314) (lf 12819095703) (lf 12819095703)) (node (lf 1581245) (lf 8043645207327418089526) (lf 1581245) (lf 1581245)) (node (lf 123709957996704) (lf 6493884492663606050824) (lf 123709957996704) (lf 123709957996704)) (node (lf 3211569) (lf 936849888569327652) (lf 3211569) (lf 3211569)))) (node (node (node (lf 4899020805) (lf 3539313) (lf 999907975236354118) (lf 4899020805)) (node (lf 12282290339) (lf 8412616103305648078876) (lf 12282290339) (lf 12282290339)) (node (lf 56630687948871) (lf 1035933474257289280) (lf 56630687948871) (lf 56630687948871)) (node (lf 131407411962027) (lf 7305793433487435923464) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 11879456905) (lf 94567060717612) (lf 11879456905) (lf 11879456905)) (node (lf 4228243499) (lf 7379562415175108132908) (lf 4228243499) (lf 4228243499)) (node (lf 16040714439) (lf 1080973870188331080) (lf 16040714439) (lf 16040714439)) (node (lf 679987) (lf 8781559983183671934988) (lf 679987) (lf 679987))) (node (node (lf 87421711769747) (lf 1053952273028038728) (lf 87421711769747) (lf 87421711769747)) (node (lf 103915996881045) (lf 8486367063997741006900) (lf 103915996881045) (lf 103915996881045)) (node (lf 122610245066907) (lf 8412724223781565628506) (lf 122610245066907) (lf 122610245066907)) (node (lf 3178765) (lf 891795195497594902) (lf 3178765) (lf 3178765))) (node (node (lf 106113677893777) (lf 1080989263955099748) (lf 106113677893777) (lf 106113677893777)) (node (lf 69823216672815) (lf 900819989488533558) (lf 69823216672815) (lf 69823216672815)) (node (lf 15772475619) (lf 8191020976244990836744) (lf 15772475619) (lf 15772475619)) (node (lf 3375425) (lf 936849888703545382) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1204357) (lf 3244363) (lf 891809489148756016) (lf 1204357)) (node (lf 11476967587) (lf 94568469331996) (lf 11476967587) (lf 11476967587)) (node (lf 106115691323553) (lf 8634058111277509328950) (lf 106115691323553) (lf 106115691323553)) (node (lf 13208400242012121219142) (lf 828750301493461000) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 95118293049477) (lf 3473791) (lf 95118293049477) (lf 95118293049477)) (node (lf 1450121) (lf 8265123215508996046876) (lf 1450121) (lf 1450121)) (node (lf 12101460473106039095364) (lf 8634112159970596012096) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 69826572574823) (lf 6272559594774731063308) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1220629) (lf 900819985864507403) (lf 1220629) (lf 1220629)) (node (lf 62126769446929) (lf 126455380754476) (lf 62126769446929) (lf 62126769446929)) (node (lf 1080987069898621072) (lf 131956428636256) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 16712130791) (lf 792714904183635988) (lf 16712130791) (lf 16712130791))) (node (node (lf 103914654638235) (lf 15435874315) (lf 103914654638235) (lf 103914654638235)) (node (lf 135802505322663) (lf 136351522422836) (lf 135802505322663) (lf 135802505322663)) (node (lf 69825364418591) (lf 8634112177562782056544) (lf 69825364418591) (lf 69825364418591)) (node (lf 3277083) (lf 891797394520850458) (lf 3277083) (lf 3277083)))) (node (node (node (lf 2483101701) (lf 3318163) (lf 909835988728627270) (lf 2483101701)) (node (lf 10773132750418740527108) (lf 8412526031313100505116) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 5570601027) (lf 8855491097756464660534) (lf 5570601027) (lf 5570601027)) (node (lf 1892581) (lf 7231871349203642138632) (lf 1892581) (lf 1892581))) (node (node (lf 1433745) (lf 85770967367708) (lf 1433745) (lf 1433745)) (node (lf 26941055131661) (lf 8634112140179386712092) (lf 26941055131661) (lf 26941055131661)) (node (lf 99740291233317385788735498) (lf 136352864600136) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 132507192090831) (lf 675616915825278988) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 3691241495) (lf 1080963975187660854) (lf 3691241495) (lf 3691241495)) (node (lf 16174817457) (lf 9150566939844758159404) (lf 16174817457) (lf 16174817457)) (node (lf 52232775721031) (lf 16107159664) (lf 52232775721031) (lf 52232775721031)) (node (lf 69826438225983) (lf 828750302432985110) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 4228112411) (lf 125351037157387) (lf 4228112411) (lf 4228112411)) (node (lf 16711622837) (lf 8855446060660679245876) (lf 16711622837) (lf 16711622837)) (node (lf 53332690018385) (lf 9150666050922397696102) (lf 53332690018385) (lf 53332690018385)) (node (lf 3326247) (lf 7674728328156437577760) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13221798021) (lf 3391851) (lf 8191246185913173721150) (lf 13221798021)) (node (lf 125906229502117) (lf 864776896133988380) (lf 125906229502117) (lf 125906229502117)) (node (lf 13490495683) (lf 12885606464) (lf 13490495683) (lf 13490495683)) (node (lf 1117024664420122824) (lf 891813890416492552) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 5435957261) (lf 11543830572) (lf 5435957261) (lf 5435957261)) (node (lf 6936768500368374268044) (lf 810742499382820908) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 7449731147) (lf 8634085142770878251080) (lf 7449731147) (lf 7449731147)) (node (lf 16175194349) (lf 7674638245168773726220) (lf 16175194349) (lf 16175194349))) (node (node (lf 5972959253) (lf 1035933474257108999) (lf 5972959253) (lf 5972959253)) (node (lf 1466531) (lf 819754093999734836) (lf 1466531) (lf 1466531)) (node (lf 8120901719) (lf 1053967664244621398) (lf 8120901719) (lf 8120901719)) (node (lf 3293443) (lf 891813891356016662) (lf 3293443) (lf 3293443))) (node (node (lf 2214846493) (lf 1026943869403299936) (lf 2214846493) (lf 2214846493)) (node (lf 12953559221) (lf 8633941017687197483062) (lf 12953559221) (lf 12953559221)) (node (lf 1859683) (lf 630578720528236552) (lf 1859683) (lf 1859683)) (node (lf 3375413) (lf 8781541981979301953572) (lf 3375413) (lf 3375413)))) (node (node (node (lf 900799099506311300) (lf 3539315) (lf 999913472794493008) (lf 900799099506311300)) (node (lf 15503646887) (lf 900805695837372444) (lf 15503646887) (lf 15503646887)) (node (lf 927851487757353094) (lf 8265123235300205346880) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 1071986469458690218) (lf 7674737322161552801800) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 14027202705) (lf 12080021511) (lf 14027202705) (lf 14027202705)) (node (lf 11879702699) (lf 8855301941074556616748) (lf 11879702699) (lf 11879702699)) (node (lf 62128917192777) (lf 15301640278) (lf 62128917192777) (lf 62128917192777)) (node (lf 2023603) (lf 5903633724897170210836) (lf 2023603) (lf 2023603))) (node (node (lf 120407060603027) (lf 1117002667811340360) (lf 120407060603027) (lf 120407060603027)) (node (lf 846777897163456660) (lf 109963242962996) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 122060489244826) (lf 9150593986731289870426) (lf 122060489244826) (lf 122060489244826)) (node (lf 3293453) (lf 936831191771381782) (lf 3293453) (lf 3293453))) (node (node (lf 864779649745649808) (lf 125352782102539) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 12953575607) (lf 125356540198966) (lf 12953575607) (lf 12953575607)) (node (lf 15772442787) (lf 6124994647185017716744) (lf 15772442787) (lf 15772442787)) (node (lf 3522881) (lf 7305793449980110340134) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1204359) (lf 3244369) (lf 936845485422542896) (lf 1204359)) (node (lf 12013854883) (lf 8486276978811053899804) (lf 12013854883) (lf 12013854883)) (node (lf 106115557105825) (lf 8486511180285328752694) (lf 106115557105825) (lf 106115557105825)) (node (lf 16040911075) (lf 720650713075810312) (lf 16040911075) (lf 16040911075))) (node (node (lf 774704907479523466) (lf 9060401163) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 10994466657705893576714) (lf 8855419025868775440412) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 110514274869385) (lf 8855491103254022799424) (lf 110514274869385) (lf 110514274869385)) (node (lf 69826572574767) (lf 7231790286609372577804) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 3557007381) (lf 100064618528822) (lf 3557007381) (lf 3557007381)) (node (lf 11879702701) (lf 11543756844) (lf 11879702701) (lf 11879702701)) (node (lf 5839151123) (lf 128658162139236) (lf 5839151123) (lf 5839151123)) (node (lf 2039929) (lf 999900282278887444) (lf 2039929) (lf 2039929))) (node (node (lf 103914654638221) (lf 16107044875) (lf 103914654638221) (lf 103914654638221)) (node (lf 9076653869361651925158) (lf 1026919677798563892) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123710025195727) (lf 9150639026026098540640) (lf 123710025195727) (lf 123710025195727)) (node (lf 3440925) (lf 828753601639006240) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4630618117) (lf 3375461) (lf 1071965575314260038) (lf 4630618117)) (node (lf 12148056227) (lf 7379517370382741323804) (lf 12148056227) (lf 12148056227)) (node (lf 14161584323) (lf 1080963974583681078) (lf 14161584323) (lf 14161584323)) (node (lf 2040039) (lf 747672310840082440) (lf 2040039) (lf 2040039))) (node (node (lf 1695883) (lf 1026906483658555403) (lf 1695883) (lf 1695883)) (node (lf 1351106279510458380) (lf 8855491083462813499420) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 981897982089117834) (lf 1026930672914841672) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1080995317913796814) (lf 7453205258689818394636) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 819742003734659206) (lf 100064014286855) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 3691421747) (lf 8634103141776224976940) (lf 3691421747) (lf 3691421747)) (node (lf 47834326425623) (lf 1035947767908483158) (lf 47834326425623) (lf 47834326425623)) (node (lf 1720444884026638398) (lf 6493992586751244533782) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 6375858207) (lf 131948912230411) (lf 6375858207) (lf 6375858207)) (node (lf 12819259563) (lf 1035926878798266420) (lf 12819259563) (lf 12819259563)) (node (lf 6510223393) (lf 1080992561886003306) (lf 6510223393) (lf 6510223393)) (node (lf 3260715) (lf 936836689329520672) (lf 3260715) (lf 3260715)))) (node (node (node (lf 188423) (lf 3285391) (lf 7674737355146901635140) (lf 188423)) (node (lf 1368103) (lf 8486367050803601473564) (lf 1368103) (lf 1368103)) (node (lf 15369543813) (lf 126456722931776) (lf 15369543813) (lf 15369543813)) (node (lf 1630363545429098538) (lf 999900281473581064) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 3288604689) (lf 981879282806915079) (lf 3288604689) (lf 3288604689)) (node (lf 8707709974640019669132) (lf 819749695953223724) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14027448523) (lf 1026930674659786824) (lf 14027448523) (lf 14027448523)) (node (lf 17248952529) (lf 1071957875780075532) (lf 17248952529) (lf 17248952529))) (node (node (lf 1261056276323024916) (lf 105561572507655) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 169328347856932) (lf 8855256909476329340980) (lf 169328347856932) (lf 169328347856932)) (node (lf 8120901705) (lf 1080990361923141718) (lf 8120901705) (lf 8120901705)) (node (lf 3482023) (lf 1071957876451164182) (lf 3482023) (lf 3482023))) (node (node (lf 6509830173) (lf 1080987064931844192) (lf 6509830173) (lf 6509830173)) (node (lf 12685058205) (lf 109963377180726) (lf 12685058205) (lf 12685058205)) (node (lf 7181492323) (lf 6124985639985762959368) (lf 7181492323) (lf 7181492323)) (node (lf 3522869) (lf 828755801064947750) (lf 3522869) (lf 3522869)))) (node (node (node (lf 352267) (lf 3424633) (lf 352267) (lf 352267)) (node (lf 12416508069) (lf 125354795368476) (lf 12416508069) (lf 12416508069)) (node (lf 1035941177349128326) (lf 8855419045659984740416) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16175177963) (lf 7674755336560062316552) (lf 16175177963) (lf 16175177963))) (node (node (lf 3422740499) (lf 1008905279020367879) (lf 3422740499) (lf 3422740499)) (node (lf 12819226795) (lf 900814489246040108) (lf 12819226795) (lf 12819226795)) (node (lf 12396716473473078771728) (lf 16643981398) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 135255098540210) (lf 7305586274501646270484) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 8043492070650799079562) (lf 14630469639) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 11437260579116744491030) (lf 8412616116499787612212) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 745501) (lf 8855464095949909688410) (lf 745501) (lf 745501)) (node (lf 3244303) (lf 720660608680460314) (lf 3244303) (lf 3244303))) (node (node (lf 1008911880453079184) (lf 1117019160485757030) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 106115691372703) (lf 136351656640566) (lf 106115691372703) (lf 106115691372703)) (node (lf 195719848542244) (lf 7231799291609604079624) (lf 195719848542244) (lf 195719848542244)) (node (lf 3227973) (lf 909818390100131878) (lf 3227973) (lf 3227973)))))))
set_option maxRecDepth 524288 in
private def p32417 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2042428c86d10b5212e4368850901f21b4407484590da2112415c891105520e64488854906f224442547ed8fda218a41ac7ed107120863f6882090031fb4400482f906e21823d5c8370f551e1e42f8786905b217c41a47a390be1e8a3adc88b0eb51d4e44587528ffb222c3fe47a791161e9a378c8770de120ae43886f08b0720ac2c14787905e160a3adc82d0b05040e3c3810280231d6c00847578eae00423aac75500211d4e3a98010a1f7018487d47fb810e1fea854c0f5215112fe04484be8143020c05044c181121302262c089098909ee034827a8563021c158447980d611e20a2c0670289051e033814680ef019403b40998106026204fc083013d050e03381428283019c0a04113810a044a0bfc08502fd11ee035847a88fb01ac23e50ad888642b2840c0692101026e0cd809aa31b17ac226518b838604fe033813ea31317d401847c990da1f228c3c04d2219461608281110a5d460e17480df08120c6288bc10f07991eee88b87baa3030114072910c8137020c073809aa2ff1834230514da29a0fd223fc06b08fd45f615d82368fd703d4288442d906e1faa212c42d0e6210928bdc58b164120663f688188f2322243c8517980f6035415d803d011945de08380308f731ee415144a78096129a3e6c3010d9102be05786cd0f99099e03082668f031e040575175808a0394887517381ee138c0665111a22202428b8c325019945be36684fc9007200c3b3516d8f2620128b5c61710e621323bec0af102a1df2889d113015d43ee17690fa902b222c40a5169810e0bdc066477b80ba02bc3bd88890ece01c40029150a2cf0ccc066516581e607e22cec7370b39131e04484c6a2c306dc03e91608987022427484c2a2c7138c2d6516181fa0df409e515f806602428adc4cb00ba10e48ad515d80ba456e2458472a2b3444404647858f0a02ba8abc73707e94556057877b11121d9c03851538ef602ba3e6c7cd0639454687e8266a29b45340574873911a21cc378514f8ed61f42889d11304d545363c087e990be1fa2883c011015e441c3a947c1906e1f023ffc8790ffd20363f6880ca2234444057514b8efa02ba884c0af221205a28a4d14508210a7e03f829ea28f20843f68778a28b21fc3f951438e061c8a8a0c4a10a2121fe440887e8f071e0c057513f82920d8289ec1170a5d44ee13e839ea27343a41af51378e1a162c39e486b81ce21aa447c891111e43ba89ac4e50199287e0728a1e8f7302bc88387ba8f6322243dc478990f21ec23b5c8790ed504f602f80af0f1204f2899d0e90e4544c63dd9117063542ce02390b2a1d743ac391477191161dc287bd0f706350276041809ca25f20fc3b2c765111e1cf2896d08b107d44ae227852ca253222c3dd5113a2261ec2893c1f3085d0276075809ca23f018488f51258112130a888c77b11121dba50fc083008a02623daca1f147208c455747ad808a011c0d347598112137c26147518f5a1ed43a887590ece202c888477f8efe02ba888d11100e1201e43c8806a24712a429651218f6a20dc405511f8416099a88ec4390a8211d288dc08d063244663b8911791161f3a88ac08909be03323c4c789222721e43bf47d58eb21f52888c00708e5443e041809c90d7020c0cd886aa1eb02bc87a87668f2f217c3cb510d8106026a882d1050f59442e44487ac8f27222c3c948039112200a884c793220f222c3be413f820a04fa882c8890ecd42ae04490aaa2071d643da510183e6174a87fc89310af223442b50fd8f6a02bc3ac8782a1f7082c13250f9863243de05787cd8f9a43d6444877a90d7013404c475f8ebe21aa879c70321ce1cea878c45b0a59423e27685ac8fcf1c0c84747638ec61f9a873d0e7111d43be381873ca1db1c94875c36121d321f43ecc88d0fb11d7643f875d0fe6102a873c76510f61c92872c3090815438e388846b0a8543861a48372a1bf045c1b050dd8e321d141d7872ca1b71c0c3924219843200c286cc70f0e791f8644887e08fb71f6c206875d0fe5435e44788910fad435619f836090eb04ec1c1478d90ea1bc23b0c7610f19209e4488826a1a707cc2ea50d18eba1f941c148239122208a867c3c707920d5c158433991021f6a193c339064e0332866c7150aa2432e09d8544a1930c5c0f184108ff70bf4158474f88aa00443fd88890e9d431e39c86cf0a2f223c44888648a1b143405c8516a18b1c3c1f48380a1870f1c1e590c1810e085c17f82b0a143110c85050bf8112139c22184c6a17b0ecc85dc3d706e142e61e983caa16f0f6439a50b5817203240fc447780d611da859c06501da01da310c6210c521bfa858c3d106960dc2857c0bf018a00c210cc21904361bfa856c06b09ce11da855c4e9098d20c627880cc89ff132c27f4201911220c20fdc201016a07ea854c5c709c61452853c41f214b03cc19d50a385f61b1a850c08909ce12fa2e5c5cb0e6942762e287348b4f022421e909c8b47169c06485a2a13f071c2e384e30b51129e03280f1094e01da84ec4df097d426e12d8247006142661f08734a12f0f6c39a50958e4617fc849c87d1083223442050918a061424066508f8e461cec846c87b2117224444750898e0e155c3924113822605fa843c7090e49421629185250061420e18986d4a103087417e827aa0ff0c4c15e507d89ee346283dc46b092d) (ReplayFast.packedGroup 6 0x14c23ffc4cb096611543ff8816a5bf13bc23c52dd817202dc36452db887a12fa96cc3d50e694b5e2b4816ca2af06fc17a9156a5ab017c0de8782a5a7112c37f52d1816602c421e805500614b3e8ed8726a59b0eb421452cb82820e9a91bc3cf246d4b26011801323fe1182963c87d108217f2962c3cf0e694b0e3828720a16f1d2c85b52c18e324afe1d8872ca57b1bb41b152bb8bb617f295cd2b9108a17fc37386ed0e4643a41b152b98fba220c1b192b78dd21c8a95ac65d21fe1ce2959c339107a483c1b052b1869e04941ba52af8d1e177c32e52ad87d21032955c0510141467e0448087233d4aa621392a786121b42952c83d10d1484e9098848a5471f641b152a18106021c344825705bd4a7e12482d6a53b208c2a2529b811202142bc52998dea1cb294bd08b0e754a563428734a52719ec33e867f0d8d4a46346873aa51f14648955281908a1f72198c3d90106021c1989280a51b0cfc08f8360a517020c04281a6a50f0f6c0418085250d1ac626b86b1105e1e0a944c5db0bfd4a1e0f981a490eb1c5443a528581120214941c5210af5187e30f86fea5031a1c16e527f8e1249fa868d0d1112949fe1c187250ec6221a93ec083010a0692916c78d1129088e1ec922c8443088411186fea4f701fc1728782a4f302741f0910ca4ef135c21c861508e949d617881bf0efd49ce1028236a4e3013407482c7221d49be385873aa4db03cc0e280cca4d703cc934c1c70199499e277847ca4cb012403b488f911e21ea931c60524c3424c391525f8bb6180a92ed24b019a02141e5525ba392197a92cc6d124af1d7c4415255a3b6421a746cea702a63a32929c4bf0cf90e1e07a80e71d490dfe1bf86e9070d49462b484b2a49f12542488f68a49b0be42024169836a05a288cc03d2231492e04382ff019949263a98768a48f015c01852458be21c6c37f47bb85ca0c643dd829ea2330aec04891190635490e0e4810d028d4906276847ca47f0d241ef8372a47b197c91dc3e3053a0f1291cc3c1234948de1fb923586a20f128b9c42f22e61752919c5d90bfd48c630c922f906e20fa916c329085d48ae1db8372a45309241b852278e8a1cd2912c6910e75488e17f8404a443167c260521f8a4214b290ec67f0e69486e3448734a4331bd4296521781ea07fa90ac7410e69484e3ef835ea42307542e8520f8dda17f2906c34b079515ae2c8856aa4171484298520980f601fc8ea52078a4214ba902c45b0a65480e3a585cca4031d1c39a51ff8e8e141c2ea51fd867e0fa41c151fb87ae1cd28fcc3d706e547de41c87c2a3eb0aac85c46618d2219828f9c5e90ce947c60f98428a3df05e42bb51ed8e920cdc21751eb8ffa20728f4c87d0e49479e3a48734a3cb04a429851e38bda17ac01851e18a4215d28b3c08100fe1982191c32322cd477e1e98734a3bb1c948edd145081947660f881eb0199475e0958374a3ab0c4c15f51d38f960b028e8c2ab0ced473e15583c4a39b085c15851cb810201fc7c951c990fe21628e3c329084d471643f8724a387138c28580cc9f27176c331480b80c2202c40391030efe002c1334f3580a24432797cf2f036a470a797cf351e5e06f47c94f35837606dc0df8f3483fb03d40fe51c3837206dc7b24ed781ba034406d8ed69cdb11cc401c80300e1391e7368e4705ea39428e0c5ef0ce946fe3c1842d07e539b617582e91cd915be2b78112a32b1a048ca42a1856a081c15051bd819614428ddc051221d46260e281fe8c5f17dc8c4462d8c5a18bc37f4447888e111437f51b9901a11c28dbc07f05de44223dcc07f05de1ee28dac34906e146ce276847ea363133c40951af8b8e07fa8d2c40507aa46928d6c329143d1b8e37186dd0e6946ae2b0816c83fb171c0fe416981fa05a28d4c1b702d1469e20291a586a20f2a8d1c3fb019945ce17c81d322e520c60e98830a3431b1c362919f8bde19ea8cec5c109f5466e2198470a3331adc066519789e20b6a418c307106146562f4867aa32713b423b519189c211da8c7c35f0fb21fc420546df8dbe1b6c39a42d58af616b2169c2d505a61cd28b0c02f08c1457e015825c81330acc04c515d8ed601c28a9c43b08f144c641587d685b70c1c363413f839e04fa16bc2db0e660b5a150c2e522620a828a8c81b09f54476073910ea2371a0c16e51138fee103221fc441087e1bfa888c1b9102522461838404911b1f843eb488b85ce21c606a803d057621c2444c0f50a1d02660c080988137013404d43a58f1209921cec39d0dee0e92440c26b10f34484239487786f2082c87d87af22520a8a438c07b223521b603d911090c701848a8486180c2444a3a8c0630ea1167626e859c90bf0bc48b0485b89aa447242ac4cd22b9213e03d915e80e30174038416980fa05a2132c06104c9024603d8090854301fc150416b80fa05aa0b6c07d02d911ce0318472811b01ec04644b5810212d2238c06308e111d6031847484d30184134426b80c209aa259c0810965023e03d808e812701ec04942a380fe0a8a25bc081096d1e36440878c908722044274825910220923f2c8810fc920f644088428f8b22343e2479d911a1e723aac8790ea91ea643c87a8902722248a947f99112204a081c7f902051fde3fc87f68fbf1fe43ef47cb8ff21f2a3d0c7f90f411e3e3fc878e907720f441d4811907a)) (q (ReplayFast.packedGroup 6 0x235c6f786af0b8e1fb444d85c700d6019c7da814f1ecd226e32392c88fdb02cc24080c50a211abe2e28481018a02cc035906f207a125483585d126ca4cca2e2c7470902031405986af091612342e2851120ed171603385c90b8a3c8c7df46af8fda01ac0a786ae8fdb01ac0338f6f1ee212542e28f6c8d5f054c83785c91f7906be46b8def090201ac03380651cd61abc9b181af1cf239dc700848f1cde4dac2e487ec835f4d8c0328e6b0902008c009936f1d06120c2668e73051e38b49b4806900ca38fc10280671c0e030c060805b0e961d1c3a185c9052a387c72781af01c20b9c44d8e69080a0de413287890efe229445388a30d9a43ca44dc2e7035e016c1be840904ca226c87e536fa6c60194735848100ce12242428e051ce24dac2e481511c394db64479142a6d7008c00993698baa4d949b3d3290e694d9600f801306d60674097536380d6019472b8e5d0912396a989c1511c2d1abe46b8def1cd61abc9a29312a6c30c6c9afc7a70f9d4c4e2e3806700ca4c4c6ff81511c314c4e032806b00ce121470087ed82a2386a357c0b30902031428886cb0b8e1714060806b00d2019c032805b004639e47038e3f1c3e06bc9af8dd700f6034c9a28e7308661b8436c8e4f26263a2c17384db22961e1440a87ed0d5e19642d684c10ac212cc74053458166120406285110046004c9a2535f8166004c93c809d26bb1a1c39a535b8e124d6689990d49cd7120406280b300d601947448e5f1cf612247428e6b0e8e1442735c06500d639ec74484891d0a38840348e410902031406080b30ba2157c4e08e6b03ee06749994fb782f20d441e34fad9f5a122c7d549899f6a122c7db48d791ae2622445c0c1016601ac0fc81ff0302066c203888b1dcd4d5e43e93558fb2435298fc06b00d23ff498f8ffaa6a73f5424a8fd2a6a33c9c24a8f289bdf01940358def1bd2019c9a7ceff02a63ca29a5c48d09163caa6f7cdef091a3cb406280c1240e16b2999c6df0a2137be0328def09024ccc4a68deca66701940338ddb266637740a88deca67720ac43d53338b8e479e6f684891bd5235e2d788d72666156c240806526123a0a78ac811110904ce173805b0f06440c099826491af4ccc2408f15091a235c39388851076170c06280b30a1e019c791c14f1eed235e78a848d11ae4cec9998481018a02cc7918515051e3f6c14a901f00d2400417380671eee0304059814f1f7e07e40ff81810336101c4388ef09e473c544a2863d13fe11ac4e04f158ab64ccc24080c5016601ac83485151e2a3ef498586de9e2b01ac033814f1edd3c3e3a492c49e134c2c8f381fe9e0b1f641b248d7a666120406280b300d6235c2878f2691af4cec99984810046004c24393091e4611840348f0f018202cc2fc860d1e1200dc10288d7056608e43d487d1052a3c5406d82e70632101c0f281ff1e09235e0598013221e3a9446b82bb052a3c5299dd33309020314059934b00d64ccc24080c50166123499d534d9eb6053c7d7534b8a1e411a9a4c487205d4d1e2409308a677143c81c5333a676124424a933309ee120403590610046004c4ce93458c8e11829a1c6ef0dd2150a9a0c14b1edd4cfe0a78f00a67b1c0c39c533b928a4cec2ac854d13814cee999806500d639e299cc41303fd4cde10292f0a66b008c009868508c14cce2458489018a030403285ab1d111df63be84b2a64f03140119326a66310e425948ed91da244411889f2a65f1f641af532d8bb217f2995c2310c094ca63048460a64f19fc2604e6da64a395a09bc1371249001600780051cd924de32889bc826f13dc49b4133826e04cc8835325891612448165323891640f2990c69712f1463e19f918ea63f01ac03480650912125471c531da2620d7a98dd2810bf94c669099232a62701ac0328e8b0c2a39e24a2d31112893d261f183a69e773d04716814f1f3937866fc814d1bc13be6034806700ca38fc7a3814f1f4137de034806700ca3cec6fb81591df13cee034806502a605346ef494d929a26cc2ad8964929b15442aa8968928b4c4c1dc894500ce3dec4a68e21018202cc0ff814f1f8125164a68f49263225123fec7fd08a92516710806700d63dc424680c1016607fc79d865512894c661dc93129e9325340a98e2180d6019c0328e891c1214ec73d494da62601944d98f4926323a24735894d018202cc03281e503fe3882735c06700ca38241d7891f02a239ac2098e20a6334c4c1dc89b3129a4c6406080b300ce07940ff8f3aa63325344d980c1016607fc0f281531f813d26033806900ca400c72081531e914c4e03293111cbe4c449895317a00614ec7a453158e161a5c863531380ce01ac826903d1eba123429d865512c94c4606280c10b554c3e72e81511bf54c360a48dfa9e073c0c0a781551df53c0e781814b1e6d4c2e06080b303fe0f6c0fc5309818a02cc2874e6b80ce0194704837d1cd54c1e72f8f5d02963c7a982d03d0c2a4142981c06900ce1c641a883a2a6034bf439e52ff87d2436497ec40b25f71fdc44c52f987aa05e40d1494592d207944a252f787a21cd297ac3cf08554bce034806706920e8a978c2e710c51d463a88266a5df1be437e8224a5db0d44975c3d3078d4ba6219848508e14b9e10292e585e6099a8aec4fb22ba207a022c04501ca01da971c01b004600a401792e1a10a) (ReplayFast.packedGroup 6 0x430a87ec20505e20992873c5210aed3da62f980309c2b1c0c70a44b3886a12ca799c405079e0f2a78bc62525bd3c2607884ab00ed1fee10e87fa8ae313a42b885a89bff0f846e3c74726b91b0621e852c8d7f1afc06586c093970aac16c49378bb248cc34b9230900b1e9c3d747fd891e00fc2668433126e4ba43fe8804926f123c01f80d70aa211548f584fa91bb012c2548076914b07e485b81f691371c142ec92c70e4503ee99d8722811b1854972405b818a02cc033848100b63c5c93c80fb114a12342458f770a1e019c07d8f1700b649e4452848d09163ddc0468f7b0b8e065a046c067114a1234046819782aa3ce2046c481114a1234033848b1eee121c7b4889b0b0a429c0348f47052a3d3c8f38eb701a2045c88f8f75006a030405985cb051e3d0415d81f703020f840cb808d11ba3ccc2bc863f08d615a44e548a580ce019424080c10166381c24484851c0a37fc44d91e7052a371c6fc89371e1243f4704853721ce27043a185d10e6a0a3c6fa82bb114a2372873c06700ca157c7034f0980ce019470385c71c37055c6f94937926e14dc70d47a98ee61ea411c4e818aee131a70ad0e70e71227e2b085a488cb15c40bf4423853e1f0493d40fb80b6052c02d814d00b6045c07d8532826f045c29940fb80ca016c0a48e1f00d238fc93c8f17022e120406080b308ca3a0c07d81ff2616108c2098e6906fa1cd4240806900ce4cd429781370dea1bf41d340fb8902016c93c80650292387c011801301f6108c20e936681f7120478b806500b6045c93c81491c3e119406080b30046004c0fb83d526523c5c0328e83099a01a471f805b01f649e439a82950e5617243a38e4f1d120b9c07181bd0a8226f444f89c113861b3409e837d0fcd119603280c10166447c44d8e811e12171c2e58e89214e15040fb819708ca3852784c89b018a03040598f08a4f3016c03292790296053472e52799e2e019c0328dfb091a3d6a784cf090a29479e44d80c50166004c287851124f248028bfc7ab0471447e90385a6811b0aec10282e710e2023420387730f521e24939826506b60de41dd408d8576023278bcf17223e016a8acc3130821447e035806702b24d027dcc2e70f01034e0c480d3011d3c5e02d806500d6019c700814d1cf13c56227920a9e171bd42974eff8df214c270dc54d0aa625144f24e199c3238742418e1a9cd701ec17380d50f0937be92b86ce9bcf0aec0484ddf91061c9a4a6c37910c122961f081f691470814132488b8d2e185a370c69707d249ba2e2cf15092d11962bc8569136106be6f18f1909163c6a0cfc19f1cae124c816419f891a121472a41338e0e1c9202dc1af0b0a01a403380650dc2067c4528def00b6119426c81331c9e3a0c7038e3f01c60b9c2a0889f051e4b547169103040a09941bc837d1cd2171488f85cc8b8b030405993390b8904ce2328585090214dc099894c88cb01ac032858500ce39dc73c8e010b6e14e44d981338b9a1cac2af89c080b7229403580670266016c24a81531ed9016e035931f0b0a019c83490171ede037426782e7037a0a3c9a9803700b6222c451405b818202cc035805b0b9a173c3a581f70302066c773807b05764562099c8a500d2019c26c848d091640047bb901f051e06f42a080db1fb6227c037820525e21194099419f835e161424080c50166019c6ef8fb9268e3bfc246819f1bce3c020cfc1af1dfe150424086e11bbe3ee49a38487091a161406080b31cd63c5c792889b029e429c1478f0703ee3c2c2e583e1033e237415d8ea69dff06bc7dc93470b0a120406280b300d6019c8bf8de71dfd45fe0d78ddf1f724d1c2c28481018a02cc03581531bce3ca288fc0c301821d2c2024fb99bbe01ac370848100d2019401180131f7240ec243903122fe0a6a7dcc06b00ce3d9e2468f669bbf06bc24080c5016601ac0328ddf1cae397429b84851caa144403480651c6a01ac72b802300261b642308fb91cc1377e9a38ddf1cd606ba6f3cde7266539ae2c28e6b1bcf1cc49b285d09bbf06bc24080c5016601ac03380651bd2376c6f68541090a379c288806500d2377c0358de90046004c36c84611be23ee63198fb8926f120406280b30a2a26cc3658559126e270287ec94d214f1d2c39a841d0ba137be0358def26964d426f7c06b00ca479c6f446e1835e37bc370829511493ee630a89b88dc31cc42c28481018a030c05986e10a2a17441e990a69bdf120406280b300d6019c0328295114a37bc72b8dfb1cba12143718e550a2a226c2e593129bdf229424080c5016601ac03386e10a2a37bc81d8f6782a63d5a6f7c8a50902019c243848d2062226c2e5934c914b01ac9b188a5091a235e2459046914b40ec357c4952071171603380651c3e3a0c70385bb0a8226ca0d7c1af0d5e12342458def11ae17144528f67208e4d942ea4f679bde235c0d786af114a123424380671ece4d147dc814f1ed13ed610588629ecf171c9b2904c9e4708c41b292810c0922962e288a51cd71204453c0c501664cca452c48d090e122c240802300264d9c83146af9bde235c0d785c5090201ac01180130d5e2294249849520be4da481c48a580d612040118013207641a4248936920c11fb6176911e8d5f06bc033806b0fda3dbc46b8def0d5e171c451c14f1f79226e06280b3266a14423f6c1af0926))) (q (q (ReplayFast.packedGroup 6 0x424c39042219e1e1a1496f8221275622ce9f38f0484431d244598220a7fb10f49cbc05508c108861108f0f0d0a1a1c96f9441286e1c0c2ed8a1704624252110cf0f0d0a4c9c343874927b64b7c45982209e0b1484296843d08c2015429748b38a4214b421e93e5098108862c08d1b288216045898231095e22cc689822117ea0cfc1af87dd108a5112459cf0527e51ed6290857725be22cc3da85210aee4b7c01184af286e18cca27939727f9513e2c092e9a5d2344aa23c7030e0a34b23dac5210aee4b7c3da88b3804650d23dac8b325be1ed4a2354498bbe504a3dac5210aee008ca2494410a4214b4903844f022e226ca26863d0f695136a04925ea8971c6c13b83a6a89351042c08b130462481ca2281172811511e290857725be008c9d554458a4214b4a21c44f2575008ea2184c1005e008c00d9176a8871d1c9f25439889e4f7608b853096d728ac2c08b6a91671a1c9ee92df116650d654385811a3122cea1a868727ba4b7c4599439287550f6a1f90d4a8731a1c9ee92df095e50dc974944328721c0c5fa833f287a062c87554438b0229042dec3e9288616f42d8840d25f64362a21c3e9210e495443d85b521164362a20cd110b0229faa1fc117240d50f6290913d273550ee62d91d38b022952459c68727ba4f6c96f84af286e22cc97491d2a87318f455251d38c7a344a459c3510d0e0f4c2908089095e160445992e923a62a02a1bcd1b0b022a22a1ac68727ba4b7c9d5cb8d0b0228ba8e9c71b273e1bfc26085f3017200c48e993ab28671484a18c05700a614c2a17c6a127e643fc937542d86a21c6437f475d8eba1c8aa15c40507894ba638192e927e550a61f4918ea4c3498495d5427a7e643fca0f5425a7ca4492a10d42117e5508e19f8bf4a8430f8c91a541f8d421c2c39c51e9867e21cc8f453ed84ee4fb2a0ec33d0789506e576813b1655506615883c4a68b0d441e593d302fd469e0bf91a707913c1642c883d246515ce43e811f1e090ebe1a8923707ee1c641d787fb073d088638d808927de48dc2b9934504424e7c01854178b161ce29f3c72f27cd504e235855328261c92a0ac83710f5504e441884b0c2d50462ec87052129503e19f8713105550362ef86a1270943961f190e4a8170cdc2135409a5020d92a03c351280b1c6c1d15403818e07da9f1c231279b4f34843513984620cfc89c872496eb4f8c5ba54018e0a1c8a9ffc04f01414ff654493f315014fee11893f9867e0d7a99ac3d526694b4e22492d2a7ef0f3c91353f584620d929f9c5df0d4219729f8c1d50ba54fbe1e7835107ee0f1a9f6c71b25c94fae02d8914a7d3013c88653e78a0e17321b1d28106c54f9626f85cca7c71a845b7539b87d24e6a9f0c0eb22194f7e3838c74a7bb1d1c8ef53db8a5205f42bb53d989be13029cfc35124892f169cf8bc4a7af110c27384c0a227444c44c53d5849a0b629b7c43d26dd469e0bf91a6a7a70d4420183c4a7a342e41e281cb02fd4f3e02d8968a79b0cfc89c47178e2e18c288fc3d9223d4f2e6b9854f1a814e2e9c58724a7930224842852d0a5e10f40918030a78f05d40d350e9a1d21c9a9e2c1df14b9334e2ae855f19a54f0e0648404a2ef0224296852f087a45da9e0c58b1a794efe0ee9254a38b1c0c8e253bd875a0e729ddc3d9244d4ee6083812ea76f15642a98d4c92f3016c4bc53b580b625da92ac3e924a94ece02d896ea7630cfc1b153af83aa10329d6c7430e6945268a48724a7570cb417053a98e1e0fa439d53a782e2069207dc5df0e0a03ea9d2d39326e74dcc44a53a38d2e43ca9d0c1c9021a05fa9cfc3e916b94e7689c8726a7371f6c86a539989d61b129cbc70325d34ba442c539589ee1b3a9c9c70b0d2e1ce29c8cc9f0d2e325a9c7c33906c94e365b183e916a5338e34886a119c54e2e782887c9a9716446a545d38e8e174a9c4c32f05c14e1e06381fe911f223c392538588d6185a9c1c6911c294e0686d87210e0e2e9288fc32905c1339e88f8ce6a6ff422c9b8537d8d2243ca9abd357210d4dee3ef90d4a6f31984348937790a2225c39d537584b218429b9c87f22854dc634b926ea6df093430848f580b623d29b5c70321294da68e48660a6cf13dc36a5365977a1a845e3536386021b129aed0db210e2d828aec0dd22b946de0db91b68f7306dc3dc488b8e16222a3ffc4350ffd49d6030927493971a0c4e54de7807a379a735c0611cd54b5e0dc92d6a4e700dc939535381ae023a936c2f924d915ae28d856a85df0bbc14f459d837e167242dc06310b512ce26584b28ae307342b840d38076034a9a8c1c302814d361f490d8a697074c44841fd838e07f2427c0d1109d4b1e1a592c6a3e71a048f952a187ba4a822b7c1cd0add4ca62be8982a3a744340289328915301ec03f88c51152474c45f531fa63e4d1488744798c7a194c23c5347a24a1304290843d0a614d1600c801b0562032c260533b8c2a001299cc1790af14cd60bc93338aee1bf41e553298036013490584c4a63f02dc05c82b1005e1302989c23105814c2e08b8364a5d321fc39151d3a39608c48e9885ca5cb0d441cf52df82f2439a964d2990a594b1e1e883c4a4f71bf41d1527986960f441e3475181d6027a002c0050ea148c638d847aa3d748cc2ff85db1a4d479e88f8ce50d1e33aa88fc6970d223382162c3cb058a) (ReplayFast.packedGroup 6 0x8c419f851b0e2a44c49fc54978a361c54415422184425434a9485a30afa33cc1ea83af2456162ca4b94b8aa1b54a4a335461867e1c543c646d386960ed4a87837303261b4c96253959022211a915d243028600ac1ac946a90df44b494446d3aa1a1a2a110c6852a52193c2be82212a52194468542c386960f5491542218afa54a4437946128ce0884a678cf31622176c34882310e1a162c18987391126225c42087c510ae1d7c92f82c30cba1b4c9ca9530a47b055c1b2486faa525184a9483d528ce15f4588822110de33cc386923caa6300fc3ff54f9889e180a91ec34b06261a4491e87390da622642df87f722b121be189857d0b1616cc6a086910da621bc3fb94f8aa5f16242c58d42a9f30c4ca7c517b8b1245eaa96d34d21ae4fe29bbd3772a57176c32f538f84624e3c16055298a42549e0bc83d523de15ec86794f0a45704ac91555258626420ca91c7f5081554863ec878aaa3f08c4919551d82f21484782857aaa372c649fd8bfaa50705e49414835906a0042a87c34b076a543aa77c70729dd546605c85aa8feb1d7c3fa55178192143aa8ac1110285544e1f1829d258d544634892e8aa1f430c1b854c987aa0d2ca7580312992030c20292c6aa1b0ee48f6550b8b164e4aa84d11d2a0f01440d355058a36161c86655038d224ea2911c3cb24460f1aa80c3130da153fe41b886486170c441858780a47b219c432885721161ce439f86e7247953f627484c0a9f70a7432f54f983ca104288ec1a3223a069aa7bc6910d9d53d6189875ca4b7496c39154f38d42197aa76c38b29d9433e05d90cea9e313a42d554ef8bbe1a3ca09401d810a0074a6654ed80d21feca6dd4c107895326a6d94c8a9d70214013946a986b1c0c38487051869535e2f682410c211a16342845f08b611641ea94d7069604ac9458375048e5324a74c05b12c5539e48289012991535e34294d70a424b7c0bc857b09d2528aa72c4f716ed538e2ef868f0cbd5386384870716ad1a1690f8684a9bf04ac2994bafa9ba2ebc2c38ba4a9bb162c2c48b9a8d0b1a14299812b29a9536e06182b0a9b315742ab8b9ca9af1a14a6ad4cf1719534e1ea94bd078e53460e281a2a99f15f45c554cd878e0f2404394c0a997021404383c8a4fb02c405d81ff24f953261ea94c10062531e0ba946aa98b155c2af8cbca98705c40a054c186ae0d6401854bf8e121c1c5e654bd8346069c07381fea977362c1898b36a97315f45f954b78626102a342c685296b148496f81790af652ce274852d294710f4260541d8d224cf2342c68528cd37be6f790da9ae7177c350923d24dd1a16a5186851ae6507468582210d2233cc2c5870d0e72225c3af94750c921b3c27b8caaa83b0f54a0e9474a94715f46b946859ae61a142be87030442342c34894a3267a225443f87250a9e33caa58c1d50849528e2c58cf2a843146437794a28d0b1a14787863307aa08842be870328c2341c2ef86a10e4621f443d88572116197c39d93a9053a50826b9cd7328cd507634292149ae735cc68152ff965a0c4c69d870d29420f8c97ed2fd0e7535ce68a941d1ae6345c348947519ea1644386851b0e72225497f9463075e2fd419f878d0bbe18d468952ff99ea1c3439c88990fee2c4c189840b25fe0f8ca508bf4a83b35cc1ea8d170d222c4c8a187e725d221f4a5683e3056a1f6414e941d06bd52be28c852ca95b1a4443e887b10ae422c3308565267952ae2c8933ca5d349648a152358d2e1b3a6b9c3d525d235cc34292151aee1c0c7878c770c661c8c6b8887d10f6177c35088572116197c93793a9053a0f8c91a8c10a5d30f5468a8685242a4ba468c87030c66344c391887b21161594a0f52e98d0a4854a3a863325d1433e06381d3219d52a627b8def2285529e9d483e925f952962c88738a947437c29854a18e320d44965c3d5078a0f1c3fd817102ea4b2a9c7d38f0f8d103e18983d50f8e1fcc83f82c3053a022c1e281a907c6075420747c9a0fe1f243fa840aa93f11ac445549d89ee1c2c34b858b218d526e11894998e065232a4bc13b07723d72a4ac43d0989524e37a92e4a9231c0c3848c3aa91f361c63e8b331afa305c8c7c3130462463a874d0e906c952368a1932fa12a21f4376932ea8bf1ba490940238046517aa45cd15044315f46844023844214840118576a9134a345735487a51a30a2110d2df0442520a985d30b240d521634391dea9073454a40c581150551fe11893f9250248caa3ec581149918e62a785591985088611087410c72173426f87590d83130429086c08c7318e4a2f545184622cc29e0c5892781193e2be8d048c73088431c82210c86193c25792df28824b7ca1b947d0b0229a453c9451150151f667a8d1328a232b2a3dc3e9226d51e62c08b02a8ef047c0ee939aa8eb34342be8d18a8e706641e45471856a4fe2a37cc1b19020fa46c7546d8b2216246a8534586a24d1408383caa8d70f2c1e382ff056151a6a348a350afe2e9aa34c57d0b0228caa33cd1b0afa343aa32c33f21d90886110945ea8c7316ca30c57d18b1517e262945d887a516e224852ca8b3421429654578fb24c2aa2aca590afa296a459c5911a911ed637d83c48443088445987b4a8a7113c29848b39e1e1a1496f88b32869514638685db0d424fcc23588591086185a110c2210f69513e2279260a88b)) (q (ReplayFast.packedGroup 6 0x103e11087470ba2175467485050b590856a9a8d31166e0d44a9a92972a4e0854299844f24be20f458e8c65081e34d210ad2972a6a2cdc1a89221172e549c34591310442045c09486d31f7205c40a08fc51fa2513412e8215089e48641d14fc586a248841ea94eb06ca51343eb87d9089e1fc429686f50a4634e49658c6529da0f8c20594cf29753ee61a883d5078e0694201809d221e239c2e746d384420f5439a8351226206042e585c90336064c9a890c3078e0f2c7c08f411fba3f6c76284010ff601f40da816900be133c06b86d31f8a1e5c7dc8fcca44308841ea852102f251ac0179220a45708c41b2835f022e1bb429992ff081d2d2e1ea81eb0326488a59bd2972a6a2d2c59b86fd0a5e14b45cb8117089e549ca264b3784420f5494b95350d161cd4a9b8b97166e549ca9d83bb24563f4486181712a7216b406584f109d24734a9455398b9e4134a9c8533035203ac8dd55399fa204a412e802f098a54e2a9dc5c90776413469c859119fd54e62b29042aa6f0f540bc92df19d2488aa9ac22107aa1a2c9d6552d8e864b02910d2df244215ea5a5cc39194237041f48b4aa31f02dc05a840497870c0c14d4b4b96962f0c61c8dbd231e3282a94c3bb1eb6413c82190090cb630e409d8d64aa4f2c741188b96aa1b10ec23d54f98a0a142c92e54e78bb6197294bc3d506964a5aa67ccff1e931c347a44b4997822d249f18c36a197164486554c9986a1c82966c74b03e60f541fb92cca3db0ecc8f654c78e961a2c8fd549196e22bd49f18bd6a91f04ec7ad546f8b0a4d32a2fd23b2a554e76118939d0dda377a640cb4d1902359c383875ca7e348f41b853cb87d2102a9e4c69121e6436c1f1887d27960f129c2c69124b2436a865c51b2195362e227889a990336fc1898ca2983702dc8874b3799022cdc60d8d8b28de463a867c6df0ba9362663e8d89182e0fa4a474d9f8d1e4e12378c2310e1e4feca96833f0fbe158c3784ce987aa05c48674bb586264bf259cc70d0e1e3032503c3e922264ea2473c0b90b591a162c293f084431a1411088e71a21273609493c89247155c6a448e784421a14a94864e86c748ec20542218442248c19e834b06a227341b18bb51b3e2ce4610823106be1f7c44387090e450d8e4e6892306b20d5c19e86fd28be281c297852d022e04a42278ce906c6238c47380310abe115c5814ce992461bf4503852f025214b4a2f89cd06960d5ca73855f08ae2df2503ca0728be27344918351162608c49e68bf4940f2734491834b171928160ec9106939b248c1ac83570dfa08844e694910a5e14b4094855d140e2814018855b08ae33a2a48c9cd12460d44a6394c9292215f460b93e3166552461a8833d0dfa05e48f7857b09d24d1c08b949121d953264e682211a610d8e118836324bd530e2be8b10939b530ca2f892306a2531c2be89cca98f530c491834b299d530e49186fd2a4d52661f1927ea8bf517c1108b1ca8bf517c49186fd067a08c41af87dd108a44ac92f545f92460d2c1108b969a33517c2ff492392462c4c68c9499293654327b4c5f11ed1346649182211a315266491949917193d26411908b0a3616442a2873d02623d22a4cc3d5252f04ac1b983b3252d52360bc83c6924715f4491540ba6e650729e5c29d10ae54aa447c703111d377e6ef85fea5e30ba407190f8a53b0eb48e2c749281535e689b91c51129248e6bc92f122620f54a8687032a52248c8bd8b331642153c392887d10f6215c8458d7321de2cc41f1871b04ee0f1ca6183a69247248c118950d29324bc2909d29d10f544e6118948c9af3248c9789529139b2c444e68231298e44e42ed8d790a321bbc298844f2426497a89cc9cd182e4f2c89c4d799af22fcaa63c9cd022e15749c54923924654a4a6754a18626420c2df8410a92f20f419c836506be045c37694f90a614c762278532a5e30884a94947492470f5409583730766248a94bc3d502560dd4861817106e644c411f824f07565324291852e924715f449149cd8e0e1c246014923a5e20f5409583730aba0eac1ea812b06ea430c0bc94eb047e093c4918709263a273494b531d87aa04ac392887d10820dd48618171044e44c492f844f0a62148ca64492392464a5a97fc44f107a180a978c22107aa04ac1ba90c302f251d294bc24f047e4214297523d847e093c0184ad795ae309457651e98f8a1fc26efc8451bbd2236446872688470b94211509381c61b3417590f686ff4bc41bf4c258e1247a259dc721111b424c94446d3867603a407981a4858722341b04221858608843428d108b334a5c43242c384420b0c68a43af8f0220b42cc42c3aa52176c11082c3075e1b4c59d8c2519ea176c386851b171a2c4c5fa82311af30cfc98e4c258bb62e9c5968d3b182208c4386833f06be1f743eb884510564a3c92f46d387aa0b0c3a286850da52cee6bc8c2516750b0ea9482210586525ca5083e328c6519c5c692ff162633d4118870d0a36164439e8893112a22643ec88250fee48f297fd5290442525ca33946325fe19446ba52ff84421a4497f549784422c4c11095290586525a91ec40d06ca48f40a48544a2630f5401594c6984b30946a9913117714c06386859106264c02a99ccf50b22346aa98c59119e9543e60883e91af1525e2ed8b8d17ea08c419f93f90fae340ca4b8cf4a263) (q (ReplayFast.packedGroup 6 0x3dba01ad5392a6e4f3c4f2806700ca155c01a8f391bda065c1d9895103ba04ac45d419780ce01949e789e50aae381ca9b9539006a3ce406c819700b61c1c4508901211243b49c5887b0dde082401b882300e215143b3876b09b2279c8859275011a43ca01ac06700ca381c02d88a1018a030405981ff082607e420383b3075a10847b18901124a3d3c1bd82f101b61e2c780803500e2481c3b585a51ef6136493a478b8302075408b819b02be3adc3c58871254554e603380c501823d6c29b85ab1eb954de0338069279e27942ab8f46a493492403855358a6e3d1a9e7c655279d276e3f383e306a20f1414e82ab2a56276a9a8d52b044e0a7416c51cf87a6473a77fc6891dfe184299fd1d105561ed28e8c68323a124de38589368d6b19fc35a51ed87ae47b2880c74b2201272e1e989ca9bcf03546f3512187a24cfa43cc10526a11ac604086b084d7185493b912104d50cbe30a887901190c861978321019954a60238076a4530f74914513581ea44d2a93c2a50791476e8ed8722a4d7047c87642fb85f649aaa8dcf1d1cba052c7ad5389812a4e22362c0c701921b12a8bd131035153b61c786fea34b02ec2d5929a803b0f540428087017602f48d2801ca9d717b4120826f06a60892a67c26f044953161ed81f3035151b62c285d0a5ff117c97f4d77816e4e1a6a2d46d1a8a35daa5dc1c503414c360188175299940d60e292229e073c0c70b930d1bc540961ea9200a013116497146b58d6a19da803c085010e0f2a7e6d00920220adc76e4fc9a04a40cc39b90349e0f02247834ed183a60f1a762cec5200e3b6415c8fcc9d8b3b1415a82bb1da13b1676282b71f913d2627185aa82ef05dc7a4549185ee0bec33b545f816a545aa26c3e30fcd07260e48140a6a700fc9a9533f86960dca783c43d006137b60cb8f07267e37b20cbd443032e381aa21c1490296387a9f3c449097d4f261d1839f039e05023edc7db06bd239e05a88e6a73b53c42bd46c9860e1b220b7c16f0346070c08a51fd8e1e47f29c0c14107393eb67d68e16a6e740a48268737209d4866294817724324dbea7e857aa43315d42bb84c102ee42ba0b9c1730aed3c8690c8f20a6bb1c6c98886fea67b1574a6253338746044437f5327869a0d3c01852ff87be116497f531186a60d54018450f89c6143a97fc12b16e935162c58d4496eb4ac41ba834d00612dc65ba8b70a597279c4e9858713854ae628d859121c54a5e8428031024614ba90cd2191ec548ae814901108123eba90cc14b1cd1468e3f288948213042408586fe96731c0c59c5131817203240ff4fd9838e16aa3dcc20b0f713f1604a81a49e9314a42bb4c8187c217a434182ab0cee32047a4817926660f2418381d323493ee69b9933c990317a434182ab0cee19ec0448bc119023d2615585e90d0619ec33b84eb26de12fa6c4c3f9234532065a583e102f24ccc1e4931110612f160b883c897831a0c85b4b4b87c2025419782dc9693517c9124ad798aa154c63a49cd89e607542ea483d87d21f9a283c89310824aea27fc5570abe2bfa27ec6fd0a59103e0b885ac842b08841ea82150e961cd434584fd044207cc20744fd84420f543a5873503e614840bc92210c06068c1ab93271399085610a84ff0dfa0d44297852d02522d2c27e8461087a180c56b44fd842a13fc11086fd0a5a14bc5a5871f252e0d441dd835702520d640c0848108ae42bc2608603208620f4365850723fe411c0c9819b2316132c7c88edd1eb605a406b879b104213f241ec117107a2d225a5d297042a13fc37e852d089e1c9c43e8841178113fe27f8b4b04292d765eb813b18e12d2e9108ad716964e7458c4b4b8e4e21ec845887d10ae21041ea928904622c7c3818d73162e1c6c96583e30e7a2c442c88b0e95af1c9c43e88410fb2546c2ed928904622c445878add0a36309227fc4ff2442085494b8b4b081e4e0443e887b1082422c5ae819315ad2f0695d8b9296bb088420781eb0e8e0f541e3946b07c6100401094f90b9a16148778b9896974d7443e8841044248842078b4b15af14cca218b928da71c6c59b44ff842a1b4c27f8ad70a661c9c227887d10824aec9958b1895af045c56b8b49a57208c458c4ad795ae045c39392b910fa08c442092bb089e14b437a92cb07c64df458f4b3784ee3d2256bc1171a6e1c0c9c5823116352b4e3818709187d13fe10a86d32a6e4a5c393883d10fa21ec4438d8929222d243ec908b0fee48ac5a68ae707d213fa41ec5db0e4e377c43e823110824aec227852d0a32309456b8ae115be2ba42c893828da7085494b86d317262e549c0887d10824aec227852d0dea4b2c1f1937d17311b4e10a92970da62d745e08b7115a61c243908313110e1fdc5e2840a8da7085494b83d517324f245ca44ff9902102c87783130b222c9a10ad297042a13fc37e835706a214bc094865104ba0eeca938fd08c0705e42bd44ff844208549109131252e103c0ea81eb02821b4c69885db2a4e20f427f852f0a661bd422792cb0c060f8c42487f7081a319227fc22103d61b2c2d783d50302066c0c990c3078e51ac7c08ec51e821004010802f02d253e4262879b1fb63f6441080d709fd20f611087472442103c89881eb02820f5439a8b4b077614bc2998fd10a46015c262846104ba4f9c10b85ad09e254a2369c6510429) (ReplayFast.packedGroup 6 0xa6474d41e7a30610240d881e68c3f188c30f5063893a3c5a739d5b91ce6122c83155b98906121c74155b78afe341279fc687065a563a79bd401282a3cfa70bcfaf1c2e054c79b55b3a10e30b279fc5d90c353bde0a9815902b63bda758c3d32b653ab675682b9056a3ac2756cead056e3cfaadac4450a59568ead182deab6742e40e583c4ab631bec3378f32ab5f089c4e5513fa27e103238bc5ef0e2d56b62d491a5019954a60789528931b077450349858112021c04283cd0dfa15ea35ad28513090cc61988087233e088437d86b51bb126164c6857d1309568e00a80272b4556ae37e852eab53038caa155a787be04ac94547d38fa64d32ad2c083010e446aad1c32d04b9469605f91a4a343020c043872f0e620b7a8cfc3cf200d3896341919e8053468433c401d8052005400e4dcf86a2401a6e6c087010a0d4485c4dcb9b9a38946e582b51b9d389615b82b91c494a4e39994cc9bb302fc05e8089010e4a4a6e4cdc90ad2376242dc029002a118207ec0fd10b556861f48e52a38f0f648e3520d810e02141e983c8a2db021c0428e43879e0f22711c087010a0f44906485b90b645b496b4dcd9b9a388c15d8e42a42b1a1c90a559f8e0e5676a2292baa8ab51542c0857f18ed566e1e99599054e536aaccc03102fa5332acbc5e9005a0aac1ac91d1232a42e4275817d097d5656043808923294dd6344845f26e9564e15583d31396564616f80e92219563e1ee824905b104761a1811d06c156361838676ab1748cc30c822704be0a6a106c205041a0d7aac4c20504d1561e384913327f15616376835eab0705e49f7558189be1442abfc1f30ba155f626684faaaf709ec14d40af81c602ba437c86f244955e634185ef0ced496e2ef868f24b545960e09164a38b0ecc8e249df8612277aabbc10900614cce1cf83a3039e4ccc0a0557584623462ab9c2a721713f4e715848d1fa5458600c916085f713c417d4ed189e213a48e041cd839a3b429afc05d26bd55c61a08360a6bf017c0318e008633036c1728207006e0ad418c935f046d55be39981a4804300bc013802100320f54a6d556d80aa14b2ab5c6910cbd1ad62f786b4aad3041c0858576a36b0eac8da5135810e0c0489a5567a92614b299dc4db267555960688070aac7138423e55618dde151a3e9d2fb25591ea62e680f50ba11b5620986d48f4700f415d87a91bcd079e0f387a30fa54c3e987815b029e3d6aaafd55f02b6053c7a7555f9bf20544727555d8e964b12aadc02b025d55661e0857aaaaf1d2c34092c4aaab0f3c214555387b60692aa8c1d12a9f14bc2928140a29f453c18c46e38dc603dc288554d816a0324288554b89be528aa9fc0172a7d55260e88144aa8f015c01884592545551603f807d1d7102be17580aeaa87081c15a87baaa83300409d8d00aa7f00b423050f980fe0b9415a90f8aa7b3fac1be9026aa770f8434193acaa732a940f28a5eaa6f1d0c2ea54bda97a070c0d141c9821a0722a26c0ed03fd4f96273844308fd4f3e4058473001b00340078862a6a3162c0f281df14ad32369a88c8d03be299a9a8c1e503ba2ab28cec489233925163408944a65f137435952f180be01841c252cb808a0a6a2c6c69d0b1a1ce2954c10502854a962cf93e50ae945a61e78d89258e45a42134d19a54a1b9c68c52a5a65e1c8a951c05704b935e62a78d78a4af0d2c85e523f86961bfa916c3d106e9484e2c08b12a37f04ac91f51a98e0a1a8439c444b8df215dc2bd844b29f945be916873ca2ab1a5c9198e2110820f8c43392a8a2131b3c95285fca1e706fc26791bea1a3133c0df92f09f830ffc2124f9987c6097c1cf4f2d9096225a2e2c5c50e41279e1eb89e69e1f12f42ba4f018da206fc1f789e49c434dc4896923293cf0ea48da49e581c6133c87c49df8bb6211442893510bfd276e348944d08560c2497449d980ae3c1a4ebc6871e1d000e03e800100064422177c70f21a24362156c2ad054a088204cd1a901320bba4e9c0e322dd27460cc817e936701748aa49ab89a610e423849458bd219da492cff106fa40a2450c5ef23a1169638690d1226d05ae450816b018a03042d585a500ce01947bd8e8902963cb2450c925006a05ac2a7920711412496492816b135627044a285a5a40e16924d5c0350b162514903857d13a124960b58035240e24920b5c16b13551e660bc878b8dfa0f1a0b5c035136622844d985a5128a031406085ab02d627442be803482d7007c009816b030204ba0b5c01f002604bc01a854f00ce3dec710814f0e1a00d42a780692006019c7bd806b20de14fc3c580c101663f040ff8193080e3e640da80fd0afa05ac3cc888f085a0bc41f949b3818a03042d58521003e004c8f7812e93630fa49b6496984c618624a8c3d5078d0cbe26d8205065d24962be89d292031d2490e48e38ce2130245cc57d0b0222e245dc89b136922862be89b08f17223c1be92130265169601a92cb0b1616244d84035806a26ca209d2570e4500d601a89d900b619044b44035806a24949e789e50e0e016c391896910fa194c326884113be275c91982270b4a104c48045a5875642c2209d3cf13ca1c8c43e88412466215c118841311c515161fb93bc88274f3c4f283d313ce1a5c4ed4035827600d21bdc44f09e612b20cbce350c2a395a01ad3cf13ca01ac03380350aae))))) (q (q (q (ReplayFast.packedGroup 6 0xbb637d86f3073d0b5626781bf10250b1608389d0815b037c056429387b610aa141c1cb297509fe07091b084eb1afc36384eb0cf5082e1a5922c835b10ec23b416d80721244ae4414785660c6a088c48b2b910436ac48037220902b6175877e815317a43084005ab7237140028ea702823a32053c43b20c50036405800d08e9001600295b92bc5003e1be8264800b00140078eab06020c1c0869116801f00140078e99021a0be417b9116801f029c750800f1d2a0014065802d04ea11fa053c00f1d2a56e46e2805d021a3a3c00283031d3a0bf474b95e1016e03e475384db236e06040538407081207dc74840a7abc2550c13f400f805a003c26884db1d4a5734750400fabc220b40078061021a3a3c03e80a70efe0014065802d01523a84ade95c2815311fc23b861309021dea007c005019602dc0868e8f0222043c053802d003e009405281b9036e3aa474e88312b720c0c7558dc51d2a003c75095bd26750016088810f005a02b40028ea1001f188423f4005800a3aac012801f1d4e02b406680cf001e3a741418e95021a3a3c053861509b602a474881ad028d02a606795b9070e571c99d8dc4800b3a9c0078e9d05063a540868111021e029c1058659000a1bfc33795b110ee3a5a002c0ad000a1b1c3658ea7021a043c088800f1d3a082c1498ea3004a007c06680cf1d1e029c07c839902da101420383271d320c743e7879325ae02a2002cea7021a043c088800f1d3a082c1498ea30c2618b40028ea0852719b4338816d0dfd082e056800f1d3a0444087802d0d92184c3168ea1000a13047514005804a007c75380ad019a033c0078e9d05063a540868e8f014e134c0a381ad1d2256e41c395c7000a37120a3c07d10c24f3c1bc814682db0e6479940ad815a56e46e280db2bb102b60078e9d015a3a6c1c695ba815b13241418e9500c20434747807d014e1e043c1877f0f2e440c40380ad1d5605b427384df1d423a9430a95c10992571c239416d821a3a3c03e80a709920a0c74a80610f021e5c0568eab0efe201c05c80f9002e3a8c96b8ea909da138c7508ea50c2a10e48ad84731b8a120403b40ad81f202b2007c10d1d1e03e417683910f2e003c056c4f109d60a4a007c3910f2e0bb41c5810d1d1e06dc1f182831d2a01f4088810f014e00ac75380ad0c2618b4750816d1d2e0b1416a86590ce23aa475184d90ad2003a0b6c1b7014e03e4016820b1f6a1fb40b684d30f5e15847519129098e196415142d585aa0b12056c025003e3a9c06683910f2e0bb41c5810d1d1e06dc1418e9501f200b41de80ad0ace3a8c25b91ab2155159e0868e8f036e0e443cb80f90ace05b2056c2ed0716043474782831d2a00b40888025003e3a9c06683bd07221e5c07c8ea9015a3a3c74084b780c2196433887b91d2d0ef61de8ea909b2577c75043bd9d4e577c75084cd1d4a1b1c28585aa87230bb41c5810d1d1e06dc1418e9500c201f4088810f014e1e041c884cd09963a84751862d27c90e46176810d1d1e06dc03e80a705063a54030838b0f02009400f8ea70992575c066438b803e009475380cf2bd203342728ea485db043474782831d2a007c0128ea71d560bb406795e9019a3a9427084e309be3a847548ea30ad2571493b88090b390bb6755838b021a3a3c03e80a7036e0a0c74a806107221e1440c8783105e00b41de8ea905da185475093e508f65734751849d1d4a15a42598e9e85db1cdc053932f0cb20bb21dec391005a46cc750954905063a5430a810d1d1e01f405381b712990e4626d84d72bca3a821c5ceab05063a54030810d005a007c0128ea70c260bb41c584c909ba134426d8ea91d4a3a842d5909123210e2e32c86131d563a3c0db83e300fa029c0168017003e1e0c3c0882f0f2e1acc39b8ea907164a4c768438b836e03e475391ab0b590bb60868e8f036e0f8c1418e9500c2043c053802b058a3a5c10582ed0546196c7518fb5005a132426042ed80fa029c07c87bf22521e5c8a5816d09b6135c2b08ea1217e3a8a162d2eb05610a0e1c88ea70289029e17182c51d5600ac05382830c4e09ea141c0a705063a64174838a858b029c17595da85273aa4056d2d71d4502a675495d30a5216b2053ce9505e23a741738e991d4e009417180a72b9e371400f926d2baa3a42053ce9505e63aac2758ea309de3a8421c84f11d52007c1768e9705ce3a641788e9d015a02a405380f9005a005c01294c107860ef4747856925ae1e543cd8819096e19641628e93040a1d5401b8292a5c710ec97155eb803601daaf4c0dd10590a4e1498dc4abcf0df487e55e5a7ca3a8aaf1ce8d1b89578606d882c87170e2c74e4ea79d4e20b6adc8dc4901320b44044ea79d4e3a340ad81c31d210a0e1418e9aabbf13bc23f55dd899610d425a55db850a3a62aecce99052a3a6a882d10500e1575e752838701e23a446e295d582b63a9aae9c1d305ab19c416a55d18d9a0c6a13fce9b04fe3a4aae7c06501de0332ae6c4a12321491e21f9246ab9707440a055c981ba01c2149c2931d35571e2448ea687230e4474d55c58a6e3a9a1c5c38b1d35003e030878510c6206400784b69f6b01fc7da55c38c2a136c403878908e65706007808cab7f038c179848b26753c261ea81a8828f073c0a380171d4e12242468ea51e123712adec48d1d4d56ee0d58144ab73) (ReplayFast.packedGroup 6 0x316226ac07d0ad213541d74f37847a092c018486d899621b2643c7a903ee17425d8c1d528d92a9e3828f3683c32ec451b81e116d9003e1028599001d29b68b98c8703ba2a9a182ca5303ca29b213dd08104f60c144a251b78a3616442a151b58e121c0c607471596721c546204d8f9a8a363a8d9c4f71a05003e178800ea3631c34a0b51af838e46ba4e9c4d113a539de0158e76a3570f6c9c442158bf20852269c4d3266146663a5957e85ef0f7417b4331a50e0cc28c8c0332ac93a560c98e94a23301ecaa2510b87aa4c32849c4d12125432e3839412a0c3071c0a0505f81aa4462135c2f304d539de00b92189ce71c348654cd1829a510a665ccbb19a2162c665485581ce3cd210cc05304311d9e0978055243d0e6e016814307260e6c22341478ece051c76e4767840a02348858767007a044472e8599052e40420a3c205011a1e243e882f3044e097c42a90110536038c366814722e939c6028843d08c1215630a92e722161d9c42a8007022239c242ac61525ce1edc40688551ce30a5c72e4e6f860219c48e644db85e6136a316c6f524f5124e2498e73091a12242428e70892718b47378493091e39da737d05f092a39ba316c62d20c139b67369038a3171d0c2e651858252048c7b4517383be0794530469b861e1a6c368515b8d0e42628a5c13b105d44ee09d8f76a2530f6c19a81ef085d1dee0e3877aa22f0f8490a427984f20892884c7430e5944168c28140a1eb1d2c1ed91730cd9435e22b852c9f6b49643914f058d2e1f9a757cb0b0b9d3ab624188809d4f045c4174db38d2e1c2c1614b0ba43e552c8f04135827204d48834b058aae523a581c687216d281678291e09103176430b462d8c5a41a2435c68907b20ca49ea48538f5214442e6478fa1ae42041e245b58b6a36dc3508dbc8b6b1a4434b8db28b3b36ec6e1868f1b8116663d787711bcd136e26d8615110114fe0d981b1111d10de1ea8179223910a62ec93931e5a222a1c0c67b0cea0c0436343258e9647ea161c5990d9d098e34b856682633a9c7568eae80233ed4564813115b60cfc08b82c302622b6c31f8b070e263ed4564833f00220e141c18263064a2bbc1f48b0c864b0f8c31f8b070ca22c2c3258b0515b6233c469874507720f3c2148427161a42cc8c5886b064a1a5c8aa83f11bf63d7c75982350d8e559406884c921e9040634b93711e5a1862008c13115b618fc58387130c962c142ec865116163ed4564833f119e234c1c0837d04c22c3434b93711c42224c44a8897046a210443988430ebe17f4080843711161b3c008853f099a46e21c0c13115b618fc58387130c962c147da8ac9067e0e041f1859d15de1d141dc83cf084e10a414b828510d63f0c71a8ec9046a559406887690ee202422cecac9067e431458642ed82763a4a0aec2af044904c6098871902ba2c0c3a192be82bb50b4290859c826319445858fb515920ec43258b0521ba045c2eb8aef119e234c31f8b0702620f8c586870b0d2e4dc47108893112a225c44c8235045a1f6442192b30ebe1fdc1b0888b0c321b4436790c9081a0d0c21984cd05ce2812098c63f160e1bec2eb8719022e234c1d082ed0262097c1428289161a1c2c34b89370b6a3d2c30c86d10d9e08d49b8939310a60c3c18b840907da133c3c789b302b943de14d90d7860609ea85fc1cb0809418e3a283d7076a418a855d4791429418e1b886f70e593ed61db90b09eb34dfc41f40a98d0202a22dac5d910ce16d44344f4b8bb2224c44a85b59082210cac544138e0a104c36745b1a6da16c42da92ce901308c44044f3d846221043ec95850bfd1b9e2eb86e7252219da0b1c05f00ba058a799c4af23c13c6e2a781329da30cd42174eab82f216b2754c14f02a2375a753c08b1d5a3cf415d8f4a9d4b111c23b4ea3816e500a04fc0e7013d3a86348952a9007121c4014e9f89aa494274ec1a5009a068a4d5c053009e069a401c80313551f361e982ab2b2e32049e846c98f9a1b241e24e9ba3c6095c23f4b7587ba095c5ba4e99820e05fa74bc04d27c13a5608381c102fd3a4e08f815f2a424352748c44708f53a3e1d991209d1b1d1c90e4e818cf6385e27592da9b4735146d14dc58b4205ca6c6d4450c09351e34182ab07a60b7a404c8410fb24af42ff4127824e202269fd3f921ae4ea235cc6b923312c061ee8b7493a3049c1ba494d83ba4b3a43bc7070e06351a417c72702be1d84442482daa461b4240cc3dd049246d2405c3d70692279c1d4913b084d202612a820a8fdb00b400d812e8f9f022427492688f731cbc39984268f373d6478d814b1cb51e562c38d6a8f2734fc2c58d708f0b35d4a978d8c8f03546c3c08efb02b237ea3c0c153029a378a32dc3510cb51dee85a85aa8d671bd437e83a08c3b11ac30e466d8e960f6c8f8465b8cb64e841d0839d0dea0a1421281c102fe041c297465b83920e841ce86f5050a10940c9852e8c5b39cc2488e788c4f17bc2f486568c432c0c2cec57d1601159e2ec910889cf4c3c70b44df867e49aa263c68f0d9d12de1a8838a88ff1a2430844758d1a2512239c3df23ad0e2e1ea838a882b037c87b43bd870614e486c43998d0655e416c868d254d0e4639a867f04410e2e8f78603039a53c21c3c1d30b550c9e34182ab0cf50c761c7841508090bf6096943304150bde12a812d06e9)) (q (ReplayFast.packedGroup 6 0x4ef414d865307c6193432082271a3227bc4fa8f0513d522ee0358065095a113c32686411175030e4d294e90c9a019403586410ca612b422787090e4621f43ec8841122a23a4061491581864aec48a8683265a27e248ac0b3216e05aa061c9ef018627aa474d3fb113623a247ad03b1fe222be30a904e8a8b503c08b85190a5d04ce7478979016601a4033805b11ea25940998545122904ce099887b0fc21c1c02d80b30e960cfc26f813b10ea22bc4e083e305253a3e74780b292f3157c4bc4df78e960f6c8934df38b0a466245cd21f1171104e20983748c5b04ac3164a0f825656ac2394a098b164132500c6830ced27f6ad58374930315fc4c049f381661d2c00f8013240a116c09791fb0a5a1bf430590ba9387121c7dd49c1816607540f98e93115d26760348df71e2125ae77b8ddb12d525ce6e58ec502a604c24b6c68f2a01251e1ea8fb691a3158425f462d88e6104e37e8530861f1a2484c410d849211ca059c05b018a02cc20989c112e604344b689770a222342086c9470c5a016c20989c112e602cc32a828f0c82265c4ff88d109e626e438390890aae1b54441887b061e0c5c3af908b0d9e04344ce91af1df228049b6869d269a0fb4430410d80d6019c032810d1cf21504703410d80d601a403389c31ffa3dbc7ea813b0219270e0348067267615047a3499d80d601a40328e8920064cec837497392e619044fe49778c7e19044bb48d180b6104c4ce88d1137219044b2499d8c6e19344b648d1938618b43838723110e1fdc14a88d1133a18b414a8413051e190447489cb13f1234631687070e46221c3fb829500b64ecc147899d139623424e1c707082653a40358065095a113c930864113d52706209805b0c7a194c4b64413882623bc4d2496b80ce019477b8df3029a3772477c65529d1104ea74864d082625ac06188ee933b251c03380650626557c8ac40c38c26031406189f50d8e1a5c4e089b492d7104c02d86530c8e25aa477c05b12e619344f74413882623ba4b1c55703ba452a477c05b12c6194c4ce4413928e5004441875f10fa21042ec85f90e3e184c03580650d9648cc2fe8227089e23bc18483130cae104c25648efa802220c3af870500b61b441bd9320882713cc20992350d1e23bc4e58a088a2703140598512938301ac0338fb91efa14dc29c8f7292df1c143478fb49257415c7b2490b889e487a478c5411e9d0dee035806511360dec36a48ed9f420df479c48bb9256226c49747179136242a316cf6129d21c5c4a380c10166019c03288bb141e139c98781ff0c5a24f447889c08c5b24440348067073a18b4a0383e30a5a27fc206845b22261fcc4f98a0d292e1d1ca4288ec91e3251c06180c106f20fa4202896e9177019c03284e701860304034806711760de420288f1128324947ad48f18186030445d8379080a251c2ab806700ca270cad083e902a63d4a45dc0c1016607dc03380650f02064c0ce81171ec222ec47889410e06488c19e90ed0aae247a45dc06729d20754034839d0c5a0f8c2969407089e116ca2391dd0aae22ec4dc51dda3ba251a981c06700ca1e027b0c0c10166019c0328f6103ee04ac3c04f6180ce01942734f4b82560f7c29886fd06e525e62ab896492df019c7b08f530a7640a238bd3030ca2192c9f58655128e01944bc870f00b625cc4b587172752225c3af86d1061218fc7a5896c8e2f01ac034868d0d2e1a444b6871712dd3d86035806900ce3d824bcc65512f14fae32a93eaaa47176423585fd245e222a7b0d53d1ec13df6035806720e215047be5521a0ae3d8a7e2c1ef1f89546e37e94452a0f0abc1e554f180aa541aa29c2ab23ea0f2437d835103a622448e853e3947e4f8c51641138a42044a5dcc7070e12247a5d7d4530c092ab60f1914901b6059254bc5850a911a4e34984f50d9d2a3654b8a8d0b222ab25d3cbaf17722e9a057c4d1015d53b63a585d09d7701ec0408eba8adb15b427493e6a9770f4c1e251b5a0d21b3480b51478e0e46d2048c4cb09f6451c048548f80fe01ec0408ecea03314ec29c9018a0af415c2a0853920a9415e82b853b20b951e629b8f56a8df1bfca22c5290a4e00c2a21c4d10d9a1402a0bc0f3082e0ceaa01c5d5038e17329f0c72310fa215c7da82b50cbd4f46382868f2802496ca088fb51106550c3af80e30d9d496e382925aa79f0c9c27591d0a7370c24ad753898a161b929bfc6830bee0aa433b534787a60aac88d5331950a160468b48e389d6238a08ac17d0a520452888c07d22214cbe068933aa61b2f8c60f846b18094b5e05a80c90a292ee65dc8591173922ce4598d94a58716242c38cc8a11b421c84693a8a3934b0c8e494e2a57f008c8f04aff80ca011cabb42ed95fe2b6c56482ed14294af62fa84bd0cf919a637c86690af54acea609222a54f4c44a764831817e12ec2bc857b10621be433e4cd98b3e15e22dad33d0aa233620a3d04f1fa2411c81d81471fe116762da859ca5271bf42918525247a11ca889d11326e1331e99e8cc70ab63542948c5370a723d8293dc7ed268d49b6126847ea4d33a9431852598a4a04ba928c3b1148948662c09218a45b15fc53e486d81ae21b290cc57d14f547c627584be9dfb4e6c86a81d50fae1744845946e9bcb37940a98efc9bb705446ed5145881a45148a151d7804a04ba8dcca550afe) (ReplayFast.packedGroup 6 0x101c441875f199e1af47124f0fa51e20aa6f9c32924ba0f8c6f94e25a49621f43ec8703079e0ca44ba95a51396089c125823d1ff2498c9d8891528711af671286bc999f2fac4898917254e1b443f38fb90d9e0ba407190f294eb1a2caae497586960ecc91446bd8d060aac4508b4b0d761af44dc80cd02e2390a3ccc3e324b9164e6218bdf0b2632e48a188870fee1e6453a897183ba4ab23ccd143110e1fdc1f487e70d1a1a5c348914527960c4c57e81dd14e2228453945939e1e32bc65c8bdf0f32310c8a1887b21161c241f493a9269a13747b4897512e2333c5c1859322721d748a282eb08293da68a1887b21164ea434683e9110e1fdc38486e1244a4b84959924715911e660bc83d50e12450c43e88571ed231445b1949b15de4bcc1f18799079212bc14e82ab1f26313a979d14310f6422c3f39371244a1a3462688a1189d3da643d908b10fa215c3ec8179003a0f549a6858523de4cd499c86fd053a12bca4692231f2607147b48e9d022e004c86a8b92a5c3450c43d83e90fc221f43ec90d523fa05248a252b3970222845c941278696049c8fa8175120d3c3e00e8f0ea54f1a3434b869117ce22845f45297aa923d6a8e2c3d723894a4e2c08cda94df29bc9df8c4aa4f712f433a4cbd999616242c88cbc8ecb1d943eb45a582761692934c13b0b220bba92ec74b03e60a4a749c1f3250e3a4c8cc4df39be64db2925c72322861c245f7524786264f2a91ec6bb0d7a033247dc8fb2381478e93d94fca3bb54fc7a94391a2b60e428ecc58116f923a64748a6887230f541c851c3a40e487ca9f8766a37b245429751afaad21d9a8c2c1dd22b145de51f858117c545c65348581195945a61ee8531082614942918255048600c28a6c0b72379452e18f832b019944d60e18144a24f02e406481f6864305c41904cdd825611cc113931d0c092e165c2855716f132fe66e8557197d445622794211849442e0e4944aa1eb155c654410d86960432869d55f1f4d426e13892ee911b22345c9509191ba0a6a02bc05708c142160e494bca0af490ca5e4ced98a654946764ff9970a3edea088b809efb1be437e92689ee715943ff4f69839653427b2d5a71e1f04ac787852e93f30cd44fc4f6183ea1752009c0132a353d4e00992e09e6f004ca374f118026511210cc01304313c3e00992929e0f004c79b4831802620c277cc013254d3b1600992b29d37004c8c24e93802643d25bac01316e92c060098b009d1f004c74d47cf80261f3a6f4c0131ed11ae600986b89b3f004c88a4d898026491a4ecc01313b1331e009959a9977004c9ae4bb980265662506c01323c527fe00995ac93f3004c8b849f58026551a4f9c01328b127be009913493d7004ca6d432180260c824efc01322d10bee00982fa9383004c88549bd80263c1a4dcc0131b1126d60099296934b004c993499d80264bfa4c8c01329f12606009931092f3004c91e4977802653024b5c01322ed2596009924a927b004c92e432380260c8a497c01323b1249600991c2923f004c84d40cd8026033248cc013212100c60098030922b004c842491187aa37fc7468214874307241d049078b6a474247dd0ad0c6123be3af89df0da123a62bf8caa919315a465d48c187a6514a3dac2ab0f6a0c9a45ec673079522ee00983d502f24a0c25e94cc9173004c9ba959a916f0284955804d0a611e661ea87990c05229e37e860290a7045c10547f590ce54023eec013288a3c3c018471795de0bb40ee8a148c5f0d641a5812e8b6b004c317451380264fc223ac013047e48f42fa946e884345643fa950082d702549a341338b6a331a062c29d08e9030634187348167004c99a91ef054e5112035c1b11f6a1b5417a84d101c24532033c1c1032607da032c1050281004e477801280b7121c7fc401f8bbe367a009c0b300260314060801f00b63d2c099816a80b70a5402d401f80b60a54a7480130166007c252816b006b1d2c869401f80b602cc00983db02560a2c1bb401380ca004c00f8035025e4c0a032c9a501660eb45dc805b0842004c00f8035025e0194035891e80cb019c032806b116e23ec26f811f12d501ae2ab806a806b02cc1d9803506f70d2c8fc40358166016c01a828b13cd01a6179932e806b269405983b300d225e45dc805b01660cdc184855d0aae00d44de89f3136a0dec32089b880d32ee439288850ec2246408b80b30766016c033806509ce02cc03481d5082e24940af40c38aae452a035c0b300ce01943c084211bd9016e02d80c300d612943298513016603140608133a332487c2d6406b8166016c1ed88a70185016e38b80c309e602cc035806700ca007c0098133119224440978781023e0eb402d93b5133a24f44bb8653251a27fc50687dd0ebe1b3c30a934f1bd104ce38b80c3003e004c097816b026612942994717818622e405983d707661d2c21785c70dbe031442980c3117202cc1d98df700ca01a414d822704a2269425286410e2e487c45d8722917302cc1d980c3006a4c242528f4b1171030e06189a529d202cc03480650766193414d8717044e22f245dc87d1082260445d48bd80d60194256844f24c6264238bc70125e61c5a45dc8bd2466230238bc7090e0a190449740c3934a53a4061806b00ca12b4227864d0c821c5c48340c3934a53a406180b300d2019c03288bb075a))) (q (q (ReplayFast.packedGroup 6 0xe0e28f910686db25341b683e9022e36fc105822716750db64a681dd07d2030c6b542bf95a61c8c43d908b25665624aa58c631a6e0fa49a691450b0a0754757418d9856324caa48ab2830b08fc127836d237901be037810386921c6c1d58277073e0e8c0e783d1071901be320871f07e242f42af818d14ea451c390806f110e1fdc0818bd718522b9c10a915903ba2932081c8830ebe1a446678bd32a022b8a037d1470e42221c3fb88830ebe0afc41782150e42221c3fb887b1046220c3af887d108224fc6388b5d12b62bd44ac8a611ce631f4290806f022e082c4a1912080df1c84442876110f6208c3f088830ebe21f442088870186058429f818503b601bc0818491090e1b3cab087370a91040e30285fd04561bac37685dd0a8e040c1c1846707de441a4a1c22706da2eba49fc3e92b92420c4a68a20905f2cfcae98c90857f1c8443d8823211621f442b937d2b72333c1f18c6d258e39cc14e954318f1063638f83f10abe29d48a38721110e1fdc15f818d169a36b46519159042a077456142bf92862bb449f8bdd06264564035840a831b451c39088870fee21f4420818d224242c409582272512491a0c6c34b031a0a3c239418da28e1c84441875f0d26221c3fb88850ec221ec411887d10ae491cace8b3b0bb6472c2298451044e082c08b818d15f6257c63a8a6704564f8409d80c30d2a05840ed81d7090e441c28f8546831b451c59d82270416045c39088870fee21f43e2818d144e506c0ee882e831b4564189840b07c64b1c14e82bf031a2a22923cb43192a461455a50bd8c824cf4110834b1c46451c390887d1082491cae390bd0a5a089c22786052881491e11092470e41574eae49082a48f221c3fb94372a4a50ecadc9246ab9f093c02a8376ab9b4a9c4bc8376a8fb51f461055c9a7961b3484655618276558443a55c787660f5c37e85250a46144a923cc611a662c649238bfaab8b2a0cae1c57f1a1157061e18405039a439a880c45d08ae4a9c8de4ff99ff24402aded5af1609566e138959a8c9f193c68855bb82361792491c55d124546c634891b0a93304eca4c45e58fc204ec43a8385040a0bc413387af0ea6179428e882aab731a44846462d97262dbca818bbe84b708fc4da4247825618b4298825b048d56de0bc9222ab63280c8e589f0a6cb4d945c955af82864aa4292852eab5b25d434555a1ab6e29faacdc2a70449566684d891494fb15f453e558b8d16557499855898aae302aac2c7070e12301a84dc2a72135496629692590a6555fe0e58890aaef11740298532a7834f044da556d825e00c422b8f52a783115c4f953b1a7824ec2ab4c1750061352e0bd857a8f271e4c2c48d4aaa37546ca92411586b204527a5c12b07be3d2c1b9956588ba115c4d25525aa4a290285fc34b07a242c4aaf90bf2185557e1a583d1216247341e24cd599aa29c2aaac581183d501ea0382d8a8cb16145024247848e2452507c4590061247e0959009141e14bc292891ea27b1c2489e9464aa875074799866099af1484aa18cd7240d29be5378cdea2ef08848bb5553844245c2aa5ca850afe342aaa4c1dd24aa36baaa3c459069a4a9aaa2c7472909550e0be91e2aa7315fc5f955258b022fd2a8dd3cd275554662c08c82aa2729242c08c1ca3c71484873857b0b3e478a843c585257d137e38484de8d531c0c39d441587d2423444786a9210e221c3fb908d09ba49549e581b3082953e60a49254a9d325e410554db88b226d2a68d1270b9d533605c833aa983013c02981a88bcf11642f354bd84a609044f954978e96425aa46c3291bed51be1a88d72a8b31a2485b545384a6090401845e78bce117c997544ba54e2dd2949c57f1a0d29de9498a76a88b0774a9c53b3a766344aa1cc5811909501e9f482dca7e3117c50653eb8b0e366a9dfcd1d1ae6347a9dec1dd2112221c3fb840d07da0fac442876110f6208c43e87d90aae1c1408f926b023a0594556938b2ae21bbc01b9249136611b42ca8542a76b0cb44e553b38b022a0294ec3cf07ee4a729d8c8b31add4d7674e910f2aa5335e988812e8c7318e466b534f871a0e8a99fc0b52a314ce629086fea65f245465d4a8d823e2a32993c2a705b14c86200840301990e361a4838d028204141b9496ba62225aa953c12d254d4c46ab6852ea423484420653098a5e14b43f693969993157c6644f338b0a3cca981c5570aba354a97fc45700613d8648c8f6101994bce43c852e87530ea48df51e588ba4792959c55d0aae353a953c12500610cd60fa83ad066a109289cc3f72aa943ce09489b48973167c2ba9101097212ec9ec4ff982f2239a1d3c1c9074d3dce09180309ed30fdc1d693ec9da304141d1454f8b16153c70a46df87a64cfa2e9cbdf18860f449a692ad0b0a075436f85d292c30a74ab543f192c232e41f88caf15fa526c5bb4e2583ea3b42667c87b211621f442b8ea12a2648924b0ccb9195e1c0c2c98e23069642f4127823f044e245435ed12b24c50fc665a86bd1972492c43d908b11061d7c43e885710820acc6578593080e333c4b083f1196533562c08cd492c31a0c85b917087e31c0c348940b25123a8491286d10d9e133c10383f101c6258421146bd996a32e492588830ebe21f442b8841195e1af465987030d22502c93092890d9e539c0218f728d7b164c65c8caf2496) (ReplayFast.packedGroup 6 0x181c4aa89a507190d761ee92b106ba04b42094bd78e3e002c32b4bb9823e2a4a5d7cc2b184e30a400f8c0696ff4aec5fe8ae717f126764ce81dd278a320a5bac44f16d756d423d4b4d9926007c6364aff956232446ab8afb83ba2bd642980c295cf1a3c75684c695a736c455f8d63113607742278aa38186045c20943f18e3e0fc2093ce23024d02ce94d80b294eb1d1c9c44a4787b23f1251bc0e328851c563838714905f1c348db45dd81c21772123c82f2b4e091a4f5d5a71e95247ead3891e8f6b0f4c3da42f985f2505a4efc02d1ced26de03e8eba826b017c09a43bd8e1a0ef24c2ce810ced256602e92489007388c4ef40398072200a4aad2a116e909fe0d9827e83cf037c0f34929930a2ee248ec6832b25218e2a9959e8d2b0bcc99d45dd899a46721aed2a11d1d08e69068cc6846f532c4f5401f8e22007a005c641001501ae9549056801718f40054025842a2dfa005c6370bba2564012806b17ee17742c98959004a01ac393887b0c261c249e68237001625543498c6c8017184c0058229067e221c3fb887b0fc2220c3af887d0f8a08e41ae869380821f8419f92f12b750d7690489f0847326dc6ac8693219254048ac869503b2052443183848017002c5914237a79a1c240358727056608dc0058c6c846f0acc9e6806b0e4e1c2411b800b808221ec3f0833f25e221f442b811b027617941c2800b22ce4b9c4028238846f3564adc8d5a80d71c9c43e87d9108221ec2ed92bb2512174c227835d284220ac3838bf0804b256438f85930bba01bc39388870fee22143b088830ebe21f43ec802507764d5cab883610dda1ba411b8c2b17a624a44968693155a2474571950122b20c4c348806b0eb924764948bd30e4e21f442b82b3185a4df49c2956b07da108a11bc72710fa1f641b086e921d2089c9ab8841257655d42278237042a04a448e95990a5928d62489082944f487ca6a495980de25642eec6370b2601bc5c98727110e1fdc43d87e111061d7c43e87d90c26289c2ee8c911aae27b46148dab0e0e0cfc9e6813b2192048443a838507ca0f9c106826710c61ebc27a87a7210608e22eec06f004a1c7c5138b93077634641138215022e0f8494585330a5e56bcacc804b0f01114622885dd0bf9289e5c9935717f5267652e81e515450096320802492b70774454c1e5148d18ae5b581dd03ca28d2012c637004909a65ca91591595009613480250c2618ac4548bf72aea2b72454c5d3279a4d5c384872710f6137c454462b80de2d54037826929c21c8443e88410c5628dc5b6894d07d22eea315c62b022e28bc5b28963171122a602087e1067e4bc454788a92b75174e393887d0fb221042ed911525750786393887d0fb20782134c02500de2e4c393887d0fb218dc0f0c1e12aea521c55841e1a9122882081d31d25750096012872710fa210431b81030a66481c22785d2820701bc38f83bb0e4e21f442081fb1f5e18dc08b810303c24d5ca9241e183c24aec485946882072e4c8b993571841009631b95450b26551431b806f228e040c0128533089e4984134402580de18dcaa281030e3e1c9c44387f711061d7c43e88570fb221041e98025228e0eecad78f5b00be0acc08b87ed12b643a487693572ae21bb41a1899d185a2f4c6038c2b219204e4ab593850d26108a4cec227056608d495d91cb089e114429687550dea1be4acc909b0ee62bfc0268e5d109e3b724add54500de2562081c72710f6208c5c9895b022e481c081495b8e4e21f4420914721da4d5c3768a4d185217f448586a68f575384390887d10822e3c315d2bb145e113c905895a804b021c01280bb017a4a148d342699a4234945fb95b918b908de393887d10ae210443d86130bb64aec8e5844f0086114429885190a4a20ac0a182091df6017c07f87570f56440c11b935704d23c3431582891e32121c6f14103823e040a4afca2f12b715fc5c54959972a2d945aa95b9173124fe1e98958869f4aa40a1834f23f120bead3899c8207040c56146a78afe350460b80c303ba31f2081ca4d152639cc54e406f80de0924105812b00de18dc31e88190c8209248588287052a0a6410589750696388c1ee82b306b6184c958812d2b3237a495486ff2b361c0431492a70d4e040c391829d054a21f4443884110ae1fdc417893f2b82257c2278a0508ce16144ad93832b3a34824adc95b16b9257e22684af12be19847c98d2092bf31844adca8312e22fea4acceb1285524fead0954b1d425712417c2bf18011a9e4ba834b10320f741e2929f231e44322e9d48b2576193a233cf631e823d3c7a38e0705d20814939880504cd0fbe27e922880df18dc037438d8a561bfa037c63d00dd0dfe880852c857f34946338d332512089c5448d01041604ec0ee8ea6831b174c65c41038abe1c7c4748cbf19660366a27921e80df040c03780d907664484095958a81b33d94037871f15a61c8c43e88572b621e7430982bf0c820fc40c680d9186e2f645748a4f167625340ee822707c64524105927906db0aec08b81670321036639188870fee21ec3f080d9152a2afc5318a23158e04ec59d908d24aa0fa49e5822b0d4e14fc0f1837e81b31c8c442876110f6208c3f0857f06da2bdc64f895d194e31cc63f8b3b2b3a04ec90380430456114408b80c302c214fc06c84872ac215242a383ef0b2a)) (q (ReplayFast.packedGroup 6 0x212c5fd8bdf17e22fe400f864717f9063604c862b001630d4390818d040245c4130823b0c8e0e0a11dc2510c8e08ea130c20122e22954100818d013218ac0058c350e42220c540895b0c8e4cc2100c18d013218ac0058c350e4208041308c43001630d415083838e42220c4258c6318be007c62b426184a20a8411dc87d10ae08ec0ee894d07c6082c9638117053a030ca718cfc847707741304201831a002c61a872110f6422c43e8857040229c41e8834b1ae632e20c6c383013218ac11d818d189d0e0e04c862b047629ca130c8870fee34a48ac8b16840318ac04c823b001630d41308a5f14ae177c10042618c56026411d800b186a2a0413082a18e8e0f4494a42618e422314441423b84a2002c61a872110f6208c3f080f9020608ec6388b5d08d655842a485470dd6504c39b8ca28477002c61a872110f603e40c6c00b186a1c8444387f71632077432391591a5d040e6ae8afb192d03e641187e114c22adc549846b2ac20fa456140998c56002c0c6809901f255542c095130afe226c4858c1081f345dc0fd8a431496292451e88a9113611ac5ba8fbc81330634150800b186a1c8443d908b10fa215c04c8a7707a20d2c6b98cd481330634150800b186a1c8443d882310fa026407c951910824aec227921f28a903e652d83e714ba295ca82889b1216296204cc18d054207ec1ad862b001630d439088870fee21f442084d70ac6040c4ce8faf082210341438299051e3e8470f8f9d04c20df401b823b0f463ce43d28ec10286051492183830f621e4400b80f9016a3dfc04c8fa482074aec0818581089e045c2bf921f12c634ea2b1c1fb288a3ebc14395af11d9135e61a94410e4221f442092bb089e487c229ca7d14f50f9e5488aaf154a242c43142a18e3e07ec315800b186a1c8444387f714da3ebc32b828f052a0a1c14c86cb1f3a3e9c7d08e1f01b60a847d283831e722d74206837d28f90e0e0a181450056031c158418d8c56002c0c68bcb186a1c845fd8a41110e1fdc43e879d10822fdc94481dd129a10441f1836d844e0f441a5820b078e0db456e42bf949e290c00f8a4a831b18ac005838308a6063461a8c5f0e4221f443d908b10ae0f441a58d7318cd063661a872110fa21ec4428761110e1fdc0c683e72116215c42083d1069635cc15f43e79a3a1b2c42b884125122c5c1f2c1dd129a104492a816307ce0f9418882b51f261ac4a95418d986a06345298a5d14be295c2ed8201a8261a84533418d986a1c8444387f710f6422c540818d0e4221ec41187e10bbe16bc53c846b0276432cab085490a8e1a8435183e70ac6166c100858288a716bc61a87211106212c1f888c309ae317c5a685df0e4221ec41187e111061d7c425887d10ae210494492bb239611442298ae712ba31cc57b857f08d604eca09822b2ac215242a386a10d4606fc2cd851f1069135e1f88a35186a1c8443e857f07e2221c3fb88850ec2220c3af884b10ae21040ee894d0822058c1f383e509ae348444387f71106212c00f91591645135e94492bb239611441138ae715460c4415a8f932a56135c3be4aa395ea2ca251acc350e4221f444387f7110a1d84441875f1082077451a8b3d22b2369a51ad2892576089c42980c302ca2c9451a8d5e9187230c52e8a5f27a2298a461cc350e42220c46188c5918a256e3af884b0d1e007ca808a18918b1c8443d908b10fa215c1e8834b1ae62b1a461cab92b722af21c1c00b0706318454188c307a24802461c73303ba349c68f889b2822113c1138aa319f5201608b80c2870718ac0058c350e42221c3fb83f10706201434cc3d10d312016441884b18e2325c6488c9f08d617644458ca28d3307742088699167e45646d546998c5a226ca08844f044e104c56981170626030c593462d9b620c4c5a243838e42221c3fb887b1046220c3af887d1082298455f88c3118a2adc5498ab11442456434d90c90bb25044235813b21961144115823303b2151c34c83828c5718b4323800b186a1c8443e88410e3e20141dd8aa903f63ebc536899d0c56176c95d844f243e2f1c4ad9454978f52bc6124aa9aa8a18b2486ca390ba62aba402c62d065a1a1c159800b186a1c8443e885706b6092479f83dd053a42041708045121a25540fd8aa9148255545eb8f9d1f4e3e8470f82e724e620144514aa98c5a255412483dd2562050c0058c350e423cfc14e832d06b642044868bc715512f5e2ef94f319192f1e390887d10ae177c32f86a1286d2a965528a912a0a2a6a554c87b21162aa4476c1fb2872511447692ce95532a9455e8a9128f6297a4aac68707ba4802486c68705c2011436582b31b8e07ec5368f9d1f4e3e8470f82e724e6036c9b048c794c60794554462d8e3e25541dd8bd7049a002c61a8721110a1d8443d88231106212c5ee862d17f2177c6108beb17b22d7c5278c0b127211aca09894d03ba49ac08f93430d46455c352815f155a10b496a462d8e4221ec3f0887d0fb218b4486833f25e24a341598a63118e1054563490d8566243c5b9890d082a2f1a316c24d0e4221ec8458883109630844cb862d279a4d5c3498cf89843177c92d868f12de0a7430c830905ae097c9654bdd986a1c84441884b17262f745f48a4d185e30dc604846b24d630ec376888a97bb137c541495597ae002c38f824d25421c741ae845908be) (q (ReplayFast.packedGroup 6 0x57c43e87d9041a09943d987e922061a8c00f8ae9127204e40b9416f95be25b43238c0a82bf2d5c00f864716bd01ae61a824d0c8e308449d8c0b00d611ac09cd50d207503e638f83bb01f2057c09c8ad92aea2f4a09cc5df186a1c84441884b02de11ac30d8061101e21f43ec90cb0d461a9410682650f661e2488187e9042a24b45718173089e543483d849901ba1dfc0d58139028a3d5a0b9d0cb08d61c8443d882310fa1f64a1090e30a8e4b548ab83110eb905be603957515bd057e10a8b5a81f31c7c1dd8c350e42220c3af884b10fa21040af86cb16aa03e40b78bca81f3113ca8692bb01f2301a0b7c2b30bbe21ec4118883109621f43ec942110e60d045f8846b2196438c30d86a504ca1ecc3c487e90fa2455c3ae92cf03c60c6a0afcc3516fe2eba09ec02517f5046e012800b17f101ae344824d08fe3bfca6b85eb21e5009604c800b186a1c84035811b1eca00945b18c4f189a311419f93570ba6177c07d811718960e0c28d845f086e311a012c00b013201ac08d8f65186a1c8409e815f004a191c2ef88830ebe21f43ec887b04522b244b68b82804b21ec3f08025042a098419f8cdf07d221d20afcc350e4221ec3f08cc3172604ec0b9413d82de338208dc099001630d4390887b027a046c7b2818d18ae046c2ef8c3528262dc42ef8c350e4221eca078519227904f60af8647048e04f410085df00d6002c61a872110f621f43ec822f219608a4441884b003e4d92117c5df186a1c84441887d0fb221ec114875f10962e8c4b6822e82bf1c7c12383bb027a08042ef806b0132002c61a872104c211ac86586a1042a21f43ec83d51776435408b815e84c3085467b42479eca0262100c13d0132002c61a8f65132e1c8443d8cf904c22e4209ec06b0132002c61a87210e3e3d941dd8b9326ae085408b8d270402191c6ab813b08d60f5409e42018cae402423d8cfb01f311ac81d406b8132002c61a87211106212c38f83e101f201ac6278c4d188a3d941dd82010d0e0a82100c3f118a20934610406b81f202641f0800b186a1c8443d871f0402091c3438f6504d20eec2ef9025057e01ac5828b78848f21ec3f08883109630d438f83f1049a091c1dd816f184233145c1813b23fa33ba0b7c997170205bc66042018fc2330c09d8f65172605ce8fe8cea81f302641f0871f01f23d941dd81730d0e0a8462b418d932e0c145b741738e3e002c61a8721013203e408d8f65077621ec41188831096063419f83e701f61464100801f08d6146c63f813b0a9216142ba817302ee42b40a08f568403080463943e7801630d439088831096026407c811b1eca063443d8997060b0984637411b986a1c8443d882316ba31c464b846b0a8e152428c851b0b0a31f42ba817302ee42b40a08f6e81f302641f0800b186a1c8438f80f91eca0eec08d868704d2177c15f8b890543480415042bf90fa1f64114887a84d3191c1598c3504d10a860358b0484d3265c365872104d205bc4848415177d09a65d085d31aa908a62a290d48237046c38f800b013203e47b283bb186a1c8443d88231106212c114801f08d604ec2a385490a32146c2c291ef1a1508ee971847a84530acc10089bb137e10546b542018bbe1c84441875f10961a3c2638c210c2e089c126848324c633da08dc11b0016265c61a8721013203e47b28b9102df21f43ec887b27f21a4c86a411b801603e46af95b91ac103e604c83e1001630d4390887d0fb21c7c07c8687065a3d941dd8b9327f2089c16c82e121024b2a07cc09907c2002c61a872110f61f84845887d0fb21c7c08683bb1726435408b80f9023611ac0afc13b027b21ec411887d0fb2151c28c94212a1a3d5c087c143028a043c0b7411b9ac61b846b340f99aba04ec8fe8db4813303e45e5800b013218ac07c8c350e42220c425811b027a2d4c5f0891717ce244c9de8bee827b002c04c862b01f230d439088831096046c100871f077630d4390887d110e1fdc44287611106212c3ec81dd129a104418482e916aa047408f926b06ca2ab40b2815f0dda089c03681bb0536097c114861b08d611a4490813c84532b94aba8c26823728445148a4d147e0afcaba8647149103e604c80f9023608a20c6cb6716de007c5b9411b823603e43158099001630d4323818d0e4108be566801f15a9046e07c8099023608a626f8b64823703e404c800b186a1c8443e87d902364a340ee87ab100a2e220c6c8870fee21f43ec928d03ba09a208dc4df172503e604c862b001630d4390887b10461f8407c82a10bbe06345298a2b1426295c45688ab279a4d5c19f940f045e08a423594130a36147409d811b10ea1d4c2a486a10d4620cc0df91d30b3506360058c350e4221ec31580990e3e0eec07c82a11106063411d81fb1f5e191c182895b118d08ee0058c350e4221ec04c87e1047628b4535813b23fa32e21c1c87d0fb221eca10940e8543265c51c8a9104c34f343499356847706340058c350e4221ec38f8099077603e4315888310fa191c3ec8a810bbe256c54a8a3b2a9604ec235940f23c65084921950d1ead06360058c350e4221ec04c80f90c5624340c68a6f27c61c5a0c6c72110fa220c4ad818d0e4221ec411823b0ba628ba11dca8f2b4204ec2358a97257d06365598a231e7a28ea07cc0f914e502660058099031a080661a87211106) (ReplayFast.packedGroup 6 0x43aa12bc2271a31091e08b8f14845f05e42254229810e020c16f42098d0e021c04195a305b908061f1892883c712942e641db971e1c24391887d0fb2435408b92072b41075e227921f12bd06368ec8a2c82e7090c58041618bb63c3c2fe4119805e0cb4783868707a64c9a07cc30926cd030e290936f21cd002e00580f90186155c60440c38016157c2ab80f90e121c7c6388cc32b5e1c8c43e88870fb21fdc0618a9303ba4ab46b340c39eca0eec06140f9801603e42ab8bf081f3002c2ab855f1952002c07c8557023205843848723110e1fdc43e87d9240a116c08b921f21aa19140b9818d14f207748ac8cfc831b2c842bf8a1882e73d945c441618232002c2af85570e123114902845b022e487c634872310fa1f6486a8b671eca15fc52b41198016155c67b800b031a3d94384872310fa155c0b940f982c20f7407c868904ae4a8408c40f98016155c67b816107ba1c242ed9261212a0d2c227822705ee03e41b841618016157c2ab81db0e121c7c391887d0fb205843268b85251a29aa0b0c7090e4621f43ec816124c2113c299921f022e43540eb41db9eca002c0c6801d03b607862af90f483b7116c902852d02521be44f9824508fd0636005855717121c2419f8cf70e4621f42ed9261251e21ca0b7c129024628320afd4b917e904f6348938526fa507486886ce82730ba44f2411986ba117c22c92b1134a512c2898295054e563a081c4f7098d01ae35f904e80bf117ca6d402589ee3442005c0250c9a01ac0128481001630d439088870fee21f43ce88410206017c4998935126230bc6048c29023229340ee894d08220f8c61d93bd17264b1c09c836d246504e61a5922905ee0a9c88080f8823301ac02f8c29001630bc012871f02320eec3298c370d7e30ec34b904e8233362ca6f405f80d62fdc02f806b001630d4390887d10824aec227921f01ff54e4520405f9eca1c7c1dd806b004a002c61a872110fa56bc7ad8bf700be120442b88412512176c95d91cb0086113c296921f0a32148c26288732086082407f84350e9d040e5e5806b804a19340358025001656bc38f8f65077630d4390887d0fb2210406195af1eb656f4081844f09524aec72e8b9f02964352081c533022e43545c440c39726435408b853309521e02035c0250c9a00940058c3500d604640618c5718ba1c8443e88412576113c944804310ae472c441884b02be04f424088850ec214cc08b93d1031a194c53140c38206002c012806b023230d40ed816f0e42220c3af871f03c204e4ade81dd01860a3c42941e1943a25b43298ab282df30d4390887d10824aec22792890086215c8e588831096057c09e8481110a1d84299811702dd076e67b872102e621f20ebca310afe2e6a0b9c8412576113c90f811b94f215fc67941198206009400581e1172604640b9811b192105ce03581d702e629820ebc00b004a040c08c81e102362e4a0b9c89b089e14cc90f81170d4d046ead78c350e42221c3fb813b2b7a194c14a8699157e3d3c1898a2082332a4c63881dd24aa359a081c1190e3e002c012806b0236040c1dd8c350e4221f43ec95bd02c32e7c9468a8e82331c7c005802500d6046c08183bb2b7a002c61a872110fa210495d844f0bbe2f1c5c44103986a1c84442876107ba09249588143023205cc0818a5d0276546412483dd06b625544fe8f411926045c92d896f063205820c6c13b018605840eb81db136505ce52b8c6d02e61604635417392aa4f44639411984920f7461a87211106212c09e811902be040c95881430e4222143b0813b090227f47a08117018605840ee81d903c600dc45f89b2820730d4081416f8276030c0b081d903c626ca0afc5df0d4611bc30b41038e4221f442092bb089e14b429986fd025a040a08ccc350e42046443e413d8bbe1a944b4411984920f7442089fd19ee04b408c92ba8237046c5c9935717721c7c09cc3bb2b79046e1248aff00d609241ee89fd025a226c08cc44f0a5a1bf4081c0f9245101ae012800b186a1c8443e87d9108201ac08c810318be1c8443e884110ae22143b088870fee046c68e872110fa210494485db2576010c227899709021c8443e852d0a66146408b8873068e0d1439088850ec221ec411813b0186151c0b081e30866256208dcb2518de2a446aa81dd251245641f241198e3e0eecade8a9109be2e82081c2b3001630d4390887d10821f6443d806b132e0094442876106b60f7412492b1028633e40818a5f12ae323c94492bb0086046408d95bc8233045c08c8375067a179208dc13b0902030c0b081db00e21da414387a724e63d1a081c00b186a1c8443e88410fb201ac67c824902364aec227810307dd046e57d8aae820709241ee88412576113c209812d01f314b41248e23050e026648a82a725dd01ae55b8c971b4a27ec6ae928d03ba2e4c0618103022e08fc1279121122a250a012c099001630d4390887b2116220c3af884b0e3e00940358bc917c22f9c5f480f9123e0eec08d8adb12da191c5f5411b849a191c6108bea81f32fa45f283f117de0854aa2941f0b162f8a035c0250132002c61a87211106212c123811b027a03e40358bcd003e191c5ec406b801602640128247023604f407c8647004a046c09e85df001630d4390888310961c7c3af8099048e0eec07c806b02de11ac30d90cb0d4a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc92357c6af0912125473e46af9d0e123483645878b0e1aba3c7c4bd0899188eac882d889fb002c2ce8dbb19364ea4619434da0fa32da0efc1df03ba322a192c325069a12a611f824f1c460dfe48a837e87af1be46ec891486e34ec46c0857d1b290d3e1f49524869b0c941bd83710dfa0d341eb834f06fe02ec05f9285234216b464343d786e20d3437e832506f60d3c296837f016202ec05e81f723fe190425483d6869f0c941b884fd0d6a5592192c325069d17962aa855f19fd151661e813b1ad110c66808bf107d2315a1a7c5e506f60d2c8589229047e0d3c31f8651051610c226dc1c50ba110c63a1872d0dea0d2c3c79121027e388c953852d086210ec95584e7224e3a8c3f586c7280610142a280691c6a394c7308e571bf60df426d45458a8a1ac41bb904f1cba411cadf903a869f0d2c91485e506f60d3c3a3921d217e3a8c867434fa162093c711823f122a44849538251069648a41bd81250bca14b46c4843b069e113c09f84e7224e3a8c85f87eb0c46164c65b462389ce3a8c8528701044e0a0432b862323821cbca018405106615141bb894115d62f6c1898c3c9067157c6c6894117ed202e2c98c5317da0fa4678462ba0b639a424590548bcb388c2f2862b06f60d2c8589121217e094409280c70196109c2d58a04900b002ca1a480381965332315d0b1047e093c2e9802d06f60d2c401862b016a4cfc3ee8426900707ec016814309cd109e0bf9222827f490c09f83c687af0cecabd43b3950e15fc686427d884e09f41ce437b87660f5c1bd477b8b461dea3d8d2bd232e1f723d2c5f50f0a42bc36347958cd60f2a3c9c5f50cf91df69ce85768ef71a9482643d79c46495c11f83b3015e0f5cae3812521ae57322c3c7931b0a161c6b046af8f26366a352cd451b46363c2c38d6c8c1f155c2ae8cf48c07161c68045e5849242c22e1c4f70b85160e26b917088df11bc778446989c61442217d2db07010ed67bb924f1c0d02be7b280ae86ef393c80f848b202d0dd675b8ea91d8102be1d980ae86e74b9c13382e720450da637e8523254e0dd2057c0af064b0a4485840af87ae0c9448080ae869f573c044843d0ba506d69f783f701fb07241ce40afa162388cae3852f07ae1ec4ae78325015e09442c18e23047e174c21d843d2b8e195c1a7828b0502189c1b4861f238219f439787b9078610bc2bd80fd11d102be83183d70f62573c32583252a7e216cae39161137a18fca868745080e089c1248281051611a405083b5084e0d3c9af872d0dee0dcc91383770c0626e49528e95136e0f2c33380fd0bca01a40da84e31cb639147078e61015e37ea0dace35036a04ec72f8e0f119239620dace091c021e9470540fd81fa1052057c1b5015d11be24a848b1dcd03f6854846f1cbe38d47078e571cc237ec07e8e5888df121c7b3904d1eb640ec827904301fa3e421bbc6af216a1dec3638a0506ee143420ac5450f290dde35180691cbd0c961eb8975082a1d2c30789e721760ddc711834d064a11bcaa3877d0d1511be237860f87ae183c3528e23049e08fcae385d30f62194431e852f06d21ece38e843e8d4b183c20a874b12ea0f5c3d9929522c21a9491b47b3882a1d2c29686f507ee202a307c7b1082a1ecc30783248f6725d4a6384148f6314b471195c68d4b0ac405b80c70196200a2c1c65705021a9220ad0b107ae08fc127841523da47140e281f90162174c3d884412b8e160c31e87b30e3a48fa3d9c415238a25d486092368f6310548f691c5038a07e405895c70a59160e32884158b06105412886568bcb2f9c5f78be522aa2faa2c1c06f0c7e50d2099c5e5026510de2c184368ba726942e945e5a67a17923d5c513236613dca9847a58c2a1e92034c4870f56054c7ab8eb300d23d7a3d5cedd207601a482744879fe2054c7a1419f833e121a3d2cce51982164466640fd8c2a03f23cad03b11ae397213ac2750ced1e463c290a304ea17d485747858cee19e404485b4876b0f5c1da8745085d1df619b863d0d251c5e7168fdb09163f52358ce3f1ffa122c8004699a0563d741be8ff280b7016c34c46af816e031c0fc46a79c460d2c79b46a587ae0d2438d839f07fe0d2438d934e888f18a422390af1d491a6634c8e3c8d4732f466592c319b51a6671b84831c71016e02d849109163fda02dc05b1ff5160e8f385828d2743dc213464589c61742315d26500ee04b41bb46038e963892161c6910585135e73684d72692396a2f2c55b0aaa35422a2c5451cb6122472b4545891a1aba289c5130a89174e9538372890f121c818459b8e1a50322c1cce319dd158e28690468a8b353c6d085910f09144ea9787950f09135e99284831ca9131e991904880d7167403544879cba121c81d446f89fa42ea234c7190692279c3a283b507ae202c1ff8281269d10de6738cea882b0ed43a2872d0dea418c29691fb0c1a56b21f2d4150e450c16474830507de046c1f2940d0afe2a22209cd070afa344a1f7d29315010f9e22985810afe340a081c103003e33d21f2cd0f1956503468343dd98ce315c621940d18bd0e0e2ef86a1283e14dc30b436d8aae2caa1a3c55719ed0d160bc83d50c063364788831b925e3a7218cca170afe2c42182c70710ee15fc53c42df8a420afe061843d0af50a869228de9197509a6383944884c3487c08b844f241e) (ReplayFast.packedGroup 6 0x99c9a2829d288e1c8443e87c52a9646e483f831884cf04c489090b1024a089c02391bf06920dec13380c707c609c43828703193a253455e427187a21c8443e888310f6215c3af908b04e24efc1468c94818f0d241e890b1047e031caaf827327010a366d48daf168625b46d642718e42221c3fb887d10822cec9198db1168a2adc8c28c9684cf04c48908e23216208fc953824f122a049411380470b6a099c3ee84bd0e021614390887b211609c46928d1d27263482138c72110f6208c43e88410b0a377c30292330dd6113c22684630a8633e2133c3491c4611d2124c25f0bb21862105c4f10701061634b950082630eac023411583ca0774555410daa1e31da023c131021a04c4124820b07a2011c343832d05c201341788115030a443496e8a74830b04c41bd82f1001609c2098c131022a0d2c19283b70256537c3d982fc826304541bd8185051a0d2c1e886c9019204c427584f10056099a146c1850d1a0f44023837b0cfe4804146834f0fce50da146c0470cfe0f449008271864a0edca1a418586f60c941e8834b008e0edc3298647051e0a640c282710e8e480436d85d528063a8c9118113039614b48b082b084e30c941db837b008e194c1478299030a201212dd46b018e3a620c2c3d11d1a19fc10583d10696388c958812d0f0a16d41578675254e110c4de84bd084e517c0c2943483bf077c532418583f645c40c28c8d01fe46e42de922d1a05061670c89890922270a063c0c70562061208ac63d008f0a34023825104160d2c1e88325076e0dec08a800b04b632946e18c3d1b7a1afc2ce8db72752177c449885704e253ec1ba4271a75222643fb889310ae0fa46de8b4f0cbe281c14e840b03ba0f2c15a82b7158a0664763425b808e247c12d811506f6002c19283b71a71096e12d804704a20f441bd811500160c941db828d0b3a0d7422c92b104e20dac1b3800b09fa4bec1b4436b854e0dd21b4cc3312e22aea1aec11506f6002c19283b7051a167412d804704a20d741b4836786ce0fa42238a5086d32d1c1b48aba86cf4dc444b875f2a022c72146c637008d096e1bd8115064a0edc1b3411586f6011c3d2825104160f442f4834b06d60154aca8125141d011e1bd8325076e011c146811504b60dd415382490416388c45f43758492082c1a583d106f624fc1e580b7063e0b5c0cc918686e756a4368425b801616741b98ca5187a370c50381dd04b50dce0058d39001616741b38f6506ea0dcc223c44706d22baa223c3e903ba444a1bacc33131a2aea1b9cac114a22894a81851712d90da60ee842086cf002c632425b9eca2b1208ac0471c460d2c08a94df08e6115c22e825a85fb082c127823f06960f44711837b12f227040ba918f2446443c14142f186960dec12482ab13960c7c49f411586f60c94711828d008e0edc08a8369041608fc127837e822b0dec1e8834b05e2388c17e820b2416045422b897885fb148417e834b1c460c941db81250b6a0d9a1b5c15d055e09b40e5436986960f447118125025a109c2da8185055e24541b3c71d0dfd0bc69219223039e0f1a146c641008d099e8f0842683fb371406641cb878a10140c2c3c503960f2a09fc457254d011e19283b70cae0c9414c8f65008d04c6065883528310286098814b1b95011e192828f04160dec19283b7008e0a541478287025a0dac95883671c4637a4050916102ba0612050c267025a4ac47118de9027e184c1ad8369254e22b4223861f0dfe10f438080a1196e07f4279954d051a109c5858585213a1a2c159837308ce15546b482f11ad90dce2a282f11ada04ec62042f1a18e1a446508ac10b2630e20fec2f103fa1ac438b83772556215479a820506e60acc8c787af0f1218ac3d387d124e6460c70f41fd85e211ba050c9cb0cea0284397849b09e65534643858503fa18a41ba85e5101633b21bac3751e760aec8694629944a2bac57c8b510b2707743e9449b8b9a17542c281d50936314c67887d317d9126e2f2846e85e31abc2aa8d691ada1a446b24267825a4ac47118de9027e184c1ad800b0b26451c4e5815d06d24a9c45684470c3e10f422792ab0cea1cbc31484f32a9a0a3464381fd0abe1c8c441880f0936434c1ba8f3b0576119c0a78fb31f420bc413346298abe11ba133cf3b06ea434c102859904cd0a368c788350a21011e19283b70cae0dec1928629051a0f441a5820b008e01dc05a92230256041c05a817f267e2812138ce23254e53a20c2c3251c460614105834b07a24ac41bd88ad04e214b490f86f5084e03243628f7c8c530f447b288c9064a0a3c958850d050e0a5430983b706f61d341ad8e230696272c10582f7001656646f4861f02661bfc65b862908de461c39a80b7059e24fa464c325051e0a1c14a837b076e3d9440292b10a1a184c1ad85ef1c460d2c105812d026602840ae8369088e187c464846f8e2e0ddc358820506e61ebc3d3846f007a45f2237c46f1bad0d3ea1d834f286d23261f88cb6918f012c03b48c5894a1752461d40303ee175245fc12d06fd19962fb8664915b04b44f948aba53214ba454c46b0aaa40ea192c3d10649218e23485d090b70f5c29846658b6a1994043878490a705e429384bd0af520d606593c29067176430b922f0bfd1e9612880a88cdf02dc05c86c68ccb1afc2da866f0cca02f43d243259eca)) (q (ReplayFast.packedGroup 6 0x2a422d81e08ba7154c62b42f18a8a080432385d3288e1c8c6338a89110e1fdc69b8b1f05e245622e9c545008e0804054845b002617a4aca845908be2604a2386470c26174c10285e50061184e39188830ebe310c65a8afd030a32c22f2c723110e1fdc43d88232116220c3af85e50c26187c58b8d29230a2a0230fc46b105e187c0c28a851a1649ac9ed85852685187e58d8b11272616149ed461395962e540c28b908bcb2d946318a5518be1a5c93586ed2825174ea23872311061d7c62b8cfd161e061467c45938aae33222a2c3d1015105be37c816f0a610cee01a833b2331150e3a583cf07ee4fbc21581ed0226145e2979311277113f60f983db26b90cee07b846884030cec194820089531d2c2ea427986a609e219dc33b0952080219dc01304021a241ec82e107ee0eb4212885501363bfa100c01304020cec217447588ea552a217c351079e0fdc91b87fb01f90cee1d680128403004c2f480a908b2117caca8981040226d4102c26f02b9080600980a908b2117c102845b04020d72102c637040a13f434086470bd202a421780cb04ea565419d44fd8152191caab820508b650dc27e93310d2e104a27ed4470e42220c3af8e150a261a8c3d586ce89bf168c826903b208e397424586a2840b004c054845908be08020e8c1d121cd08061e783f7246e0abc49440138402004c102800b09531a2484c91a108ce116422f89b5054e21aa009c201040a004c110449ba87e4d621c0c2af13690cee157805e84f705d4a84401380261a24254849b0027080413d800b233200d4271801319d216b213dc2010d02525c2f480a90026191c023871f0c6e09ec21780cb01720cec1dd909080270804009800b0702525a254d0b70015126e640820080271a0410095950152525c1ea817910a653c40098dc51d89119e23f816f1dfd0e0611081f307b605e4ab78e9d013a00d21bfc9db170d09a6391887d0fb20e02100c20106fe09a43239459266108061bf82690c6e21aca2c8201053a520c92d93b284030dfc13494590c9a119c1bf82690d1218dc88f886b2102191ca2c85e901524dd404184591e6a02e4100842e84d3191c134864d040a011c1ae8521240e487c98882df02fa04ba134c04704d22e545fe84df150909a631b864d008e081423a94c910f6422c441875f10fa215c3ec849b04d210dc5ef8b770da24fe465c8afd056a550a24dc49b150509a6a64887b2116220c3af887d10ae1f641348d2d17f22c5c5c8938528e2550a134c68f29c609a43688b89161e2fc415a93cc89372e4c9468bfa88eb23a4ae283ef29de046a237c4f71a350806a1b93b3079e25dc9d1815d040109ee34085e9210209ec136827488cf157c8b842058c8e02a431b871f0e3a1a042f4959508b2117c4bb8204889b13942789202888f157c2ab8cc4884f42cc29743d7855626121e8c91d00a2351a1dbc3b70ab22dda1dbcb9d0aa62df21bfc6370c8e0dfc00580a92b2a116422f897686ff002c054845f0bd21a041bf43ab996a156468b438181fe43544af437f8e3e002c38e820486f745644e69082840b1bfc99c83d7085e0abc0658274811b08142cc808c86ef1a348f94375963e319c696896d1a650c9662c94ab18ad0bc60ee8c6684b7050490b84e684a30b2492e424f8bde23ea11fceb102fd05ce4d5911c827f569c095916908ba115c0b98030826324642ea412d8df219d2037c5571a99011e03783d10696011c1d5871b04ee50148708125820a4f22063c0b100ed01be7b2812500de031c0968651286904b61bd81312162388c1e8834b24520c94128823f22421a2c39a874d0e3204b2063c125026242c41a5922904b60f44861817d064a031c1f191211c460944127823f044e01bc1bf813f0ca204b450287010b0a348c69c8d31225e4a2209fc68b275a195a092c1312162093c711823f04b63c4489083d1024a174c1788e8d027d0bc612d81312162093c711823f1e220f442e984bd0af64484092834b064a0bc407e825f026242c411f824f22420ddc0378251044e34d46918d39126e34aa12dc13107a242c41ba9121047e093c1a5922904b60dde7118125122a16d4a16804686eb0dd409884a921610dd6037943502620d2c858823f245244841e8825b04a23a3432b436b88d620ca133c26700610da604d8e970ba90d9e22e920a851b19dc33c85f5097d013648e804d1a8d01be0378819008d01be037825105190d268118e4f202e0ddc7f18ed70d29044677a8ed91bae3bc477395bf1d9500de01b811080df01bc31e8131008e01bca23836706920f44858823f1c46093c11389150ca60da435e82fc86d31c8443e887b10ae422c1b493bf1a490da6390887d10822cec9198d2686cf0a34037867f008e0d24098837b06ce46fc1e89121240207ec07e840305220da207ec0fd078d0da603284e686cf0a04146413f8cfe04fc3ee84bd1a961adc2d5434f8d7219da133cf110f1d04fe3c280870b6a49ec018406f8262011c1a4806f1c460a34127823f04ce011c09891bf122a14bc1a7852d027e0d762af88e8869f0a3411f824f122a099c2978227288e487c227813f24c60bf638f855f197d0bc61e187b0851b04c4858412d824a04b4018843f115909c67108f99126d099e02383490262099c037c71b04ee01bc2f7933284cf011c09891bf06f60f448589121044e) (ReplayFast.packedGroup 6 0x52021b6c329056600e499890db10f6422c441875f080e261c4c5813d1396520a123c4f510820db42c08453048e285a1b6c8411626340c123c809048e4caa192d57516250c1613089d721b621f442080390c7a0c142c08a172a3e2a02182cb132a3e344a171d575142d09860238039275503f62ec949e807300e44f383ad06a20f3c1fb8543050a03f2101c70303eb450c43e884109f2098490341e389f2487c6c58b90830f1a5c865415d808e257a01cc20100720346ac28047171e568424d8bf68073080401c815d1782011c8a38cd701a10576aba91470e4621f43ec8add251a285a01ecbc1007900e601c8641008e257c2908201261100e601c804704022f0466b8c3512be0346391887d10f62104ad080ff2b8a0cfc0b0403d99ae257a01cc03902ba0804023836d0e3e1d2c1e783048073080c1e88fd1064a3b7401e848102ba08043a585af007203442ea90472806061c2d684f109d213b40a3904321020a147e68090830f07d41928edd008e1d2c203871f250a167c90383050ece033420f810705c640447c8818710e103462e384ab1f5e56bc9874039808e173482681e30856140c25084ab2b5e40c4296903b1cba3d6c9f3854101a200e482143d182ba080411fc71f0cad080e61a83d102ba0804023874b0e3e08fc101841d060a0db6ad084f906da13feaba8b9889f3450c43e83191e7a257a182c73509f21a2a101c74b118a487c101423f8e961c7c11f841d0e6a1a2c18284f9a40e1c743b381070cd2042211fcc350e4221f43a588c5243e08fa101c2030a650f46100804703c2470c182cc350e4221f411fc30506ba0f420aec63d160608fa08cc5f702b9009e013811884f317cc13c44f58afa48b226ad285117106e60dc84d489b71a0c4c24349a5361f72176c0b9106108fe100823f05da1a340239437069212a67dc8585085746bc903435d97323cf458f42ed847e1b5caae423f85da080411f835c87a330d4390887d0fb20c1427c435d808e0d72176c23f05da0f8c02383cf1202421c9b69436847f194c0f0823e860b0c64ad0949b12bd08fe11f865304020f3c7468c350e4221f43ec884110f6011c18284f909ea34b422785d909fe3cf4a10940f15d908fe1768749047e074c26d423f85da1d2402383cf07a207d439a867f250a08fc95f43d1879e0bb43a483f90baa142c4c88d9f0dfa5562176c3d1066e0bb43a481ed25e90bb617683d187a2011c100835da86e0d26a20831929364eaa176c3d1066e0804192865308560754254867f0f72141484f8299050e49041ae8047186a1c8443e88410fb20c141a4811109f213d42278d2d092648cc15d82ec8a0b10ac25486db240513fe0238b9889f32ad45dd928d185913d695d932d1b6912a619b86530e921b942e38145214e07849b995411eb510ae19b83d10e9210ac39986e50a0a16b43a485d087a3080429083d12256510444d93b287a3011c1e78e8d19ad0c8634189cb1a8e46ac0418097064226e49e786fb0b6a05d48fa41fda50e12e40fe423f8b3e26e2026c2ab123a0f4402680170036482c23a86fb047e47d223ac327279e12fa233c3c32add09463a592d907ee094491b406f8aba01ba1eec1cd0b550c8615587b51c861b7c275832087571a0c15591d11d6248f413a439987c61a3436f437b93960c24155914311061d7c3818bb71f6a0e6434b8bb286eb55d458f43258ea2027c25442bf8e920e42134d2812655080e08b8268840318dc0094103a50a148465d40138c9a004a02fc8792b961742009c0130206080402f8351003a119c22f8459136a17b415394ce80bf004c081805f0c8e0804a238723110621ec425875f2116080ca23872311061d7c425835107aa488415f83750e4621ec411908b06f60f8c1e2829d07561a448e494ad064a33321d5c5e519650e0e1a883a7078d0dee91293710fce4e44316875c864b220c3af86d110f6208c845887d10ae17941928d73295a0c4c5984203a88e157c22384ff040610dca8042f187aa02d40f581712376069204cc26f0131024606b8090857f33f469b8d2f196a5034694405f8026017c081420f8b3e12ec8f0420588d6438c2a4851d026902a632285d480bf5654054845908be26042f4820500bd080e56b85d3188a313c1c18c4c82070bc4323820f0406040c22d829fa43e0f9a081d4470e46220c3af884b0c260eac08191708407080432394470e46220c443875f0fee0dec1788647041e0804a23872311061d7c42583a506ba0f749428521243e4c4422c82df0062080c223829f06ea1a2415f429f8e4621ec84588830ebe21f442b9225283a1a44aa1951107c60fac1f6950122ce1b3c14f83170472133c3e088d50f050e9667d85531965083e326820e8207040c9d9437b88b614b490f86f908fe184439783192a960dec8dc420f8c8e1c9c441884b05e2083c69b8d331a0234b400f8cb8841f004ca23820105e2191c393887d10ae21ec84588830ebe212c1bc8475041e0f741d291a91e664fca1d2c87b211621f442b8d292a864df49c2829d07c60c4c1a894bb162d083e63089991a4e33ec6598d2f246a11ac9d193930d2e1a6c27c84f51116187493a820f07490afe29083d308be116415f8623078608e2309d3b70c710c16a23872110f6208c441884b060a179447442df82fa0b7a2f2cd271a124ae467d42f185e2))) (q (q (ReplayFast.packedGroup 6 0x47d41558095080612841a7416b86a2473c8fa840109420eac195816a894317d40ba85b51e0e025c6a3449ba5a61312105c20b23c1114e09494f10a610d9e094836686d708c41b5441f8e320cee37c86fd266507460e481d10675099e9058129024616d4133441d8d22141c39d44119eb24cb2207d31127810fbe00b93110dfa4f221e8c3eb220d0ef61a891ce870b44b4996434d869a34d2013c02700610dee67f846b1a550cee290877c865f09dca02432580a60972092c12528090c8638193de85430d44150431183da3f02171d5790cf61aec9f34059812e092c039845d02520162130c02b06a609bc9e44257865a4d1a119c1750795082e105867480df011c037422b8e92456a0b0c7ff29cd028e5a589b880df095c037930300de09840eb872710fa21043ec89af1732300438480a3067634ca051c68306420aac1928227169626e411585fe80df01bc2ae81d704ae09848a1887d00de21ec41187e12116210438182b3080e17e40b0823301460b8c5fd833f0622120467d854f0276162c86683850a921bac28e832f0bfd0c46a8e948a8467075c20382610566450c43e88830ebe058443d908b108223dc47c813d05c62e4a0b0c1d7046609848a1887d10f6422c3ec88410e062e545fe82e3067634ba037d14310fa210443d870304c2095c18894d900de508c0b0406fa28621ec845887d1082075c171806e8623095c119914310f6422c441875f10fa210413082b3080e075c188837b1316261c09e8d1505c70ca41ed95a505c50dee8a1887b211621f43ec88410e06075c4f182e306f63672171c68306420aac171832486f7308c19dc5db222a4982192c32907b60c841559347239e1ed4125823d07920d644ec81991ea50c4612b823303ae450c43d908b11061d7c43e88410e06098419482b307b6101c4828bb711fe240c09e8b930d060dec1559347044e092c11e92630bfe113c3738f5307c651ca051d14310f6422c441875f10fa215c38195111676472c750822d027a028c3dd42e3844e0f8c37385fe84c3098417183e304ae075c9b6858525be0c442c494dd2aea2c42171c25703ae0f6c11082e30622075c1ed822105c60c94aba94c2864b075c1ed822105c65352188c32529a90b8e0bc88bb025253c4905425783ae095c19482e3006a075c92e83f906220fec8b1431182f2291c0fe43058a2200d212bc2330bf2095c345949703ad095e0eb928703e61d2c1ed8257212e174415f803511ce140c20784fc84af075c119833b03ae4a1c3a583db24ba0fec84b825701720afc2d682e3a332075a15fd20702f2214c941812912ee1e5214fc5911711095e0eb925d07f20fec94382330e3e26e427e83c3006a13946cf86270cf907f629081fc8467075c15f81d7066e497494383fb07f2466449280348457175c9e742138bb2432a102c2ab0395080e1f194b083eb1fe48a841e38d1a22820ebc047015a2d543848071044e075c93141658a62014c08ed15f025d03668b092a2815b095c038c04700e2080469280710402568408e8cf7007231744c78703228621f443d8857211602b468f81650b0a16542cb92bf23c2078c69040ad840201c401c8c5d171e04748a188870fee29fc06c8b150e0633dc4c9898f068e077408f926b2716456437686ef015a348208ec071040200e462e8b8f17ee047467b41e3895e54443489543062e0c4c32e8213084505961a895a10a42507c39e8d1d07c64e7c88580c2815b194c100807106f232bc0b187070e4621ec4118883109611ac86590e30c36137435685970e6e228c8a2875d0f1202b20b1c63d1a3904661ab8118823b349410080712b420cfc1f49207022e4d5c86a87d721161f841de40d986a20dd2038c04700e2036406dd4370e06520c930844f053d036603880db2aea013406c40db80e24eaa06cd21305c501c60f1803901b22e64aba835118ce2a2458f8d010e0e42242ab80db10fa2214443834310821e743b087f700e1036e875857f022e481c68740d983c600e40fa8351040a08ac06c82032a8a346411a914310fa1f6408e857f110e1fdc442876111061d7c42b879d1082335cae2954b060a1a4403894e70d9e157c3ff40719a3208b411a957503ba047c4a68163082205941f180db25d6059c0c8807b109e1dcc3b5875508a201c206cc70312be03645c9422b8e0646e406c8c60840b450c43d908b10fa215c420870314aa2a0c51788b105c64a24aba9545045a2a14a059511244a3a8418b8a79037e165421141f58e0600e41e8804d07de07d456588f92286221c3fb887b10461c0c0ee914522b210441f58b950622194c31e8b7703c22e445c485d92822432c355822b04661cdc10243ef96ca55d457843d1809a0b8e1718a2e86eb473c87289ca86db0f8c184875c860b571443b926083c7078c023830506da00e4005804d06e90db601c800b009a080a182c039060a011c0058b6516aa2e543848b99107a0fa434694f511422b2a182c0470072002c61a872310fa1f6418295751a320db444d8bf9287a0fba1b6c7d9089e17eca108873067e013456e43059722257c485889a83c700e400593b503c6011c130c3751731078e023863d0406078a123c047275500e601c8201288200e43078039286e098401c840721b621f4441887b0ebe422c1829331048e0acc194836d0b0222d4458813d1396) (ReplayFast.packedGroup 6 0x1767f080f301de0172053c1ad0b4e3fbc17482eb05ca3f9c7ef80a71d9212d47f4919101ce38d225ac4b30ad211de1e18f8281cf02e421d849f08ed029e0728e351fea169c7f780a702da3fa2048c1ad0b4e3fbc06784fa80030004764807581ca039c02ec5a31c6900ce0d685a71fde033c2808a370d96170c7fa40018b4e3fbc7f984cf035a00047cf80ed1c6a00cc8ae40099c6a00cc2d38fef099e06b48ae400180f6169c7f78ff3099e06b405b85f30ff209fc02e8001001238d40778fe100ea3fb404884b505660aec15b86591f8647347ef407580ba38d403a90ac8be706b42d38fef019e45420d6c5a71fde02e42408ff1091e12247f481ad1fd5179678684651fd9174e4718fde88cb06040c18f83020e11922e1c6250cdd169e0788e3501ea168e7cf858382b63fc22aec0651e19150e0bc82ab0a85156618994288a930b548a84545a922501a2a1c8c126690dce09591688587489444b875f26ee21bc1b982c2840b0eb41114127840a473c18381268a271c3434894a4876b169cac091612a7e4b44903426da71a2e1a0e8c1d12a4105561bc813b01423dbc14c9135255239e47de81551e51028624080a12a1a11ecab1802d02860ed210fc26d043e072a283c74725b201c200cc0192ab514162b085a289eb1f3c6cf85cc89bf34ac69a93931a71131e1a8919f008e004a0f7c1ef019911be094891488bb074c4b2444d827621d417787e50b0a1fcc908443f99021512217c3fd2b0d107e1268200882f3cf43fa43ff87c60ef21fec2270401093e38d8277049d0fbe38b8fd3092a122471340c7802a031a1c4c38907750f9e39191430e0a33921d1c259048a00c21d0c273202d0b9e17388a2873b346444641cf839e0192150cdcf05410e6e74d8530872b01bc00543939a0a164467b43859cb2397c2b48e0e86d31d041c8434f842e011c12e434d870a4e4a19bd1f50df60c9a19ac68f11dd0cb69bd8848864b189493343119a4a2fdc1f48c5c850b4084139d0191ea214dc7a64261a26219bc9c386c684b737b477b825b19a2386a12dcef71bb637720efd5b70b590746948892a836b44c444441afa48211f4ab194d082673c846f28159029a37f2098d03525d5045696984be814311f423d80b92bd500f6196847a807300e419d803d014214ba01ec069267a1c7c01c8ff1007a0cec08a9308807b0de4022829705223b748088fd105ce00f208ac65706763fc4296950d096e40ec2d184df209a1b64457858681430d4409240698072004c0508115026601a43bd833b096d045601c871907de04540918351279104563f6812f13023b42050c1150266028208ac41f0a5d00e601c933d051209dc1378013022a06bc094812313e65434a8e8130835f481c299852f2a1a1494098c4df28be096a08ac28100e10286903877a807300e432881330ef65474a1a4069826607ec7d7811503bd00e60348013051200e4050826f0252245425b826f002609dc32b828900720284091812900621c6409889f30e3210fc1c984e6826309bc09181290062143413b913108fa0d440b5843f09ae1412050c3e1210a481c28685a30f364c1c35185130f5611ba01cc2890a1a09dc05087ed08f600e2050c1fb014211ec1cd8f02814307ec05081d11e0502860fd850d0b4602843518e5f1e3e05547d840a18b4607ec7d681af191a02845d39351151902862638e5e80d309dc32b8719051209cc137801300d21be437e85230a422454050812904420f54a6983a1210a0f0c78191310d8e494a050c52107cd01a613b86570e320a04142828904de004c1a8942d1d224c2411083d5096e17d41d085a3136a0f8c1ca812908a614c41e18051260e1a8c78181d50a1a06bc05094630826519c8898b1a80734e5c2c14013875a06d401c864d04ee00e40098039075a01a432583ad02664a741a6856280d3516427a40138502004a01ec599114500e61d6817b0e96141c32a8e93069e098401c833b024a4c44097802b020a0e741d183fd07fe1c0409889191ec2105c2e6844d09da448c3a58e9306d2194c08b84810536089c1928bc100d200f4899836480d316740348e60807305ec28383f7050a0cd41d68e9304c21d2c8e3826f064a09cc32a831100ca033435992a500720eca130c52f0a661bd4292845d04c255b2039c073237a09bc19d852e82f7141c32083ad036a15242a1826f0a0e0eb41fb83cf07421bcc2ac83ad065210bc1fb93ef22ca44e4397833702f6196a19bc33713f23a6425d820a8a9309bc28383ad27de0fdc1e783a10dea15240ba853123ca4bfa2a4c3cf07ee14c422e845712520f9a19dc6f50675150e1fb83ad084a150ca4992f30739150e28383ad0a861acc137852f0a92156609493c08a93195414080712869150e1d68425038621e4aa7450b82264c2200bc02b002e0972283d0dd1ed24a7432b45058b461afc21b86a320a1080e28282030a5909e615382788a0b1a242f682450c21080e37c9375122903e607c82028a073c1c16b41018e160402222d24127ca11ec222857489fb1c6488444f98d02525a27ad55d0d0210ba13ac5e904e9080e2ac90db110a20ec44782030b850ae615c900487574fc40b743a186a20e841e34355a9221e421a9c1992235049638d8124869f1bf41a98355262214bc9e0812e865b1fb4971432b86a20cb43439347239e)) (q (ReplayFast.packedGroup 6 0x9d62f48a0104ea19bc2a24325a5122e4a180d5a706e50bee79e87f110ce5282034c71f0caa0ec4325806881830f8406042eb808e0eea172d0670a823dd216ec13925110b4e0de937085a3194465a41cfa2861a44a8888830b021f9c7dc82e90ebe073c367412f80aa1fb409793970c0e0422048d59501210176388805c80930f8402442c389c24502101c45b0405001e07a80068563021c1c0405f820a017a13ec3ad04f90a2e34183d684ff17bc33242458e120fa43ae412197be32bc3258121048a07d2124c3d5200e55a4a354245996e0d4412283d5200e0d6c100841f0482430c0ba89f4848b32dc1008253048223a416f8459250a00c20faccaf17be048432581f503f2191c31b86bf086e32dc10083e7044e0a3c9ff887d1dbe1f641b2818f14d107d665781f50482080465b41f9883e32da0fac35107aa401c65b820103ea089c129887d28ae3d4a090c64b196e191c65a84c70402089c126824119521c1c0fc81210c6e0912090c4c70402089caca8ca90e0e1c8c43e87d906be0d0c1a08365110e1fdc43d908b1106212c3238cb50bce092446788d315de2c1c9c9869726e2048486481bf0b2a01741e842498402089c26381ab18850916383872310fa1f6434085e929ae1844113825306ca045c42d41f998aa06ac58641f58c6e0f9a0f6c6471969073e07184cf0a9107269a3828b1a8d070e60f8d9b07d23212069c89310ae034a0dec5d90d2e224c44a88971082210c3af932d1116120c36741ad8e261a5c0d641b9908609220d6c3e9176906ae391887d11061f143af80c5a0fe0314a8041978c1a0802048c091087d0626996884110ce20fc845869726e2098c9c986e11e01060e34b92e882db514c100414387b2030209cc22700e103f634b80fd026f53fc367410f898e01ba085c3d328dd014e22d920500a600ca079c87d0fb20d944af40ef8bd61842074c0d50371039e1fd92f481bb011c01140d382f21a4475094e7053a12bc45383ca819f06fc1f940b78d220b0a055d2a92a2a043a052d3711e5a007a04fd23d1141024e0e98eaa812317a4193824504b2565c25e803080eb0f3c15283f9079101ce3488dee80c71c141f2861880bb11b42f08616803700bc00d825c8093025c16e403f832e398201bc49d2a1900261ef89d0800f171c2874001800e3e7c0008e351fe2121c0ac88791e1900060008fef00123c342559528806704bc085852c801300047f784a7026d00060048037000e3e7c04f80010012001c7cf805d007e07dc03180a501561d2c2038037230201247f582b3114a0b4c1688fe1229e00ca01fc009006e4604003803f1f3d018e0048037000e3e7c04f8001000e3e7c01b800900ba07b48c08e3501ba1d2c20380491fd6133403182d3114a3f0c16782d100e5017600480491fd6018c01b80071f3e00040fc81fb035607040e381c5080e3e0c7f98fe700fa017450f91ad056604e47f0405d800e3e7c000800903f200fe0e18f43006e38d40a5803e801300dc0038f9f03363c3402e800880e73f8487c8fde80bb00dc0038f9f03363c3402e8f43029a3fc202ec037008a001c7cf81c30336020c0398144809300dc0038f9f0092011424f809b0a65012601b80071f3e002401fc09b1e1900de01f80371fd2000424388dd1c6900fe0038f9f0386051419d92f2806f3b2406b8001006e120424184911fd638d41488077052e3f0c00d8fe10576379c78b87771fea1f5417595d0806f3b2401f804900ea00dc02e80891fda10d422a405d9c6a00fc0038f9f00ba05b48ae87690ee216049a94037809238d47648801006d01d60248e351fc23b242808773102e207c4278de713a60acc15b8fc31fea3f7c10b8e6f06020ac47f686592bb901267648093003601247e18091052e3f846f387791042274c7fa8f1700e9024e764800100ee024625180759fe21ff47f5405d89a2133c7fa82fb1fe5001e003805d1e1a055c7f8405d8b0638d400088dd020a073cab38142806f1db48c840099c6a05647f840079fe205447a14001800238d47f880b5090e05642ae40019fe200040d685a71fde033c05a80e501da3b247cf85c100123fa400381810312060c7868f8308ca3a647f68561099607d4259400781ca3b242d38fef00123fa40038feb01de3f840d693530ef220844e98ff509460c92004c00701ce3faa003c5a71fde13340768f9f01ca3b247f88001035a02d42ee881f103a201c40a877101a63c34004800708e214ec0328f428013039476480ed1f3e034c78680cf016a023c00481810306158474c8f828013033c05a80d3011e134c2f240018b4e3fbc7f980010b6e3fc2000cff300023fac03a8ec9006e3e7c0768008806f01ec03185a71fde133c0d680cf006e09fc8a84037806e169c7f784cf0b0638d40778fe105d20b947f38fdf0122207440a877100ba3fb421c8e9f08ed017606780b70ce2379c7e191cd05660f0c25a8092806f3fd401b805c814f158496d403780f6018c2d38fef099e06b406782eb146e206c4099111037a3e0c0e48f42806738d401b8fc280033fcc00080a71fda110c0198ec901d203ca019cff30002029c7f68443006638d407780f39fc20bac17285d31fe900ce2d38fef099e00cc7f080f30b4500ce0d68033103e14063b59190896b060c7c140a78b4e3fbc2678091103e20743b58815014e) (q (ReplayFast.packedGroup 6 0x26dc03d80811dd616bc0c0817503ce26dc040807b03264184002814d1d69079e0f38ebe88130f84204841d0349109e2e6875927b2149c2bb441d83e207ac3a182a509e91026a9d874302f20fe6261942487e70f5c023865511f20f549d6807b00fe23641f986470d0218d44cb8949133e26648ea91f729c50fce4c9807d010201ec03f85f926261f0ca8e882712f6260c2b589ac87df194432589f087cb47548f4915887bf4f3c051c6830556028a1ecc58111690f5e03689a687a354fc1db439583ae00341ca83d1027e2c4c1ea85f90afa2c44290885302f214b4229846087a304fc1ca806f0bf20ac4296953f22c20ede1d48e7113b2351a1d4c2ab0d061ed419b957f0cf10ac637c85210a4611d2123cacb0a862e2a09fc06f027e0e540eb824728c504fe1ca81d700de091c0af800d05622c4c1db83a92486075c0ba82b100de0e54123871f055604fc1758b8d1a06146c2ab813b184a4f342eb85fb09b63d521dbc2b119e90ea615881d707aa0e540068b1319ea0aac8fa83c9067a155ca4c42b180de075c1ca8247056215f467942b183ae01bc1ca82471e3615f443d908b28f6343a123c3d524fa091a093c34b024d091e1b3885302f203e615889770795003602384ff07a201bca4d82470752003444d844f144d00361e8806f075a091ca4d83a9171a450c43d908b11061d7c38194d5172218f413b8b950002163490f844f0c820edc5bb94e501f21b542e2858f0b160c3418a800c87a30f44123d49b048d0f46023949b003a0acc11094d507770f54290885302f20e2c2298976802b00548eb40a1ab5e02847b74029810e022405e80bf00510ed6859807701ca06921d2c02f0d0617dc1548346870300c44bb9572868f19dc8f8867a8677403481384091f550cb6299852d25de11ba14dcb390e2a35b2134c49d2325088e2b78516843726e41e3414384d24fea036c3b900d904a62f78625214219d208dc2e108ce0b5a036c651008e01b486e81290236088c03690dd02522d840a18b5705362e3432a8b5308d603f410d8428853701b486e8b6102862d5ca4e865516a50866837956320ed04a60368143025218fc86e865504322e9416e8b8684331954196833b027601b486e8219171a17e414d42198b16086214dc7450e5a1bd414d433b80da2e22196c65500da050c094863f21ba192c5cf8caf05bb04ec1964223808e0b740368143025218fc86e8b5f0276088c196c46b0aaa02847b792a91e510b760368047174501b603682dc8447195465a406d8ca2088c036864b1a41088e227806d02524374196865104463c8c57442238e8a01b419690dd0ca2302c61f81430bb217e4227872d0e021bcc31f8655044632d4113833b0c0220fc41b859b110230dc34691d084470ca43a2822307b2195439686f50c7e43748b084270d250cb619f81430bb2113c094931b06c101b60a1812905ba113c1a3806d065a4cb2036c2dd0d960d6c03685850caa192c6578381074a0dc469e8e930afe2a3a1d2c7450c7e1954a86864b0e5a1bd42ba83b5082a2374894842a87030b7432a864b195e18fca8688a9028501b6036864b19ed01b60a1806d272622544218825068e1a5c16e86cb0e8a1cb4380863f0caa192ca868caf0c3a11ac12f888b0dd6152ca9e903f232e40f21a3c65500da0b742278143068e0e041a6821b04c50e0631f82dd2a1a050c86e8bdf0c9622a460343478c9601b416e844f028618fc86e83470bb24cb41a68263107e20dc44585b326190d1e0908c07293a3072036c65500da0b740a181290c7e4374a86834707020e944548d52874b437409486cb00da0d1c1c084f70ab6158a1c0cca919b604ec2a88f5b25523c721b9d06920f2185480043478e8a1cb437a835b0c960a6e749930880db192c0a190dd185a176416e844f0e8a17f441f88370e5a1c04607865517de11ac30d825f11021a3400f8c3b108e2044036829b09e6155483d406d82864374607846b00da155424c429ba1ba30b41a3822704620a6c1948aec868f43745f787450c7e54341ad872d0de60fbc8e880d885fb192c6a442dd8e8a4b220a1c7450e5a1bd42968143089e0b74094863f21ba192c68e82fd26562c5a17ec8490fbe502411890d515c9050e3a2872d1e161d1411191c7038a0f8c194864b0caa19441ec844f05fa1cb438086f50c7e4374859916102861a4c113837307020d1c0c9877d08250e066cd8d991b2221bc6cb43739ac235546ae841d1abd0d1ea208605107e422c89b943685fb1d1439686f51d260b741ad86550c964c2216ec63f008e2e4210dc58509e6480a10cc551252e4132094c1170e8a22aa08dc64b16b503ce07987268133011c5ca405582360e5402a855719f6026422792610e06340204cc97d0a66537c29681291712245468c9575044e0264587411b83c201541a38201123e4814113811702360d943ef8887032f450c39187071a01046e2ab8b888207144c69240558206015408d87070e4621f442082dd2b89046e02a811a8207015408d80550aa623a432695a080ab01541d280550206176c2c9813926d5040e02a921f0206065c65785531ab5040e02a80470206111c32382fc82071a4425440558aae4a149038521243e0154227845708b601c416f80310432086c3808cf703ae4984081889b1ab90cee618846b18150c9e7a286151ed9) (ReplayFast.packedGroup 6 0x60ca0887e711060b9c425875f0f12222c91a84cd01c610d2077c45901dd063e291918c819f1c0c18981ab2a222e4a047c03b0401022e0d884d101c20fd421683f280b7191c8a190891ab500ee113807b0f8e21a406282b30482094c263803b053a0af4160808b0d9a016c6338fb918ae16142c8834918b1016e263822706421c8c43e87d906ca045c0c7805a8117131c1209595044e01ec43486cf0d1a18dc8f9808b28a62764a2d408b811601ec43483210e4621f43ec8365022e063c0679235011e299a067ca5f011f0f549e3405b898e29541ea817502e500ee113807b0f8e21a406284c72aea0de44a291950d1a1b44367830d062a13cc0e783210e4621f43ec835f06ca0d0406782c1031e00ec04787730f120994306805a819f089c03d87c710d20314aba9195128a1a3436784f3039e1b4418680ce80b719340908f1705220a0402d41cf86f2110c21e864d051e0a4426b81f4819f131c12982410bd2565432c822700f622541bc83210e4621f444187d910960d7c376834105461ef43df87890fd243ec30c81cf0d52033c7dc41cfa65e327203dc33910fe01ea002c005039d10fe002874e827b001409e4135800a04d216ac00505a90ebe00283ae88730014849430b800a0c2a21bc005266d10d60029274883b00143a94409800a204a1fcc0050efd0fce002878287df00143ab43e7800a21821f2c3e50cfe0fe428343e58c7a0f9c43d908b10fa215c02383e5170e2e4c5c0941f27e6161425791e1195216445bd43e587ca0fe43a3823100e2456c57e43e59a321d1c0238b87228621f41f2867f07e618f41f743f9808e089c31e83f907ca21f41f343f98c7a089c3a380470cfe0fbc68c83f3808e477c56443efaaea3eda1f2c841064a4a2479e954516110f7e488822087b353945ca4387906a0e1a1ebc5890b2230121e0caf303ca2cb21bad45117550dae388836a858715542ad8d3a851715547038e79027611ac60a4283808e535213acbad166a55d46bf4239862621dc7da41e783aa13cca9b4037806e2daa0c4c3ad2271050615b82bb1f8d0456166834e81cf115c11c409f87b60fec0b880e7034606949388e4280fb00140c44079855617bc04f83df17890016002807910fa01f2040c1d700ff40941ca407980f2001403ed1430e461c1c4e2407ba56e0d7a03cc04711f21f1403d807f00f201f411382c111b101f603c80050f8a01ec03f820113264c4c46c407980fa1f640a08005010221ec845840700f204542a18071044e50cc1af86ed067a1ba48fa91cf02fa0f8c483868d0d5242544fb41158282221c3fb87d900fa045411383750dfa0cf437d836105164f7208ac07d0fb202044c98d190009020621f822706be0cf404887cc80fb2664002808100fa472a040c08113da04543238a02822b001404089ed04020504505914310fa1f1403d807f23aa09344754081800a020403ec85910fe01f2040c081132e079c08a863713ed079e0408997133e18cc4c94081810201fc2ef8662832305e49764141800a06440a09401132d05060028949028201bc0c88637000a450c4fb419192920504002806f0322264a0eec6bf055609d20c8c005083e236443e87c500fe01ec1608227000a01bc10089928283131c4a44115800a020403f9369228501f602a8726800b0f5c4a481150282001402388ca800b050408a800500fa1604472407d8282001408a89a700fa01ec0ee811f03221e7c19c928d2a5a23320a0c1e7000a269c03d807f03ba047c0a0938f07dd079e0238005134e194448781dd028106861e993ac822b26b40d08114800b001445a4115822a1a0c4d383d3275a262a08ac11503ce2664040807f0cc221743d0800500fa01ec45a804703ba23e408f819083cf06844c59545133d068600283d8822b0f5c4a44005934e0f5c002811507f1054619f9268822b045411080790775050603d807f07c904560a8814108120b0c0f38283034244641e083f3224a04549a3871924990fce16183e12a2d06861e182ab034244c489241e7858610240a8814107e652540f343f380f24d1c15586df223213ac2134151858605041f09517058601ec04089b700fe3b3c1e18ee102e20aac20483e1242a05420a0c3f30281054603d808100fe3b3c9b185a91dde3bb439b89ac82830b0c4db840902ea05c4040807b136e3a5475f81411d6a054477543f388120b0c1f0841d086a10dc0d2911707e510de03c82ab279e128488c443580f244949a382ab2232109e0b8914a883b01f403d807f1d2a44c475c82ab2249102616183e102f2150c4db81a522621b02161d11707f20b0c4cf809700f2150c4ef844b0702149ca168949135a020403f899912361c3c1f4937885870b0c4c543f9a652262a1aac2b10a5d09fe04a80970a8605c40ba82ab1396027c1d2827f06a90fce161808100fe254c4ee89e113d2198442888972a06249c0bc871906a2126a161c57d02f2260a0f3c5312416148c262400580fa020403f83f307c24eb400282cf03ce3e1c0cc81951e263e8c0ab900a83cf54ec0f3856d2965079e3a1953b03ce065421341e78e861742002d53b000a44640bc948f0e860fe2002c409136e020403d8743222e3bac0028eed0ba217343d481eb13de3bbc1618ee30a6e0f0c77087371389001603d8081081226dc1f093ad05923b5415983c31dc2))))) (q (q (q (ReplayFast.packedGroup 6 0x2a840238a330c6e02b454c405f807a2a842af8a8b15422a6c02f837908d6062c2d788770e4a220c425887d0fb2011c51980fd1532084c55382f3041a09943ad87ae81fb017c0238a330c8e2a7c00f8a9d0402093401d8a1a80bf011c519816f02c100f601e8a8b0aaa03fc0c584810c7e06bc54d846b20760554928403d8372062c0ed803d0e8614bc37a872d090218fc1d8823b2a2a03f201ec1db031606e43a18481008e18fc02f803d01fb54b43a180fd1a1e51dc6018c150aaa11ac394903a81fb047c39686510532192c0f38d0f28ee300c60a8c190516548c24880fc83cf304c69e82dd1af5076e07f91b8837306e4a96818a837319440238b5901fe2da45d6864b0c7e2ea45d58d0f037a1b820d8c655000903fe90c8d030e9603fc03683b300e20fdc9f783cf274209f20d0c0471715062e90c8d0281ff01b407f83b282df10bc52240ff81fe0584023842f12bd05860eb8d04826f34f43218d428243075c6924101808e0de40eb81da81c7075ca2040df80160aac34183d30792351c13f807081a717a40b785eb0bda117c1244041891e0012004c255001100465d8840c800b004431f8004802332c465c8041002206e40698005008e2b245a987190ca205841d88cb5195e4eec5b180df07c64b9412f8100808300440dc80d3000a0de40238ac927ee04848ef826d16c632d43a18db3222616fc5c6401181c60cfc0dc80d3000a01049fb812115de32d41f486e10d2e444c4498d3f03aa1f6411383610022062c50a83d5275a4be4310404181c60cfc1bc81b90e16034c00293f702420f4c9d68cb5026e32a40d08893112a225c3ec87e527f20d849788227022e01040f381b11965079e6408d4707520ac473885308363215c2ef8873066a538c28f851d040e0c520d0c6e12a16312209bc0d3000a0f4c9d6917081c706e4069800527ee048465a80e3188504860028741290a2bf2071c6970242040403080df07da0fac09b931924660d0441f884104ca422c433910327261b3c07186d0826f04dc1f583ed00c2176434b870b046a08b487e87af0f6e1e2440683f9062e1b44433886910ca2104421908b265a222c9c984332336107429e83430f1904de2ec86970e1606842148617099e04da0d0c4cd09b24c5206fc5d90d2e49bc889882d1b66225444b80df036216fc42187b711162084abe41018bb21a5c0dc870b01a60014080861907d6212c421889710d24e4c36786d10b66133c18b84fb10360b544b381a1119d06e60fc8325196a1a5c0dc81e701a600149fb81b9064a32d40fc8bc906a2001438c8121076208c413841e7882e04820dcc0d3000a4fdc0238b630e1607e41928cb50d2e0c4c97e83e316a60d440f380050e3232d434b870b2a020ec443481b9073d07e61688161195e011c002947f03f10c96328800485a300140d682d083f301b45b140d3808e2ddc06981e7995e0586325800481a7001416880d303f22c340b08c55000a0bec79e8cdb0fe2219c8ac81e7210507e60b08c43000a0b440698afd082e1a5c002863f196107b634b841681a71a0c6598cb903da32b43998005242a32d48b8857d195632a406991b083db07b4a96800483db1ccc0029215196a1a0c0b08bdf197232cc621833f2a060fa40f6889311321f643fb913e83db540c8d191fc82c301b400240fb812a025c1de8351264247d49e781750b6902061ec8b8c800b32dc040804701f60014657819710fa21040f68325170e2e4c95d8043032e21f4420887b2116220c3af8857195205841f28cb483db32dc0408005195e065c43d908b11061d7c43e8857108203ec68c8235197232a41f28cb51966058695d869129ee144c0b0418d80aa0852002ccb7010203ec00285f9085e0482002c647196a011c4798b93031a28b40028b86831b011c5c98647196a06343a583db03e60dfa0c6c047083e2b245c98647196a2d8c1899511170d03ee07d8caf03f20204aa940fb996e02040cb887b211621f442b87d91082011c659917116ee4aec2279421031a32d431e8cb101f60f5419e8d73296a519a0c6ccb7032e21f442092bb089e45c443f800d15fa0f84654852d0e0e1bf42909467011f1a441f94081996e023c04083f1098e023c040818d196e065c44387f7008e32d4657843503da2bf4aba918516c510d61f88351008e0aac8fa8eb10a1507b650a9575145906360478081196e32bc023818d03d90fd615783c483db2bf4aba8b76831b32dc1f8801d02d502060478cb70cfe02040478cb703da0fd465b8047195e10d40c68d19044e4ed48554435aa8a2bf21faccb7011e07b4657810f15fa0074195420987c2082419541ed995e0f94006408f996e011c1fa843703da065c441875f10fa1f140478201044e031421a443787ea0de42fc8121196e011c20f8ac8886b131c5b1442d8dc2073a1faccb7008e2f7c1fa887d0fb2080411393f916ed0fd69258cb687e7216444a8b488103020465743ef84a608021a4c9ab04b90c9e1ab95068643442c5984315a2fe0fba186c3271ef10b9e4af93cd01fd0b063f69008857b13943f542a380de5102149c29322da27e2140c0bb017e16aa0fac33f05dd073e9d4934d09ba0fa419f87f70fbe1d8c205840d27f2431406f81b3086d038e07184cf07e506c638586970bb22114425923305ce1862031c6970bb20de40cb8063274a) (ReplayFast.packedGroup 6 0x343c2038c11021a0cfc09d887505de1f8c3b187e50156165c3ec88990fe643549d4840b081a045c21c81d502ae14cc12d84a71eed068668781a119e607942c587d32971068609a840706b600f40c483e124fa01a401d418b8ab600120c4c1351a1e0d6c203803b11c22cb41e0917b0fa601a45704135826a2c4209cc63f007504d609a807f0272061e32a803a8273341401d803d07c24854687813907d22fca09cc00517e600ec3a18d0f067e04e42268d4282730cfc687803b05a61d0c226863f19f104d601d803d026a1d0c18781350bf202b46878ae1067e2b841f4803b0e86113459041358bf202b4687813515c22cb419f83e90b4a2c8209ac5f9015a00ec3218d0f007a0f8409c833f07d2192405580050a1a04d42d28cf2826b0b0c09a8d3b236644ea09cc0ad02bd04d601d8d750c8635ba056c07f0c9e192c01d407faa5a00ea03dc6510077343c01e803b1a1a02b403d800b0c8e01fc33f90251ade00ec68680ad00f6191c03f8c790b7a304a03fc03b1a1a02b403d800b0cfe01fc01e411f80224fea03dcd0d007600f40cb887d10f6210442b908b00f6047c15981352512011c1ea83511ae618f41ba41359a1a01ec08f82b30cb2065c44387f710f6422c43e8857007602b401e82210c8e31e41ea83511ae635ec07f83e30802100c9b6840d13221a1208fc11f06a234340cb887b211621f442b803d07c201ec6b9803b0d0e4094209863d0075047e03d8d0d032e21ec845887d10ae00ec01e83d506a235cc31e8b3080f701ec08f81351a1a00ec01e83d51d1a003458841359a1a00ec01e805507bd047e01d86471afa00f401d864707aa3a3432740df87fe35e203dc07b1a12011c01d8209007901ee20f8d0c8077343403d841f0342342c01d80df1a1103fe13b871b0705037e056803b1a1a002c0cb887f007a01ec1f08d0f0e06037c43d908b10fa215ca889225062e0f8c07f83511ae64bb48858d7a81ff01ec6868d0f2a221c0c0cb887b21164894441875f29ee50740df84cf056621f442b8d19045a3a844bf842281bf31e463e869106a20fca03dc03b00f603fc08f80df026a343a06fcd0d015a55d463c80df1af9047e08f8d0f007601ec6868187027254420c3cd0d015a002c0cb88870fee21f43e2803d18fa2ccca5b907f02df0f541a8923a8273343438180ad0076002c0cb887d0fb203fc03d887b2116215c01e8135062631f41af922507aa0d4437683e312c20f1209acd0d0e0602b4005819710f6422c43e8857007a2ccc91283d506a20f8c6b9832112a1047e1fe8d0c81ff01ec68680ad0076011c5b48b93159e037e18995111a1d01ee03d8047175901ee686835b04ea0ff4686803b1b0e065c43d908b10fa215c3ec803d06be0cf41ea807b1b0635cc687407b9a1a0d6c31b827480773434023803b00f609d403d89cf007a05ac68680ad00f631fc4e7803b1afe306438480df28220386113815481bf01ec05683a905561a0c6c185ef11420b8c70b852c80f702b4686813901c2343c08f957500f62bcc07f80df0fce3c1434688a118f5037e056894f1a1a0f8c06f40ff807a02b468680e1023e55d403d8af3129e05aa03dcd0d01c2047caba8d0f228621ec8458887007a01ec11a822d085a05bc57088df00c62cc41a880ff0fce0f8c0c340ff8bde1c6c1a886ff0a3209dc8a1887d10821c0c346869d0d3e18c43208463000a114407f83e326da1d7418b8134830f442c4a84135a28621ec41187030e6e16c48ed81b3075e154c09a854682df04e401e83e10d0608a40b58d0d1a1e00f41f081390d0608a438180ad02ab272c1b680de823f3434687914310f6422c02380ad16d205540b78b59107a1b84346811e82df343c0aa804711fa05ac01e4155815a011c5b48d0d2286221c3fb88830ebe1c0c01e8acf06260614a7a93cb17560f8c5ac80ff84ee1c6c1ea838281c3343c01d89c91a1a00f48a1887b110e422c070816b01fd03866869143110e1fdc441875f015a31e401e8b2f062652dc8ac8239030a420c9e583e307d60fb439b868d0d3a35ec0708c1327da17bc1f383d50e3609dc1a882951fca18c40e6908e8273089c686803b015a068403d8d1918f101ee686803b007a561c68c89c91826065c03d887d0f8e1fcc3ec835f067a0f540b58b2f20fe48eca5b403b808e02b4686841f027231fc5b48af302aa089c01d9587179d04e668682011a1a04e40cb887d0fb200f420f8047175a0fbcaca822702c30d9408b815d87aa09048048f5304f6514a09cc155044e343409c8d0f0e0606ac686841f032e21f43ec835f0dda18dc5908b31030e193400241558402343209cc41f008e2b3c0cb887d11061f143af83fd0189047e4508baa81ff00f41f08c13015a31e468781270dc2073c5d440ad815a34340878d04815b00f407f80ad09f20a0a07fcd0d007a02b427c84c7085e057a056c0ff1a1a00f402380ad0c8e1d2c0f98bad031210bc60c40ff9a1a00f420f82211a1a343c01e83db0e9607cc4ed8047172606242178c16815b343401e841f0441017e3a581f3013e17448b1803480a70f540f493a680230fa43eb87d921161fc4008934c807b011c01e800500be02b4038822700a62a645d48573032d02b60ae80ad00bd03f660986431831017e1d981b1007b00f41d9805f02ba047c43b855f02724e2a02fc05f007a)) (q (ReplayFast.packedGroup 6 0x3a3438f85f9013201cc01240998bf200cc0c6801d013202861ea81792a3a214c1b380f8813300cc1ea818d1d1a02ac01983d50142065c01d887b211621f4023809906ba2c6c587806329560344346824e815700cc00e83d50bf21a2c15f803b0156011c0128099032e2c7c58d8b0f10f6018c2c8908b01a2024c87740ab80660f5438f80a100e70bac055807281430f540cb835110fa210466e8099163e2c6c031864101a10266aba8197110e1fdc5ca8b9916ca018ca5b8b9101270f8c07f407393d6024caba809900e60d441978b9900c60342049c09306a20cbc0688b1f00c62c6a049cadd160a2c3a039d4e10e4621f406c8b05171100ce01985210bf201c4a198047023a14ba019c31903ae065c43e8f3d108217e403882270c0a113c019804700e6257a019d5770a66487c019834f06de4d12017d577278200bc2fb812a806b51645e0928703e61d2c194925d0126174402c81d3006a02a49e0850922c62594015802f240e030c0cc8502812752341dc840703e61d2c10280a11a460ca492e83e3008e2f0414d8093019602e40fe95450076057469a80b71a7105766e08d65187205445c94093865249740ae8a47012646620aecdff0609055e01591dc829305e415585431c86291c17689b8827f193c29084b7288104ee348854f19ed04e659b803a826f148499c921f26220b7c6f44135854e53aa02bc4a500ad04a624984ad0009047e326805a81c31a9409f837080f704a4850926723e5016e012804700b60b0403d81e1044e0384a1982e681c3009403d80e10bd21a0408f8135240e0d1a09ad595042e46f2095c217068d047e02d807b004a011c07095950032040648a860d0a59038602d807b044e011c070933d2a35038603d80250016182caae409d88be56544fa812302b9016e02d80250c1a01ea02dc02500b65654a5e807a80b7009420f8005008e002c070809d1726157c5cc872711061d7c02d8047270a53dc9be83090f32020204ec025085e0014012807b00160f6c1138101022e4a2c804809d02be277ca2941018abe43a204ec3db03e65304a628173221e02747fc40e180b62ff402d8047172a10bc012407b8402009202dc647004b011c002805b00f6450c44387f710f6422c43e80a1072a16bc0eb8181004a03644d883e9275213749708acb11ee157c956840b0a7e0c2c14f878681b32d5479e8adc804b016c03d914310f6208c3f0887d0fb21c0c01280a103ae0e5400582b30d0637fc01481e101b22d540708d1881b303648fe94f921a903665c48e73048d034658b9575172101ee02d8025001603442c9872710fa01ec1ae83a505620f44298407b822e164c012805b0e4e21f48a380d103ae002c1ae83e100f60cf48768b9881a3016ca8e81d68143016c0eb951d00b6001401280d101b2075c09580a081b3016c0eb80d10e3e00941758123000a002c1d283a9076e42b40cf8045039103460238005004a016c0058355014352fc2af872110fa1f645e58b6527f62bc202dc02500b6011c5b6800517a632548a1935b10f6045c411920718da00ec2a98e7280b734945fb804707d2016c050833f19a649549ab814924fd02861f48b8d1af22e7a02dcbf7004a0404023805b0016028433f902481431c240508ad116821c8c43d8887211610b2050c3e90e1253d49708b9480b70344012800b000a078406c887b2116208c02d8c2d180e150c01d92b92956078c613405ba28e0094023800b01421c8c43d908b0a8600ec0578bbb00b62e7a057d58727361d72050c0250016011c1f183e9239e2eec37e835706b24d6c1db93dc80b7164486c4025800a157c0378d25004a01bc86d80af007621ec4118e7319ed009603780a100b6334c0129357015f01bc5fb4025815e009408b920b00e60f6c0bc950881b3436cad940738a4201ca02dc0050abe148405780250142016c039c07101b2059202dd55d079e1d2c290928500de481c25c8dc503e60afc96f811705261a2c2c283e300b6223c43e93551859009608f82a300de3494115806f1a42001408f806f004a334c0398d111a3e52a434686971142347208fc11f1be601bc692411f814201bc03882272b0e2fda07ec57f0075028603780af171d01fe2be803a807b0fd4494403b80fe00f407e8bcf18d204ec0c380050aaa00ec31f80a108d631ea086c3910a1903f6036803a815b06f49c9407f807601b401e8c6900760ec43288c7f027231ec0c3800509fa31dca4e8d0e807b011c01e8b8a80f70aac34194bb039620d4183828c807b00ec31f810d06b601fc03d81e51a1e16bc11880ad026a17e401d803d0342273c1d88655007102b603d810d05f601fe03d81e51a1e00ec03f833f07d24ab42d287ef211633e49b8813680ff02b403d81e5021a343c01d80fd182a1a5c210407b821a343c01d807b015a047c0ab8c1101fa1d0c31a8c1500fe1a5c432842121160754a369392823f01ec0868d0f00760cfc1f48139023e1d0c2268cf9035a04da08fc03b1ade35c432181ad1ae901fe01d80fd030a305203dc18900f6343c086803b0e86047c03f863f034304346878c1903da30520c4c10d0462343c01e8d750ab230441a8803b0e320ec431f82711ae100f601d83690079055e0568c12826b0cfc1f487da821b04d4203835b007a06241f0927d007601a409a81a1138e34ec01e818907c2) (ReplayFast.packedGroup 6 0x941b28117240e03f2012c01f00e2089c006800b00490156006811f00aa565402e820107de040202ac00d0016007c023807104820c64942921f05be27d2006c00d003e011c0388227032e21f43ec95a126162e3a005c00b0d06016c00f8071049608f40238653005255b48de862f020e47d2005c3d300b6005c00f8071049608f41138047001601546e789150a5a14bcab6811705be03ca02dc01f00e2092c11e83d300b6373c48a8351049a017c92284611ea6007c038835104ee0a3c092405f80c6017ca424063803e01c4126823e80bf007c038824d001a08fc3a39440808715dc01d402f82ee00ea011c5210075007e0118017003a00bc00f85250a46010c0b6808a803f008c00b801d005e0034021852d0c9e007c02d8023002e007403f80470402017404e40438046005c00e802f003e016c03f83d5000a011c746804304020174340809d051e0a4403d819e8087016c0cb887b2116003402f839321de024c021402f803e016c1a883d50a420eec4a3928302f23714903820f080224f4856832702464b441334023803e016c0118521005e0d441c595452441017e0068d24805f00bc011801f00b61c7c1a880630e36195a017c02313be4a14023841f040209044fa921e8047008c323801f000a00340118d1f032e220c4258cf71a4a166c0b14023801a008c4ca801f00b6107c00b819711061d7c4a589a111b6266c44e95010d2201ba011c02f004501661a886fe805f08041298227083e065c43e87d902c2009600b8047172a2d9456580cf1731008e01d800d0046347c692801f00b6065c43d908b0e0652b40b79224803f009400f80550c9a0034329872710f6422c01d80231a3e040c67b4025a96a007e01780250ca601641f08683056214b4297802908ae048c9e08f07003d00be326800d0c9e005c01283e124fa052429084b700150096326800d005e00943278017003a0eea017c017001a193462e864d004a0f54746800d162a3484189802f17ee0914692402f862600344c7806f0306190468e4025802e0034326800b18ba2c544c78d1f0ca6008c189951100dd005e00b84c700b5005e3268017253a194c02d4017879e005c02f8035004a373c0bd4025801a349400b805f001a00d402d892306520f3c38f80252b4a05240708e150732223a012c01700be00d40068923228e1c9443d908b11061d7c203802f1a420acc006813d004a275202fc017079e011c02f8bc1216e01c4166824b246e016c017914700aa4964390845710f608dc84583e30142489401140a1802e017c03890b7059a48dc090405f81c6003409f4017898e003402f9441008e017c03880170036016c1e7874b258a55dc345811504ba08dc19383fb044610ac0bf405f81565574943868b0142017a055c221011646941dd408b801a193a03fc32b02d501be1bc81971106221c3af87f72a02420c8ac94b705ea022a02ec2af29d5010e0068d1d274a3482017c00d1a3d0096006813a80470034690401f874a0aa41078dc522960b62006c10f032e21f442080252576113c90f800d004600bc1e9800b06a2065c43f8025015621f44209289044e4aec227806f00e211cc441884b10f600ec02185db004634044d48b99288e34b428d822d1056007c347834300ba10fa037c071001637341a8871b00fe01bc633407f87361bfa037c27900e237340cb88870fee0f4c2378915012e06a40ea80930819018e1179338804b00bc005819710fa21041a8800d00aa00940388a83044e47ac2ff839d0e36175cae182f704861a9a012c02f1a6600bc0058351004601540cb8cfb004a266c43d80630166349c369803a804b00bc00583511a2a52042be8025007500be006802300de315c1e98d010e0600bc0eb812717e210c40578b8880df003434186cb0e0e00a401781d707520524158852f0a5a4c441d28123137900be365800d0d060f4c01482ab06a24f4c8fa816b00e2044c11386bc8047003401183d3005e075c0388197044e21f4420928900de371c03f8c6718ae318406f8c5a80ff003401189d700df043c631402f804600340178c6300de0944ac1807f1a2d00be00680230d0e4094115839506a20094a3140238046003469b868707a6480468d839506a215f401d9437004b14841c54023880e450c43d908b10fa215c420800d07a6009400580551b9a0d440118dc719fa34bc944810b044e34a4038871b016604e2011c00d080e009400580231a2e00bc2be858107c600ec0c88a848047101c005914310f6422c43e8857001a008c068936d016e161408591e10c7a161a068c00d080e002c011914310f6422c43e885710820f8c97680d12512042c11380710c7a05e420940d19a2a15f401d858125062a0a011c00d00460f8c976857101b9008e8a1887d108200349b68585004602dc95d9289089e089c1808070816f33ec6bc8d14804b003434182ab004a0d441de91f507c61f9c346937f23a219e437c896a805f33f46bc8d16804b003434183d30e06101c2fc8025072a075c6e3801d029200bc0aa40b3801a0f840cb88870fee21f442b8179128e0f2c1f18401053a0a9c9b683450b0a12bc0598f931d3a4ebc63040ab8e06023a04cc57500750036087800c80e7439c01d4033a40e00ea006c033001a01cc589857d0b0200ec94283bb142d01ce019822101b500ce01983d5031a))) (q (q (ReplayFast.packedGroup 6 0x1d416783bf034a00640e28079007644c42d54079803612bca1780c50e364b4c89884c080eb0f8c00d80af07aa0f2c37e86f70df60d440718043095e4f5c0aa934b285e0c0c31880c4804f037c05783d505560cdc06083c90112038401380a30e99014e02d813d1d4248ec39f404f80ea291c1ea807901c6010c9eb939929fa1f3c27485f1034a26e41ee8e430dee0b1c3188287084901260248906805b027406f8637005a02743238053003a320400d80c501561afc2ef805b004a02dc02c829d009e080c1d5950d24d902de012820300be03f42c8907280b3197c42888970a26017a016c09d0c8e014c00e8c810036011c031858501e600b42768141009e18dc06285df00be02dc28d889528c201c41d5805926ea04d485741418b0a191c6408137853a18dc08dc01b018a02ac2ef865f21fe02da016c30f0b92014c00e83d5026e046c015802d02ea013c4e081a5012a117208dc11b013a014c0a8814102ab0f541e583c903a648e20a8c053003a04dc18785c90d120f54153803102a2069416580ee82a302740a0c17101f104de18785c90d120f54029801d04b2025c74e842705c1046e1ea831f054a1a249ea409d8c8e014c00e83d5015e04dc90d874d0166030c2e48e9d034a025406682a5009e0f2c50686fd06ae038c4de926c80a70f5401a8141015e04dc90d828100a613a407186fd015a027c1e383a30702106c20c80970235014e09b8035015e01d4523828107aa033404e89b91fb2014c37e86fb06b20d5c1e48e9d0596038c4de847e828300d406f41318262410209bc0af07aa00ec017804301121be4224868907020e8ca788610807702bc01d412b826e04ac8cc413980c601c4012815100bd04ae023806d00c6055409583e300da0eb42c2814100e20094387876521a904ae03681390255055609c806d1bee004a09cc06d014a01b409c82950282055419f90d50fae422c3f08585002619b41f190d910ea007a0aac013259a01c20a4cdfb1eb6044c7ab4139827253b20a0c06d00264b3408b81f307b6068c01a94c5248645d412d40f389d203ca09fd0a9027504f602d8691004904ee29985d50ba2129caa8825a827307cc09bc06d002504c682485691f1d04ae92e8012824f0fa40e84125a31e20d428a4121854e1a2a04cc0230131001624b8004823f120c002411d8912001208ac48b0009044e2468004821f1244002410b89ee0012083c4850009040e24a80048203155400240fd88d6001207dc54d000903e62b085ac81e7158489240e78ac2131201dc5790075038e2bd803a81c312ec01d40dd897a00ea061c59f007502ce2d0803a815f05e401d40ad8a4e00ea04fc529007502761e7821a80f70bf403d403d843a00f2048c1e9013d01fe6e6807e80b311640c74055887609a2027c3d501c100f6137821e80330f4c0984013802602bc942852100321c6c1a880590bde04da00cc055008e018c038833f00be02bc012928d28ee1f5c02e87e110ea0f8c90383cf008e02bc29087ed00324c444944013815e148494280250122031401e864700b643c400280b300de0154027888b109a210c3ec8869030a0174023801300c64a34038404f815e487c04e80af007a191c02d80c5004a1a5c29090f1088a0014059809100de177c00d820f0d02175c10584bd0bc617e445b860d009e428c14a903e809f013c4718ee920361e8c7eb404f809e02b476682b51da502b60a082b8807b00f4329809d007a1d1c062800b004a02b4350801b0cfe4bdc062800b0bb202bc048806f00c608c42ff88490fbe4c2a056c005018a0244037805f06d602960238062807b03140058025015e027402d80ad0a42036c1f192850a5a4c44227845712ee4cb41a68263107e1614279883923c217342578731255e00f400d4091813a551402d80af0a42009406280a507c60244056852d2622039a056c00b018a0014a3280ac8123027406280af004a551402d80a507c61a5c94283d30406011c344945901220774002805d016611141f482c1207e01c426a80c3050e0d4437983a6814b148494280db0016080c04880050036029402f40dba2561042050d3170a8254d2041d0131f1215a480a404f9f8e3b0c15b8fca809b018c118806e804f009caa280da804f551406e8687010637342018027268e0ccc19186b90cf212ec0504027aa8a0374041835107a60f2c6e680fb009a038c027933f01e647840be84bd004d03ce06e80831b9a03ec026804f06a20f4c1e58403074a0b148de408393ae20d48c782570106038c0a483a928ba12fa071d3e9009903861ac823281bf158405040ddaa8a027415580d9aa8a036206dc09d01b352d405040d1a5be00ea005c00b1a45033e005829a818b002c69540b78016137a035c00b00d502ce005837a815f002c1d940ab80161672050c00b28e9027600594348127002c6b4408b8016303203dc00b1aa101c60058bfe80df002c58e406380162e5a02fc00b19fd01760058c6480b7002c69a40578016268a02ac00b150d00960058d38803f002c6b6401b801634c200bd527019900360058c39187a1a44620400b803e01c400b8047001a18f40058647003611ec148828f000a105402b819e802f194c006c025003e01c41138055001a065c441875f10fa1f1400b8a5515122a1406283132a222a0a012c01f00e2089c0cb887d0fb2) (ReplayFast.packedGroup 6 0x32c271804280b300ac00481af0e86462ca9b94031186088c89380ed01f204a4019802301c6192c9fe4057a212002202ac3b1001100be2c28589005d014e32a8008809f192c004404d9cf639d42b48e1080932e3461181431b25010e6cf809880430084709402d815e038a015c06d0011009e00088f5260a14e4a3c40258676041c915401b8c7e002200bc6510011004e07d903a801b41ac83b81131d09002e00487432a6e5534016400980260024015805d0026002c00b80270019002e0058647004a01bc02d83130016006c009801707aa017ca5385910e1a01c497e835107c604dc1e2401b8d22006c00b8012807f074c07c402b825600aa01ec115021e3ca402a8f24800b03f4002403b82263eea01ac131070a045481e8f8d0ad240da018ccf90b224faa017c0af008500ae00680128053071c44f40219cfe15a4742401f803e37440818ee4803f04740898dd4803300647ca81031c21006608e80188017002c009401780161a0400b40198226384a00bc0090032005c0058647003e089c07780210c22117c014802f02ea00ac0188035053a53aa01ac02500be18dc2c8811a805f002c0048019003e089c010861125b2191c01484c70e9a0bc4077845f12ee116c00b83d5223a0f1c0918065071a0ed401592310e360e5c1c780c50d7e01ac0a48153007d00a6005801f044e03bc00480190042184422f801707aa00a488e812300560884a4b82f11d8900a6004800b003e089c07780190042184422f801702ea00ac110949705d6039c01889770c8e0f5431b86bf015600f41129045053a159408d40218df6034a00fc047003e525c006401f8016191c00b802907aa0174031802500b615640388351003e00840b388291132017c2b585910e1a144c257873906ee006a010c3130fee1f2c01a400b80160036004822101be1ad4010400b808e0094017800d07aa3a340058029025600ec02683e301fe03140248062809b016c02e930100bd012602d81ed00b900ee0048047025600941ea802f1d1a00a4005805b00ba018c026855900e100b601685d0806b0d8c83f402b80620abc3c2867b09d62342006c00907aa00348038020801b0f540578327001a005c74680090dfa0d2c1ac804301c60d2406180890cd600c41e48e9d0f5a07cc49782f9005500be01380a50052002c017805d0036176c378807106a2017c2c8870d005208c4004821500360f540808035089e14cc329811700b64fd419c808e806b497c41f908b1072507c029863b018900be3a581f323320244016c0a901f100a6004806e804f02bc011807301c614b406194a280430f54057802308a60f54057800d064e3dcc88e401f86260f2c1e3829d07c61f2200bc0af002d006600e9497066200a41104017802e022405880bb017a02fc00e803b292e27fa00bc3d50e6a005ca4b8019003e0c9c00680210dfa027c1e383cb00620bfc18d402187aa008400683270012010c2e481a503463a748ba910f138200c48c781051df2139a010c6f90df622f4071401f803e008c071401f802e525c1ea87350012007c02185c9034a3a7498f8c1b02a9007e00b8019015a130200cc0c301a1005e1ea87350012088400c801701c200ec07184f1025900661ea82ad07960f2437d958c802f0024110800d07aa0c9c00b81a503463a744e0897700620f2c017809f020a11740e980e301ca19cc084831d09cd005e00b874d00323f6401d40198012088400683d5064e006407a801f12ee00c41ee802e803f0f54a7887ad08f204a200cc0cd0f9e07143c58042802f07a40f7400d815a03740714009801200d4006817102ea005c1e18019003601fc341801d249a22440244019801237fc02d8009006a017400680af00be005c016800907c637fc28d800b0bb60acc0128057027a144c2c8870d00b2226497e916f256a08443fb8317096210340ec8422802f003405780170a36017a00bc009006a00340ba8171003a37fc016800b07aa00641e280210dfa0cf437d8351081e033c00f801b279e005c1db94311ea6452c1a9401f8bb61e3444a801e8033002400680af1bfe00b4005829d0556006c2ed801910a2225c02f80250a26016a00fc025027a01749d48070802f1a0c00e827f1a8d003600480351bfe00b400583d5001a005c1e492ed078e0a74155833d0036176c00c885910a2225c067878d0a36007c0498c572a06022a00bc3e3001a002401a801d1bfe00b400583d5002e114c0138047004a016c09c80db05420312015c3891785009e0158123081e055a00cc13d0cbd005e37e8009006a00741ea90b9054e005c04b8914802f11bc0d3400d80e6002401a801d07aa005c0d2801903e2003200cc3d507920f1c15286fd125e030c0214017801200d400e83d5012e025400c80c3004e02cc00b4027801200d400e8097003202540064019805e010c0568380801b002401a88c10186117403a80248013009c06c802d0016009c00d85db01be02bc012801927de2ce402783e300f200ec07185850502146437e80ad013e45bc85c8381053a00249bb8063067e003203cc04f01be02bc00c8a47011226e42748072809f0064013801b01be02bc01283d5241a0f1c37e80e30086013c2578585284e031200cc0df015e0f543a691df00320f241e382cf0dfa0694071804309d23f6200cc02701be02bc01283d507c6)) (q (ReplayFast.packedGroup 6 0x3c801402b80b2419a00cc113005600640a98f6a8057044c0a98f30803315a40a98f7080271b7437180a500de032c16483c88007000400482950005002614380008007005c00090b3014614ac0239309033a4ff404d8735051e064c0718181272e21e49af8117014a00ac00480c3280600fc07c80e70992004c00f8003022a040c80b90711faa0ba48da905e8007035c073935f1c8e00840178019023a06dc001886d1ce900be7038e4f1d1606ec21c401f803e0442010c021023a389c15d8e488043393c15d8e2c8027006c0c0801319f20404031401386e60c3400f801902d21e5c3ba81531c9a45e4715400981c6002400d8013001a008401880ed06e50026000801b013a011c05180a508821bfc071844f0102002415982d7077e039c009805b0072003401783d7116601f40204009844200243c98f23077e034c073402ba7fa026c8598117003600ec03d806901621b0c6a3866712e60022014c3a1050a09cc47840278b12180a012c0550001004e05880288023389c29b853b1c5e572c6fa4005800a4e5499640099626042c58d400180a60024022801701b2000400480450036005c04b802525ae3d24008809900ea03ec50440118012011400b80250002025c00d95630022013c02380fd00261a5c013804901e21454272804b20e1009e00b8009008a00940304013804a00240228001012e006cab180131a3500960048045002e5534882802700920a24004804501e2000401a801b002e022401285110196138c34c402780920a24004804501e2000404b801b2ac6005c28884e509c6009a012c58500ad000600b80010166002402280cb0a210006004804500ba03c400b84690012011402e80f10036558c01a802b067648ac0128011009e005c02380570a2a019c144804509ca558c000804280cf14ec07d853701fa346c5c6930d01b607d2000ccf900021854982856700e5018696b814480bb56bc0244057813e1742024c03509cd00ae0048045006a005c07b850d0a22027c05440118012011400b801125ae00ac02b801b006e05140248c311816018461140498012011400b92d71e92017400d804907d2346c6b5806181f603f481d405d806a005c8148fa903a240ac2dc8d4e809333e40938db88023015c00d8017008e027c03f86f5009236e45de8c31067e14bc00890de80930024022801b2ac6005c02e80491815017604f807f0dea14bc08b8057002e011c02e80fd17463bf46b5405d813e01fc37a852d0012011400d9563006a3eac81d815b094e395a02bc009008a006c00b808b2ac6025c024c0fd020240ea020c07907d2308a01cc03901b6042c6dc83e9186100260298008807f032c01f40398116042c04c4009801213cc01a804f0036005c0238039089e02dca8680e50082047408185c11cae0a5c144900d00020184025833b01ba40f40d9804901960b6c81f40498d9a012421c404b80ba025a020c01b0072543427980172076019c02582910512051c3378076807300242798035003600e48188faf023e40ec23e924109de032c82685cf26e616ec68d4039801213cc01a801b00820474816847d2482032c2e7805680130334029801b008e002405f80c70071015e08e902d09de13b48198fc90b6e346a01ac03500ae03340584067823a045472e4057806a02c401a806b0196015c37b80b9018a019c4a8406b8a5e1bd402b80b080b308642b48f96807300e472e810f022a40c48a9903a80730104081811d1caa454c72b403581e6006c029847d009e011c02c801d01ea00e47ec9135006a02cc035403581a20f5406083c70dfa14b429780a7216600d2060c1c1032603043c040f587aa027c06180cd00ae500c07c86f7015e02aa02cc0f300a6006c0238059011d03ce02980170fd503be172907481db0064089856920c9039e07680e70206047473140ed9cce414c089905a81cf39a408a905481cb3ebc08e8faa81c3027c3d440d9819a143202dc05b1a35003600680d91cf6047474440d982060454837403b802e01c4094803b00f714ac04f801b018602dca01866f09e203e403380e2807704a4227868d01c2006c06c807b0076040404b81e51a9d03867418f77003603640a7803a80f7062c080807b0ace33e201dce1d00763efa015c02b0249037e01581b481bb00ac1c34069805635da004c0690011036e01581c281b300ac13040d380560c42067c02b0861033627e8008819700ac41a40c98056230a062c02b224d019e01580668187462c00440c18056513205bd53700110076015801c816700ac8c740b1805644c2056c02b29a502ae0159222814b4b0400440a38e56002204fc743001102763948008813300ac64240978056315a04ac02b0809024e01581fe812300ac0fb408f805607ea045c02b193102260158bd480ff1cb400440798056322203ac02b193901ce6ad85891a9101c600480451e56195431f82991bd600dc0898f2680df00ac401406d9e563a0c0a58f7680d700ac8c4406582b23812031d01f1fb640047418f772bce052c2cc8f2b03363bc202fc02b106a0f540ef405d805603ec5c68c891906346c5e88c8508521c3c34b833f0bb214d48b540458012195400490470036017481c8113020e396c8178045118e0a5c76d865105120a44337900f00023f3c046904a80bb006c01b405b821634da021c0c90172) (q (ReplayFast.packedGroup 4 0x36013800c800b14bc29186fd0a66013c0158005015a11840b8805101263c22002c02b07aa004c29786fd00660094ad78001003600dc9af80070012003c09d81eb0156065400285cd00be03e42788133003e00c40148019004200bc7238de1023a1b3482f8e268053040c08a8028806301c4036814d00c9001601980252b5e001c004800f002e000400984f3027e14440658133000a033c080859100610016299844f0036013c6808d2d1a4a0404002402b802e004c01580c9006a55340484035802604ea015c0252b5e0004047825a80534d0401e400b802e002a013c0272a6500666f88e0b029a3a2a000c2990001004e051800080230274000400f852a0002003c28f0001000e0018007033a000405186090e69001e0008047013a04ba001c0012166011c2958879003654fc04d93fd261206040ce819301c6000c279800701be172c04f81eb00260a3c36d914d0fd60af426480090002015404a802b0032003c6e48e47009a16bc9af80111c66028472080e91c190046723804d1e5e4d7c0088df90052020c728837d04d5004606a8e6b081220343b791791c62004493b400f9c9638a47328e3b1ba6003c701402b805600c401a85691eea40747ff8eeb20b203bc06a885e806b3e147cd8f8b1f02023475e40319fba3dec810905d1de6) (ReplayFast.packedGroup 3 0x14c0238025000202f405d8087010a025400e83cd002a56aa000c01b006e005c0008047000a000c0038011025e143409440078006001400d8037009e0004009810d02524ff429580070a0a00b2003c003002604340688001003600dc0064003800a001c0048017009e004c001852d00164b64196846f02320482005c0030002006c01b8129002e002c06287ea801714b400580228007006c01b8005001e005c009800310c602da007c0470022004c05a80b901c203e4011852d000602dc09780eb25b202bcab740058066001405a80b9001e03e4070400f806602e405a801b006e005c000889f0a1a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32417 : (runProg 6 (evenMask 217) (s32417,get4 s32417 0) p32417).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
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
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3930 := (m.poolC true [37] [2, 4] 0 1 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4077 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4449 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4521 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4549 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4609 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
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
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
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
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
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
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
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
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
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
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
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
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h38 h46 h64 h84 h93 h102 h106 h107 h108 h116 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u76 := (R u12 Z546 12)
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s32417 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3641,(R Z7623 u108 108),(R u1 Z3 1)⟩,⟨(R Z810 u76 76),(R Z4706 u127 127),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u93 Z1590 93),(R (R (R Z5463 u38 38) u102 102) u127 127),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R Z2584 u52 52) u58 58),Z6757,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3861,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R (R Z5007 u38 38) u102 102),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1818,Z5630,Z1818,Z1818⟩,⟨(R u126 Z2803 126),(R Z6870 u108 108),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u1 Z402 1),Z4286,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u71 Z1171 71),Z5250,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2055,(R (R (R (R Z5724 u38 38) u102 102) u107 107) u127 127),Z2055,Z2055⟩,⟨Z3018,(R Z7049 u108 108),Z3018,Z3018⟩⟩,⟨⟨Z652,(R (R Z4522 u38 38) u102 102),Z652,Z652⟩,⟨(R Z1363 u28 28),Z5358,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u62 (R u46 Z2364 46) 62),(R Z5827 u127 127),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3386,(R Z7316 u108 108),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3696,(R Z7727 u108 108),(R u65 Z26 65)⟩,⟨(R u65 Z854 65),Z4933,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1649,Z5490,Z1649,Z1649⟩,⟨(R u116 Z2642 116),Z6790,(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨(R Z298 u102 102),Z3947,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1046,Z5034,Z1046,Z1046⟩,⟨(R u116 Z1850 116),Z5648,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨Z2836,Z6894,Z2836,Z2836⟩⟩,⟨⟨(R u12 Z454 12),(R Z4335 u107 107),(R u12 Z454 12),(R u12 Z454 12)⟩,⟨Z1210,(R Z5277 u107 107),Z1210,Z1210⟩,⟨(R u121 (R u106 Z2115 106) 121),(R (R Z5740 u38 38) u102 102),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z7141 u108 108),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R Z700 u110 110),(R (R Z4544 u38 38) u102 102),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1390,(R Z5385 u107 107),Z1390,Z1390⟩,⟨Z2431,(R Z5851 u127 127),Z2431,Z2431⟩,⟨Z3458,(R Z7419 u108 108),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3776,(R Z7754 u28 28),(R u1 Z43 1)⟩,⟨(R u84 Z894 84),(R (R Z4955 u38 38) u102 102),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u65 Z1695 65),(R Z5508 u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 (R u84 Z2702 84) 116),Z6815,(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩⟩,⟨⟨(R u71 Z327 71),Z4102,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5052,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R Z1920 u102 102),(R Z5675 u107 107),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R Z2873 u127 127),(R Z6942 u108 108),(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4366 u127 127),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u57 Z1244 57),Z5300,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2207,(R Z5792 u107 107),Z2207,Z2207⟩,⟨(R u126 Z3301 126),(R Z7211 u108 108),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u71 Z733 71),(R Z4614 u107 107),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u93 Z1485 93),Z5412,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2472,(R Z5871 u127 127),Z2472,Z2472⟩,⟨Z3524,(R Z7483 u108 108),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3824,(R Z7799 u108 108),(R u7 (R u1 Z100 1) 7)⟩,⟨Z932,Z4987,Z932,Z932⟩,⟨(R Z1761 u102 102),(R (R Z5604 u38 38) u102 102),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6847 u28 28),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z343 7),Z4224,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1128,Z5214,Z1128,Z1128⟩,⟨(R u71 Z2010 71),Z5698,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u116 Z2923 116),Z7003,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨(R (R u12 Z570 12) u28 28),(R (R Z4469 u38 38) u102 102),(R (R u12 Z570 12) u28 28),(R (R u12 Z570 12) u28 28)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5326 u127 127),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2295,(R (R Z5810 u107 107) u127 127),Z2295,Z2295⟩,⟨Z3337,Z7258,Z3337,Z3337⟩⟩,⟨⟨Z774,Z4663,Z774,Z774⟩,⟨(R u126 Z1546 126),(R Z5445 u107 107),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u57 Z2521 57),Z6737,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3572,(R Z7578 u28 28),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3647,(R (R Z7648 u28 28) u108 108),(R u1 Z11 1)⟩,⟨(R u1 Z819 1),(R Z4718 u127 127),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1614,(R Z5477 u107 107),Z1614,Z1614⟩,⟨(R u116 Z2598 116),Z6761,(R u116 Z2598 116),(R u116 Z2598 116)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3866,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R (R (R Z5011 u38 38) u102 102) u127 127),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1823,Z5635,Z1823,Z1823⟩,⟨(R u126 Z2816 126),(R Z6878 u108 108),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u65 Z421 65),Z4293,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1182,Z5254,Z1182,Z1182⟩,⟨Z2074,(R (R Z5728 u38 38) u102 102),Z2074,Z2074⟩,⟨(R u57 Z3022 57),Z7090,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z663,(R (R Z4526 u38 38) u102 102),Z663,Z663⟩,⟨Z1368,(R (R (R Z5364 u38 38) u102 102) u107 107),Z1368,Z1368⟩,⟨Z2404,(R Z5834 u127 127),Z2404,Z2404⟩,⟨Z3425,Z7344,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3741,(R (R Z7737 u28 28) u108 108),(R u65 Z30 65)⟩,⟨Z869,Z4937,Z869,Z869⟩,⟨Z1655,Z5495,Z1655,Z1655⟩,⟨(R u116 Z2647 116),Z6800,(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨(R u7 Z312 7),Z4055,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1056,Z5039,Z1056,Z1056⟩,⟨(R u116 Z1860 116),(R (R (R Z5654 u38 38) u102 102) u107 107),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2840,Z6898,Z2840,Z2840⟩⟩,⟨⟨(R u106 Z484 106),Z4345,(R u106 Z484 106),(R u106 Z484 106)⟩,⟨(R u84 Z1219 84),(R Z5282 u107 107),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u121 Z2128 121),(R (R Z5744 u38 38) u102 102),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u116 Z3106 116),(R Z7154 u108 108),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R Z704 u110 110),(R (R (R Z4549 u38 38) u102 102) u127 127),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1421,Z5391,Z1421,Z1421⟩,⟨(R Z2451 u127 127),(R Z5856 u127 127),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3491,(R Z7444 u28 28),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3783,(R Z7760 u28 28),(R u65 Z64 65)⟩,⟨(R u84 Z901 84),Z4960,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u65 Z1703 65),Z5591,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 Z2706 116),Z6832,(R u116 Z2706 116),(R u116 Z2706 116)⟩⟩,⟨⟨(R u71 Z331 71),Z4114,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1106,Z5196,Z1106,Z1106⟩,⟨Z1977,(R (R Z5679 u107 107) u127 127),Z1977,Z1977⟩,⟨(R Z2877 u127 127),(R Z6961 u28 28),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u12 Z547 12),(R (R Z4427 u38 38) u102 102),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R u121 Z1265 121),Z5307,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2214,(R Z5796 u107 107),Z2214,Z2214⟩,⟨(R u126 Z3305 126),Z7224,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u71 Z742 71),Z4628,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R u93 Z1497 93) u125 125),Z5431,(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨Z2490,Z6715,Z2490,Z2490⟩,⟨Z3531,(R Z7508 u108 108),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3828,(R Z7823 u108 108),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z941 u20 20),(R (R Z4991 u38 38) u102 102),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1771,(R Z5617 u107 107),Z1771,Z1771⟩,⟨Z2751,(R Z6852 u108 108),Z2751,Z2751⟩⟩,⟨⟨(R u71 Z363 71),Z4234,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1137 7),Z5219,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2018 71),Z5703,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2941 57),Z7021,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z620 u29 29),Z4486,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1322,Z5344,Z1322,Z1322⟩,⟨Z2310,(R Z5814 u107 107),Z2310,Z2310⟩,⟨Z3352,(R Z7268 u108 108),Z3352,Z3352⟩⟩,⟨⟨Z787,(R Z4671 u127 127),Z787,Z787⟩,⟨Z1560,Z5450,Z1560,Z1560⟩,⟨(R u121 Z2538 121),Z6741,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3610,(R Z7589 u28 28),Z3610,Z3610⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3658,(R (R Z7693 u28 28) u108 108),(R u1 Z18 1)⟩,⟨(R u1 Z828 1),Z4922,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5481,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2611 u122 122),Z6772,(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨(R Z270 u38 38),Z3881,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R Z5024 u107 107),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1831,Z5639,Z1831,Z1831⟩,⟨Z2827,Z6886,Z2827,Z2827⟩⟩,⟨⟨(R u65 Z428 65),Z4306,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1196,(R (R Z5260 u38 38) u102 102),Z1196,Z1196⟩,⟨(R Z2079 u102 102),(R (R Z5732 u38 38) u102 102),(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨(R u57 Z3032 57),(R Z7103 u108 108),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z673 u30 30),(R (R Z4530 u38 38) u102 102),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1375,(R (R Z5368 u38 38) u102 102),Z1375,Z1375⟩,⟨Z2413,Z5838,Z2413,Z2413⟩,⟨Z3441,(R (R Z7358 u28 28) u108 108),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3750,(R (R Z7744 u28 28) u108 108),(R u65 Z34 65)⟩,⟨Z882,(R Z4943 u107 107),Z882,Z882⟩,⟨Z1659,Z5500,Z1659,Z1659⟩,⟨Z2665,Z6805,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4077 u38 38) u102 102),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1072,Z5043,Z1072,Z1072⟩,⟨Z1885,(R (R Z5658 u38 38) u102 102),Z1885,Z1885⟩,⟨Z2850,Z6906,Z2850,Z2850⟩⟩,⟨⟨Z493,Z4353,Z493,Z493⟩,⟨Z1223,Z5287,Z1223,Z1223⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R Z5748 u38 38) u102 102),(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨(R u126 Z3203 126),Z7181,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u7 Z713 7),(R Z4590 u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u84 Z1429 84),Z5397,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u46 Z2455 46),Z5863,(R u46 Z2455 46),(R u46 Z2455 46)⟩,⟨Z3501,(R Z7450 u28 28),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3789,(R Z7767 u28 28),(R u65 Z68 65)⟩,⟨(R u84 Z905 84),Z4964,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1715,Z5595,Z1715,Z1715⟩,⟨(R u116 (R u84 Z2710 84) 116),Z6838,(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩⟩,⟨⟨(R u7 Z335 7),Z4206,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1118,Z5202,Z1118,Z1118⟩,⟨(R u7 Z1987 7),(R Z5686 u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z6978 u108 108),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u12 Z553 12),Z4442,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z5312 u127 127),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R u12 Z2249 12),(R Z5800 u107 107),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3318,Z7245,Z3318,Z3318⟩⟩,⟨⟨(R u71 Z749 71),Z4642,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u126 (R u93 Z1533 93) 126),Z5436,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R (R Z2503 u108 108) u110 110),Z6724,(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,⟨Z3547,(R (R Z7527 u28 28) u108 108),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3833,(R Z7829 u108 108),(R Z164 u20 20)⟩,⟨(R u84 Z947 84),Z4997,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1787,(R Z5621 u107 107),Z1787,Z1787⟩,⟨Z2761,Z6858,Z2761,Z2761⟩⟩,⟨⟨(R u71 Z367 71),Z4254,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1146 7),(R (R Z5236 u38 38) u102 102),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2023 71),(R Z5707 u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7027 u108 108),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u93 Z628 93),Z4501,(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R Z1336 u122 122),Z5348,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z2336,Z5818,Z2336,Z2336⟩,⟨Z3373,Z7275,Z3373,Z3373⟩⟩,⟨⟨Z799,Z4683,Z799,Z799⟩,⟨Z1572,(R (R (R Z5455 u38 38) u102 102) u107 107),Z1572,Z1572⟩,⟨(R u121 Z2547 121),Z6747,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3615,(R (R Z7593 u28 28) u108 108),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3670,Z7715,(R u65 Z22 65)⟩,⟨(R u65 Z845 65),(R Z4928 u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1641,Z5485,Z1641,Z1641⟩,⟨(R Z2635 u52 52),Z6785,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨Z294,Z3886,Z294,Z294⟩,⟨(R u116 (R u84 Z1016 84) 116),Z5030,(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R Z1842 u52 52),Z5644,(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨Z2831,Z6890,Z2831,Z2831⟩⟩,⟨⟨(R u12 Z441 12),(R (R Z4326 u38 38) u102 102),(R u12 Z441 12),(R u12 Z441 12)⟩,⟨(R Z1203 u20 20),(R (R Z5264 u38 38) u102 102),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2083,(R (R Z5736 u38 38) u102 102),Z2083,Z2083⟩,⟨(R u121 Z3048 121),(R Z7130 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z683,(R (R Z4539 u38 38) u102 102),Z683,Z683⟩,⟨Z1386,(R (R (R Z5372 u38 38) u102 102) u127 127),Z1386,Z1386⟩,⟨Z2423,Z5844,Z2423,Z2423⟩,⟨Z3447,(R Z7392 u108 108),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3757,(R Z7749 u28 28),(R u1 Z39 1)⟩,⟨(R Z887 u20 20),Z4947,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u1 Z1672 1),Z5504,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 Z2697 116),Z6811,(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R u71 Z322 71),Z4090,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1082,Z5048,Z1082,Z1082⟩,⟨Z1908,(R (R (R Z5662 u38 38) u102 102) u127 127),Z1908,Z1908⟩,⟨Z2855,Z6920,Z2855,Z2855⟩⟩,⟨⟨(R u12 Z500 12),Z4359,(R u12 Z500 12),(R u12 Z500 12)⟩,⟨Z1228,Z5294,Z1228,Z1228⟩,⟨Z2196,(R (R (R Z5752 u38 38) u102 102) u127 127),Z2196,Z2196⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7198 u108 108),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z720 7),(R Z4602 u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u84 Z1438 84),(R Z5402 u127 127),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2461,(R Z5867 u127 127),Z2461,Z2461⟩,⟨Z3517,(R Z7464 u108 108),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z87,Z3805,(R Z7783 u108 108),Z87⟩,⟨Z909,Z4983,Z909,Z909⟩,⟨(R u106 Z1746 106),(R (R Z5600 u38 38) u102 102),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2719,(R Z6842 u28 28),Z2719,Z2719⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4211 u38 38) u102 102),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1124,Z5209,Z1124,Z1124⟩,⟨(R u7 Z1995 7),Z5691,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u116 Z2910 116),(R Z6988 u108 108),(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨(R u12 Z561 12),Z4453,(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R u121 (R u93 Z1280 93) 121),Z5319,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2259,(R Z5804 u107 107),Z2259,Z2259⟩,⟨Z3326,(R Z7252 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u12 Z764 12),Z4654,(R u12 Z764 12),(R u12 Z764 12)⟩,⟨(R u126 Z1541 126),Z5440,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u57 Z2509 57),Z6728,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3564,(R Z7553 u108 108),Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z194,Z3854,(R Z7845 u108 108),Z194⟩,⟨Z958,(R (R (R Z5003 u38 38) u102 102) u107 107),Z958,Z958⟩,⟨Z1814,Z5626,Z1814,Z1814⟩,⟨(R Z2769 u125 125),(R Z6865 u108 108),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨Z387,(R (R Z4271 u38 38) u102 102),Z387,Z387⟩,⟨(R u71 Z1163 71),Z5245,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2049,(R (R (R Z5720 u38 38) u102 102) u107 107),Z2049,Z2049⟩,⟨(R u121 Z2961 121),Z7040,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u93 Z635 93),(R Z4510 u127 127),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨Z1341,(R Z5354 u107 107),Z1341,Z1341⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z5822 u127 127),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3380,Z7286,Z3380,Z3380⟩⟩,⟨⟨(R Z806 u76 76),Z4694,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u93 Z1581 93),(R (R Z5459 u38 38) u102 102),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2560,Z6753,Z2560,Z2560⟩,⟨Z3620,Z7607,Z3620,Z3620⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3642,(R Z7627 u108 108),(R u1 Z5 1)⟩,⟨Z811,Z4711,Z811,Z811⟩,⟨(R u93 Z1591 93),(R Z5473 u107 107),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6758,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3862,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z1001 84),(R (R Z5008 u38 38) u102 102),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1819,Z5632,Z1819,Z1819⟩,⟨(R u126 Z2807 126),(R Z6874 u108 108),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z410,Z4287,Z410,Z410⟩,⟨(R u71 Z1172 71),Z5251,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2061,(R (R Z5725 u38 38) u102 102),Z2061,Z2061⟩,⟨(R u57 Z3019 57),(R Z7072 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z654,(R (R Z4523 u38 38) u102 102),Z654,Z654⟩,⟨(R Z1364 u28 28),Z5360,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u46 (R (R Z2370 u38 38) u42 42) 46),Z5829,(R u46 (R (R Z2370 u38 38) u42 42) 46),(R u46 (R (R Z2370 u38 38) u42 42) 46)⟩,⟨Z3388,(R Z7322 u28 28),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3716,(R Z7729 u108 108),(R u65 Z27 65)⟩,⟨(R u65 Z856 65),Z4934,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1651,Z5491,Z1651,Z1651⟩,⟨(R u116 Z2644 116),Z6794,(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨(R u7 Z303 7),Z3963,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R Z1049 u29 29),Z5036,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u116 Z1854 116),(R Z5649 u127 127),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2837,Z6895,Z2837,Z2837⟩⟩,⟨⟨(R u106 Z473 106),Z4338,(R u106 Z473 106),(R u106 Z473 106)⟩,⟨Z1212,(R Z5279 u107 107),Z1212,Z1212⟩,⟨(R u121 (R u106 Z2117 106) 121),(R (R Z5741 u38 38) u102 102),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z7147,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R Z701 u110 110),(R (R Z4545 u38 38) u102 102),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1391,(R Z5387 u107 107),Z1391,Z1391⟩,⟨(R (R Z2448 u107 107) u127 127),(R Z5852 u127 127),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3472,Z7428,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3778,(R (R Z7755 u28 28) u108 108),(R u1 Z45 1)⟩,⟨Z895,(R Z4957 u107 107),Z895,Z895⟩,⟨(R u65 Z1698 65),(R (R Z5587 u38 38) u102 102),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 Z2703 116),Z6818,(R u116 Z2703 116),(R u116 Z2703 116)⟩⟩,⟨⟨(R u71 Z328 71),Z4105,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5053 u127 127),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R Z1921 u102 102),(R Z5676 u107 107),(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨Z2874,Z6952,Z2874,Z2874⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z4367 u127 127),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R u57 Z1245 57),(R Z5302 u127 127),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2210,(R Z5793 u107 107),Z2210,Z2210⟩,⟨(R u126 Z3302 126),(R Z7217 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4618 u107 107) u127 127),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u93 Z1487 93),Z5413,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R Z2479 u64 64),(R Z5872 u127 127),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3527,(R Z7491 u28 28),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3825,(R Z7808 u108 108),(R u7 (R u1 Z101 1) 7)⟩,⟨Z935,Z4988,Z935,Z935⟩,⟨Z1765,(R (R Z5605 u38 38) u102 102),Z1765,Z1765⟩,⟨(R (R Z2744 u54 54) u61 61),Z6849,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z344 7),Z4226,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1129,Z5216,Z1129,Z1129⟩,⟨(R u71 Z2012 71),Z5699,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2924,Z7016,Z2924,Z2924⟩⟩,⟨⟨(R (R u12 Z571 12) u28 28),(R (R Z4470 u38 38) u102 102),(R (R u12 Z571 12) u28 28),(R (R u12 Z571 12) u28 28)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5340,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u46 Z2296 46),(R Z5811 u107 107),(R u46 Z2296 46),(R u46 Z2296 46)⟩,⟨Z3339,(R Z7261 u108 108),Z3339,Z3339⟩⟩,⟨⟨(R u12 Z775 12),Z4664,(R u12 Z775 12),(R u12 Z775 12)⟩,⟨Z1553,Z5447,Z1553,Z1553⟩,⟨(R u57 Z2522 57),(R Z6738 u28 28),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3574,(R Z7584 u108 108),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3649,(R Z7674 u108 108),(R u1 Z13 1)⟩,⟨(R u1 Z823 1),(R Z4719 u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5478 u107 107),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2599 116),Z6763,(R u116 Z2599 116),(R u116 Z2599 116)⟩⟩,⟨⟨Z247,Z3868,Z247,Z247⟩,⟨(R u116 (R u84 Z1009 84) 116),(R Z5021 u107 107),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1825,Z5636,Z1825,Z1825⟩,⟨(R Z2821 u102 102),(R Z6880 u108 108),(R Z2821 u102 102),(R Z2821 u102 102)⟩⟩,⟨⟨(R u65 Z422 65),Z4294,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1184,Z5255,Z1184,Z1184⟩,⟨Z2076,(R (R Z5729 u38 38) u102 102),Z2076,Z2076⟩,⟨(R u57 Z3029 57),(R Z7091 u108 108),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u46 Z665 46),(R (R Z4527 u38 38) u102 102),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨Z1372,(R (R Z5365 u38 38) u102 102),Z1372,Z1372⟩,⟨Z2407,Z5835,Z2407,Z2407⟩,⟨Z3433,(R Z7349 u108 108),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3742,(R Z7738 u28 28),(R u65 Z31 65)⟩,⟨Z871,Z4939,Z871,Z871⟩,⟨Z1656,Z5496,Z1656,Z1656⟩,⟨(R u116 Z2649 116),Z6801,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u7 Z314 7),Z4069,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u93 Z1058 93),Z5040,(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u116 Z1863 116),(R (R Z5655 u38 38) u102 102),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨Z2842,Z6900,Z2842,Z2842⟩⟩,⟨⟨(R u106 Z485 106),Z4346,(R u106 Z485 106),(R u106 Z485 106)⟩,⟨(R u84 Z1220 84),(R (R Z5284 u107 107) u127 127),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u106 Z2171 106),(R (R Z5745 u38 38) u102 102),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u116 Z3115 116),(R Z7163 u108 108),(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨Z705,(R (R (R Z4550 u38 38) u102 102) u127 127),Z705,Z705⟩,⟨(R u84 Z1422 84),Z5392,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R Z2452 u107 107) u127 127),Z5857,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3495,(R Z7446 u28 28),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3784,(R Z7762 u28 28),(R u65 Z65 65)⟩,⟨(R u84 Z902 84),Z4961,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u65 Z1704 65),Z5592,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 (R u84 Z2707 84) 116),Z6833,(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩⟩,⟨⟨(R u71 Z332 71),Z4191,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1108,(R (R Z5197 u38 38) u102 102),Z1108,Z1108⟩,⟨(R u7 Z1981 7),Z5680,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2878,(R Z6967 u108 108),Z2878,Z2878⟩⟩,⟨⟨(R u12 Z548 12),(R (R Z4428 u38 38) u102 102),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R u121 (R u93 Z1268 93) 121),Z5308,(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨Z2215,(R Z5797 u107 107),Z2215,Z2215⟩,⟨(R u126 Z3306 126),Z7227,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u71 Z745 71),Z4630,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R u93 Z1498 93) u125 125),(R (R Z5432 u38 38) u102 102),(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨Z2500,Z6717,Z2500,Z2500⟩,⟨Z3534,Z7515,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3829,Z7824,(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z942 u20 20),(R Z4993 u107 107),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1773,(R Z5618 u107 107),Z1773,Z1773⟩,⟨Z2755,Z6853,Z2755,Z2755⟩⟩,⟨⟨(R u71 Z364 71),Z4239,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1139 7),Z5220,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2019 71),(R Z5704 u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2945 57),(R Z7023 u108 108),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z621,Z4490,Z621,Z621⟩,⟨Z1326,Z5345,Z1326,Z1326⟩,⟨(R Z2321 u61 61),(R (R Z5815 u107 107) u127 127),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3353,Z7272,Z3353,Z3353⟩⟩,⟨⟨Z788,Z4674,Z788,Z788⟩,⟨Z1562,Z5451,Z1562,Z1562⟩,⟨(R u121 Z2541 121),Z6743,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3611,(R Z7590 u28 28),Z3611,Z3611⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3661,Z7699,(R u65 Z19 65)⟩,⟨(R u1 Z830 1),Z4924,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1638,Z5482,Z1638,Z1638⟩,⟨Z2613,Z6774,Z2613,Z2613⟩⟩,⟨⟨(R Z271 u38 38),Z3882,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R u84 Z1013 84),(R Z5025 u107 107),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1833,Z5640,Z1833,Z1833⟩,⟨Z2828,Z6887,Z2828,Z2828⟩⟩,⟨⟨(R u65 Z431 65),Z4321,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1197,(R (R Z5261 u38 38) u102 102),Z1197,Z1197⟩,⟨(R Z2080 u102 102),(R (R Z5733 u38 38) u102 102),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R u57 Z3033 57),Z7112,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z679,(R (R Z4531 u38 38) u102 102),Z679,Z679⟩,⟨Z1381,(R (R Z5369 u38 38) u102 102),Z1381,Z1381⟩,⟨Z2417,Z5840,Z2417,Z2417⟩,⟨Z3443,Z7367,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3752,(R Z7745 u28 28),(R u1 Z36 1)⟩,⟨Z883,Z4944,Z883,Z883⟩,⟨(R u1 Z1663 1),Z5501,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 Z2693 116),Z6807,(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4078 u38 38) u102 102),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1076,Z5044,Z1076,Z1076⟩,⟨(R Z1893 u38 38),(R (R Z5659 u38 38) u102 102),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2851,(R Z6907 u28 28),Z2851,Z2851⟩⟩,⟨⟨(R u12 Z496 12),Z4355,(R u12 Z496 12),(R u12 Z496 12)⟩,⟨Z1224,Z5288,Z1224,Z1224⟩,⟨(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),(R (R (R Z5749 u38 38) u102 102) u127 127),(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122)⟩,⟨(R u126 Z3208 126),(R Z7184 u108 108),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u7 Z714 7),(R Z4594 u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u84 Z1431 84),Z5398,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u46 Z2456 46),Z5864,(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3503,(R Z7457 u108 108),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3792,Z7777,(R u65 Z69 65)⟩,⟨(R u84 Z906 84),Z4979,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1728,Z5596,Z1728,Z1728⟩,⟨(R u116 (R u84 Z2711 84) 116),(R Z6839 u28 28),(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩⟩,⟨⟨(R u7 Z336 7),Z4207,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1119,Z5204,Z1119,Z1119⟩,⟨(R u7 Z1990 7),Z5687,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z2902 u54 54) u64 64),Z6985,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u12 Z555 12),Z4443,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R u121 Z1276 121),Z5315,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2250,(R (R Z5801 u107 107) u127 127),Z2250,Z2250⟩,⟨Z3319,(R Z7248 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u71 Z751 71),(R Z4646 u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u126 (R u93 Z1535 93) 126),Z5437,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R Z2504 u110 110),Z6725,(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3548,Z7547,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3835,Z7831,(R u84 Z183 84)⟩,⟨(R u84 Z948 84),Z4998,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1788,(R Z5622 u107 107),Z1788,Z1788⟩,⟨Z2764,(R Z6859 u108 108),Z2764,Z2764⟩⟩,⟨⟨(R u71 Z368 71),Z4265,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1148 7),Z5239,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2030,(R (R (R Z5717 u38 38) u102 102) u107 107),Z2030,Z2030⟩,⟨(R u121 Z2955 121),(R Z7031 u108 108),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z629,Z4502,Z629,Z629⟩,⟨(R Z1337 u122 122),Z5349,(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨Z2339,Z5819,Z2339,Z2339⟩,⟨Z3375,Z7277,Z3375,Z3375⟩⟩,⟨⟨Z800,Z4686,Z800,Z800⟩,⟨(R Z1574 u29 29),(R (R Z5456 u38 38) u102 102),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R u121 Z2548 121),Z6749,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3616,(R Z7594 u28 28),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3689,Z7717,(R u65 Z23 65)⟩,⟨(R u65 Z847 65),Z4929,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1642,Z5486,Z1642,Z1642⟩,⟨(R Z2637 u52 52),Z6786,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R Z295 u102 102),Z3923,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u84 Z1017 84),Z5031,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1844 u52 52),Z5645,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨Z2832,(R Z6891 u28 28),Z2832,Z2832⟩⟩,⟨⟨(R u12 Z443 12),(R (R Z4327 u38 38) u102 102),(R u12 Z443 12),(R u12 Z443 12)⟩,⟨(R Z1205 u20 20),(R (R Z5265 u38 38) u102 102),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u57 Z2095 57),(R (R (R Z5737 u38 38) u102 102) u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3059 121),(R Z7132 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z689,(R (R Z4540 u38 38) u102 102),Z689,Z689⟩,⟨Z1387,(R Z5382 u107 107),Z1387,Z1387⟩,⟨Z2425,(R Z5846 u127 127),Z2425,Z2425⟩,⟨Z3449,(R Z7394 u108 108),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3762,(R (R Z7750 u28 28) u108 108),(R u1 Z40 1)⟩,⟨(R Z888 u20 20),Z4949,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u65 Z1689 65),(R Z5505 u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u116 Z2698 116),Z6812,(R u116 Z2698 116),(R u116 Z2698 116)⟩⟩,⟨⟨(R u71 Z324 71),Z4094,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1088,Z5049,Z1088,Z1088⟩,⟨Z1911,(R Z5672 u107 107),Z1911,Z1911⟩,⟨Z2863,Z6926,Z2863,Z2863⟩⟩,⟨⟨(R u12 Z503 12),Z4360,(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1232,(R Z5297 u127 127),Z1232,Z1232⟩,⟨Z2198,(R Z5789 u107 107),Z2198,Z2198⟩,⟨(R (R Z3233 u61 61) u64 64),Z7199,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z722 7),(R Z4609 u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1443 u76 76),(R Z5407 u127 127),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨Z2463,(R Z5868 u127 127),Z2463,Z2463⟩,⟨Z3519,Z7469,Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z88,Z3806,(R Z7787 u108 108),Z88⟩,⟨Z910,Z4984,Z910,Z910⟩,⟨(R u106 Z1752 106),(R (R Z5601 u38 38) u102 102),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2735,(R Z6843 u28 28),Z2735,Z2735⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4212 u38 38) u102 102),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1125,Z5210,Z1125,Z1125⟩,⟨(R u7 Z1996 7),(R Z5692 u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u116 Z2916 116),(R Z6996 u28 28),(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨(R u12 Z564 12),Z4455,(R u12 Z564 12),(R u12 Z564 12)⟩,⟨Z1288,Z5321,Z1288,Z1288⟩,⟨(R u12 Z2260 12),(R (R Z5806 u107 107) u127 127),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3327,(R (R Z7253 u28 28) u108 108),Z3327,Z3327⟩⟩,⟨⟨(R u12 Z769 12),Z4658,(R u12 Z769 12),(R u12 Z769 12)⟩,⟨(R u126 Z1542 126),Z5441,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u57 Z2512 57),Z6731,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3566,(R Z7557 u108 108),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3858,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z969,(R (R Z5004 u38 38) u102 102),Z969,Z969⟩,⟨(R Z1815 u107 107),Z5627,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R Z2770 u125 125),Z6866,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4278 u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1165 71),(R Z5246 u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2052 u38 38),(R (R (R Z5721 u38 38) u102 102) u107 107),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u121 Z2962 121),(R Z7043 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u93 Z641 93),(R (R (R Z4519 u38 38) u102 102) u107 107),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1352,Z5355,Z1352,Z1352⟩,⟨(R (R Z2346 u110 110) u125 125),Z5823,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3382,(R Z7287 u108 108),Z3382,Z3382⟩⟩,⟨⟨(R Z807 u76 76),Z4696,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u93 Z1582 93),(R (R Z5460 u38 38) u102 102),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2570,(R Z6754 u28 28),Z2570,Z2570⟩,⟨Z3632,Z7613,Z3632,Z3632⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3644,Z7636,(R u1 Z6 1)⟩,⟨(R u1 Z814 1),Z4714,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1604 u127 127),(R Z5474 u107 107),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6759,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3863,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R (R Z5009 u38 38) u102 102),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1820,Z5633,Z1820,Z1820⟩,⟨(R u126 Z2809 126),Z6875,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u65 Z415 65),Z4288,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1174 71),Z5252,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2064,(R (R Z5726 u38 38) u102 102),Z2064,Z2064⟩,⟨(R u57 Z3020 57),Z7077,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u46 Z656 46),(R (R Z4524 u38 38) u102 102),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R Z1365 u28 28),Z5361,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2401,(R Z5831 u127 127),Z2401,Z2401⟩,⟨Z3390,(R Z7328 u108 108),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3719,(R Z7733 u28 28),(R u65 Z28 65)⟩,⟨Z859,Z4935,Z859,Z859⟩,⟨Z1653,(R Z5493 u127 127),Z1653,Z1653⟩,⟨(R u116 Z2645 116),Z6795,(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R u7 Z304 7),Z3967,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u93 Z1051 93),Z5037,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u116 Z1856 116),Z5650,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨Z2838,Z6896,Z2838,Z2838⟩⟩,⟨⟨(R u106 Z476 106),Z4342,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R u84 Z1213 84),(R Z5280 u107 107),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R (R (R Z5742 u38 38) u102 102) u127 127),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7148 u108 108),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z702 u110 110),(R (R Z4546 u38 38) u102 102),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1392,(R (R Z5389 u107 107) u127 127),Z1392,Z1392⟩,⟨(R Z2449 u107 107),Z5853,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3488,(R Z7430 u108 108),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3780,(R Z7758 u28 28),(R u65 Z62 65)⟩,⟨Z897,Z4958,Z897,Z897⟩,⟨(R u65 Z1700 65),(R Z5589 u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 Z2704 116),(R Z6829 u28 28),(R u116 Z2704 116),(R u116 Z2704 116)⟩⟩,⟨⟨(R u71 Z329 71),Z4107,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1103,Z5054,Z1103,Z1103⟩,⟨(R Z1922 u102 102),(R Z5677 u107 107),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R Z2875 u127 127),(R Z6955 u108 108),(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),Z4422,(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R u57 Z1250 57),Z5303,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2212,(R Z5794 u107 107),Z2212,Z2212⟩,⟨(R u126 Z3303 126),Z7222,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4619 u107 107) u127 127),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R u93 Z1495 93) u125 125),(R Z5414 u127 127),(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨Z2488,Z6713,Z2488,Z2488⟩,⟨Z3528,(R Z7497 u108 108),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3826,Z7818,(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z938 u20 20),Z4989,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1768,(R (R Z5606 u38 38) u102 102),Z1768,Z1768⟩,⟨Z2746,Z6850,Z2746,Z2746⟩⟩,⟨⟨(R u71 Z361 71),Z4227,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1132 7),Z5217,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2013 71),(R Z5701 u127 127),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2928,Z7017,Z2928,Z2928⟩⟩,⟨⟨(R (R u12 Z572 12) u28 28),(R Z4478 u107 107),(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5341 u38 38) u102 102),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u46 Z2297 46),(R Z5812 u107 107),(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3341,Z7262,Z3341,Z3341⟩⟩,⟨⟨(R u12 Z777 12),Z4666,(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1558,Z5448,Z1558,Z1558⟩,⟨(R u57 Z2524 57),Z6739,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3575,Z7585,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3651,(R Z7690 u28 28),(R u1 Z14 1)⟩,⟨(R u1 Z825 1),Z4722,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5479 u107 107),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2602 116),Z6766,(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨Z268,Z3875,Z268,Z268⟩,⟨(R u84 Z1010 84),(R Z5022 u107 107),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1827,(R Z5637 u127 127),Z1827,Z1827⟩,⟨Z2825,Z6884,Z2825,Z2825⟩⟩,⟨⟨(R u65 Z424 65),Z4301,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1186,(R Z5257 u127 127),Z1186,Z1186⟩,⟨(R Z2077 u102 102),(R (R Z5730 u38 38) u102 102),(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨(R u57 Z3030 57),(R Z7097 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u46 Z667 46),(R (R Z4528 u38 38) u102 102),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨Z1373,(R (R Z5366 u38 38) u102 102),Z1373,Z1373⟩,⟨Z2409,(R Z5836 u127 127),Z2409,Z2409⟩,⟨Z3437,(R Z7355 u28 28),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3743,(R Z7741 u28 28),(R u65 Z32 65)⟩,⟨Z873,Z4940,Z873,Z873⟩,⟨Z1657,(R Z5498 u127 127),Z1657,Z1657⟩,⟨Z2651,(R Z6802 u108 108),Z2651,Z2651⟩⟩,⟨⟨(R u7 Z316 7),Z4071,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u93 Z1064 93),(R Z5041 u127 127),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R Z1866 u108 108),(R (R Z5656 u38 38) u102 102),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2843,Z6903,Z2843,Z2843⟩⟩,⟨⟨(R u106 Z486 106),Z4347,(R u106 Z486 106),(R u106 Z486 106)⟩,⟨(R u84 Z1221 84),Z5285,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),(R (R (R Z5746 u38 38) u102 102) u127 127),(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122)⟩,⟨(R (R Z3120 u108 108) u122 122),(R Z7167 u108 108),(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z4551 u38 38) u102 102) u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u84 Z1425 84),Z5394,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z5859 u127 127),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3498,(R Z7448 u28 28),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3786,(R (R Z7763 u28 28) u108 108),(R u65 Z66 65)⟩,⟨(R u84 Z903 84),Z4962,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1706,Z5593,Z1706,Z1706⟩,⟨(R u116 (R u84 Z2708 84) 116),Z6834,(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩⟩,⟨⟨(R u71 Z333 71),Z4195,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1109,(R Z5199 u107 107),Z1109,Z1109⟩,⟨(R u7 Z1984 7),Z5682,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2888,Z6975,Z2888,Z2888⟩⟩,⟨⟨(R u12 Z550 12),(R Z4434 u107 107),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R u121 Z1270 121),(R Z5309 u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2247,(R Z5798 u107 107),Z2247,Z2247⟩,⟨(R Z3315 u127 127),Z7241,(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R u71 Z746 71),Z4634,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5434 u107 107),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R (R Z2501 u108 108) u110 110),Z6719,(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,⟨Z3545,(R Z7518 u108 108),Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z141,Z3830,Z7826,Z141⟩,⟨(R u84 Z944 84),Z4995,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1779,(R Z5619 u107 107),Z1779,Z1779⟩,⟨Z2757,Z6855,Z2757,Z2757⟩⟩,⟨⟨(R u71 Z365 71),Z4246,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1141 7),(R Z5221 u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2021 71),Z5705,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2946 57),Z7024,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z625 u29 29),Z4494,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1328,Z5346,Z1328,Z1328⟩,⟨Z2332,(R (R Z5816 u107 107) u127 127),Z2332,Z2332⟩,⟨Z3359,Z7273,Z3359,Z3359⟩⟩,⟨⟨Z794,Z4679,Z794,Z794⟩,⟨Z1563,Z5452,Z1563,Z1563⟩,⟨(R u121 Z2542 121),(R Z6744 u108 108),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3613,(R Z7591 u28 28),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3663,Z7702,(R u65 Z20 65)⟩,⟨(R u65 Z840 65),Z4925,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1639,Z5483,Z1639,Z1639⟩,⟨Z2632,(R Z6775 u108 108),Z2632,Z2632⟩⟩,⟨⟨Z287,Z3883,Z287,Z287⟩,⟨(R u116 (R u84 Z1014 84) 116),(R Z5026 u107 107),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z1836,(R Z5642 u127 127),Z1836,Z1836⟩,⟨Z2829,Z6888,Z2829,Z2829⟩⟩,⟨⟨Z436,Z4322,Z436,Z436⟩,⟨Z1198,(R (R Z5262 u38 38) u102 102),Z1198,Z1198⟩,⟨Z2081,(R (R Z5734 u38 38) u102 102),Z2081,Z2081⟩,⟨(R u57 Z3034 57),Z7123,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z680,(R (R Z4532 u38 38) u102 102),Z680,Z680⟩,⟨Z1384,(R (R Z5370 u38 38) u102 102),Z1384,Z1384⟩,⟨Z2418,(R Z5842 u127 127),Z2418,Z2418⟩,⟨Z3445,Z7378,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3754,(R Z7747 u28 28),(R u1 Z37 1)⟩,⟨Z884,Z4945,Z884,Z884⟩,⟨(R u1 Z1666 1),(R Z5502 u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 Z2694 116),(R Z6808 u28 28),(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4079 u38 38) u102 102),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1077,(R Z5046 u127 127),Z1077,Z1077⟩,⟨(R Z1894 u38 38),(R (R Z5660 u38 38) u102 102),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2852,Z6911,Z2852,Z2852⟩⟩,⟨⟨(R u12 Z497 12),Z4356,(R u12 Z497 12),(R u12 Z497 12)⟩,⟨(R u84 Z1225 84),Z5289,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2190,(R (R Z5750 u38 38) u102 102),Z2190,Z2190⟩,⟨(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),Z7185,(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4598 u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1433,Z5399,Z1433,Z1433⟩,⟨(R u46 Z2458 46),(R Z5865 u127 127),(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3505,Z7461,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3801,(R Z7778 u108 108),(R u65 Z70 65)⟩,⟨Z907,(R (R Z4980 u38 38) u102 102),Z907,Z907⟩,⟨(R (R Z1734 u38 38) u42 42),(R Z5597 u127 127),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R u116 (R u84 Z2712 84) 116),(R Z6840 u28 28),(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4209 u38 38) u102 102),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1121,Z5205,Z1121,Z1121⟩,⟨(R u7 Z1992 7),Z5688,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z6986,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u12 Z557 12),Z4447,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R u121 Z1277 121),(R (R Z5316 u38 38) u102 102),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u12 Z2251 12),(R Z5802 u107 107),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3321,(R Z7249 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z758,Z4649,Z758,Z758⟩,⟨(R u126 (R u93 Z1536 93) 126),Z5438,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R (R Z2506 u108 108) u110 110),Z6726,(R (R Z2506 u108 108) u110 110),(R (R Z2506 u108 108) u110 110)⟩,⟨Z3550,(R Z7548 u108 108),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3837,(R Z7837 u108 108),(R u84 Z186 84)⟩,⟨(R u84 Z950 84),Z4999,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1791,(R (R Z5624 u107 107) u127 127),Z1791,Z1791⟩,⟨(R Z2766 u125 125),Z6863,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u71 Z369 71),Z4266,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u7 Z1149 7),Z5243,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2036,(R (R (R Z5718 u38 38) u102 102) u107 107),Z2036,Z2036⟩,⟨(R u121 Z2956 121),(R Z7033 u108 108),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u93 Z631 93),Z4503,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R Z1339 u122 122),(R Z5351 u127 127),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R (R Z2342 u110 110) u125 125),Z5820,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3376,(R Z7279 u108 108),Z3376,Z3376⟩⟩,⟨⟨Z804,(R Z4690 u127 127),Z804,Z804⟩,⟨(R Z1579 u29 29),(R (R Z5457 u38 38) u102 102),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨(R u121 Z2550 121),Z6750,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3617,(R Z7596 u28 28),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3690,(R Z7719 u108 108),(R u65 Z24 65)⟩,⟨(R u65 Z849 65),Z4931,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1644,Z5488,Z1644,Z1644⟩,⟨(R Z2638 u52 52),Z6788,(R Z2638 u52 52),(R Z2638 u52 52)⟩⟩,⟨⟨(R Z296 u102 102),(R (R Z3930 u38 38) u102 102),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1023,Z5032,Z1023,Z1023⟩,⟨(R u116 Z1847 116),(R Z5646 u127 127),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2833,Z6892,Z2833,Z2833⟩⟩,⟨⟨Z446,(R (R Z4328 u38 38) u102 102),Z446,Z446⟩,⟨(R Z1207 u20 20),(R (R Z5266 u38 38) u102 102),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u57 Z2097 57),(R (R Z5738 u38 38) u102 102),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R (R Z3069 u107 107) u127 127),(R (R Z7133 u28 28) u108 108),(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨Z690,(R (R Z4542 u38 38) u102 102),Z690,Z690⟩,⟨Z1388,(R Z5383 u107 107),Z1388,Z1388⟩,⟨Z2427,Z5847,Z2427,Z2427⟩,⟨Z3452,(R Z7407 u108 108),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3763,(R Z7751 u28 28),(R u1 Z41 1)⟩,⟨(R u84 Z891 84),Z4953,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u65 Z1692 65),Z5506,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 (R u84 Z2699 84) 116),Z6813,(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩⟩,⟨⟨(R u71 Z325 71),Z4098,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5050 u127 127),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1914,(R Z5673 u107 107),Z1914,Z1914⟩,⟨Z2864,(R Z6928 u108 108),Z2864,Z2864⟩⟩,⟨⟨Z519,Z4362,Z519,Z519⟩,⟨Z1235,Z5298,Z1235,Z1235⟩,⟨Z2200,(R Z5790 u107 107),Z2200,Z2200⟩,⟨(R (R Z3234 u61 61) u64 64),Z7203,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z723 7),(R Z4610 u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u93 Z1475 93),Z5409,(R u93 Z1475 93),(R u93 Z1475 93)⟩,⟨(R u46 Z2467 46),Z5869,(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3521,(R Z7470 u108 108),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3809,(R Z7791 u108 108),(R u7 (R u1 Z89 1) 7)⟩,⟨Z915,Z4985,Z915,Z915⟩,⟨(R u106 Z1753 106),(R (R Z5602 u38 38) u102 102),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R (R Z2740 u54 54) u61 61),(R (R Z6844 u28 28) u108 108),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4218 u107 107),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1126,(R (R Z5211 u38 38) u102 102),Z1126,Z1126⟩,⟨(R u7 Z1997 7),Z5696,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2920,(R (R Z6997 u28 28) u108 108),Z2920,Z2920⟩⟩,⟨⟨(R (R u12 Z567 12) u28 28),Z4457,(R (R u12 Z567 12) u28 28),(R (R u12 Z567 12) u28 28)⟩,⟨Z1296,Z5323,Z1296,Z1296⟩,⟨(R u12 Z2261 12),(R Z5807 u107 107),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3333,(R Z7254 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R u12 Z770 12),Z4659,(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R u126 Z1544 126),(R Z5442 u127 127),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u57 Z2515 57),Z6733,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3568,(R Z7561 u108 108),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3859,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z997 84),(R (R Z5005 u38 38) u102 102),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R Z1816 u107 107),Z5628,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R Z2771 u125 125),Z6868,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u1 Z398 1),Z4284,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1167 71),(R (R Z5247 u38 38) u102 102),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2053 u38 38),(R (R (R Z5722 u38 38) u102 102) u107 107),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u121 Z2963 121),Z7044,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u93 Z644 93),(R (R (R Z4520 u38 38) u102 102) u107 107),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1358,Z5356,Z1358,Z1358⟩,⟨(R u62 (R u46 Z2351 46) 62),Z5824,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3384,(R Z7289 u108 108),Z3384,Z3384⟩⟩,⟨⟨Z808,Z4698,Z808,Z808⟩,⟨Z1584,(R (R Z5461 u38 38) u102 102),Z1584,Z1584⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6755,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3633,(R Z7614 u108 108),Z3633,Z3633⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3645,(R Z7639 u108 108),(R u1 Z7 1)⟩,⟨(R u1 Z817 1),Z4716,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1606,(R Z5475 u107 107),Z1606,Z1606⟩,⟨(R u116 Z2589 116),(R Z6760 u108 108),(R u116 Z2589 116),(R u116 Z2589 116)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3864,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R (R Z5010 u38 38) u102 102),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1822,Z5634,Z1822,Z1822⟩,⟨(R u126 Z2813 126),Z6877,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u65 Z418 65),Z4290,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1175 71),Z5253,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2073,(R (R Z5727 u38 38) u102 102),Z2073,Z2073⟩,⟨(R u57 Z3021 57),(R Z7078 u108 108),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u46 Z661 46),(R (R Z4525 u38 38) u102 102),(R u46 Z661 46),(R u46 Z661 46)⟩,⟨(R Z1366 u28 28),(R Z5362 u127 127),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2402,Z5832,Z2402,Z2402⟩,⟨Z3410,Z7337,Z3410,Z3410⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3733,(R Z7734 u28 28),(R u65 Z29 65)⟩,⟨Z864,(R Z4936 u127 127),Z864,Z864⟩,⟨Z1654,Z5494,Z1654,Z1654⟩,⟨(R u116 Z2646 116),Z6799,(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R u7 Z309 7),(R Z3971 u127 127),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u93 Z1054 93),Z5038,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z1857,(R Z5651 u127 127),Z1857,Z1857⟩,⟨Z2839,(R Z6897 u108 108),Z2839,Z2839⟩⟩,⟨⟨Z483,Z4343,Z483,Z483⟩,⟨Z1217,(R Z5281 u107 107),Z1217,Z1217⟩,⟨(R u121 Z2126 121),(R (R Z5743 u38 38) u102 102),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z7153,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R Z703 u110 110),(R (R Z4547 u38 38) u102 102),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1393,Z5390,Z1393,Z1393⟩,⟨(R (R Z2450 u107 107) u127 127),Z5854,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3489,(R Z7440 u108 108),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3782,(R (R Z7759 u28 28) u108 108),(R u65 Z63 65)⟩,⟨Z899,Z4959,Z899,Z899⟩,⟨(R u65 Z1701 65),Z5590,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u116 (R u84 Z2705 84) 116),Z6830,(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩⟩,⟨⟨(R u71 Z330 71),Z4111,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1105,(R Z5055 u127 127),Z1105,Z1105⟩,⟨Z1923,(R Z5678 u107 107),Z1923,Z1923⟩,⟨(R Z2876 u127 127),Z6958,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R Z545 u107 107),(R (R Z4426 u38 38) u102 102),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u57 Z1251 57),Z5305,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2213,(R (R Z5795 u107 107) u127 127),Z2213,Z2213⟩,⟨(R u126 Z3304 126),(R Z7223 u108 108),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u71 Z740 71),Z4621,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R u93 Z1496 93) u125 125),(R Z5416 u127 127),(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨Z2489,Z6714,Z2489,Z2489⟩,⟨Z3530,Z7505,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3827,(R Z7819 u108 108),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z940 u20 20),(R Z4990 u127 127),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1770,(R (R (R Z5607 u38 38) u102 102) u127 127),Z1770,Z1770⟩,⟨Z2749,Z6851,Z2749,Z2749⟩⟩,⟨⟨(R u71 Z362 71),Z4228,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1135 7),Z5218,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2016 71),Z5702,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2939 57),(R Z7018 u108 108),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z599,Z4485,Z599,Z599⟩,⟨Z1317,(R Z5343 u107 107),Z1317,Z1317⟩,⟨(R u46 Z2304 46),(R (R Z5813 u107 107) u127 127),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3351,Z7265,Z3351,Z3351⟩⟩,⟨⟨Z782,(R Z4670 u127 127),Z782,Z782⟩,⟨Z1559,Z5449,Z1559,Z1559⟩,⟨(R u121 Z2535 121),Z6740,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3579,(R Z7588 u28 28),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3656,(R Z7692 u28 28),(R u1 Z17 1)⟩,⟨(R u1 Z827 1),(R Z4730 u127 127),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R Z5480 u107 107) u127 127),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2605,(R Z6769 u28 28),Z2605,Z2605⟩⟩,⟨⟨(R Z269 u38 38),Z3880,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R Z5023 u107 107),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1829,Z5638,Z1829,Z1829⟩,⟨Z2826,Z6885,Z2826,Z2826⟩⟩,⟨⟨(R u65 Z427 65),Z4303,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1191,(R (R (R Z5259 u38 38) u102 102) u107 107),Z1191,Z1191⟩,⟨(R Z2078 u102 102),(R (R (R Z5731 u38 38) u102 102) u127 127),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u57 Z3031 57),Z7102,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u46 Z670 46),(R (R Z4529 u38 38) u102 102),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨Z1374,(R (R Z5367 u38 38) u102 102),Z1374,Z1374⟩,⟨Z2411,(R Z5837 u127 127),Z2411,Z2411⟩,⟨Z3439,(R Z7357 u28 28),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3746,(R Z7743 u28 28),(R u65 Z33 65)⟩,⟨Z881,(R (R Z4941 u38 38) u102 102),Z881,Z881⟩,⟨Z1658,Z5499,Z1658,Z1658⟩,⟨Z2656,Z6803,Z2656,Z2656⟩⟩,⟨⟨(R u7 Z317 7),Z4074,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u93 Z1067 93),Z5042,(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨Z1871,(R (R Z5657 u38 38) u102 102),Z1871,Z1871⟩,⟨Z2848,Z6905,Z2848,Z2848⟩⟩,⟨⟨(R Z487 u76 76),Z4350,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1222,Z5286,Z1222,Z1222⟩,⟨(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),(R (R Z5747 u38 38) u102 102),(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122)⟩,⟨(R u126 Z3201 126),Z7179,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R Z4552 u38 38) u102 102) u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1427,(R Z5396 u127 127),Z1427,Z1427⟩,⟨Z2454,(R Z5861 u127 127),Z2454,Z2454⟩,⟨Z3500,(R (R Z7449 u28 28) u108 108),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3787,(R (R Z7765 u28 28) u108 108),(R u65 Z67 65)⟩,⟨(R u84 Z904 84),Z4963,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1712,Z5594,Z1712,Z1712⟩,⟨(R u116 Z2709 116),(R Z6835 u108 108),(R u116 Z2709 116),(R u116 Z2709 116)⟩⟩,⟨⟨Z334,Z4205,Z334,Z334⟩,⟨Z1112,Z5200,Z1112,Z1112⟩,⟨(R u7 Z1986 7),Z5684,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z6976,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u12 Z551 12),Z4440,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R u121 Z1271 121),Z5310,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2248,(R Z5799 u107 107),Z2248,Z2248⟩,⟨Z3317,(R Z7244 u108 108),Z3317,Z3317⟩⟩,⟨⟨(R u71 Z748 71),Z4640,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u126 (R u93 Z1530 93) 126),Z5435,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R (R Z2502 u108 108) u110 110),Z6720,(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,⟨Z3546,(R Z7526 u28 28),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3832,(R Z7827 u108 108),(R u12 Z156 12)⟩,⟨(R u84 Z945 84),Z4996,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1782,(R Z5620 u107 107),Z1782,Z1782⟩,⟨Z2758,Z6856,Z2758,Z2758⟩⟩,⟨⟨(R u71 Z366 71),(R Z4250 u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1143 7),Z5235,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2022 71),(R Z5706 u127 127),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2947 57),Z7026,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z626,Z4498,Z626,Z626⟩,⟨Z1331,Z5347,Z1331,Z1331⟩,⟨Z2334,Z5817,Z2334,Z2334⟩,⟨Z3372,(R Z7274 u108 108),Z3372,Z3372⟩⟩,⟨⟨Z798,Z4682,Z798,Z798⟩,⟨Z1571,(R Z5453 u127 127),Z1571,Z1571⟩,⟨(R u121 Z2544 121),Z6745,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3614,(R Z7592 u28 28),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3665,(R Z7714 u108 108),(R u65 Z21 65)⟩,⟨(R u65 Z843 65),(R (R Z4926 u38 38) u102 102),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1640,Z5484,Z1640,Z1640⟩,⟨(R Z2634 u52 52),(R Z6783 u28 28),(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨Z290,Z3884,Z290,Z290⟩,⟨(R u116 (R u84 Z1015 84) 116),Z5029,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R Z1839 u52 52),Z5643,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨Z2830,Z6889,Z2830,Z2830⟩⟩,⟨⟨Z440,Z4323,Z440,Z440⟩,⟨Z1202,(R (R Z5263 u38 38) u102 102),Z1202,Z1202⟩,⟨(R Z2082 u102 102),(R (R Z5735 u38 38) u102 102),(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨(R u121 Z3046 121),(R Z7124 u108 108),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z681,(R (R Z4535 u38 38) u102 102),Z681,Z681⟩,⟨Z1385,(R (R Z5371 u38 38) u102 102),Z1385,Z1385⟩,⟨Z2420,Z5843,Z2420,Z2420⟩,⟨Z3446,(R Z7379 u108 108),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3756,(R Z7748 u28 28),(R u1 Z38 1)⟩,⟨(R Z885 u20 20),Z4946,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u1 Z1668 1),Z5503,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u116 (R u84 Z2696 84) 116),Z6810,(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4086 u107 107),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1079,Z5047,Z1079,Z1079⟩,⟨Z1897,(R (R Z5661 u38 38) u102 102),Z1897,Z1897⟩,⟨Z2854,(R Z6913 u108 108),Z2854,Z2854⟩⟩,⟨⟨(R u12 Z499 12),Z4358,(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R u84 Z1226 84),Z5290,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2194,(R (R (R Z5751 u38 38) u102 102) u127 127),Z2194,Z2194⟩,⟨Z3231,(R Z7192 u28 28),Z3231,Z3231⟩⟩,⟨⟨(R u7 Z719 7),(R Z4599 u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u84 Z1435 84),Z5400,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2459,Z5866,Z2459,Z2459⟩,⟨Z3506,Z7463,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3803,Z7779,(R u65 Z71 65)⟩,⟨Z908,(R Z4982 u107 107),Z908,Z908⟩,⟨(R u106 Z1740 106),(R (R (R Z5599 u38 38) u102 102) u107 107),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R u116 Z2713 116),(R Z6841 u28 28),(R u116 Z2713 116),(R u116 Z2713 116)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4210 u38 38) u102 102),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1123,(R Z5207 u127 127),Z1123,Z1123⟩,⟨(R u7 Z1993 7),Z5689,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u116 Z2905 116),Z6987,(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨(R u12 Z559 12),Z4449,(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5318 u107 107),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R u12 Z2252 12),(R Z5803 u107 107),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3325,(R Z7250 u28 28),Z3325,Z3325⟩⟩,⟨⟨(R u12 Z759 12),Z4650,(R u12 Z759 12),(R u12 Z759 12)⟩,⟨(R u126 Z1539 126),Z5439,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2507,(R Z6727 u108 108),Z2507,Z2507⟩,⟨Z3563,Z7551,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3841,(R Z7843 u108 108),(R Z189 u76 76)⟩,⟨(R u84 Z952 84),(R Z5001 u127 127),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z1813 u107 107),Z5625,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R Z2767 u125 125),Z6864,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4269 u38 38) u102 102),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1158 71),Z5244,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2047,(R (R (R Z5719 u38 38) u102 102) u107 107),Z2047,Z2047⟩,⟨(R u121 Z2957 121),Z7038,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z632,Z4506,Z632,Z632⟩,⟨(R Z1340 u122 122),(R (R Z5352 u38 38) u102 102),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R (R Z2344 u110 110) u125 125),Z5821,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3378,(R Z7283 u108 108),Z3378,Z3378⟩⟩,⟨⟨(R Z805 u76 76),(R Z4691 u127 127),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u93 Z1580 93),(R (R Z5458 u38 38) u102 102),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u121 Z2551 121),Z6751,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3619,Z7605,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3691,(R Z7723 u108 108),(R u65 Z25 65)⟩,⟨(R u65 Z851 65),Z4932,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1646,Z5489,Z1646,Z1646⟩,⟨(R u116 Z2640 116),(R Z6789 u108 108),(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨(R Z297 u102 102),(R Z3939 u107 107),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R Z1044 u29 29),Z5033,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z1848,Z5647,Z1848,Z1848⟩,⟨Z2834,Z6893,Z2834,Z2834⟩⟩,⟨⟨(R u12 Z452 12),(R Z4334 u107 107),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R u84 Z1209 84),(R (R (R Z5267 u38 38) u102 102) u127 127),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u57 Z2099 57),(R (R Z5739 u38 38) u102 102),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3071,(R Z7134 u28 28),Z3071,Z3071⟩⟩,⟨⟨Z692,(R (R Z4543 u38 38) u102 102),Z692,Z692⟩,⟨Z1389,(R Z5384 u107 107),Z1389,Z1389⟩,⟨Z2429,Z5848,Z2429,Z2429⟩,⟨Z3454,(R Z7413 u28 28),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3775,(R Z7753 u28 28),(R u1 Z42 1)⟩,⟨(R u84 Z892 84),Z4954,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u65 Z1694 65),(R Z5507 u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 (R u84 Z2701 84) 116),(R Z6814 u108 108),(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩⟩,⟨⟨(R u71 Z326 71),Z4099,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5051,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R Z1919 u102 102),(R Z5674 u107 107),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z2872 u127 127),Z6940,(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R Z540 u76 76),(R Z4365 u127 127),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u57 Z1239 57),Z5299,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2204,(R Z5791 u107 107),Z2204,Z2204⟩,⟨(R (R Z3235 u61 61) u64 64),Z7204,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z725 7),(R Z4611 u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u93 Z1484 93),(R Z5411 u127 127),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u46 Z2469 46),(R Z5870 u127 127),(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3522,(R Z7479 u108 108),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3823,Z7798,(R u7 (R u1 Z99 1) 7)⟩,⟨Z917,Z4986,Z917,Z917⟩,⟨(R u106 Z1758 106),(R (R Z5603 u38 38) u102 102),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6845 u28 28),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z342 7),Z4221,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1127,(R Z5213 u107 107),Z1127,Z1127⟩,⟨(R u71 Z2007 71),(R Z5697 u127 127),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u116 Z2921 116),(R Z7000 u28 28),(R u116 Z2921 116),(R u116 Z2921 116)⟩⟩,⟨⟨(R (R u12 Z569 12) u28 28),(R Z4465 u127 127),(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5324,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u12 Z2262 12),(R Z5808 u107 107),(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3335,(R Z7256 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R u12 Z771 12),Z4662,(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R u126 Z1545 126),(R (R Z5443 u38 38) u102 102),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u57 Z2518 57),Z6735,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3570,(R Z7568 u28 28),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3860,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z998 84),(R (R Z5006 u38 38) u102 102),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R Z1817 u107 107),Z5629,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u126 Z2800 126),Z6869,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u1 Z401 1),Z4285,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u71 Z1169 71),(R Z5249 u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2054 u38 38),(R (R (R Z5723 u38 38) u102 102) u107 107),(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7046,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z647,(R (R Z4521 u38 38) u102 102),Z647,Z647⟩,⟨(R Z1362 u28 28),Z5357,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u62 (R u46 Z2358 46) 62),Z5825,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3385,(R Z7303 u108 108),Z3385,Z3385⟩⟩,⟨⟨(R Z809 u76 76),Z4702,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1585,(R (R Z5462 u38 38) u102 102),Z1585,Z1585⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6756,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3635,(R Z7619 u108 108),Z3635,Z3635⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32417 ok32417)
