import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1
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
private def s35441 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260783) (lf 936849887898239002) (lf 57349)) (node (lf 2617548835) (lf 1026920777309929496) (lf 2617548835) (lf 2617548835)) (node (lf 106115691389105) (lf 8634112153373526245428) (lf 106115691389105) (lf 106115691389105)) (node (lf 131407411765419) (lf 8191075019440519381000) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 106507) (lf 85766739034119) (lf 7010555472807673069606) (lf 106507)) (node (lf 1515687) (lf 810733699665920028) (lf 1515687) (lf 1515687)) (node (lf 1477220814650114056) (lf 5100863546) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 1728691) (lf 7231799293808627335180) (lf 1728691) (lf 1728691))) (node (node (lf 10805715081) (lf 1035927976698888203) (lf 7453376422963449479230) (lf 10805715081)) (node (lf 7449600047) (lf 1026906485001322524) (lf 7449600047) (lf 7449600047)) (node (lf 1728595) (lf 5771984968) (lf 1728595) (lf 1728595)) (node (lf 3162391) (lf 765699900402040852) (lf 3162391) (lf 3162391))) (node (node (lf 120407060603027) (lf 125351037157387) (lf 120407060603027) (lf 120407060603027)) (node (lf 65424633159703) (lf 8412697176895033917484) (lf 65424633159703) (lf 65424633159703)) (node (lf 7181459523) (lf 8634112174264247173210) (lf 7181459523) (lf 7181459523)) (node (lf 3375425) (lf 7231844335302459260950) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1335429) (lf 3375481) (lf 6494019613846566944800) (lf 1335429)) (node (lf 29140078338083) (lf 1026926274868150296) (lf 29140078338083) (lf 29140078338083)) (node (lf 6644342851) (lf 8043645207327418089526) (lf 6644342851) (lf 6644342851)) (node (lf 62129856929871) (lf 7010555456314998652936) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 86321394720901) (lf 810742494416699403) (lf 8191246172719034187814) (lf 86321394720901)) (node (lf 58827831877675) (lf 8855256896282189807644) (lf 58827831877675) (lf 58827831877675)) (node (lf 1053962173196812426) (lf 125351037157434) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1941693) (lf 828750301761896460) (lf 1941693) (lf 1941693))) (node (node (lf 12013723795) (lf 9329115194) (lf 12013723795) (lf 12013723795)) (node (lf 62126769446929) (lf 8855247897879028072492) (lf 62126769446929) (lf 62126769446929)) (node (lf 12618104422856248672326) (lf 1035953265466703944) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3211553) (lf 855775192826560532) (lf 3211553) (lf 3211553))) (node (node (lf 1946329101) (lf 125353654681700) (lf 1946329101) (lf 1946329101)) (node (lf 9076626847213796245654) (lf 8043600170231632674868) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15369789637) (lf 6272523563778688778248) (lf 15369789637) (lf 15369789637)) (node (lf 3408201) (lf 8191102048734865047574) (lf 3408201) (lf 3408201)))) (node (node (node (lf 4630585349) (lf 9060401163) (lf 7305793446681575456800) (lf 4630585349)) (node (lf 125905692565667) (lf 128649974611992) (lf 125905692565667) (lf 125905692565667)) (node (lf 42336097181763) (lf 1026920777310109750) (lf 42336097181763) (lf 42336097181763)) (node (lf 16175194287) (lf 7453367386077380771848) (lf 16175194287) (lf 16175194287))) (node (node (lf 647215) (lf 819754091852234759) (lf 936849889374634032) (lf 647215)) (node (lf 26941055082509) (lf 8486367050803601473564) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449747535) (lf 105558888218688) (lf 7449747535) (lf 7449747535)) (node (lf 3293443) (lf 7674638245168773726220) (lf 3293443) (lf 3293443))) (node (node (lf 30238650343447) (lf 9060401224) (lf 30238650343447) (lf 30238650343447)) (node (lf 16174817457) (lf 981879282807029804) (lf 16174817457) (lf 16174817457)) (node (lf 122060489179290) (lf 1035947767908483148) (lf 122060489179290) (lf 122060489179290)) (node (lf 3195179) (lf 107764488110100) (lf 3195179) (lf 3195179))) (node (node (lf 4228112411) (lf 981870486713761816) (lf 4228112411) (lf 4228112411)) (node (lf 12953559197) (lf 8043645206227906461748) (lf 12953559197) (lf 12953559197)) (node (lf 13208400238163494748198) (lf 891787497707831304) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3490135) (lf 7305766419586253045782) (lf 3490135) (lf 3490135)))) (node (node (node (lf 319495) (lf 9060401176) (lf 7010555471708161441828) (lf 319495)) (node (lf 56628540203047) (lf 1080992560946429976) (lf 56628540203047) (lf 56628540203047)) (node (lf 56630151012419) (lf 8634103147273783115830) (lf 56630151012419) (lf 56630151012419)) (node (lf 132507191877809) (lf 765688905285664780) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 7600842271574581133446) (lf 1026919677798285323) (lf 909831590682116158) (lf 7600842271574581133446)) (node (lf 6936768500368374268044) (lf 1080949679992700956) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 16040845519) (lf 1035933474257289280) (lf 16040845519) (lf 16040845519)) (node (lf 3195149) (lf 855766396733407252) (lf 3195149) (lf 3195149))) (node (node (lf 18143619751945) (lf 9060401228) (lf 18143619751945) (lf 18143619751945)) (node (lf 819754100241744018) (lf 1035922479140896812) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 1827023) (lf 1053962166686400598) (lf 1827023) (lf 1827023)) (node (lf 3473717) (lf 1071967769371164692) (lf 3473717) (lf 3473717))) (node (node (lf 35736342749209) (lf 94566053412888) (lf 35736342749209) (lf 35736342749209)) (node (lf 11732412989545260630046) (lf 1053941275965358132) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 16175128805) (lf 7674521149379438624776) (lf 16175128805) (lf 16175128805)) (node (lf 3391845) (lf 7010483408616565243930) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 548869) (lf 3375473) (lf 8191264180520473935898) (lf 548869)) (node (lf 2886000675) (lf 100063611633688) (lf 2886000675) (lf 2886000675)) (node (lf 106115557171361) (lf 1053941276905127988) (lf 106115557171361) (lf 106115557171361)) (node (lf 1071986469458493610) (lf 828752500516749320) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1155211) (lf 85771235721244) (lf 882806693175001126) (lf 1155211)) (node (lf 1450149) (lf 8412526031313100505116) (lf 1450149) (lf 1450149)) (node (lf 58829174317131) (lf 126450682888250) (lf 58829174317131) (lf 58829174317131)) (node (lf 8121147479) (lf 5903651734897633214476) (lf 8121147479) (lf 8121147479))) (node (node (lf 14027071633) (lf 105557411708939) (lf 14027071633) (lf 14027071633)) (node (lf 16040468655) (lf 8855491083462813499420) (lf 16040468655) (lf 16040468655)) (node (lf 1794259) (lf 131948912148552) (lf 1794259) (lf 1794259)) (node (lf 3293463) (lf 882793492458504212) (lf 3293463) (lf 3293463))) (node (node (lf 981871590655615114) (lf 9060679766) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 105015777091763) (lf 981879284820557868) (lf 105015777091763) (lf 105015777091763)) (node (lf 15369789603) (lf 1080983765390327898) (lf 15369789603) (lf 15369789603)) (node (lf 3522881) (lf 8191075027137100775446) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1597575) (lf 3473785) (lf 828759099197227040) (lf 1597575)) (node (lf 55528894341157) (lf 105561169854488) (lf 55528894341157) (lf 55528894341157)) (node (lf 97322144410151951708749891) (lf 8855301946572114755638) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 61030076833871) (lf 7674638242969750470664) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 702640716170477700) (lf 819749699509993516) (lf 7453277332776530870314) (lf 702640716170477700)) (node (lf 90068884532267569981440010) (lf 85767007715356) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 44535388921869) (lf 1035947767908483130) (lf 44535388921869) (lf 44535388921869)) (node (lf 16577716415) (lf 7674566187574735667212) (lf 16577716415) (lf 16577716415))) (node (node (lf 945853788618670227) (lf 105562445021248) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 11879702701) (lf 819749695013699628) (lf 11879702701) (lf 11879702701)) (node (lf 1794139) (lf 1053968763756265544) (lf 1794139) (lf 1794139)) (node (lf 3178789) (lf 936839987327189012) (lf 3178789) (lf 3178789))) (node (node (lf 103914654638221) (lf 126452897874022) (lf 103914654638221) (lf 103914654638221)) (node (lf 12416639157) (lf 8855256909476329340980) (lf 12416639157) (lf 12416639157)) (node (lf 15906676901) (lf 7305541231908302716936) (lf 15906676901) (lf 15906676901)) (node (lf 3195211) (lf 8191120063133374562326) (lf 3195211) (lf 3195211)))) (node (node (node (lf 2483200005) (lf 85770966892568) (lf 7453376406470775062560) (lf 2483200005)) (node (lf 15369347237) (lf 125351037157400) (lf 15369347237) (lf 15369347237)) (node (lf 11953832472922519257092) (lf 100063611813942) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 16040911055) (lf 7674737322161552801800) (lf 16040911055) (lf 16040911055))) (node (node (lf 1302673) (lf 98965375107124) (lf 7305793455477668479024) (lf 1302673)) (node (lf 1351106279510409228) (lf 85767007830044) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 6375989319) (lf 1053947873035092032) (lf 6375989319) (lf 6375989319)) (node (lf 3449251) (lf 936849886958714892) (lf 3449251) (lf 3449251))) (node (node (lf 84022336846697872777953286) (lf 119856096297032) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1466419) (lf 864785691287486508) (lf 1466419) (lf 1466419)) (node (lf 745501) (lf 1035953265466703948) (lf 745501) (lf 745501)) (node (lf 3391789) (lf 122058139484180) (lf 3391789) (lf 3391789))) (node (node (lf 6375858207) (lf 1080949679992307736) (lf 6375858207) (lf 6375858207)) (node (lf 864795044384964764) (lf 98961147363380) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 16040911047) (lf 1071931485487005704) (lf 16040911047) (lf 16040911047)) (node (lf 3178845) (lf 7453367393773962166294) (lf 3178845) (lf 3178845)))) (node (node (node (lf 1368199) (lf 125353654517784) (lf 936849888569327652) (lf 1368199)) (node (lf 10847144912193109417990) (lf 774704901707366428) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 98531217785703672605851654) (lf 8855473083357955145782) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1085498367919390896) (lf 882782497342128140) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 3288473613) (lf 1053941278180196404) (lf 999906881764573252) (lf 3288473613)) (node (lf 8707709974640019669132) (lf 1035913683047989276) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 62127843434573) (lf 8412697187890150195264) (lf 62127843434573) (lf 62127843434573)) (node (lf 3326221) (lf 936831191234035732) (lf 3326221) (lf 3326221))) (node (node (lf 1261025489527668744) (lf 126452897726540) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 169328347856916) (lf 981879282807177260) (lf 169328347856916) (lf 169328347856916)) (node (lf 1827025) (lf 1053967664244621398) (lf 1827025) (lf 1827025)) (node (lf 3424567) (lf 6272586621870053474326) (lf 3424567) (lf 3424567))) (node (node (lf 10625473221738958618640) (lf 98960878764056) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 12819292335) (lf 1026919677798563892) (lf 12819292335) (lf 12819292335)) (node (lf 16108011748) (lf 7231817306008113594376) (lf 16108011748) (lf 16108011748)) (node (lf 3539301) (lf 6272631660065350516762) (lf 3539301) (lf 3539301))))) (node (node (node (node (lf 548875) (lf 3482023) (lf 6493992592248802672672) (lf 548875)) (node (lf 11476967587) (lf 125351036928024) (lf 11476967587) (lf 11476967587)) (node (lf 869299194305118368) (lf 100061329965110) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 15906726117) (lf 7305658325498614562824) (lf 15906726117) (lf 15906726117))) (node (node (lf 1155085) (lf 1026906483658555403) (lf 999900283486847014) (lf 1155085)) (node (lf 12416589961) (lf 7084369465202851627036) (lf 12416589961) (lf 12416589961)) (node (lf 99740291233317385788735498) (lf 5771984954) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7986667575) (lf 6493947545257412608012) (lf 7986667575) (lf 7986667575))) (node (node (lf 1543675923) (lf 5100748811) (lf 1543675923) (lf 1543675923)) (node (lf 12819226791) (lf 810742494819418156) (lf 12819226791) (lf 12819226791)) (node (lf 14698569875) (lf 126450683002952) (lf 14698569875) (lf 14698569875)) (node (lf 3522841) (lf 999887084514967572) (lf 3522841) (lf 3522841))) (node (node (lf 18143888236565) (lf 1053962168901124186) (lf 18143888236565) (lf 18143888236565)) (node (lf 105015642841255) (lf 8855473077860397006892) (lf 105015642841255) (lf 105015642841255)) (node (lf 15772442787) (lf 1053967665184194660) (lf 15772442787) (lf 15772442787)) (node (lf 3227973) (lf 7305649325995941199894) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1335443) (lf 3219847) (lf 8781442900588476366880) (lf 1335443)) (node (lf 10773348927599370608674) (lf 125351037042712) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 15235326147) (lf 981884780365283382) (lf 15235326147) (lf 15235326147)) (node (lf 13503521126143398363182) (lf 909828288926007304) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 139275) (lf 94567328743468) (lf 7453340383171314171946) (lf 139275)) (node (lf 8633859947400709554314) (lf 1053928081825677340) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5436448837) (lf 1035953265466703930) (lf 5436448837) (lf 5436448837)) (node (lf 16510599358) (lf 7305658327697637818380) (lf 16510599358) (lf 16510599358))) (node (node (lf 29138736029701) (lf 1053947873035026439) (lf 29138736029701) (lf 29138736029701)) (node (lf 132504104607919) (lf 8412535047308448284716) (lf 132504104607919) (lf 132504104607919)) (node (lf 6107521051) (lf 131949449314376) (lf 6107521051) (lf 6107521051)) (node (lf 3309861) (lf 891806189405683732) (lf 3309861) (lf 3309861))) (node (node (lf 103364630364300) (lf 128652189565034) (lf 103364630364300) (lf 103364630364300)) (node (lf 34638576050203) (lf 1026919677798334516) (lf 34638576050203) (lf 34638576050203)) (node (lf 1892455) (lf 693629111150739464) (lf 1892455) (lf 1892455)) (node (lf 3375437) (lf 7674638250666331865110) (lf 3375437) (lf 3375437)))) (node (node (node (lf 11074084997) (lf 98965106622488) (lf 8191264183819008819232) (lf 11074084997)) (node (lf 99517413499013) (lf 1053962166686400536) (lf 99517413499013) (lf 99517413499013)) (node (lf 1630279) (lf 1053942375477067830) (lf 1630279) (lf 1630279)) (node (lf 62129856716849) (lf 8191264170624869285896) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1433739) (lf 98965375221812) (lf 7453376415266868084784) (lf 1433739)) (node (lf 95119232770189) (lf 1035913683047874588) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027448519) (lf 981890277923455040) (lf 14027448519) (lf 14027448519)) (node (lf 3383707) (lf 7453367388276404027404) (lf 3383707) (lf 3383707))) (node (node (lf 819742003734659206) (lf 125353654517832) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 3959873587) (lf 8486367059599694495788) (lf 3959873587) (lf 3959873587)) (node (lf 52232909938767) (lf 1053968763756265548) (lf 52232909938767) (lf 52232909938767)) (node (lf 3178801) (lf 891820483057057812) (lf 3178801) (lf 3178801))) (node (node (lf 14966595743) (lf 94561892663320) (lf 14966595743) (lf 14966595743)) (node (lf 35738356244511) (lf 1035926877187407924) (lf 35738356244511) (lf 35738356244511)) (node (lf 131407143526599) (lf 6124994647185017716744) (lf 131407143526599) (lf 131407143526599)) (node (lf 3211615) (lf 8191246163922941165590) (lf 3211615) (lf 3211615)))) (node (node (node (lf 40133852274697) (lf 9060679704) (lf 7453367401470543560740) (lf 40133852274697)) (node (lf 15503581351) (lf 774704903586414620) (lf 15503581351) (lf 15503581351)) (node (lf 126457193447558) (lf 1080963974181027894) (lf 126457193447558) (lf 126457193447558)) (node (lf 811059) (lf 999876089398591500) (lf 811059) (lf 811059))) (node (node (lf 5435957257) (lf 98965375615028) (lf 936859785516154954) (lf 5435957257)) (node (lf 3288719399) (lf 8412697168098940895260) (lf 3288719399) (lf 3288719399)) (node (lf 62127843385361) (lf 981890279936835648) (lf 62127843385361) (lf 62127843385361)) (node (lf 3260687) (lf 765696601867108372) (lf 3260687) (lf 3260687))) (node (node (lf 32437673615379) (lf 131950455947340) (lf 32437673615379) (lf 32437673615379)) (node (lf 846777897163571364) (lf 1080958476085723180) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 14899871904) (lf 126451891093590) (lf 14899871904) (lf 14899871904)) (node (lf 3440955) (lf 7453178242589612261398) (lf 3440955) (lf 3440955))) (node (node (lf 10805829789) (lf 1026919677798285336) (lf 10805829789) (lf 10805829789)) (node (lf 35738356162593) (lf 8412697181293080428596) (lf 35738356162593) (lf 35738356162593)) (node (lf 1630363545429098538) (lf 6051252706886319079432) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3539303) (lf 828753601236353050) (lf 3539303) (lf 3539303))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424627) (lf 7231871362397781671968) (lf 77978150488493595035746308)) (node (lf 12013887651) (lf 8053538840) (lf 12013887651) (lf 12013887651)) (node (lf 1597507) (lf 1080963973643714614) (lf 1597507) (lf 1597507)) (node (lf 15906676909) (lf 7305676339897124077576) (lf 15906676909) (lf 15906676909))) (node (node (lf 81000833945388945089052676) (lf 1053928081825431563) (lf 7305793449980110340134) (lf 81000833945388945089052676)) (node (lf 828759099600830600) (lf 8043600157037493141532) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 129207314768067) (lf 128649974612026) (lf 129207314768067) (lf 129207314768067)) (node (lf 25233924214) (lf 7453178237092054122508) (lf 25233924214) (lf 25233924214))) (node (node (lf 1812127763) (lf 125351036928011) (lf 1812127763) (lf 1812127763)) (node (lf 62125695688749) (lf 810742496698466348) (lf 62125695688749) (lf 62125695688749)) (node (lf 47834326425623) (lf 1026940568519524424) (lf 47834326425623) (lf 47834326425623)) (node (lf 3277083) (lf 891802890870751252) (lf 3277083) (lf 3277083))) (node (node (lf 1946378253) (lf 1035953265466703883) (lf 1946378253) (lf 1946378253)) (node (lf 135801968320663) (lf 7084369478396991160372) (lf 135801968320663) (lf 135801968320663)) (node (lf 195719848542244) (lf 5534653800828964536328) (lf 195719848542244) (lf 195719848542244)) (node (lf 3227975) (lf 828753600967917590) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1089541) (lf 100064618266635) (lf 909828290536620064) (lf 1089541)) (node (lf 11611185315) (lf 8053653528) (lf 11611185315) (lf 11611185315)) (node (lf 14161633475) (lf 1080963973643829302) (lf 14161633475) (lf 14161633475)) (node (lf 132507192090831) (lf 7305766411889671651336) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 253963) (lf 1053936877918584843) (lf 8781559999676346351658) (lf 253963)) (node (lf 1417261) (lf 864776895462899740) (lf 1417261) (lf 1417261)) (node (lf 1695823) (lf 1053968763756265530) (lf 1695823) (lf 1695823)) (node (lf 3187075) (lf 7453250294686092181516) (lf 3187075) (lf 3187075))) (node (node (lf 10182836931262867980292) (lf 105562445381696) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 106114751766673) (lf 819749698234925100) (lf 106114751766673) (lf 106114751766673)) (node (lf 122610245066907) (lf 128649974693964) (lf 122610245066907) (lf 122610245066907)) (node (lf 3260711) (lf 882802288551657492) (lf 3260711) (lf 3260711))) (node (node (lf 2214846487) (lf 85765799510040) (lf 2214846487) (lf 2214846487)) (node (lf 1414162721943142426) (lf 98964100038708) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 61029808136231) (lf 792708304429285384) (lf 61029808136231) (lf 61029808136231)) (node (lf 3244369) (lf 909828289865531414) (lf 3244369) (lf 3244369)))) (node (node (node (lf 13221798021) (lf 9328607256) (lf 7453232293481722200100) (lf 13221798021)) (node (lf 8412526040113556504708) (lf 1080989262411497496) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 47834058006599) (lf 8634058111277509328950) (lf 47834058006599) (lf 47834058006599)) (node (lf 16175194349) (lf 693631310173995020) (lf 16175194349) (lf 16175194349))) (node (node (lf 1695879) (lf 98961818288135) (lf 8191264192615101841456) (lf 1695879)) (node (lf 103915728511117) (lf 85767678951452) (lf 103915728511117) (lf 103915728511117)) (node (lf 14966972619) (lf 1080969471202000960) (lf 14966972619) (lf 14966972619)) (node (lf 3260681) (lf 720658405899026452) (lf 3260681) (lf 3260681))) (node (node (lf 819742003734659206) (lf 131950455947336) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12148170915) (lf 94563100852268) (lf 12148170915) (lf 12148170915)) (node (lf 12913148743045081579550) (lf 128650914381900) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3309873) (lf 909835981346619412) (lf 3309873) (lf 3309873))) (node (node (lf 12819095703) (lf 1026915279751708696) (lf 12819095703) (lf 12819095703)) (node (lf 34638576148511) (lf 98961818484788) (lf 34638576148511) (lf 34638576148511)) (node (lf 135805726941351) (lf 7010438362724686807048) (lf 135805726941351) (lf 135805726941351)) (node (lf 3342687) (lf 6125039693076896153626) (lf 3342687) (lf 3342687)))) (node (node (node (lf 9740205143286557491204) (lf 810733698323546123) (lf 8191291207615796346916) (lf 9740205143286557491204)) (node (lf 1368229) (lf 774704905868115996) (lf 1368229) (lf 1368229)) (node (lf 40136939708425) (lf 981890277923356730) (lf 40136939708425) (lf 40136939708425)) (node (lf 2023635) (lf 6051207673089068548108) (lf 2023635) (lf 2023635))) (node (node (lf 9731940489) (lf 100064618528822) (lf 1071978769453793374) (lf 9731940489)) (node (lf 4228243499) (lf 981870488727535644) (lf 4228243499) (lf 4228243499)) (node (lf 12396716465226540187664) (lf 8634112159970596012096) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 3195157) (lf 891797393312530452) (lf 3195157) (lf 3195157))) (node (node (lf 85232590957989897477251082) (lf 8053686283) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 103366442524836) (lf 1035922479141011500) (lf 103366442524836) (lf 103366442524836)) (node (lf 6778806339) (lf 8486529214475047567450) (lf 6778806339) (lf 6778806339)) (node (lf 3244351) (lf 6272613643467817746454) (lf 3244351) (lf 3244351))) (node (node (lf 12953329821) (lf 98964099989528) (lf 12953329821) (lf 12953329821)) (node (lf 175926222913568) (lf 981883682867068980) (lf 175926222913568) (lf 175926222913568)) (node (lf 131407546245291) (lf 7231844327605877866504) (lf 131407546245291) (lf 131407546245291)) (node (lf 3457387) (lf 7453250302382673575962) (lf 3457387) (lf 3457387)))))) (node (node (node (node (node (lf 90117) (lf 3285391) (lf 7453340374375221149722) (lf 90117)) (node (lf 2885984291) (lf 1035927976698888216) (lf 2885984291) (lf 2885984291)) (node (lf 106115691389089) (lf 8855473082258443518004) (lf 106115691389089) (lf 106115691389089)) (node (lf 129207851638955) (lf 8781370829800298774536) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 221195) (lf 85770967253020) (lf 7305703377987562766374) (lf 221195)) (node (lf 1368201) (lf 810733699934355484) (lf 1368201) (lf 1368201)) (node (lf 1477224663142154248) (lf 5771952186) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 135255098540210) (lf 7305586270103599759372) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 11879456905) (lf 1053942377691824182) (lf 7674737351848366751806) (lf 11879456905)) (node (lf 11879702699) (lf 8634112140179386712092) (lf 11879702699) (lf 11879702699)) (node (lf 6107619411) (lf 119852807848008) (lf 6107619411) (lf 6107619411)) (node (lf 3211543) (lf 792721498568917012) (lf 3211543) (lf 3211543))) (node (node (lf 120407194820755) (lf 126452897726550) (lf 120407194820755) (lf 120407194820755)) (node (lf 11437512784544503578662) (lf 8486484153190006341676) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 106993846205060452603936802) (lf 1035947769116541018) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 3408193) (lf 7305631311597431685142) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1597573) (lf 3408249) (lf 828755800662294560) (lf 1597573)) (node (lf 55528357404707) (lf 1035933474257109016) (lf 55528357404707) (lf 55528357404707)) (node (lf 5033746499) (lf 8412580088802280210486) (lf 5033746499) (lf 5033746499)) (node (lf 62129856929839) (lf 7231916385199915925512) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 95118293082253) (lf 810742500255236140) (lf 8191264187117543702566) (lf 95118293082253)) (node (lf 90067113590792198824411146) (lf 819740902141902876) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8634058124478159274122) (lf 128649974693946) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1933500) (lf 7010483400919983849484) (lf 1933500) (lf 1933500))) (node (node (lf 14161207443) (lf 105562176553024) (lf 14161207443) (lf 14161207443)) (node (lf 11215908654132681342992) (lf 810742498980167724) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 12618104422856248672278) (lf 1053967664244621384) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3244321) (lf 882796790993436692) (lf 3244321) (lf 3244321))) (node (node (lf 88521223397517) (lf 1053968763756265483) (lf 88521223397517) (lf 88521223397517)) (node (lf 9076653869361651826838) (lf 8412535051706494795828) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 130307497681093) (lf 6493884492663606050824) (lf 130307497681093) (lf 130307497681093)) (node (lf 3457353) (lf 6494019608349008805910) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1409392645) (lf 125353386082315) (lf 7674728328156437577760) (lf 1409392645)) (node (lf 125906229436579) (lf 131948912148504) (lf 125906229436579) (lf 125906229436579)) (node (lf 55530236715075) (lf 1035927976699068470) (lf 55530236715075) (lf 55530236715075)) (node (lf 16040943847) (lf 7674728314962298044424) (lf 16040943847) (lf 16040943847))) (node (node (lf 81605370723245044590002182) (lf 819754091852234763) (lf 1071957878195994672) (lf 81605370723245044590002182)) (node (lf 1351106279510458404) (lf 8633941003393546321948) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 5302214727) (lf 981890277923422272) (lf 5302214727) (lf 5302214727)) (node (lf 3318163) (lf 882806691430170636) (lf 3318163) (lf 3318163))) (node (node (lf 47830836387863) (lf 5771952139) (lf 47830836387863) (lf 47830836387863)) (node (lf 16174686353) (lf 1053936877918699564) (lf 16174686353) (lf 16174686353)) (node (lf 120410617757850) (lf 1053962166686400588) (lf 120410617757850) (lf 120410617757850)) (node (lf 3244331) (lf 108863999754260) (lf 3244331) (lf 3244331))) (node (node (lf 6375596059) (lf 1026906483658555416) (lf 6375596059) (lf 6375596059)) (node (lf 12685058221) (lf 8412580087702768582708) (lf 12685058221) (lf 12685058221)) (node (lf 16040911075) (lf 909801896485748744) (lf 16040911075) (lf 16040911075)) (node (lf 3391835) (lf 7453340372176197894166) (lf 3391835) (lf 3391835)))) (node (node (node (lf 581639) (lf 119855827861528) (lf 7453277329477995986980) (lf 581639)) (node (lf 10846928735012479320070) (lf 131949449314328) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 56630687883331) (lf 8855464076158700388406) (lf 56630687883331) (lf 56630687883331)) (node (lf 16175177937) (lf 792710503452540940) (lf 16175177937) (lf 16175177937))) (node (node (lf 1187857) (lf 1026919680415924276) (lf 891820490707484740) (lf 1187857)) (node (lf 8707709976289488486564) (lf 85769960652828) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8781650092566125297862) (lf 1053947873035206720) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 3244301) (lf 882787994900283412) (lf 3244301) (lf 3244301))) (node (node (lf 1261025489527685140) (lf 9328836684) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 1482805) (lf 1053936877918814252) (lf 1482805) (lf 1482805)) (node (lf 1826975) (lf 1080983764853276758) (lf 1826975) (lf 1826975)) (node (lf 3522869) (lf 999913472794427412) (lf 3522869) (lf 3522869))) (node (node (lf 35736342732825) (lf 819754091852234776) (lf 35736342732825) (lf 35736342732825)) (node (lf 12953575607) (lf 1080962874132234292) (lf 12953575607) (lf 12953575607)) (node (lf 1892581) (lf 8191029983444245594120) (lf 1892581) (lf 1892581)) (node (lf 3424613) (lf 7305631313796454940698) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 548871) (lf 3408241) (lf 8781559990880253329434) (lf 548871)) (node (lf 3422871587) (lf 4832313368) (lf 3422871587) (lf 3422871587)) (node (lf 106115557105825) (lf 1080962874669400116) (lf 106115557105825) (lf 106115557105825)) (node (lf 1062978719843958954) (lf 7453223270889304653832) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 1269899) (lf 85770967367708) (lf 891813892429758502) (lf 1269899)) (node (lf 12416491657) (lf 8486313007608072929308) (lf 12416491657) (lf 12416491657)) (node (lf 58829979623499) (lf 128649974579258) (lf 58829979623499) (lf 58829979623499)) (node (lf 8121147447) (lf 6051225687487578062860) (lf 8121147447) (lf 8121147447))) (node (node (lf 14027202705) (lf 9060286522) (lf 14027202705) (lf 14027202705)) (node (lf 11745452199) (lf 1053928082765594652) (lf 11745452199) (lf 11745452199)) (node (lf 1728707) (lf 8053686344) (lf 1728707) (lf 1728707)) (node (lf 3326231) (lf 891800691847462932) (lf 3326231) (lf 3326231))) (node (node (lf 981870491076804746) (lf 1026940571136852058) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 105015777091751) (lf 8486529189186280128556) (lf 105015777091751) (lf 105015777091751)) (node (lf 15772475619) (lf 8855473108646722584676) (lf 15772475619) (lf 15772475619)) (node (lf 3547567) (lf 8781370837496880168982) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1204363) (lf 3506553) (lf 7231916398394055458848) (lf 1204363)) (node (lf 55528357404677) (lf 5100863512) (lf 55528357404677) (lf 55528357404677)) (node (lf 13356277955) (lf 864791192066850870) (lf 13356277955) (lf 13356277955)) (node (lf 61030076833839) (lf 855785093397463048) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 774698310208405636) (lf 94561892663307) (lf 891813892698193962) (lf 774698310208405636)) (node (lf 129204361732267) (lf 981870486714007580) (lf 129204361732267) (lf 129204361732267)) (node (lf 5167996997) (lf 1053962166686400570) (lf 5167996997) (lf 5167996997)) (node (lf 16040845503) (lf 7010501415318493364236) (lf 16040845503) (lf 16040845503))) (node (node (lf 29138736029715) (lf 981890277923356679) (lf 29138736029715) (lf 29138736029715)) (node (lf 106114751783085) (lf 819749695282135084) (lf 106114751783085) (lf 106114751783085)) (node (lf 6376087635) (lf 126451891093576) (lf 6376087635) (lf 6376087635)) (node (lf 3195173) (lf 792726996127137812) (lf 3195173) (lf 3195173))) (node (node (lf 87971467575436) (lf 126451891093515) (lf 87971467575436) (lf 87971467575436)) (node (lf 12953526455) (lf 98960878813236) (lf 12953526455) (lf 12953526455)) (node (lf 15369543845) (lf 7453115184498247565320) (lf 15369543845) (lf 15369543845)) (node (lf 3244363) (lf 828759098526138390) (lf 3244363) (lf 3244363)))) (node (node (node (lf 4630683653) (lf 85771235328024) (lf 7674737335355692335136) (lf 4630683653)) (node (lf 12148056197) (lf 128649974693912) (lf 12148056197) (lf 12148056197)) (node (lf 15369543875) (lf 981884780365398070) (lf 15369543875) (lf 15369543875)) (node (lf 16040911023) (lf 8191246156226359771144) (lf 16040911023) (lf 16040911023))) (node (node (lf 1433745) (lf 864790088797028363) (lf 7453367408067613327408) (lf 1433745)) (node (lf 97318390292645) (lf 85767678918684) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449731143) (lf 1080969471201968192) (lf 7449731143) (lf 7449731143)) (node (lf 3482023) (lf 1071957875780075532) (lf 3482023) (lf 3482023))) (node (node (lf 84023517438318590189256710) (lf 125351037042695) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3691421747) (lf 864785691555921964) (lf 3691421747) (lf 3691421747)) (node (lf 630813) (lf 1053967664244621388) (lf 630813) (lf 630813)) (node (lf 3440941) (lf 891817184522125332) (lf 3440941) (lf 3440941))) (node (node (lf 10805829787) (lf 85769960259608) (lf 10805829787) (lf 10805829787)) (node (lf 1564735) (lf 98961818452020) (lf 1564735) (lf 1564735)) (node (lf 16040911015) (lf 5682272789415183171592) (lf 16040911015) (lf 16040911015)) (node (lf 3195229) (lf 7674728322658879438870) (lf 3195229) (lf 3195229)))) (node (node (node (lf 1630343) (lf 126452897726488) (lf 1071957877390688292) (lf 1630343)) (node (lf 88859811120685952352403462) (lf 7084324429206577840156) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 98531217821735768159698950) (lf 1035927977907241014) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 974947) (lf 891789696731086860) (lf 974947) (lf 974947))) (node (node (lf 5435957261) (lf 1080962874132037643) (lf 909835988728627270) (lf 5435957261)) (node (lf 8707709976289488437388) (lf 1053928081825906716) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 62127843434569) (lf 8486484164185122619456) (lf 62127843434569) (lf 62127843434569)) (node (lf 3162383) (lf 999881586956746772) (lf 3162383) (lf 3162383))) (node (node (lf 1269787) (lf 126450682920971) (lf 1269787) (lf 1269787)) (node (lf 169328347742228) (lf 1026915279751970860) (lf 169328347742228) (lf 169328347742228)) (node (lf 1826977) (lf 1080989262411497558) (lf 1826977) (lf 1826977)) (node (lf 3522871) (lf 828747003898052630) (lf 3522871) (lf 3522871))) (node (node (lf 10625612834976808796176) (lf 98961147199512) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 12819292319) (lf 1035926877187522612) (lf 12819292319) (lf 12819292319)) (node (lf 1925227) (lf 7305604282303086018568) (lf 1925227) (lf 1925227)) (node (lf 3359079) (lf 6493992588950267789338) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 286739) (lf 3539313) (lf 7453223284083444187168) (lf 286739)) (node (lf 12013838499) (lf 126450682773528) (lf 12013838499) (lf 12013838499)) (node (lf 869299194305052832) (lf 1026920777309962294) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 15906726061) (lf 7453232278088559411208) (lf 15906726061) (lf 15906726061))) (node (node (lf 42333143965709) (lf 1026906486276390940) (lf 1071957877524906022) (lf 42333143965709)) (node (lf 1515697) (lf 819740898920677404) (lf 1515697) (lf 1515697)) (node (lf 120410416439491) (lf 119852807847994) (lf 120410416439491) (lf 120410416439491)) (node (lf 2023655) (lf 828747003226963980) (lf 2023655) (lf 2023655))) (node (node (lf 1812111379) (lf 9328754746) (lf 1812111379) (lf 1812111379)) (node (lf 16040452263) (lf 7084360466799689891884) (lf 16040452263) (lf 16040452263)) (node (lf 1728709) (lf 128649974693960) (lf 1728709) (lf 1728709)) (node (lf 3162395) (lf 765702099425329172) (lf 3162395) (lf 3162395))) (node (node (lf 18143888236557) (lf 119854821228551) (lf 18143888236557) (lf 18143888236557)) (node (lf 105015642841239) (lf 1035922480349102124) (lf 105015642841239) (lf 105015642841239)) (node (lf 8634112179769926238370) (lf 1053968764695822438) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3342661) (lf 7453223278585886048278) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1597587) (lf 3416479) (lf 855785095008075808) (lf 1597587)) (node (lf 10773348923200854310916) (lf 126450682888216) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 13624729795) (lf 1026920777310076982) (lf 13624729795) (lf 13624729795)) (node (lf 13503516619794991923246) (lf 936849886690279432) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 253969) (lf 94567060389932) (lf 7453376411968333201450) (lf 253969)) (node (lf 1053937981860438154) (lf 1080949679992553500) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 44535388872717) (lf 1053967664244621370) (lf 44535388872717) (lf 44535388872717)) (node (lf 15973728446) (lf 7453232280287582666764) (lf 15973728446) (lf 15973728446))) (node (node (lf 83417800140907063963435012) (lf 1053947873035026443) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12953460909) (lf 8486322023603420708908) (lf 12953460909) (lf 12953460909)) (node (lf 52232909840411) (lf 119852807929932) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162407) (lf 909820588183601172) (lf 3162407) (lf 3162407))) (node (node (lf 103364831715468) (lf 131950724448368) (lf 103364831715468) (lf 103364831715468)) (node (lf 1414164371814629418) (lf 1035926877187293236) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 61029808365639) (lf 720650709317615624) (lf 61029808365639) (lf 61029808365639)) (node (lf 3391821) (lf 855785094336987158) (lf 3391821) (lf 3391821)))) (node (node (node (lf 13221568645) (lf 98965375057944) (lf 8781559994178788212768) (lf 13221568645)) (node (lf 125906229502117) (lf 119854821228568) (lf 125906229502117) (lf 125906229502117)) (node (lf 43435608825923) (lf 1080963973643943990) (lf 43435608825923) (lf 43435608825923)) (node (lf 202317723713616) (lf 8781559980984648679432) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 1695883) (lf 98961147199495) (lf 7674737344151785357360) (lf 1695883)) (node (lf 103915460059277) (lf 1053928081825792028) (lf 103915460059277) (lf 103915460059277)) (node (lf 14966989007) (lf 1026926274868248640) (lf 14966989007) (lf 14966989007)) (node (lf 3178761) (lf 7453376395475658784780) (lf 3178761) (lf 3178761))) (node (node (lf 86871553228934) (lf 126452897726536) (lf 86871553228934) (lf 86871553228934)) (node (lf 3959840803) (lf 8633941012189639344172) (lf 3959840803) (lf 3959840803)) (node (lf 12913148743045081579550) (lf 1080990361923141708) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3211569) (lf 909834881834975252) (lf 3211569) (lf 3211569))) (node (node (lf 10671579287) (lf 94562832187416) (lf 10671579287) (lf 10671579287)) (node (lf 35738356211759) (lf 1053941275965325364) (lf 35738356211759) (lf 35738356211759)) (node (lf 131407143526567) (lf 6272568599774962565128) (lf 131407143526567) (lf 131407143526567)) (node (lf 3244383) (lf 7674755344256643710998) (lf 3244383) (lf 3244383)))) (node (node (node (lf 9739988966106397196292) (lf 9329115160) (lf 7453376408669798318116) (lf 9739988966106397196292)) (node (lf 15503646887) (lf 8043555121041219354652) (lf 15503646887) (lf 15503646887)) (node (lf 126457663250566) (lf 105557948629050) (lf 126457663250566) (lf 126457663250566)) (node (lf 679987) (lf 1071933684510261260) (lf 679987) (lf 679987))) (node (node (lf 3288604689) (lf 100064886734902) (lf 999910180299456586) (lf 3288604689)) (node (lf 4228259887) (lf 8486484144393913319452) (lf 4228259887) (lf 4228259887)) (node (lf 12396576851988690042896) (lf 8486529200181396406336) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 3293455) (lf 792718200033984532) (lf 3293455) (lf 3293455))) (node (node (lf 50031738740763) (lf 131950724382796) (lf 50031738740763) (lf 50031738740763)) (node (lf 103366442524850) (lf 94566053675052) (lf 103366442524850) (lf 103366442524850)) (node (lf 1859683) (lf 1080992560946430038) (lf 1859683) (lf 1859683)) (node (lf 3473723) (lf 8781343815899115896854) (lf 3473723) (lf 3473723))) (node (node (lf 12953329823) (lf 1035926877187244056) (lf 12953329823) (lf 12953329823)) (node (lf 175926223028272) (lf 8486484157588052852788) (lf 175926223028272) (lf 175926223028272)) (node (lf 1630363545428901930) (lf 6125039683181291503624) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3359083) (lf 7453232287984164061210) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 1106053) (lf 3506547) (lf 7305658338692754096160) (lf 1106053)) (node (lf 15235113123) (lf 105557948629016) (lf 15235113123) (lf 15235113123)) (node (lf 4765294659) (lf 864791188845625398) (lf 4765294659) (lf 4765294659)) (node (lf 1080994218402152620) (lf 7453250292487068925960) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 81000834017446539126980612) (lf 1053928084040663068) (lf 7674728331454972461094) (lf 81000834017446539126980612)) (node (lf 1400875) (lf 8412535038512355262492) (lf 1400875) (lf 1400875)) (node (lf 981897982089117834) (lf 131948912148538) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 25233924214) (lf 6051252709085342334988) (lf 25233924214) (lf 25233924214))) (node (node (lf 3422740499) (lf 126450682773515) (lf 3422740499) (lf 3422740499)) (node (lf 62126769446959) (lf 8043591158634331406380) (lf 62126769446959) (lf 62126769446959)) (node (lf 52232641372183) (lf 1035947767908483144) (lf 52232641372183) (lf 52232641372183)) (node (lf 3293467) (lf 909817289648668692) (lf 3293467) (lf 3293467))) (node (node (lf 18143888187405) (lf 1053967664244621323) (lf 18143888187405) (lf 18143888187405)) (node (lf 7010591510958326464662) (lf 819754093060210740) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1603336999258325028) (lf 5682227753418909384712) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3260743) (lf 7305658333195195957270) (lf 3260743) (lf 3260743)))) (node (node (node (lf 872488965) (lf 9060286475) (lf 936849888300892192) (lf 872488965)) (node (lf 12148056227) (lf 119852807847960) (lf 12148056227) (lf 12148056227)) (node (lf 15235375299) (lf 100063611781174) (lf 15235375299) (lf 15235375299)) (node (lf 132507192090799) (lf 7453340364479616499720) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 385031) (lf 1080958476085461003) (lf 882806693846089776) (lf 385031)) (node (lf 26941055131685) (lf 864776896133988380) (lf 26941055131685) (lf 26941055131685)) (node (lf 5436465227) (lf 126451891093562) (lf 5436465227) (lf 5436465227)) (node (lf 3195139) (lf 828759097855049740) (lf 3195139) (lf 3195139))) (node (node (lf 1237015) (lf 9060319304) (lf 1237015) (lf 1237015)) (node (lf 132504104607917) (lf 94562832302124) (lf 132504104607917) (lf 132504104607917)) (node (lf 122610245001371) (lf 131948912230476) (lf 122610245001371) (lf 122610245001371)) (node (lf 3309863) (lf 891809487940616212) (lf 3309863) (lf 3309863))) (node (node (lf 4228128799) (lf 864776894657298456) (lf 4228128799) (lf 4228128799)) (node (lf 11584834533905444192282) (lf 864790089333997620) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 65427854647335) (lf 101164196724744) (lf 65427854647335) (lf 65427854647335)) (node (lf 3342673) (lf 936849887629803542) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1105927) (lf 105562176487448) (lf 828755800930730020) (lf 1105927)) (node (lf 1368103) (lf 1053968763756265496) (lf 1368103) (lf 1368103)) (node (lf 56630151028807) (lf 8855419040162426601526) (lf 56630151028807) (lf 56630151028807)) (node (lf 132507192107185) (lf 720652908340871180) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1433759) (lf 98965106901044) (lf 8781560002974881234992) (lf 1433759)) (node (lf 130304007577741) (lf 1026906483658948636) (lf 130304007577741) (lf 130304007577741)) (node (lf 16040714443) (lf 105561169952832) (lf 16040714443) (lf 16040714443)) (node (lf 3293449) (lf 765694402843820052) (lf 3293449) (lf 3293449))) (node (node (lf 18143619768341) (lf 131950724382792) (lf 18143619768341) (lf 18143619768341)) (node (lf 12148170899) (lf 94563771940908) (lf 12148170899) (lf 12148170899)) (node (lf 14967070927) (lf 131949449314380) (lf 14967070927) (lf 14967070927)) (node (lf 3375413) (lf 936857579513495572) (lf 3375413) (lf 3375413))) (node (node (lf 14966579351) (lf 1035922479140667416) (lf 14966579351) (lf 14966579351)) (node (lf 96111964126363120197550110) (lf 981883680853688372) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 131407143297191) (lf 7231799291609604079624) (lf 131407143297191) (lf 131407143297191)) (node (lf 3514795) (lf 6272613645666841002010) (lf 3514795) (lf 3514795)))) (node (node (node (lf 9740205143287027277830) (lf 810733704162213916) (lf 828755801064947750) (lf 9740205143287027277830)) (node (lf 12416589991) (lf 6715425576528734748700) (lf 12416589991) (lf 12416589991)) (node (lf 44535120453641) (lf 1035933474257109050) (lf 44535120453641) (lf 44535120453641)) (node (lf 2023603) (lf 6272568601973985820684) (lf 2023603) (lf 2023603))) (node (node (lf 10805715085) (lf 1026920777309929483) (lf 7305793463174249873470) (lf 10805715085)) (node (lf 7449468971) (lf 8486529180390187106332) (lf 7449468971) (lf 7449468971)) (node (lf 16174948559) (lf 1035933475465379904) (lf 16174948559) (lf 16174948559)) (node (lf 3227925) (lf 909811792090447892) (lf 3227925) (lf 3227925))) (node (node (lf 85232590957989897410068490) (lf 9329115212) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1499191) (lf 1053936877918928940) (lf 1499191) (lf 1499191)) (node (lf 6778806307) (lf 8634103167064992415834) (lf 6778806307) (lf 6778806307)) (node (lf 3277119) (lf 6493974572352735019030) (lf 3277119) (lf 3277119))) (node (node (lf 12953329809) (lf 100059450884120) (lf 12953329809) (lf 12953329809)) (node (lf 106115691421881) (lf 8486529193584326639668) (lf 106115691421881) (lf 106115691421881)) (node (lf 130307900137643) (lf 7305631303900850290696) (lf 130307900137643) (lf 130307900137643)) (node (lf 3539307) (lf 8781415875692177211418) (lf 3539307) (lf 3539307)))))) (node (node (node (node (node (lf 155653) (lf 3309935) (lf 7674737332057157451802) (lf 155653)) (node (lf 3422855203) (lf 1053942375476805656) (lf 3422855203) (lf 3422855203)) (node (lf 106115691323553) (lf 1035926878395613236) (lf 106115691323553) (lf 106115691323553)) (node (lf 1071986469458690250) (lf 6272631650169745866760) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 352267) (lf 85766739034123) (lf 7453277330577507614758) (lf 352267)) (node (lf 12416589989) (lf 810733700605444124) (lf 12416589989) (lf 12416589989)) (node (lf 1477224663142137864) (lf 119852807815226) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 2023543) (lf 7453160222693544607756) (lf 2023543) (lf 2023543))) (node (node (lf 14026940553) (lf 1080963973643681803) (lf 7674755366246876266558) (lf 14026940553)) (node (lf 11879702695) (lf 8855473069064303984668) (lf 11879702695) (lf 11879702695)) (node (lf 5839151171) (lf 125351037075528) (lf 5839151171) (lf 5839151171)) (node (lf 3227927) (lf 101165807435796) (lf 3227927) (lf 3227927))) (node (node (lf 711654513434574986) (lf 126450683002891) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 11437512784544503578646) (lf 8634058105779951190060) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15504023779) (lf 8855491117547673960538) (lf 15504023779) (lf 15504023779)) (node (lf 3440961) (lf 7453205264187376533526) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1204359) (lf 3424633) (lf 7453250305681208459296) (lf 1204359)) (node (lf 55528894275619) (lf 1053947873035026456) (lf 55528894275619) (lf 55528894275619)) (node (lf 5570617411) (lf 8486367065097252634678) (lf 5570617411) (lf 5570617411)) (node (lf 62129856897103) (lf 7305703361494888349704) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 95118293049477) (lf 819749693805658119) (lf 8191291208715307974694) (lf 95118293049477)) (node (lf 90068884478223274941366282) (lf 864776894657544220) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535388921925) (lf 131948912230458) (lf 44535388921925) (lf 44535388921925)) (node (lf 16577847519) (lf 7305631306099873546252) (lf 16577847519) (lf 16577847519))) (node (node (lf 12013756563) (lf 105557948629003) (lf 12013756563) (lf 12013756563)) (node (lf 11216124826914795126800) (lf 819749694074175532) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 12618104419007622332438) (lf 1080989262411497544) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3277089) (lf 891803990382395412) (lf 3277089) (lf 3277089))) (node (node (lf 103914654638235) (lf 1080990363466727526) (lf 103914654638235) (lf 103914654638235)) (node (lf 9076653868811560468630) (lf 8486322028001467220020) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 125909316706469) (lf 828739306377019400) (lf 125909316706469) (lf 125909316706469)) (node (lf 3490121) (lf 7305676347593705472022) (lf 3490121) (lf 3490121)))) (node (node (node (lf 2483134469) (lf 126452897726475) (lf 8191237162221244547104) (lf 2483134469)) (node (lf 12148121765) (lf 8053686296) (lf 12148121765) (lf 12148121765)) (node (lf 55530505183301) (lf 1053942375476985910) (lf 55530505183301) (lf 55530505183301)) (node (lf 16040943823) (lf 8191237149027105013768) (lf 16040943823) (lf 16040943823))) (node (node (lf 1187979) (lf 819754097556504628) (lf 7305766433879904206896) (lf 1187979)) (node (lf 1351106279510458380) (lf 8855301932278463594524) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 6375989323) (lf 1026926274868215872) (lf 6375989323) (lf 6375989323)) (node (lf 3326211) (lf 891813890684928012) (lf 3326211) (lf 3326211))) (node (node (lf 47832447000599) (lf 9328836680) (lf 47832447000599) (lf 47832447000599)) (node (lf 132504104607889) (lf 1080958476085575724) (lf 132504104607889) (lf 132504104607889)) (node (lf 999919527894007962) (lf 1080983764853276748) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3260715) (lf 111063023042580) (lf 3260715) (lf 3260715))) (node (node (lf 4228112407) (lf 1035913683047514136) (lf 4228112407) (lf 4228112407)) (node (lf 12685058205) (lf 8486367063997741006900) (lf 12685058205) (lf 12685058205)) (node (lf 15504007367) (lf 936823494652624904) (lf 15504007367) (lf 15504007367)) (node (lf 3473755) (lf 8191210135125922136086) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1122439) (lf 119856096296984) (lf 891813892295540772) (lf 1122439)) (node (lf 10847144907794593103878) (lf 6641602571436743295004) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 56630687948871) (lf 1026920778652483638) (lf 56630687948871) (lf 56630687948871)) (node (lf 132507057660081) (lf 101164465160204) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1140957193) (lf 1035926877187244043) (lf 909834889216999492) (lf 1140957193)) (node (lf 8707655931444491223180) (lf 981870486714236956) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1712209) (lf 1080969471202082880) (lf 1712209) (lf 1712209)) (node (lf 3260685) (lf 891795194289242132) (lf 3260685) (lf 3260685))) (node (node (lf 1261021641035644936) (lf 119856096297036) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 29140480991253) (lf 94566053642284) (lf 29140480991253) (lf 29140480991253)) (node (lf 14967070927) (lf 119854821228630) (lf 14967070927) (lf 14967070927)) (node (lf 3359031) (lf 1071971067906097172) (lf 3359031) (lf 3359031))) (node (node (lf 35736342700049) (lf 98959939239960) (lf 35736342700049) (lf 35736342700049)) (node (lf 12953575599) (lf 98964100186164) (lf 12953575599) (lf 12953575599)) (node (lf 1974503) (lf 5903651732698609958920) (lf 1974503) (lf 1974503)) (node (lf 3457381) (lf 7453205266386399789082) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 155659) (lf 3441009) (lf 6125057710773940551712) (lf 155659)) (node (lf 6644097059) (lf 5100748824) (lf 6644097059) (lf 6644097059)) (node (lf 106115288670369) (lf 100060390441014) (lf 106115288670369) (lf 106115288670369)) (node (lf 1071985919098699946) (lf 828753600028393480) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1400971) (lf 85771235803164) (lf 909828290939273254) (lf 1400971)) (node (lf 1515685) (lf 8855247889082935050268) (lf 1515685) (lf 1515685)) (node (lf 99739700883462732043010058) (lf 131948912115770) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7986798679) (lf 6125012663782550487052) (lf 7986798679) (lf 7986798679))) (node (node (lf 7674638256168252833928) (lf 4832313355) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12819226795) (lf 1080949680529866780) (lf 12819226795) (lf 12819226795)) (node (lf 1728659) (lf 119852807929928) (lf 1728659) (lf 1728659)) (node (lf 3408153) (lf 909815090625380372) (lf 3408153) (lf 3408153))) (node (node (lf 981871590588432522) (lf 1035947767908483083) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 105015777091735) (lf 1026915281094344748) (lf 105015777091735) (lf 105015777091735)) (node (lf 15504007331) (lf 1035953266674679908) (lf 15504007331) (lf 15504007331)) (node (lf 3391811) (lf 6272631657866327261206) (lf 3391811) (lf 3391811)))) (node (node (node (lf 1335435) (lf 3539321) (lf 7305703374689027883040) (lf 1335435)) (node (lf 55528894275589) (lf 5771952152) (lf 55528894275589) (lf 55528894275589)) (node (lf 13624713411) (lf 100060658991158) (lf 13624713411) (lf 13624713411)) (node (lf 110620845065368920025317422) (lf 882806691161735176) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 774704907479523466) (lf 94567060275244) (lf 909828291207708714) (lf 774704907479523466)) (node (lf 129204227498147) (lf 1026906483658801180) (lf 129204227498147) (lf 129204227498147)) (node (lf 42336231399437) (lf 1080983764853276730) (lf 42336231399437) (lf 42336231399437)) (node (lf 16510730462) (lf 7453223273088327909388) (lf 16510730462) (lf 16510730462))) (node (node (lf 29139004465171) (lf 1026926274868150283) (lf 29139004465171) (lf 29139004465171)) (node (lf 132503030849709) (lf 819749695953223724) (lf 132503030849709) (lf 132503030849709)) (node (lf 6376087579) (lf 1080992560946430024) (lf 6376087579) (lf 6376087579)) (node (lf 3227941) (lf 101166478606356) (lf 3227941) (lf 3227941))) (node (node (lf 103364831715482) (lf 126453166309478) (lf 103364831715482) (lf 103364831715482)) (node (lf 12953526453) (lf 98961147248692) (lf 12953526453) (lf 12953526453)) (node (lf 130307497435301) (lf 7674476113383164837896) (lf 130307497435301) (lf 130307497435301)) (node (lf 3260747) (lf 7305703369191469744150) (lf 3260747) (lf 3260747)))) (node (node (node (lf 4630814725) (lf 94567060045848) (lf 8781541979780278698016) (lf 4630814725)) (node (lf 15369412773) (lf 8053768216) (lf 15369412773) (lf 15369412773)) (node (lf 15369543813) (lf 1026920777310191670) (lf 15369543813) (lf 15369543813)) (node (lf 8855513644349823500462) (lf 8781541966586139164680) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1695889) (lf 98965106786356) (lf 7674728336952530599984) (lf 1695889)) (node (lf 97318390292621) (lf 981870486714122268) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449862223) (lf 105561169920064) (lf 7449862223) (lf 7449862223)) (node (lf 3514795) (lf 7305766414088694906892) (lf 3514795) (lf 3514795))) (node (node (lf 84023517546404981246148614) (lf 125353386082376) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 3959857203) (lf 864785692227010604) (lf 3959857203) (lf 3959857203)) (node (lf 191321063653404) (lf 1080989262411497548) (lf 191321063653404) (lf 191321063653404)) (node (lf 3457325) (lf 909831583300042772) (lf 3457325) (lf 3457325))) (node (node (lf 10805829783) (lf 810742494416699416) (lf 10805829783) (lf 10805829783)) (node (lf 35738356244535) (lf 981883680853655604) (lf 35738356244535) (lf 35738356244535)) (node (lf 16577781959) (lf 5903633718300100444168) (lf 16577781959) (lf 16577781959)) (node (lf 3342685) (lf 7453376400973216923670) (lf 3342685) (lf 3342685)))) (node (node (node (lf 1122313) (lf 128652189450264) (lf 7305766427282834440228) (lf 1122313)) (node (lf 12282290339) (lf 774704902646890524) (lf 12282290339) (lf 12282290339)) (node (lf 113263053914246) (lf 8855491097756464660534) (lf 113263053914246) (lf 113263053914246)) (node (lf 974899) (lf 909804095509004300) (lf 974899) (lf 974899))) (node (node (lf 2214731785) (lf 98965107179572) (lf 936857586492899398) (lf 2214731785)) (node (lf 1433647) (lf 1080949679992782876) (lf 1433647) (lf 1433647)) (node (lf 62127843418185) (lf 8634058116775067467840) (lf 62127843418185) (lf 62127843418185)) (node (lf 3211535) (lf 738675003700232212) (lf 3211535) (lf 3211535))) (node (node (lf 32437673631771) (lf 128649974611979) (lf 32437673631771) (lf 32437673631771)) (node (lf 103916265447603) (lf 1035922479140929580) (lf 103916265447603) (lf 103916265447603)) (node (lf 14966988961) (lf 1053968763756265558) (lf 14966988961) (lf 14966988961)) (node (lf 3359035) (lf 7010456384819777716246) (lf 3359035) (lf 3359035))) (node (node (lf 10625612834976808763408) (lf 98961818288152) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 864796144030826654) (lf 1053941275965440052) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 61030076604459) (lf 7453178234893030866952) (lf 61030076604459) (lf 61030076604459)) (node (lf 3408231) (lf 7453223280784909303834) (lf 3408231) (lf 3408231))))) (node (node (node (node (lf 548883) (lf 3359091) (lf 7674584212968361459744) (lf 548883)) (node (lf 15235063971) (lf 128649974464536) (lf 15235063971) (lf 15235063971)) (node (lf 869299194036617376) (lf 1035927976698921014) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 16175177957) (lf 7674593206973476683784) (lf 16175177957) (lf 16175177957))) (node (node (lf 42334217805837) (lf 1035913683047514123) (lf 7305766428382346068006) (lf 42334217805837)) (node (lf 1450121) (lf 819740899189112860) (lf 1450121) (lf 1450121)) (node (lf 129206509461699) (lf 125351037075514) (lf 129206509461699) (lf 129206509461699)) (node (lf 2023607) (lf 7010456379322219577356) (lf 2023607) (lf 2023607))) (node (node (lf 3422724115) (lf 5771837451) (lf 3422724115) (lf 3422724115)) (node (lf 16040583343) (lf 810742495758942252) (lf 16040583343) (lf 16040583343)) (node (lf 1720516) (lf 131948912230472) (lf 1720516) (lf 1720516)) (node (lf 3195163) (lf 792723697592205332) (lf 3195163) (lf 3195163))) (node (node (lf 2214830107) (lf 119854821228555) (lf 2214830107) (lf 2214830107)) (node (lf 105015642742935) (lf 8855491092258906521644) (lf 105015642742935) (lf 105015642742935)) (node (lf 1876069) (lf 1080990362460094566) (lf 1876069) (lf 1876069)) (node (lf 3162439) (lf 7674584207470803320854) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1597603) (lf 3383707) (lf 882806692772347936) (lf 1597603)) (node (lf 10773348927598900822020) (lf 128649974579224) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 14161600707) (lf 1035927976699035702) (lf 14161600707) (lf 14161600707)) (node (lf 132507192090855) (lf 999900281473581064) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 385041) (lf 1026915279751708683) (lf 7674755355251759988778) (lf 385041)) (node (lf 1053936882281627786) (lf 85769960505372) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 5436448781) (lf 1080989262411497530) (lf 5436448781) (lf 5436448781)) (node (lf 135255903944894) (lf 6494019602851450667020) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 10182728842672787832836) (lf 1080969471201902599) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 11879686289) (lf 8633895976193365557292) (lf 11879686289) (lf 11879686289)) (node (lf 12765570287405265141786) (lf 125351037157452) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3211559) (lf 101166881308692) (lf 3211559) (lf 3211559))) (node (node (lf 1302559) (lf 774704900767711256) (lf 1302559) (lf 1302559)) (node (lf 1414164371814629402) (lf 1053941275965210676) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 61029808365607) (lf 738665108095533064) (lf 61029808365607) (lf 61029808365607)) (node (lf 3178833) (lf 882806692101259286) (lf 3178833) (lf 3178833)))) (node (node (node (lf 11074117765) (lf 100064618266648) (lf 8781587015776552484896) (lf 11074117765)) (node (lf 125905692565637) (lf 1035953265466703896) (lf 125905692565637) (lf 125905692565637)) (node (lf 47833655337027) (lf 8412697182392592056374) (lf 47833655337027) (lf 47833655337027)) (node (lf 202317723713584) (lf 8191291192222633558024) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 1302663) (lf 98961147199499) (lf 8191246178216592326704) (lf 1302663)) (node (lf 130303739125901) (lf 1080949679992668188) (lf 130303739125901) (lf 130303739125901)) (node (lf 16040730831) (lf 1035933474257207360) (lf 16040730831) (lf 16040730831)) (node (lf 3211529) (lf 7674755338759085572108) (lf 3211529) (lf 3211529))) (node (node (lf 100065692762246) (lf 128651921014856) (lf 100065692762246) (lf 100065692762246)) (node (lf 3959840787) (lf 8855301941074556616748) (lf 3959840787) (lf 3959840787)) (node (lf 1576312102422429726) (lf 126451891093580) (lf 1576312102422429726) (lf 1576312102422429726)) (node (lf 3244337) (lf 936856480001851412) (lf 3244337) (lf 3244337))) (node (node (lf 12819095707) (lf 94563100622872) (lf 12819095707) (lf 12819095707)) (node (lf 35738356211743) (lf 1080962874132201524) (lf 35738356211743) (lf 35738356211743)) (node (lf 127008828350631) (lf 6493929528659879837704) (lf 127008828350631) (lf 127008828350631)) (node (lf 3277151) (lf 8191264178321450680342) (lf 3277151) (lf 3277151)))) (node (node (node (lf 79791760533807327459983364) (lf 774704900767711243) (lf 7674737337554715590692) (lf 79791760533807327459983364)) (node (lf 8486322024707295297670) (lf 8486276978811053899804) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1035941177349128326) (lf 105558217064506) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1666396739890462770) (lf 5682272791614206427148) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 5436088337) (lf 100064618414134) (lf 1071967774337515594) (lf 5436088337)) (node (lf 7449485359) (lf 8634058096983858167836) (lf 7449485359) (lf 7449485359)) (node (lf 101553901283135817486237712) (lf 8634103152771341254720) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3326223) (lf 101165404733460) (lf 3326223) (lf 3326223))) (node (node (lf 85231410240267290920763402) (lf 8053686279) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 101167217918116) (lf 981879282807259180) (lf 101167217918116) (lf 101167217918116)) (node (lf 6913040483) (lf 128650914381910) (lf 6913040483) (lf 6913040483)) (node (lf 3522875) (lf 6051252714582900473878) (lf 3522875) (lf 3522875))) (node (node (lf 106113677893777) (lf 1053941275965161496) (lf 106113677893777) (lf 106113677893777)) (node (lf 175926223028256) (lf 8634058110177997701172) (lf 175926223028256) (lf 175926223028256)) (node (lf 1630361895557480490) (lf 6493974564656153624584) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3391851) (lf 6494019610548032061466) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 1138821) (lf 3539315) (lf 7453232291282698944544) (lf 1138821)) (node (lf 8338730055520019054755) (lf 105558217064472) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5033730115) (lf 864791189114060854) (lf 5033730115) (lf 5033730115)) (node (lf 1957999) (lf 7674611221371986198536) (lf 1957999) (lf 1957999))) (node (node (lf 81000834017453136398098442) (lf 85770967646236) (lf 8191237165519779430438) (lf 81000834017453136398098442)) (node (lf 32438747504683) (lf 8486322014807327686684) (lf 32438747504683) (lf 32438747504683)) (node (lf 1053955576127045770) (lf 8053686330) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 25233924214) (lf 6125039685380314759180) (lf 25233924214) (lf 25233924214))) (node (node (lf 5570224147) (lf 128649974464523) (lf 5570224147) (lf 5570224147)) (node (lf 35737416605713) (lf 8412526040109193527340) (lf 35737416605713) (lf 35737416605713)) (node (lf 65427317907479) (lf 1053962166686400584) (lf 65427317907479) (lf 65427317907479)) (node (lf 3326235) (lf 765703198936973332) (lf 3326235) (lf 3326235))) (node (node (lf 2214830101) (lf 1080989262411497483) (lf 2214830101) (lf 2214830101)) (node (lf 9076653869361651925158) (lf 819754093328646196) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1603336999258325028) (lf 5903588682303826657288) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3293511) (lf 7453232285785140805654) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1409359877) (lf 9328754695) (lf 999900283084193824) (lf 1409359877)) (node (lf 15369281699) (lf 125351037075480) (lf 15369281699) (lf 15369281699)) (node (lf 8338874188302428700867) (lf 100061330112566) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 16175194343) (lf 7674701293364533772296) (lf 16175194343) (lf 16175194343))) (node (node (lf 385055) (lf 94567060668460) (lf 891813893100847152) (lf 385055)) (node (lf 26941055131661) (lf 8043645193033766928412) (lf 26941055131661) (lf 26941055131661)) (node (lf 5436465223) (lf 131949449314362) (lf 5436465223) (lf 5436465223)) (node (lf 3227907) (lf 7231916387398939181068) (lf 3227907) (lf 3227907))) (node (node (lf 30238247673875) (lf 9328754760) (lf 30238247673875) (lf 30238247673875)) (node (lf 132503030833297) (lf 94563100737580) (lf 132503030833297) (lf 132503030833297)) (node (lf 122060489244874) (lf 8053768268) (lf 122060489244874) (lf 122060489244874)) (node (lf 3326247) (lf 909823886718533652) (lf 3326247) (lf 3326247))) (node (node (lf 6375612447) (lf 85766739034136) (lf 6375612447) (lf 6375612447)) (node (lf 12953559221) (lf 864790089602433076) (lf 12953559221) (lf 12953559221)) (node (lf 13208400242012121219142) (lf 855758700151996424) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3359063) (lf 999900282413105174) (lf 3359063) (lf 3359063)))) (node (node (node (lf 73735) (lf 9060286488) (lf 7010528450110397169700) (lf 73735)) (node (lf 30239724199971) (lf 1080990361923141656) (lf 30239724199971) (lf 30239724199971)) (node (lf 56630687899719) (lf 981884782378696758) (lf 56630687899719) (lf 56630687899719)) (node (lf 16175194321) (lf 738667307118788620) (lf 16175194321) (lf 16175194321))) (node (node (lf 1695903) (lf 98961818288139) (lf 8191291214212866113584) (lf 1695903)) (node (lf 103915460010125) (lf 1035913683047907356) (lf 103915460010125) (lf 103915460010125)) (node (lf 14966972615) (lf 981890277923536960) (lf 14966972615) (lf 14966972615)) (node (lf 3326217) (lf 792716001010696212) (lf 3326217) (lf 3326217))) (node (node (lf 13745439023113) (lf 9060679752) (lf 13745439023113) (lf 13745439023113)) (node (lf 12282388643) (lf 981879282807144492) (lf 12282388643) (lf 12282388643)) (node (lf 1827035) (lf 1026940568519524438) (lf 1827035) (lf 1827035)) (node (lf 3391797) (lf 999907975236206612) (lf 3391797) (lf 3391797))) (node (node (lf 14966841503) (lf 1053936877918584856) (lf 14966841503) (lf 14966841503)) (node (lf 11732417495893935505438) (lf 1026919677798481972) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 135805189808295) (lf 7305586267904576503816) (lf 135805189808295) (lf 135805189808295)) (node (lf 3309923) (lf 6493974574551758274586) (lf 3309923) (lf 3309923)))) (node (node (node (lf 79174032212100) (lf 819740903416971292) (lf 7453250308979743342630) (lf 79174032212100)) (node (lf 1450151) (lf 810733698726395932) (lf 1450151) (lf 1450151)) (node (lf 44535120437257) (lf 1080969471201902650) (lf 44535120437257) (lf 44535120437257)) (node (lf 1859795) (lf 6493929530858903093260) (lf 1859795) (lf 1859795))) (node (node (lf 11879456909) (lf 1026920779927552054) (lf 7453367415764194721854) (lf 11879456909)) (node (lf 4228243495) (lf 8634103132980131954716) (lf 4228243495) (lf 4228243495)) (node (lf 16174948497) (lf 1053947873974894656) (lf 16174948497) (lf 16174948497)) (node (lf 3277077) (lf 738678302235164692) (lf 3277077) (lf 3277077))) (node (node (lf 87421711769747) (lf 119855827861590) (lf 87421711769747) (lf 87421711769747)) (node (lf 30239992635415) (lf 1080958476085805100) (lf 30239992635415) (lf 30239992635415)) (node (lf 7181492323) (lf 8855464095949909688410) (lf 7181492323) (lf 7181492323)) (node (lf 3309887) (lf 828750302432985110) (lf 3309887) (lf 3309887))) (node (node (lf 864779649745649808) (lf 100060390408216) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 106115691421873) (lf 8634103146174271488052) (lf 106115691421873) (lf 106115691421873)) (node (lf 131407411962059) (lf 7453205256490795139080) (lf 131407411962059) (lf 131407411962059)) (node (lf 3162479) (lf 7453277323980437848090) (lf 3162479) (lf 3162479)))))) (node (node (node (node (node (lf 286725) (lf 3342703) (lf 7674755346455666966554) (lf 286725)) (node (lf 6644080675) (lf 1080963973643681816) (lf 6644080675) (lf 6644080675)) (node (lf 106115557171377) (lf 8855491096656953032756) (lf 106115557171377) (lf 106115557171377)) (node (lf 1071986469458690218) (lf 6493992579054663139336) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 614411) (lf 85771235688476) (lf 855785095410728998) (lf 614411)) (node (lf 11879620745) (lf 8043591149838238384156) (lf 11879620745) (lf 11879620745)) (node (lf 1663051) (lf 125351037042746) (lf 1663051) (lf 1663051)) (node (lf 8121147495) (lf 7674521151578461880332) (lf 8121147495) (lf 8121147495))) (node (node (lf 11879587985) (lf 100064887242806) (lf 8191291225207982391364) (lf 11879587985)) (node (lf 12819243183) (lf 1035913684256079900) (lf 12819243183) (lf 12819243183)) (node (lf 5839151123) (lf 128649974612040) (lf 5839151123) (lf 5839151123)) (node (lf 3277079) (lf 855771894291628052) (lf 3277079) (lf 3277079))) (node (node (lf 8043492070650799079562) (lf 131950455947350) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 11437512780695877238806) (lf 8855419034664868462636) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15772459235) (lf 1053962167626055770) (lf 15772459235) (lf 15772459235)) (node (lf 3473729) (lf 7674566193072293806102) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1335431) (lf 3449251) (lf 7674611234566125731872) (lf 1335431)) (node (lf 29140078338053) (lf 1080969471201902616) (lf 29140078338053) (lf 29140078338053)) (node (lf 6644359235) (lf 8633941017687197483062) (lf 6644359235) (lf 6644359235)) (node (lf 62129856897071) (lf 7453277314084833198088) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 6346382602072256233604) (lf 819749693805658123) (lf 828759099868315690) (lf 6346382602072256233604)) (node (lf 90068884532267570048622602) (lf 85766739279900) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 5436448843) (lf 1026940568519524410) (lf 5436448843) (lf 5436448843)) (node (lf 16577847487) (lf 7453205258689818394636) (lf 16577847487) (lf 16577847487))) (node (node (lf 14161240211) (lf 105562444988480) (lf 14161240211) (lf 14161240211)) (node (lf 11216124835161333678096) (lf 7084369473998944649260) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 12618104422856248573974) (lf 125352379449416) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3293473) (lf 909818389160312852) (lf 3293473) (lf 3293473))) (node (node (lf 103914386186381) (lf 1080990361923141643) (lf 103914386186381) (lf 103914386186381)) (node (lf 106115288719541) (lf 8633895980591412068404) (lf 106115288719541) (lf 106115288719541)) (node (lf 15906676933) (lf 7231754255613330292744) (lf 15906676933) (lf 15906676933)) (node (lf 3162443) (lf 7453250300183650320406) (lf 3162443) (lf 3162443)))) (node (node (node (lf 4630618117) (lf 9329115143) (lf 8781532972581023940640) (lf 4630618117)) (node (lf 11611185285) (lf 119852807929880) (lf 11611185285) (lf 11611185285)) (node (lf 55530236715013) (lf 1080963973643862070) (lf 55530236715013) (lf 55530236715013)) (node (lf 16040943791) (lf 7453376393276635529224) (lf 16040943791) (lf 16040943791))) (node (node (lf 1187975) (lf 98959939239947) (lf 7453340386469849055280) (lf 1187975)) (node (lf 1351104630041640972) (lf 864776898415689756) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 7449731147) (lf 1035933474257174592) (lf 7449731147) (lf 7449731147)) (node (lf 3350935) (lf 909828289194442764) (lf 3350935) (lf 3350935))) (node (node (lf 47832446984211) (lf 119855827861576) (lf 47832446984211) (lf 47832446984211)) (node (lf 8855301943827497320592) (lf 94566053527596) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 745549) (lf 119854821228620) (lf 745549) (lf 745549)) (node (lf 3309867) (lf 114361557975060) (lf 3309867) (lf 3309867))) (node (node (lf 6375596055) (lf 1053928081825431576) (lf 6375596055) (lf 6375596055)) (node (lf 12684992669) (lf 8855301945472603127860) (lf 12684992669) (lf 12684992669)) (node (lf 16577847527) (lf 999873890375335944) (lf 16577847527) (lf 16577847527)) (node (lf 3539291) (lf 7305793441184017317910) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1237127) (lf 125353386082328) (lf 909828290805055524) (lf 1237127)) (node (lf 10847144912192639614982) (lf 6715389547731715719196) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 98530627489893313900199942) (lf 8634112154473037873206) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16174948529) (lf 855760899175251980) (lf 16174948529) (lf 16174948529))) (node (node (lf 2214731789) (lf 1053941275965161483) (lf 936856486981271620) (lf 2214731789)) (node (lf 8707709976289488486540) (lf 1026906483659030556) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 44535523156041) (lf 105561170034752) (lf 44535523156041) (lf 44535523156041)) (node (lf 3293453) (lf 909809593067159572) (lf 3293453) (lf 3293453))) (node (node (lf 1261025489527685128) (lf 125353654517836) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 169328347856932) (lf 94563771973676) (lf 169328347856932) (lf 169328347856932)) (node (lf 14967070879) (lf 1035953265466703958) (lf 14967070879) (lf 14967070879)) (node (lf 3408183) (lf 5903651740395191353366) (lf 3408183) (lf 3408183))) (node (node (lf 87045020344130017658339344) (lf 864790088797028376) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 12953575583) (lf 981883680853770292) (lf 12953575583) (lf 12953575583)) (node (lf 1974501) (lf 828747002958528520) (lf 1974501) (lf 1974501)) (node (lf 3506533) (lf 8781370839695903424538) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 286731) (lf 3457393) (lf 6272631663363885400096) (lf 286731)) (node (lf 11208532131) (lf 119852807700504) (lf 11208532131) (lf 11208532131)) (node (lf 869299194305118384) (lf 100060658876470) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 16175177963) (lf 7231871349203642138632) (lf 16175177963) (lf 16175177963))) (node (node (lf 1663115) (lf 981870490002604060) (lf 936849888703545382) (lf 1663115)) (node (lf 1351817) (lf 819740897981153308) (lf 1351817) (lf 1351817)) (node (lf 99740291179273090748661770) (lf 8053653562) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7986798647) (lf 6272586616372495335436) (lf 7986798647) (lf 7986798647))) (node (node (lf 1204243) (lf 5100748807) (lf 1204243) (lf 1204243)) (node (lf 16040452267) (lf 6715425585324827770924) (lf 16040452267) (lf 16040452267)) (node (lf 14698569923) (lf 125351037157448) (lf 14698569923) (lf 14698569923)) (node (lf 3490073) (lf 936836688792256532) (lf 3490073) (lf 3490073))) (node (node (lf 1286173) (lf 1035947770391609434) (lf 1286173) (lf 1286173)) (node (lf 101717107859607) (lf 8634112148975479734316) (lf 101717107859607) (lf 101717107859607)) (node (lf 15772442819) (lf 8855491123045232099428) (lf 15772442819) (lf 15772442819)) (node (lf 3178821) (lf 6493992586751244533782) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1597579) (lf 3187075) (lf 7453277327278972731424) (lf 1597579)) (node (lf 10773132750418740527108) (lf 119852807815192) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 14161584323) (lf 100061330079798) (lf 14161584323) (lf 14161584323)) (node (lf 13503521126143666798638) (lf 891813890416492552) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 774704907278172292) (lf 94567328710700) (lf 1071957877793341482) (lf 774704907278172292)) (node (lf 783720904639398026) (lf 1035913683047759900) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5167996941) (lf 119854821228602) (lf 5167996941) (lf 5167996941)) (node (lf 16510730430) (lf 828753600296828940) (lf 16510730430) (lf 16510730430))) (node (node (lf 29139004497941) (lf 1035933474257109003) (lf 29139004497941) (lf 29139004497941)) (node (lf 12953460911) (lf 8043600165833586163756) (lf 12953460911) (lf 12953460911)) (node (lf 6107586635) (lf 128650914381896) (lf 6107586635) (lf 6107586635)) (node (lf 3260709) (lf 855777391849848852) (lf 3260709) (lf 3260709))) (node (node (lf 846764701413228684) (lf 1080992560946429963) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 105565532897460) (lf 98961818337332) (lf 105565532897460) (lf 105565532897460)) (node (lf 1062975421309026468) (lf 675614712372822024) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3342667) (lf 7453277321781414592534) (lf 3342667) (lf 3342667)))) (node (node (node (lf 9463472261) (lf 94567328481304) (lf 7674755349754201849888) (lf 9463472261)) (node (lf 15369281669) (lf 1026940568519524376) (lf 15369281669) (lf 15369281669)) (node (lf 125357547602052) (lf 1035927976699150390) (lf 125357547602052) (lf 125357547602052)) (node (lf 1974385) (lf 7674755336560062316552) (lf 1974385) (lf 1974385))) (node (node (lf 1302667) (lf 98960878764043) (lf 8191237171017337569328) (lf 1302667)) (node (lf 103915460059301) (lf 1026906483658915868) (lf 103915460059301) (lf 103915460059301)) (node (lf 14027448523) (lf 105558888251456) (lf 14027448523) (lf 14027448523)) (node (lf 3547567) (lf 7453340366678639755276) (lf 3547567) (lf 3547567))) (node (node (lf 84023517546408279781031942) (lf 125351037042699) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 3557187603) (lf 8043645201829859950636) (lf 3557187603) (lf 3557187603)) (node (lf 1826911) (lf 125352379449420) (lf 1826911) (lf 1826911)) (node (lf 3522861) (lf 936853181466918932) (lf 3522861) (lf 3522861))) (node (node (lf 12819112095) (lf 819749693805658136) (lf 12819112095) (lf 12819112095)) (node (lf 35738356244527) (lf 1026919677798449204) (lf 35738356244527) (lf 35738356244527)) (node (lf 15503777959) (lf 6051207670890045292552) (lf 15503777959) (lf 15503777959)) (node (lf 3162463) (lf 7674737329858134196246) (lf 3162463) (lf 3162463)))) (node (node (node (lf 40133852209157) (lf 131950455947288) (lf 7453340379872779288612) (lf 40133852209157)) (node (lf 12282355879) (lf 774704902915325980) (lf 12282355879) (lf 12282355879)) (node (lf 1035941177349128326) (lf 1053942376416755766) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 811091) (lf 936825693675880460) (lf 811091) (lf 811091))) (node (node (lf 3288473609) (lf 98964099989515) (lf 999907981276201030) (lf 3288473609)) (node (lf 3288719403) (lf 85769960734748) (lf 3288719403) (lf 3288719403)) (node (lf 44535388905489) (lf 8855419045659984740416) (lf 44535388905489) (lf 44535388905489)) (node (lf 3244303) (lf 747682203089190932) (lf 3244303) (lf 3244303))) (node (node (lf 50031738724379) (lf 128652189450316) (lf 50031738724379) (lf 50031738724379)) (node (lf 101716973740197) (lf 1053936877918847020) (lf 101716973740197) (lf 101716973740197)) (node (lf 1712289) (lf 1080990361923141718) (lf 1712289) (lf 1712289)) (node (lf 3391803) (lf 7305604289999667413014) (lf 3391803) (lf 3391803))) (node (node (lf 106113677910173) (lf 981883680853491736) (lf 106113677910173) (lf 106113677910173)) (node (lf 1581121) (lf 1080962874132316212) (lf 1581121) (lf 1581121)) (node (lf 1630363545429098570) (lf 7674539163777948139528) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3457383) (lf 6272640667264605274138) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 548899) (lf 3391859) (lf 828753601639006240) (lf 548899)) (node (lf 11476983971) (lf 131948912001048) (lf 11476983971) (lf 11476983971)) (node (lf 869298094524989600) (lf 1053942375476838454) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 16175177901) (lf 6494019600652427411464) (lf 16175177901) (lf 16175177901))) (node (node (lf 80999653353768227677749252) (lf 1035913685531148316) (lf 7453340380972290916390) (lf 80999653353768227677749252)) (node (lf 1515657) (lf 819740899860201500) (lf 1515657) (lf 1515657)) (node (lf 129207314800843) (lf 126450682921018) (lf 129207314800843) (lf 129207314800843)) (node (lf 16577781943) (lf 7305604284502109274124) (lf 16577781943) (lf 16577781943))) (node (node (lf 5570207763) (lf 119852807700491) (lf 5570207763) (lf 5570207763)) (node (lf 1450033) (lf 810742496027377708) (lf 1450033) (lf 1450033)) (node (lf 52232641470487) (lf 8053768264) (lf 52232641470487) (lf 52232641470487)) (node (lf 3244315) (lf 855774093314916372) (lf 3244315) (lf 3244315))) (node (node (lf 15944730714125) (lf 119856096542810) (lf 15944730714125) (lf 15944730714125)) (node (lf 135802505322647) (lf 819754092120686644) (lf 135802505322647) (lf 135802505322647)) (node (lf 195719848542276) (lf 630578715964833800) (lf 195719848542276) (lf 195719848542276)) (node (lf 3211591) (lf 8191093041535610290198) (lf 3211591) (lf 3211591)))) (node (node (node (lf 7158066364012550996100) (lf 9059893259) (lf 891813892027105312) (lf 7158066364012550996100)) (node (lf 10773348927599370608644) (lf 131948912115736) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 15235342531) (lf 1053942375476953142) (lf 15235342531) (lf 15235342531)) (node (lf 16175194347) (lf 7231979435594699227144) (lf 16175194347) (lf 16175194347))) (node (node (lf 647185) (lf 1035922479140667403) (lf 8191264189316566958122) (lf 647185)) (node (lf 1053937981793255562) (lf 864776895194464284) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 12248998395249496195084) (lf 125352379449402) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 3162371) (lf 828755799320117260) (lf 3162371) (lf 3162371))) (node (node (lf 10182836929063844724740) (lf 1080969471201902603) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 16174686381) (lf 8855256905078282829868) (lf 16174686381) (lf 16174686381)) (node (lf 122610245066955) (lf 126450683002956) (lf 122610245066955) (lf 122610245066955)) (node (lf 3227943) (lf 855780690384781332) (lf 3227943) (lf 3227943))) (node (node (lf 2214846491) (lf 810733698323546136) (lf 2214846491) (lf 2214846491)) (node (lf 1414164371814563866) (lf 1080962874132086836) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 56631493189671) (lf 747672307484491784) (lf 56631493189671) (lf 56631493189671)) (node (lf 3211601) (lf 891813891356016662) (lf 3211601) (lf 3211601)))) (node (node (node (lf 13221601413) (lf 100064886702104) (lf 828753601907441700) (lf 13221601413)) (node (lf 125906229436549) (lf 1053967664244621336) (lf 125906229436549) (lf 125906229436549)) (node (lf 56629748359235) (lf 8486484158687564480566) (lf 56629748359235) (lf 56629748359235)) (node (lf 202317723467824) (lf 675616911396077580) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 1433735) (lf 98965375254580) (lf 7674755358550294872112) (lf 1433735)) (node (lf 97318390243469) (lf 85769960620060) (lf 97318390243469) (lf 97318390243469)) (node (lf 13893198023) (lf 1053947873035124800) (lf 13893198023) (lf 13893198023)) (node (lf 3227913) (lf 693636807732150292) (lf 3227913) (lf 3227913))) (node (node (lf 100066162565254) (lf 128649974579211) (lf 100066162565254) (lf 100066162565254)) (node (lf 12282405043) (lf 864785694508711980) (lf 12282405043) (lf 12282405043)) (node (lf 1576312102153994270) (lf 1080992560946430028) (lf 1576312102153994270) (lf 1576312102153994270)) (node (lf 3260721) (lf 999906875724562452) (lf 3260721) (lf 3260721))) (node (node (lf 14966579355) (lf 981879282806915096) (lf 14966579355) (lf 14966579355)) (node (lf 34638576148527) (lf 98964100153396) (lf 34638576148527) (lf 34638576148527)) (node (lf 135805726941383) (lf 828744803935240200) (lf 135805726941383) (lf 135805726941383)) (node (lf 3318163) (lf 6051252716781923729434) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9740205138888510980100) (lf 774704907143184412) (lf 7674755351953225105444) (lf 9740205138888510980100)) (node (lf 12416508069) (lf 8855211860285916020764) (lf 12416508069) (lf 12416508069)) (node (lf 44535120453701) (lf 105558888153146) (lf 44535120453701) (lf 44535120453701)) (node (lf 2023651) (lf 5903633720499123699724) (lf 2023651) (lf 2023651))) (node (node (lf 5436219409) (lf 100064886882358) (lf 1071971072872398928) (lf 5436219409)) (node (lf 3154468903) (lf 8855419025868775440412) (lf 3154468903) (lf 3154468903)) (node (lf 12396716465226540220432) (lf 8855464081656258527296) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 3178773) (lf 855768595756695572) (lf 3178773) (lf 3178773))) (node (node (lf 85232590831888008332066826) (lf 9060679756) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 103366241173668) (lf 1026915279752052780) (lf 103366241173668) (lf 103366241173668)) (node (lf 7181475939) (lf 131949449314390) (lf 7181475939) (lf 7181475939)) (node (lf 3211583) (lf 6125039690877872898070) (lf 3211583) (lf 3211583))) (node (node (lf 10805813393) (lf 1080962874132037656) (lf 10805813393) (lf 10805813393)) (node (lf 1441187619047604256) (lf 8855419039062914973748) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 131407546245323) (lf 828750301493461000) (lf 131407546245323) (lf 131407546245323)) (node (lf 3441003) (lf 7010528444612839030810) (lf 3441003) (lf 3441003))))) (node (node (node (node (lf 1204357) (lf 3252619) (lf 7674593220167616217120) (lf 1204357)) (node (lf 1351717) (lf 981890277923356696) (lf 1351717) (lf 1351717)) (node (lf 5570601027) (lf 864791189785149494) (lf 5570601027) (lf 5570601027)) (node (lf 62129856929895) (lf 828759097586614280) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 81000834017453136196747268) (lf 85771236081692) (lf 7674737338654227218470) (lf 81000834017453136196747268)) (node (lf 58826892337187) (lf 8633895967397272535068) (lf 58826892337187) (lf 58826892337187)) (node (lf 1053962173398212746) (lf 119852807929914) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 3080313) (lf 6272613637970259607564) (lf 3080313) (lf 3080313))) (node (node (lf 10403111059) (lf 131948912001035) (lf 10403111059) (lf 10403111059)) (node (lf 62126769446957) (lf 8486313016404165951532) (lf 62126769446957) (lf 62126769446957)) (node (lf 65426780905495) (lf 119854821228616) (lf 65426780905495) (lf 65426780905495)) (node (lf 3178785) (lf 101166210138132) (lf 3178785) (lf 3178785))) (node (node (lf 2214830093) (lf 125353386246244) (lf 2214830093) (lf 2214830093)) (node (lf 9076653869361651925142) (lf 819754093999734836) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 195719848296484) (lf 6051162634893771505672) (lf 195719848296484) (lf 195719848296484)) (node (lf 3342663) (lf 7674593214670058078230) (lf 3342663) (lf 3342663)))) (node (node (node (lf 2483101701) (lf 9060319243) (lf 7453340377673756033056) (lf 2483101701)) (node (lf 99517413499043) (lf 126450682920984) (lf 99517413499043) (lf 99517413499043)) (node (lf 1613893) (lf 981884780365316150) (lf 1613893) (lf 1613893)) (node (lf 16175194319) (lf 7305793433487435923464) (lf 16175194319) (lf 16175194319))) (node (node (lf 647199) (lf 94567329103916) (lf 909828291610361904) (lf 647199)) (node (lf 24741897609229) (lf 8412580074508629049372) (lf 24741897609229) (lf 24741897609229)) (node (lf 6376005711) (lf 105558217130048) (lf 6376005711) (lf 6376005711)) (node (lf 3260675) (lf 7453277316283856453644) (lf 3260675) (lf 3260675))) (node (node (lf 47830433718291) (lf 5771952135) (lf 47830433718291) (lf 47830433718291)) (node (lf 12953460881) (lf 94563771826220) (lf 12953460881) (lf 12953460881)) (node (lf 122060489244826) (lf 1026940568519524428) (lf 122060489244826) (lf 122060489244826)) (node (lf 3162411) (lf 104465953177620) (lf 3162411) (lf 3162411))) (node (node (lf 2080595991) (lf 85767007469592) (lf 2080595991) (lf 2080595991)) (node (lf 12953559213) (lf 864790090273521716) (lf 12953559213) (lf 12953559213)) (node (lf 13208400242012121219110) (lf 882780298318872584) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3424599) (lf 1071957876451164182) (lf 3424599) (lf 3424599)))) (node (node (node (lf 188423) (lf 9060319256) (lf 7453250307880231714852) (lf 188423)) (node (lf 56628540137507) (lf 126451891093528) (lf 56628540137507) (lf 56628540137507)) (node (lf 47834057990211) (lf 8486529194683838267446) (lf 47834057990211) (lf 47834057990211)) (node (lf 16175194289) (lf 747674506507747340) (lf 16175194289) (lf 16175194289))) (node (node (lf 1695919) (lf 981883684142137396) (lf 891817192172601406) (lf 1695919)) (node (lf 130303739076749) (lf 1053928081825824796) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040714439) (lf 1026926274868330560) (lf 16040714439) (lf 16040714439)) (node (lf 3178765) (lf 101165136265236) (lf 3178765) (lf 3178765))) (node (node (lf 18143619768329) (lf 9329115208) (lf 18143619768329) (lf 18143619768329)) (node (lf 12282388627) (lf 1026915279751938092) (lf 12282388627) (lf 12282388627)) (node (lf 14967070879) (lf 1035947767908483158) (lf 14967070879) (lf 14967070879)) (node (lf 3424565) (lf 936859778536783892) (lf 3424565) (lf 3424565))) (node (node (lf 1318945) (lf 1080958476085461016) (lf 1318945) (lf 1318945)) (node (lf 11732417495893667069982) (lf 1035926877187440692) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 9076870067985174806694) (lf 7453160220494521352200) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3375461) (lf 828750302701420570) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1138699) (lf 85771235573788) (lf 828759099599880230) (lf 1138699)) (node (lf 12416508041) (lf 7084360458003596869660) (lf 12416508041) (lf 12416508041)) (node (lf 1477224663142154308) (lf 105561169854522) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 1859763) (lf 828744804203675660) (lf 1859763) (lf 1859763))) (node (node (lf 14026940557) (lf 1035927976698888199) (lf 7674728344649111994430) (lf 14026940557)) (node (lf 7449468967) (lf 8855464061865049227292) (lf 7449468967) (lf 7449468967)) (node (lf 131955422773392) (lf 1080969471739166784) (lf 131955422773392) (lf 131955422773392)) (node (lf 3293461) (lf 747685501624123412) (lf 3293461) (lf 3293461))) (node (node (lf 120407194837147) (lf 119856096297046) (lf 120407194837147) (lf 120407194837147)) (node (lf 34638307581975) (lf 94566053756972) (lf 34638307581975) (lf 34638307581975)) (node (lf 6913024067) (lf 1026940569861783642) (lf 6913024067) (lf 6913024067)) (node (lf 3350935) (lf 7010483406417541988374) (lf 3350935) (lf 3350935))) (node (node (lf 1335331) (lf 100060658843672) (lf 1335331) (lf 1335331)) (node (lf 106115691421857) (lf 8855464075059188760628) (lf 106115691421857) (lf 106115691421857)) (node (lf 131407411962027) (lf 7674566185375712411656) (lf 131407411962027) (lf 131407411962027)) (node (lf 3211631) (lf 909828290133966874) (lf 3211631) (lf 3211631)))))))
set_option maxRecDepth 524288 in
private def p35441 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4a5e4178712a52b020407482c1008a025a949c11102b60522948c08b03ae4a02947c1cd01c147f68fe82a8a2470234891528d80a644b2945c06b02ad4a260308264a50f03dc25f80c28de31bc40615285809e03e48d45283821613440705281821649fe26980e0a4fb473404d527b865e038237ec8030df913d632884f4a4f303fc0d9527786fe45e293ac08523d949ce0ae8072a4e31e5436946c380ba021c361924aa4df204c3c5878907f149b60c781fca4d7193c27f52698b7a205c3f65267831e02a2932c0c30f521bb2921c4232485498e0038072a36346c4061526185ee45e292dc10b23651e5e3cb87a990621ea28d9c08d06060382375c05d01861bac41786d300ee001c8be433d867a03823ccc0c32366052a377c0c30dd61bbc417881f0da61e6492d84668947023c251525f80d20c14070525d88fa13ca92bc1c10106495a92dc00900ed127e04784d9093d49661bf918ea4af046492ac37f23d9494e154801302e9494601d809aa49f47c43a1524b89760174211924aa49b0174925c47b08d147de17b91f6a307460c06146f58dea030a924c0c30dd620bc3698076a48f01740af814aa48b05d42a4817aa48717b42485241879a079a91fd1f10f7148f637580c2a2fb45f4132522da45a030a40bc833102e19d2919c05d246548ee8f88754a47310ac236523781da48d602e807aa46700fc039523182be03b4178918ea45f01748d0518f80ba46fc3eb873b04c6004c003918ea37f017436d8709237d46c68d88268a45b1bc43bdc8030ef5464e00c80c323261aea915c7d70e8d48a603381db02a51e4640f87908f3f1dfc3cf52278fae1c6a8e6d1cd0185489637680c2a32b0ec4061919502e944de061913709e5488e06184f9226f44dc3755221a2ca0fe28f9d1f303cd487e02e80e5012e01d490ed1f10dc5486e08c814885470214151476f90661dba90cc8030e89485e3dd877f0dd1485604b92138e8e1f5c3735211811203f416b91dea2cb20943c247c390661f0a3b6d1650ed920964138824a41f1bcc061520d82b60da28a8c34d06d11cfe39f91510645482e10491dba3b645e23c0c3f30f021db28b6d16d06cd48260fc8412a40f0d341b352058ec61e2c41691168da30d341da86d10ed9480e26a80e0a40303e48d651ff880604040fe51eb869a47aa8fec0c323261d028fdc82f0e7d47e61f78326a3ef030c8d89178a3eb207c39b51f38e4647c640f86d6a3c301848f051ef82be079a8f6c05f018646cc0a751eb86ce457c1da51e9906a1db28f3c36723cb45b434d51e38e8246ec19251e1807a01ca370c8310dc145d68ba83248157022405541738dd61cfc06181730551461633a91850fbd477e02a80a6a3bb02140308209238a476e152873523b320c43a051b1a3621cda8ebc1f9082d02ae07f80aaa3ab01848e251d3811e127a8e8c1b70326473e0618099239b1bac41786dea35b022402780a68d8f29d4545822915f51b0e3cf80c30d8e1bd235cc7330e761ae436186d30f3a46b28e5c6ef018546b68d68076a393207c3cc51c78e6647161048264a3870ae405551c18846146c23551bf80e600140a451bd812e0c8c37091bb90621d4a8dcc08f236f133c07051afa35e030a8dac81f0e0946ce38291b1903e1bba8d7c6f1229605223acc6c30eb146b60048468a35701548d4c0890155469e4178700a34b017c8c851a380be00fc076815f234301cc407c0c3101e1b4a8cfc8030e31467604480a8a317462c399519b837e05228ccc82f0e65465e41887148f2b20bc3ca51958e2a464e41886eca307460c3794189811606228c8c0c30dd61ae438f81e88e0f1c1c4018738a31f0524039918d8e02462e41786d2a3131c848c3c8310df1461641a8814a2f702348bd5143811e450a8c1c26323031b0c39d517f83f215c23fac8330fe945f639d80c30d861bca8bdc30d05650636045818ca2f30824131418d823e06328bbc32322eb030c3a8880f905e1baa365c6cb101d45ce045818c8ed718f435746cf8d9e1daa8afd15f0ed945c63438698a2b7456c3b6516f8d3a0da48b6c8230ebb20cc3ae46c9904a1b243c283f28da31b448b5c8210d3945a6346845d0a41459e1ab83728f031b443c051658da21e041fa516387ea0e143c08765906a1d928b0c67307091d7e3af83f50d921e128afc8350eb545761a58368903305141c2470f903219d2366c6cd0e1d456e41a88208f7b20d43de5159904e1d7a198c345066203822c9c0310066164a8abc30d055d0c8619081e507f11e3e22480190f1e20bc35b42cf84220b3c1575133886644ca8aac08f09ae10cc25151538e6645464178750a29f0efc351514d8f36452e40187068b8b17142e68682a293034c06c8036a28f084c10a8682a28b01ac26b846ca28713642515141820207340fe513f89c2038289ec10100fb019403e47cf905e1f3a89dc40b020e0d1a89cc4f30f2a44de41787b4a26b1a4c2f45133811e135c24d512b811e10b4895513189a244be035842b08dd44b6032810500f944ae267849aa25313442365127878e1a8a892c3c10d45448e18782b2a243085c157511f8d36166488ec8230fc320cc3f0511b8d121a7288cc127030d445e345869ca22b142c2868036a2271a743368366a2230c7c32b510f86a20f341d9510d842e0c2c13a510b863e0b0a884c45d08fd) (ReplayFast.packedGroup 6 0x20c43bb81c107ba3c32951c2f31c263fcc80e80ef03820ec41f88f27253f05840c8871503cd49de07791e0a4e70efc171526781f6022493391daa4a701ec4e8c1cd02af019c0ab47198e322742922c067039a054290ac083021e05d40cb8f3c93a30a5c85f471980f61c644e8921aa35b0a2c82f49d185e6021410489d1235a491474c8fe5057a1d4e152874110621d4c90a524584120bcc9298ec7207203a415e81932489498e08791db2417482c0c981911cd9494e1049253057a0aec1458eaca4a70bcc04283b105521d044188753242a3a9c074920b248b02141d882a90e8e1f5c37391db000a025a90ac2f32429482e75381971e1946b69058209010a0bcc1d882a9235a476c08982971e8946b607c818f235a0ae414b874110621d4c1799039242b03cc1f8832293a3082404282f300ce04040e68151021e48544e88e991df603a415e804324330a943a0874710621f5c3a986e70646025c1f7926c93a3082404282f30762476c154818f0e824504418875313a23b1c0cb8f4493a30fbc1458409075a0b844e88b11857a0aec75649d18646274458880e9025e39b290ac067039a054400f810f0056082417980a9031e476c905c2971ffd476e04281c1076248640ba40a9820202a238cc2f320fa3fcc0e083b10e3240748e1c3f101e60ec417991c321191c5604287250e42200c41887450e2a494a8e1c0850516416410182bb0e7e0aa28ddd1bb0e811c660428067039a0544015801f021e3c9c38c8eb301d20af4021819722f348541534719820202a4382c101010a063c0ba871910061d148e182a680f701ec382873aa25341bc14590e08e770a5c87047058e0a3ff484290a91f5e020c0e083b105fa08241bf92b505511c16179870522f2476c7fc8fa71d72020c0e0811906fe1bcc399d05f051642b2379c0e900c2019410082c1008a098c39d87330fae20bc37986c10dce1c243a880c30032026c0a783250832117c27490b3225242d28edd20b06fe0824042806105e6491474c82bd23b549161bf8209010a018417983b1255945e6179907d1fe63e74759808503820ec408c82bd054e1d1c3eb871b255605d2382c70522f2486e14b90aca2f30bcc90d8f7106fe0824042806122f21cdc40f8743054a0aec91ccfed05163ffa90dc209010a018417983b105521d0c40f873724ee482e14b8fb8a3bf013c8ce51c7838201841bf921a8e0b3fcc7ce8119038241f41d8808505e605cc0c781750e32200c3a282a904064164220c28b211905ce02780f9233901ee2208705212e431c80190b11c763f0c8ef817300f543f604480fb015105ce0b98f4c8e2716ac22742658112470a0b9c11901de082404182f100c200f48f086d3105e1adc39981730032099425c841908c24404035847480f706fc077820901060bc40308713207e057c905818f21fa477415285b10e861d0440f88310dae1bb43a9807300f6030c192804108b64a9287ec08905720aec8378055015d11d603090fd08ea1b4c2d8882f238d43f60398041247243f2905c15f023206fc04181770e2a20c439081e88e271c4c8efc15d1e991c4e08c81bf01de082404182f10e260a943a1881f0dae47847a6471381f603bc041808905720aec8378f4d00aa478405386d3031e20bc3898176a37f020c9514705a416421483e8e131fe63e7404283b1038204643829244a147021404482a9054e080c15c91df20b11c1607783b1010a0bcc38b8719103e200c36b87450552001c02e92731e4d1c0608c81c101de01741d8808505e61c140bd929f21461c040af856b20391c060e080ef00ba0ec4179921b0e0220bc369805d010a46fc3eb874724c60aa294fc551029e1c24943c77d07c115462a8922da45a0f82382c05d0e2e207c382921b02ba3c9a905c44100c20bf4905837f1ee23ebc7d3808303820ec410482a90e821d1c41887d70dda1ddc38d92871faa4a7c7c283dd87e20f7294fc1c101f6074494f83ef03fa4aa6041818f02ea044c773529f85fa0f72943d2871fa60f741f8856f1f09482e17e920b1bda3ff47b880ef038a463c0ae8efaa4170bf40308083255e070417e90a91f4e4aa470d44418882482c94f908520fa384c7f98eb305e602141d880ef00760af415387470fae1b9c04b92ab832e3c9a94fc37f253e3dc2905c4412416110404181c12556421483e8eb305e60ec415e82a7256b1d04418877707c14aae0e0808300c20bf49558e2721523ebc75f83b104120464072803b05521d0c3a0881f10621af439b86ed003209ac061841908c216c425c92b3a1a24ac60358474a5570bf4030808325564abe1d88209255b0aa43a1881f0e6e45e2955cfa71c36070417e92a981de463c953c15d1e65110684b90c7200642c471d8fc31d9e01841788083041203bc0df811900760af415291dd0e861d043a385b1103e20c43eb86bd0dae1bb43a986e7003201dc06183250136110422992a589d643f488091312209482e7f98ffd1d323fe403082fd01020af490552a382f6486690c82a8a54318dc3595219a4321c6294fc1c10106018417e837f1f5e377c7d38e8501de0ec4104803b057a0aa43a187410e8e207c41887d70dae1bb43a986e700e601dc06183250646025c0f184b90c9e13ac7c28fd3253b042427f477d8fae1df2913d2270e754a6e846929986fe3ee23d7c77f0f5d)) (q (ReplayFast.packedGroup 6 0x1ccc8c091c1241d06660cc80968e670704178837b04c609a40098733007603a404182f100c2417c91286e1232e1cfa82fc03b01d2417c36986d5252e1b8439f505fa35601da399c1971e651c1639980e905e2011410082c104c61cd48cc86e10ea2025c191818f07de4502379d0b107363e9c1bd80e905e2070404181190de6386c01d91d10e091cfe04c854702ed1c1603082630e7246048a586db241e053c25c80770d82116420c90968de70bc414586f320bd0e8e054820905e20a9c03d837b07463a6415e82a50e8647d48bc43a384120bc41d182a9054a0ec415e8ece854f02a403d837b054e1c12229c15f22ad0a9e15380a900f61cfc7fc84531c35474610091c3851a417a229d0b10382020c1bd8f330226494c22951c18ad615bc85b84bf216946ae25c85b108b611cc85950a38dda49da229cf33007a03bc178806104c61cd48c086db241e12e403b86bb0832114c84bc46d21651cfe05482a700f6425c8518e3b20061cfc81f50a384120bc41bd91790e6a1ce48ec877b05520ec47f283f103760f7a84bc20905e20dec07d909722f21cd48ec82a505720aec8d5906ea12f0dec07d820905e245e439a91d905520a941d882b9057646ac7f6473b822620c2153c0a900f60dec1538705a18e3ff485482f907620824380c2a907471d0c8fa826287370e6c33d83a2854f0a9c90d426584ca0c92153c0a905e201ec1bd820922f21cd48ec82a9054a0aec39d83b1247102a603d837b1fe6425c83e908507620be40e080a91d660af495a82a681533fcc84b907d05f20ec4842807b06f602a470980ef0e0240741f891c11e4d1c067938ff3076207043808f9d039a1c1407d82f903fa428c1f787450ef60f6a382cff30226070417c83b1031e05d4943871a815302247f99097038241f417c83b1210a470c027901d01523c9c0898704a38306dc94f51a58386469238cc2ef0e3146f604091bca363020493e517d80c245f28d1c06123611b4634586d0906b039c8e846c389861b0a35cc0630d7120ce0dc91a290630be48ed482f81e24972413c4bf09f1207e0439242903b0bf492b481b898a470240ac081243d20460dc9292900f01ac94148058372491a401c1b924611ff625e924c8ff3020492847f385ee477203bc05d00ed01ce02e807280f3017403c407580ba01d20bac08302e9098e03082628137020404d409f8102027a152c085054905de041817682f7020c0bd446980c611a204bc081012d123e043848e88cf018c233446b80c611aa0bcc08302f1099e030826684d70184135426980c209a20a7c05f029d052e02f814a829b017c0a6414980be0522246c087091902660408098813b020404e42a9810a0aa2248c08709210a9e04282a68e1f209c38747bf904e1efa3b4c8270ed11f8e41387e2885320cc21447b390661eca3a4c8330e911af640f86bc8e5b207c39646fb903e1bea3edc82f24791ade41786b68f4f20bc3fe478b905e1e9a3c4c78b0f111dd63c587748ec71e2c3b1474f8f161d3a388c78b0e211f063ed87c08f4b1f6c3d247ef90221fe23f5c8110fdd1e8e40887a28fcb20443f247c9906a1f223eec8350fe51e3641a87ea8eff1dfc3c647d98efe201a3ebc77f0fb11eee3bf87ba8f271dfc3c945838fae160a3eac7d710091cc63eb87308f9b200c3ea472590061c92362c8310d891aee41886ba8e5720c43954675903a19d23e5c81b0ce91f2640a86748b071f742c1454d8f9215323c6c7cd0a991b163e5854c88531e3421440198d8a0062360c6c100311afe35f80188d7b1af400c46bb8d76006235bc6b700314786076805d23e5466e02e81b701de058401e819123e545e60309260a2af046402f919a8e8306dc3a05145839e47fa890c08d22ad0b3e04682ce8937023c24d40af811202ba24ec08f0939128604784a084eb01a413a42b7811a0ada157c08d055d0ac604682b0856702341595119811a448215ac08d056905660338158814f022405340ad811202b20aac06702a9054e0338152a21b022c88c41878116061a0c2c08b0309062e045818a88e301ac238447380d611ca236c06b08d91d4e21991448e9b014c89e474780d24432061c315240501ee03d80c3212e431c4e8903f20061cec71d873f8df23d3238cc73f05491be6079811302c2064401e91e10ddb1b5441886f90269030e03d871901861bb47fe908521523afc04181c105fa0ec410482a90e8e1f5c38d9215248a1d32376c2f313a21bb47f98e991ff23f9404082bd04121d4a376c1c122f2498c3768e1aa3e747cc039526385e6019c104926302a945e604182f320fa384c80e8eb3076203bc0c9803b057a45e2929c20120be0a3485651c59b86065c6d540c380f6030c7fe90852152020c0e083b105fa082415487470fae1c6c0a8874da05e3cf43a0c083022606440ba415180ce07340a8801f021e499a061c71900f6030c7fc907d1c3607044e886eda04a0fc43768f328e6f163c01b46ed81de05840c891f323c11b5e1d7828d06ed11be3b083dd90221d32061c71900f6494c95180c31bda3f9477d83f1037603bc0b091e10dae207c39181ec8187019c1ee82f3010a08241d882a90e8220c43768743103e1cdc36b86bd0382018408991db032237f4077803d0186471400c8077097216c420c845708de41221eec2f3010a08241d882a90e82) (ReplayFast.packedGroup 6 0x1f6c26084bf21721aac85b42dd81de3fe404182f100c2022407d82dd0f963e9c0df815d0e7d1f2e0e7919a85bb1f2c25e806b2165079e16f82dd0d4504ce09980fb21b20a5c03d91f903ce37b477d80e30192032c10482ef0796058493b86d30db246648fd91dd0e4a098c8ea82a907de1a3c1a883b50ee21da41c2819d037207aa0f3c13301f647e486c807b1622079a921d1dd0da548e601a844e96230324588816102be466c77351f983323f92099d0d9052e01ec1e591f9247237b477d820905de058401e927724861b4c36a8fed233247ec8c3805504c6475415282a90d1e0ae48f58351014e0ed40c7877102661da40888384a47347e486c807b03ce2c440b0815f1ea63b9a588c28d24862c440c88f1aa3f3436410482ef052e01ec1e581991bda3f940e7840303fa063c77d919b007a3dc40ae8111248649dc36986d523f6461c15491eb026543661538ff2a0ef12fc83b81dd21b1436e28d814ea0ef12e426080e1062a436a3e5c4bf0f96077485b47cb8972130407083152171079e0cc82a703ce01ea20fc1b7235a1d120f3c7cb019203e407f8dc31c9e06440f3815b2336377a0f3c0c9019603cc0db806105de021487e83ed07de079c38f90770fb6194425f841ea1fb0dec1c68f271bbd41de06480cb05de1c9c38f875923f247723e5c7cb242a370c0ad8f531bbd382e91c83ec8f9748546e1819102261f2c7054429897e130420fce510d56394a0ccc2a704120bbc0cc80ef083e10a475382bd00760a9491586e7248d10a620f8199054e01ec21480cb021243f483b52478ff2152c04b50fd84120bbc9238ec7057a43f48fd82a4a48f073c10482ef0806477487e8e6d02ba466c74250fd8da61b7c07782bd00761fe404b91e300ee065c2768f5ea0ef03bc10482ef21fa41da90cc07300763b1a87ec1cf05de100c8ee86d321f94776104919923b7098c8b0c37b07d943f6077927700e600ec73650779d8e416615e803b20b13e162d892b11da510a603d81cf083e066415382091ec239b4214837b22f2460436d92771d8e05741c68e8488530a9c104819900f6073c7b0841f08523b1a7b0c0ef05de021415e803b243110a60e7840303fa06c41e283ae883f066403d841f08523c340ae8f8520723d4e1c687f183b2055a214c41f0332490c809805501de0a9c104806105de021403d8f0d022649dc01e86d30daa47ec8c382a505520ae409a818f02da029c3ed80ff209e130425f90530d56414220fc199054e01ec87e842901f603bc1e58f450226107c8ee9066885303ec0e7840303fa06a421480fb23b51fb68f880768853073c10482ef08521b4c8cc91fb04c60a941bd82bb1e3605740ab8f928853073c2b780ef07963d4c089803d02ba01dc7b0847d085211ec15d8f9320e60e3494544298412018417780850fe60a948f1874323ea1af4131857f08ae1a3c32885bd0fda1fc421486cf22c13d8620f90769ea703bc1048f1b1ebe0aec01f87f323c601dc2d8865108fa11ec7b08f531eb248f626f912ea437063c09a50fda47a491c02a90fd1e8a063c90d5247a47a419c921c0ef05de0aec8d5523d81f6073c20181fd031e2c4407d905f246307f490fc1a90d452c4658882bb1e36486e08986eda4ee00f437651ff8f921d6a588c0ef04120bbc8d582a51e361d0c8f89276833347fc0cc80e91b560a5c763419985de2c446d582bd0332487a705c28d1c152c4614b828f05de2c44763819920cd47fe8ff923101ee486c2b78e4ea4730c54356523180f60a9c1e5921b1b86044c20f921f9c160a34718441f84120184177808505761c0402487f3054a1d0c39691f50d7a08cc11782630afe0d2c34783f50f061f8440b841f0b2d486e07d9215809e01f2909c41b08d147768ee91da85cb037c1f642e185ca1a8417051ffa3fe37f28f1c2ef23c60a923e5c20905de0aec3e582a4a3ff0a5c81c51f3878206b28eec05501f60b740d480a6a3b7417c35147cb8e861bec3e5501d81f646a2793d1790e0e455a709c31507d91f2e02481348f831f043e5444187de0fb2153c441203a0a9c7938e12a3a347c40394f9d836e064401e91e09e4f3e7479346758d9e19d28e0c073237b1b648d6c72503d146ae101803f20b30a9492780729f3b03cc0c88161022600f4759c6ed00e5203e02282030e33025c90982a48e03021415d82030e31110603d87011d6603a415e81cf101e416479381970086025c37191f10882384c039815d211a3e748cdc38d02ad431e8c68072901f03a415e82ef0333011410182a524561b9c0cc47018e0201ec407908c885f10c42178682a12f070c3ed505f80aa0b7c8d4480f86f60e347ce8f27052e384c077815d007a1cee039918d22ad1c0684682a71c2603bc03d84030e023c9c20180fb039e0f2c0fe818f0e76055c7ce473b807a044c0df815d00e61b4c36a91a7230e05240a5813306961a441b383830e671d943ad470185de00fc15d8203054a1d0c396822f06c60eba153c297211902a6396874280f701ec05482a71ffa42a4863820905f20ec4379c37b0e010e8e0cb873a854f0a9c05486f3074642c4856902507e23fe43998e1b23363cca399ceb9204a0fc47fc8193235a0bc4382c0e9008a0b048de46f380f602a41d18ff9054e3ae437990b106f61c143998e1a8e7f203c93b473381d2070404182f100c2))) (q (q (ReplayFast.packedGroup 6 0x107c22f8fc308c111d601e81912381118603382f7041202140308f4d022600f403986d323321f6c35b91d509721064230847522013f0e17b8209010a01841d88ff90552063c3a191d9242247c48fa9225246601cc91a91d50972010422d85b120e244bc839471582260a9a1d1c3a31e89117e17b820908be3f0c1d88ff90552063c3a191f1246601cc7c9803b0e29117e17b90b7231e0dfc870811908be0a14837445f85ee463c1bf8209010a018401f92330da6469c8cc87db0d6e052c8ea84b90832117c2d892b122011c569088e84883f3ebc01c8715083e4362729c6450d5910a626684bf20161984803441f883e03240818107021637f47278e53036e0c1c17b808500c243f41f6837b22ae452c21486f0a1fb100471850bf88020fb220fc295083e394e6ef919b1c61107e7188401060e0bdc10480851d7237f485f841f054a0ae41a390fd07da077472891a5099a12fc72986611c9d42fe75c90bea387006c8ce519b83b20c1c200838d07d9450630791298c6e1822879c2f70412021403091cb23ea476a865c1c321e53ae60e78405060e0fb41bd8f268e2b3ebc17b80391d72040c07e81071bda38ec6fe8dab21960ec40c987149d7300e475c90d99bda42ce1488ffe9d733ebc17b803921663ae486590d9225238ec6fe83b10e2b1c540f4512985ee203c143829120cd4366048920a9d73082486c8eb91c760e8c6e14eb985ee203c89482f704120ec441882a9021e1d0c8fa919b1d72491286cc091031e065c8e290d905ee08241d882a90e8647d48cd9141081a3d128cdc291253645e2898c295007142ce8598faf041244c48a2ce3b1062044c6e1513fa3ea3ae2898c039052242cc7d790e10412434641881131e8942ce01c90b3217e43441488ec6a1b30a4487050d1831e477a859d0b3031e3ebc17b8209010a01848688e3b1b560ec40e0808905521d0c8ec91b5244a471c25c8ddf21af019c94750d19f5e0bdc104808500c200e403290d11d9e0ec40e082a90e8647648da9225238e12e474281cd10b20382868c2f70412480415c82a50e8646d41999141052243848e38fb8a16f07040df8fc2a167063c01c90b3217e482c0c790b6a19707040db903ea17f37f40c88dc2a16700e485990b981b607f285bc329240142ce195840d1d8e480471850a981ca421601d8072a0c70bec8e54ffd83ba0fb27fccff90da601cc002800710613fe61d882f9252e47ec7f9801305510b5e07e805505ae46a27f9c3b1038205d27d7c039052642327b0c30703ba4a02274c1dd09d102a610182a5015208ca79ec58b0c1518e620d8466813b18e407040398072027485f40c383b2019c0614f3382a63afe019846c9d730dec8bc4eb383d20264713c6e10e41027601c809d21591c6626e92b089d30c5489f42dd89ba11ca0ccc5870c1504ce37d86e2813b00e47ff813304120bc416e82bd054a48ac37380e9010a018401c8199036e064c7b0920f0e3202740238e3121ca4a3487884e923c51cfe0c981e885bb00e47ff80391d8e0664099803900f60b7471846f989ba11b216ec6f91e8901ee07c9214807301ec01c82dd210a3ff48548ebf1d7240bc7998e271e7a1cfc7594f339d7e421417b8ffd205e064c073880f0516418a407c2bf101d3ae67fe8ebf1d72389c79e81cf1d6605748cd8fae8e3300ec07287189d67065c089803b01ca3aca75cd0a905ee3afc145914520c6063c15f880f01d615bc86b42dd807204cc17882dd1d723fe474c82091df603cc0cd804305c93ae67f990b31d7242dc0b08f32a16f00ec0c981b701e6470285ac34d076542ce1788209216600ec7b050b38df239b27c2c15f0412018403986d3234e46643ed86b7100a475425c841908ca3e127f9cff3052e386a812c4b301313fce7f982971b56010c6e14ff384120bc47b082971b553d86079819305cb0af438c42dd82660bc401c807b05ba3fe474c8fe504120af407481cf054a1d0c91591f10dce0b946f6803b00ee1fe48f184ed1ec2042480342e5851645147f6818f101d0b7601c807b03323ae481281cf052e386c16e92a723363e9a16ec2971c3600ec07480730daa1b847998197012e0b048e142a7832e04d2099cff3054e41f201cc07b052e04cc8428ffd2152389c172902f0e7e0b7401c90d6a14713442364f9d86ce1d743c183f280731cfc07681b7010600e403986d5230e3cf40898191026900e607f82f70412018401c8041219646a415c82a50fe61d0c8ec85b123e24894898923508b6434239fc1611e790b7607681b701121cfc7d781d91e7a00f407681b701060bdc7ce807307de1b4c16e80cb23b91cfe08c80830e7e00fc14690628e7f0bdc104806100e61b4c8cc87db0d6e475425c84bd0832428a172cffd21521f2c7d78f3d02ba00f417246bf8296452c35f42e5810606fc39f8f2706f60b92851c5b125650b9620181cf214606a41729076a14703ec0fe5077962203ec27f4b118cc61a8a39fc40301f6073c04490d705bb03c417b806100e61b4c8ee87db01ae41da099c29700f604cc83e8e1b1e663fe4089803d05ba40940c8816121450b7616e90b501fe3fe4077808305e2018404481cf0f963e9c0df815d24ee1b4c3ed873f217213342b690b68e7f12e418a80e100d61aac85984c9216d0b760778ff901060bc403082dd204a06dc0b092770da6) (ReplayFast.packedGroup 6 0x26342ae891b209e41461db83b907960d4435886951201413e04380850ee21dcc41287ef0bea19ac824c69d135540fe3a782c6a073020c042900b8796402a809c083010a402e1db891aa0130d341dc500784220ac2801c087010a3f0a7ffc8250fed3fe6199840e9fdb134c27e80e09fcb021c04286150c1e26644d18fc38aee17d27dcc4db0c993ebe030879d239246047c9d1cb001e4a227c2c08901f603827b8c42b08d93d7e07f8f4580ae4672793c3b107c13b0607880e501de3b0278dc46924e201da418c1cb03ee20c2786c1d1021249fa40dc05f0a36206c8a6814e9dcf066c04b4ed58b1618121edc2f307e2483c3be83da9d73010423c84691d5b49c403a4ea786121984728c4d50c9938ee08f92449c4f022c2b0855d01c200940c34ddf83a6047c0c248318a7244323e5c0971c4e07a239bc1250309196e1f881bb23c111860e2837f0291116e07782f70412416220cc42b0df1066607580470966026a0b6c611033101e60c28189024e14f201cc03900f205b21d1c05723510546041806105fa07048c1407980f200e47d783a308c203b407880e5083215bc76a90f102a23f4c0ae8f5e82a3401c17b87cb02a244121d1c3a308b601e432d80388baf164439b45d18ba2175c34147438a12150a32dc2931e8a058481c43a380720e8c1498ffe874700e422d8faf074601e2317c65b068d0e8e2b7810705ee0a4c1d18307080a073c0fe818f0e863b1c0d8803b078e44ec1f6864f06f647748bc86df0da61cf404c80770fb243c4273862f0cbe43d23a1c743060e02247a684b90ac2432c18390f28e8720c47dc43a38526082487083a3052643840838ddf1c76036c3a14e3b852643846ef8209020e07f40c790d09bbf082417b83b105521d143bd81c107de0f6c1bd92991e8a07340ac8113003e499a418c15d1e891d0e17b820900c20ec40e0845f055212e43a1874523ea467c4188ddf039a07447e984bf1fa9377e04481fd01c2019c954483186fe45e222dc0391062116c01c8faf21660a1c08182f7052248549058dde906315bc4184e31860e0d1a6f6c6950d59377e763880f20cd20c601c8faf106244c4718483190620a446f64831881a3a9c083820900c20a4441881fd031e4514183919b1bbe06fc2b58e51097e43ca418c1b5039e074471d88311ca13a9e727829121e13a6621b84350d0520c625f845e8de7021417c919488bf021417c83b123f901e601c807902db0a4c85640b1a3164a2203cc16d08c203b407880791fca15bc803407982da1184072803900f20a4c763407982da11847d7803900f203b40588419852640e2058c0b501c602c47a28307039e02d420291dd007a044c37b921b01c602b416d82d90d4502c62028307039e477437b87cb016249b401e8113026902c675c8ee680f305b423080f101da3ebc10480b1016a018422f903f1e1a413c1d88113007a0aa43a191f123ea1af420c807923aa115c2d888312091117e0b6846101e202c405a80e31f5e00e422f82931e8a044c01e86f321c1102e20586a28de7082403083b105521d0c8f891f50d7a01e48ea841908ae16c441890ea82a308241d886f302a120c626892b088bf08248828f5f0762044c15488310e86063c8da91c71fa6117c87843fd87fa1a8a23ac2db2351118601c829508b70a4c71844298c7e1ab20b6c16d215a0a4c01c441f840248cc16bd18b04c505c61ab837082db3ebc01c841f02da05c416b8e9900760bdc10480730da647ec7b842d782e23ffc07e830705ee10041428fed24660b5c36981b523b90b5e18382f7010a01848d5923305721b4c1a387db23ba10a40ee900882e3116c0e181b705ee0824042806105ae11847539051007601cc369919923f6475415485b102e21adc355841920a616e438c904888c30b5c23a845b036a0c1c17b840508c10b5e23a845b05ae06dc0da830705ee48cc36991dd080a40e223ac45b036a0c1c17b840123ba1b4c9198073007a3c6a22dc4751d5a116a769c4bf0fb5116e22d92190db21c94763873f20713ab623a845b060e0bdc20281cf08c34774369921888b7466c769828504120bdc22d82a51e4e3ab436c8725202611840f44f2785ee021401f82bf1d0a3a9c08c8f849d5b48cc039803b1d593b4e8cd8401060e0bdc0e791dd07da0a14369837b24663c9c7c944759da60a4c81c84751e893d3603381d901c13c6e1428f1a9da70c1c17b8405039e490c919829305af0b5c833416d883e3ebc01c816d20063b4c7e18ff91e9a1b4a7fcd0851d313f0e20f816d00723ebc7698e9905ee082422d8f71854a0afc7f682851ffd3b4e8018ed31e9a1b4c039803d1df53d3617b8209233247ec8bc83d905513b4e8018ed31fca3ffc17b82091e9a3dc436986d9233247ec392917924820aa27b8d233050a3fb27a6c0fd05ee063c9088fed23560ae40564407880e1a8a769d00305ee49647b881cd1df600f403986d3233245e4768c37b02ad3b3e01d847d096601d438ad21d01311186756819320250e8e1d18ec688bf073420681fc82db107c7d7845f03820bdc1048f4d022600f403986d30daa47ec8c382a902da04d222fcfaf083e0bdc104845f08b60aa41d88ecf007601cc36a91870e2a3d3222dc2f7010a01843a191d923e247d49128073246a475425c80410076116c2d88ed1225e3b4a22fc0391f5e)) (q (ReplayFast.packedGroup 6 0x3b6c12c88fd076208a4755486988061034044808d10d2231442b812f1cc2025447b486981120234045886902de3ad44328e61058221b2432c74310ca04bc46f486d91e23cbc789837f04ee3c72434ce8f1ed23fd47fb837f05823fbc13b8fe890970224046808b10fa21ec1a8884b10d20ee47478ff50ee20b048ac920690d30ae4047801d011a00b41508e9111363bc40b682589097212c047808d111a051443682a10762226c0b6886890db023c046808b1f4e15ac2a08fa90a66223a434c87b0572022400e808d005a096444982291d564172429c3ad01264974047808d10a621f443d88690542226c0b6889304524814903486990f621a4902915090d3212c062801d011a21a47bc8145111921a60ad816100fa374a429c01d075a0ae492e808f01120234016808b1d3e0a844d08edb1dc239d4744815b10da214c0b6825910d208a474549a1875a05bc3a188df02de007474f82a10572023c044808d005a2684432816d025e09644c582291de73bf40c98e5c9dc30af415f819b1fba0a147eb4edb8112022c72c82bd057e3bcc1428eec9d2b39d4746837f1d293b66044808b25363a8a75ac089011a3ad40cb8f2a9daf208c3ae92069d23022404582bf05763a42755ceab057a418274fc08d1fb63a7c0c981971e013a7e7ed8089011a39840c88e9e93434a2c44d48f191e226842018ee093433b5c72b81931db123c676d83b11dad20663488818812724840498489113e05bc4cb8743811e022c3a148478542122c8588fa706fe41f2244c3c103f2498a0d7c5770542122c2fa40938112022c049889f07820eb44788847091222fc0d7808f011202340458ef1045226840b689b105423a3c1608ff49de30224046808b1d163fa415e8fea908f0eb447883c1043e0a148f583cb241112261e08089011a022c17081af881a06ba049c09309120224046808b075a21cc478812f1cb23bb415f8ef089130224046808b050a0eb443988f1025e396477982bd1de1024e4838351117e4a941eb83d9117e022404692a310e622fc1df884707de023c044807f011a022c142824505ce23c4309812f136225ec72c8efb1de6024c2449176a5374a6c1bf8ed71ece066c73a52a5811202341da877122b20ccc170821f240e0eb447852a386660b8294fc5c30d054a6e044808b1fb23bbc0cd8e8ca5331b2c32952938c2e0b9a947c2a1077217c43b9c7ef0ee53f6e044808d01163a3c7ed819b1de14a2e0b78990a253023c0469128a50f15dc2cc4ea38112022c367cea30d9d4976067802b02b1160e2c186c09e0f1a2c1c24ea3a4ba3c1c0cb8ea29def1dbc3b346cf9dee3f821c2c3850d3a1b3c4165283807601d490e87f8a4fb1a2c1a883690e671ccc1c252678d160d441e69162a4c7022404581aea09f0efc82752618c6e19a277bcef703363a5292ec1910326399a92bc21904361a0a929c0ab078e46723cbc4c3084611ac3cb8490a4a3018410086b6a49f131c21185b908d5493608c8798a48f021c26287daa48b0bf40e491caa4870804117524181fa0b348d4521983aa061290ac1072423073c070501182160424808520b820e47f60e880e0a3f3137c23942cb86060b2c8f1c211055d478681b90bd21be477e0e7830723bb10141f651db881a100c86251d1823206fc02f9225239647b435d91f508c609aa8e3c3f50f061e143ae9113904a444a8e2c05100f946ee2bb911ea357167c8d2d11d0d35466e2bb859ca32b12a42528e68a31719548c1c6cb105145964809116a28b15d42be8c609d5b3ab4233513b821203ec7375131807612a404c51058a6612320bac1bf023205d2880d1d10dc543f6046830d01c143d608881191cb143ae0929172a1c31aec36a479980be1e6286cc059006d434634b8682a1970bbc19191bb054542de177820305760a92859c651064d42b60e9811f02b1402e26b900aa10b0d5c838c3c506e541be0ea830d07d9416616d80fd2351414e2ba8598a09f0ccc20b4371848a0dc281cc60f0d45402e21992b09fcb165c3f187f68f63400c3d884b6934f1d8c1b349a38a1214524ccc081010a419a4c6c3bd049a0de24b5c3bd0d4524be1ab837491cb1dc48ac9150916f161c302489583f210423d8c7dd0f6121161a084168f8f10fc2cb47c58a1214f23bad05320b226342ae88450f8e1dd4041808512d61f1480592a08f8b22dc42287c507ba269c351906f0a96225245bc8450f8e1dd43e287ef07ba020404286a11fca269c82789a30c22184c4cc88b7058e0b141148317063e239449783ad2072103a828c6790a790cf604380850be50cb6196833ca09341cc2b850138c8218fc070907309fa15c24d5c64101c12616344891b8d3a24068b283f4908b41c4824898512361ab431f86410d620f2c422807f20e615c427e89ab01c2404c1f59051120141ce0fb81f101c1246e4d58695120219ec824891b20e322542a5896a92370204042905112361a8c30a86171fca266445b87fb0e9e0b1c10f822906ee239248dc3c1202624bc1e6891aa0a31dc44129116a09326140418085123641444c29053134e41644c6896b0a1214f42a588950ee21dcc41283dd20de412435185f70d5941263429048a0df020404283c1078e24bc45b9067863e0b1282cc54712d5261604180870a9e15744c689850a0614d2829c9a3209f25ac04180850a8e) (q (ReplayFast.packedGroup 6 0x98a973c0c700d6006c04080831cd63be4972c1a3233944fe034806b1e4a0bc41498f3a9eb3036403580871f523d62798c2a1221d083676f811b00d6019496f86a30ade03540638067004a006c6e08ee51e16071c0af9253041a0614032806b1b82019c772815f01da01a479280d7004e063c1e383c1078a07a415783af0e4644fc79852e3a5ae11fa76fd2e3023601ac0338f431dbe146c972856f1e094b960338edf00ca36ec0af8860a5c701ac0328dbb1e8611ec7a34dc981de0bc43ed87990da60014039498380ca01a46db806b1b8200a400d865d089e37242f085b913054b86104917c90db21b42cf51d585ee475296fc0d9018e4b1c27f4deb830a37aa96dc0c70036494c05591e58c2e1a8a883d1f52511410e06b8065004e0ae415790431b3e0aec6d050e98d16433e8f2915ca0870af41608e04a083393c2568dac9ecb180415b4f6381b2031c33184fe9ebb410423d90429eaf441c2b790449e230a4c8674f0fa37a48ca28cd0e70ad243a208dc11b00d601946e085191eb63d740338ee50ad6371e785815f0b774aac014801b089e217c27685e710dd1466035811b0ad23d72106c06b1df23c2c0d5820d1cd5046e08d847908f6019c6e385690ad63c3c076907d00d23ca40338ee910c220dc438845d0a32147c22c8699104204742dd82ff05fa3d943558f4e9dd72c4427f4dc780ce3d8c7758f570ade3c446e1c0d9018e00a400d84ff089e1784435459ba31a2012106c1931091046e0328dc700ca01a46db80671b5e36ec06c856b1b6606e42b48dc5255612f423b80f50236117428c851f041a166c2dd80870106370c6d8899f8a763ea22cdc06500d236dc17882931b71083603280691b6e0804106811d1b6a1f7c41085ab0b361a644cf45bb837245f208ec20d04161f2208dc06500d236dc0338daf00b621044c4842525b60bf41bf91cb23da472400a811b023a11ac2dd85b725b94b6e03292db1b9110962dc82ff239647242358015084e10948f6838106fa4b7634c87c910414b6e3558dbca5b31a7c24292d78f4a20aa41ac08310694b5617e9258a5a71d741b552d1a1da4b3e23c90e6a387031c8e14133833604ca7f1d2cf1fc6065c75252cf8336064474b52cd8ce619b429052cb80d6019c7c1815d1e154b261008ff6a58f00a400d8615089d4996932848ca58b009406a9172a573036401492b8a587108c24652c1837e49324b4c96108ba25a295fc5750b2d1036206869ea57b4af46d98d97032636c295ed2bd1b3a065c6f252bd833606446cd52bb8b4e113a099c099026604d295cc60f09394ade4208798a56b438c7174f1b802e001c78d52b3877e0cec20b52af88fa3f1a956c0651c594aae03592ab08f611f47a852ab80d60194954cdc108ee36fa931c06700ca498a09ec141027a464a871c47b08fa438a953c619229d4a9630c86a2a54748cc36982610fb53e761a58f9c9d73106c75c529ba3fe0d9a949c8c520a5498e90492631b76019c032928b82b6375a931c067241201946fb5209a412057c0b08edea4133c140ae8f7ca40b09ac383814ea2c705747dd4f1182ba057c788512980ce01946f18e0102b6371a7a4ce351f7a05747a450b18eba0da283ec15f02c23ba2435c86b10ba1174430506180d2019c1f1839aa0bb1b643cd847b08ce002403a4ff785e245f235cc6b925113fd60df81c122c53fbe09281ac9fd7074c0a94fe984023f9617f92888fdb13cc3f687b89fbb45249584fdb89be4ac27d4c42d09353e9e34a86ae9ef30bd407491ca8a7314e48b94f698a6605ea79ec1c906020f82797c1bf0232053a780c05f038e483a21dc43b0d053bee29d91329deb0bdc1354ef192021a7a770c3c703653b6e26d85fd087612726b1c6870d121a146b78edb1ac6157435886ad079618743218ca51ae61424336866b0a7e14f40b58487076a1dcc2f74edb8d12151c69d4ed98fba1d6a75ac06702a600ac0704eab90461f842cb4ea38c7a3a7e34986ac9d2315dc2cb4e8f8d2a0f8c3584e89888a165a4d3c6a1241126860e790fc92cb15dc7f285ee92070d6c1bb48fd8c3e15f42f748f780ae02ba479c08f011a3cf2478ce0d211211e484548e9a0f642342f6909291c71f8c40648c98aee1664462c9a70fd122a6044808d0c32094c17448a3848a0de2058c0b100ed1dae349876a91370f2c357488f85823ada446c77107692226276865290ff21fc74384a51d0121fe25484ad1f9521ee244887b0e8621fa43dc743111e151c44448778c3a1aca429c60f2251213e30a86a290973c1477a81931cc91036411875d22a1024e049840d10a621ec4548489075a228c4278351109621da43dc33310f521fe2a5854912c921f674f8ea307623b6243dc3bf0112023417382e10c26186410f83ad10f61a7441187e10eba481c474928711c521ee335868b118a23f4903859910db1f943b0485390a6024a434c24905c121961df8089011a0cec9494859869604bc1b448578112022c0d8440d81261034429c8f3075a2164464834b091221fc425c12f240a0da2206c489081918c626386310faa483a206c3ad057249740478089003a0234016808b10a61034201884b10d20a8442b88651d223bc413b82591d2a05b404a896e90cb02240b783b110ca399c15e8f3690af0a8415c808f01120074046802d118a215c481812f02da) (ReplayFast.packedGroup 6 0x35c06a883f88060fb23d0c06b00ce215420f826307560ea47c8801310b6214423091c68daf04741c0806b0c5e15bc438843f052601a484f90d308fe0bc407787a310520a3434c90750d16107a317c11d00d6046c1c0856f0c5e0574149803d01aa031c36b86a3081207f42fd83c5034a3b041d7885f06f61cec80284b51d2d1b5e08e811b070215bc317815d0dae07e442485150a12152443146d78d420e0408e811b0ade18bc0ae8871022200f406a80c703fa063c34f88210f7a04d428a86f70a021a0443091a70d1214840e3814906f61b5a376c31f07f118be0358067255e3f3a2fdc0d5018e48c21c0c06b0bf640dc1c082932059145e063801b23510e0608d806b0bf6047406a80250c5e063c28b811b023a17ec1c0862f80d6019c7c18111259601a4376901a8bf7046c08e803d00d601a403381610c5e17ec3d080bd037206ec7cd8fad24ee1b4c36a9199230e04d4009811504c63c1c43847a1823a046c0b080ed007a47022fdc62f023a03b408d803d00d6019c14985fb1f6d18be08d819b031e01ac0638067003618bc8ce8e828c5f063c08d819b00d6031c034801b0c5e4674758462f8372046c0c78025023a18bc0cd816101da01ac8e18ec505261e8492c92191d991e86035802505e20bf490c90c48c5f063c03580c7003646747f145fb83723d4228ec0d5004a069c0c24517830a3f8a1c0c18f2385047603580650236019c7178ddd022204741c08dfb02b606e40a591b50e46145c72485fb01ce14722fdc06500d6019c6ee81b902b607a40cd851d9b5e36a228bc06500d6019c6ee81b90222056c0a591b50e46031c00d80f51e7510860cd80e701310e06032806b0ade15ac7248e4b10820e041498e248703019403580671bba071c25f80691c22016c17880f71b690a9e02182a686fb1bec38b411d80ca01ac1c08e490236019c6ee80691c2238bc06c8029003604740a2815b028637ec2b58e4b097e0df435184210c32185c309844f093a38fc723883f094a0a4c2f489711c4a16c427882f12345108625f806900d6019470880d7018e108428b82f105fa0bfc71291db0c5e393228bc51700d201ac0328e1101ae016c01391cb23ea45e41578e188a2f035c0358065004e02140438e191c8e17ec1584421818e01ac032801b01d646a46d4437d80d201ac0328e1101ae0354063805b004e10240fe81a9078e36a4157808101d647dc70c411d80ca01ac1c08e4900ce37743d0856b1c96071c28e8517097e21c441b8ee900ca01ac724811b00ce377408880691c2238bc02d804b0d320a4c4108e25023a0bc407b91cb235e1af41be84210f911e8608d806500d638bc6fd83811c9203d43d086a310be13b443792c7257238fc2528e468f43019403580671bba06e408880691c22035c06a805b0f4207a439191b5102211841bd8e3907f60fb23d0c0d500d60194012818f032237aa2dac19b1d650e0606c80c7070213fa099c04301ce04ca1c0c11b00ca01ac0338ddd0ade37ec27280691c22199c32e8e251c9a3d0c1be83810ad2120c72587a10f46145c40b88291d4616d434c89a89e87019403580671bba031c02d801b02b606e40798811236a1c8c79dc1e9031e066c8ce8da89e7319f428a4ee98d324b5c2404dc180d601946d9cdf91bfe11dc6fd4dad88ee3852203cdad08ee369a106c08100b60bc4074904322ed046e203820d02360194774856f1b65155e2ab808105e203a437a411b880e019408d8dba9b6f48646f3411b880e01ac032811b1b8136be06c80c725b613fa08dc11b0a9e077c10684070ae236dc6d784249e4b019c0328ddb1dd711dc6f04ee980ca4aac6e24dbfa306194a6dac6f50aaf1f5c2ab4db181b2031c03380651bb611dc7758de09b5f019c0328daf051a146c2a781df0ae213240de80c70036494c6d8829300ca36e26d8c06501e60bc48218dbf01aa019402d8025083622cc1e381851b6a365c6d88201009a02048e8813d249936de203806900ca36da212c0d9018e3baa203c06b00d210947928425023601ac79c8ee90ade3d640de8f4301da035c06a806b00ce3b9489f86a302be3d6c20383fb1e763d547a54f5b85263cec401925906f60fb47a54f5980d63c2a774cee908fa10940358f5a9eab0dfc4014f5182be470279ccee908fa10940358f631eb53c66369807290870b0404d483f9086111441f4ee9884a08340358f509dbf1e8c4388dc790521a7a4c1c293219916ee1bd91a2884b046c106847908f6019c771851b09920364063806900ce016c7aa8ee31e4613fc0e3856f0cce4b6c7848f391cd2057c0408dc8841b00a400d844f0236083426480d9018e01a4033805b0b7611ec2f384ff1dd23ca40e3851b1082262443089870d3e01c44148425253116ee032820d0236153c0338daf0a36371c4c185bb0ae1371e4b080d9018e019427f898709da3712388c06700ca06f40e38dcc8b77077c430898902d21c44416869e841b3b7c08d806b041a3d6c03580651b8244fc0338ee5038e12fc07880691e4a016c014801b0b763d648e5872d23ea113c2ca85ab1e3200fc10082351066098c1b18f0b06f60dfc1d784031e9516ee03580651b82019c7728dc70a5201ac0328dc1227e019c77281c7097e03c402d92e723961bd48fa87d70aa601ac0338ee500d23c94014801b0b761c4c0a28f190402))))) (q (q (q (ReplayFast.packedGroup 6 0x216c106815b10e24b6410680ed023600f40ad8871106e10fc088811d00b6218443584550a3e1a6441187e100e6178c36988670d6e15ec2cb420d825a046c08e885b11b6155c21f820d1dbe1212106c11b023a04b442d88db0aae370c10648db825a216c08e811b0ade0a3446d815d106e00f408880690ad6218422a851b214a41e492886d324ee0a4c86e48db8ade216c21f811d00ca12143d188290ad6395428d869f1311155e032815d1bfe09941498d9d1bea01940348df300b615a489481c70992146c2ab48638a7e128a22cc15b05e211622dac0430b69216e08e80290036113c2f385e312d213b44c3845d134921562ae857088b303d40dc811100b61164428c19d03d121068c09288907314ec0c34811837203cc3cc47a18106020404280d701aa019401280270e5a366c6d082af078e0612396c0c70036494a317c37b20dd1166391871f236a1f6c22c814a8a3b01a40328dad1c1d0e060dc8111070246d439181e903360a4c75e451981da099486383818dae3c4212ec1b901da044493b82f10da647c48d39199100a117422c8f92841b11e423d803d022201ac034805b1eba407c12e8ea901020394146901504020834919845521c1097612e828d20290976034901f007a0e02106c2010102039491986d3234e4664928814b08ae02f4944412d823604b49318065023a019c1068dd708f615bc8b1420d823604b4931811d00ca057412e820d0a36147212ec065025a498c08e92ad08ee15bc719420d80ca04b408d815d24c60354063856f1c660974704820d03fa15ac03280d901ae00a400d8027089e144c2d389610d4606a40d283c71b4a14fc45982af0952126c15f8e1a841b0fbc032812d02360574931856f1c66097408e84bd00d238342b581f91c6a470c0e38da50a32102c1068e1e8a331a841bc888b025e236a12ec02900361c4a096c065025a046c0338dd702221464719811d097a11dc716872d038e146c3d08e1f0c5e1c0c8c3825d01aa031c014801b089e169c2d5840b1c12012493681348f4301940338dd700d2383417880f7256d1cb612e812d00ca1472317c25d025a019408e811b00ce375c08886d70a3b15ac71a425d825a019428c8e33023a12f408d80671bae044406b80d5018e016c6fb8837037203d428e91b51022052c22a851b1c6a0974378872503d2063c0c88e271bcd097641b806500ce375c08880691c1a016c178825d1c3e1af402482891c11147603280671bae06e40348e0d00b6009439191cb03d20bf40c781911b6e38aa28cc06500ce04b46eb811d10c2146c2b48e3484cb4b7c063801b24a61a8a096c12d01da03bc072811d08f614648608ebb04ca40a228cc0d9018e146433384fe8a3301ac08e847b25a204b40728ec90236019c7dd811100d2423c01e828920d20e0610080c70052006c22791a90c5e165415c86ff054f1cc4119412d823600f403986d5025a046c08e847b00ce3eec0889187007a0354012862f1d9204d4153818f030a4002096c12d0ade146408d8067106e1b4c8d386d5023a11ec01e806900b640ec7dd908f102206e4088814b08aa11641c086ba8a334b7c36c87250236019c2b486a30a323df47de81bd03d2066c0c88e7f0a3a3daa28cc11b106e1b4c8d3811d0222146481e86d7838e146c0a545198236044436991a70daa00f408e806900b6201440881b908aa146c22c86bb21220e0612e87da825b1b4c8d3811d08f611e408d806721ce3ed4088856f0a3240d428d8804823b046c033806b025a3edc08e815d070200f42b790ed01e23c64096811d0236019c0358fb702ba04441c0856f21da03c42b590ef038e12fc36b83cb03be469c0a4837b23c201ac034908b00ca016c013831705e21f6c042808121563b1414c82d122411b5e033806b1f6e01a4845805b0736437c17e837f107246ba317c0c70036486c8ce426581b2031c00d925320ed04b6317811b023a0e04149803d00d6019c2b7828d025a05740388fcf1f5a3e4436b8fc10e5a3a0c8e182650346044c7b7472d80ce01ac034815d1f3600f402d808105821c6c097856b24863f4439684bf24891c6e160820105e21c1411a83ef0dc61cb48fa924304c60d8c1bd83ae84cb019c03580691f360bc42b78fcf018e016c00d91c303461e847b7871b233e020c0e087590de213ac13247a180ce01ac0348f9b05e2036406b805b004e063c0d18f6f010607047f981771f4a14a47d482af1f9a0ae416a84bb22ee0fbc2fd46d780ce01ac0348f9b051a3e4410082f101aa031c014801b080621040fe837b031e098c39a86e1046a3a0c95d85fa846b0b0404b412d823a046c1c0829300d600f403386d701e201cc36991a7046a04b47d6811108c24314420856b06f64354273c1c7029108d60358293007a01a40338f9b21060444033806b00d23e6c078883700b601cc36991a7046a425417981c50fb6139c42f423580ce01ac0348f9b10820dec2b58149038e4282096c0f110e220dc0ef803d00d6019c17892770da61b5436d91a723321cac3ac828d0f420dec3458699105220b43f58789108221441009289025a3f0408892510afe16f41fa90b2825b46641788201251220dc035806700b60dfc42a85bd0afe15d49288233046a044c160812d1ede3a0c0d1884890ab42cc26083d50fb5214603580671f2241b408884609083) (ReplayFast.packedGroup 6 0x447a347c34b0d1e1f22704c341081d38061148de39bc6445a6ffc3410cd137f6272861d0cd137ee02a80ae9bf308a46f9c34b06cd10ee21c843a9bdf19e429f4ded80aa467241bc8371f8537ae011919c9bd318741e586b29bcf133c26d86689bcb133c24e4de3869645b26f0c65d0d59374e34f88230eba45441b4834b182d36666cc869c9ba319c42fa4dcf87560e6a6e6c3cd22c9372e02d895c9247016c491495580b62552404d2210d391f763ee8808865b0cb43344dc389ca194a6e0c57d0d0e4b726dbd15f216936d634985de9b63187442d4daf8d0e20dc47e4dad83a6047c0c34da9a2da1a7a6cec8250d3d366e411869e9b334b4c41149a9a012457c90349a588ba16f24c6c70f0fee17d24c4c577102d261e12a85ae9307072c0704971867619a24b4c76f221d233602d88cc92c3016c44148ef842e0c2c15b47ed81e21fb2389c0590e251f2e07387ca85cb03a417246f383821bca22fc1c108bd046e079811a8b6b039c2da48e781e2417246dc0811ef1235603092449037071c40d48cf85f23c9a361c0f10d85210e0228842916f070c7b448b381d64092454c307242922660218ee6912303ac767482781ea209a40fc4c3103d205601d881488af12ec22b483983ae20e2210c0430841222e08f8fea90f303fc9294875875a263223ac0ff08e91fe607287f890df184445b451f83ae147a167c30d059d21ae1e188a890cf0c2c88c474b8102021444c88750e962242426d1d310271274284842d0a291fee3f189188aaf16e42ab47e38106021480447b184520b1a3a7c74f116a184445c474f8c32184c4cd474ba00608a481f87fa8963233c3a588eb0962021c04088d509da1d3c465831f1142186430988e111ce11143d8474f91aa152c43c84b1062e269c3a783e30ee2230c412911711dd1d3e041808507960edc463474b8c1e239c30a88e120061fdc3f1857711aa165c22288ce8963020404284b111d6185c30786151142239c47090030ff61d3c16244b18e96239c40987750962400c2f188e089631fd440587fb0e9e1fdc3f1874b11ce020404282c51142186447088d50aee165c258865690271d2c47380870c3e213447e474b8102021430988a1058a235430888e10e961d3c41287e3102623bc32b84b10b2e19ac34c486187c63e9a42dc3cb1f4d21363fa880b0ca920de7ff869c8f43195c396d1830d3d1c468c680748d7303fc05645fb89b60c3c300864c8aaf3c6c35c453984123bd228fc1270a71147610082fd04c51466284853e8a2f42f486084598856428a22bc41d094a1232212c5c91fb5101e6f683ec87030f1c8f242d3841e09d2132c72b0e69097602b80a6846b014c03e420da29e07f2096c6870aea3aac34d411d8b723f9208dc19b0469016e106812d023a046c12e82d3084a11e401e85690ade035c06a806900ce016c05e80b304ca05840dd81bd1f8a3e8414683fb07da3e5c1bd841e84cb02cc03380d500d200947c08f771f120994149828d038639dc7bd8f751ece06140c7871a80b711e401e85690ade019c034805b07023e047bb8f8904ca0a4c2648e771ef6020407282f1244a1f6c370872b0da601cc1468f7504020b0411a812f045d0e0623c81610702031c033801b24a6370c740438182c203b401e819b23810b4e12e806700ca083408e82d30d461cb43d08d9900ce0194106825d023a04b42b785691bc61c442648dcd0236010c073819b00ca019c0348dd100b60a4c6ea82f1244a1b8411a828d1b9d0b4e35092df1b610976106811d0052006c12e92bb00ce083403283811bc204b408e811b0526375407b80691ba20bc425e80d5018e009435182d3080e453c1e383c303fa06141d78dcd1b960dec0c881b7234611744454407841a0e0408e806700ca3784096811b052637540348dd1051a373c10086a305a6012407b84bd00b6145c6cc82c1117a213420388b285a7035c0338065004e02140408dd31b320b4c157440785e2117422a86891fee4a2434c8735104220ac35d87bd0d9a045c0b381bd0a450e0608e820d04ba019c096811b007a11ec1c08f8720fa03b4106811d00ce11ec0968871080e0a4c7d84407906e0834033811d08f601a47cf811b007a04b402d82f124ee1b4c14691991f2a080420f92890d16115c2db86990d6e208c08b8115102d0e06033802900360a347ca82931f624aec077806700d23e7c06a80c70d4610240fe85fb031e1c6c743425d80ce3c9423c847b1f95083608e806b041a101c23c847b070209747ae856b0a3a3d5a12ec12d023a101c23c847b041a0e04034909b0236057402d825d13050e062b7811b080e057441b811d08f200f41068111025a01a402d856908b203b428e909d04ba14641c0451d8236101c0ae811d0a36218222cc06900b6411480c81c70992146c1498dc92055101e08d811d041a11640ad80650a2a142428e8dc10ad6147c23b8e450a3625f423b80d9018e0194014801b12c2126c72084a90a66101c9728de88a3f15ac06c80d500ca00a40128e551c86146c4be89610936393c29984ad1bde101c0d181868a3b036403280290ade15a4700851b12fa4b146f28533093637f222cc871106e083408e811b00d601a4032886110d6146c28f85150d3219e433e88290bbe1b2c30e863d10de194c32a84e508ee147472284590ad637e2106c11b087e)) (q (ReplayFast.packedGroup 6 0x45da86fd08b06fe437a980c15702aa032497fc01f00f94bf6008801722f94ae630892b8a5f7133431952f980be01841c352f785c24bd603d8298a4e7185c93952f38aba14fa978c31305a54bbe02c8258a5db136424d48e389da111432988e30b2d4bae2528652a5c74b8c34c52e9893214f2973c3a722cd4b7e07b84bf22ed4b761df833b08254b6e02c9036a5b314cc7f851b78396022c08491b6a5af072c0c244f581ee13d2924c05d24914b4e2e7912ea5a300f4089819101da44660bb911900e949fe082806503ba49fa965c4c30846119a962c113036e05da10dc2b3055e086c30252c187fe1a8a86dc1c721b54aee07f84cf233a008c24d4edd82c2057c76e52b98b0e181a93bd2770f054ade31b8606a55f0e8c0d952ad8c2e453a955c0ef00ed41861d59060a5470f0481c529b879a49b294cc1110a0e148a945c601093949de3b7926ca4df0d2c8f0526d869a0ed28c1d1830d3549661a687c8a4a70d3474187c8a1c3438403b52518a360012926c351079a0e0a922c61924873ce42d75231861e488692b82b68237010c08d48cf8382233a62cc15b18b146be1e283789f5b0ef47d6484381d2210a44cc0e711311c6e072871a9feb0184951413d80be04f2318c0870c613c3e02f91ae9d5b06dc7fa43db83760f6a637c0ed1e1d31660dc90b298a311f4020807491cf01cc0039288800b057c473847b2296201400a80051d590cae19c832b01c124064808c5110aa3162628cc510cba4882628d2210c3a31b462884e518de194c8c1911aa443314461b84e518de15a43568e9f0cf2319c88d88290f4648821b8c3c306e148867229108a4371a4c32586ae9d4f3a9c35952158c3a194a904c3c30d45476e2b18570920331bc48092090d62476c1e58c2703be3bc22cfc21f0b3d48262ae8c5998b2151c62251f783f6470a480c6850d26319c63791f718da2404628856b0d6630dc30e8e1b0bce45128fbcc6f23b6309c3498c670d0a077c34d8823105a1f843ae87890dda2cd48fb86a3078e0f0c54f8c17174e45440978a0492030f2c63791db184e1a4c63381df120245c28fbc61918c245146228e89186d0fde18f83f6a3cb0d348f0c12f22dd26ae31f89aaa3b707e454f91d18a9631128e3c3092415470e1f383e501c147061f286af0612269a8d2c1fb0825462602b81aaa30f181c43385dea2db0e7c13b83a4a2c719e433d8128a2bf0f040fc8844a29340dc2a1513f854242d26eac16102b63752894c67f0cee0e7a88ec26d043944668cb86d48bb3176434150ef878207e40d95045889a411286ec5090a1a45ca86ac1cb22e537de0e781aa85870a841614dbba41237dc9458dba9f833f045b94ed99db217c2860c2bb07e5429e225850b0a29416e90382bb2169223e853888f20b540de04790c08303060481b50d386060aba868c2a1076522ce02388b2a19b084415a50c783aa45ca860c42d006d379e2168de7093542ce088814aa1570cec17550a597722c8a21cc4390935083e28a86790d02143488a820f21430e841ce909d83b2054a3afc75f06cd05f60be81ad039a04a284ac51b258138a671490cd08f2434a841c53d0a7e12740c09148a0fb05fc29f5079a0ba0dca83bc03d00e941d61d0906d82461a0a5dccbb905423022834c60b0c760aba82ec35906b600da822c3c5089640fa821c35d06be00da6e4c0611b9140fe481837706b200da740c75d1d0140f62769108a0770d7c1ce445f8412117a770d07301c2028e0518ee0a06f144429f4fcb8c26453a7e3c50f093921b643683669bb73f2c6ed847b1f8d40d66608c1b028a286a816cc27144a0514671502b96b2151c5ae50259a0e151c68e501da03a151c5ae8e01186140765ac8e011859406e5e68547179140662bb8e88a02b2dbc2a38b84a00b2e1c2a38b70a0032fdc7fbc54717c522b602d88ac9fe7151c5fa4feb81fe0e8a529ca530a8e29127f2cb93045230127e2cd870a8e35627e0c54717113ef625287ec9f6b10ac2384fb18aee17ba7d6c3ad10893e9630d896a9f4308a47cecda90ce2371a4d2c61f13493e6e90b84f69f2f15843594f95a0261ab27c9c3cb1e0d3e462a786b29b8f371c2cc48c5918a466a7c4c23b049600da41bc487106d3e1e2a38d4e9f07485c2794dc78fca371a7c0cf810d3d38ae3458e2a9f0344749434f7d888a04b27bcc4871f853dde1a5929a9eeb0d2c348870e9edf05ac0d64f6b8aee17c2464c22911913da693786569ec70c7c8888f5b9e860fca386c75d0e1900663eb80189eb31f9c3d284849eaf3a649584ecf8d123b3a7a8c54f0a453d0e36587869e771a4c3574f279e22015c0d84f25863e195278cc4d909393c460d6901d036116162c290d09deb0c7c3644ee784b60d2c34583829dbf16e47fb4ecf8afa187c70d485d80b62172766c4d91d2d3b062be861f0be13af63458689173d16262c4821c9d771a2c3448c1e9d670c7c1f94eb186060ac2755c135231207a274bc42d09393a1e14485ae9d07140428a4e8186920d9a73bc82909da4a6272ac61d0ca9393e21684a09c9b0c7c1148f9c9c9708a45c14825904a45c2724c57d1c35391e0a28fb69c8b10fc28a4e3f97ba152c5444e358a12016428a49718c2e25c2364c6c90d3538be8d28e909c570d2c96e4e1b88ba386c34e4e278f1a208270dc8290fd616f270cc5750d0e) (q (ReplayFast.packedGroup 6 0x365aa01c759064d500617a93eaa7ff114c72c53fda46639729fdc27b1cc94fe69f9922ea7ef03c492453f583b205629f9c03f27b14fc617983011cc639cc08584d524bd4fbe08390d6a7db12ec20e848ea7d709f473153e984fe39929f3ce63240b0a4c732426b876205ea009c1c500be0dfc90291cb23da47d4009826aa40b00340079204a2a7194407b82ed06220c3472f8e61275639748ea915327753cbe13587071e5d4f9628d93e38d5639c2836c12120d94f863558e72a7bf057c9e3444185de0aec220933aa7bb146c9e35223897e488a192c65106494f6e85f8e64a7b3399413b8e5ca7af17ac15b428b851639729eac065020603829e9c47b27a315a473753cd831e06129cdc1bb05e61f6a9a0c5fb268219740865395897a12ec2608e6b24b739b473991958b92402a86cc2f105ee398c92d8e609c7710bc86c415184020bc425e806301ee033427084db1ce239b404381511cb606f43ed87b51c7611dc11a8e689c7712f427982352329054604384bd00c64ef40a8879d239246048e58263038e070c1bd8e571c7639629b3d3bd00c6398c07b803f00ee1b4c8cc93671cbe0bc410093a704c639cc1bd84e109b639c47369247038e070c9cd8e56a6cf4ef473180f7007e01dc36e87bb0da61e5425c93cd0b624e8473984e109b639c473680872596146c72b936711160e5472c8e6703824e529e7c2bb1cc14f3625c80f7249639b426d8e732797194427c53c9820244ec6cb93bd007e4f029e3c1591cad49fe264927f1ce14f16009826282a3108c26192cb08d2054473985b90506397a0a8d3c5278e395c0e68150a78f146c75ac56b1ce1054608081531116055c75a801f1cb20dec1848315061e0c4c8968e631cce398472f8e6f01ee08240a853c581ba1384738851b1cae054c9e1c01f22794f060788076a77f398c1488e64a77b11ec23b8d970e9a39a29ddc2bb06490e3e1c78e64a7730e2c73253b78ea639aa9dac0610dea45f43d7801709214b8604292e0a76739849d8d06f1cb14ebe0de93ad8ad239c29d5d3a727494ea600b811ca74f03dc17f847b0aad49fe26184bd1cda39bc047927ea2eb0bc4030917d22ea07fc10482b9224239829d2cd9705170a2c73240b18006003c05853a19cc60bd407b847b0aae397c9d093a384ee39929d0ce6308f6194425e80f71cba00fc03b86dd0f7613e29cfc2811cc94e760da8156a73742b472c5399823a39aa9bcc2971cc94c3e2dc841b099611aa472c8e524d94a7e2e3929ea3df2b6c7c7c5491a7d39f630b833726f1389e8b88e271cf93a4e8d481aa90973a4c4254e7d8aea170273cc0ed23dd0afe73c82bf057639f273cce79057a3e3a6cfcd9f1e5639841608f129b3f3c546cf8e6301de4c3a782c6cf27323a4c782539987e23a4c79a5397886a14529cac2f324914e4e5278547147910a62b08428a507039494151ad837e46b200ac01508cd4e461b08682a71f08a45e0538d8aee3dde3458f76a71749dc1f9538985420c7c3c0515ba22e456c8875387927a1d0c4a4493d8a8e24f29c2c9670a8e262a46fc8df0a8e235a7f1c3c510ad224e4c5854911253c5615f82bd1e293f5e15087809df30a848f4910e8e671a440a287329de7140c3474eed9de63bb274ece9b1fae065c77e4e07832e3a726d1cfe31df136866d08d9f9c0e367c15d8da29c0f0af415f8e06a707144c341538181a2033c43d83ec9c2f0a844474e05805e007422740938756024a6d0cda11c0a0b0470b4361806a00cc1b0537f877a240a9bec6891c5d3b762a18edd0a794dee046808f02d9261e30c844d130d4de61e1824505c54dde13985e8829b04440a6420b8402082c1b353758ce20d9a938d27125954dce07f9371899e13fa8c2d1850b2d4dbe2ba868ea6db09d414c536b838a42ca628c0f118a14da625487eca6cf05640188274a6cb1a5c1d25363869a4d8615083b8a6bf184c2c586069c130eb470452eb8c3e4bac47e53578aee4d5c34d535da6a620829adc39b207740ec9145359887e3a0a9abc82126ab38bc9a9c43f24a54d461ce83a103b241d40a9534f8d0214527fcc3bf07c63fe29a6c35706e14d2e1f9889b8c3a226a9a4c21f1b8d48e60109238a68f03bc91951c789c2471a9a2c05d01de0bbc378534387e20bcc382533ba47648ca7efc54715b13aae08881b91d553a4e99d8fdf1d254d0632f85faa67f152c4214171875205c231ac6351da94cf60d5887903594cee0cd8e929d1b066c0c88e8c8aaf132c2ab533981ca01da99bc1bb01ea1bd299ac64d09c21ac2999c30f056d4cc626884728f03443c1e68780a65f470c3584eff8ce6149277ccef91cd53bbe7778e5e9df33c2c0c98ef89ddf3bbc0c98efe9d273a840c88e929fbf065c7ef5183a306195a996c03122414cae2a38a72829704640a55329a4ae0aba4cfc4d9133d4c9e26c8fa8886310c42275325a4ae448291dd23b06454c8e17e82f91e393db60dd8f6ca64300ec03a531f8d161a24617531d8192037427f4e97899e3a5a98dc1852633007c98653178066007c98ac611089d0ed61a883b4a6270d241da4edd83ae06126eac1db02ad36e676e8dd51b714c468cb87208b4b169497750cb84060aec865530f9cc639743808e60a61b00cc227530b889e4c2601a803306c210ba983ca990a8e2a52982c15b1cc94c0e04282ef0576) (ReplayFast.packedGroup 6 0xbdc087803304120ec497091d502f6130c39a85291cda476425185eb0551117e15b85ff100109ae3a2919f0b76177408f8e5903820e3c72f81230242043c01980310eae436422f8e6d1e320adc8a18e610a5209aa22fc0330b7643642ee811f1cb207041c78e5f0242048c3ab8745233e043c018845f056e39841d8853102f5117e03085eb0d4a1a0c2ff845ea1b316ec2ee811f1cb2020c17b81c1071e397c03080330242048c3ab86f50f5e1d148cf810f006239c486c8e6d0a6622dc1d88e61056e17ac8a6c49108461eb286cce5910c63c6603085eb0c02117e22f8e608eaf1d5c73884c90f5b3f6c73547579fb639ac3ab84c31cd91d5e86c86371e311d162dd85dd023e39640e0838f1cbe0184041812302420bdc3788745097a12ec7358e6d0ba2402a3a2c0330242048c2dd811f1cb2070404182f7071e397c03085dd0de200ac0128261097203843d68e710eae1ce40188e6f22764a0472d8e6307e20c9c32787451cd6130c73690d90b6247547b28e60a1b319342fe88018d4a1a0a3d6c4c91cd61d162e88fda8bbb0094015826101c643d407084d51cdd16ee08f8e5903820e3c72f82f7004a00ac01882611ce616ec07190f501c239bc26884d3099e39ac7388e6d0b7214cc2ee88010f5a4bec40f87198bd60adc73045dda1ea39bc2698e71099e39b429980b70f9a15522ddce730e8a047c72c808305ee07041c78e5f00c2436490787d5006616ec73885dd0b7211c473545dd85ee4bec2f585dc8b77436401987191cd637541c78e5f0b72047c72c808305ee07042dd50d98996131ca088e6a8e8b1a4c3a245dd823e39640e0838f1cbe018417b80310bb91d162d88e73023e39640e0838f1cbe0184091812105ee00c4341858b0bbb0adc73082090762177415485ed1cda4b8401984b90939177604182f7021e1d148ec919f244a05ec26584c70a5239ac8aa8e6c871f0e3c1a145d985060e646cb45d58baa1774341439984fa4e821cad3d709210d0e130815685ef0bb41a183951ce600c417b83990c8609d21ccc2f727f6398c17993b8872b500417b434385ee0d0ca008e7286870bdc176810f00620d0c26a84df09c2136c7378e6b1ce239b42ec827506f622a41ca8e570a36436c8a692ca872b00c417b82ed0bb209d40918399072a399c918918c915311eca0645d98c920d0e17b82ed004a00ac018826101c20adc73082ef1cc6172c1a1864c8ba7174c2ec43399ee239aa17bce5f05e2398c130802b05da4fc49ea8d9705fa399c01288a91cb6038486c8e6f05ee398417f8e73018202d40198031056e448419c83ed06be1aac9df86431ce2048c7ed8e5724a239aa9f8ce5f05fe39cc17b8e6105da00c432282b6a1b30bfc739826109aa43629dfc6a70bfe1a0a911c6ad0cee1812901c1bd24453cbe17f851b0b723cba403c4c10996131c7378e6b1cda023c40351ad9cb606e41bd80e3018a398c130806d02be0434732838b1cce4fc41f883df0ef247c413b93fca31b0be47304dc989820c048e547118612480a20fd1810a710986a068261083e39bc6e48e6b01ba11f4375cf711cd1098620f8e6f04c212ec7368dc9276d09863758d97083e39bc87a82610e224e7c72f81b50192471472e92c9277d1c466e48e6b01ba021c736843308d91bae8c68e5b083e39bc87a939f1cbe1bac0418003001a39640e981d51cae399c0af871108c11bae8c68e5b083e39bc87a8261273e397c0da86eb05fa399c0ec81d52826395c72c92350db206548d653018f7613ca8c6c41f1cde43d4130939f1cbe06d49bc81cb039e365c72c8e6701060bf437550f581e25032130d40d0b62372473581b501ba0984958900b085639b4734808721e909869cf8e5f05fa09847339413231a4ffa87ac0412491372620f8e6f21ea395c0e68e5b01ea12f40e98e59010606d49cf8e5f00c2076473382fd03b639c46e48d9708f61bc43e680dd0aaa14a42998e6d24923ea40208e689b934e7c72f8061083e39bc87a8e57039a396c07a84bd03a6396404181b503b2399c17e91cb23ea37241bd9300a80f11dc31c50f5883e39bc25e939f1cbe01840da94071cb603d4a04851b1ce207740eb8e671cb243d417e837f0106472c78791f502be365c6e4d39f1cbe03248e28dc8a82b0a5c9825409883e39bca038e5b097a03d4002940ca80f107c73784bd273e397c9bc81cb03a2073c6cb8e591ce2399c078851b1039496e264925b1cd5372628e8e5c883f50349cf8e5f00c206d420f8e67039e07540ee94131cb6396473880ed01063724735925b1cca0a4c22c8e631cd20bc402091a0a4b71334262925a9b93107c73381d51cb2020c0e78e5b01da077473881d91cae43d4a09939f1cbe06d4264851b0dae37248a58e630db248cca0c441f883e395c0e68e5b01da074c72c808303b639c49cf8e5f05fa01840da80dd1cca501c73584c90de21c941498e6307e2502220fc41f02be502e2b78e5a883f4e7c72f837f05fa505ca058e5b01da3d5420f9414a8330a2472e54178e1246049cf8e5f06fe06d496a851d01de505672e82891cc546368c69234a827073c0ec8e5b02be395aa08d00b1cd9503e077940da6f2365aa05c1cd0396395c8ab8e58a7ff073c0ec81d51cb64ffc72b53b9a772399aa04c19503d5501e7b8939708d9501626584c71cd61d4c73653e9a7d2)))) (q (q (ReplayFast.packedGroup 6 0x503c00b8e730276395c0df8083072a39ac17b810f27ca47b2138c17b281e4e7c72f813b1cae06fc04183951cd6017c17b8271241e20743be851b1ce215ac1ef83f11cb509c61ca8e6b0276395c012802b04c212e425e80e11cde041489d8d971eaa396a0bdd40f002e39cc9cf8e5f0276395c0df83951cd60bdc087803301be0c541878e671cc20dfc1d8827107b605ec26185291cda191c2514017a73e397c09d8e57037e0e5473582f70b72132c00b87171cc6503c3d6837f0eae399a38bc017072a39ac9cf8e5f0276395c18183071cc2399c104837f1e5e1eb4738828ba1ea4f4200bc3951cd64e7c72f85b90276395c1308717002e503c2e78e63050b0dfc9ed8e66802f0e5473584cb273e397c2dc813b1cae06fc041805f05ee483c37a91810f3e1eb41428e63051604746cb8017000e11ac0a291a0850b04ec72b939f1cbe39941ca8e6b099606fc17b808300be483c8c085b9050a3fa472e47ad872a39ac265813b1cae06fc17b8083273e397c2dc91a28e2f0e5473584cb273e397c2dc813b1cae06fc04182f706f6468c2e7c3951cd604ec72b810f004a00ac13080e321ea038473784d3099e39c440d8e6c8a8b13249f143db872a39ac09d8e57010606fc08782f723da146c738805f07620f6c29cc56b1cb50e562a283950b9e397a1cac13b1cae00cc1ca81c70df239c21cac13b1cae14e41bf8e6705ee15142d887170eae0dec1308e65072a42fc73143958066109417b940f0e2e15142d892e11cc204ec72b853906fe399c1bd839522ea1eb404183ef27610e5673980330ca20e523d6d40f22ea0c9c00791070ea91d5e183830d1cc63984a0792e08ba31744733474586fe1c663558e668e2f00cc25c846c8e0f399c87e8e608de704ec72b8025005609847b0810b1cce497c1bf8e5e8ba3100c7094545806611c229cc03308e23afc26e8e710276395c25c81c709a239bc87a82f709ae39b4043805f241e46042d885cf04d2397a1a1c34300ed117e9558343800e098a154c7070a7109c638b91f5041209ae1bf8262827700cc1388e730a8a1eb409d82711ce60c4c72f826b061e39848bc837b068509ae09d82711ce60c4c72f8061023e396418a8e67061e39841d882090612398ca07826b01be020c17b810f00661cd48fa91d9232e472c154817b098617ac22f4545827609c473983131cbe0c3c73082090612398ca0783151cce037c08f8e590246048417b85b10ba239ac3ab9227251109c609d82711cc60c0c1828e611cbe151439a86f30b624752379c5450e6a04ec1388e63060a397c1818e6104124e6409d80df00664ac22a2c11f1cb204ec1388e63060e399c1818e6107620c1472f820904d6037c17b810f006647648cb82a902f617ac2f6845f8a52128c73642718a8a39ac22f8e5f0276037c01982712561151622f8e5f26f2365c02e811f1cb204ec1888e67061639841d8940f0196043c13084cb0de6063c2a283ef07e207f472d4545a81e432c9ec428ba81e16e4964828a88bf00cc22f84c1099639bc8518e6a88bf503c135811f1cb2020c17b813b01be00cc130846d1cd616e476891a284d704ec06f80cb023e3964091812105ee00cc012802b0166070c0e08e711cce13a49bc83111ce6365c72f85451cd64f4c2ab413b82460484019813b04d615147354395a14639ba1c7ce6d0b62402a135c3951ce600ac012826102760384071826b1cce0e3c72f811f1cb20bdc2dc84cb0e32396c0db845e8e33038c9bc913b0b774ef42ab8d968a8b1714958445f8106468c1bd87f0872b00ac012826102760384071826b1cce0e3c72f8061023e3964041812302420bdc01980310d4e1aac3418e7103860e5473684c5248e14cc90786f50ea246043d7845f056e398497091790b620dec32683ed0c9e0fbc19883271cc5117e2f5858b22990e562fe886282770e3c72f8719072a398410484b904d6399c030811f1cb2020c091813b05ee043c13087451cd6137426b84df1ce215147368e73038614cc2f6920f0dea16ec8df90f323021ebc8bc845f10ea2fd493e8d868e8b1f54737838f1cbe1c641ca8e610972018408f8e5901060bdc08787451ce6138426d8e711cda070c29984230de21bd48cf87af02ee152c2464745841212e408f8e5905ee007c08e85b90e7a4b843cf81c30e8a39c421184d91cd91f5638c83951cc212e4066826b1cce0e3c72f811f1cb20bdc01584d10186134c7358e731ce216e40e192e08e3343d473793791b2e03b4a05439584d6399c1ca8e65071a4e721cac4b9071e397c030811f1cb2020c17b801f241e472c37a918123921ebc1ca8e730e32135c2678e6b1cde16e49d48745819a1ff403e8d968e33047c72c808305ee12e41c78e5f00c21bd43d7839500620adc2ddce6d1ce612e404182f700c21bd43d791cb2392483c3ea85eb10de117c2998e7109ba134c7358e6f0b72108c316846909da123a22fc4b90066007c248841d089e39a21cac4b90062137c27084db1cd639c4736853308460e52135c38f1cbe018408f8e5901060bdc0878031038216ec2ee8745233e09ac25c84df09c2136c37a8e6b1ce239b43d78533116e108c1d88719092109ae3a2919f0b76177408f8e5903820e3c72f80830246048417b803104d616c42e88e6b0eae398415b845f0bd618047388e6d099214cc9da47578382) (ReplayFast.packedGroup 6 0x2dc05f8069002f4b5472f4013802e098400983092501005e002802d003a00bc0478e6d098639ac2e48fdc8027396c6cb8e63002612e413080e1002e397c35591ad1cce0fc46cb815f016e03049d18e5d0b964cec3a393ce802f3d5438c401386260c5472f8f551ccd001601983951cd6005c72c800509721324261817b1ce1001600b8e590276395c17b810f004a00ac13082711ce209a4009814f1ce6156427080e1000a39bc89d9291020a396c7318d9702be2042002c01304e239c40a78e730ab20aa413483951cd604ec72b82f7021e049c72d81b9000a1e64a0a8d96824f004c0a78e730ab209c473882a904d2049c72f83951cd604ec72b805f05ee00940159379238e4ef46cb8e630dde09ec3ce879f23021b7422f8141246909ee1ca8e6b277a053c73982711ce209a427080171cb200cc965817b8ba239b20a7c01304e239c401280171cb2053c73192911cde0e5473581271cbe16e415482690276395c17b817b0372396c9bc85ba829f0e5473581271cbe16e41388e7100260aa4134813b1cae0bdc012802b02f606e472d93791e1a365c9d38e6e802709a40938e5f072a39ac09d8e5705ee09ec0a7827f1ce616e40098e67060e0c347318e6122a64754737873d0f3e493c9878e6d225639a20a7c0df04d2049c72f82711ce20e54735813b1cae043c05990f5281e39bc73186f306120c0c0a78e731cc21c242dc841e84ff09a40938e5f0276395c17b810f062a0c3c7338e61038a0dfc93a427b84d2049c72f82711ce2005c72c813b1cae0bdc087853b1cda021c13d827f1ce60c5473381c524a909fe13d80171cb209c4738853b1cda14a413481271cbe0e54735813b1cae0bdc2dc80130f2e399c2f6830d1cc109ee06f826904e239c409d8e57021e02cc87a940f1cde398c37983090606053c7398e610e061ea413d426984e239c4145813b1cae09c47388269037214e2134c1271cbe0e5473582691cce09fc183830d062a398c7308e73010a082476f427f8596156413f8e72859704ec72b8305028a0dec1348e67072a39ac02f82f7239647c418581271cbe005c72c813b1cae017c17b803125c245f47308201224241bc72e82cb05720fbc8bb8e628617117491a940c860b09a473382711ce20c149f04269872a39ac09d8e57024e397c02f82f706fe09a41828e730ab2472c8f891f50616117428e8343274a3972185c2f7024e468c72f4305824e397c1ca8e6b05ee16e48d1827f872a39ac0938e5f0b7218741388e71002e39640198085010e1dd47308e6d09b214ec25186031b6909a60938e5f04e239c400b8e59072a39ac01980df04d202140438e611cda0c3c29d84a31ce6180c2dc8db50ee909a60938e5f0276395c02f82f7239647d41348e73061e45e47304269872a39ac17b85b904d1049e093830b1cc2021417b83051cc6503c09d8e5700be0c4473381c50fb61c7c907877d239646d408787171cb60fc41cc8799100a4c1413f8d96873307140f6814507bd09ee00b8e59072a39ac294853b103e39b2093c2711ce2005c72c8127024a04ec72b82f7021e00c4154827b073239cc2e9855904ea0dec8f681c50e310e662a282831b2e0e541cc8e6a84f715141ca8e6b04f61764739427b8276395c2e781430a8a13941388e710552005c72c8127024a0e54735805f05ee0094015803104c2174c2ac84e104ea1f6c07086d30d561a548b6839f1cba09ec13f93c90219173e9f483951cd604ec72b854504e239c415482f7021e00c437a85cf0372396c38bc2711d691bd61388e71002e396401980871cda177626c85d18a76126a2e7c05f1e1e1bd4917837b0f3e002413a85b10ff9151613893d11ce10aa6012802b04c2038c87a80e109a639ba138c271050b4e7c72f427184e2398c1ca8e6b0a8a39cc2dc82a90276395c13085d10b9e0dec14242a9872a39ac09d8e57021e0c0c1838e611cce0dfc15490da8ba30e5473585451ce616e409d8e57038e146c17b817a8a8b09c4731813b1cae071c1ca8e6b0a360bdc0878261061217742ac91ed0a8a0dec1bf8e5b23ba399a2acc031010a021c7308f651cd915161388e630612177409d8e57038e0e54735851b05ee043c3cc815f260a0a446cb427184e25032235c5b902f509c6a07813b1cae071c1ca8e6b0a360bdc018817b0b7239cc1388085010e398473683db861e3d92138c13b1cae0bdc0e38e65072a39ac28d810f04c21e648f6815f06f60dfc2e88e5a82f73ebc97e846a802f05ec00b8e73273e397c09d8e57037e020c1ca8e6b05ee043c012802b04c20c242ee827101c24f54083810b1b2e396c737815f097a425478787451ce109c600b8e730276395c0df8083072a39ac02f82f70972136c27084d50dea39b47388e6f0f3e09c20bdc0171ce604ec72b81bf01060e54735805f05ee398ca0783db0dea1e7c0bd84db09c213547368e711cde09c6211851b1152119a0bdce63281e04ec72b81bf05ee020c02f83db0dea1f5c9cf8e5f04e239941bf8e6706f605ec00b8e730d5639c41ca8e6b0276395c28d80171ce606fc01982610ab214a42998e6d094617dc1f683fb0d450f6e09d8e57273e397c138837f1cce005c73983950a8a39aa138ce6302f64e7c72f83951cd604ec72b8025005609841388e6707b612e425e927f01c244ec6cb88031cb50f6e73182711cce)) (q (ReplayFast.packedGroup 6 0x140af8e651cb60e2c41f4005816e395c05c8307017202dc72b81c71ce2005c0938e5f001a01bc0028391027639ac058913b26f2365c9d093e0827702c405b8e57038e39c40df8e5905ba20c42ea4005816202e405b8e57037e396400b81271cbe00340378e6301c6032c9bc8d97000a098409d8e6108824f6209dd21903ea41ba05cc017024e397c00680b101c64de49fc8d96801b02dc72b80b101c6032c9bc8d97000a098404280830172000c0068e611cb201cc10b92190da6448447791a70c26052405192c122c1049e00b80b71cae4de46cb800504d2397413586d90e4a399409383ef0806396c0dc8e791066063c041813a824f4de46cb826104d2397410080b101c6032c00b826b0da64664131837b0282049c73184411cc24a2405b8e5702a241bc7fa81bf1cb1050605b8e5704d23974100826b0da646641318e65002e02c407193791b2e01740af81411cb61f6c201820884d709a472e93791b2e00fc05b8e570162038c066807302be396c89d830505520ce47344269851a3992104c0850106003c7308e590c5e098a0a8c0b71cae02c407193791b2e021404180b91cc23964317918e824f005c05b8e570162038c9bc8d97020e396c0dc918f1cca0dec200806f010a020c9d9406f816e395c05881071cb606e40858e6f01c603349bc8d9700ba1f6c8d086d3008248d4734847b0671005e05b8e570162038c9bc8d971cce07140378e63020e396c0af801727d601be05880e326f2365c02e80b71cae399c0e28269239647d48da87db0e3e1b4c09380cd04d639a40a88e5f06fe4b548d1845f041216c403782a9225e39aa0a8d3791b2e4fcc09380b71cae399c0e293791b2e017405880e304d21f6c369826b1cd2001413091a127be396c732827702a23972135d3791b2e01041454269824e399c05b8e570162031c0028085010e000c0078e611cda09a472e821125b639a414586d3233209ac9d18e5e851702c407193791b2e0014130830500e644ec1454269810e39b405b8e571cce02c41348e5b273e397c1bf851d23321b4c9e493b684d34de46cb80831cb2000c05b8e57000a09840af93cd0cb5049e093828482a302c40668150841302dc72b81c501624de46cb800504c239bc89d810b1cb6398c22983f11cb24f3473c4151a7924b4c7354127816e395c73381c50162038c9bc8d9725aa0dec05b8e571cce071405880e3019a4de46cb815f1cb644ec0838e63024e39a47b88e6b08f60b2c001800f05ae4aaa093c041060a11f492486d3001e466413140b182a239ac058812709ba09a4738412782a239ac9f3939f1cbe02c405b8e57038a399c13081bf1cb2022c03581c71ce213a473981271cde194487e8e6105e2503c10486db0eb24eec732828d1cb908260938e6f02a239ac9bc8d97060a1baa058c1271cde08240a88e6b27ce4e7c72f82f126f2365ca0782f71cd2010423e92490162021c1c742f782a239ac21581511cd611b40938e6f0412054473593e7273e397ca0784df09ae39cc7368651010e11c42d882f722ea399a182c04108fa4f02093c12702a239ac1858304860f06e472d4305860a39b473981511cd61344130806b06860c1c87e8e610bda4e7c72f820927ce0bc48ea873d0fb249ac3164343860a39b404381511cd61344104806b27ce4e7c72f82f1281e09841a192e105ee1c1a1a1c1511cd60c2e2d8933085ef08249f3939f1cbe0bc4a07800504c20bdc8d143079cce07240dd8e710ada396a182c151276d0826a028e7302a239ac0bdc5c923f105061bd800504c205049e3415182a239bc0bd800504c24ebc72d81531cae071c2b68e7082f70014130815302a239bc0bd81271ce505ee9f3939f1cbe395c0a88e6f05e2503c265846b0a364eb20a8c45127ce4e7c72f82f126f2365ca078261274e054423d84bd1ce605ec730808d061e03840338e57041220ec165c05d0fb6472c92486ef0da647d40039235028a098a104c1c50412399a0bdd39f1cbe4de46cb93e7274e39cc2288151000a0b2c733831502f6082472b8f4d011639640e192291ce108260e393e282f74e7c72f8209010a12f49bc8d9708f64f9c178940f00ba001413087db23961bbc36991f5246a098c0a2817a85974e7c72f8209010a12f49bc8d9727ce0bc4a07805d000a098416591cb23ea098c17bc37f02f50b2e0028261038a05ea154c47b27810a2e9ef8e5a84ff0bd48e5427b8f4e1d42138c4bd08ee484a0a8ce6b1cbe09c472e81511ce64e9ca06427185e2018c87a84b9000a09849d58e7309b613847368e71010e108c4548269241e1f6c8e591810da6472423393dd06f60d0c9d24269838e02dc72b415185e20c5c26d8e6d09c239c4454808721ea12e406f826102a2365c01f9367249206f472d414f8b0e16ba093d2051cc6399409382811cbe0a340828d971cba00fc17880cb0ade396ca07865d09aa0014130814f04f639ac13482710b6201dc32686d30bd647ec0a990b71cae39844199341010e39b213dc5c9225e109432685e9086e18442d7427185e2503c002826104d211740a98e5702be20cc919800d0b3509a610082f1281e0014130928923321b4c919815f02f7054c72b414f800a496c73880132452395a09dd2191cb1049e32e84d509fd03062158424816f00141308152805b042c38840139cb6365c0af80130e32) (q (ReplayFast.packedGroup 6 0x1a4c13586431d3e1be42ef48f98d121a2c47c4e998d22345a745d1c30bd921b6186886c9d0b079440480ef02d139fe31084eb0ca539ee2f786529cf312a43fc4e739ce63bb24c1c08b130539ce74e819b03223a2a29bc53709b210e2738c08501063fea737c5471a99026e25d84a909e6485c04d48cfa22a14523bbc7771f9a13147e847778992130c7ea41798382233c1d88777232e05e2736c6831cd71444287803699ff31c467f83cd197921fe1e68ab489af21fc26b8e8509663f4a734c4c12795399e34d88230fea1c5c15d85f09ccb1a1c30f91711c16386438b882921961b2c07b86529cc7037424d4e6189fa19a272fc0c90196157420386b2838b397c0df81b9038a3f8272fce5f036e07047bf4e5f9eda3d9a72ece5d1f1606dc7b94e5d837e06e47f34e5b838e4b7a72cc077100e00f400248a38786228a72bc4db2515395628881289c87020c84b45ef894a17ba720ced70d31389e3438e2e9c1745c47ff8ec09bfb34142a58ace9bef3c540024dcf807a03b40b080728a73021417791ca882f0a2c8fb8416874f3a3c1f183a70a7136fe1d490849b2f1a04285850d1f1205426b0c4e510a9357e3f3897e99a315d47444c4b8d2a30262ae86b08fcf05ac97947a58a8e2be23c6c4a30bbd1bd622e868d0d421f7c3f3878d0f4a1bd46fe9108980f05bc3b6c3cd0eda25fa600c3f910121e0c33690b097fb190c76a4bf5956e04bc50d4beda4ee0fd25f0caa7025e282a5e9c16d25722ed626d849a974f02241704abd82e60b8255ccba7157a151c55c4ba78a92152c6684a478a922a424fac6871c4d25fe1e683b492fb075422848ef9e7e40cc0ad8fb2916f4c6428a42f985fa0be483d48a99db614f244ac1d50e6d21b633d86812441218e09093f4907f04940c5483b8aee4d5239fc1b70e7d1c36084870c8b3f06dc2cf4833810a4d1227ac4c109e920c626192c2903f12f4a03406f821601ba40ec1cd02a516961d58ff8842b08542d2481b81ca4c82408c33b24e5201e01d9338900b064496248038c1e4ada3d7c6170f5d18d63078634831b074c0c647d986be41d23ebc60f20d11f563448e1a85cb0bbc17247af877e42aa3d6c42b272d1e9e0968af28f3b03ec7a2479781f64b9239fc0e70e7d052e0df814a88c346d48fa93c508c11d5e02b842d089d1d460ea90fc8e8b0c3c30090068e7b4ad4876472d879a1bba38ec14505ed07d61e0833f03ea105a38cce89088a3d62377c35110310c2e377830a8e2f462c34d471188ee1bd2384c2731b9d04fe0a1813f23250c2e604830b0e12301c5e984ed17c10c2e3888ba70d2a1ab430e87090616301a388c7110c3a1a2c3848c071b7e1a62388c6b31d3e30048b888210eca27d45f683cb10320d445da470d89aa02fa384cbe117a61c3422287088e1b30243778ea3180204b4384c5e717f91c1e30a8bfd17c22f4c3778ea31efa300237ac5750b791bce0a28e7e8ddf2f842ae8ff28dd7158c2b083310d5626ac0fd841484ef0efc13b46db8d020d740c291488cd71a1c096843f22e2494c410465ba15e3b2c15e90c28c771cd4370933f252918be34a90a0857f4ccc170409181220afc73d462da02e3e640af8e0c8c070a64188c31104e917b629c86b08bb71b2c72a45d987961ad20a7c611029d17561a888168b3308a43f0875d26ea16622e9c05f00ba059a2e8d0dd0355173e19f84168b7706e40f4459f82c24b422cdc34d10d9156634985610c921ab22a2c68723cd14e6208840f238e1aba26fce430952390226bc87f1f91024604882bf1f1a0b047d144a39d3211b2237c3111ff911ae06590b888bf03ec05644538d261ac2228ce0b0d611106267849a886f1314882443185423b02129c3c304a640fa20fc12f02c61c348ae44019d3211c21fbc60f0c260d1a1cfc4ed1ed10e662af907c872b18dc357438f879a078c8b2409d8c7602721a1c1e31de10b5e34482d717ce1a2c62586871abe178c6ae866b07524d2449742d785ae1a243438d5f0d16312c2f18d5d0d0a1abc1f18cdd0d5a158c2b083e90796291c4bf897d1f423bc45ba81e31dc22b92183c3c703590bde34f81630d9a20aa0b8c3c3048a05c216bc2f705ae18f46b18689060e358219cc31f07ee3d0c32a430b8e5a194a183c61d0d1219ac34f882310521fd436585ef0ca6129c69942f78d0e1a246af42d78d121a1c3218d5e8597023c26c91fc85171a8420742859f763d1c0ae8e3284ff0f0444a42778676103a135c58b0b0e17a2134c60f10de10c4302426188de0d9a10bc61f0ca5082630e92b882a30f141bb4141878a19ec33c851506ee10fc2cf413b83c60c7c81790310bda4082093c67f0cee0e7205fc315242102e6079827e816f0f042094009897e03ac254853302ee1c748cf87af0dca12340048098816307546fb406f861219841a3401781ea3b4a009c3bd25cd003602b9036800b0a14732800505e20a4c7314005816200140069395227500360029379002e02c4086800d1cda004c9db400d816e395c9bc84c7098a003200bc005017e02dc72b80b101c6032c9bc8d9704c2042c08388071cde396c73984bf002e057c7388e5f0d564b547334017802639ac25f84c11ce239cc2ed82dc802702dc72b80b126f212f426584c91cde44ec006ce73002639c2002c1271cbe005c05b8e570162032c9bc8d9704c2) (ReplayFast.packedGroup 6 0x1ac4359867b0d0a18740a081510fca1f84414880b048a1a6c6668d311e4a2d92153c2a7084f15742b18dbf078a3f8c1f680cb084e365c28a856b255d109e1e2824506ee15ac4ae42a79b7e0a9a19ccef106722d92153c3c50d463f8c6cb8515084e3a7c153861b078a1a8c7f193172472448421386ad0cf619dc0a88fc70c19109e35383151b961142153c2450c260ddc33d86ad08a20c5406e864c840f321c6938d25198a28c47dd8bcf069a343c344894f1296446c4118821105a45bc3ae876f0f7a1e240958131240e369c1e583cd18661a54358854f0aba346428188170a42148c1038427241a1b0437682a69b4f49b41fa8da707e53eee6878c871462349c88d88210eca3f441e68fba9fa31bbc7ddcdbf18650d162b18331234a26aa198c34506613e5e33086b286630cc44d58f96919f0cfc7dd401b8036233a4c1c01b13053a2e00d8e8a9cdb006c7364e6b803639aa6cbc01b1b2d1b6e00d86da8e1b006c386475180361d42375c01b0dd517b600d85ec84a7006c12942cb80360b2a7e6c01b2091027600d809c9f93006c8dc400d8036003271dc01b1c753f1e00d92da805b006c01640bf803602fa7ddc01b24f53ece00d932e8657006c1954faf8036470a7d1c01b23ed3e5600d91b69f1b006c83c49ab803626aa7c5c01b238d3e2600d9036841f006c1074f85803641727bfc01b20893dce00d903e9edb006c8214ee180363b827b4c01b1f11268600d89a09ecf006c8d94f658036482a7b0c01b1f093d6e00d90729eb3006c80944e9803613a2198c01b0661038600d80e0806f006c01b4f55803644527a3c2890cd13d0e2ae92f31f8e150279fc30d07291ae635c80ad01fa19a2787c7530bbd199600d83c10aba1d0c8bf86a30cca13f427d91c3134d3b7e82888709da7006c34a86b107d63e52756c3c520713a6631b855d10e217f495086790d2a200c83792f29cef0d4437786910ce9394e5a48bbb069a08a42cc9293101624ec6634e2780f215026e5c01b01ba4c7482449558aee0a844aa45d98c3a176208cc35112fe0f347838ead07ea04640ca8177252e15326b0cd610ca5370e00d86930ab24cba6d3c16b063e077c1838b5e934b15744388ea30c6e32247138c8a92ef19ec33f8359072a448440149659d461ab434a8c34856f0adc999830d0d5d25860b88c3292bb43ac0d649598ea6461a387c3510aee0a841dc87710e1e1a44660495586a20ecc3b88e990e1d0cb600d84291fda0cb24a9c30d0436248c99244dfa282137c401494d86a21a2c3874947891625924a0c5471a310e9e00d8695074d24ee00d86931d3e1564358861d062a370c82449238cf210e429b8e52882f006c3508e8b067e105a47cc58b0c86183247ac54b11db152468148cd889a145245ec0af11ee01540a7489d803639ac97480368bfb157433e86770a7a17f44384883950208a456745d78036175a438c55d0d592176792831f1eb521263768f431e49137e2c792ec84130a6c10440d98c261a8a06bc6431d3d035686a81b2818f06ec38b91830602130407a922c814f39dc34c405ba0da054a014c4df1b4d009e23c909a804b15f44d2401b804e009401483c10d4607e400d9059036500a6013802500b6006c42e9263080a15ac1a080d901ae00a420584530d621acc33c864d262a145202dc849014e009c1d588f900b6248c47a805b110649bc46640a78036248c0638025004e0ccc0538871117a2274476812f01aa0012491c025004e0ef41d6828906f1035604a897680d7106c22440259b960094013805b10ba23344a0806b20c223d2035d11b10421d94344805b004e0d2c93781451032220c03583cb016d009601380d5004a0ef41d6892306e6061434092f300b63b4a491c3c123ad22b69a78376883f11e4825406b804e077c0fc841f110501a630f8f2480cf12f42334065893614a40bb402780ca016c491885d004e0ea447a895d00ce25840f18ede80cf016c013895d00d6254c1e28067115a1a04427806906ed019e02d806b12a6009c032805b075223d44ae9117078a208c3f0885d01b2031c0338029003625040a286a3128e253479786112352127449d84ff0b4e135a4a3d053025a087c21f890ba69e0542456c3c50a2a4b1c351402780d6016c4a9885d119a2554097888300b6257449186870d3a208441486cb10461f8406b80290036009c485834d1e7e3d1c49d8f2f115a0abc2a389470a12420c2f392b91e1e25627a3c68700b625342ba87c90f8e3a0a79fc0d5004a15ac2ae9173060e03540638025003615748b98e929e5f1864893495580b601ac4a9895d0d0e1a74411875d119a4544485406b80d6372a2f7c24502a101ae02d894100b616c42f289591e7e446c41486cb10461fd4344894d1e5e194c03585ef12a93cbe797861d1d3d3cbe02d893b00b6151c7974f3f8bc6254a2f7c5771c5e17bc49d4f2f8aba251a78cc3cd2182443a78ac6870c3e1c5a787c61d1e49217e05980749093217c2a588489e1b140c2914eed878a261628a868106e501a610f8e19129901964918eed00ca077c6e5806700d20e6c1e5805b130a2502776c06510ba077c02d88f51b96248c4a0814524ce242a032c06700ca36ec42e4edf9b9a242a769c9610a92251a768d0650b7241aa765c617241101ae03580691d7f162c75ac6431b693a76284910c8df3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b2c3b287890e5a2a4c1288a6d02e22a041a68da9043e1484139852395a215d49a9812c8a431a5426b83cb26b61ac226bc3f3216a0c5c14d92f684a30c7c7928db107e500e66438d271a4a33145678d0f1462446c34481e309ae20b44048789063e0fd45af83cd12c100a601c869500de00a41288ccb156e333434f85491052330c365885510e2139490a44d79a4e2b3c6878a31179e0f3e34491e484a31a5403782510d2a0f3c2a4854b14560f461e883cb0d62157468143d183c63bc468543cf8d2a2b5c56a8885110226f4565869f0d1220a4410882d0d961ef43c4832109ae0f2c1e883cf0d621abc2a7855d0c3a2b3432985030a8e148425e913689af1a7c41087bd10461dbc3ae8acb0d123bc41d48a81069a49b4906816b07162b3428492f28717140c296852284a32a9c6478a0b068609441e58c08866b0a847e14251954e1524642423f87861454456850d0a16094411f8036807344d401c4275954e152c640403980de00a419c85630aba062419a84d70d5e187401c860d00de0e2c21f85150a0209d42e58c8f187634bc058895484eb2cec5a48a6d16ca2ca41c789d28073187403785eb0c86191c2e886db0a0214549949239264e09d401c86f90b9614bc68f46f98a5e2d7236dc6f90db6172e98f869910521b2c2e58f25191a28dc61c838f15a91be659d89271691135e01483390aba1584355846f09ae01bc2f4838b0f1a391226bc5e904d61be43d68db4866b0ebc1e19209048a184c26b432986520cd407046db95ae152468f45cb956e152466145c3a63a15c226bc02900de0ddc456867b087e0ce42ae838a880f152c684438b9bfa0afc98f8e2f20490ce62b8931d08a102c66478ccd079a30ea014c0290ad602c2133c6b3039e101a058c06f08d6099c05842bf9a16152c56b426780de077c1e581cf080e18746df8339156e08e62a58cbe805315ac01480b0841f033406e81fc840f0e4414c4029839e01bc0fe80cb07da041c080810901f6038c06680c503be15ac014934d0d2a1ab41e5806f0bd2172c2e180d705321f649a8821f048e083c36d8349040e10fc80d875f0b363312014c3ed0d2a1ab41bd83cb07120e341c584a304ce184c426864d0b621f1434a86ad06f60ae403783a904720b8494f93332036144c014426789461ab415c806f241208e42f4929f0b62035c284851308720afc80d802983fe099c01488ed1591099e72c86d30daa1b748cc86e10f76099c26b877717ea2f8401e815d0e762fb23bbc0051e46066479444d78eee135c2798f9e85bf147c16f4ec3821a3eba6d5cfd11b5612a42528ec29b5743942598ec6805300a482084a5096636aa7e8cec921e212b48734fbb85de41ea16fc2df0d613e061f193811f5d394e2b1864d0d65372e86391730363158c35840d581aa06c216fc7c5218d01be03782df226a372a4a7c1f9078243bc28a8feb074645fc42a80cb019203344a74dcb87821a8c30d848907821a8c8e08dcb0ac215747294dcb8d5a372c322895c9def1584729c563129d105e2f48559075a105a4d3c3e51dc10b7e03783c10d46269c89a82de934f12241f18e8f134e15842b1832a85bf0b7c7294e77a7221272729c1f907821a8c8778307014a0b6c20983e721ba369e985851485bf12240fc83c10d4643bc18380a305be0b6c9bf890b08261d5c7d790c70ac21f12686cd0d0a8e34025b0c547197d256e21f8e831c5525064a08d048fbb0a8430f8ec10fba3c92493c9d316c22ca45ad8575079a39da468c3e9243523261e6897f1dee1bba42ecc0d167638045d547e9a63e1a62306cc870c1a348a3f2c34d252518366928cc518664e245af42a7854e2f5a2e8cd271a4a33145af8d210d0e0c7c38b4207990e323c7c08c8a82830d84251406f90ba17447d3861d0d2a081c037860d0ac615740a085e90b96190c2e1805b07364d9414982970d020d2428a843f20561fa45dd8bd513d21f9418f8db88fd308a4464859b19151f965dd884917a9174642e806f0282081c1d7860d0bd244d490d86af0b96190c3f48dd50ac615847ad80e10fca174403d80fd1b760a6451c8a35043e3e023f2c5630aba14543f2930921d64624227460d8ac61574306485d80de158c2b08141040e23441f489270bd209cc42e48d180de158c2ae85610282081c237860d10bb1aac35485e90f1a14543f284190cfe36d23c6c67d0d021e32306c3c70c1a43742b581ac8fd3257c4688fa1115d1f9628a8683087e15cc2cb87e90fca1d8c414869f191e21745eb494f90ae18347ad90dd0359249e1e388571dc1217690382a784522d92037c06f0163114c2f4406f929e0f1c1e580b10d2a1ab430e885d01621a5435683e907d6253c1e38141124e3f347ad80e101fe174428a923925de0a9c9bb806e854f0e2415349278c3a081c4a783c70796050426a857103be369c6df42a79f9a3d6c07080ff0ba21a0c2e185e88163253c1e383cb02820ebc3f882a72702036c06e81cf01623f3403d84e51b76286c51b8f6313a52176493895b10ba22ba037cfcd01c204140378298929f253c15383e910ae25742ac85e89b7f332c7788d309b4f0ce47298c7292bb3f347ad927901c108e611c8247003610bc227494f819e252e06d8dca854f44d42284141840e0f147f182a7028215742b18d970c1b14542b581b3035a015c98691728283) (ReplayFast.packedGroup 6 0x33a2249c55b0a7a45fc24984971bc914b60fd85ce8a47341c2a58ad289bf0f2c1d9448b82b63aaa1e7cfe31b2d0ed619983b383f202da1d3c3ad11450afe18f87f2854f3c3c76a41afa4ae0ad201cc6370c1e00e41ca4029835e0afc0d78c8f005201bc4af852318760d4468b8691255a349c33283c1079e347c81c8bd7054e140c69792070aee47fa13ad10d116e061a0d7c4df00de00a40d78275074e0ecc1da8e8f0ebe148a1dac029076a122c30683510c6a14b41a8822906ce15143ad91e90d721a4c31e876b10e20f2c89f8d1c8d7334a468d93630cd714243f3452d861614b45e64635a55a18d435c866b17951ae61a882290a8a1ae468d46358c1e18dc349858b12b218d235cc5090aba4bcc950816b079647aa335d0390c1e18dc9568bcd0a12157497992a11bbe1ae45e489e907f60254379460da63e2e6c1148e40891700a45408883159a0d342a2855d1d462b421dad31f255a2c5453691e513a50ece014806f076624f429143b389be06bc13a83a7005201bc95683b3076a122c2a48a811596220c56985032719122e13a802909be06bc1d3806f255a0ecc1da83510a9200a4307863715022b2c44185031eee15142b9860d15a10ed62a48a928767152453643a7805201bc95683bd002640e424583b5074e0d4433592ad00260ef481c83b5263e1b6c1508351077a1a64411876f07660f2c70446db877a40e42a58d068cd72b4c566852d854214242ae92f30f8a05ac24383b90ee63f0a1dad31f16ba2d8c59485090aba4bcc3e2816b090e1a64411876f0fea0ed46f48fb089174ab4009931f0cd614b424585491595122e1a885030a922b24569848b0aee0a844c6452d8a8e30b213ac1af04e9148e747886107561baa0d7c02900de4ab426f866507820f3c89290390a4614b480e81ae8cd7151c5ac41af97962c545e48bcd0e0e2e6c28181af0aee25343fb452d99062cec6428bab1916303428182292719148e1e0848907c63a3c1a2886089bf137c5e78c870a462b3c6878689069a478451845239a1e1a2464384df179e0d3403780290cca0e041e08d051a322d7c35190390a06348c150848b131a15f469086931d46470477b44df80de00a46fe83cf9d960ef433281f9129e06b433c850d1b9501be03783cf1471109e76b911a882f23d429644078aea19aa1e7c3cf00de00a420389d3070226f42a58a2a880f27a47d08a30879f0f3c0148ecb00de28b43448a3113a6282c2a48417145e28d42ae87c5054220da1e7c06f00523b2c50d89bd1416274c1e784271d5a208c4fe8a350ede3cc21e7c06f223628b2037c06f0a96342c037854b0052101c76583ce880f01bc20b854b080e340488d88230fea152c47a8c8116b2341c2ae82a11ef21f1220bc0291d3223d2203c06f031e37f21e7cc8117920f3c68040b185423daa037c40700de2b5c565911b10421a245408acf00522a9c2f2852280df137c1bd841700520e040378b6517ae02c468b8df906961cca037c4df0d160dec20b80290702445c42e882310421dbc3b287bd00de172c5a48e011775172e396910f16b60a84689406f86a20dec01486370c1e3a6403786770c0e0a6c88783b9198240d41c58cc289bf105c0148381270e137c34a8ed300de15742e58b65054e2f5c6478d2f1a3e481c150876113521fbc2988fc28b9700a41c085cb00524e1c36d8ed30aba409415086f91046446c68646f98ede1fd47b58fc30c3a3e9c1e590b5076e14c45e646db9f422eaa2e5cb15115e2d6c5b18b3b1da61a2488d8577069a157441087c90a062d7226fcb9b165230342e582291dad105e4a88416880f101c56b8ab71596446c41188210ede1fd43b284df15261cb455344df80523b2c34a8a6d159e00a4553806f15a60a847b58fc30c3a3e9c43883cb159a14c41db440780523b2c1e28fe31d5a105c2138d9709be145421f8f2702d61b6c5b28c8f080e345a36dd117025a208c3b786db06a225fc1dc8b490542332236dcc811912151c34989a51909137e26f8c3a884f3f8c1e28ed30aba109c77b85a58c823e9a26fcfe31b2e30b428a8547087e30c409683990aba3d644b24417805233146938d0f22362504410855d0eca321c769872d1865101e4648351199215dc38782a1251e140c1dc861d19861dc42ae87690d660f2c377406f8c6e183c74c83950d5a00e64a984de805301bc014840715a900a603780290072169420b86db0a96342c345854b179249bc51546db95ae2a04345834b0d363e844118a6d229e184c56985771c5e4d6440b4417805225ac2d2837b00720fbc36d84170a9623d428492f30aba05ac3e284870fd2208c414876f0fea1b2c37c84530d6618742fb8fb10caa194c6458d2901ee0d441dc87011c311be60b583cb076a320220bc02912d601bc44384168b4b00e4014806f0df23a3c2ae88f50df20e9c56b8a810b4a3e8453646f9874e2e6c5498c3b263e30341a691e113f90e9e37c8549077a1cec74783a70ebf15744a4473b8df2152c61646f9877a221c1d38a928db7257c014896b082f44d420b460d97fa1a4c4ac45d1a66a1aba2e5cc3b223630ba297c1e30dd914b65668547159100e60378dfc805300e401445218c3a21c21e8c05b073500e611c85490a9628ac89a83d0805301bc01c8029154e2b5c56a8ab7137a2b2c88d8689104620a4410882d0ede)) (q (ReplayFast.packedGroup 6 0x4c440c838707a60f54105928922fa1cd4275872b222208ca2a2c2bf033a00a41b4830b0d3e20843b288230fc20ebc2d88fa11f3a08b41128365088615e42a2864b93ba2cd45bd872d168515e634f88210eca3aec8168a25184e24cc4988f07070e04ac36082fd1081110e22185790b2d15161e3869f10461dbc48088570a8a15bc2b58aca8a8b06cc0d6807b02d642b44bf8dbb14290da6185869f10461d743f090e906d231843388e89188906762f1819c8a5f13b48884521974640645ce419d8bca192c2a28029057e16c434f882d0f1214840ce874b18c62cc45008c230a5e2a6a3a5c69f105a1e2441486cb10461fd43f08fa1250e3a448018225166e2c9c4e78a67114a2cb411684431cfe0c841a181e3025e2eaa0cec69f105a1e24411875d10421a2c8748df310221d2c097819d14b2288437689d88e9701243b2834b25f2270c573874b1215204634f88230fc215dc4ad8e908a431a7c41687891d7a278c2908b1d13e22a245ff852f1785148634f882d0f12208c3f08e91087e148428a89a30cf220442a4819d16362fdc3768bc093c72e645d48b0f13c614bc53d45218d3e208c3f092870aee1a4c408854913fa2f1c5898bc10a42399a4fec69f13fa273458c89f693fb0d0c0f183cb0e3a1ac42ae8be69023299453f8b191519192e2f282bf0616148c3258693148e24022a2c2bf0bc61a7c416878910421d94411876f0eba00a41d78ad714a21a4c5b18a951022087c31a89fd0a8a4a6c8ad83b11dce135a528c2bf0d3e2e6c410876510461dbc349890116c62ac450a8a25138e29440b7929a956304bc5758ac30e5a2ac256bc2bf0bc600a456b830a9757300417b82f3027d2e6e6e9830a952b15dc34f88230fc24064748843f13463a0c71588b715292b5e75e869910461f8471f90191d222a0c21f89a31415291e345869910421d941a591e115d62c2456f88191136029a505c54917b524ae7f18f7e8f1b19e43c6464b9482152c4e342bf857e0e9c15f88a305020afc2f185e502e2091434983c3120600a45b18dcb06ee156433f934f087e38147b88db50c3a192c49589410d3e208c41487e10d9622244da8e9123dd26d64da8ade912b1a0444a92f292573d6c0d648f581ba1be215fc5e3057d0e86340850d0a1624aa15fc5e5057d0e3654b8a9f152a11149be42bf91ea2b5c47a83570d2e0ea4139839d074207641e582bf071a054c9a883c50246358c34c88230fc2291c67b8a5906862bfa47acfa5057e282c34d88230ede1a4c5b18b5f0a9223d451b4b5f9b0a33bc62d8cad11062e1a552d1930a0e1492523c5731c8a165a15fc2bf06ae0ea4139862f0062287e015801f0066113c00d492b9ed20dd215fcfa50d262d8c15f88f51256291c610492b925615245338a971632446a495c2d7165e2c6434c42bf8d262d8c01485b111ea0afc345869910461fd44108b5f0a8a15dc8dd8e2f2006111c495854915762a9428185d492571a2c66e8c79143e24ac1a885d50a0e16025b1c5090aba4bcc4be86b091eb0f1447a42bf857e2b0c2a48cec857f1a2c34c882d0f1220843b288230ede0afc58c8b4296bf1a2c34c88210eca208c3b78195163229a42a48b40963320b43c488290d960c7c9a58f248c6b18d45564b15828a3bfc40c42bf8d1606548ad83cd249a0afc1f94ad7875a1a5c1ab827307c60e72567c9b515ea151c56f49b58a92152c6a14195910625fc1e68dcd032a29c437789b4921704ac2c0c765028a20641c3820105fa4a2439a86bb0b0214143e4417f8ab21a4c2ae8f4302fe114212bc35126c1090e485851504ae090a566c55d1597156474f864b1f992b262a58a42950300cc24e4a3795422c2453b8ac51e622aca306c60d0a963e3a518c55d0f8928be7538412945b134c26a86ac9457212c4e14a1b8d121a2c6264a0b8d121a2c62949fd916e2a6a4d2c67d0cfe19dc09481db03b21ac24c6c8110ec620b434e868b0d0e317a408d2071be6304a173c3bf0c2e0b9c408496599422cfc6fc8c1092c30c2c5df8baf16323cc45cf45678ace1f124afceef1d1a381c7ec4959841e21521a2c6ab0689254e34389528abf07cc2af49558542304a4a9c6890d16313a3f9c7f31389254654e854b1885220633b88808487090c7aa494f9b9a064494d494d99b2151c677494192822b844a4c54715ed25062a585491a8922562ae8894927b33642a58ac4924f0c2c4938b208cd7358c34e88230ede31b459b8ba9188e30642a393630cd6316a493cbc711062eda3f4c69d104606b43b787e891eb186c3514895912a1ac2476cc470a962a822e7c6930ab2173a464ca830a8e2a1a45bc54b0a9230fa457cc411153151c62a48878a96334a442c54717e117b66e5817f0aba11422e7c5ed1d163e8c2e748838542456a440c67d0aba22a4438485d80aa06ca1d2c695074a09bc2e845a587d2169241bcd370a962ba23f9c54b147d1fa60b593628fcf142c2868777849e08f401b4773841e15c22afc55f0ae11d7e2a4854b1a810b9e6f682e687d72a2c2a58bde83631a541f581b08e77152c66a4733a41a149a387c01f23511c1e0f783c102fe06b2380c035055d086e10d86088df3268c98d85188de7142434146eb87d203821c6c357071a0dca36dce8f09c2218235cc1fb07560cfc20a46358a92329a306caf10a8e2b6a2a2cabf0a92) (q (ReplayFast.packedGroup 6 0x2d042a6c7d50aba21da295c54b1a92152c32787f50fc24a1c5b68a3f03c60d0c1fc85d307aa0f4c18e82bb1f8618c47b541c992a61a6441087bd0eca072455b8abf15822aec4dd85770a4311740a28e1b162a149c30e85208393254c34c8823039200a434c88230fc214ac4e19019137d14ae34c88210f7a1d9441187e10a563344431452b8afa2b6422e81450faa2c5429385250c520f5429585550f9e15320e4c7e115a22bec80c8adc8033254c34c88290d961fac41187e100521bdc3f9873b0e563a4400c8711144d00662be869910421ef43b288290d961fac41187f50fc24a1c74890030886111c388893519ca2d542a4845d028a386c1118b150a4e149431481c90aaa141c00c47f38052254c34c88210eca20a436588230ede152c0ca87f310d622144ec806914b1221634c88290d961fac41187e11d221c44521486b92a61a6441185490a9600a4416878910561b3441486cb0fd61fd43f081e306860fe42e983d507a621ac6a6882d0f1220a43f580250dda2dda435d2871d22400c2218711168a20de18e82bb1f863dac26392648fe7254c34c88210eca208c3b781950a9220b43c487e11426078c3f98b8b0dda362a3f9ce91087e268c65446f792a61a6441187f50dee29ac55f8ac1158a10c473246f792a61a6441486f70e371c6c36587eb0c3e00947928a708e371a64411876f146d1bde34c882d0f1220843de88290d9629d45828ae9138a2bec8888f25063e05149be84770c3a0fcc291c5270a430f2c7c8416782ca254c34c88230fc2059c6648cf90e3633d20b3c9530d32059c41187e10a42254c34c88210f7a0e3c0148cb91966328c096845d028a10fc74185248a43296c51a86f714ad059e41187e115a62c0c57e8cd115bd058e0b185e70a4605944a9869910461f8401481670fe620dc290854b10d627ec5008407140521ae4a991e5181d20de53d8a9d1536101c54747f386162a7c50291e5182d059e0b180290a460ebc0b289530d3220843b287f3106e059c10f91bb131a2ec45f48bc30e5a27c20b3c69910461dbc0b390e909d62044508894f1441059e34c854b066e20ac36688290fd621ac2be888504b60a64036807b05c20a6c5de915b13ca078c1a1837f02cd22162e0845d17b121ae5e2888513e520de41b881110c7270c5738abf0e5a2ab241bca8514fe26dc3968a7c8fe71a64410876510461d743f0830b114a43a44358ab10ded148e7658162871b2a6c1c68a9282c722a41d78895049205944a9869910561b3441087bd10521fac29187f312a215f446c8c3918522ea45508c53140e241422e8e1b068647940f191e1025e4b343148f3d0c56058c742877d1e011fce34c88210eca208c3ae87f3106e218c42c8ac890c72bb456289c90e5a2aca41bcbc7151a27dc1c78bb68fe7092434c882110521fac46c877510c6378c87488370af21fca46cc57d1c16187c78a829b0b7e0c5c170825b25e9218e5e289f3110a2a2a291c9530d320c2c48090e910c621ac922843f11b2148c53084eb1611148e41487a3207a148a46cca4109d62b7a454c89504a70924454844b089a094a454c3c31159229657e8a5710b20c2a44ac1650bd122161c78bb290d72c0c0978a5a90c72bac0978a4a90af318c62f8c61004a3132420ce912032311c3888c428e9733cc395ccf7004a337a388c61f0e22085a38dccd119ad1bde6688a408d831d0c566464b81ee39a21b2c0f506c9090e49582428bb319ec44a42439fc6090a1c9c39310c504fe02f813e8b030174870455780761c6a129c86b04a513ae345926e89af03cc9cd4017837a005a004c1c300111036077933a86d30bfc2ab4365837a07aa012c68d004908ce3f08fa10aee3a445968b25087e1a24929419d8d3e20843b28fa10c962d4a0bfc9cd1e6227920b2c5e50bc600a41b4819d02ca10341b2817f057e0da40148165081a0d9434f88210b621a2c6f18265046624b4510857919bd08ce2d8823304420d2c416878910421d9441486cb10461dbc3a48f3109ae13ac508857980921d941a592f9121513ae4cc899c89af29244c08d6b1cfe0c8479286ed0c4607840ad917d070d08ce4ec823316ed09966f1868b00520d9434f82b904ca28841198cde84cb0ae46f1821f0d1600a41b2869f105a1e24410876510461dbc1d78265249a0f3412d84d684cb28446508233809220843b2834b25f2208c3fa812b028a16041c3800f067a3fa4132823286cb1a7c41187e1104215dc74892872032204421f83651d061f243448c3c881b0594014836921d210340ce817f988205fc454440d8d3e208c20690e90fc240646074165857e0da4014869f033a3af40b28205057e2f740bf8884840b20843de88230fea1f840c785771d224a1c8018443087e013428a85010f92081408a81390dee1adc02f80630a4a23620b2c2bf1d7a00a41b4869f10561b3441087bd0eca20a436588230fc213ac5e38bc317322efc4f38e91028a0594349847908fa149c58a86530a9e1762275c02909d60afc34f88210eca2e8c4f88be90a8b1cb45d844eb857e1a7c41187e106d240645ce82bf033a1a7c41087bd10521b2c4f58ebd17c6235c5ec817f127605145ed854f1e190da62f18029057e0c2c34f882d0f1220843b288290d96208c3ae85b106d2151467a8d691336318452b8d8f0d120d2c6f181450642) (ReplayFast.packedGroup 6 0x1b2c411876f03c2187c0538f2516cd07865be8f31194905fe0a383af033a04642be80a90032063c0b289530d3220b43c488210eca20a43f587a310461d74132845d0faa1704314862b00c2096c12f817f03c237cc8ae8163043e10fc240806d05320c5c1f983f907aa058463741e18a8a27c20bfc69910421ef441187f50ede1f84748900308862044102817f088e1c740a281e103ca2a92132c8230ede1d741218b7717d23cc44b24243902225820a3c19d023215f4054801902ca254c34c88230ede1f8441083cf078a085c28a843f1d22051c22e87d50c3a3c9c0b5897f14221ef43b2817d828a148c58a414796ee3cc46504119833a02a400c816512a61a640be81470bce1dd434c88290d9620841218265023229744ed911109da28fa132c8290d96300c58f911109da2f7a121c8290d962de46b7911109da34da0a3c69910421d94411876f028e090c408817f0e5a2eca121c77514aa04645fd417d90421d9441187e1079e085c28a843f1d2205f20cec0a9003205944a9869910421d94411876f04860ebc185819d071a09942f388210eca295c6b4872d1965099641486cb0bd2429c238826508ba0a8c0a289dd148214bc53042a39f6e05540ab8dd50056252a132cb7b1ae614bc69c4243879e0f1428a843f071a085c793812d02d625fc6594217849a090a054c0a9042e006211fc77517a228cc2418d10842f0f1c9528028815300641c080a883931dd411f8bc4815305944a98699003202a40ca81c9075e20843de88290fd60d0c1a582651b82140410b802508ba140c5138cef028a149c2a7853d20fa06043a981531f6d085e10b8ce484cb05944a9869910521fac00c80a9032a07241a188210eea08fe511811919c1072641487eb10461f847f182451d9608fc121843f1d221d2a0cac9530d3220843de8765144a40b467181c919f102a600c83810151051e5f588111acd02a60b289530d32208c3f088290fd61b2c41087650f7a00640548337075e0f1c3ae814704ca06546f98811043e23649528a5884cb051c0b289530d32208c3f088290fd61b2c41087650f7a00640548337075e254c2be83c705721a6441087bd0eca20a43f5826508ba051439685250b822c54293850304be0f542e9857d0faa18ac31488290f46208c3fa85550fa2476415185f5094e12ac88442658d3220a4365821717de204495282e2842f15f434c88290d961fac30f821711b216f4053821f049211dc8d58d34828f05944a9869910461f8441487eb0d9620843b287bd003202a419b83c70eba051c13289f2828f0f4c0b2877512a61a6441187e110521fac36588210eca1ef400c80a9066e0ebc2418c03028e2f7a241c8230eba20846f9857922b9051e4a9869910461f8480c83c710421d9441486cb09da195c18b817d049218640a343d382ca254c34c88230fc220a43f586cb10421d943de801901520cdc1e3875d17d609968ae92a504c90cde1e782451d961454121843f1d2205f4171802508ba32d452c83cd16290b8e6b58d350c3e22220beca551ace1cb465840a980320f1c0b289530d32208c3ae80a90c2e0cdc76583af061637cc10f814785c60bac3a392f4815300641e3818f02ca254c34c88210eca20a436587a310461dbc3ae87e107a60ebc1858df322ba01241c680a908ba05f40a28147026a290453086fd09da1b6432b9347090505f641087bd0a4a14047418fb51f6e05540ab812102f902a615c8d731a72222466886270152443c65143d390421d9441487a302ca0f3c1228515048610fc1c6812d1a9635a481e8d8e871b35b41c68a5a86872efc5e28025178d06564fb802513d9058e4108e830d1d04666f1857921d100660b28019023206540b142398a9630720cac9530d3220a43f591d10a9630b461e8c43004a179c4764163823200640b289530d3220a43f58a9f1526179c1e94119823200640b1816512a61a641a18195047205944a985e70d3220a43f5854b127a33540128cce832b20a4365854b0bce15340ca8b5900d234220cac8230a9620843b288290fd61dbc0ca854d0ba7326c0128c908a9b28fc0f185d2868704640b1816512a61a64411876f0a9a2adc5368f31154d04662ea8343023233222eac34315a5174e41687891aa61bb45b6454d868605944a9869910421ef43b2854d15822aec4dd85218afa14822a6c16300320d0c0b289530d3215342f386990e3620a22a6c8230ede29d47988aae868705944a9869910421ef43b2854d0686338c512902d03910d0e0b289530d3220841a1811982ca254c34c882d0f12208c3b7854b0a92046464c454d9ada296c67c838d8e5a32e21a1c7bd0eca271c5818aeb028a072622e85270a4a2c542a7866f079621dc3ea401982ca254c34c88230fc200640e483431836308c80c8c1c8687254c34c81c9071a152c62180290a9627fc2be854b06860f2c61e854d116d0f4e5508a97004a2a720e4c8230fc231846338c3702cf3344622401982c605940b3801900520f4c0e4888712a61a6441187e11d2210fc80c857718ea14ae74185d487a700a44a98699104620ac366882d0f120724295854b07a628f42be838f06860f2c650854d0c690f4e4a98699104620843b2882b0d9a20b43c481c90a56152c3fa876f0fc24a1c2218549032a2834801857d03c60d0c1fc85d307aa0f4c41b83cb167e)))) (q (q (ReplayFast.packedGroup 6 0x2af2454c1e314f122961cc80e0912b2ad42a58c9c9127073c2b84887a01648f430248859f0e35fa441c09102ba36820b2cccf028a059243bc1611bb121d6585854b1ab11cf639e8a628faf0f143eb805701a9202678b8dbd000a3cdc2ab8f208e770b04404421ba016086c01a873a90d738ec1ba477385ba4cc43b9847290c742b46ea851890af4d3c1ba48419e963d3c23d8dbc906f393c76688f5109908c61188c9c8fa31f4406a4479a08e413423c8e029023043407047f3985628a45ab863119cd1f5e1ad80d51e221f468d480c922e508c666d8c4916e63cc46ac40078462001c11b477b849a053a39dc58f0e751d561848346887b126421e474b8cee1cea39ecc71028a35da10dd2b11fb6402c06f821a8e77183c3eb86048e7300cc38d472b812a05bc73a471d8c8a1aca38dc4991db91c6657185491a8d1c464e5854b14891a3e6aa854b160d0bae17082eb0c264882335c47b1f6d0ef633583bd08f211f4881466ba1fe38dc23d90fa875b15141d68db302b61a3a1d6c15d075a19aa37bc47d08f64322347d2a91b8919ae78484791e150eb60b0815f1dc611e47724379875a0de2318c1450121129e7d78a2e877b38e423b8e3c86f30ef41bc90390c620ef443a8e05094d0e9e3a991f910dd0de61de8379074e092c1de852d10f62c4435186591f1a18c4215842d1f5a15ac1b984e30cf63a2a301c6031c1918d60ae8fb68c630ef44c245459bb6151431843a7874e09347d246319dd63772314c14f1f1205b2301d08b08f6423a2eac30f055d17360fd89aa8b9742f485d84791c3d009e01385ca8947173425145d381de0bc4191875523e247d447345cb9c2a383c23b8e10804f009c23e847b2131009e013909e8af300f401d80048a9b388c23b8e248a8b11f423c8fce881f180c207452f9d5211ec75244ef8e7a13bc9678e328a471fc4290cdd50d611406276871889df438c23b8e2c894f173c2f44483889a268a240cd330a922b6216fc50d05bd11963af8adc888f111c2a5932a888f29bc2a48b688487111c2a58242888f324c2a48aa887f31a2416b85491fbd0f660d886950aba21c471384db093a3d0c1eac03303090f4e34a8870871b1d0c44943438d12392219bc21f058d0c7610f8f9c85d34c0499b42e3811a022417442a386b2097a132d06f0d65097e33d933310da1aba121c547155508fe35092428473429c456844d1ee508ae11588c88467178c64b422b8a96282a102c69303cb176434141e18aee46120e4d0a7089a3e120cec9ef032b151c4f5417f941a151c507417d8aba24ea0b3c6790d61059611c8a9082c7055c85680c9039a3a4a0a3c3d90ddd050e45b93068233187c47e84a70ca5031e1e78514815326dc2a589ea80c315f431484650b79006600c816512a61a6441486cb0fd602a40308c1b186a30dc0148217075e031c59480690bce30e2063c3c70492213c46c8c3880c302a400c816512a61a6441487eb0232031c0a380610286307c01285e71851050e0b2801901520464063814700c2179c05480c7028e05944a9869910521fac3658019023201847978143004a19aa0a1cb2d00d2179c6294061875e254c34c816302ce01845938fa1184501862be89530d3220a43f5817d08ba170403087a310461d7441087d50c5218ac10582630e7247d48c0877b046623ec5008b3102fe10fc7da9109090203c48e581b50286055c7db417f8faa117434c88210f7a3a0c92991690a4a3c0479e831d0d9105f66268fa11659059e2be88290fd6208c3f08b9f118623045d18b0f08ba1f549438443044608ac2e0862b172e098c39a86bb0a0e0d5440b416392a61a6441486cb0fd6208c3f0838112a6210442b414781522402063c0a9023200640b289530d32208c3f08c67174a280c6128c4f028e3cbc59980c70bce31a2063c8ff0eea1a64416878910421ef441486cb10461dbc3ae91110dda0c7c27281df07e6031c42a834d26c6315c906838a828f319c62f90191885046600c816512a61a6441487eb0f46208c3fa87e1079e085c28a843f023245140a38e91189a215c8848ecb1662310425389550be9051e41187e102ce318208ccc5f1d22319a054c01902ca254c34c88230fea02a408c814702c62eec6648b49198e204466285e7199610c4639416382ca00640548119028e254c34c816302fa00a40ca85e710521b2c0bf419590421d94411876f1106172c4e9417f967601a4646417d92a61a64410876510461dbc51a85cb1915058e11f8d28828f085c0144119815200640b289530d32208408c8195028e07240bf817d0bce15f434c88290fd611742e0825f00c2386c314802510421ef43b287a30686289c49b8b550d1e051458a8de3044e058c28385050a4e1af421f88d5221213bc66c417d832a15f44a98e1b08ba1a641d7882102fa15f44a9869910421a3c28185011022058c5108ce91f6a05147db839902ad05f630e87bd0eca05f44f3417f90461fd43b78b4d0486337c63b85e7086233920a3c69910421ef43b288230fc20f3c10b8515087e3a445108cf30a42337a08cc17f0bce051c1d7819d023215f4054801902ca254c34c882110521fac3d188230eba0784012845d0faa170430e825b03ca37cc3478163043e140c21f8fb5090201b41518b5f0532437c72f8e3083cb20a43f58025124d07864a986991052) (ReplayFast.packedGroup 6 0x186c2d388ac812302bc1d4800706f20db414b828105260a340488b630aba268c89a87c5089621346f28958812317a411f85a1214e11342388091012a08742868128843b37540ab81cd0b8502560c481cb03ae170a048c8f702aa062c04a821d006e4e044d689b11366187c04840958316055447b82b322f611ac11b858f012a2d5a2c7c58f04d2294a2c7c31f1f8102be05783c301b105c62f692f2815f0a34057837712ee05c22abc44b0ef51486863851f0d690e8615791210c8e1aba135c2170bd105c60b885e8847317e447a4171815e0a349bd823882bf431c8b981d70d6502be14083a9000e0de41e280af018a033c92e9381113e248448381fd10f902be35083a906f202bc0b88e9902be02bc010826b0d5e448495c85e884d7057c057801f07520de41e286a102e20db428486831db63b720afc379000e0ea4146829305020a5c35083c5015e05c400f86790cee057c303855d04c9057e33c86370d4a057c29f80ad019206120b8c02300420e8422d81710d5a1abc97691210c1105c6135817088b7008c33b85fd02e2488c30383690d6505c601180210c8e1914157849b0c1502be0b880af0c6e21c401c40af82e20db4057826b0de502be0b886a107520de405786ad0d5e07741f680df061a0e3e30386090b1e126a057c3a902e202bc0b4cf530a4102be1d486450c8e18741e2817108b602bc1b686a1052e0a04149828d000e0de47ab838f01220fb40b486830872182a0b4c9a50bad02463f9809102d1116e0c481d503ae1ac21c7c5e90c8e4ca4289877a84cb099429f415f8cf21a9429f853d02d642b4805815e86d3448418683ed006a398a0b8c3c5015e05c42f388e682e30ea433b8679078a1a8414b828105260a340038379226a1dec1d390a702e24bcc2ae853d10c605ac0af82650c0d057e30e85fb0d4e1fcc22d8091871e3684048873d02be0da450c83cd1411116e22d8b470eda2ce222dc09110921cf20b8c6770bfa2f4c0b8886f0d6644ac186889307d905c614d861d0c8e1a9c157803102aa062c0b481df046e05c45ab838f915227820b8c171012908de5868cff0d9d025604a8cda82e30c7c7928269101628644b48a0882d305a45ab8b47167229e46038b8882d305a46ad884919b505a604a8849161a362439e872b197902565638c2b18fe33c404a8168800f001c451800706f205c400c8613046e0bde2c586930c860a0415342a99ffa1ab2134cdb91e0637d40ae8f7a846f001c76585e904a6001e13485e304d2093400383a9125d068601f82a882d305bc74a400784d2085c13483790032093438e82810ef64dec0e4844d000e18a414d813702731a7c411876f0286090c8878ab8826f142476e855d25e618040c281d50d65001e134837900324dec126877b0c22161c2f3871d05260a0414b88bd089607242ca83630062143434180070bfa2f4c89082af0c8e1aca003c69f10561b34410876510521b2c411876f021e00c400c88630aba39543e2816b0306125c09b84e509fe15bc0658e5f26820fb430e80070ca623b449e897f116d001e07180190bd6001c8078df11d3640448068efd08b6068411b413790c61a7c41586cd10421d9441486cb10aa077c0fe846b01c6397c15783ed0c3a254c0038169026e04e411b8164826f04dc4de80a7139108de441813882d3152c09b838f110605966fb8f12827329ac46c8a68800f254c00c85eb000e04e400282f702d205944049323101e3c742ab8f2a82cb152c1c7873b02c904e60248883046e1cbc37e81390a960e3e5958b3d071e2d2a003c007000a04dc2a584b50ca6272209bca4313aa212450e4007809204dc37f86fd0e621b6400380731b411c76134824d06f200643bd937b03920dd22fec6a525da181215fc49b264e1c72134c2bf0bca09a21c6c1b1135509a61c688c906ae09a431782790bf918be34a862f0b264d4221ece6b08791c6e277841684d309a415f45fd919224bc1c643a18c1e18dc2fe80390cd219dc8698802871b0afc1bc801904d3214c307863711920e844bb907106ea092c7a3851504d2092c4299319071917f601c84410e950e7634a83e904de0e721c6c23b1cd61c6c7b442bf913a0d5c464838d0d2e0afc2c5868322ce0e8435088f28bbf02643bf86e8871b177c2fe821f113a232484288fd071a386444b8549131d23f644e85df0bfa087c125823b1192421434a83571eaa1a0c2b98dc70c19177e2fe824b113a232484285de8bfb2274464892e8b7f15d42df45df8bbe312c0d8855d07a60fa47dc8e268bbf1a541ab81b10aba0f4c3a185fd1c4e39b42fd823b223911be34986430b163a7c79d846f0ac6177c1f68753061a23e2237c6430d26035c23786ae91eb4c9435748c986f20ea400c88c911cf183c31b83791d3200e433c86770a2a200c302923921a6379a464c3a9113b0de400c88c9078a031c7f1923926323c9c2f6867b02a2092c3e8855d1139232600c88c90bfa142410285e89193006446486930c86162c06b8f3b0ac60fb4237830d0bbe44cc47c48c992a62ae42238941048623240a148d994ce1cb453840398c6e00e435648d586a20f3478348c9879a3bd2460c9b90a962832134d12b04d1107e6d98f5d08fa107a314c587043a18a21b4c31f1ec60fcc8408e21218a1e1c078847b0d960da479248b7942e078c55942918522)) (q (ReplayFast.packedGroup 6 0x3ebc35942698cd20b4c8ed826885a707cc2e64139a2de433c1a68c18826f04e495385e705ee04dc09c85e305a62502194c61f1d820d0c32a8bd916ce30f415d8de285ef178c09b813905a6254c0c142d3803614242ae92f3030a1f14018801f006621346f284db019a2154359807d07fe100c202840e8307105c0c189b508ca3b3c24041838a96151c0538af30c3e2bd209bc1830bc6179c2ae82d325721acc996813685a7254c34c88290d961e8c09c8863029e0ca4226843f117a4dec2f5861d0c020d4442a84e5263a44b401682d312a61a6441486cb10461d7409c83ef000e152c32982f71486220c6cf41838c221a8c09c814f0bc60d1c3a385e7000e060c0a7844d08960d1c2f386110b0e0afc1f283fd25820a6489683598ae2144c2fe9328857f0d1c15f886f0c8a0d4420a833f1ece13fc8ed435183e607ec14841838bc6112c45e8293052e0fec20482bf10de18740c1835085a7194c1694351821a476c148418389ca060a169caed160a442456a418392a61a6441486cb03060b4c3298ae085a7152461f8bdb09d628ea0c1c8290d96152c32989488273178c00c82d3030604e2194c5090b0e159c0f185430e6e1bca0c1c5e70a12161c4c38611029e4dec35185d90aba4bcc3e28231092e17ec1a882e104fa0ca40c1862886a321e43ce8854827300640a7844b17a60a6c09c41e383c621ba17bcb2114ee2cdc42c89de85a7001c1e480190c221a8a15bc5c9226621ba155cb3d0a9629a2134c65f04d10aa61d082b4854f1a5402d80e107d20e92151c64325710a469bd825e84d7135426986b284d3197408689aa84cb162c153425f8c8e191407042538c1e4982126d257056d092e1f2921a848b1a2c1a88384840b14244408204847f085c00c423b86d20afa118c2652571034e1f38184815f3b0c209401b81b603741f38e52800f001c00d869706ae02bc13985e326a242842c68a1e800f02bc0698245235e001a10bc64326be035c79d82ab1ff9001e00380af01a60dc42ec811c81a70de400d85e508de085c1e280d30d45085e00383790036179411d41558cea1cb2057c0af078a006c1d4869306f205541ad823082ab02bc2f780af06f2006c1d485e5078a1a8c23780d3842e186a057c3a9047e0d641b78379000e006c2f2824b04761764126826904be15641ad81550d021a4c28a80d305460ce47b88029087e38142b1832905c23d1406583ed1e76187444280af19b633c44a38cfc815f050c12180af14a60f341fa814510ee2102126c61305ed092e2f1801a847f006c1d4800706f2179411f8245047508fe00d83a906f2001c11d83c306ed08ee2ac869308de08ec2ae8f4312fa114a11dcab91282050c2238243271221d2118c0d30bda06b20e4ce290dee15320d7c2371e7e06ba048ce310d65006e00d83c501220de484291af1dda085c1228373263205c43eb41af8c6e0aa41ca416989b61ab2063c43d006d025630586050c8e478a00dc0910036031c2ec8375049a04ea00dc0950122031c00d8357125e09e4317401b86f2001c0d78ecb01222ae452981c91bf6006c33d883f0a46034c6dd8287238a032c06483ed11de3c1443f8aa280370724125823b012a001c04880c7035e3b2c5298379051e05a428a801b0cf2034c92e8dba82d302441b986a1051e08ec0038a5306f24c64702886b02aa36ec727843f219a087c55c8a5308d615bc1698f470d4e08fc14887df0eca47a40b4854b046107261bc8007035e3b2c04880c71572294c1ba88570cf620fc47b82370a46034c6dd826b052a08d42b1840101960fb478241af8bd2025612985e7049a024449780c7049a0244003837906ea429c42b86810cf612840e481af01a602521a3cbd3085a05b2063c0c70bb2031c1ac867b0122228c4bb83a10bd2155c5e9433981a60ce2063c0c70a12268c39c80910e260dd2151c5690671047638c854b0f49031e04880c70d2a0dc401c8375049a17a2063c09106ea0dcc350824d06f20dc406380390bd1031e063811c812b03140688347012905c62ae81810d0219ec0b842918b3a466c2ba8d9284d3097c148420195024b5a0f1c6a50f8905a65518aef0e5a2ad208ec6790cee116c28a860b089e12547d440c78cf219dc22d8515263248e47c482af0c8e1812057cd3d0a8e3592048c0af051a024406383c31cfa0a8c1bb40c7851a0ea41bc811d078a054406383cf120619ec79381711b95047604885e7015e047409dc55d134620dc3e2411d875202442f38029051a02bc14b82810526001c1bc8a5302761a0433d835906da097c41f851502d21a8c588877311ee19643f986ad0ad609a420092bd12be39cc6d181e30a5e080431d847b023a4152200caa314f218c457743f587ea1e0c3c281430fc21da43778e911ae904ee14680af000e02442f38a5307520a5c149837906ee1a8409d81690802034c214826b0ac615a40148669075a190470288f7102109ae6f08570846f448c8bd86ae81a715ac069413b805219e428a843f11ee4c6491c8155056a1fcc529813b046e22547488143088e3be43ef413b9602078c09d423f9a9e35fc65b8c651b22211c5c642379b2635d437a92be827735fc5808cb7180e3192048c09104a617a2048c26b0121034e22881cf0d61025606880d3113e21cc49c88bf136226cc326813a81230a3404880af0d46) (q (ReplayFast.packedGroup 6 0x9c00c8119005211142f28e990a96151c3d3402784d2009c1f186951d1e09b4098413787c61a54747826d10c20eac323826f026e0f42136c3ab04e640ec3844269804e0eac1a083e31d1e15ac20a41c5800e08aa013c119038a08cc01341c5804e07141348fcb040a2b3c1fc85771c5e1a6c9ae824284d33e8410284468393081411541c5800e08ac1028026826304642f4410d867e0cbc43d80e0804f046401385e8815f08d44d140278bca0d040138865077e02bc169865d068a15c2057c8650c2e25c473084fb1f5e1acc2b692dc804f0b9c08c80af00520d041f786590cba47e443d82d323b615c413a81570d56071420a8281052e09a447b83bd0a8a072401383ad05e60dfc1ef826d0ef102be08c82e7015e00a41a0864f07de0bdc09882dd1baa15842b4856b1bfe1a8443d8413108a3ebc14b80e3021a23dc20f83ad0a8a07240dc81ed05ea0ca2098c6ad0d6619e417e93810cc615c47d181310a2902be01483410c9e0fbc17b82bf0ac60b746ea85610ad215ac13a8dff1cba1a8443d8413108a3ebc140829701c602bc47b847903920eb401381ed05e20ca6a018726857f0fbc35983e70fe245ec13a8e7105fa198c2b8845f0806430c8578fbf0cb643e487b82ef057d0bf6730866909f63e0217bc60f10a6094c73084fb0ad20bda173c11905ce18dc09d42e78aba1acc11b83e7030a4c644d140618d1a0182136c37f04d90b9630b832c85bf1a4458a42bf80be396a15dc0f524050a9e19d82e684db0bf4230425b87aa379211ccbfd047223e211bcdef0d5908ce102860c8443190c79d41838912124c452413986c210ea08cc5e3023104ae55c84471632250208cc12b04b6179c0d881390232034406580df1e724d3c1534119824e096c0c18f2f0bce04ac15d869f0d2a046409c85d107963bc40ef8220823320a436588230fea253415f82330a8e0464675423398ea2d2c2188cd484431a5479c85af0d42174415d82330d564d3c34a86830a1a14840d64139887e179c34f88290f46208c3b7812b0306096c15d8007024e3cbc34a81390116022406885d10796088477881df035504e6226844b02563db434a81831e5e096c11b81391eaa168434142338d5a39442b8422184da08cc110913f057d0aee3a1850907a6312c2ae82bb0a7a0fa426d8f5a857f335c2a38cec85770f4c625885507d2394204dc0eb013508ee0a785870d2a08ea119c23316990ade2ad84970f8909b61b68c7c84672d241198b4a84432efc1108bba830704ac12d83d90bce0fe40c1425b82561a549bd814f0b0e08ee226844b1eda4e0a119cb55207a2d42110cbc7177a40f45e2421d8a064962098cfb51c9e138a093c1310256049c1f1869510c20c241a085e32669035600f80d483c71c3c87741a583f247ca093c5e3024d04e61368588824f04c409581391d1e0f8c20a81d110c21a542f385d10626049c1e841838306250209cc3ab025504de1d586770cfe0f8c1ce85d0826304ac09885e7029e112c1d583e3057d04c6095814f089a4dec2258f6d0b0e1a54379412b827200649538139026e00641e0912503f204ac09890a7035a145425081818cf20b7a098c1f90782168c22685131e4e43bc3e880ab20b23fbc8bf83b30d521a0a095c131000e04dc095813900320f0448081f90aba1f1424385e31b5e254c5d28c150fd22cca098c007026e04ac09c80190782213c4808ba90d3e208c0c081308273053c225843f0b0e4dec30881370256001c2f39125075e0d44797888712a6087434d88290d9604e40d28347047621bc30e86470c8a194c7ad84e506b1069630886a3224a157428483688273254c5d48c39140e314c634813908ba18d477441718b0e0adc75a412b826e3cbc3458137000e05c400c81a50256078c11081f907821a6441486cb0fd6208c3fa825b0fd20aec2a38c81065208ca15dcc9f190a00942f18ca884b720a43f5825b0a8e2d9c5ac80250bc62db212dcb7516ba00942f18b828443078c09b8171025606941a5801903f20f04345869910421d94411876f21de06b4942816b215a40546f190250442151c5208d39046336ec40c829309bd08866a18cab09da402415d87a083c71a2c34c882902e204ac0d288210f7a1fac411876f000e0c2c0f182210a8e2eb45ec89eb04ae05141c54221800e2f9c5e680250bc62fca0f1cb170a8e2c6a095c1a5026e05c400c868b0d3220843de87651046179c003900106964be4095813183f20f043b781ad02d640149b181e3195904ae1a5875d0b2a2e544d78d8514c235cc8ae812b026205142818df31a5a149440b822108ba11542c141e38a8e326a0d2c13702e200640c0c1f910aa43bc24180aa82e3179c09b80070c224dec0a78587224a05c41a3886708960ebc11d886f0c8a191c7ad8359263a4a34016829882e3184409b9125029e4dec2f5868b0d3220843b288230eba179c0c7800706b60d2c8ae8df300921a8c0b8855d03020ce433c81e3119a0e649798231075e3e240d381a50c02097c0ff88550b12038c085825b070e122c750902305ca40a21b6cc7518e631dc81e8c7a86b704dc30891250d161a6441486cb10461dbc2f380070a120d6c351855d06d34bcc11881a50c3a35821adcbc71abe2eda1a8c5590c861a4c5fe88711f510cc619891db0ac63e5a134c2690ad213ec32e84fd05ef) (ReplayFast.packedGroup 6 0x4f63478389046235c46c6838b18d60d2c5c98a5f1bf21d6c3b2813d103108c65c982731b2608c43b88385197508c61c58c6b14be0d2c0fc83c10ed243bc0d6807b1ae242b4118438d8756413a1c5c9ad026d0e260038c04870b4d8c0b581a4870703b48c84065832e044c041806309960bd4378919f00c905964418005800a05921bfc08520c50dde9bd813686eb0ffc2b8428b87c60eac09b808d0056023c067815305150dc6698800717aa32341a68371043e36a21b8c029023234c21b4cdb722a10b161b88945058a33041b48137185d0da668b83691a1e0dce1b68de286df0a8476c9150858b0dd41628d1306de344468a837316b60c7c78a8d16858b0dd468a836f1a22345c16286870d3620a43658f2516b60da468782e984920462162c3691a1e0dbc6888943127e187495c829b06ea3454313862506e62d6c68b831f0d0e1a6c3649183104620b43a48789058a1bb407384b505d10dce1b48d0f04920dca1bac3690bce343a1b9c1191a2d0dc60038bca86df178c014436d843e04621b4c59500510d862ac81b111a203821adc389075d095612a8241006d0d6608884e683e315e403a41ab8d06451c0928fc6813b018c04384c3239501562f3821106a2007c02a809d03560abc06d8e3522e5027604681f703e20d64187809d200d0d66866860f0ade3d1a1a8c211000e09620a0c14108d909c6259913904e10d1e0748538868b39b47d4433b897612944174015a34e1e5428d84c9002a1b5a19cc04100ea3144076901e865f15ac96b853e865b10ec6f243298876126a191c7ad08e10c767628da508f63b22155c67905550c66018801f04b10c5e84584c921210bf611a851485ef0a3c2d742f185ba402c23884350a7909ce3089124847309cc3218ebf1d3e137411c42e7a3d2187442d90b4800b00146fb82c11e550a2e894839b0516182a172ca79025e2782169c05b0b26054a145c27d05150ade21d84a0855719f43409350847309cc34a812b1d7e190c30987530f1a08e2149c695007104de43083e30db606c435c838d026e038206ac3e31895029605280d484f702345d341af8cf219f40d742658ede099213ad21d100d09be003810c82d319e424940f7859605a2077c0f701de38ca0bec5650c923a7a086c10d0d3e20843b288230ede07240be826f06660f040fc83b3079609945068c0f06962064648426f82fa043434f88230fc21dbc4108765066607241e0859503f20ecc1e582651f9600a474490190ce228544808819194509967b7926c82fb09d434f8823021a16640e4859502fa2cac1a5868b16e21a7c41087bd0eca449430d89d516ce20640a283cb070e0ecc1108317067e0cbc5b68717055616e45b485030a4905f613a859503920434892861b02fa00a434585eb0d3e208c2cc88210eca20a436587a30fc20fbc2228cd123560994276888925c6460c24284cb05ea1034038863304f60c8a132c34b13be2df4132826f103105f60e4848904ea1a7c411859910521b2c59b81c9164a151c2038b2f02fa2cca086c69f10461f840e49125021a184c18585771d220a4c5ce868b087e208c2958bac85271a7c41187e10392449408686130616165480c8028821b07240868b9d0d3e20843b289eb17b22eb4377813d879609fc14983b2821b072413a869f021a3af424491250b2a186c2f584b110421d9441486cb0f46208c3f083ef031e0adc0148443088a3a2466884ed111211fc24291ab0ce215ec8c184cb01de00fc18b83b307963c1c1c182d305ea04f42e942d390461ecc18c87050c66151c25b87ff0f52124215bc8290d96208c3f085950a8e2e840be82b7174904368928595021a186a15bccd1005104365d48bef13ee20843b28bb720021bbc38382b7079604341d942bf83ae252a155c5090305078e0d281e322e509d60e48341078216541d98665079600a41c090390bca254c34c882310421f843b282ab057e0d2c2cc82d30aee406413a881685a72e3c6688b6e857f0c2c80c8bad13d61bbc5ec42ab920240649438b2b04522e720d7c1af10050a5e2ba87d484df0f2c11041c9800e01bc0e48027043e38641f542659f422e42119d23925dd01be18e8027800e01bc08c860d046601bc08c802717ba2b6c62084eb1479009e013806f02321834119c69503c9009e2a58119004e01bc00c8a1b15ce18341198e9915f62bfc34d88290f46268c014843f207908fe0d8869504be1ab47d385610dd501be003806e82571a54132406f84de01bc09582bf0d2a079415583f9052e1a6c2a4823f104109be037812b04de184c15f82d30d2a0794121840704ca1d7a169caa90d2a07942038add0b16190c5fe8273226636d2137c2bf0d2a079413742bf8d2a0794115423f95be2a0c41d8aa882631a540d8863710a604c2037c007025608fc03786950a8e0aac14bc3d905ae4d5c567423f825608fc30982970d2a152c2a382ab080e1a540f28af304cb190c13982648557090c0f2c5091102079214bc12b023208ac0d882698aba1be211fc11900de3e847ce823f080e152c22382050d8d08fe7d082aa80df01bc096822b040a0faa037c0270232111403741318b4a0b94356412b84d2009c09882970d161a6c34982050256009c11f4297840a050a13acb690a062d9a137cfa1088d09a60138019000e09a474c85e50456090c203846484d3))))) (q (q (q (ReplayFast.packedGroup 6 0x193c182908c8137042484784bf0236038c15d87b9096a13ca020c109211e12fc08d80e32126010483f81070206405c706809b211a12a427982bb0f71026e849804120fe040c7068107202e018c08d8109211e026c138882703421ee2138c04120fe041c80b81bd02063834084908f097e046c07180cd0c4e09c484482bb0fa615542948fa88577046c0d0d1f10751026e706901701020424847811b002e1b4c1d440418102018c084908f097e046c07182f50c961ed43ed8e43038e0f12008c05f2116018c848811b0212423c07e80fb20fe405c008908d010e010484982f50ca20aea020d08d01f23834084908f2122046c020809b2111010625f80411f79026e846808701f6405c0de80fd20fe03e470680630212423c08d80cd0196026c83d82ef0d860aec2d8864f0c9a05b4014409b80ae423407d901701fa41fc07c8e0d0212423c04d817b05a216ac1a8417b9c1a068482b409b8846021c0318109211e12fc08d80e3019a032406586d30dba1e5426b87bb2496119c84384f90b62146c327864d1f321a9c2ff805a802303ec80b81bd01fa41fc0318109211e12fc08d80e3013613e4325864f21260c1483d82ef0a7200448e4817a860b395c2fd85c70875004607e907f00c6038c06680110836489484491d900ae0ef20bdc11b0212423c07e907f0c96424c25f80e31db613e432780fb202e06f407c8e0d019a032423387fd0a3616c47cc85fb20f620cc3e685550a5210e424d868300661a540ac409b81f6405c07c8e0d00c6042484784bf0236038c3da817b01fa41fc06682f505de424c83d8601093a00d41ed405fa1220f3c04d908d0866017c75780fd0609017e84883cf01364234219805f1c1a040c182d07f05ea0bbc1ce909280bf026c84680bd0236038c02f907f020e405c78f8161033646f440d405f8236017c3dc80c1a3e2201a04dc109211e12fc04d87b90f6e47c437080c120fe03f40838eaf202e12a41cc40c18236042484782f501823abc25488071c1a04041cc9016818303e470690930212423c06083052111026e08d8109211e038c27984a9094a3abc84480fd20fe0bd404d43cf8212423c848811b00023abc07c80fd01f6383483f83cf0c96017c849908d01820cec84443cf9c1a017480b8109211e12fc08d80e30f6a05ee0bd8e430c5a222c7f8417b80ba1ee43da91f1002e000c03a405f82360424847864b232a424a000c109211e424425f811b01c6033404080011f32017c0e387db02f50006084908f212212fc08d80e3019a032c0628001202e04049f78e0d20fe00ec03b87ed0dba12cc3dd90890c96026e06090928017383401d8109211e12fc08d936880030204084908f212212fc08d80cb079e1e2c00b805d0002002c706810320fe1d4c84684a90136123c15c82c1057a17ac82b900720f50f3e08d8109211e038c066817b8f6a13cc25983d08237046c0bd811b019a424c1e783d19ee242221e7c109211e1304071847d1c1a040c07c907f1d5e19442598f9b0749046e084908f01c6180c845810301f2040403184bd08ee41fc75790172112020408d86e1008a424c17a9225036e06e41e2cff10787222c7cc4045820641fc0318109211e12f4080901701f23abc040811b0dbe135c84380450d564242022c10320fe03e475780530212423c080901702361b7c8fd83c30dd21eec25e80e3037a13dc32780448787042484780cd095242341dec42d1cae1274227907b0bd616ac85b90568237014c1d284a9211a10b408d8f1e874b210c1479056808b042484784bd00c601141d2908c8237113c08d85ab20ad0e9607c8eaf0102040480b810320fe0a3c82b82c1074a1b7c44c8f1e874b10b407187db05de0e7672b907a808b03e475780810202405c081907f0212423c25e806301c6033406584a908460a3c82b804510860b0436f91b10f16135c177848f210e41ec2f5864d10da144c94f410981fe04147578e0d074a42a41d2839d2126042480b80ff1d5e038c1de8f1f0db21c940cd81e8877b06f40dd9091075b1aac84343a5820a04241c5439d820a383407f8eaf0076042480b80e3073a0ef447883a5071201d21d2c3bd2116132c1d69091021641fc17a81051c1a017407f8eaf0102042480b80e30da60e943ed81b71fe10ef61d69091073a4224085907f05ea0414706805d01fe3abc01d8109202e0ef43a9908d098e12b441a8ff1074a42a21d6c39d021641fc17a81051c1a017407f8eaf00760204084901701c613340de88db23e20eb4478922f077b041408480cd01923ccc31643ad9c1a405c1d4c38910350e9636a86e10da60e74844810b20fe0bd40828e0d00ba03fc757803b0102042480b80e3074a135c3ed908703723e6408f83a9095a423429d818c875302640c79218874b132c263908b1df642321cec4592116132c085907f020a383402e80ff1d5e042480b839d0212405c0de83a18ad242421cec8db23e20e6e6e78f1e8733108478f438ba02e38341c4c1611e3d0e1611487e4852300cc98c89a3093504a6107846b1306435c09442318522193209eccbb027a1a3c1188f2f0bd104f6003813d1b1a3f946028d2b0b3611146aa413d827a179c6ca413d9726001c602813d19f60c7c6aa85471b061574284853f02d64e2c09e8cfb07960f346258c6a8463185c893868e827b04f495385e9255a) (ReplayFast.packedGroup 6 0xc048e640118dba201a006c3b1010615440bc4001802e010475780f90716010475780f91c1a017407e907f001a424400b9017037a04248478001097e004408d80e3019248dc36986d90dba1c943dd90eb03da209c7f8831b1c85010678f8109211e00348488017202e12fc08d80e30086066c04d908900823e0c04c40418002042484780cd0952010200bc011019a03240658f61020e3abc83f82dd002e1b8c06480cb019a3d8475781011c1a0004084908f033239e484480419f52423200bcf1f0192032c0668f611d5e04047068011023647c440d815d00163e62000c00d00221a04294853f0002063c00880c90e6d002e090881c8003017c80b8101002e3abc006909100a602f4000800b21160104846405381c60424847811b001a424425f80171d5e017c80b81011c1a041c83f812501364224008855302063e641c9908705e6014a092c0c10fa5017e00b8eaf0212423c0069091097e004408d80e3037a017c84383931f32026c84481030aa61f4c8da8c591e3d040e0069091019a146c7b8908a813712cc7c188b280bf00348488109211e005c757805f06ca0fc483f81030136383202fc00d212206f4084908f097e1c7c02dc7cf0aa9005e084908f001a424425f8011023603e407e80fb1c1a41fc80b805d002e0e4c84383f106ca068438f401781f6405c07c80e31f3218b42dd872323e20a92006c011023604240718017202e067c006908900be383402d83390db21c940f48017202e04947f881911e3d049600690890236042400b805f00b6383419c86d30f160634008908f019204940c3883905a1017e0c68017202e004406480f91d5e017c0c987371fe106360069089002e405c08d8109211e063c0c6810301f241fc75784b311661ba43dd84f521261aac843841507e232fa0c6c18f001a42240088017202e067c08d810901c6383402d91bd0671017e00690890022005c80b819f0236042484780e3020603e483f8eaf096622cc37286e90e4a1eec27a90930d56421c1f881ea801b004400b9017033e046c084908f01c60034706810301f241fc75780810832422c03184bd031a3c7c02182bb012e1b7c0d087db00be421a109c42d2119067e0dd81b9210e0e4c7cc418d83363c7a032c59f1fe1003600b901700ca3e640dc806d00b601740088109211e038c20c908b097a067c07e907f04ea47c429c907b043206340438083211a3fc4092800c831b01b400b90170832422c0cf80fd20fe01740328f990372042484784bd00b609d48f8818d00da005c80b84192116067c07e907f0212423c25e805b00ba135c36982a480cb01b402d805d002e405c008811b0212423c07180c9072604840ac908706ba3c7c01e841900ea422c36984bd033e03f4006907f211a021c26b405b802e004433f867b0192016c3164017802219fc33d80c90202383400b805b00ca3e6200bc0172112031406680cb1eca41fc0648f611d5e0404706811b0212423c10984a9211a10b42ee8ff1057620540cb8f1e8427046c40d86d50dc20044065928310860ae410940178192032c0668f611d5e040470680c51eca41fc008801705bb0ae41608213857a415c83d8213055d005e084908f0966005a168c52905a10aee008867b0d02032c15c82bd05750b4622b908c85774ca483d42a59c1a09d608d923680bf0bd402f42719c1a01960ae8f1e80a7383401d80810236038c924404582b63c7a008c01100a6422c13a8eaf054a01148448109211e12cc081907f0236019484984f50f6e1b841d2406580c6042484784bd09660eb40809017020641fc04084d70dbe0e92022c2a50202405c081907f04ea3abc0408109211e014c84584bd00c6004407180cd008a12a4846842d264e17742948ff1036e3c7c4028065233e424c37882711f750116152810320fe09d47578109211e014c845811b0576415c42186e90f7613d402290928577046c2d58028854b09d47578053211638341528109211e12f408d80e3100e4c0436e42a584ea3834757811b0182004413a80c5019a032c029908b033e405c7b2907f0f7209d47578109211e0044254908d0a6e046c32590931db620020cfceaf1c1a042484784bd0236038c0ef82bb07161c8c3dc819f211213cc39f84a91fe2267c846419f833e224213ac11b01f203ec7069017071648dc084908f00a6422c25e811b01c61b4c36e87bb09f2004402980fb202e03f483f8109211e422c25e80630236194484983ad03430f2c1f884d7082a24920c6c0b9210e017e355909280a7004406684a305b9005e08d82750ff10046848805f211600447578017202e0404020800b211901060808e0d00760104084908f097e046c3f6810720fe0404706808100c6042484784bf0236038c06680c9096609c4844907b085a0bbc24e85eb00a6476491592251e02070c7cc8ff1023e054a029c2bd05de018c15290b703fe415c7e380c1068e070c0e38ff1023e3e6200bc0410102018c084908f097e046c07180cd037a063400b91cb244a1ed415d91d909e6383425484b302064234844907f00a60ef20c6c0410212423c25f811b01363834081907f05de41ec0d087b90f6e47243d486e105a2423421184a9259610dc246851b1fe214a40c68f9885a3042484782711086415c10883da84e312cc72b842d2111068608d8109211e038c27984f90952)) (q (ReplayFast.packedGroup 6 0x39480b80591d5e066c03b804080b3039480b80c121123c7c004800100ee423c07a805901ba12e426c9091021e06f40f4818f032205cc8ce8ff11c1a007c62881870da614a402d40598206046c07280591c1a05cc94283c7060e036429d849e80b3002403b908f0182422462886d90e4a12f4031811b01ca405c07a808f1e3e000402c80e105da04947f8853b0bba474c019825f02bd049604181b703220e0a08dc0e5202e01dc84780f51e3e002484881bd10a2043e081871f021e002406090890e4647c46288e0d239242440729017103e01ac00a805380a63e62087c0c1211211dc08140e58ade423c08180090182422408d8e0d18a247c4078805d01ca3abc000810f1f32207407381cd02ae007c7f88083024a070c0e09091210e0fa41654125897a023c00091cb05da038426d909306fe0bd483d924120fd043e04b80090182422408d8e0d18a21b4c8d386d701f1025e78f810f0222025a08dc0e501d701ec75740e59e3e03947f881970ade0102072c0811e3e00240738f99022215ac84881c701d63e54176875321160c5c28d879901ca03a47068109852a41fa075c0e71f3215ac8488f1f022203048448009211e03ac081c753211503ae23b84bd0dae146c385879f0c71030678f800901823abc3a9908b00ee423c02080eb0336065c80b8ff10e9a383430181f10da6039c7cc801501f315ac84840e7823e207203bc75300ed030602b8001233a0e8c797875680cb3c7c0e681d300ca405a05cd27100e9010684780eb1e3e010c00480b91c1a010484691012261010605c8e0d211e3c7c02180090ea6180c02040b9817202f600082348173423c78f80430012422445986e30df604d478f811102260f12020c4b5008101de03b800c81373c7c62c87030dc212bc2104077a116133c0008077017238342b484ff2122026c757804f23520e040b940b980ee422c78f800900da03b41cd86d30db21c94059818f03363abc95d8f5f0a7623c484880151bbe3e62059c0090ad207a40de909080ef422c0ef8f1f00123fc40898191036e01dc706803d01da02e4391872123e2465c03a8177016623c205cc1df211601dc70680ed1e3e3fc40db8191001207a203bcff1000215a484880771d5e013c99e919c816714a4895409b801a020426480631e3e002400081bd01ce066c8c881e905da1c8c7e491b503a63e6428d90b280ef3c7c02180810992018c00481130386065c2b7901701ce1cfc3e591910e420ae4176919702ee1d04294829d08821c0483d406b8a360f0a02fc001011a13a48488f1f00121c3426a90170ea203cc0de8ff1032214cc0f493111009016678f800903b607440eb8f99202e3fc40c885ba80a3314491f833a808f06fc00491a7252e1f6c8ab817505da0f5c1bd83ed210d011684982f520fd010640d80e50e29005e00080b905e6424c2749086802304dc0ab400d8ade405a004c045202e00242b7908e801300440048045202e117c0008011008a405c02081fd002e02cc05e83ef001205cc006908b057208340f382db20fe48ec0bd4041802200240b980450082405a00bc0110012011480b845f0002011480b8009002207cc0b98e0d01e20fbc006908b097a018c0f3820d20ae0b5416d8016808307341388f9880770fbc70680f1010600ec960840b210e41fc17993f68077015c000905f20ae0e8c82c82d5002f41fc981907a8023002402290170022383407881a31fe206a4006908b097a018c000856b21221a8c0e180172112015c82f9059235205ec83f82d523e214e483d40178012011480b81a31fe23c7c0088e0d0ad642440e1815d1f32073401e800d09ca180c08980832116106c07884bd00ee49243f685810dba0bb42528f1b0f763d8484684f909b6189c849401180f60022006c00900f63c7c706800d2112011480b815d1f320734005881d0066055c155847d08e21614014400d808a010480b40098002004484480091f3208d41384009807600448448eaf01d613940229017000207340ab815311163c7c1bd80310056043c7f8804300be065c028908b00c6016430182c50ad6424400481c3211a011c3568397210e005c0064059808a1d3480b4051808a405c78f8eaf11163fc40cb81cd02a6043c008908908321d4c84880092119005e1818016808f0c2426d90d6807700448448045202e1d340089089053216ac02c8e0d008e3abc02290171e3e05747cc8051211612f401d84a90426113a01dc03b0fd90146215800b0a260142023c4e5008a405c00082351c1a180c020c42b0a263c7c0ae8f9900160142008ceaf01d60004259801108ee11f48458e0d051e01f414a9057004641fc1608843084a1b9c849875905ea0c92008ceaf0966011c020806b0022026c047908d083a112204dce0d0966011c022901700be1fb2008c0411c1a3abc3c9801080d70104706907f1d5e030425986e30f561ee43fc884309ea0ae415e9057212641ec1088745061e0ac484685eb27d901462e2847080833abc020802300a201ac82b4097903a3e62035c4b3008e0a5483f88430dc61ba43c887bb09ea424c212806b2115017e26084bf21263e2c848404580be01147cc405f91160e24706805380024bfc78f80011fe206448e2807b20ae3abc14a907f268642748434041800201f2006d07b05f2003200bc081055e0f6c15c9093012e) (q (ReplayFast.packedGroup 6 0x9cc185861f13e61a4c00b4059863e09244e6405784b601e2029d0231d6e066c79640519a162f242138c80809f2f042a38bbc809307ec0f9824b0ab20382023c6ad03c6011633c8182808338bc185403d85160c2a01dc03b007a04647fb8bf71752358c440855d10c62fbc3e28bd513ee1d4c0a2869910421d943de80410796206416f834908ba1bcc3498c028083114c601845d051a3eda01ecbff00762ea40868bc7222e20843b289f717de1cb45db403b9fee2fdc284869f10461dbc44092f318961a540b583cb0de64c4c5db402b80321a5400bc8710339005634d88230fea0c2c2bb89cd002a17d415089e4802b0c2c71784ab13d50036231857f0b79002e7ad80098aba21c418a86b08003005c000846d086a002c28a4001801642240008e0d002e0164846800909a20144847400b802e10ac23684251f6a005480b800d0016274415585c4801b005c26e90910002383422c908f01e2424c25c8f1f007a0164846808700123e640e3800d20fe0bd4917400d802e13748488f99038e000470680f12126037406f805d002a405c02c908d010e3c7c004800d0da647c48d38dc906b2421c1bd91dc801b000470680f11e3e00f400480728003003400a90171e3e000403d8eaf0082063c0cb8ff103963a7417e40178076005480b8017039a000440e802b0246048400881288077005480b801700b2423478f8009031e00ec706803d012e039c7f8856b0ade42448478603038614cc07891188077005480b8017039a000497f8152802f422c00a90171f32005c28d80f8802f00ec00b8f1f1f32044402c908d2116108c2618063002a405c04380470e061ea43708831091e14a42f58045212214cc7f88049031e068c7578043013203a404f86bb20fe0ae40ff829f1d6241ea024c015202e072c9e18186808f0164846908b1f32005c21184c300763c7c0888063002a405c0438009000242cc0a686d702964dac0da837b21223fc4843828f20ae0124023848f0f561af40ff820320f6147c83789a1061a448420283ff0aca1aa40c482eb05aa487a023c001011613a402c85eb11d2147c354824c80773e648458059211a3c7c0048e0d007a011c027803b2595013e00a90170ade180a023cf992116146c8488045802a15ac80b403b8f361e7c8a586dd10be42ca00bcf99002e423c006c0150019005e02c908d002a405c00084a9094a3abc84480570f3a0e8c3cb818f1fe2005c078874d1c19005e0df8f1f0222422c00a901700b2423400b8703236a465c04e817705da14cc84881d11ec2138484982f505f641fc166907a802f06fc2728f1f02220164846908b0986018c00a9017010e002436b909103a21d347068603007a01d401d80470da500560048001002e06f400a908f018203d4757804f21123d140c781e90e46011400a80c11d5e013c84480570856113c2f18fb4808b00540608eaf2116011403d8602808b0164846842323e2472400a908f01ea3c7c0048067008a41dc706404f802a0304757908f00b24234004805100f6383200acf1f00ee4224025801700b2423400480151fe2044c0c885330047008c09a401580ee422400b81bd00b2423478f800900be3abc00a80ed01e6383483f804f08ea1a8c16c8052802b002478f8059211a005c0de80772112017c757805b1f3201ec00a405f895a16d200ac0151e3e01dc844804b00b2423400b84c5037a153c04380091c1a01741c191cb031e47c46d680750a7a23c428790a280b7005478f80772112012c02c908d002e13140de808700120004088848b00b61e640c78eaf0a36422c6f590a280a7069c900402386fa201200ac0151c1a017c00080452116428c011807c808b005c035851b00a5005603680770002005447884d1008a13fa00ac0772112005c00a908b272e428a00ac0091e3e012c05a80750da60bb402c908d098a000475c80150b623e64044907f00ca023426a8661046200a2046d0930c4e01141b8406580b242340e992d900c9017e05a8f1f00ee42240258059211a002402f8f99011a383404d908b11e202e204dc2ed000213448518473005e3d3484385c90602424a046c05f1f320424044c00105e60bbc17a908720f6424c04680c280bf02ec02c908d00ee422420e8f1f0096005c0de80870012044462c86bf0112383404d8eaf0166017c83f40b3809e0a1c82b820301c9017e02c908d05e60bbc17a908720f6017c8494089a2961b641cd40458cce19740224077a51a38340768f1f00ee373c36c8725016501de78f818f03363d7c757405b895a04ca00bd09100b6005c1d080c101d6180a00bd0910ad2002478f9091017a383401e80ed00ea1b4c94b91a723e201dc02c908d00b6422c2618063010e0304757805701123e6408881b902921f6c00b81d703ba3fc484383d70e810226848807701823abc02b8089058a016c8458059211a130c21180091e3e02f4706803d01da01d4369879508d21a348f88063010e00040ed8017036e067c0dd8ff1210e047c85684e9072e424c21785b3006e07fc35b8115022e1f0494c40178112016484684c300c6021c00087db05da005c070907f09c2424c1bf80e5a48241ea05ec0bd00ed030678f819b008101de8448059211a016c84584c31e3e00242b4908f01ea129402884f31c1a1edc370842101d5016e26e846d086a106428a40599e3e) (ReplayFast.packedGroup 6 0x1c019408b90461d240428081058e087c3b787e3005e09bc08c8918806700bc13788230e92020404288e1066e04640174013805e208c3fa80350066400c0098fa1000e00f2009c823006a1dbc03e88230ede1fd4019900300263f2c044c30b0fc6247203ec8ab0fc6004c4504033800e208c03e80890066208c045807c80bb00bc040808500b9022e3b787e306ee2472044c02f010a382c2f1877480fb1dbc03cc00700ef1fec4704035806a014a02ec36d058d00d6411876f000e00d2029c69f005d00d646587e3121100be0178009132900be2a3897880431434284850b006a017401b401d828a2352008ce45025900161a080050022094c27d84fd003a09dc95989a1054d0076002860f0682197427d84fd003a15bc03e8021082a4484057838e803b0d04002860f0bca179c32e84fb003a0a64119856f108a105416789a3071d007614587470c0e1644188856f082900469518005a2be179400280530022179c2b78137064600740178743089e1c6a008d15f0bce00a443d800500a617941a083ef0c9e07ec0f9801100ee15bc2b580ef255a0a147a484bf064613bc12e831d010201e417683270eb23c043358dd680f30d0491c823326d901de79a8fab02ba387a029c0050bca179c1a084151b7607643f8839705a500161a0828f00f61ebc03c8845082a0f041e5917b004e01dc029884b000a42940b58b4705ca239203cc28f00f61ebc080807d00420ad411a85e700520d048af802700ee00145918b73171a0b942228f40800b223c002812f177101de5858a791c2e2ad203acdab12cd00d601a86130b220ab43038bb50c1501ce0f780b680db1bbc132876680d7001c02d4067851a053a032c3c701b1018e00383ae80bf00240bf400d8d1a003202ec3c70149016e01d8c0a80b319dc2fe40578c1e086a025c36d240d011e34d882310521d24022c6cb0083442c1048f2480670ddc1854031845215dc1a682a1240e26a446287610eb6012c1ee87ef23d21ec416185f10bea42d40748197095a0c0426381c1239d00ae150915106de0b9c3ad400b8162226c868400980160814004400b8012157406b86c100161a04020400b94620024360855d01ae1a4c1964009800e00cc0058855005600c43a1855d008a06c434a8c4b005a002444080e1020a142428c87c513461bcc0d5835b040d0116022803306264bc43a3800700620ebc00588550056139432e827d050617a4326816d0232053c4319373027a36ec1708a29149a298c51c89e108ba0c7c28b4045800e00c41d78033001621543a1855d0cba17a402290a7134600b494687130531011606485190f8a268c0ea8e9725424dc2020c53d1d2e1452019c0330aba21c433c853d0016215401580310bd23a6442640338aba0f4c01886b310e219e4979906f0a7a002c42a802b2572204a015c55d099e135476f400b8e8600cc34a802b00160792015c03300560f4a019c03100663a642ae8041039e011443886790a7a0fb406f884c808b01040e780311c25010601880331d321d0c2ae86b10d6619e431f86410a7a4bcc7ad8200806717a4018855d0bce00cc083804523be1acc1848f2f041e0102022c755012100ce2ae87c50aba00cc359803110e219e4979906f2572204c06f82668067179c3a184db0bf600cc7ad864d0bee010407d800700621a8c43483c880831d0c2ae8983017e059c979403389b6191c42640318e861574020803103f207cc7d181fb1c4e038435886b30c8e19e410092f280630104019855d10aa01140238871046e1acc33c83e70a7a0614018805722424ae41484047808a2154020855d00b2032402380d700ae3d0a023c05b10aa016402282f10aba032471384fd0bf60de407f8105008e00cc747886303ca1a14353841500ba0a340138165027a2c8c5bf8b3916ca0b9422e81451dc901761bc80150e22049c10f8e411181016e0228059019209a202cc04510aa01042ae87431f6619e4979805901b6191c02b405980821d0c42a80e100b2179c98e40598aba01047c0804510aa13fc950813a808f21540208661021613fa022c8550aba011c1d986b10d660c240858044808f0f04020855d0e860f9c1f2895c808300cc2ae80df019a03740208855099e13540238e26808305f406e80cd01be00cc2ae8e8f03f2389c26784db01ee1acc0038679065e4b041ba8403080a00c400f913d081e007c01885a904b100ce2ae83bf254a010402d80590a7a00cc24b813a8067016c3a183bf01b200ca02dc3bf254a199489a855d0a1214f48bf8e8f00b60de44408fcb1ced016e0b48a2c8067157402080590a7a0efc24e8033030a4b5c064855f1b86129a02cc6790a22034c35840418aba4bcc2a082370a1e136c7e5849c8057159426d87c4802f087c013401593f200544f8801700b227da00bc5e713e227e400ac01704de005200bc19513de035400ac015005627ca00ac693002a190c00b402b93d2279c2d889eb19a21f84405802b13ee067474c8014805713b4888805b139900564fc801513e600ac31e89f70c3a010434489ec80830c2c2bb80410d36208c41487f50d9639ec4f5401593f245c441486cb10461fd418585770d0e447c10f8041002a017497589ea80bb27dc1c0802680b727cc4fc8f7d05d227c202cc0a913d227ac34f88290d96222430e89eb09da046432b805913ce)))) (q (q (ReplayFast.packedGroup 6 0x1c5fc8b890452166c657405380a61864893801680a7017c6c3800717f22e2465785e71b1201bc678805318ba1a5418f834d1a8e00c42768997047e0334039813d073e44447b1880b101a0f2c3ae87bf0d623594007854f08ba1a3439940738d2a021c110405f971232bc2f38d8900de33c42f1805e80df179c6c4801704e643bc037931d01fe078a037cb89195e361c1509285002e07e46a3803109da001c5fc91db03c6032c07e82b30766387481383cb06d20584007405f8fba04f2029c31f079a3f5c3c08e4d07e6361c14d8d7f0f0e176c95c4017802e27042a58a3b002f00a408e8053038a04bc16b80171b31014e0298af9000e2a1c2f1806f15e1014e5728af915e6014c1bd845d05ae1a7441487eb10461d743f08007150e017c57885751d120a5c4fa82ff0416098c362873480bf014c0038a870bce2bdc0128af5023209240428a7280a7001c543805306e62a62029c1c900a50146013821f000e07246f18e3e808b1d841ee8044805300a402f80070012046401882c5043e151c028405f9a16151c0048d1e8093093c08c40378362017411f402d800a002416b869b1f422c64674402b8f7a1d941a58ef3028a0e1c2db852480431d6c6f9401b8032001600282e9003600140048007023200b401086110b0e02544918139228e0aa45e9402190f6001408c801b001200dc1e081f910ba00848a3802a806f0014004802d0232087c003822b1bc6050a016c0050bc60f8c2f3801b0092034409b402ba24a3d54015401b803600dc002811907821a8c42e81b3015641648bf86a90765006e00290a7000a179c34a8693001200b45e9801b0312055c43d811922c61dda016c005023200248f190cd042217541f28611005900de00290a7000a0464127823d0d2a07cc0ab81f9001221ec0c49163006d016630882f6805f1844743402d80b21aca002c005078212240fc802d005e017c8bf85610656269c209405f800a00b401784890ad2017402f8a2d1f65017e002802d070244d2017c3e7076900b600281f9091200b41f380730ac60cc4017402d800a017c0048007005a43bc0f180a101fe0cfc8bf86a900ea094c0108da680eb017c0028009005a078c87780ff22fe1aa40fa80cd000e44942f4828102823afc30d402d83f212241d9808d0ac200b202fc00507c60eac13f404985161742002c0050d2601241f1826d1d1d01261378007000a002401385e500be0a3c14682891bf60c640c5887b009210541f381591b7628aa02fc3bf0ab20a34123904f0b9e14b48ce929d011e381403a40058122001c2f48005002a017c34f88230eba005c9034091851a009a046c3c1016e104404988ce811737cc9038c0e805716b428a4013802600aa044c6890a4d021e321886f02e20e44194407f8376130407a83e10efa01fa042c2b9010a084434a82a8810b087c042880d2572187432984e51e4a05b4151869509b6161c9bd823d049e0ddc043900b051a09e414787d909de031c5b08030810f3f1c1af8344810b4564889400380061e3a041c003027d0206001919280ff000c907407d9b76003a03cce4b17e501de2768bda80d72fdc5c38fa11af9017606580cd1dc1014e578854b1a7d00f6130910a806b0c7c16b871680670b5c02340318062347c642834d0052046410f83670ec620b416b869a8063001c5e6402d8d6600b42b8402fa2fe07e405b810b04d613fa010c1f9078219e434082b7030206b2009c0030061003e0048a52800700bc6cd800700061dbc017869b0d1223743f189148007001c01a80210ede00cc009802f00fe020c04288c712fe0ee446183490d2a000c03c85870232261c34182411ea9000e04180850ede004c1db897f077219b43388021118600bc1e580330d2a447c30982b910521fac0078003025608bc3ba8729233214742df861d0d5d00d6010876f0e9200cc00980830102021400388a1118e419c4bf83b711d6230c1e58695072900863b787e3005e0d8c01a88ab00423e74174807680431dbc3f18911006a22ac01783630f6600cc03f80870102087c08c802700ee008428a843f025a12dc3ba85e5123e13b4486403586c61dbc3a4802f010202143d8808b06da01da019c05310461ecc3f08033006a25b4043808112ae33442228775096e13b42f289ae806b00cc01790031b3a1fda019c0330eea014c41187f50ede001c0438085011215f42fa403380a6208c3fa876f0e92001c017801307de006403f80770bc200cc2c281190a1a142c10f8255006a017445d4035805e004c0438081010a419c45088b91ba236a2019c02f00a6208c3b78007010602141a480770232087c6d483b9118d004e017869f006a208c3b78013006601ac003876f255a01dc3fa876f0e9200bc040808504de400c03e87b1007901ae48f87e300d500ce4118033123e18548a7802f023222ac3a48081010a0cda019c00710461dbc3f185e700b5004e01a8013104600cc046802f04de02447e5899a812300bc1748032811b1fd404380850bea3b0419e866f0ce21dd430e87c30ede020c04380850d263a7c357854f079614d41dd8009122d00ce017826f10461dbc0418033011a23ec45a8257123102360178119043e001c3b7808d11421f8c455408d8e92022e0408085058d00ce017826f006622d43a788a70232208c3ae821f12d637cc45040338116) (ReplayFast.packedGroup 6 0x1f84410800b004e15dc9438e91043e01340a8800d175a235c4698bd900121a24000802b0a060d843e48bdf06a60d54001400d804e1a7c41187e1250e3a44026843f0aee20a43f5882100160894741800d121e3244489868900561f241b0834f192e000e012861f0005003634f88210016494c20386891a6e258c0214003801a000a013c0270016326c1c081c8804f0724005806500660d34005869f1b52208c410821f0fc2009c1c08d3b1aae1a242bb93531d2100ce005800700b600241c0822a8057032402e400b800a001c01f802b001600cc34f8fa1105220b401d86cb0f12094201fc03f000e0024027403f9f4200ae0048001000e1a7c41188210a8e00ac58b8b6f00822d9c2bb8689043900ae00480010d3e151c411806f000e2c5c02084070055002e0e48d9b000e002c3a180010a8e237c2cc88b08017008c0038047007e179401986950d3e20843de8d9b0fea1dbc3f0802b080e4afc70c8b170616234c026822300160cd4769867306aa10745ec854f22d2000a023c0071b36008c020cb3d0b322eb201fc0331b361f8434a85a50526142499488030ae61f1c4d140358d12140c4c440338b2a004200ed2a706660ecc1e581f9071a001c1e083ef003a003c00480010a8e00c669e8c9d189201b45f2402d80122212011c0090a8e000200dc0090001005600880150b56004400d937b002a1f9c28a4015823200460038015001200040028019039201942a380230bca06bc008802b96da3e845ef4023800a006403785e8803b00240038005002a000475d81c90032019434c88230eba151c60e8bbd1bf22d2a00ac005002a308c0038bc306960064004800119be28840a2801d19e63e4c110401d8a061a2c015916a802b005400488ae802b001c0118be9002a00745d840238d160014028801900ca1a744108765001200041a5802313b22ddc281881900560f2c1108b8a8047001400c8de30d161a74416878910461dbc410800900023c640118ca100de140c0158cb0804700249c94017889611347b64001802e00fc0168031000e179c1c0800100461a1c0198bf1131631545c0869f0b4a208c41488210eba1fac3de82931af615f40d88ed30ac2293c6ae854f01c211741a1916900c2141407185c1259a0224315820b06ce089c0414033806200fc0118687000e1a6c41187e119a22f6c0118031007e1a1c34d88230fc2334400b802d07023e845b44023802e00b401f8381000e008c2f28b831f422fca011c017005a00fc1c085e7000e014c5f88ce9170235e434f876b104620b41e5875d0ede1e241f9905b194d00060118001002e00b401f8381000e179403c8de317e5000600b802d007e014c1bd80190c6e0e0401885b100ae008c01c867700c6200c14d874700aa000476880330ee200d4096910f088a324a01ac017005a0e040038053271e2d3a019c825007d008e00b802d007e014c34583810bce001c0c78bf119d22e04653834d1bc60f34122916f044e1b4448d815b0222008a016c03f00660ba401a803f005a1a7c41187e1000e00c41858bf120322f6a01ac03f0062005c0198053005a006434f88230fc200d46bd89911a8633440218d80806b00fc01a802d0066005c018805300321a7c41487eb0082262c6ae80251af2010e0d8805d06c1010601f80310d3e208c3f088210aee3a4480c843f1a661a249298c92806b00fc01680310d3e208c3f08d851afa40646a24033805a00cc0238043006a2e1401f869f10461f845c0857700623a245b44035807e014c34f882d0f1220a43658fa119d235ec7598069006a0f2c0208d788087011c1b18033007e1a7c411875d00d600c4021805f240e2d02021c017007e1a7c411875d240e20a4365818f0cae13b42788b410eba1d24164836b0086177a02fc31f00bd01ae1b6803e808f00cc01f8053005a1a7c416878910521b2c0038bc106162c6c75980691e4a0f2c5f980418c3a3cea019c033000e2fda019c03f06c601ac1b6803f0d3e208c3ae8040805b00fc0038033005a011c035402d807e001c0298031005a2f040238b1b063e0b5c03b9182808f019400b402d802e00fc01680531f42011c0328b4e808f00fc0168fa1002e011c116822500ca00c401f82d70d36275c5ba8b69104620a4410882d014e13b422287e10f461b2c3de87890cae4afc2cb847f08860c8418d8b830cde132c0418f5101ad01be11c846e805b00fc019800700a6005c6748bf1194e01945c0831f005a315434583cd0d9100b634a802c808f00fc0198f9d0d3e208c3ae9207194d00ce0038053007e0ba40198cef17822d3c037821f010a378c6104033807e046401f80330d3e208c3ae800717ee087c020d207195900ce023803f0b0e01249bd82e9008201bc10f823d1eaa00cc597869f0d2a208c7408682806700cc01f406f823200fa020c2e9000e2c6c34f882310521d24365836d0081011e01f82e9000e1a2c08c821f00de011c6f18b1a80df00fc1b98bf680bf014c5e0920718f1014e002803f802e017c6b2806f18ba1a441e3800717f232bc1a68d4700a635fc4c9803107021a8c2228d890c26361c00781e10aee3a44282850711c614043ef859b0c461884038803f0eca08940a3808080df017c0298d7f1a8e265c00b8031070200dc0d88d891b0e01742bb836111c6187c09e405f8052351c0298d7f088a)) (q (ReplayFast.packedGroup 5 0x260018009001b001c00640098042006c0098009003a006c005806f006a151c00c83a70052007c10f8045240d007e9bd814f089a08ec007801900c600ac0b18e46803b009c00d40098036001c016806f006a151c004400b8046002a009c547002d004600e8020800700dc1d58011000e003c00d802103f20f041d983cb00050046019833f06660d0400980ad20b2069400f8010802743bc01040118022004c00d40038a8e000a01bc02121de07e41e0807b035a222c01b4033a24a0082013c547004d005601180148053117401440138a5245ca008c0cf057d003601180248013002c0128385004d000601985e7005a003400285770046002400080070022009401380190016004c0058503045215dc015869124b21d6c0454033870200860048032801b179c0168021255a04c410b80350aea01940038023001200040128019002e0034015850300160d2c7ba816f079a2232010c023001200042f3802d000e009400c8293004e140c015822900721a4c01a936f004100ee34881548063009411480268007000c018402d800600b201bc00300f9003e001800e806b000c09e403380060472017c00312f500ae0018c48804f000c5b9402580062f9200cc0031a79005e0018cda802b000c6ad4011800625d2006c00315c5002e0018c9c800b000c0048fc48007001400480030015001634f88230eba000c00380090456012c1214003802a1a7c411875d0052001400380110d2a000c174811926f6161c30880490bce087c11e8f550d0602541a480171eda0d9c02c802f093210cc01d80670002151c2e58b17063e2ef2001c0150d2a004434f80050006002400080650526151c0068cd316322daa008c0090022179c0088381003100460008003004a4e1400a82e90a8e001434f88230eba001c49489731162235c41e804b0021009601280270232093c11e8f55002a00ac34a86828057005400b934e804f04641748007042a3ce2012c001002a1a7c41487eb00520014001800d0a8e334c6a586951a6a2c640128b6b0086352200cc001000a006434f88230fea1dbc00180070a8e32545b58bdd1a964d8c1a690d1054214c41e585f30c3a3e9a008c37b0d3e20a441686cb0f123c9488886ed1d660c0403f400d800639ba005c60d0007008c00281c90b2a0044004802b00060d5c1a48001001600340198c9880171a7c411800b004e00d45ec4033801600ac00684071aa225bc021402b80ca002a001c00300160f1c00380271f3a087c01580331932101c0218d508067000c00583c7000e009c7ce821f006e00ae06280d112de0b8c1fb827a804f0c2c46b803680071a7c41487eb1046) (q (ReplayFast.packedGroup 2 0xe001801100060024002801b001a00b42a385770036001c005802f004a005c1a680210032003c281803b0056006c281857700260d8401a861f0d1a00a4934401383ee028a006cf2f0041000e00480030036009c006800500160a841a6801b000e151c00b803d006200b42f187dd0069002600480650041) (ReplayFast.packedGroup 0 0x180010029)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35441 : (runProg 6 (evenMask 217) (s35441,get4 s35441 0) p35441).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1.H3 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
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
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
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
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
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
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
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
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3930 := (m.poolC true [37] [2, 4] 0 1 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3951 := (m.poolC true [49] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4073 := (m.poolC true [13, 35] [2] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4193 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4277 := (m.poolC true [25, 42] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4349 := (m.poolC true [26, 50] [2] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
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
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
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
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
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
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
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
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  intro h28 h30 h46 h64 h74 h84 h93 h102 h106 h108 h112 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u112 (R u108 (R u106 Z2269 106) 108) 112)
  have u100 := (R u112 (R u108 (R u106 Z2279 106) 108) 112)
  have u124 := (R u112 (R u108 (R u106 Z2280 106) 108) 112)
  have u76 := (R u112 (R u108 (R u106 Z2281 106) 108) 112)
  have u110 := (R u46 Z2348 46)
  have u48 := (R u112 Z2454 112)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u127 (R u126 (R u112 Z3293 112) 126) 127)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s35441 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3822,(R Z7357 u28 28),(R u1 Z3 1)⟩,⟨(R u1 Z814 1),(R Z4807 u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1637,Z5408,Z1637,Z1637⟩,⟨Z2761,Z6790,Z2761,Z2761⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4073 u100 100),Z7579,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R Z4940 u100 100),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R (R Z1842 u44 44) u52 52),(R (R (R Z5521 u93 93) u100 100) u102 102),(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨(R u121 Z2963 121),Z6909,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z365 71),Z4351,Z7776,(R u71 Z365 71)⟩,⟨(R u7 Z1149 7),(R Z5045 u124 124),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2083,(R (R (R Z5654 u100 100) u102 102) u107 107),Z2083,Z2083⟩,⟨Z3422,(R Z7070 u74 74),Z3422,Z3422⟩⟩,⟨⟨Z632,(R Z4599 u107 107),Z632,Z632⟩,⟨Z1361,Z5286,Z1361,Z1361⟩,⟨(R u57 Z2524 57),Z5828,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3614,Z7194,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3858,Z7423,(R u65 Z22 65)⟩,⟨Z869,(R Z4832 u76 76),Z869,Z869⟩,⟨(R u1 Z1669 1),Z5435,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2828,Z6830,Z2828,Z2828⟩⟩,⟨⟨Z284,Z4191,Z7615,Z284⟩,⟨Z1032,Z4963,Z1032,Z1032⟩,⟨(R Z1922 u102 102),(R (R Z5553 u93 93) u107 107),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u126 Z3208 126),(R Z6936 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4416 u93 93) u124 124),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1202,Z5205,Z1202,Z1202⟩,⟨(R Z2210 u44 44),(R Z5693 u100 100),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3470,(R Z7098 u74 74),Z3470,Z3470⟩⟩,⟨⟨(R u46 Z670 46),(R Z4688 u124 124),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨Z1391,Z5319,Z1391,Z1391⟩,⟨(R u116 Z2589 116),Z6719,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3653,Z7224,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3939 u107 107),Z7461,(R u1 Z39 1)⟩,⟨Z897,(R (R Z4855 u76 76) u102 102),Z897,Z897⟩,⟨Z1713,(R Z5458 u102 102),Z1713,Z1713⟩,⟨(R u127 Z2860 127),Z6857,(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨(R u7 Z316 7),Z4253,(R Z7692 u28 28),(R u7 Z316 7)⟩,⟨Z1088,Z4986,Z1088,Z1088⟩,⟨(R u7 Z1987 7),(R (R Z5589 u100 100) u107 107),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3325,Z6987,Z3325,Z3325⟩⟩,⟨⟨Z499,(R (R Z4478 u100 100) u107 107),Z499,Z499⟩,⟨(R u84 Z1226 84),(R Z5227 u93 93),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z5727 u102 102),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3519,(R (R Z7129 u28 28) u74 74),Z3519,Z3519⟩⟩,⟨⟨(R u7 Z719 7),(R Z4743 u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u126 Z1542 126),Z5344,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2637 u52 52),(R Z6741 u74 74),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3722,Z7258,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4014 u76 76) u107 107),Z7513,(R u7 (R u1 Z100 1) 7)⟩,⟨Z935,(R Z4898 u76 76),Z935,Z935⟩,⟨Z1777,Z5495,Z1777,Z1777⟩,⟨Z2914,(R Z6889 u74 74),Z2914,Z2914⟩⟩,⟨⟨(R u71 Z333 71),Z4291,(R Z7735 u28 28),(R u71 Z333 71)⟩,⟨Z1123,(R Z5009 u102 102),Z1123,Z1123⟩,⟨(R u71 Z2023 71),(R Z5620 u107 107),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3373,(R Z7044 u74 74),Z3373,Z3373⟩⟩,⟨⟨Z557,(R (R Z4518 u102 102) u107 107),Z557,Z557⟩,⟨(R Z1282 u93 93),(R Z5253 u100 100),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u127 (R u112 Z2435 112) 127),(R Z5792 u107 107),(R u127 (R u112 Z2435 112) 127),(R u127 (R u112 Z2435 112) 127)⟩,⟨Z3568,(R Z7162 u74 74),Z3568,Z3568⟩⟩,⟨⟨Z764,(R (R Z4782 u76 76) u124 124),Z764,Z764⟩,⟨(R Z1579 u63 63),(R Z5369 u102 102),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u116 Z2693 116),Z6759,(R u116 Z2693 116),(R u116 Z2693 116)⟩,⟨Z3776,Z7298,Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3826,Z7385,(R u1 Z7 1)⟩,⟨(R u1 Z823 1),(R (R Z4811 u76 76) u124 124),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1644,(R Z5413 u124 124),Z1644,Z1644⟩,⟨(R Z2769 u125 125),(R Z6796 u28 28),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4080 u102 102),(R Z7589 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u116 (R u84 Z1009 84) 116),Z4946,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1874,(R (R Z5527 u93 93) u100 100),Z1874,Z1874⟩,⟨(R u57 Z3021 57),Z6917,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4371 u93 93),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1165 71),Z5051,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 (R u106 Z2115 106) 121),(R (R Z5660 u100 100) u102 102),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨Z3428,(R Z7074 u74 74),Z3428,Z3428⟩⟩,⟨⟨(R Z649 u93 93),(R (R Z4614 u107 107) u124 124),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1368,(R Z5290 u124 124),Z1368,Z1368⟩,⟨(R u121 Z2542 121),(R Z5835 u124 124),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3619,Z7199,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3862,(R Z7434 u28 28),(R u65 Z27 65)⟩,⟨Z882,(R (R Z4836 u76 76) u124 124),Z882,Z882⟩,⟨Z1680,Z5440,Z1680,Z1680⟩,⟨Z2837,Z6834,Z2837,Z2837⟩⟩,⟨⟨(R Z295 u102 102),Z4196,Z7637,(R Z295 u102 102)⟩,⟨Z1049,(R (R Z4968 u93 93) u102 102),Z1049,Z1049⟩,⟨Z1928,(R Z5561 u93 93),Z1928,Z1928⟩,⟨(R u127 Z3256 127),Z6941,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R Z436 u74 74),(R Z4428 u102 102),(R Z436 u74 74),(R Z436 u74 74)⟩,⟨(R u84 Z1209 84),(R Z5210 u100 100),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2295,(R Z5698 u100 100),Z2295,Z2295⟩,⟨Z3488,(R Z7102 u74 74),Z3488,Z3488⟩⟩,⟨⟨Z692,(R Z4702 u124 124),Z692,Z692⟩,⟨(R u84 Z1422 84),Z5324,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u116 Z2599 116),Z6724,(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3663,Z7235,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3974 u76 76),Z7468,(R u1 Z43 1)⟩,⟨(R u84 Z903 84),(R (R Z4870 u76 76) u107 107),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R Z1734 u42 42),(R (R Z5462 u102 102) u124 124),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u127 Z2868 127),Z6864,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4260 u93 93),Z7705,(R u71 Z320 71)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z4991 u100 100) u102 102),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u7 Z1995 7),(R Z5594 u100 100),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3333,(R Z6996 u28 28),Z3333,Z3333⟩⟩,⟨⟨Z514,(R Z4484 u100 100),Z514,Z514⟩,⟨Z1235,(R Z5235 u100 100),Z1235,Z1235⟩,⟨(R u62 (R u46 Z2358 46) 62),(R Z5738 u102 102),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3528,(R (R Z7134 u28 28) u74 74),Z3528,Z3528⟩⟩,⟨⟨(R u7 Z725 7),(R Z4748 u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1547 u93 93),(R (R Z5352 u100 100) u102 102),(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨(R u116 Z2645 116),(R Z6747 u74 74),(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3742,Z7266,Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4028 u76 76),(R Z7526 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z942 u20 20),(R Z4923 u93 93),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1788,Z5500,Z1788,Z1788⟩,⟨(R Z2928 u128 128),(R Z6893 u74 74),(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R u7 Z337 7),Z4300,(R Z7745 u28 28),(R u7 Z337 7)⟩,⟨Z1127,(R Z5024 u107 107),Z1127,Z1127⟩,⟨Z2033,Z5626,Z2033,Z2033⟩,⟨Z3380,(R Z7048 u74 74),Z3380,Z3380⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z4534 u102 102),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5260 u102 102),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u112 (R u108 Z2485 108) 112),(R Z5803 u107 107),(R u112 (R u108 Z2485 108) 112),(R u112 (R u108 Z2485 108) 112)⟩,⟨Z3575,Z7176,Z3575,Z3575⟩⟩,⟨⟨(R Z780 u48 48),(R (R Z4787 u76 76) u100 100),(R Z780 u48 48),(R Z780 u48 48)⟩,⟨(R u127 Z1597 127),(R Z5384 u107 107),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R (R u116 (R Z2713 u100 100) 116) u124 124),Z6771,(R (R u116 (R Z2713 u100 100) 116) u124 124),(R (R u116 (R Z2713 u100 100) 116) u124 124)⟩,⟨Z3783,Z7308,Z3783,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3830,Z7400,(R u1 Z14 1)⟩,⟨(R u65 Z843 65),(R (R Z4820 u76 76) u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1655 u128 128),(R (R Z5422 u93 93) u107 107),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u126 Z2803 126),Z6811,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z247,Z4099,(R Z7594 u28 28),Z247⟩,⟨(R u84 Z1013 84),Z4953,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1897,(R (R (R Z5533 u93 93) u102 102) u107 107),Z1897,Z1897⟩,⟨(R u57 Z3034 57),Z6921,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4379 u93 93) u102 102),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1172 71),(R Z5194 u93 93),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2128 121),(R (R Z5675 u100 100) u107 107),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3439,(R Z7079 u74 74),Z3439,Z3439⟩⟩,⟨⟨Z653,Z4636,Z653,Z653⟩,⟨Z1378,Z5304,Z1378,Z1378⟩,⟨(R u121 Z2551 121),(R Z5858 u124 124),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3635,Z7208,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3868,Z7443,(R u65 Z31 65)⟩,⟨(R Z886 u20 20),(R (R Z4843 u76 76) u100 100),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨(R u65 Z1695 65),(R Z5446 u100 100),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2850 u63 63),(R Z6842 u28 28),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4212 u102 102),Z7654,(R u7 Z302 7)⟩,⟨Z1072,(R Z4975 u93 93),Z1072,Z1072⟩,⟨(R u46 Z1935 46),(R Z5572 u93 93),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),Z6964,(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩,⟨⟨Z454,Z4453,Z454,Z454⟩,⟨Z1217,Z5216,Z1217,Z1217⟩,⟨(R u46 Z2304 46),(R (R Z5705 u100 100) u124 124),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3495,(R Z7111 u74 74),Z3495,Z3495⟩⟩,⟨⟨(R (R Z703 u74 74) u110 110),(R Z4716 u124 124),(R (R Z703 u74 74) u110 110),(R (R Z703 u74 74) u110 110)⟩,⟨Z1461,(R Z5334 u93 93),Z1461,Z1461⟩,⟨Z2613,(R Z6732 u74 74),Z2613,Z2613⟩,⟨Z3671,Z7243,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3986 u76 76),Z7476,(R u65 Z64 65)⟩,⟨Z907,(R Z4879 u76 76),Z907,Z907⟩,⟨Z1765,(R Z5477 u107 107),Z1765,Z1765⟩,⟨Z2888,Z6871,Z2888,Z2888⟩⟩,⟨⟨(R u71 Z325 71),(R Z4268 u100 100),Z7712,(R u71 Z325 71)⟩,⟨Z1108,(R Z4997 u100 100),Z1108,Z1108⟩,⟨(R u71 Z2010 71),(R Z5600 u102 102),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3341,Z7010,Z3341,Z3341⟩⟩,⟨⟨(R Z540 u76 76),(R Z4492 u100 100),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u57 Z1248 57),Z5242,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2412,(R Z5743 u102 102),Z2412,Z2412⟩,⟨Z3545,(R Z7145 u74 74),Z3545,Z3545⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4770 u76 76) u93 93),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1556,(R Z5358 u100 100),Z1556,Z1556⟩,⟨Z2651,Z6751,Z2651,Z2651⟩,⟨Z3752,Z7275,Z3752,Z3752⟩⟩⟩,⟨⟨⟨Z159,(R (R Z4042 u76 76) u124 124),Z7540,Z159⟩,⟨(R u84 Z950 84),(R Z4928 u107 107),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R (R Z1815 u100 100) u107 107),(R Z5506 u124 124),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R u57 Z2946 57),(R Z6898 u74 74),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4308 u124 124),(R Z7754 u28 28),(R u7 Z341 7)⟩,⟨(R u7 Z1135 7),Z5030,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2049,(R Z5630 u124 124),Z2049,Z2049⟩,⟨Z3386,(R Z7056 u74 74),Z3386,Z3386⟩⟩,⟨⟨Z611,(R Z4542 u102 102),Z611,Z611⟩,⟨(R Z1336 u122 122),(R Z5265 u102 102),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R (R u112 (R Z2504 u110 110) 112) u128 128),(R (R Z5809 u107 107) u124 124),(R (R u112 (R Z2504 u110 110) 112) u128 128),(R (R u112 (R Z2504 u110 110) 112) u128 128)⟩,⟨Z3593,Z7182,Z3593,Z3593⟩⟩,⟨⟨(R u112 Z788 112),(R Z4793 u76 76),(R u112 Z788 112),(R u112 Z788 112)⟩,⟨Z1614,Z5391,Z1614,Z1614⟩,⟨(R (R Z2741 u54 54) u61 61),Z6779,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3792,(R Z7322 u28 28),Z3792,Z3792⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3837,Z7415,(R u1 Z18 1)⟩,⟨(R u65 Z854 65),(R (R (R Z4824 u76 76) u93 93) u124 124),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1659,(R Z5428 u93 93),Z1659,Z1659⟩,⟨(R u126 Z2816 126),Z6822,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z269,Z4107,Z7605,Z269⟩,⟨(R u84 Z1017 84),Z4958,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1914,(R (R Z5538 u93 93) u102 102),Z1914,Z1914⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),Z6926,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4399 u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1186,(R Z5199 u107 107),Z1186,Z1186⟩,⟨Z2204,(R Z5681 u100 100),Z2204,Z2204⟩,⟨Z3446,(R Z7088 u74 74),Z3446,Z3446⟩⟩,⟨⟨(R u46 Z661 46),Z4675,(R u46 Z661 46),(R u46 Z661 46)⟩,⟨Z1387,Z5314,Z1387,Z1387⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6714,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3645,(R Z7217 u28 28),Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z35,Z3915,(R Z7447 u28 28),Z35⟩,⟨(R u84 Z891 84),(R (R (R Z4847 u76 76) u100 100) u124 124),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u65 Z1703 65),(R Z5451 u100 100),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2854,Z6849,Z2854,Z2854⟩⟩,⟨⟨(R u7 Z308 7),Z4239,Z7677,(R u7 Z308 7)⟩,⟨Z1076,(R Z4980 u102 102),Z1076,Z1076⟩,⟨Z1977,(R Z5577 u93 93),Z1977,Z1977⟩,⟨Z3318,Z6976,Z3318,Z3318⟩⟩,⟨⟨(R Z465 u42 42),(R Z4464 u124 124),(R Z465 u42 42),(R Z465 u42 42)⟩,⟨Z1222,(R Z5220 u124 124),Z1222,Z1222⟩,⟨Z2334,(R (R Z5721 u102 102) u107 107),Z2334,Z2334⟩,⟨Z3503,(R Z7120 u74 74),Z3503,Z3503⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4737 u76 76) u93 93),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5338 u93 93) u124 124),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2632,(R Z6737 u74 74),Z2632,Z2632⟩,⟨Z3691,(R Z7251 u28 28),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z3996 u76 76) u93 93),Z7495,(R u65 Z71 65)⟩,⟨Z915,(R Z4891 u76 76),Z915,Z915⟩,⟨Z1770,Z5484,Z1770,Z1770⟩,⟨(R u116 Z2905 116),(R Z6885 u74 74),(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4277 u107 107),Z7720,(R u71 Z329 71)⟩,⟨Z1116,(R (R Z5003 u102 102) u107 107),Z1116,Z1116⟩,⟨(R u71 Z2018 71),(R Z5605 u102 102),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3355,(R Z7038 u74 74),Z3355,Z3355⟩⟩,⟨⟨(R Z545 u107 107),(R Z4502 u100 100),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u121 Z1270 121),(R (R Z5247 u100 100) u102 102),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2427 u63 63),(R (R Z5748 u102 102) u124 124),(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3550,(R Z7152 u74 74),Z3550,Z3550⟩⟩,⟨⟨(R u71 Z748 71),(R Z4778 u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1565,(R (R Z5364 u102 102) u107 107),Z1565,Z1565⟩,⟨Z2657,Z6755,Z2657,Z2657⟩,⟨Z3757,Z7294,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4059,Z7558,(R Z165 u20 20)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R Z4935 u124 124),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1822,(R Z5513 u93 93),Z1822,Z1822⟩,⟨(R u121 Z2956 121),Z6903,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4334 u107 107),(R Z7767 u28 28),(R u71 Z361 71)⟩,⟨(R u7 Z1143 7),(R Z5034 u124 124),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2055 u48 48),Z5643,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨Z3413,(R Z7061 u74 74),Z3413,Z3413⟩⟩,⟨⟨Z623,(R (R Z4547 u102 102) u124 124),Z623,Z623⟩,⟨(R (R Z1340 u74 74) u122 122),(R Z5280 u107 107),(R (R Z1340 u74 74) u122 122),(R (R Z1340 u74 74) u122 122)⟩,⟨(R u57 Z2515 57),Z5823,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3609,Z7190,Z3609,Z3609⟩⟩,⟨⟨(R u112 Z800 112),(R (R Z4797 u76 76) u124 124),(R u112 Z800 112),(R u112 Z800 112)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5395 u124 124),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2749,Z6785,Z2749,Z2749⟩,⟨Z3806,Z7337,Z3806,Z3806⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3823,Z7364,(R u1 Z4 1)⟩,⟨(R u1 Z817 1),(R Z4808 u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1638,Z5409,Z1638,Z1638⟩,⟨Z2764,Z6792,Z2764,Z2764⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4074 u100 100),Z7581,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R Z4941 u102 102),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R (R Z1843 u44 44) u52 52),(R (R (R Z5523 u93 93) u100 100) u107 107),(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z6910,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u71 Z366 71),Z4356,Z7777,(R u71 Z366 71)⟩,⟨(R u71 Z1158 71),Z5047,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2095 57),(R (R Z5655 u100 100) u102 102),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3424,(R Z7071 u74 74),Z3424,Z3424⟩⟩,⟨⟨Z638,(R Z4602 u107 107),Z638,Z638⟩,⟨(R Z1363 u28 28),Z5287,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2530,(R Z5830 u124 124),Z2530,Z2530⟩,⟨Z3615,Z7195,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3859,(R Z7424 u28 28),(R u65 Z23 65)⟩,⟨Z871,(R Z4833 u76 76),Z871,Z871⟩,⟨(R u1 Z1672 1),Z5437,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2829,Z6831,Z2829,Z2829⟩⟩,⟨⟨Z287,Z4192,Z7620,Z287⟩,⟨Z1044,(R Z4964 u124 124),Z1044,Z1044⟩,⟨Z1923,(R (R Z5555 u93 93) u107 107),Z1923,Z1923⟩,⟨(R (R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126) u128 128),Z6937,(R (R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4422 u100 100),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1203 u20 20),(R Z5206 u124 124),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z2212 u44 44),(R Z5694 u100 100),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3471,(R Z7099 u74 74),Z3471,Z3471⟩⟩,⟨⟨Z680,Z4695,Z680,Z680⟩,⟨Z1392,Z5321,Z1392,Z1392⟩,⟨Z2592,Z6720,Z2592,Z2592⟩,⟨Z3656,Z7227,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3951,Z7463,(R u1 Z40 1)⟩,⟨Z899,(R (R Z4856 u76 76) u102 102),Z899,Z899⟩,⟨Z1715,(R Z5459 u102 102),Z1715,Z1715⟩,⟨(R u127 Z2862 127),Z6858,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u7 Z317 7),Z4255,(R Z7696 u28 28),(R u7 Z317 7)⟩,⟨(R (R Z1098 u30 30) u54 54),Z4987,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u7 Z1990 7),(R Z5590 u100 100),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3326,(R Z6993 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z500,(R (R Z4479 u100 100) u107 107),Z500,Z500⟩,⟨(R u84 Z1227 84),(R Z5231 u93 93),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z5728 u102 102),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3521,(R (R Z7130 u28 28) u74 74),Z3521,Z3521⟩⟩,⟨⟨(R u7 Z720 7),(R Z4745 u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u126 Z1544 126),Z5346,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u116 Z2640 116),(R Z6742 u74 74),(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3735,Z7259,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4018 u76 76),Z7516,(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z938 u20 20),(R (R Z4901 u76 76) u124 124),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1779,Z5496,Z1779,Z1779⟩,⟨(R u116 Z2916 116),(R Z6890 u74 74),(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨Z334,Z4292,(R Z7741 u28 28),Z334⟩,⟨Z1124,(R (R Z5010 u102 102) u124 124),Z1124,Z1124⟩,⟨Z2024,(R Z5621 u107 107),Z2024,Z2024⟩,⟨Z3375,(R Z7045 u74 74),Z3375,Z3375⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R (R Z4520 u102 102) u107 107),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1288,(R Z5254 u100 100),Z1288,Z1288⟩,⟨(R u127 (R u112 Z2437 112) 127),(R Z5793 u107 107),(R u127 (R u112 Z2437 112) 127),(R u127 (R u112 Z2437 112) 127)⟩,⟨Z3570,(R Z7164 u74 74),Z3570,Z3570⟩⟩,⟨⟨Z770,(R Z4784 u76 76),Z770,Z770⟩,⟨(R u127 Z1586 127),(R Z5370 u102 102),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R u116 (R u84 Z2696 84) 116),Z6761,(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,⟨Z3778,Z7300,Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3827,Z7387,(R u1 Z11 1)⟩,⟨(R u1 Z825 1),(R (R (R Z4814 u76 76) u93 93) u100 100),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1646,(R Z5415 u124 124),Z1646,Z1646⟩,⟨(R Z2770 u125 125),Z6800,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4086 u107 107),(R Z7590 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z1010 84),Z4947,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1879,(R (R Z5528 u93 93) u100 100),Z1879,Z1879⟩,⟨(R u57 Z3022 57),Z6918,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4374 u93 93) u100 100),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1167 71),(R Z5052 u124 124),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R (R (R Z5661 u100 100) u102 102) u124 124),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3430,(R Z7075 u74 74),Z3430,Z3430⟩⟩,⟨⟨(R Z650 u93 93),Z4628,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1372,Z5298,Z1372,Z1372⟩,⟨(R u121 Z2544 121),Z5854,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3620,Z7201,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3863,Z7436,(R u65 Z28 65)⟩,⟨Z883,(R (R (R Z4838 u76 76) u100 100) u102 102),Z883,Z883⟩,⟨(R u65 Z1689 65),(R Z5441 u124 124),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2838,(R Z6839 u28 28),Z2838,Z2838⟩⟩,⟨⟨(R Z296 u102 102),(R Z4199 u93 93),(R Z7645 u28 28),(R Z296 u102 102)⟩,⟨Z1053,(R Z4971 u93 93),Z1053,Z1053⟩,⟨(R u46 Z1929 46),(R Z5562 u93 93),(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨(R u127 Z3257 127),Z6950,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z443,Z4437,Z443,Z443⟩,⟨Z1210,(R Z5211 u102 102),Z1210,Z1210⟩,⟨(R u46 Z2296 46),(R (R Z5700 u100 100) u124 124),(R u46 Z2296 46),(R u46 Z2296 46)⟩,⟨Z3489,(R Z7107 u74 74),Z3489,Z3489⟩⟩,⟨⟨(R (R Z700 u74 74) u110 110),(R Z4703 u124 124),(R (R Z700 u74 74) u110 110),(R (R Z700 u74 74) u110 110)⟩,⟨(R u84 Z1425 84),(R (R Z5328 u93 93) u100 100),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u116 Z2602 116),Z6725,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3665,(R Z7238 u28 28),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3976 u76 76),Z7469,(R u1 Z44 1)⟩,⟨(R u84 Z904 84),(R (R Z4872 u76 76) u107 107),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u106 Z1746 106),(R Z5473 u107 107),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u127 Z2869 127),Z6866,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u71 Z321 71),Z4263,Z7706,(R u71 Z321 71)⟩,⟨Z1103,(R (R Z4993 u100 100) u107 107),Z1103,Z1103⟩,⟨(R u7 Z1996 7),(R Z5595 u100 100),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3335,(R Z7000 u28 28),Z3335,Z3335⟩⟩,⟨⟨Z515,(R Z4489 u100 100),Z515,Z515⟩,⟨(R u57 Z1239 57),(R Z5236 u102 102),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u62 (R u46 Z2368 46) 62),(R Z5739 u102 102),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3530,(R Z7138 u74 74),Z3530,Z3530⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4749 u76 76) u124 124),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1553,(R (R Z5354 u100 100) u107 107),Z1553,Z1553⟩,⟨(R u116 Z2646 116),Z6748,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3743,Z7267,Z3743,Z3743⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4030 u76 76),(R Z7530 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨Z943,Z4924,Z943,Z943⟩,⟨Z1791,(R Z5501 u124 124),Z1791,Z1791⟩,⟨(R u57 Z2939 57),(R Z6894 u74 74),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z338 7),Z4303,(R Z7748 u28 28),(R u7 Z338 7)⟩,⟨Z1128,(R Z5025 u107 107),Z1128,Z1128⟩,⟨Z2036,Z5627,Z2036,Z2036⟩,⟨Z3382,(R Z7050 u74 74),Z3382,Z3382⟩⟩,⟨⟨Z599,(R Z4535 u102 102),Z599,Z599⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5262 u102 102),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u112 (R u108 Z2487 108) 112),(R Z5804 u107 107),(R u112 (R u108 Z2487 108) 112),(R u112 (R u108 Z2487 108) 112)⟩,⟨Z3579,(R Z7178 u28 28),Z3579,Z3579⟩⟩,⟨⟨(R Z782 u48 48),(R (R Z4788 u76 76) u102 102),(R Z782 u48 48),(R Z782 u48 48)⟩,⟨(R u127 Z1598 127),(R Z5385 u107 107),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨Z2719,Z6772,Z2719,Z2719⟩,⟨Z3784,Z7309,Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3832,Z7405,(R u1 Z15 1)⟩,⟨(R u65 Z845 65),(R (R Z4821 u76 76) u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1656 u128 128),(R Z5425 u93 93),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R u126 Z2807 126),Z6812,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z262,Z4100,(R Z7596 u28 28),Z262⟩,⟨(R u116 (R u84 Z1014 84) 116),(R Z4954 u100 100),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z1908,(R (R Z5534 u93 93) u102 102),Z1908,Z1908⟩,⟨(R u127 (R u121 Z3055 121) 127),(R Z6922 u28 28),(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4380 u93 93) u102 102),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1174 71),Z5195,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u108 (R u106 Z2164 106) 108),(R (R Z5676 u100 100) u107 107),(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨Z3441,(R Z7083 u74 74),Z3441,Z3441⟩⟩,⟨⟨Z654,(R Z4641 u124 124),Z654,Z654⟩,⟨Z1379,(R Z5305 u124 124),Z1379,Z1379⟩,⟨Z2556,(R Z5864 u124 124),Z2556,Z2556⟩,⟨Z3641,Z7209,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3875,(R Z7444 u28 28),(R u65 Z32 65)⟩,⟨(R Z887 u20 20),(R (R Z4844 u76 76) u100 100),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u65 Z1698 65),(R Z5448 u100 100),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2851 u63 63),(R Z6843 u28 28),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4218 u107 107),Z7667,(R u7 Z304 7)⟩,⟨(R Z1073 u93 93),(R Z4976 u93 93),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨Z1937,(R Z5573 u93 93),Z1937,Z1937⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),Z6965,(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨Z461,Z4455,Z461,Z461⟩,⟨(R u84 Z1219 84),Z5217,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2310,(R (R Z5717 u102 102) u107 107),Z2310,Z2310⟩,⟨Z3498,(R Z7112 u74 74),Z3498,Z3498⟩⟩,⟨⟨(R (R Z704 u74 74) u110 110),(R Z4724 u124 124),(R (R Z704 u74 74) u110 110),(R (R Z704 u74 74) u110 110)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5335 u93 93),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2625,(R Z6733 u74 74),Z2625,Z2625⟩,⟨Z3672,(R Z7248 u28 28),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3988 u76 76),Z7478,(R u65 Z65 65)⟩,⟨Z908,(R (R Z4881 u76 76) u124 124),Z908,Z908⟩,⟨Z1766,(R Z5478 u107 107),Z1766,Z1766⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z6873,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4269 u102 102),Z7713,(R u71 Z326 71)⟩,⟨Z1110,(R Z4998 u100 100),Z1110,Z1110⟩,⟨(R u71 Z2012 71),(R Z5602 u102 102),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3351,Z7016,Z3351,Z3351⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4494 u100 100),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u57 Z1253 57),Z5243,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2423 u48 48),(R Z5744 u102 102),(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3546,(R Z7146 u74 74),Z3546,Z3546⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4772 u76 76) u100 100),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1558,(R Z5359 u100 100),Z1558,Z1558⟩,⟨Z2652,Z6752,Z2652,Z2652⟩,⟨Z3753,Z7278,Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4044 u76 76) u124 124),Z7546,(R Z162 u20 20)⟩,⟨(R u84 Z952 84),Z4929,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R Z1816 u100 100) u107 107),(R (R Z5509 u93 93) u100 100),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R u57 Z2947 57),(R Z6900 u74 74),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4316 u93 93),(R Z7756 u28 28),(R u7 Z342 7)⟩,⟨(R u7 Z1137 7),Z5031,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2052 u48 48),Z5638,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨Z3388,(R Z7057 u74 74),Z3388,Z3388⟩⟩,⟨⟨Z615,(R Z4544 u102 102),Z615,Z615⟩,⟨(R (R Z1337 u74 74) u122 122),(R (R Z5266 u102 102) u124 124),(R (R Z1337 u74 74) u122 122),(R (R Z1337 u74 74) u122 122)⟩,⟨Z2507,(R Z5811 u107 107),Z2507,Z2507⟩,⟨Z3594,Z7187,Z3594,Z3594⟩⟩,⟨⟨(R u112 Z794 112),(R Z4794 u76 76),(R u112 Z794 112),(R u112 Z794 112)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5392,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6780,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3801,Z7326,Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3840,Z7416,(R u65 Z19 65)⟩,⟨(R u65 Z856 65),(R (R Z4826 u76 76) u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u1 Z1663 1),(R Z5431 u100 100),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2821 u102 102),Z6823,(R Z2821 u102 102),(R Z2821 u102 102)⟩⟩,⟨⟨Z270,Z4108,Z7607,Z270⟩,⟨Z1023,Z4960,Z1023,Z1023⟩,⟨(R Z1919 u102 102),(R (R Z5539 u93 93) u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z6932,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4403 u93 93),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1191,Z5200,Z1191,Z1191⟩,⟨Z2207,(R Z5682 u100 100),Z2207,Z2207⟩,⟨Z3447,(R Z7089 u74 74),Z3447,Z3447⟩⟩,⟨⟨Z663,Z4679,Z663,Z663⟩,⟨Z1388,(R Z5315 u100 100),Z1388,Z1388⟩,⟨(R (R Z2584 u52 52) u58 58),Z6715,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3647,Z7220,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3927 u100 100),(R Z7448 u28 28),(R u1 Z36 1)⟩,⟨(R u84 Z892 84),(R (R Z4851 u76 76) u102 102),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u65 Z1704 65),(R (R Z5452 u100 100) u124 124),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2855,Z6850,Z2855,Z2855⟩⟩,⟨⟨(R u7 Z312 7),Z4243,(R Z7689 u28 28),(R u7 Z312 7)⟩,⟨Z1077,(R Z4982 u107 107),Z1077,Z1077⟩,⟨(R u7 Z1981 7),(R (R Z5579 u93 93) u124 124),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3319,(R Z6982 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z493,(R (R Z4470 u100 100) u102 102),Z493,Z493⟩,⟨Z1223,(R (R Z5223 u93 93) u100 100),Z1223,Z1223⟩,⟨Z2336,(R (R Z5722 u102 102) u107 107),Z2336,Z2336⟩,⟨Z3505,(R Z7121 u74 74),Z3505,Z3505⟩⟩,⟨⟨(R u7 Z713 7),(R Z4738 u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1473 u61 61),(R Z5340 u100 100),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2633,(R (R Z6738 u28 28) u74 74),Z2633,Z2633⟩,⟨Z3696,(R Z7252 u28 28),Z3696,Z3696⟩⟩⟩,⟨⟨⟨Z88,(R Z3998 u76 76),(R Z7502 u28 28),Z88⟩,⟨Z917,(R Z4894 u76 76),Z917,Z917⟩,⟨Z1771,Z5485,Z1771,Z1771⟩,⟨Z2908,(R Z6886 u74 74),Z2908,Z2908⟩⟩,⟨⟨(R u71 Z330 71),(R Z4278 u107 107),Z7722,(R u71 Z330 71)⟩,⟨Z1118,(R Z5006 u102 102),Z1118,Z1118⟩,⟨(R u71 Z2019 71),(R (R Z5606 u102 102) u124 124),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3357,(R Z7041 u74 74),Z3357,Z3357⟩⟩,⟨⟨Z547,(R Z4504 u100 100),Z547,Z547⟩,⟨(R u121 Z1271 121),(R (R Z5249 u100 100) u107 107),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u112 Z2429 112),(R (R Z5750 u102 102) u124 124),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3563,(R Z7153 u74 74),Z3563,Z3563⟩⟩,⟨⟨(R u71 Z749 71),(R Z4779 u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1574,(R Z5365 u102 102),Z1574,Z1574⟩,⟨Z2658,Z6756,Z2658,Z2658⟩,⟨Z3763,Z7295,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4060,(R Z7568 u28 28),(R Z166 u20 20)⟩,⟨(R u84 Z1001 84),Z4937,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1825,(R Z5516 u93 93),Z1825,Z1825⟩,⟨(R u121 Z2957 121),Z6905,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z362 71),Z4347,Z7769,(R u71 Z362 71)⟩,⟨(R u7 Z1145 7),Z5042,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u112 Z2064 112),(R Z5645 u124 124),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3415,(R Z7062 u74 74),Z3415,Z3415⟩⟩,⟨⟨Z625,(R (R Z4548 u102 102) u124 124),Z625,Z625⟩,⟨Z1341,(R Z5281 u107 107),Z1341,Z1341⟩,⟨(R u57 Z2516 57),Z5824,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3610,Z7191,Z3610,Z3610⟩⟩,⟨⟨(R u112 Z804 112),(R (R Z4799 u76 76) u93 93),(R u112 Z804 112),(R u112 Z804 112)⟩,⟨Z1633,Z5403,Z1633,Z1633⟩,⟨Z2755,Z6786,Z2755,Z2755⟩,⟨Z3809,Z7342,Z3809,Z3809⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3824,Z7378,(R u1 Z5 1)⟩,⟨(R u1 Z819 1),(R Z4809 u76 76),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1640,(R Z5410 u124 124),Z1640,Z1640⟩,⟨(R Z2766 u125 125),Z6794,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4075 u100 100),Z7582,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1007 84),(R Z4943 u107 107),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R (R Z1844 u44 44) u52 52),(R (R Z5524 u93 93) u100 100),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨Z3018,Z6911,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z367 71),Z4359,Z7782,(R u71 Z367 71)⟩,⟨(R u71 Z1161 71),Z5048,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2097 57),(R (R Z5657 u100 100) u102 102),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3425,(R (R Z7072 u28 28) u74 74),Z3425,Z3425⟩⟩,⟨⟨(R Z646 u93 93),(R Z4603 u107 107),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R Z1364 u28 28),Z5288,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u121 Z2535 121),Z5832,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3616,Z7196,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3860,Z7428,(R u65 Z25 65)⟩,⟨Z873,(R Z4834 u76 76),Z873,Z873⟩,⟨(R u1 Z1674 1),Z5438,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2831,Z6832,Z2831,Z2831⟩⟩,⟨⟨Z290,Z4193,Z7624,Z290⟩,⟨Z1046,(R Z4966 u93 93),Z1046,Z1046⟩,⟨Z1925,(R (R Z5556 u93 93) u107 107),Z1925,Z1925⟩,⟨(R u127 Z3254 127),Z6939,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4423 u100 100),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1205 u20 20),(R Z5208 u93 93),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R Z2213 u44 44),(R Z5695 u100 100),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3472,(R Z7100 u74 74),Z3472,Z3472⟩⟩,⟨⟨Z681,Z4698,Z681,Z681⟩,⟨Z1393,Z5322,Z1393,Z1393⟩,⟨Z2596,(R Z6721 u28 28),Z2596,Z2596⟩,⟨Z3658,Z7231,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3955,Z7465,(R u1 Z41 1)⟩,⟨(R u84 Z901 84),(R (R (R Z4857 u76 76) u102 102) u124 124),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1724,(R Z5460 u102 102),Z1724,Z1724⟩,⟨(R u127 Z2865 127),Z6860,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R u71 Z318 71),Z4256,Z7698,(R u71 Z318 71)⟩,⟨(R (R Z1100 u30 30) u54 54),Z4988,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u7 Z1992 7),(R Z5592 u100 100),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3327,(R Z6994 u28 28),Z3327,Z3327⟩⟩,⟨⟨Z503,(R (R Z4480 u100 100) u107 107),Z503,Z503⟩,⟨Z1228,(R Z5232 u93 93),Z1228,Z1228⟩,⟨(R Z2347 u125 125),(R Z5729 u102 102),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3522,(R (R Z7131 u28 28) u74 74),Z3522,Z3522⟩⟩,⟨⟨(R u7 Z722 7),(R Z4746 u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u126 Z1545 126),Z5347,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u116 Z2642 116),(R Z6743 u74 74),(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3738,Z7262,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4020 u76 76),(R Z7524 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z940 u20 20),Z4921,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1782,(R Z5497 u124 124),Z1782,Z1782⟩,⟨Z2920,(R (R Z6891 u28 28) u74 74),Z2920,Z2920⟩⟩,⟨⟨(R u7 Z335 7),Z4295,(R Z7742 u28 28),(R u7 Z335 7)⟩,⟨Z1125,(R Z5021 u107 107),Z1125,Z1125⟩,⟨Z2030,(R Z5622 u107 107),Z2030,Z2030⟩,⟨Z3376,(R Z7046 u74 74),Z3376,Z3376⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R Z4524 u102 102),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨Z1296,(R (R Z5256 u100 100) u124 124),Z1296,Z1296⟩,⟨(R u127 Z2441 127),(R (R Z5794 u107 107) u124 124),(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3572,(R Z7166 u74 74),Z3572,Z3572⟩⟩,⟨⟨Z775,(R (R Z4785 u76 76) u93 93),Z775,Z775⟩,⟨(R u127 Z1588 127),(R (R Z5371 u102 102) u124 124),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R u116 (R u84 Z2699 84) 116),Z6764,(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩,⟨Z3780,Z7301,Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3828,Z7398,(R u1 Z12 1)⟩,⟨(R u1 Z827 1),(R (R (R Z4815 u76 76) u93 93) u102 102),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1649,(R (R Z5419 u93 93) u100 100),Z1649,Z1649⟩,⟨(R Z2771 u125 125),(R Z6808 u28 28),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4088 u107 107),(R Z7591 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u116 (R u84 Z1011 84) 116),Z4949,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1893,(R (R Z5529 u93 93) u100 100),Z1893,Z1893⟩,⟨(R u57 Z3032 57),Z6919,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z386,(R (R Z4375 u93 93) u100 100),Z386,Z386⟩,⟨(R u71 Z1169 71),(R Z5054 u124 124),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R (R Z5672 u100 100) u107 107),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3433,(R Z7076 u74 74),Z3433,Z3433⟩⟩,⟨⟨(R Z651 u93 93),Z4631,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1373,(R Z5301 u124 124),Z1373,Z1373⟩,⟨(R u121 Z2548 121),(R Z5855 u124 124),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3623,Z7203,Z3623,Z3623⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3864,Z7437,(R u65 Z29 65)⟩,⟨Z884,(R (R (R Z4840 u76 76) u100 100) u107 107),Z884,Z884⟩,⟨(R u65 Z1692 65),(R (R Z5443 u100 100) u102 102),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2848,(R Z6840 u28 28),Z2848,Z2848⟩⟩,⟨⟨(R Z297 u102 102),(R Z4206 u100 100),(R Z7646 u28 28),(R Z297 u102 102)⟩,⟨Z1056,(R Z4973 u93 93),Z1056,Z1056⟩,⟨Z1931,(R Z5563 u93 93),Z1931,Z1931⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),Z6953,(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩,⟨⟨Z446,Z4447,Z446,Z446⟩,⟨Z1212,(R Z5213 u107 107),Z1212,Z1212⟩,⟨(R u46 Z2299 46),(R Z5702 u100 100),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3491,(R (R Z7108 u28 28) u74 74),Z3491,Z3491⟩⟩,⟨⟨(R (R Z701 u74 74) u110 110),(R Z4704 u124 124),(R (R Z701 u74 74) u110 110),(R (R Z701 u74 74) u110 110)⟩,⟨(R u84 Z1431 84),(R (R Z5329 u93 93) u102 102),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2605,Z6726,Z2605,Z2605⟩,⟨Z3666,Z7241,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3982 u76 76),Z7473,(R u1 Z45 1)⟩,⟨(R u84 Z905 84),(R (R (R Z4874 u76 76) u107 107) u124 124),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u106 Z1758 106),(R Z5475 u107 107),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2874,Z6868,Z2874,Z2874⟩⟩,⟨⟨(R u71 Z322 71),(R Z4266 u100 100),Z7707,(R u71 Z322 71)⟩,⟨Z1105,(R Z4994 u100 100),Z1105,Z1105⟩,⟨(R u7 Z1997 7),(R (R Z5596 u100 100) u124 124),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3337,Z7002,Z3337,Z3337⟩⟩,⟨⟨Z517,(R Z4490 u100 100),Z517,Z517⟩,⟨(R u57 Z1242 57),(R Z5238 u107 107),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R u46 (R Z2370 u42 42) 46) u48 48),(R Z5740 u102 102),(R (R u46 (R Z2370 u42 42) 46) u48 48),(R (R u46 (R Z2370 u42 42) 46) u48 48)⟩,⟨Z3531,(R Z7139 u74 74),Z3531,Z3531⟩⟩,⟨⟨(R u71 Z736 71),(R Z4768 u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1554,(R Z5355 u100 100),Z1554,Z1554⟩,⟨(R u116 Z2647 116),Z6749,(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3749,Z7272,Z3749,Z3749⟩⟩⟩,⟨⟨⟨Z141,(R Z4036 u76 76),Z7532,Z141⟩,⟨(R u84 Z945 84),(R Z4925 u100 100),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R (R Z1813 u100 100) u107 107),Z5503,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R u57 Z2941 57),(R Z6895 u74 74),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4306 u124 124),(R Z7749 u28 28),(R u7 Z339 7)⟩,⟨Z1129,(R Z5026 u107 107),Z1129,Z1129⟩,⟨Z2042,Z5628,Z2042,Z2042⟩,⟨Z3384,(R Z7054 u74 74),Z3384,Z3384⟩⟩,⟨⟨Z602,(R Z4539 u102 102),Z602,Z602⟩,⟨Z1315,(R Z5263 u102 102),Z1315,Z1315⟩,⟨(R u112 Z2489 112),(R Z5807 u107 107),(R u112 Z2489 112),(R u112 Z2489 112)⟩,⟨Z3589,Z7179,Z3589,Z3589⟩⟩,⟨⟨(R Z783 u48 48),(R (R Z4790 u76 76) u107 107),(R Z783 u48 48),(R Z783 u48 48)⟩,⟨(R Z1600 u93 93),(R Z5386 u107 107),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2735,Z6773,Z2735,Z2735⟩,⟨Z3786,Z7314,Z3786,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3833,Z7406,(R u1 Z16 1)⟩,⟨(R u65 Z847 65),(R (R Z4822 u76 76) u93 93),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1657 u128 128),(R Z5426 u93 93),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u126 Z2809 126),Z6813,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z267,Z4103,Z7598,Z267⟩,⟨(R u116 (R u84 Z1015 84) 116),(R Z4955 u102 102),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1909,(R (R Z5536 u93 93) u102 102),Z1909,Z1909⟩,⟨(R u127 (R u121 Z3057 121) 127),Z6923,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z4387 u93 93) u107 107),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u71 Z1175 71),(R Z5196 u100 100),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R (R u106 (R Z2187 u74 74) 106) u110 110) u122 122),(R (R Z5677 u100 100) u107 107),(R (R (R u106 (R Z2187 u74 74) 106) u110 110) u122 122),(R (R (R u106 (R Z2187 u74 74) 106) u110 110) u122 122)⟩,⟨Z3443,(R Z7084 u74 74),Z3443,Z3443⟩⟩,⟨⟨(R u46 Z656 46),(R Z4643 u124 124),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨Z1384,Z5307,Z1384,Z1384⟩,⟨Z2560,(R Z5866 u124 124),Z2560,Z2560⟩,⟨Z3642,Z7210,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3881,(R Z7445 u28 28),(R u65 Z33 65)⟩,⟨(R Z888 u20 20),(R (R Z4845 u76 76) u100 100),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u65 Z1700 65),(R Z5449 u100 100),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2852,(R Z6845 u28 28),Z2852,Z2852⟩⟩,⟨⟨(R u7 Z305 7),Z4231,Z7673,(R u7 Z305 7)⟩,⟨(R Z1074 u93 93),(R (R Z4977 u93 93) u124 124),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R u46 Z1939 46),(R Z5574 u93 93),(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u127 (R Z3263 u125 125) 127),Z6971,(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨(R Z462 u42 42),Z4457,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u84 Z1220 84),Z5218,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R Z2321 u61 61),(R (R Z5719 u102 102) u107 107),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3500,(R (R Z7118 u28 28) u74 74),Z3500,Z3500⟩⟩,⟨⟨Z705,(R Z4734 u76 76),Z705,Z705⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5336 u93 93),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2626,(R Z6734 u74 74),Z2626,Z2626⟩,⟨Z3689,(R Z7249 u28 28),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3990 u76 76),Z7482,(R u65 Z67 65)⟩,⟨Z909,(R Z4889 u76 76),Z909,Z909⟩,⟨Z1767,Z5482,Z1767,Z1767⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6875,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4271 u102 102),Z7715,(R u71 Z327 71)⟩,⟨Z1112,(R Z4999 u100 100),Z1112,Z1112⟩,⟨(R u71 Z2013 71),(R Z5603 u102 102),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3352,Z7022,Z3352,Z3352⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z4498 u100 100),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R u57 Z1254 57),Z5244,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R (R Z2425 u48 48) u63 63),(R (R Z5745 u102 102) u124 124),(R (R Z2425 u48 48) u63 63),(R (R Z2425 u48 48) u63 63)⟩,⟨Z3547,(R Z7147 u74 74),Z3547,Z3547⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4773 u76 76) u102 102),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1559,(R Z5360 u100 100),Z1559,Z1559⟩,⟨Z2655,Z6753,Z2655,Z2655⟩,⟨Z3754,Z7280,Z3754,Z3754⟩⟩⟩,⟨⟨⟨Z163,Z4055,Z7547,Z163⟩,⟨Z969,Z4932,Z969,Z969⟩,⟨(R Z1817 u107 107),(R (R Z5510 u93 93) u102 102),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6901,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4322 u100 100),(R Z7758 u28 28),(R u7 Z343 7)⟩,⟨(R u7 Z1139 7),Z5032,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2053,Z5639,Z2053,Z2053⟩,⟨Z3390,(R (R Z7058 u28 28) u74 74),Z3390,Z3390⟩⟩,⟨⟨Z620,(R (R Z4545 u102 102) u124 124),Z620,Z620⟩,⟨(R (R Z1338 u74 74) u122 122),(R Z5277 u107 107),(R (R Z1338 u74 74) u122 122),(R (R Z1338 u74 74) u122 122)⟩,⟨(R u57 Z2509 57),(R (R Z5812 u107 107) u124 124),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3596,Z7188,Z3596,Z3596⟩⟩,⟨⟨Z798,(R Z4795 u76 76),Z798,Z798⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5393,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6782,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3803,Z7332,Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3841,Z7417,(R u65 Z20 65)⟩,⟨Z859,(R (R Z4827 u76 76) u102 102),Z859,Z859⟩,⟨(R u1 Z1666 1),(R Z5432 u102 102),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2825,Z6824,Z2825,Z2825⟩⟩,⟨⟨Z271,(R Z4114 u124 124),Z7609,Z271⟩,⟨Z1025,Z4961,Z1025,Z1025⟩,⟨(R Z1920 u102 102),(R (R (R Z5540 u93 93) u102 102) u124 124),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z6933,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4407 u93 93),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1196,Z5202,Z1196,Z1196⟩,⟨Z2208,(R Z5683 u100 100),Z2208,Z2208⟩,⟨Z3449,(R Z7095 u74 74),Z3449,Z3449⟩⟩,⟨⟨(R u46 Z665 46),Z4683,(R u46 Z665 46),(R u46 Z665 46)⟩,⟨Z1389,(R Z5316 u102 102),Z1389,Z1389⟩,⟨(R (R Z2585 u54 54) u58 58),Z6716,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3649,Z7221,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3930 u102 102),(R Z7450 u28 28),(R u1 Z37 1)⟩,⟨(R u84 Z894 84),(R (R Z4853 u76 76) u102 102),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1706,(R (R Z5455 u102 102) u107 107),Z1706,Z1706⟩,⟨(R u127 Z2856 127),Z6851,(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4246 u124 124),(R Z7690 u28 28),(R u7 Z314 7)⟩,⟨Z1079,Z4983,Z1079,Z1079⟩,⟨(R u7 Z1984 7),(R (R Z5584 u93 93) u124 124),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3321,Z6984,Z3321,Z3321⟩⟩,⟨⟨Z496,(R (R Z4472 u100 100) u102 102),Z496,Z496⟩,⟨Z1224,(R (R Z5224 u93 93) u102 102),Z1224,Z1224⟩,⟨(R (R Z2342 u110 110) u125 125),(R (R (R Z5723 u102 102) u107 107) u124 124),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3506,(R Z7122 u74 74),Z3506,Z3506⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4739 u76 76) u100 100),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u126 Z1539 126),(R Z5341 u102 102),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R Z2634 u52 52),(R Z6739 u74 74),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3716,(R Z7254 u28 28),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4002 u76 76) u100 100),Z7503,(R u7 (R u1 Z89 1) 7)⟩,⟨Z928,(R Z4895 u76 76),Z928,Z928⟩,⟨Z1773,(R Z5486 u124 124),Z1773,Z1773⟩,⟨(R u116 Z2910 116),(R Z6887 u74 74),(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4279 u107 107),Z7724,(R u71 Z331 71)⟩,⟨Z1119,(R Z5007 u102 102),Z1119,Z1119⟩,⟨(R u71 Z2021 71),(R Z5617 u107 107),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3359,(R Z7042 u74 74),Z3359,Z3359⟩⟩,⟨⟨Z548,(R (R Z4506 u100 100) u124 124),Z548,Z548⟩,⟨(R u121 Z1276 121),(R Z5250 u100 100),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u127 (R u112 Z2430 112) 127),(R Z5790 u107 107),(R u127 (R u112 Z2430 112) 127),(R u127 (R u112 Z2430 112) 127)⟩,⟨Z3564,(R Z7155 u74 74),Z3564,Z3564⟩⟩,⟨⟨(R u71 Z751 71),(R Z4780 u76 76),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1577 u63 63),(R Z5367 u102 102),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2659,Z6757,Z2659,Z2659⟩,⟨Z3773,Z7296,Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z4064,Z7572,(R (R Z189 u76 76) u100 100)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R Z4938 u93 93),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1831,(R Z5518 u93 93),Z1831,Z1831⟩,⟨(R u121 Z2961 121),Z6906,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z363 71),Z4348,Z7770,(R u71 Z363 71)⟩,⟨(R u7 Z1146 7),Z5043,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u112 Z2076 112),(R Z5648 u124 124),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3417,(R Z7068 u74 74),Z3417,Z3417⟩⟩,⟨⟨Z626,(R Z4590 u107 107),Z626,Z626⟩,⟨Z1355,(R Z5282 u107 107),Z1355,Z1355⟩,⟨(R u57 Z2518 57),Z5825,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3611,(R Z7192 u28 28),Z3611,Z3611⟩⟩,⟨⟨(R Z805 u76 76),(R (R Z4801 u76 76) u100 100),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1634,Z5404,Z1634,Z1634⟩,⟨Z2757,Z6787,Z2757,Z2757⟩,⟨Z3818,Z7347,Z3818,Z3818⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3825,Z7383,(R u1 Z6 1)⟩,⟨(R u1 Z821 1),(R Z4810 u76 76),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1643,Z5412,Z1643,Z1643⟩,⟨(R Z2767 u125 125),Z6795,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4076 u100 100),(R Z7588 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1008 84),Z4944,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1871,(R (R Z5526 u93 93) u100 100),Z1871,Z1871⟩,⟨(R u57 Z3020 57),Z6912,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4364 u124 124),Z7809,(R u71 Z368 71)⟩,⟨(R u71 Z1163 71),(R Z5049 u124 124),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2099 57),(R (R Z5659 u100 100) u102 102),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3427,(R Z7073 u74 74),Z3427,Z3427⟩⟩,⟨⟨Z647,(R Z4610 u107 107),Z647,Z647⟩,⟨(R Z1365 u28 28),Z5289,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u121 Z2538 121),(R Z5833 u124 124),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3617,Z7197,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3861,Z7429,(R u65 Z26 65)⟩,⟨Z881,(R Z4835 u76 76),Z881,Z881⟩,⟨(R u1 Z1675 1),Z5439,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2832,Z6833,Z2832,Z2832⟩⟩,⟨⟨Z294,Z4195,(R Z7633 u28 28),Z294⟩,⟨Z1047,(R (R Z4967 u93 93) u100 100),Z1047,Z1047⟩,⟨(R u46 Z1926 46),(R Z5560 u93 93),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R u127 Z3255 127),Z6940,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4424 u100 100),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1207 u20 20),Z5209,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R Z2214 u44 44),(R (R Z5696 u100 100) u124 124),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3473,(R Z7101 u74 74),Z3473,Z3473⟩⟩,⟨⟨Z686,Z4699,Z686,Z686⟩,⟨Z1421,Z5323,Z1421,Z1421⟩,⟨(R u116 Z2598 116),Z6723,(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3661,Z7232,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3966 u124 124),Z7467,(R u1 Z42 1)⟩,⟨(R u84 Z902 84),(R (R Z4868 u76 76) u107 107),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1728,(R Z5461 u102 102),Z1728,Z1728⟩,⟨(R u127 Z2866 127),Z6863,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4259 u93 93),Z7699,(R u71 Z319 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z4989 u124 124),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1993 7),(R Z5593 u100 100),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3328,(R Z6995 u28 28),Z3328,Z3328⟩⟩,⟨⟨Z509,(R Z4482 u100 100),Z509,Z509⟩,⟨Z1232,(R (R Z5233 u93 93) u124 124),Z1232,Z1232⟩,⟨(R u62 (R u46 Z2356 46) 62),(R (R Z5730 u102 102) u124 124),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3524,(R (R Z7132 u28 28) u74 74),Z3524,Z3524⟩⟩,⟨⟨(R u7 Z723 7),(R Z4747 u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u126 Z1546 126),Z5349,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u116 Z2644 116),(R Z6745 u74 74),(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3741,Z7265,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4026 u76 76),(R Z7525 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z941 u20 20),Z4922,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1787,Z5499,Z1787,Z1787⟩,⟨(R u116 Z2923 116),(R Z6892 u74 74),(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨(R u7 Z336 7),Z4299,(R Z7743 u28 28),(R u7 Z336 7)⟩,⟨Z1126,(R Z5023 u107 107),Z1126,Z1126⟩,⟨Z2031,(R (R Z5623 u107 107) u124 124),Z2031,Z2031⟩,⟨Z3378,(R Z7047 u74 74),Z3378,Z3378⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R Z4532 u102 102),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z5259 u102 102) u107 107),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u127 Z2443 127),(R Z5802 u107 107),(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3574,Z7173,Z3574,Z3574⟩⟩,⟨⟨Z779,(R Z4786 u76 76),Z779,Z779⟩,⟨(R u127 Z1589 127),(R Z5382 u107 107),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R u116 (R u84 Z2705 84) 116),(R Z6769 u28 28),(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩,⟨Z3782,Z7306,Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3829,Z7399,(R u1 Z13 1)⟩,⟨(R u65 Z840 65),(R (R Z4818 u76 76) u93 93),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1654 u128 128),(R (R Z5420 u93 93) u102 102),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u126 Z2800 126),Z6810,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4092,(R Z7592 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R Z4952 u93 93),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1894,(R (R (R Z5530 u93 93) u100 100) u124 124),Z1894,Z1894⟩,⟨(R u57 Z3033 57),Z6920,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z387,(R (R Z4377 u93 93) u102 102),Z387,Z387⟩,⟨(R u71 Z1171 71),Z5193,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2126 121),(R (R Z5674 u100 100) u107 107),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3437,(R Z7077 u74 74),Z3437,Z3437⟩⟩,⟨⟨Z652,Z4632,Z652,Z652⟩,⟨Z1375,Z5303,Z1375,Z1375⟩,⟨(R u121 Z2550 121),Z5857,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3632,Z7204,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3866,Z7438,(R u65 Z30 65)⟩,⟨(R Z885 u20 20),(R (R Z4841 u76 76) u100 100),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u65 Z1694 65),(R (R Z5445 u100 100) u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2849 u63 63),(R Z6841 u28 28),(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R Z298 u102 102),(R Z4208 u100 100),(R Z7651 u28 28),(R Z298 u102 102)⟩,⟨(R Z1070 u93 93),(R Z4974 u93 93),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u46 Z1933 46),(R (R Z5564 u93 93) u124 124),(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),(R Z6961 u28 28),(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨Z452,Z4451,Z452,Z452⟩,⟨(R u84 Z1213 84),Z5214,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u46 Z2300 46),(R (R Z5703 u100 100) u124 124),(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨Z3493,(R Z7109 u74 74),Z3493,Z3493⟩⟩,⟨⟨(R Z702 u110 110),Z4711,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R (R Z1443 u76 76) u124 124),(R (R Z5331 u93 93) u107 107),(R (R Z1443 u76 76) u124 124),(R (R Z1443 u76 76) u124 124)⟩,⟨(R Z2611 u122 122),(R Z6731 u74 74),(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3670,Z7242,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3984 u76 76),Z7474,(R u65 Z62 65)⟩,⟨(R u84 Z906 84),(R Z4877 u76 76),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z5476 u107 107),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨Z2878,Z6869,Z2878,Z2878⟩⟩,⟨⟨(R u71 Z324 71),(R Z4267 u100 100),Z7709,(R u71 Z324 71)⟩,⟨Z1107,(R Z4996 u100 100),Z1107,Z1107⟩,⟨(R u71 Z2007 71),(R (R Z5599 u102 102) u107 107),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3339,Z7003,Z3339,Z3339⟩⟩,⟨⟨Z519,(R Z4491 u100 100),Z519,Z519⟩,⟨(R u57 Z1245 57),Z5239,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2401,(R (R Z5741 u102 102) u124 124),Z2401,Z2401⟩,⟨Z3534,(R Z7140 u74 74),Z3534,Z3534⟩⟩,⟨⟨(R u71 Z739 71),(R Z4769 u76 76),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1555,(R Z5357 u100 100),Z1555,Z1555⟩,⟨(R u116 Z2649 116),Z6750,(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3750,Z7273,Z3750,Z3750⟩⟩⟩,⟨⟨⟨Z156,(R Z4038 u76 76),Z7533,Z156⟩,⟨(R u84 Z948 84),(R Z4926 u102 102),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R Z1814 u100 100),(R Z5504 u124 124),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u57 Z2945 57),(R Z6896 u74 74),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4307 u124 124),(R Z7751 u28 28),(R u7 Z340 7)⟩,⟨(R u7 Z1132 7),(R (R Z5027 u107 107) u124 124),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2043,Z5629,Z2043,Z2043⟩,⟨Z3385,(R Z7055 u74 74),Z3385,Z3385⟩⟩,⟨⟨Z609,(R Z4540 u102 102),Z609,Z609⟩,⟨Z1316,(R Z5264 u102 102),Z1316,Z1316⟩,⟨(R u112 (R u108 Z2498 108) 112),(R Z5808 u107 107),(R u112 (R u108 Z2498 108) 112),(R u112 (R u108 Z2498 108) 112)⟩,⟨Z3591,Z7181,Z3591,Z3591⟩⟩,⟨⟨Z787,(R Z4791 u76 76),Z787,Z787⟩,⟨Z1606,(R Z5387 u107 107),Z1606,Z1606⟩,⟨(R (R Z2740 u54 54) u61 61),Z6774,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3789,Z7320,Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3835,(R Z7413 u28 28),(R u1 Z17 1)⟩,⟨(R u65 Z849 65),(R (R Z4823 u76 76) u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1658 u128 128),(R Z5427 u93 93),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R u126 Z2813 126),Z6818,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z268,Z4104,Z7599,Z268⟩,⟨(R u116 (R u84 Z1016 84) 116),(R Z4957 u107 107),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z1911,(R (R Z5537 u93 93) u102 102),Z1911,Z1911⟩,⟨(R u121 Z3059 121),Z6925,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4391 u93 93),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1182,(R Z5197 u102 102),Z1182,Z1182⟩,⟨Z2202,(R (R (R Z5678 u100 100) u107 107) u124 124),Z2202,Z2202⟩,⟨Z3445,(R Z7086 u74 74),Z3445,Z3445⟩⟩,⟨⟨Z657,(R Z4644 u124 124),Z657,Z657⟩,⟨Z1386,(R Z5313 u93 93),Z1386,Z1386⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z6713 u74 74),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3644,Z7212,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3895 u76 76),(R Z7446 u28 28),(R u65 Z34 65)⟩,⟨(R Z890 u20 20),(R (R Z4846 u76 76) u100 100),(R Z890 u20 20),(R Z890 u20 20)⟩,⟨(R u65 Z1701 65),(R Z5450 u100 100),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u127 Z2853 127),Z6848,(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨(R u7 Z306 7),Z4235,Z7675,(R u7 Z306 7)⟩,⟨(R Z1075 u93 93),(R Z4979 u100 100),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R Z1947 u54 54),(R (R Z5575 u93 93) u124 124),(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨Z3317,(R Z6972 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R Z464 u42 42),Z4459,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R u84 Z1221 84),Z5219,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2332,(R (R Z5720 u102 102) u107 107),Z2332,Z2332⟩,⟨Z3501,(R Z7119 u74 74),Z3501,Z3501⟩⟩,⟨⟨(R u7 Z707 7),(R Z4735 u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5337 u93 93),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2629,(R Z6735 u74 74),Z2629,Z2629⟩,⟨Z3690,(R Z7250 u28 28),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3992 u76 76),(R Z7491 u28 28),(R u65 Z68 65)⟩,⟨Z910,(R Z4890 u76 76),Z910,Z910⟩,⟨Z1768,Z5483,Z1768,Z1768⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z6884 u74 74),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4272 u102 102),Z7718,(R u71 Z328 71)⟩,⟨Z1114,(R (R Z5000 u100 100) u124 124),Z1114,Z1114⟩,⟨(R u71 Z2016 71),(R Z5604 u102 102),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3353,(R Z7037 u74 74),Z3353,Z3353⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R Z4499 u100 100),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R u121 Z1265 121),(R Z5245 u124 124),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2426 u48 48) u63 63),(R Z5747 u102 102),(R (R Z2426 u48 48) u63 63),(R (R Z2426 u48 48) u63 63)⟩,⟨Z3548,(R Z7149 u74 74),Z3548,Z3548⟩⟩,⟨⟨(R u71 Z746 71),(R Z4776 u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1564,(R (R Z5361 u100 100) u124 124),Z1564,Z1564⟩,⟨Z2656,(R Z6754 u28 28),Z2656,Z2656⟩,⟨Z3756,Z7293,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4056,Z7552,(R Z164 u20 20)⟩,⟨(R u84 Z998 84),Z4934,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1819,(R (R Z5512 u93 93) u107 107),Z1819,Z1819⟩,⟨(R u121 Z2955 121),Z6902,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4328 u102 102),(R Z7762 u28 28),(R u7 Z344 7)⟩,⟨(R u7 Z1141 7),Z5033,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2054 u48 48),Z5640,(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨Z3412,(R Z7059 u74 74),Z3412,Z3412⟩⟩,⟨⟨Z621,(R (R Z4546 u102 102) u124 124),Z621,Z621⟩,⟨(R (R Z1339 u74 74) u122 122),(R Z5279 u107 107),(R (R Z1339 u74 74) u122 122),(R (R Z1339 u74 74) u122 122)⟩,⟨(R u57 Z2512 57),(R (R Z5814 u107 107) u124 124),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3608,Z7189,Z3608,Z3608⟩⟩,⟨⟨(R u112 Z799 112),(R Z4796 u76 76),(R u112 Z799 112),(R u112 Z799 112)⟩,⟨(R (R Z1630 u30 30) u64 64),Z5394,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2748,(R Z6783 u28 28),Z2748,Z2748⟩,⟨Z3805,Z7334,Z3805,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3854,Z7418,(R u65 Z21 65)⟩,⟨Z864,(R Z4830 u76 76),Z864,Z864⟩,⟨(R u1 Z1668 1),(R Z5434 u107 107),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2826,(R Z6829 u28 28),Z2826,Z2826⟩⟩,⟨⟨Z272,(R Z4116 u124 124),Z7613,Z272⟩,⟨Z1030,Z4962,Z1030,Z1030⟩,⟨(R Z1921 u102 102),(R (R Z5551 u93 93) u107 107),(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),Z6934,(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4411 u93 93),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1197,Z5203,Z1197,Z1197⟩,⟨Z2209,(R (R Z5685 u100 100) u124 124),Z2209,Z2209⟩,⟨Z3469,(R (R Z7097 u28 28) u74 74),Z3469,Z3469⟩⟩,⟨⟨(R u46 Z667 46),(R Z4686 u124 124),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨Z1390,(R Z5318 u107 107),Z1390,Z1390⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6717,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3651,Z7222,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3931 u102 102),Z7455,(R u1 Z38 1)⟩,⟨Z895,(R (R Z4854 u76 76) u102 102),Z895,Z895⟩,⟨Z1712,(R Z5456 u102 102),Z1712,Z1712⟩,⟨(R u127 Z2859 127),Z6856,(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4248 u124 124),(R Z7691 u28 28),(R u7 Z315 7)⟩,⟨Z1082,Z4985,Z1082,Z1082⟩,⟨(R u7 Z1986 7),(R (R Z5587 u100 100) u102 102),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3323,Z6986,Z3323,Z3323⟩⟩,⟨⟨Z497,(R (R Z4477 u100 100) u107 107),Z497,Z497⟩,⟨(R u84 Z1225 84),(R (R Z5226 u93 93) u107 107),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z5726 u102 102),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3517,(R (R Z7128 u28 28) u74 74),Z3517,Z3517⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4740 u76 76) u102 102),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u126 Z1541 126),(R Z5343 u107 107),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2635 u52 52),(R Z6740 u74 74),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3719,(R Z7256 u28 28),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4006 u76 76) u102 102),Z7506,(R u7 (R u1 Z99 1) 7)⟩,⟨Z932,(R (R Z4896 u76 76) u124 124),Z932,Z932⟩,⟨Z1776,Z5494,Z1776,Z1776⟩,⟨(R u116 Z2911 116),(R Z6888 u74 74),(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R u71 Z332 71),Z4284,(R Z7734 u28 28),(R u71 Z332 71)⟩,⟨Z1121,(R Z5008 u102 102),Z1121,Z1121⟩,⟨(R u71 Z2022 71),(R Z5619 u107 107),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3372,(R (R Z7043 u28 28) u74 74),Z3372,Z3372⟩⟩,⟨⟨Z551,(R (R Z4508 u100 100) u124 124),Z551,Z551⟩,⟨(R u121 Z1277 121),(R Z5252 u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u112 Z2431 112),(R Z5791 u107 107),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3566,(R Z7158 u74 74),Z3566,Z3566⟩⟩,⟨⟨Z758,(R Z4781 u76 76),Z758,Z758⟩,⟨(R Z1578 u63 63),(R Z5368 u102 102),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2665,Z6758,Z2665,Z2665⟩,⟨Z3775,(R Z7297 u28 28),Z3775,Z3775⟩⟩⟩,⟨⟨⟨Z194,(R Z4068 u93 93),(R Z7578 u28 28),Z194⟩,⟨(R u84 Z1004 84),Z4939,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R (R Z1839 u44 44) u52 52),(R (R Z5519 u93 93) u124 124),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R u121 Z2962 121),(R Z6907 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z364 71),Z4349,Z7771,(R u71 Z364 71)⟩,⟨(R u7 Z1148 7),Z5044,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2079 u100 100) u102 102),(R Z5650 u124 124),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨Z3418,(R Z7069 u74 74),Z3418,Z3418⟩⟩,⟨⟨Z629,(R Z4592 u107 107),Z629,Z629⟩,⟨Z1358,(R (R Z5283 u107 107) u124 124),Z1358,Z1358⟩,⟨(R u57 Z2521 57),(R Z5826 u124 124),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3613,Z7193,Z3613,Z3613⟩⟩,⟨⟨Z811,(R (R Z4802 u76 76) u102 102),Z811,Z811⟩,⟨Z1635,Z5405,Z1635,Z1635⟩,⟨Z2758,Z6788,Z2758,Z2758⟩,⟨Z3820,(R Z7356 u28 28),Z3820,Z3820⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35441 ok35441)
