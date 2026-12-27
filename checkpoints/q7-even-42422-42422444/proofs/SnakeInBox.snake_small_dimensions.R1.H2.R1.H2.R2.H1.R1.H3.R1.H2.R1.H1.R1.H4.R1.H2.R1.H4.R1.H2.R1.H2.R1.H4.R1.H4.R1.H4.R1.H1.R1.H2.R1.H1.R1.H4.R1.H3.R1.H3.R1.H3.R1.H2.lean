import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1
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
private def s36621 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3408225) (lf 8560262142076933308496) (lf 90117)) (node (lf 15235080355) (lf 954848889352650780) (lf 15235080355) (lf 15235080355)) (node (lf 13356277955) (lf 125358687682646) (lf 13356277955) (lf 13356277955)) (node (lf 53332689952801) (lf 7453250302382673575962) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 385031) (lf 10470121500) (lf 385031) (lf 385031)) (node (lf 92919941079177) (lf 128654135607336) (lf 92919941079177) (lf 92919941079177)) (node (lf 1663051) (lf 7674566185375712411656) (lf 1663051) (lf 1663051)) (node (lf 8781695141208057757862) (lf 7969930276531855818784) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 117108257235091) (lf 1053962166686400523) (lf 117108257235091) (lf 117108257235091)) (node (lf 4228243499) (lf 7896161325630509187124) (lf 4228243499) (lf 4228243499)) (node (lf 6510223437) (lf 8781587002582412951560) (lf 6510223437) (lf 6510223437)) (node (lf 7986798679) (lf 8781541983078813581350) (lf 7986798679) (lf 7986798679))) (node (node (lf 8043618171440365453450) (lf 116558433779736) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 450601) (lf 8043735281518988918842) (lf 450601) (lf 450601)) (node (lf 1777753) (lf 7969876222341210996748) (lf 1777753) (lf 1777753)) (node (lf 3309861) (lf 7305793463174249873470) (lf 3309861) (lf 3309861)))) (node (node (node (lf 106663500726410) (lf 3457387) (lf 106663500726410) (lf 106663500726410)) (node (lf 125906229436579) (lf 8634112140179386712092) (lf 125906229436579) (lf 125906229436579)) (node (lf 6778691653) (lf 128658162139236) (lf 6778691653) (lf 6778691653)) (node (lf 15772475619) (lf 8781541976481743814682) (lf 15772475619) (lf 15772475619))) (node (node (lf 1187857) (lf 981879282806915083) (lf 1187857) (lf 1187857)) (node (lf 32438747504683) (lf 100067101294636) (lf 32438747504683) (lf 32438747504683)) (node (lf 8634004080183119200394) (lf 7305658325498614562824) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1630363545429098570) (lf 7305676355290286866468) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 12282224793) (lf 6198808653873847435288) (lf 12282224793) (lf 12282224793)) (node (lf 3288703017) (lf 119858847760436) (lf 3288703017) (lf 3288703017)) (node (lf 14430150867) (lf 7674512144379207122956) (lf 14430150867) (lf 14430150867)) (node (lf 7986864223) (lf 7969786166841337839658) (lf 7986864223) (lf 7986864223))) (node (node (lf 87971467575436) (lf 125354526933016) (lf 87971467575436) (lf 87971467575436)) (node (lf 105015911276715) (lf 8043744298613848326220) (lf 105015911276715) (lf 105015911276715)) (node (lf 52233044189211) (lf 7305604288900155785236) (lf 52233044189211) (lf 52233044189211)) (node (lf 3178801) (lf 8781560010671462629438) (lf 3178801) (lf 3178801)))) (node (node (node (lf 92369178460297) (lf 3187075) (lf 92369178460297) (lf 92369178460297)) (node (lf 100616656707747) (lf 7822239234749645635624) (lf 100616656707747) (lf 100616656707747)) (node (lf 56630151012419) (lf 1071978764957499486) (lf 56630151012419) (lf 56630151012419)) (node (lf 128108474179749) (lf 6494001599448057430048) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 11879456905) (lf 837769595577647158) (lf 11879456905) (lf 11879456905)) (node (lf 129205167022243) (lf 8486457131592242069548) (lf 129205167022243) (lf 129205167022243)) (node (lf 114912724033677) (lf 7674638242969750470664) (lf 114912724033677) (lf 114912724033677)) (node (lf 7449927759) (lf 7453367401470543560740) (lf 7449927759) (lf 7449927759))) (node (node (lf 2214797321) (lf 756688306724732952) (lf 2214797321) (lf 2214797321)) (node (lf 3959873587) (lf 918834385984782390) (lf 3959873587) (lf 3959873587)) (node (lf 102762974726248130400632900) (lf 6125039685380314759180) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 3195149) (lf 7969903260431649685546) (lf 3195149) (lf 3195149))) (node (node (lf 12819095707) (lf 6862963500321660567580) (lf 12819095707) (lf 12819095707)) (node (lf 4094074925) (lf 8634112166567665778764) (lf 4094074925) (lf 4094074925)) (node (lf 999919527894007962) (lf 7453232284685629177876) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3293511) (lf 7969903274725300846660) (lf 3293511) (lf 3293511)))) (node (node (node (lf 81000834017446539126980612) (lf 702645114081869848) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 22542605918217) (lf 8634031081983163662376) (lf 22542605918217) (lf 22542605918217)) (node (lf 7047094343) (lf 7969660047360073564168) (lf 7047094343) (lf 7047094343)) (node (lf 128108608643271) (lf 7969849211738563002400) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 12013756563) (lf 981896874993221643) (lf 12013756563) (lf 12013756563)) (node (lf 11068316684945203691532) (lf 125355869110316) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 7449862223) (lf 8191237149027105013768) (lf 7449862223) (lf 7449862223)) (node (lf 679987) (lf 8560081975002093977638) (lf 679987) (lf 679987))) (node (node (lf 50031738724379) (lf 6863008534118911098904) (lf 50031738724379) (lf 50031738724379)) (node (lf 93091568025196665124454420) (lf 981884780768084022) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 12618104422856315822162) (lf 7453232280287582666764) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 3195163) (lf 7674728336952530599984) (lf 3195163) (lf 3195163))) (node (node (lf 88521290514584) (lf 7527091322972686172188) (lf 88521290514584) (lf 88521290514584)) (node (lf 516157) (lf 1053958868151566420) (lf 516157) (lf 516157)) (node (lf 6510338127) (lf 7969930269934786052116) (lf 6510338127) (lf 6510338127)) (node (lf 3490133) (lf 8560226107782356140102) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 548871) (lf 3539297) (lf 8781695128555888640080) (lf 548871)) (node (lf 1351717) (lf 963856088607408156) (lf 1351717) (lf 1351717)) (node (lf 13624729795) (lf 1035947767908532314) (lf 13624729795) (lf 13624729795)) (node (lf 12986944728738600517664) (lf 7674701303260138422298) (lf 12986944728738600517664) (lf 12986944728738600517664))) (node (node (lf 81605370723245044590002182) (lf 837761893560287243) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 128104447402121) (lf 7896017206044386557996) (lf 128104447402121) (lf 128104447402121)) (node (lf 99740291233317385855918090) (lf 6125057697579801018376) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1908841) (lf 8560262115688654241824) (lf 1908841) (lf 1908841))) (node (node (lf 99516339658901) (lf 125351037239307) (lf 99516339658901) (lf 99516339658901)) (node (lf 7449600047) (lf 8486457135990288580660) (lf 7449600047) (lf 7449600047)) (node (lf 114912791199888) (lf 8560289124092278980616) (lf 114912791199888) (lf 114912791199888)) (node (lf 2023639) (lf 8560199068592405823526) (lf 2023639) (lf 2023639))) (node (node (lf 18143888236557) (lf 8486466127796380549144) (lf 18143888236557) (lf 18143888236557)) (node (lf 434201) (lf 117660227125306) (lf 434201) (lf 434201)) (node (lf 53332287348761) (lf 8781541968785162420236) (lf 53332287348761) (lf 53332287348761)) (node (lf 3260711) (lf 8560172060188781084734) (lf 3260711) (lf 3260711)))) (node (node (node (lf 4630585349) (lf 3285391) (lf 4630585349) (lf 4630585349)) (node (lf 125906229502117) (lf 6715389554328785485864) (lf 125906229502117) (lf 125906229502117)) (node (lf 125907840311491) (lf 909811794976522266) (lf 125907840311491) (lf 125907840311491)) (node (lf 15772442787) (lf 8560199061995336056858) (lf 15772442787) (lf 15772442787))) (node (node (lf 5435957261) (lf 837768490630152203) (lf 5435957261) (lf 5435957261)) (node (lf 90068884478223274941366282) (lf 8633913990591875072044) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1679437) (lf 8191102041038283653128) (lf 1679437) (lf 1679437)) (node (lf 131407411962059) (lf 8191120070829955956772) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 14429905055) (lf 6862891440528599253016) (lf 14429905055) (lf 14429905055)) (node (lf 97318390276241) (lf 125356405981236) (lf 97318390276241) (lf 97318390276241)) (node (lf 14698602707) (lf 8781316788803793485836) (lf 14698602707) (lf 14698602707)) (node (lf 210014640521278) (lf 7674701312056231444522) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 2214846491) (lf 6346436651858344083484) (lf 2214846491) (lf 2214846491)) (node (lf 104466155454634) (lf 981896875395989580) (lf 104466155454634) (lf 104466155454634)) (node (lf 12765570287955625001034) (lf 8559982885914686996500) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3522869) (lf 8781587032269226901566) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1138699) (lf 3416479) (lf 1138699) (lf 1138699)) (node (lf 127005875314855) (lf 837761896110571560) (lf 127005875314855) (lf 127005875314855)) (node (lf 127008023044291) (lf 6124949611188743929864) (lf 127008023044291) (lf 127008023044291)) (node (lf 125909249589412) (lf 7010528447911373914144) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 14027202705) (lf 1026920777309929483) (lf 14027202705) (lf 14027202705)) (node (lf 8633913990596238000266) (lf 963864884700430380) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 112713499443340) (lf 7231979435594699227144) (lf 112713499443340) (lf 112713499443340)) (node (lf 131407344877774) (lf 7674755351953225105444) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 10268876937) (lf 7527046284777389129752) (lf 10268876937) (lf 10268876937)) (node (lf 12148170899) (lf 8043735279319965663286) (lf 12148170899) (lf 12148170899)) (node (lf 102762974726248130400518164) (lf 7231844329804901122060) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 3162383) (lf 8191291210914331230250) (lf 3162383) (lf 3162383))) (node (node (lf 14966841503) (lf 6715425576528734748700) (lf 14966841503) (lf 14966841503)) (node (lf 516155) (lf 963886874932985940) (lf 516155) (lf 516155)) (node (lf 6241869853) (lf 7453277320681902964756) (lf 6241869853) (lf 6241869853)) (node (lf 3195211) (lf 8191291225207982391364) (lf 3195211) (lf 3195211)))) (node (node (node (lf 112711552966797) (lf 954846693215076376) (lf 112711552966797) (lf 112711552966797)) (node (lf 2751782921) (lf 8412679160297501147176) (lf 2751782921) (lf 2751782921)) (node (lf 7047012361) (lf 7231817306008113594376) (lf 7047012361) (lf 7047012361)) (node (lf 131407277777063) (lf 7453367399271520305184) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 46732801122323) (lf 963886877818667092) (lf 46732801122323) (lf 46732801122323)) (node (lf 97318390243469) (lf 7527091336166825705524) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040730831) (lf 7969885227341442498568) (lf 16040730831) (lf 16040730831)) (node (lf 2023603) (lf 7453340380972290916390) (lf 2023603) (lf 2023603))) (node (node (lf 85232590831888008332066826) (lf 102264782405656) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 99517749035156) (lf 119858981978166) (lf 99517749035156) (lf 99517749035156)) (node (lf 14967054551) (lf 7305676342096147333132) (lf 14967054551) (lf 14967054551)) (node (lf 3326235) (lf 7969885249331675054128) (lf 3326235) (lf 3326235))) (node (node (lf 1335331) (lf 8412535038512355262492) (lf 1335331) (lf 1335331)) (node (lf 4228259873) (lf 125358553464916) (lf 4228259873) (lf 4228259873)) (node (lf 105784551419033653416149022) (lf 7010483408616565243930) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3490135) (lf 8781623065464292442182) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 548899) (lf 3457381) (lf 548899) (lf 548899)) (node (lf 55528894341157) (lf 8486484144393913319452) (lf 55528894341157) (lf 55528894341157)) (node (lf 15235375299) (lf 125358956118106) (lf 15235375299) (lf 15235375299)) (node (lf 6913040483) (lf 8781505947684724785178) (lf 6913040483) (lf 6913040483))) (node (node (lf 1695889) (lf 1035920282600914984) (lf 1695889) (lf 1695889)) (node (lf 128104984289417) (lf 8633886968994110799916) (lf 128104984289417) (lf 128104984289417)) (node (lf 129206509478091) (lf 7305649318299359805448) (lf 129206509478091) (lf 129206509478091)) (node (lf 15638257893) (lf 6494001601647080685604) (lf 15638257893) (lf 15638257893))) (node (node (lf 810733705035423890) (lf 1138784) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 16040468655) (lf 963869282746941492) (lf 16040468655) (lf 16040468655)) (node (lf 14027423888) (lf 6051198665889813790732) (lf 14027423888) (lf 14027423888)) (node (lf 16577650871) (lf 8781587019075087368230) (lf 16577650871) (lf 16577650871))) (node (node (lf 85837127663781805736280076) (lf 8412697165899917639704) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 34638710399003) (lf 126456320278586) (lf 34638710399003) (lf 34638710399003)) (node (lf 5973385241) (lf 8560199054298754662412) (lf 5973385241) (lf 5973385241)) (node (lf 3195179) (lf 7969885257028256448574) (lf 3195179) (lf 3195179)))) (node (node (node (lf 4630683653) (lf 3359091) (lf 4630683653) (lf 4630683653)) (node (lf 1026919682631049378) (lf 6862999535715749363752) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 125358017388738) (lf 909820591069544490) (lf 125358017388738) (lf 125358017388738)) (node (lf 57731139018789) (lf 8781587012478017601562) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 3288604689) (lf 963869285632622644) (lf 3288604689) (lf 3288604689)) (node (lf 96218878664867) (lf 8043699245025388494892) (lf 96218878664867) (lf 96218878664867)) (node (lf 44535388872717) (lf 7305676339897124077576) (lf 44535388872717) (lf 44535388872717)) (node (lf 130857656139978) (lf 7453277329477995986980) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 117659959279768) (lf 702645111196188696) (lf 117659959279768) (lf 117659959279768)) (node (lf 97318457409680) (lf 7822257256844736544822) (lf 97318457409680) (lf 97318457409680)) (node (lf 14698569875) (lf 7010456379322219577356) (lf 14698569875) (lf 14698569875)) (node (lf 3227907) (lf 8781505956480817807402) (lf 3227907) (lf 3227907))) (node (node (lf 6375596059) (lf 7527028272577902870556) (lf 6375596059) (lf 6375596059)) (node (lf 855786745484361882) (lf 119860458373196) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 122610245066955) (lf 7231844334202947633172) (lf 122610245066955) (lf 122610245066955)) (node (lf 3473723) (lf 8560289153779092930622) (lf 3473723) (lf 3473723)))) (node (node (node (lf 614411) (lf 3539325) (lf 614411) (lf 614411)) (node (lf 819750800968704162) (lf 8043699242826365239336) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 126458200121538) (lf 7674476113383164837896) (lf 126458200121538) (lf 126458200121538)) (node (lf 61029942616103) (lf 7453277327278972731424) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 5570256915) (lf 918836583665713163) (lf 5570256915) (lf 5570256915)) (node (lf 33538393350187) (lf 8412697176895033917484) (lf 33538393350187) (lf 33538393350187)) (node (lf 5436465223) (lf 7969849198544423469064) (lf 5436465223) (lf 5436465223)) (node (lf 131407076245678) (lf 8781623046772594769956) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 14563877001) (lf 94568200896536) (lf 14563877001) (lf 14563877001)) (node (lf 12550824099) (lf 8634031089679745056822) (lf 12550824099) (lf 12550824099)) (node (lf 118761551708356) (lf 7969714092754625363980) (lf 118761551708356) (lf 118761551708356)) (node (lf 3293455) (lf 7305766433879904206896) (lf 3293455) (lf 3293455))) (node (node (lf 6509830173) (lf 7896017197248293535772) (lf 6509830173) (lf 6509830173)) (node (lf 105015911309487) (lf 117661971955796) (lf 105015911309487) (lf 105015911309487)) (node (lf 6241820749) (lf 7969849205141493235732) (lf 6241820749) (lf 6241820749)) (node (lf 3457357) (lf 8781623064364780814404) (lf 3457357) (lf 3457357)))) (node (node (node (lf 7527046286980976582794) (lf 810733704162213916) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 26940786647049) (lf 8412697174696010661928) (lf 26940786647049) (lf 26940786647049)) (node (lf 7047159877) (lf 7969687068957837836296) (lf 7047159877) (lf 7047159877)) (node (lf 131407143526567) (lf 7674737335355692335136) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 46732801187861) (lf 1026938372113596502) (lf 46732801187861) (lf 46732801187861)) (node (lf 95119165653132) (lf 102266661453876) (lf 95119165653132) (lf 95119165653132)) (node (lf 14966972615) (lf 7674755336560062316552) (lf 14966972615) (lf 14966972615)) (node (lf 135255098540210) (lf 7305793449980110340134) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 120407194837147) (lf 8412634115505134338072) (lf 120407194837147) (lf 120407194837147)) (node (lf 4228309031) (lf 12214599734) (lf 4228309031) (lf 4228309031)) (node (lf 122609976631495) (lf 7453277316283856453644) (lf 122609976631495) (lf 122609976631495)) (node (lf 3522845) (lf 8191264192615101841456) (lf 3522845) (lf 3522845))) (node (node (lf 3422871587) (lf 102265050841116) (lf 3422871587) (lf 3422871587)) (node (lf 401441) (lf 8412697199984778100822) (lf 401441) (lf 401441)) (node (lf 1004422578034032798) (lf 7674566195271317061658) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3473755) (lf 7969930299621600002122) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 1597579) (lf 3457383) (lf 1597579) (lf 1597579)) (node (lf 99517145063587) (lf 1053928081825988636) (lf 99517145063587) (lf 99517145063587)) (node (lf 6778560579) (lf 1053968763756265568) (lf 6778560579) (lf 6778560579)) (node (lf 15504023779) (lf 7453376403172240179226) (lf 15504023779) (lf 15504023779))) (node (node (lf 1433759) (lf 810742500255236140) (lf 1433759) (lf 1433759)) (node (lf 1044928033423917192) (lf 7896026213243641315372) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 120410416439491) (lf 8191093033839028895752) (lf 120410416439491) (lf 120410416439491)) (node (lf 128108541542568) (lf 7969741127546529169444) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 954862087519273109) (lf 15435874315) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 12819226791) (lf 981883681256456244) (lf 12819226791) (lf 12819226791)) (node (lf 5704933443) (lf 7010429357724455305228) (lf 5704933443) (lf 5704933443)) (node (lf 1908953) (lf 8781650069469870669862) (lf 1908953) (lf 1908953))) (node (node (lf 86322065875085) (lf 1035911484024815640) (lf 86322065875085) (lf 86322065875085)) (node (lf 11584834534455804051498) (lf 8412670172889455689804) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 14564384921) (lf 8781623033578455236620) (lf 14564384921) (lf 14564384921)) (node (lf 3391789) (lf 7674755366246876266558) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1122313) (lf 3506547) (lf 1122313) (lf 1122313)) (node (lf 88859811084653856798556166) (lf 810740298346299432) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1630279) (lf 999910175803162698) (lf 1630279) (lf 1630279)) (node (lf 13134604255219358924836) (lf 6493992592248802672672) (lf 13134604255219358924836) (lf 13134604255219358924836))) (node (node (lf 10805715085) (lf 1026919680415924276) (lf 10805715085) (lf 10805715085)) (node (lf 129204227498147) (lf 7896161321232462676012) (lf 129204227498147) (lf 129204227498147)) (node (lf 12249052440094493409292) (lf 7010555456314998652936) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 1071985919098699946) (lf 7231979450987862016036) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 2214797333) (lf 6346436649659320827928) (lf 2214797333) (lf 2214797333)) (node (lf 3691421747) (lf 8486340043499488362550) (lf 3691421747) (lf 3691421747)) (node (lf 46734814781461) (lf 7674539165976971395084) (lf 46734814781461) (lf 46734814781461)) (node (lf 3227913) (lf 7674737340853250474026) (lf 3227913) (lf 3227913))) (node (node (lf 1319071) (lf 756690505747988508) (lf 1319071) (lf 1319071)) (node (lf 4094124061) (lf 13690994764) (lf 4094124061) (lf 4094124061)) (node (lf 122060489244874) (lf 7969714097152671875092) (lf 122060489244874) (lf 122060489244874)) (node (lf 3408193) (lf 8191246189211708604484) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1663115) (lf 3441023) (lf 1663115) (lf 1663115)) (node (lf 1035927981531652258) (lf 8043735271623384268840) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 5973270597) (lf 5903624711100845686792) (lf 5973270597) (lf 5973270597)) (node (lf 65428391780391) (lf 7231979448788838760480) (lf 65428391780391) (lf 65428391780391))) (node (node (lf 14161191059) (lf 1026922978950807610) (lf 14161191059) (lf 14161191059)) (node (lf 26941055082509) (lf 1035922479141093420) (lf 26941055082509) (lf 26941055082509)) (node (lf 6375989323) (lf 7305793433487435923464) (lf 6375989323) (lf 6375989323)) (node (lf 974947) (lf 7010555472807673069606) (lf 974947) (lf 974947))) (node (node (lf 119307817394313) (lf 810731502253277208) (lf 119307817394313) (lf 119307817394313)) (node (lf 3557187621) (lf 8412679167994082541622) (lf 3557187621) (lf 3557187621)) (node (lf 118761551593620) (lf 7453223273088327909388) (lf 118761551593620) (lf 118761551593620)) (node (lf 3227925) (lf 8560145030894435418160) (lf 3227925) (lf 3227925))) (node (node (lf 88521357631641) (lf 8486313007608072929308) (lf 88521357631641) (lf 88521357631641)) (node (lf 105015844192414) (lf 8634058127770183745620) (lf 105015844192414) (lf 105015844192414)) (node (lf 53332690034775) (lf 7969885233938512265236) (lf 53332690034775) (lf 53332690034775)) (node (lf 3375445) (lf 8560199086184591867974) (lf 3375445) (lf 3375445)))) (node (node (node (lf 385041) (lf 954848892238331932) (lf 385041) (lf 385041)) (node (lf 7046832169) (lf 1026913080728879144) (lf 7046832169) (lf 7046832169)) (node (lf 5973352457) (lf 6493974564656153624584) (lf 5973352457) (lf 5973352457)) (node (lf 131407143297191) (lf 7969903254934091546656) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 83418980840616371656237074) (lf 119853210615819) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 3288719399) (lf 918833286473154612) (lf 3288719399) (lf 3288719399)) (node (lf 1712209) (lf 8781559980984648679432) (lf 1712209) (lf 1712209)) (node (lf 2023543) (lf 7453376409769309945894) (lf 2023543) (lf 2023543))) (node (node (lf 120409073901723) (lf 954846690329395224) (lf 120409073901723) (lf 120409073901723)) (node (lf 12819292327) (lf 126456051843126) (lf 12819292327) (lf 12819292327)) (node (lf 14967038151) (lf 7674701295563557027852) (lf 14967038151) (lf 14967038151)) (node (lf 3244321) (lf 8781587024572645507120) (lf 3244321) (lf 3244321))) (node (node (lf 12013838499) (lf 8412634117704157593628) (lf 12013838499) (lf 12013838499)) (node (lf 5033730115) (lf 1035945568885276758) (lf 5033730115) (lf 5033730115)) (node (lf 1004422578034032798) (lf 7453232287984164061210) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3277151) (lf 8191327257303536304202) (lf 3277151) (lf 3277151)))))) (node (node (node (node (node (lf 155653) (lf 3440993) (lf 8781623070961850581072) (lf 155653)) (node (lf 12013887651) (lf 8412670146501176623132) (lf 12013887651) (lf 12013887651)) (node (lf 13624713411) (lf 126458199326806) (lf 13624713411) (lf 13624713411)) (node (lf 53332555800657) (lf 7674611231267590848538) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 385055) (lf 774711497837576203) (lf 385055) (lf 385055)) (node (lf 128104447402149) (lf 6862999537914772619308) (lf 128104447402149) (lf 128104447402149)) (node (lf 58829979623499) (lf 7969714090555602108424) (lf 58829979623499) (lf 58829979623499)) (node (lf 9076843046387410583718) (lf 8191291205416773091360) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 99516339626131) (lf 1053962168901124186) (lf 99516339626131) (lf 99516339626131)) (node (lf 7449468971) (lf 8043735278220454035508) (lf 7449468971) (lf 7449468971)) (node (lf 6510223377) (lf 8191327221019652587528) (lf 6510223377) (lf 6510223377)) (node (lf 7986798647) (lf 7674755353052736733222) (lf 7986798647) (lf 7986798647))) (node (node (lf 8043618172539877081226) (lf 8043744270026546003992) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 450585) (lf 954865382027067450) (lf 450585) (lf 450585)) (node (lf 53332287348821) (lf 7453376395475658784780) (lf 53332287348821) (lf 53332287348821)) (node (lf 3162407) (lf 7453367415764194721854) (lf 3162407) (lf 3162407)))) (node (node (node (lf 872488965) (lf 3539307) (lf 872488965) (lf 872488965)) (node (lf 99517413531813) (lf 126454307012636) (lf 99517413531813) (lf 99517413531813)) (node (lf 55531042086981) (lf 128658296356966) (lf 55531042086981) (lf 55531042086981)) (node (lf 15504007363) (lf 7674755346455666966554) (lf 15504007363) (lf 15504007363))) (node (node (lf 1140957193) (lf 94564442800139) (lf 1140957193) (lf 1140957193)) (node (lf 58827026571307) (lf 7527109346167288709164) (lf 58827026571307) (lf 58827026571307)) (node (lf 8634058124478226456714) (lf 7453232278088559411208) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 1630363545429098538) (lf 7453250307880231714852) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 14429708441) (lf 6346382606463792283672) (lf 14429708441) (lf 14429708441)) (node (lf 3288702993) (lf 1026919677798645812) (lf 3288702993) (lf 3288702993)) (node (lf 14698586323) (lf 7969660049559096819724) (lf 14698586323) (lf 14698586323)) (node (lf 7449862207) (lf 7231979454286396899370) (lf 7449862207) (lf 7449862207))) (node (node (lf 86321998758028) (lf 8634112137980363456536) (lf 86321998758028) (lf 86321998758028)) (node (lf 105015911276699) (lf 963882476886474828) (lf 105015911276699) (lf 105015911276699)) (node (lf 51133398212635) (lf 7453178241490100633620) (lf 51133398212635) (lf 51133398212635)) (node (lf 3211569) (lf 7969930293024530235454) (lf 3211569) (lf 3211569)))) (node (node (node (lf 10201727113) (lf 3219847) (lf 10201727113) (lf 10201727113)) (node (lf 127004935774371) (lf 7896026211044618059816) (lf 127004935774371) (lf 127004935774371)) (node (lf 98531217821735768159698950) (lf 5460866824533992112136) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 127558718603460) (lf 7453232291282698944544) (lf 127558718603460) (lf 127558718603460))) (node (node (lf 14026940553) (lf 963870381587218443) (lf 14026940553) (lf 14026940553)) (node (lf 6862972516324592599178) (lf 8634031084182186917932) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 114362968260804) (lf 7969786148149640167432) (lf 114362968260804) (lf 114362968260804)) (node (lf 13503516619794991923246) (lf 7453376408669798318116) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 5972959257) (lf 92369177608216) (lf 5972959257) (lf 5972959257)) (node (lf 12282405043) (lf 8412634131997808754742) (lf 12282405043) (lf 12282405043)) (node (lf 102762974726248130400632852) (lf 6272613637970259607564) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 3244301) (lf 8191264189316566958122) (lf 3244301) (lf 3244301))) (node (node (lf 14966579355) (lf 8486276978811053899804) (lf 14966579355) (lf 14966579355)) (node (lf 4094074909) (lf 126457528238156) (lf 4094074909) (lf 4094074909)) (node (lf 6510321755) (lf 7969741118750436147220) (lf 6510321755) (lf 6510321755)) (node (lf 3342663) (lf 8560199085085080240196) (lf 3342663) (lf 3342663)))) (node (node (node (lf 95118293082253) (lf 756688302966505483) (lf 95118293082253) (lf 95118293082253)) (node (lf 3288670247) (lf 116559507521576) (lf 3288670247) (lf 3288670247)) (node (lf 5436399625) (lf 8559955857719852957704) (lf 5436399625) (lf 5436399625)) (node (lf 128108608643239) (lf 8191210140623480274976) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 14161240211) (lf 112156629106699) (lf 14161240211) (lf 14161240211)) (node (lf 97318390292645) (lf 8634112148975479734316) (lf 97318390292645) (lf 97318390292645)) (node (lf 14027448523) (lf 8560172030501967134728) (lf 14027448523) (lf 14027448523)) (node (lf 13651122103079349665842) (lf 8781442903887011250214) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 32437673615379) (lf 8043600154838469885976) (lf 32437673615379) (lf 32437673615379)) (node (lf 99517816152213) (lf 8412697182392592056374) (lf 99517816152213) (lf 99517816152213)) (node (lf 119311441748167) (lf 8560036924712169029644) (lf 119311441748167) (lf 119311441748167)) (node (lf 3244315) (lf 7969876242132420296752) (lf 3244315) (lf 3244315))) (node (node (lf 88521290514576) (lf 7822239228152575868956) (lf 88521290514576) (lf 88521290514576)) (node (lf 4228358177) (lf 14227865684) (lf 4228358177) (lf 4228358177)) (node (lf 6510338079) (lf 8191327227616722354196) (lf 6510338079) (lf 6510338079)) (node (lf 3359063) (lf 8781587036667273412678) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 286731) (lf 3375461) (lf 8560289168072744091736) (lf 286731)) (node (lf 29140078370853) (lf 117658213859356) (lf 29140078370853) (lf 29140078370853)) (node (lf 14161600707) (lf 1053962166686449754) (lf 14161600707) (lf 14161600707)) (node (lf 12986944728738600452128) (lf 7969849208440028119066) (lf 12986944728738600452128) (lf 12986944728738600452128))) (node (node (lf 1187979) (lf 981877083783626763) (lf 1187979) (lf 1187979)) (node (lf 97318121808009) (lf 8043591158634331406380) (lf 97318121808009) (lf 97318121808009)) (node (lf 99740291233317385788735498) (lf 6272631650169745866760) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7047274597) (lf 8781623044573571514400) (lf 7047274597) (lf 7047274597))) (node (node (lf 117108525703317) (lf 125353654517856) (lf 117108525703317) (lf 117108525703317)) (node (lf 11879702699) (lf 8634031088580233429044) (lf 11879702699) (lf 11879702699)) (node (lf 114912791199888) (lf 8781695088973470040072) (lf 114912791199888) (lf 114912791199888)) (node (lf 2023607) (lf 8781559997477323096102) (lf 2023607) (lf 2023607))) (node (node (lf 15944730714125) (lf 8634040080386325397528) (lf 15944730714125) (lf 15944730714125)) (node (lf 335897) (lf 981886979791339578) (lf 335897) (lf 335897)) (node (lf 5973401625) (lf 7674755338759085572108) (lf 5973401625) (lf 5973401625)) (node (lf 3309863) (lf 8781532989073698357310) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1409392645) (lf 3309935) (lf 1409392645) (lf 1409392645)) (node (lf 810742502202319010) (lf 774711501327269928) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 125908377182403) (lf 999887086058979360) (lf 125908377182403) (lf 125908377182403)) (node (lf 8634112179769926238370) (lf 8781559990880253329434) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 2214731785) (lf 837768496066019380) (lf 2214731785) (lf 2214731785)) (node (lf 90068884532267570048622602) (lf 102266124582956) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 44535388921925) (lf 8560036922513145774088) (lf 44535388921925) (lf 44535388921925)) (node (lf 131407411962027) (lf 7010555471708161441828) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 100066162573458) (lf 7822122132363240767512) (lf 100066162573458) (lf 100066162573458)) (node (lf 797232803100295312) (lf 126455917625396) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14430134467) (lf 5903651734897633214476) (lf 14430134467) (lf 14430134467)) (node (lf 210014103650366) (lf 7969849217236121141290) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 4228128799) (lf 6641584557038233780252) (lf 4228128799) (lf 4228128799)) (node (lf 104466155454618) (lf 8412697194487219961932) (lf 104466155454618) (lf 104466155454618)) (node (lf 12765570287955625000986) (lf 6125039689778361270292) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3277113) (lf 8191327250706466537534) (lf 3277113) (lf 3277113)))) (node (node (node (lf 106507) (lf 3441021) (lf 106507) (lf 106507)) (node (lf 100617059360931) (lf 8633913988392851816488) (lf 100617059360931) (lf 100617059360931)) (node (lf 127008023109831) (lf 6493884492663606050824) (lf 127008023109831) (lf 127008023109831)) (node (lf 127558718357668) (lf 7453250305681208459296) (lf 127558718357668) (lf 127558718357668))) (node (node (lf 7674638256168252833928) (lf 12214255623) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 8633913991695749628042) (lf 8634040091381441675308) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 114362968211596) (lf 7305766411889671651336) (lf 114362968211596) (lf 114362968211596)) (node (lf 131407344877742) (lf 7969930278730879074340) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 14563877013) (lf 8043555118842196099096) (lf 14563877013) (lf 14563877013)) (node (lf 12550856883) (lf 954863183003811894) (lf 12550856883) (lf 12550856883)) (node (lf 119311307530437) (lf 7305631306099873546252) (lf 119311307530437) (lf 119311307530437)) (node (lf 3211535) (lf 8781587021274110623786) (lf 3211535) (lf 3211535))) (node (node (lf 1318945) (lf 6862999529118679597084) (lf 1318945) (lf 1318945)) (node (lf 4228309023) (lf 8412679184486756958292) (lf 4228309023) (lf 4228309023)) (node (lf 6510321749) (lf 8560081965106489327636) (lf 6510321749) (lf 6510321749)) (node (lf 3244363) (lf 8560226106682844512324) (lf 3244363) (lf 3244363)))) (node (node (node (lf 774704907479523466) (lf 83569326358539) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 7046766631) (lf 8486466136592473571368) (lf 7046766631) (lf 7046766631)) (node (lf 5973352517) (lf 7305604282303086018568) (lf 5973352517) (lf 5973352517)) (node (lf 135805324288199) (lf 7674728328156437577760) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 29139004497941) (lf 1026937269984591883) (lf 29139004497941) (lf 29139004497941)) (node (lf 792728653582860428) (lf 8412535051706494795828) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 13893198023) (lf 8191246156226359771144) (lf 13893198023) (lf 13893198023)) (node (lf 1859795) (lf 7969849215037097885734) (lf 1859795) (lf 1859795))) (node (node (lf 85232590957989897477251082) (lf 7822338305145354944536) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12148048020) (lf 1026920777310273590) (lf 12148048020) (lf 12148048020)) (node (lf 135804250415303) (lf 7453250294686092181516) (lf 135804250415303) (lf 135804250415303)) (node (lf 3375389) (lf 8781541988576371720240) (lf 3375389) (lf 3375389))) (node (node (lf 2617548835) (lf 7822257242551085383708) (lf 2617548835) (lf 2617548835)) (node (lf 499761) (lf 8634112170965712289876) (lf 499761) (lf 499761)) (node (lf 122610245099727) (lf 7231844337501482516506) (lf 122610245099727) (lf 122610245099727)) (node (lf 3359067) (lf 8560289158177139441734) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506533) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88253503491431971867082756) (lf 119857237147676) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8338874188302428700867) (lf 126458467762266) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 7181475939) (lf 7453367395972985421850) (lf 7181475939) (lf 7181475939))) (node (node (lf 1302667) (lf 1053934681110429736) (lf 1302667) (lf 1302667)) (node (lf 792726454291169416) (lf 98967589650476) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 120410282221763) (lf 7453223270889304653832) (lf 120410282221763) (lf 120410282221763)) (node (lf 128108608659625) (lf 7305658340891777351716) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 954848893111279762) (lf 1035953267949748324) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 11745452199) (lf 8486466143189543338036) (lf 11745452199) (lf 11745452199)) (node (lf 1728595) (lf 6124985642184786214924) (lf 1728595) (lf 1728595)) (node (lf 2023657) (lf 8191327237512327004198) (lf 2023657) (lf 2023657))) (node (node (lf 85837127663780156267462668) (lf 8486484142194890063896) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 33539064422427) (lf 128655343566906) (lf 33539064422427) (lf 33539064422427)) (node (lf 6510288921) (lf 8781559983183671934988) (lf 6510288921) (lf 6510288921)) (node (lf 3244331) (lf 8191246185913173721150) (lf 3244331) (lf 3244331)))) (node (node (node (lf 73735) (lf 3391859) (lf 73735) (lf 73735)) (node (lf 1026919682631073957) (lf 7822230227550390878248) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 125358554259650) (lf 909823889604427824) (lf 125358554259650) (lf 125358554259650)) (node (lf 13134604255219359170628) (lf 8191327230915257237530) (lf 13134604255219359170628) (lf 13134604255219359170628))) (node (node (lf 5436088337) (lf 981883680853491723) (lf 5436088337) (lf 5436088337)) (node (lf 102816082665643) (lf 918828888426643500) (lf 102816082665643) (lf 102816082665643)) (node (lf 12249052440094493458500) (lf 7453250292487068925960) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 130857656139946) (lf 7969786163542802956324) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 117659959279762) (lf 8486204919017992585240) (lf 117659959279762) (lf 117659959279762)) (node (lf 97318457376912) (lf 7896044233139708969014) (lf 97318457376912) (lf 97318457376912)) (node (lf 8043744303020015894674) (lf 7231817308207136849932) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3318163) (lf 7453367404769078444074) (lf 3318163) (lf 3318163))) (node (node (lf 6375858207) (lf 7822176177757792567324) (lf 6375858207) (lf 6375858207)) (node (lf 499771) (lf 1026932871938179148) (lf 499771) (lf 499771)) (node (lf 122610245066907) (lf 7305631310497920057364) (lf 122610245066907) (lf 122610245066907)) (node (lf 3506491) (lf 8781695118660283990078) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1155211) (lf 3359103) (lf 1155211) (lf 1155211)) (node (lf 1035923583082487970) (lf 918826689403387944) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 126458200178887) (lf 7969624018563054534664) (lf 126458200178887) (lf 126458200178887)) (node (lf 65427989127207) (lf 7969786161343779700768) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 1220755) (lf 981886979388424203) (lf 1220755) (lf 1220755)) (node (lf 26941055131661) (lf 8486484153190006341676) (lf 26941055131661) (lf 26941055131661)) (node (lf 6376005711) (lf 8191210127429340741640) (lf 6376005711) (lf 6376005711)) (node (lf 1076488969238724782) (lf 7305676356389798494246) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 88520954912905) (lf 6862999526919656341528) (lf 88520954912905) (lf 88520954912905)) (node (lf 12550824083) (lf 116560447045686) (lf 12550824083) (lf 12550824083)) (node (lf 118761551708308) (lf 8191075021639542636556) (lf 118761551708308) (lf 118761551708308)) (node (lf 3326223) (lf 7453340386469849055280) (lf 3326223) (lf 3326223))) (node (node (lf 53328528744465) (lf 8043591149838238384156) (lf 53328528744465) (lf 53328528744465)) (node (lf 105015911309471) (lf 981901273442500692) (lf 105015911309471) (lf 105015911309471)) (node (lf 6241820701) (lf 7453367392674450538516) (lf 6241820701) (lf 6241820701)) (node (lf 3490125) (lf 8560289157077627813956) (lf 3490125) (lf 3490125)))) (node (node (node (lf 918828892453707914) (lf 819740897712504843) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 2751766537) (lf 8486484150990983086120) (lf 2751766537) (lf 2751766537)) (node (lf 5973254153) (lf 8559982879317617229832) (lf 5973254153) (lf 5973254153)) (node (lf 127008828350631) (lf 7969885240535582031904) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 46732801122309) (lf 14362001415) (lf 46732801122309) (lf 46732801122309)) (node (lf 96768634421388) (lf 7822338320538517733428) (lf 96768634421388) (lf 96768634421388)) (node (lf 16040714439) (lf 7969903241739952013320) (lf 16040714439) (lf 16040714439)) (node (lf 958565) (lf 7453367402570055188518) (lf 958565) (lf 958565))) (node (node (lf 102814874558611) (lf 8486421091800106762264) (lf 102814874558611) (lf 102814874558611)) (node (lf 7986405415) (lf 8486529194683838267446) (lf 7986405415) (lf 7986405415)) (node (lf 14967038163) (lf 7969786150348663422988) (lf 14967038163) (lf 14967038163)) (node (lf 3490079) (lf 8560199074089963962416) (lf 3490079) (lf 3490079))) (node (node (lf 6644097059) (lf 7822338307344378200092) (lf 6644097059) (lf 6644097059)) (node (lf 1441185969645944864) (lf 8486484176279750525014) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 122610177982622) (lf 7969714100451206758426) (lf 122610177982622) (lf 122610177982622)) (node (lf 3490139) (lf 8191291228506517274698) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1335443) (lf 3359083) (lf 1335443) (lf 1335443)) (node (lf 125905424130211) (lf 10469769244) (lf 125905424130211) (lf 125905424130211)) (node (lf 46734412128323) (lf 15435874400) (lf 46734412128323) (lf 46734412128323)) (node (lf 15772459235) (lf 7674737332057157451802) (lf 15772459235) (lf 15772459235))) (node (node (lf 1695903) (lf 819749693805658123) (lf 1695903) (lf 1695903)) (node (lf 1044931881915957384) (lf 8043600165833586163756) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 129207314800843) (lf 6494001586253917896712) (lf 129207314800843) (lf 129207314800843)) (node (lf 1925227) (lf 8191102056431446442020) (lf 1925227) (lf 1925227))) (node (node (lf 10671562899) (lf 15436177510) (lf 10671562899) (lf 10671562899)) (node (lf 16040452263) (lf 8412697181293080428596) (lf 16040452263) (lf 16040452263)) (node (lf 5704933395) (lf 7231790286609372577804) (lf 5704933395) (lf 5704933395)) (node (lf 16510681304) (lf 7010555475006696325162) (lf 16510681304) (lf 16510681304))) (node (node (lf 88521223348365) (lf 1053925882802733080) (lf 88521223348365) (lf 88521223348365)) (node (lf 11584834534455804051482) (lf 8486457149184428113996) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 14564368537) (lf 6125012668180596998164) (lf 14564368537) (lf 14564368537)) (node (lf 3457325) (lf 7969903271426765963326) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1677860873) (lf 3539315) (lf 1677860873) (lf 1677860873)) (node (lf 88859811120685952419553286) (lf 8486313014205142695976) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 6912794691) (lf 972891876573773904) (lf 6912794691) (lf 6912794691)) (node (lf 128108474425541) (lf 7453223284083444187168) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 11879456909) (lf 12080021515) (lf 11879456909) (lf 11879456909)) (node (lf 129205167038635) (lf 8043735273822407524396) (lf 129205167038635) (lf 129205167038635)) (node (lf 114912724082885) (lf 7231916385199915925512) (lf 114912724082885) (lf 114912724082885)) (node (lf 1957999) (lf 7453340379872779288612) (lf 1957999) (lf 1957999))) (node (node (lf 1677893641) (lf 6715371531134182948888) (lf 1677893641) (lf 1677893641)) (node (lf 3959857203) (lf 8633913996089433210934) (lf 3959857203) (lf 3959857203)) (node (lf 51133264076821) (lf 7969687071156861091852) (lf 51133264076821) (lf 51133264076821)) (node (lf 3260681) (lf 7969885246033140170794) (lf 3260681) (lf 3260681))) (node (node (lf 12819112095) (lf 8633832917002489233436) (lf 12819112095) (lf 12819112095)) (node (lf 499765) (lf 8486529206778466173004) (lf 499765) (lf 499765)) (node (lf 122060489244826) (lf 8560009907512451268628) (lf 122060489244826) (lf 122060489244826)) (node (lf 3547567) (lf 8560181070686570725444) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1155085) (lf 3473791) (lf 1155085) (lf 1155085)) (node (lf 1384489) (lf 954855486422417448) (lf 1384489) (lf 1384489)) (node (lf 7047012421) (lf 6124985639985762959368) (lf 7047012421) (lf 7047012421)) (node (lf 61029808136231) (lf 7305766425083811184672) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1269907) (lf 1053944574500093963) (lf 1269907) (lf 1269907)) (node (lf 33538393350157) (lf 1053936877919010860) (lf 33538393350157) (lf 33538393350157)) (node (lf 7449731147) (lf 7453367386077380771848) (lf 7449731147) (lf 7449731147)) (node (lf 974931) (lf 7305703377987562766374) (lf 974931) (lf 974931))) (node (node (lf 972865490711117960) (lf 8412526029114077249560) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 3557187605) (lf 8486466144289054965814) (lf 3557187605) (lf 3557187605)) (node (lf 1761367) (lf 7969732107153134878732) (lf 1761367) (lf 1761367)) (node (lf 3277077) (lf 8781505959779352690736) (lf 3277077) (lf 3277077))) (node (node (lf 88521223381137) (lf 8633886960198017777692) (lf 88521223381137) (lf 88521223381137)) (node (lf 105015844126878) (lf 119860995244116) (lf 105015844126878) (lf 105015844126878)) (node (lf 53332690034767) (lf 7674755343157132083220) (lf 53332690034767) (lf 53332690034767)) (node (lf 3391829) (lf 8781560015069509140550) (lf 3391829) (lf 3391829)))) (node (node (node (lf 647185) (lf 981870486713761803) (lf 647185) (lf 647185)) (node (lf 57727649128457) (lf 11275075624) (lf 57727649128457) (lf 57727649128457)) (node (lf 7047094281) (lf 7231844327605877866504) (lf 7047094281) (lf 7047094281)) (node (lf 135805189808295) (lf 8191264183819008819232) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 83418980840616371656237060) (lf 119856096346202) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 4228259887) (lf 8412634130898297126964) (lf 4228259887) (lf 4228259887)) (node (lf 5436465229) (lf 7969930263337716285448) (lf 5436465229) (lf 5436465229)) (node (lf 974951) (lf 7674737338654227218470) (lf 974951) (lf 974951))) (node (node (lf 120409073868947) (lf 8412670144302153367576) (lf 120409073868947) (lf 120409073868947)) (node (lf 16577454263) (lf 128655075131446) (lf 16577454263) (lf 16577454263)) (node (lf 16577716439) (lf 7969849200743446724620) (lf 16577716439) (lf 16577716439)) (node (lf 3277089) (lf 8191327243009885143088) (lf 3277089) (lf 3277089))) (node (node (lf 15235063971) (lf 112160655638556) (lf 15235063971) (lf 15235063971)) (node (lf 5033746499) (lf 1053959967663194198) (lf 5033746499) (lf 5033746499)) (node (lf 53332690051161) (lf 7674593216869081333786) (lf 53332690051161) (lf 53332690051161)) (node (lf 3318163) (lf 8781623067663315697738) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 286725) (lf 3490145) (lf 8560289163674697580624) (lf 286725)) (node (lf 15235113123) (lf 116558702215196) (lf 15235113123) (lf 15235113123)) (node (lf 14161584323) (lf 128657222615126) (lf 14161584323) (lf 14161584323)) (node (lf 53332287299617) (lf 7453277323980437848090) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 647199) (lf 774711504212951080) (lf 647199) (lf 647199)) (node (lf 97318121824393) (lf 7527082324569524437036) (lf 97318121824393) (lf 97318121824393)) (node (lf 58829979607107) (lf 8191075019440519381000) (lf 58829979607107) (lf 58829979607107)) (node (lf 9076870068535266164902) (lf 8560226086891635212320) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 117108525670547) (lf 14630469643) (lf 117108525670547) (lf 117108525670547)) (node (lf 4228243495) (lf 954862083492184116) (lf 4228243495) (lf 4228243495)) (node (lf 12396644407632502292496) (lf 8560262102494514708488) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 7986667575) (lf 7969903258232626429990) (lf 7986667575) (lf 7986667575))) (node (node (lf 1286173) (lf 963853889584152600) (lf 1286173) (lf 1286173)) (node (lf 3691323417) (lf 8412670162993851039802) (lf 3691323417) (lf 3691323417)) (node (lf 5973401685) (lf 7674737324360576057356) (lf 5973401685) (lf 5973401685)) (node (lf 3211559) (lf 7674728344649111994430) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1409359877) (lf 3162479) (lf 1409359877) (lf 1409359877)) (node (lf 125905692598437) (lf 128653330300956) (lf 125905692598437) (lf 125905692598437)) (node (lf 55531042021381) (lf 909801899371872264) (lf 55531042021381) (lf 55531042021381)) (node (lf 15504007331) (lf 7969903251635556663322) (lf 15504007331) (lf 15504007331))) (node (node (lf 2214731789) (lf 11543863340) (lf 2214731789) (lf 2214731789)) (node (lf 58826892337187) (lf 7822257251347178405932) (lf 58826892337187) (lf 58826892337187)) (node (lf 8634058123378647646346) (lf 7674593206973476683784) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1630361895557480490) (lf 7674611236765148987428) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 14429905049) (lf 6641530511643681980440) (lf 14429905049) (lf 14429905049)) (node (lf 11215841098488869093392) (lf 1035926877187604532) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14295916739) (lf 8191020978444014092300) (lf 14295916739) (lf 14295916739)) (node (lf 210014640652382) (lf 7305766430581369323562) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 87971467526284) (lf 126454038577176) (lf 87971467526284) (lf 87971467526284)) (node (lf 105015911211163) (lf 8412679180088710447180) (lf 105015911211163) (lf 105015911211163)) (node (lf 52232909905947) (lf 7674539170375017906196) (lf 52232909905947) (lf 52232909905947)) (node (lf 3375413) (lf 8191291221909447508030) (lf 3375413) (lf 3375413)))) (node (node (node (lf 11275468937) (lf 3375485) (lf 11275468937) (lf 11275468937)) (node (lf 100617059377319) (lf 100066832859176) (lf 100617059377319) (lf 100617059377319)) (node (lf 118211393151171) (lf 5682227753418909384712) (lf 118211393151171) (lf 118211393151171)) (node (lf 127558718603428) (lf 7969741125347505913888) (lf 127558718603428) (lf 127558718603428))) (node (node (lf 11879587985) (lf 981884780365135883) (lf 11879587985) (lf 11879587985)) (node (lf 8633859947400709554314) (lf 116559775957036) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 936861435992506508) (lf 8191147077034557440008) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 131407411994831) (lf 7969885242734605287460) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 5972893705) (lf 6715389545532692463640) (lf 5972893705) (lf 5972893705)) (node (lf 12550840499) (lf 8486421108292781178934) (lf 12550840499) (lf 12550840499)) (node (lf 102762974708232082422267924) (lf 6493974566855176880140) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 3260685) (lf 8560199070791429079082) (lf 3260685) (lf 3260685))) (node (node (lf 1564831) (lf 8633850931400998748188) (lf 1564831) (lf 1564831)) (node (lf 1564735) (lf 128656551526476) (lf 1564735) (lf 1564735)) (node (lf 6241869909) (lf 8560036929110215540756) (lf 6241869909) (lf 6241869909)) (node (lf 3408201) (lf 8781560013969997512772) (lf 3408201) (lf 3408201)))) (node (node (node (lf 112710479126669) (lf 810731505138958360) (lf 112710479126669) (lf 112710479126669)) (node (lf 26940786663433) (lf 8043744278822639026216) (lf 26940786663433) (lf 26940786663433)) (node (lf 7047159879) (lf 5903651732698609958920) (lf 7047159879) (lf 7047159879)) (node (lf 135805726957799) (lf 8781505950983259668512) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 1220629) (lf 13690830859) (lf 1220629) (lf 1220629)) (node (lf 97318390292621) (lf 126455380754476) (lf 97318390292621) (lf 97318390292621)) (node (lf 14027448519) (lf 7453376393276635529224) (lf 14027448519) (lf 14027448519)) (node (lf 2023651) (lf 7231979452087373643814) (lf 2023651) (lf 2023651))) (node (node (lf 50031738740763) (lf 8633895965198249279512) (lf 50031738740763) (lf 50031738740763)) (node (lf 12148162724) (lf 8486484158687564480566) (lf 12148162724) (lf 12148162724)) (node (lf 14564384979) (lf 8781397853597086302220) (lf 14564384979) (lf 14564384979)) (node (lf 3277083) (lf 7453376415266868084784) (lf 3277083) (lf 3277083))) (node (node (lf 88521290481808) (lf 8043600157037493141532) (lf 88521290481808) (lf 88521290481808)) (node (lf 516145) (lf 8486529211176512684116) (lf 516145) (lf 516145)) (node (lf 6376087639) (lf 6125039693076896153626) (lf 6376087639) (lf 6376087639)) (node (lf 3408215) (lf 8191327255104513048646) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 548875) (lf 3391845) (lf 8781650096957661364312) (lf 548875)) (node (lf 55528357437477) (lf 981870487116922908) (lf 55528357437477) (lf 55528357437477)) (node (lf 15235342531) (lf 14630518874) (lf 15235342531) (lf 15235342531)) (node (lf 12986944727638820388896) (lf 8191210137324945391642) (lf 12986944727638820388896) (lf 12986944727638820388896))) (node (node (lf 1302673) (lf 92365419511819) (lf 1302673) (lf 1302673)) (node (lf 128104984289445) (lf 810742497369554988) (lf 128104984289445) (lf 128104984289445)) (node (lf 113813212455107) (lf 6493992579054663139336) (lf 113813212455107) (lf 113813212455107)) (node (lf 7047274537) (lf 8560289137286418513952) (lf 7047274537) (lf 7047274537))) (node (node (lf 117110136316053) (lf 128652189450336) (lf 117110136316053) (lf 117110136316053)) (node (lf 11879702695) (lf 116560312827956) (lf 11879702695) (lf 11879702695)) (node (lf 114912791199888) (lf 5682263784414951669772) (lf 114912791199888) (lf 114912791199888)) (node (lf 16577781975) (lf 7969930279830390702118) (lf 16577781975) (lf 16577781975))) (node (node (lf 18143888187405) (lf 117657945423896) (lf 18143888187405) (lf 18143888187405)) (node (lf 1405152774043533336) (lf 12483035194) (lf 1405152774043533336) (lf 1405152774043533336)) (node (lf 6510288981) (lf 7969903243938975268876) (lf 6510288981) (lf 6510288981)) (node (lf 3326247) (lf 7453376422963449479230) (lf 3326247) (lf 3326247)))) (node (node (node (lf 2483134469) (lf 3342703) (lf 2483134469) (lf 2483134469)) (node (lf 1026915284316102818) (lf 8633850937998068514856) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 125908377247941) (lf 1071944680097038368) (lf 125908377247941) (lf 125908377247941)) (node (lf 1876069) (lf 7969930273233320935450) (lf 1876069) (lf 1876069))) (node (node (lf 3288473609) (lf 918833285130780683) (lf 3288473609) (lf 3288473609)) (node (lf 90068884532266470469812234) (lf 7822338316140471222316) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 44535388921869) (lf 8781397851398063046664) (lf 44535388921869) (lf 44535388921869)) (node (lf 131407411765419) (lf 7231916400593078714404) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 117658348617874) (lf 7895909108658213191704) (lf 117658348617874) (lf 117658348617874)) (node (lf 97318457409704) (lf 128654940913716) (lf 97318457409704) (lf 97318457409704)) (node (lf 14430134419) (lf 6125012663782550487052) (lf 14430134419) (lf 14430134419)) (node (lf 3162371) (lf 8191210146121038413866) (lf 3162371) (lf 3162371))) (node (node (lf 6375612447) (lf 6715371533333206204444) (lf 6375612447) (lf 6375612447)) (node (lf 104466155389082) (lf 8486484170782192386124) (lf 104466155389082) (lf 104466155389082)) (node (lf 12765570287955624935450) (lf 6493974571253223391252) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3359035) (lf 8560262132181328658494) (lf 3359035) (lf 3359035)))) (node (node (node (lf 221195) (lf 3473789) (lf 221195) (lf 221195)) (node (lf 127005875298467) (lf 102265856147496) (lf 127005875298467) (lf 127005875298467)) (node (lf 117661570228418) (lf 7305541231908302716936) (lf 117661570228418) (lf 117661570228418)) (node (lf 1892455) (lf 7231916398394055458848) (lf 1892455) (lf 1892455))) (node (node (lf 1204243) (lf 12214255627) (lf 1204243) (lf 1204243)) (node (lf 1417261) (lf 117659287601196) (lf 1417261) (lf 1417261)) (node (lf 1695823) (lf 7453340364479616499720) (lf 1695823) (lf 1695823)) (node (lf 1076488969238724782) (lf 8191291207615796346916) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 10805780617) (lf 774702705234247704) (lf 10805780617) (lf 10805780617)) (node (lf 12282388643) (lf 8412670160794827784246) (lf 12282388643) (lf 12282388643)) (node (lf 117112149942421) (lf 7453205258689818394636) (lf 117112149942421) (lf 117112149942421)) (node (lf 3244303) (lf 8191327239711350259754) (lf 3244303) (lf 3244303))) (node (node (lf 18143888220177) (lf 7527082315773431414812) (lf 18143888220177) (lf 18143888220177)) (node (lf 516151) (lf 8486466160781729382484) (lf 516151) (lf 516151)) (node (lf 6510321741) (lf 7231979442191768993812) (lf 6510321741) (lf 6510321741)) (node (lf 3293515) (lf 8191327254005001420868) (lf 3293515) (lf 3293515)))) (node (node (node (lf 918820095555379338) (lf 1026904287253135384) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 57727112241161) (lf 117659019165736) (lf 57727112241161) (lf 57727112241161)) (node (lf 7047094341) (lf 7453178234893030866952) (lf 7047094341) (lf 7047094341)) (node (lf 128108608413863) (lf 8560172043696106668064) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 46731190542357) (lf 14227767307) (lf 46731190542357) (lf 46731190542357)) (node (lf 96768634470564) (lf 100067638165556) (lf 96768634470564) (lf 96768634470564)) (node (lf 14966972619) (lf 8560181037701221892104) (lf 14966972619) (lf 14966972619)) (node (lf 1859763) (lf 8560145025396877279270) (lf 1859763) (lf 1859763))) (node (node (lf 85232590957989897410068490) (lf 7896125281440327368728) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1499191) (lf 1035927976699232310) (lf 1499191) (lf 1499191)) (node (lf 14564384967) (lf 7969759128750899150860) (lf 14564384967) (lf 14564384967)) (node (lf 3473693) (lf 7674755358550294872112) (lf 3473693) (lf 3473693))) (node (node (lf 2885984291) (lf 7896044218846057807900) (lf 2885984291) (lf 2885984291)) (node (lf 499745) (lf 126458065109076) (lf 499745) (lf 499745)) (node (lf 122610245099679) (lf 7305631313796454940698) (lf 122610245099679) (lf 122610245099679)) (node (lf 3391835) (lf 8781650087062056714310) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1204363) (lf 3539301) (lf 1204363) (lf 1204363)) (node (lf 88255274414891845003001860) (lf 1026906483659112476) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1613893) (lf 128657491050586) (lf 1613893) (lf 1613893)) (node (lf 7181492323) (lf 7674728324857902694426) (lf 7181492323) (lf 7181492323))) (node (node (lf 1433739) (lf 11275427880) (lf 1433739) (lf 1433739)) (node (lf 1044931881915957412) (lf 6863008545114027376684) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 129206375243971) (lf 7674584199774221926408) (lf 129206375243971) (lf 129206375243971)) (node (lf 15638257833) (lf 7453232293481722200100) (lf 15638257833) (lf 15638257833))) (node (node (lf 954862087250813074) (lf 15301640203) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 12819226795) (lf 8634040095779488186420) (lf 12819226795) (lf 12819226795)) (node (lf 5839167571) (lf 6272559594774731063308) (lf 5839167571) (lf 5839167571)) (node (lf 2023641) (lf 8560262118987189125158) (lf 2023641) (lf 2023641))) (node (node (lf 88521223397525) (lf 8634058094784834912280) (lf 88521223397525) (lf 88521223397525)) (node (lf 34638576050203) (lf 8043735291414593568844) (lf 34638576050203) (lf 34638576050203)) (node (lf 14564384981) (lf 7969930265536739541004) (lf 14564384981) (lf 14564384981)) (node (lf 3260715) (lf 8560181067388035842110) (lf 3260715) (lf 3260715)))) (node (node (node (lf 319495) (lf 3424627) (lf 319495) (lf 319495)) (node (lf 56628540137507) (lf 7896017203845363302440) (lf 56628540137507) (lf 56628540137507)) (node (lf 1026937276964839618) (lf 909831586185822270) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 13134604255219359170596) (lf 8781650062872800903194) (lf 13134604255219359170596) (lf 13134604255219359170596))) (node (node (lf 5436219409) (lf 981883684142137396) (lf 5436219409) (lf 5436219409)) (node (lf 129204361732267) (lf 8412634126500250615852) (lf 129204361732267) (lf 129204361732267)) (node (lf 12249052440094493458444) (lf 8191120055436793167880) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 130857655943338) (lf 8191147092427720228900) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 1253401) (lf 8633778871607937433624) (lf 1253401) (lf 1253401)) (node (lf 97318323159184) (lf 837769592691966006) (lf 97318323159184) (lf 97318323159184)) (node (lf 1744981) (lf 7305604284502109274124) (lf 1744981) (lf 1744981)) (node (lf 3178761) (lf 8560172049193664806954) (lf 3178761) (lf 3178761))) (node (node (lf 10551960982613844549658) (lf 7895963154052764991516) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 4094124085) (lf 1035940071327137868) (lf 4094124085) (lf 4094124085)) (node (lf 122610245001371) (lf 7453205263087864905748) (lf 122610245001371) (lf 122610245001371)) (node (lf 3522875) (lf 7674737355146901635140) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1269899) (lf 3383707) (lf 1269899) (lf 1269899)) (node (lf 1035927981128999074) (lf 112161460944936) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 1035945575865442498) (lf 8559919828922833928200) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 57731273252903) (lf 8191147090228696973344) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 10403094675) (lf 981886982677020730) (lf 10403094675) (lf 10403094675)) (node (lf 24741897609229) (lf 119858310889516) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449747535) (lf 8560145008904202862600) (lf 7449747535) (lf 7449747535)) (node (lf 958563) (lf 7453250308979743342630) (lf 958563) (lf 958563))) (node (node (lf 119307817394325) (lf 7896017195049270280216) (lf 119307817394325) (lf 119307817394325)) (node (lf 6863008549520194945170) (lf 8043744286519220420662) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 972894631594852500) (lf 8781370831999322030092) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3178773) (lf 7969849220534656024624) (lf 3178773) (lf 3178773))) (node (node (lf 6509830169) (lf 810733701276532764) (lf 6509830169) (lf 6509830169)) (node (lf 860289795624386718) (lf 8412697198885266473044) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 6241755165) (lf 7674728321559367811092) (lf 6241755165) (lf 6241755165)) (node (lf 3178833) (lf 8781695121958818873412) (lf 3178833) (lf 3178833)))) (node (node (node (lf 139275) (lf 837755301926486044) (lf 139275) (lf 139275)) (node (lf 7046766629) (lf 8634058103580927934504) (lf 7046766629) (lf 7046766629)) (node (lf 7046995977) (lf 6051252706886319079432) (lf 7046995977) (lf 7046995977)) (node (lf 135805726941383) (lf 8560181050895361425440) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 83417800140907063963435012) (lf 14362001419) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1433647) (lf 7896125296833490157620) (lf 1433647) (lf 1433647)) (node (lf 16040845519) (lf 8191264170624869285896) (lf 16040845519) (lf 16040845519)) (node (lf 958549) (lf 7674728331454972461094) (lf 958549) (lf 958549))) (node (node (lf 120407060603027) (lf 112160387203096) (lf 120407060603027) (lf 120407060603027)) (node (lf 12819292339) (lf 8634103147273783115830) (lf 12819292339) (lf 12819292339)) (node (lf 14430134471) (lf 8560081960708442816524) (lf 14430134471) (lf 14430134471)) (node (lf 3178785) (lf 8781560002974881234992) (lf 3178785) (lf 3178785))) (node (node (lf 11208532131) (lf 8043699236229295472668) (lf 11208532131) (lf 11208532131)) (node (lf 1597507) (lf 119861129461846) (lf 1597507) (lf 1597507)) (node (lf 122610177917086) (lf 7453223280784909303834) (lf 122610177917086) (lf 122610177917086)) (node (lf 3539291) (lf 8560226109981379395658) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1597587) (lf 3391851) (lf 1597587) (lf 1597587)) (node (lf 99517413499043) (lf 8486529180390187106332) (lf 99517413499043) (lf 99517413499043)) (node (lf 5704884293) (lf 15704342624) (lf 5704884293) (lf 5704884293)) (node (lf 15369789635) (lf 7969885237237047148570) (lf 15369789635) (lf 15369789635))) (node (node (lf 1695919) (lf 837764098019508268) (lf 1695919) (lf 1695919)) (node (lf 1044931881915941000) (lf 819749696624312364) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 129207314768067) (lf 7010510420318724866056) (lf 129207314768067) (lf 129207314768067)) (node (lf 61030076801099) (lf 8560036937906308562980) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 12282175635) (lf 15704342539) (lf 12282175635) (lf 12282175635)) (node (lf 16040583343) (lf 8486484157588052852788) (lf 16040583343) (lf 16040583343)) (node (lf 6107619411) (lf 7305577262904345001996) (lf 6107619411) (lf 6107619411)) (node (lf 761917) (lf 7305703380186586021930) (lf 761917) (lf 761917))) (node (node (lf 720662262378037388) (lf 10201333784) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 11584834534455803985946) (lf 8634031101774372962380) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 119311374647448) (lf 7010456383720266088468) (lf 119311374647448) (lf 119311374647448)) (node (lf 3506477) (lf 8191264200311683235902) (lf 3506477) (lf 3506477)))) (node (node (node (lf 79790579942186610048679940) (lf 3252619) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 88859811120685952352403462) (lf 98967321215016) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 6912860231) (lf 1071971068376105040) (lf 6912860231) (lf 6912860231)) (node (lf 128108474425509) (lf 7969732118148251156512) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 14026940557) (lf 12080734260) (lf 14026940557) (lf 14026940557)) (node (lf 102816082649251) (lf 954857685445673004) (lf 102816082649251) (lf 102816082649251)) (node (lf 114912724082829) (lf 7305703361494888349704) (lf 114912724082829) (lf 114912724082829)) (node (lf 7449960551) (lf 7969849213937586257956) (lf 7449960551) (lf 7449960551))) (node (node (lf 48929945329673) (lf 7895963151853741735960) (lf 48929945329673) (lf 48929945329673)) (node (lf 3557187619) (lf 102266795671606) (lf 3557187619) (lf 3557187619)) (node (lf 48933972254741) (lf 8191048000041778364428) (lf 48933972254741) (lf 48933972254741)) (node (lf 3293449) (lf 8781541985277836836906) (lf 3293449) (lf 3293449))) (node (node (lf 14966595743) (lf 92369446043676) (lf 14966595743) (lf 14966595743)) (node (lf 499757) (lf 8634103159368411021388) (lf 499757) (lf 499757)) (node (lf 122060489179290) (lf 7453223277486374420500) (lf 122060489179290) (lf 122060489179290)) (node (lf 3457347) (lf 8781541999571487998020) (lf 3457347) (lf 3457347)))) (node (node (node (lf 80999653353768227677749252) (lf 3506559) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 26940786663461) (lf 8412670153098246389800) (lf 26940786663461) (lf 26940786663461)) (node (lf 4765294601) (lf 6493920521460625080328) (lf 4765294601) (lf 4765294601)) (node (lf 108203214782563847118798918) (lf 7453340377673756033056) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1466515) (lf 12482723851) (lf 1466515) (lf 1466515)) (node (lf 11068316686594672508964) (lf 11543511084) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 6375989319) (lf 7674728314962298044424) (lf 6375989319) (lf 6375989319)) (node (lf 811091) (lf 7453277330577507614758) (lf 811091) (lf 811091))) (node (node (lf 1269787) (lf 8633886957998994522136) (lf 1269787) (lf 1269787)) (node (lf 4094074917) (lf 8634040096878999814198) (lf 4094074917) (lf 4094074917)) (node (lf 52232775721031) (lf 6494001588452941152268) (lf 52232775721031) (lf 52232775721031)) (node (lf 3293461) (lf 7305793455477668479024) (lf 3293461) (lf 3293461))) (node (node (lf 725166411895472272) (lf 98966515908636) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 105015575691422) (lf 1026937269984690260) (lf 105015575691422) (lf 105015575691422)) (node (lf 6510338139) (lf 7969903248337021779988) (lf 6510338139) (lf 6510338139)) (node (lf 3424597) (lf 7969930297422576746566) (lf 3424597) (lf 3424597)))) (node (node (node (lf 253963) (lf 85768349646859) (lf 253963) (lf 253963)) (node (lf 7046766601) (lf 125355600674856) (lf 7046766601) (lf 7046766601)) (node (lf 7047159817) (lf 7305631303900850290696) (lf 7047159817) (lf 7047159817)) (node (lf 9076870068535266394310) (lf 8560199065293870940192) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 86321931657363) (lf 1026940568519524363) (lf 86321931657363) (lf 86321931657363)) (node (lf 7449485359) (lf 8486421107193269551156) (lf 7449485359) (lf 7449485359)) (node (lf 53331750412365) (lf 8191291192222633558024) (lf 53331750412365) (lf 53331750412365)) (node (lf 974935) (lf 7969885243834116915238) (lf 974935) (lf 974935))) (node (node (lf 6862900449933387776138) (lf 8486457120597125791768) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1107989974220161190) (lf 7822338323837052616762) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 16577650887) (lf 8191210129628363997196) (lf 16577650887) (lf 16577650887)) (node (lf 3195173) (lf 8560262124484747264048) (lf 3195173) (lf 3195173))) (node (node (lf 11476983971) (lf 7896161312436369653788) (lf 11476983971) (lf 11476983971)) (node (lf 6644359235) (lf 14362083414) (lf 6644359235) (lf 6644359235)) (node (lf 53332690018385) (lf 8781397861293667696666) (lf 53332690018385) (lf 53332690018385)) (node (lf 3342687) (lf 8781650089261079969866) (lf 3342687) (lf 3342687)))))) (node (node (node (node (node (lf 548869) (lf 3514795) (lf 8781650092559614853200) (lf 548869)) (node (lf 8338730055520019054755) (lf 8043744272225569259548) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15235326147) (lf 1026940568519573594) (lf 15235326147) (lf 15235326147)) (node (lf 12986944728738600517712) (lf 7453340374375221149722) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 647215) (lf 810740301231980584) (lf 647215) (lf 647215)) (node (lf 128104984289447) (lf 7822230229749414133804) (lf 128104984289447) (lf 128104984289447)) (node (lf 99740291179273090748661770) (lf 8560009900915381501960) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 9076870067985174806694) (lf 8191327234213792120864) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 117110136283283) (lf 14630871130) (lf 117110136283283) (lf 117110136283283)) (node (lf 7449468967) (lf 8412670159695316156468) (lf 7449468967) (lf 7449468967)) (node (lf 14027440332) (lf 8781623031379431981064) (lf 14027440332) (lf 14027440332)) (node (lf 2023655) (lf 8191264187117543702566) (lf 2023655) (lf 2023655))) (node (node (lf 18143888236565) (lf 8412679151501408124952) (lf 18143888236565) (lf 18143888236565)) (node (lf 434217) (lf 116560715481146) (lf 434217) (lf 434217)) (node (lf 6510288983) (lf 7969885229540465754124) (lf 6510288983) (lf 6510288983)) (node (lf 3227943) (lf 7969876249829001691198) (lf 3227943) (lf 3227943)))) (node (node (node (lf 2483101701) (lf 3244399) (lf 2483101701) (lf 2483101701)) (node (lf 125906229469349) (lf 6641602578033813061672) (lf 125906229469349) (lf 125906229469349)) (node (lf 117111747289283) (lf 909804098395127820) (lf 117111747289283) (lf 117111747289283)) (node (lf 15772442819) (lf 8191264180520473935898) (lf 15772442819) (lf 15772442819))) (node (node (lf 3288473613) (lf 819754091852234763) (lf 3288473613) (lf 3288473613)) (node (lf 58827831877675) (lf 8412553061706957799468) (lf 58827831877675) (lf 58827831877675)) (node (lf 8634058124478159274122) (lf 7969741112153366380552) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13355938164155175485482) (lf 7969759141945038684196) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 14429905043) (lf 6715317487938654404632) (lf 14429905043) (lf 14429905043)) (node (lf 97318524526761) (lf 12080382004) (lf 97318524526761) (lf 97318524526761)) (node (lf 14295916691) (lf 8559955859918876213260) (lf 14295916691) (lf 14295916691)) (node (lf 210014640652350) (lf 7453340383171314171946) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 1302559) (lf 128653061865496) (lf 1302559) (lf 1302559)) (node (lf 102816351084699) (lf 117661435084876) (lf 102816351084699) (lf 102816351084699)) (node (lf 52232909840411) (lf 7969687075554907602964) (lf 52232909840411) (lf 52232909840411)) (node (lf 3424565) (lf 8560226103384309628990) (lf 3424565) (lf 3424565)))) (node (node (node (lf 11275534473) (lf 3391869) (lf 11275534473) (lf 11275534473)) (node (lf 127005338443943) (lf 7822257249148155150376) (lf 127005338443943) (lf 127005338443943)) (node (lf 127007486173379) (lf 5903588682303826657288) (lf 127007486173379) (lf 127007486173379)) (node (lf 1044961022799544484) (lf 8560036935707285307424) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 14027071633) (lf 100062001020939) (lf 14027071633) (lf 14027071633)) (node (lf 8633913991695816810634) (lf 8043744281021662281772) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 114362968260748) (lf 8560081958509419560968) (lf 114362968260748) (lf 114362968260748)) (node (lf 131407411994799) (lf 8191246171619522560036) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 10805780629) (lf 6862963498122637312024) (lf 10805780629) (lf 10805780629)) (node (lf 12148170915) (lf 112162400469046) (lf 12148170915) (lf 12148170915)) (node (lf 102762974726246480931749908) (lf 7010483400919983849484) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 3293453) (lf 8781559999676346351658) (lf 3293453) (lf 3293453))) (node (node (lf 1826975) (lf 94568469331996) (lf 1826975) (lf 1826975)) (node (lf 4228341815) (lf 8043744303011894837332) (lf 4228341815) (lf 4228341815)) (node (lf 6241869901) (lf 7453250299084138692628) (lf 6241869901) (lf 6241869901)) (node (lf 3162443) (lf 7969930296323065118788) (lf 3162443) (lf 3162443)))) (node (node (node (lf 112711552868493) (lf 819738698689216523) (lf 112711552868493) (lf 112711552868493)) (node (lf 57727649128487) (lf 963862685677174824) (lf 57727649128487) (lf 57727649128487)) (node (lf 5973270537) (lf 7010456377123196321800) (lf 5973270537) (lf 5973270537)) (node (lf 131407277777095) (lf 7305793446681575456800) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 15944596496403) (lf 13691347020) (lf 15944596496403) (lf 15944596496403)) (node (lf 95119232770189) (lf 128654404042796) (lf 95119232770189) (lf 95119232770189)) (node (lf 14966989007) (lf 7674737322161552801800) (lf 14966989007) (lf 14966989007)) (node (lf 2023635) (lf 7305766428382346068006) (lf 2023635) (lf 2023635))) (node (node (lf 85231410240267290920763402) (lf 100065759117336) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12148162708) (lf 8634058111277509328950) (lf 12148162708) (lf 12148162708)) (node (lf 122610110881991) (lf 7010528436916257636364) (lf 122610110881991) (lf 122610110881991)) (node (lf 3293467) (lf 7674737344151785357360) (lf 3293467) (lf 3293467))) (node (node (lf 88521156264080) (lf 819740900531290140) (lf 88521156264080) (lf 88521156264080)) (node (lf 516129) (lf 8634103163766457532500) (lf 516129) (lf 516129)) (node (lf 6376087631) (lf 6493974574551758274586) (lf 6376087631) (lf 6376087631)) (node (lf 3424599) (lf 8560262136579375169606) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 286739) (lf 3424613) (lf 8781695136252470034526) (lf 286739)) (node (lf 55528894308389) (lf 8412697168098940895260) (lf 55528894308389) (lf 55528894308389)) (node (lf 14161633475) (lf 8486529214475047567450) (lf 14161633475) (lf 14161633475)) (node (lf 1859683) (lf 8560145018799807512602) (lf 1859683) (lf 1859683))) (node (node (lf 1433745) (lf 1026913083346157608) (lf 1433745) (lf 1433745)) (node (lf 128104447385737) (lf 8412526040109193527340) (lf 128104447385737) (lf 128104447385737)) (node (lf 120410416455883) (lf 7231862342004387381256) (lf 120410416455883) (lf 120410416455883)) (node (lf 7047258153) (lf 8781695102167609573408) (lf 7047258153) (lf 7047258153))) (node (node (lf 117110136348821) (lf 786443) (lf 117110136348821) (lf 117110136348821)) (node (lf 12819243183) (lf 8043744285419708792884) (lf 12819243183) (lf 12819243183)) (node (lf 14027440272) (lf 5903624713299868942348) (lf 14027440272) (lf 14027440272)) (node (lf 16577781943) (lf 8560226090190170095654) (lf 16577781943) (lf 16577781943))) (node (node (lf 85837127663781805736280084) (lf 981868288093667352) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1531963) (lf 125356808634426) (lf 1531963) (lf 1531963)) (node (lf 53332287332377) (lf 8191264172823892541452) (lf 53332287332377) (lf 53332287332377)) (node (lf 3162411) (lf 7674737351848366751806) (lf 3162411) (lf 3162411)))) (node (node (node (lf 2483200005) (lf 3482023) (lf 2483200005) (lf 2483200005)) (node (lf 1026919682362613922) (lf 94569274638376) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 116561924366530) (lf 855777395541000234) (lf 116561924366530) (lf 116561924366530)) (node (lf 57731139264581) (lf 8560226083593100328986) (lf 57731139264581) (lf 57731139264581))) (node (node (lf 5435957257) (lf 954862086377865268) (lf 5435957257) (lf 5435957257)) (node (lf 90068884532267569981440010) (lf 7896125292435443646508) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 42336231399437) (lf 7010528434717234380808) (lf 42336231399437) (lf 42336231399437)) (node (lf 129207851638955) (lf 7305703376888051138596) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 117659959230610) (lf 8043483061248158040088) (lf 117659959230610) (lf 117659959230610)) (node (lf 797232803100295312) (lf 7527109351664846848054) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14698569923) (lf 6272586616372495335436) (lf 14698569923) (lf 14698569923)) (node (lf 3195139) (lf 8560145027595900534826) (lf 3195139) (lf 3195139))) (node (node (lf 4228112411) (lf 6862945485923151052828) (lf 4228112411) (lf 4228112411)) (node (lf 102816283967642) (lf 8634058123372137234508) (lf 102816283967642) (lf 102816283967642)) (node (lf 12765561280206010400794) (lf 7010483405318030360596) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3391803) (lf 8781623061066245931070) (lf 3391803) (lf 3391803)))) (node (node (node (lf 352267) (lf 3506557) (lf 352267) (lf 352267)) (node (lf 127005875364007) (lf 7822338313941447966760) (lf 127005875364007) (lf 127005875364007)) (node (lf 126457663250626) (lf 7453115184498247565320) (lf 126457663250626) (lf 126457663250626)) (node (lf 61029942616135) (lf 7305703374689027883040) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1812111379) (lf 12214951990) (lf 1812111379) (lf 1812111379)) (node (lf 26941055131685) (lf 981879283209945132) (lf 26941055131685) (lf 26941055131685)) (node (lf 5436465227) (lf 7674701293364533772296) (lf 5436465227) (lf 5436465227)) (node (lf 131407344681134) (lf 8191327236412815376420) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 14563942553) (lf 8412490000317058220056) (lf 14563942553) (lf 14563942553)) (node (lf 12282388627) (lf 8486457137089800208438) (lf 12282388627) (lf 12282388627)) (node (lf 119311307415701) (lf 7674566187574735667212) (lf 119311307415701) (lf 119311307415701)) (node (lf 3260687) (lf 7231979457584931782704) (lf 3260687) (lf 3260687))) (node (node (lf 2214830105) (lf 7822230220953321111580) (lf 2214830105) (lf 2214830105)) (node (lf 4228341815) (lf 8634040113371674230868) (lf 4228341815) (lf 4228341815)) (node (lf 6510321693) (lf 7453340371076686266388) (lf 6510321693) (lf 6510321693)) (node (lf 3342667) (lf 8560262135479863541828) (lf 3342667) (lf 3342667)))) (node (node (node (lf 918828891648401546) (lf 10200743947) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 3288670245) (lf 981877084186689576) (lf 3288670245) (lf 3288670245)) (node (lf 5436383241) (lf 7674539163777948139528) (lf 5436383241) (lf 5436383241)) (node (lf 131407143526599) (lf 7453376406470775062560) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 46732801155093) (lf 14228217940) (lf 46732801155093) (lf 46732801155093)) (node (lf 96768634470540) (lf 837768493180338228) (lf 96768634470540) (lf 96768634470540)) (node (lf 16040714443) (lf 8781541966586139164680) (lf 16040714443) (lf 16040714443)) (node (lf 1728691) (lf 8781505954281794551846) (lf 1728691) (lf 1728691))) (node (node (lf 102815008792731) (lf 8043699234030272217112) (lf 102815008792731) (lf 102815008792731)) (node (lf 3691405351) (lf 1053942375477149750) (lf 3691405351) (lf 3691405351)) (node (lf 16577667287) (lf 7010555458514021908492) (lf 16577667287) (lf 16577667287)) (node (lf 3490077) (lf 7969903263730184568880) (lf 3490077) (lf 3490077))) (node (node (lf 2886000675) (lf 8043618171436002656284) (lf 2886000675) (lf 2886000675)) (node (lf 4094042145) (lf 128657088397396) (lf 4094042145) (lf 4094042145)) (node (lf 122610177982670) (lf 7453205266386399789082) (lf 122610177982670) (lf 122610177982670)) (node (lf 3440987) (lf 8781695123058330501190) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1335435) (lf 3359079) (lf 1335435) (lf 1335435)) (node (lf 95119098552483) (lf 1035913683048071196) (lf 95119098552483) (lf 95119098552483)) (node (lf 5704818755) (lf 15301640288) (lf 5704818755) (lf 5704818755)) (node (lf 6913024067) (lf 8560172040397571784730) (lf 6913024067) (lf 6913024067))) (node (node (lf 1695883) (lf 810742494416699403) (lf 1695883) (lf 1695883)) (node (lf 8560081976655523119240) (lf 7527091331768779194412) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 129207314784459) (lf 7969732104954111623176) (lf 129207314784459) (lf 129207314784459)) (node (lf 15638241449) (lf 7674593222366639472676) (lf 15638241449) (lf 15638241449))) (node (node (lf 954862087519248530) (lf 15301959780) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 16040452267) (lf 117659824472116) (lf 16040452267) (lf 16040452267)) (node (lf 6107603027) (lf 6493920523659648335884) (lf 6107603027) (lf 6107603027)) (node (lf 16577798361) (lf 8560289140584953397286) (lf 16577798361) (lf 16577798361))) (node (node (lf 88521223397517) (lf 119856968712216) (lf 88521223397517) (lf 88521223397517)) (node (lf 32439015923739) (lf 954875277631717452) (lf 32439015923739) (lf 32439015923739)) (node (lf 119311441764505) (lf 8781587004781436207116) (lf 119311441764505) (lf 119311441764505)) (node (lf 3309867) (lf 8781541996272953114686) (lf 3309867) (lf 3309867)))) (node (node (node (lf 581639) (lf 3473779) (lf 581639) (lf 581639)) (node (lf 88858040197222780681601030) (lf 8043591156435308150824) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 125358554316997) (lf 972881980969123902) (lf 125358554316997) (lf 125358554316997)) (node (lf 13134604253569890156580) (lf 6125057710773940551712) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 9731940489) (lf 98965375418420) (lf 9731940489) (lf 9731940489)) (node (lf 102815948431523) (lf 112161729380396) (lf 102815948431523) (lf 102815948431523)) (node (lf 12249052438445024641036) (lf 8781415865796572561416) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 129207784521898) (lf 8560081973902582349860) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 18143619751945) (lf 85772107743256) (lf 18143619751945) (lf 18143619751945)) (node (lf 1466419) (lf 8412553067204515938358) (lf 1466419) (lf 1466419)) (node (lf 48933972369429) (lf 7453178237092054122508) (lf 48933972369429) (lf 48933972369429)) (node (lf 3211529) (lf 7453376411968333201450) (lf 3211529) (lf 3211529))) (node (node (lf 10805829787) (lf 8043537106642709839900) (lf 10805829787) (lf 10805829787)) (node (lf 4094124077) (lf 1053954470105055308) (lf 4094124077) (lf 4094124077)) (node (lf 120410684874907) (lf 7674566191972782178324) (lf 120410684874907) (lf 120410684874907)) (node (lf 3350935) (lf 7969885260326791331908) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1400971) (lf 3408255) (lf 1400971) (lf 1400971)) (node (lf 1035927981531660455) (lf 7896161319033439420456) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 5436399685) (lf 5682263782215928414216) (lf 5436399685) (lf 5436399685)) (node (lf 61029808365607) (lf 8560081971703559094304) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 12013707411) (lf 102263910301754) (lf 12013707411) (lf 12013707411)) (node (lf 33538124898317) (lf 1026915279752134700) (lf 33538124898317) (lf 33538124898317)) (node (lf 5302214727) (lf 8781505937789120135176) (lf 5302214727) (lf 5302214727)) (node (lf 958547) (lf 8781415882289246978086) (lf 958547) (lf 958547))) (node (node (lf 119307280490633) (lf 8043591147639215128600) (lf 119307280490633) (lf 119307280490633)) (node (lf 1482805) (lf 963870382258569270) (lf 1482805) (lf 1482805)) (node (lf 117112082825364) (lf 7010501415318493364236) (lf 117112082825364) (lf 117112082825364)) (node (lf 3195157) (lf 8191210149419573297200) (lf 3195157) (lf 3195157))) (node (node (lf 87046200935750735069642768) (lf 8412526031313100505116) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 105015844192430) (lf 8486484175180238897236) (lf 105015844192430) (lf 105015844192430)) (node (lf 1826911) (lf 7453376399873705295892) (lf 1826911) (lf 1826911)) (node (lf 3342673) (lf 7969903275824812474438) (lf 3342673) (lf 3342673)))) (node (node (node (lf 253969) (lf 918820090991050763) (lf 253969) (lf 253969)) (node (lf 3288670217) (lf 119858042454056) (lf 3288670217) (lf 3288670217)) (node (lf 7047159889) (lf 6125039683181291503624) (lf 7047159889) (lf 7047159889)) (node (lf 135805726941351) (lf 7674755349754201849888) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 83418980732527781374738436) (lf 14362435670) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3288719403) (lf 8043699249423435006004) (lf 3288719403) (lf 3288719403)) (node (lf 8781650092566125297862) (lf 8560199052099731406856) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 958517) (lf 7969876236634862157862) (lf 958517) (lf 958517))) (node (node (lf 120409073885339) (lf 7896161310237346398232) (lf 120409073885339) (lf 120409073885339)) (node (lf 12282388647) (lf 125356540198966) (lf 12282388647) (lf 12282388647)) (node (lf 135804653068487) (lf 7453340366678639755276) (lf 135804653068487) (lf 135804653068487)) (node (lf 3211553) (lf 7969930285327948841008) (lf 3211553) (lf 3211553))) (node (node (lf 11476967587) (lf 918820092333621276) (lf 11476967587) (lf 11476967587)) (node (lf 4765294659) (lf 1026938369496318038) (lf 4765294659) (lf 4765294659)) (node (lf 122609909481630) (lf 7305658335394219212826) (lf 122609909481630) (lf 122609909481630)) (node (lf 3244383) (lf 8781587038866296668234) (lf 3244383) (lf 3244383))))) (node (node (node (node (lf 1597603) (lf 3441003) (lf 1597603) (lf 1597603)) (node (lf 125905692565667) (lf 125354795368476) (lf 125905692565667) (lf 125905692565667)) (node (lf 6778626117) (lf 126459138850916) (lf 6778626117) (lf 6778626117)) (node (lf 15369789603) (lf 8560181047596826542106) (lf 15369789603) (lf 15369789603))) (node (node (lf 927837191354318986) (lf 963864884028997643) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 1400875) (lf 8633895976193365557292) (lf 1400875) (lf 1400875)) (node (lf 8043708269824413548682) (lf 7231871349203642138632) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 61030076604459) (lf 7010528450110397169700) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 14429659283) (lf 15704612970) (lf 14429659283) (lf 14429659283)) (node (lf 1450033) (lf 8634058110177997701172) (lf 1450033) (lf 1450033)) (node (lf 6107586627) (lf 7453151215494289850380) (lf 6107586627) (lf 6107586627)) (node (lf 208914994659388) (lf 7453277332776530870314) (lf 208914994659388) (lf 208914994659388))) (node (node (lf 87971467575444) (lf 8634103130781108699160) (lf 87971467575444) (lf 87971467575444)) (node (lf 11584825526706189451290) (lf 116561923440716) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 1794139) (lf 7231817312605183361044) (lf 1794139) (lf 1794139)) (node (lf 3522861) (lf 8560199081786545356862) (lf 3522861) (lf 3522861)))) (node (node (node (lf 92919001391241) (lf 3449251) (lf 92919001391241) (lf 92919001391241)) (node (lf 96218610196643) (lf 6863008542915004121128) (lf 96218610196643) (lf 96218610196643)) (node (lf 6912925767) (lf 999917872384557144) (lf 6912925767) (lf 6912925767)) (node (lf 125909316706469) (lf 8191093047033168429088) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 10805715081) (lf 837769590141796363) (lf 10805715081) (lf 10805715081)) (node (lf 129205167055019) (lf 8412670155297269645356) (lf 129205167055019) (lf 129205167055019)) (node (lf 112713566560397) (lf 7453277314084833198088) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449960527) (lf 8191210142822503530532) (lf 7449960527) (lf 7449960527))) (node (node (lf 5972893717) (lf 8043537104443686584344) (lf 5972893717) (lf 5972893717)) (node (lf 3557187603) (lf 7822338321638029361206) (lf 3557187603) (lf 3557187603)) (node (lf 51132995510293) (lf 8781343810401557757964) (lf 51132995510293) (lf 51132995510293)) (node (lf 3178765) (lf 7674755355251759988778) (lf 3178765) (lf 3178765))) (node (node (lf 1302683) (lf 6641602571436743295004) (lf 1302683) (lf 1302683)) (node (lf 499741) (lf 125358016593996) (lf 499741) (lf 499741)) (node (lf 120410617757850) (lf 6494001592850987663380) (lf 120410617757850) (lf 120410617757850)) (node (lf 3227975) (lf 7674755369545411149892) (lf 3227975) (lf 3227975)))) (node (node (node (lf 81000833945388945089052676) (lf 3539327) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 2751782949) (lf 8486457129393218813992) (lf 2751782949) (lf 2751782949)) (node (lf 5973352519) (lf 7453151213295266594824) (lf 5973352519) (lf 5973352519)) (node (lf 131407277777123) (lf 7674701306558673305632) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 1728659) (lf 12483387450) (lf 1728659) (lf 1728659)) (node (lf 11068316686594672508940) (lf 8634103141776224976940) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 7449731143) (lf 7969876220142187741192) (lf 7449731143) (lf 7449731143)) (node (lf 811059) (lf 7969786164642314584102) (lf 811059) (lf 811059))) (node (node (lf 32437673631771) (lf 98966247473176) (lf 32437673631771) (lf 32437673631771)) (node (lf 3557072917) (lf 117659958689846) (lf 3557072917) (lf 3557072917)) (node (lf 103367511432038939215151174) (lf 7305658327697637818380) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3162395) (lf 7453367408067613327408) (lf 3162395) (lf 3162395))) (node (node (lf 725166411895472272) (lf 6863008536317934354460) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 860289795624386718) (lf 1035944469373648980) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 6510338135) (lf 8781559987581718446100) (lf 6510338135) (lf 6510338135)) (node (lf 3473749) (lf 8191291226307494019142) (lf 3473749) (lf 3473749)))) (node (node (node (lf 385035) (lf 10469212171) (lf 385035) (lf 385035)) (node (lf 97318121824421) (lf 126455112319016) (lf 97318121824421) (lf 97318121824421)) (node (lf 12101532535098593296452) (lf 7453205256490795139080) (lf 12101532535098593296452) (lf 12101532535098593296452)) (node (lf 9076870068535266394278) (lf 8781559994178788212768) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 99516071190675) (lf 1026940571136852058) (lf 99516071190675) (lf 99516071190675)) (node (lf 3154468903) (lf 112162266251316) (lf 3154468903) (lf 3154468903)) (node (lf 6510223439) (lf 8560226073697495678984) (lf 6510223439) (lf 6510223439)) (node (lf 974903) (lf 8191246172719034187814) (lf 974903) (lf 974903))) (node (node (lf 8043492070650799079562) (lf 8634031073187070640152) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 450613) (lf 112162668904506) (lf 450613) (lf 450613)) (node (lf 9076798002144061571270) (lf 7453367388276404027404) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3227941) (lf 8781623053369664536624) (lf 3227941) (lf 3227941))) (node (node (lf 12013854883) (lf 8043735265026314502172) (lf 12013854883) (lf 12013854883)) (node (lf 97322144410151951708749891) (lf 8634103164865969160278) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 53332690018337) (lf 7010528444612839030810) (lf 53332690018337) (lf 53332690018337)) (node (lf 3375457) (lf 8191327260602071187536) (lf 3375457) (lf 3375457)))))))
set_option maxRecDepth 524288 in
private def p36621 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3c1a3b0c04f0ef61ddc41488430f2a1d848c25153a2a60aaa8e5c14d235147261f88e5ca38f0fa472551c587d237ba8d3c26321c51d26056803d00523e0c02982cd00de12a42608f990e92118c23c8f9d1f1a3e6c27885670fab00f401491731f051d268d384d30c021d2442087d50a09470e00e844ea383013c02982ab059a01aa8dfc765055d46f62fa85f722b314a42df4765a2b21d923c5c3e51db91d9e3b3878aa373098c8dc51bb87ca3c7a8dcc269197d46de1f283e71ca146d62ef8ac68f9f1edc3e751b390821d7a8d8c01d086546be0dc809ea35b07d4116512fa25e0aba817c057205d46ae2788686a31f00d48c751a9817e010a8d3c0b509a602223a7c74f0111469606484e5013d468e06491a189ce027a8bdc01322f61d0a8cfc3cd13bd46761488044a3370524020475b90521d6a8ccc18503b9465e2a78112a207440c044519585fe438a8c9c0c923211f2642187c8a323015c185809e89470164251518f86e208f28c6c0bb2311129e02c84a6a31729fc35e8a80a3130c3404f518786e2438a8c2c2af001e059a8c1c657206146060488332a2ff008c030517da2461e4a874d0e901111d4e3a98088a2f720f439851798e920222872d0e5047120ce42488330dc545de1e48a3ea2eb00cc1308027007945ce200844ca207440c11d5171859a0caa87ac013011243d4397516f8ff61e5a8b6c09d0a1d45ae0e38569025945a6117916783ee0bba3e1c7b70f851d9e3fd8766a2cb07dc11551638e96022289dd13b01e945868918742a2bf170c28e85d90b55457618783daa2b7215c3d7c8490f5d45664148794a2af030402251558552454e02e91518f2e1fec3a3514f81764536174832aa297014c05d82e900d545260468040a28f0c3486d514590ae1fb642487ec8ea31d4404451438fd2201c42e47db90921f6a8a0c24906f944fe37e85df0e5144f605b910ca20302e4880513b8eae210c39b5139829a011a89bc4e9013d44d605b8a1ca2670234049806aa2630aa4897c08921ea1e42896c8410f1d44ae0f7865b047944a6044910321c5449e41e8786a24b1de4891c83d0e71447e01a8265223d1eb642a87aca243031c0f247a38f221e8c192511f804a00f23a0c8430e811e863d08324a0631b8c38f9031106144763a4878f01120594157511b8e52214e38f903110a543b637190ed10154466027803503de443c1548785222f210c3c85103a2061e1a88ac035221d2876029806a9387270c4ec821114391d363a680888f7f20f43df51138bea15fa888c78b0ff61f02887c1ef0471443609a8042a2170a9c5c851098e821e8e42187a2a20f0164882c4e3013d440e41e874ca203014c0cd806aa1c300f404490e10e6943fe4148764a1fb0db41eb50f1a1e21e0a87dc8410f0543e64218760a1ef02243b090f590861d2a874d0e90ea143ce069812aa1e3210439a50ef90861d5a876c855106143ae0a68042a0e3016483850e9846e1cce399878aa1cf215c40ec849103943963c580890e661d420c1c0550305438e0f782368307036c0c147a181121e84870c8410e91437e04783dea1bb0c6486dc1f504a143660fa825287b301540c143d787b202641eb50d783fe080437850d580ca132a869c109219d4346380843f0abd433e1a18366a19b07241ed809d0bed42ee38f860b2176211a865d075004143260ea85890c11430e29085952185431e37f8728a18b042486050c3821e154a860c34506cd42fe30390bd8fb642ee4248800a173076c085819ea16f14842cb90b58216154a859c345021a0d9a858c587087e3fa241ac8350dc51f7641f87dca15f1fcc40387b2a15b1f643f5c8550fd542ae2af87d90fc721543f150a987560eb41a882c48f4f20fc3d350a78e0a16242b050a5862a0b0a851c3130589428621684c28a23125c26145078a0e0244288509f8dea161428a8540a13b0074217509b83f207dc1d7509987560ebc02b81f7062a0b1284bc0c10516010284ac28f008d424e1b180d70221411e2049046a12301642758409094d423e0698110a11b423467d846119d142368438cff08ca339a845c3250f0621043d0508989e2071c2bc85f0a10f11dc22f8ceca10b113c386844ca10702fc0a98042a10313ac83fc44f0cd7198433586f0a0fb0d141b2507b812e008283cc6f30c7241de38f880f107e212a83ac1f903f61bc2839c4eb089941c627684a6a0df1c242f7505b818e416a836c4f5013d41ae06c8532a0d3139c833c1bd0be14196383871aa0c700742028407022e0d8c37850618bba182a82fc0bf037205340ef505d817e416e0ac804283cf034c08941e183ce02340f0505989ce143a82bc33320ab02640f150538d321c1c378505181820a2c022504f851e0112826c0c50661412e07f821d0041412618886d0a08f0164275849ea08b139c287808d0be9410e27285f38802113a2f7c5f3013617ba820c4e50a1d40fe0618044a07b06f427385f4a077139422750398186010a81bc4e5089940d61108020a0671c7c3f5903190aa2112817c317058d40b60fe82c2901b2124406502b8b8e0b7438f879b105e2132814c6792029409e2e185aaa04b0364071819ea0472154429502181c605fa80fc3bd1589407629285270041406e1128229147940661a083c7202f0ecc1cc501583fa0c4c12c50138b861764808c51d0b51) (ReplayFast.packedGroup 6 0x1e1439991170e7a0abc1548395059a31b48808da310ab04ec8ef484f8796213c8db8f52909f0f2c3c5806b06da213c72583e91e4d213e42791c51c0d213e131884e90a3033c41f484f83de0be48398785222e0abc1ca91c8909b096c89c484b87ca3c9a3c5c78b1dd11d26019874890930c048e94847806a4392421c035220521062049080907f0c048df483d806e44aa41dc689211920d60629056905f012c8bf482d85fe4462415c479210d00f6019803c8c6f1bcc31b4167809a059a11bc035046d01860258060855b013c15642a9809e0aa20b4c04d02d105b6026816c80bb012c02e448780a2121a221c037088505ae026816a847b00d411e4239806a08e211dc03504751226028848880bf012c02f43618dee0d822a2c6f50a89152637a85488a8f1bd42a345438dea150a157c04f055d122e028848a8a831bd42a042ab809e0aaa31cc6f30c7118ce37986328c6b1bcc31a4829907e20d23f3c83f0fcd203e41f880e904b212441d479990921e62009c83d00251dfe41e877e8eb320f43ac4807908245e2396c8410e591f1e42088248f7721043e347b58f761ed23d4c7bb0f511e7e3dd879e8ee31eec3b841b5900e06d2402c80710091fce40387f28fd3201c3f447e1900e1f823e9c8070fa51dbe403876e87ff20bc1ff4821905e208240cc82f10311f4641787d0902320bc408473190aa1cc240dc8551035205e42a88168f6f1edc41647fd8f6e1ff23ebc7b70fad1fee3fd882a8f031fec3c047f990521fe23d5c8290f551dee414877a8e5f210c397477d90861df238fc8510e3d2116427871e9077211c38f4839908a1c7a41bc84d0e3d20c6425871e8dc720ec37147bd90721b8a3b9c8370dc51cc641886e287ff1ef41ff41b58ee606d2009c73100251cbe39780128e5b1cb40095073806a4652816c1a923c5408605b8040932b015c851479780ae42923c8c0c320811e3e0639058893f016424f407380a601ca037c05300dd128602c84a0894b016425242cb80ae0b2a161c05705850b1602b82c4858f015c163478380ae40b2164c057059101b6029806c80e3014c038477980aa40820bfc05502fd05f602a817c830301540c0475f881241ca3abc0c3209d1ce68e083ef871e0f5a073c0b7008501ae073806b1dd1022613280b1035207bc02682f9006a033c09b8187004a447c1f787350e6e1ce44208843107a1cb43af87830eae1de400991e302d2443c87180f703ae185c28f83970e06172c818406b9ea6472479381ef1c0e01347a982f923d2373c0358d77014e0b4c015818b22a901ae70391e91b9e033c79381ef009a3d4c17c8035186a014c05c83cb199a02b41328025011204d40a7911f1f361cd439b884110861cb43c1878f0eae004c88790e30552185c381836f059a0b4403581850e9703dc28c853b206102268f48dcf1c0e0f2c66680251ea602b406781b91e4e07bc02682f9006a04ac098801b01be03748e781850b7e022404281b11f3a15a42bd8f9b0de204f488f87350e6e2104421878f223a1d5c154899501ea0b34167861b06ae08c475d4089804a099405680cf03de013417c80350e9604f47cd856d0ad23e340448f9c8e97009413280ad019e07bc02682f9006a30d488f87350e6e2104421872d0ebe1e0c3ab801302ce05a488790e301ee185c28f839707261c0c2e29030879702e487540e7a34e46648f280e7238a0f2c8e3804d05f60e540f782af0e9609948c347879b1a15b46c1474b85f631fc8ec8c4e8797013417d8ed51946390c6b08395015a062401182d322a5039e07391ba8113137404490e50e96210c397843b0025039e8f481b905f6013c8f38da31bf231b469b8025006a07bc056826505a60aa43c98797107a1fec39c87870e8e477c871805d026a039c1e5812b003a1e428f3c04f23d20bec0d7839523d607bc1578793107a479a8f6cc5f0316313a8f5c04f1ac2370416980cf03160aac3b28166a3d306e40a390f2a333469c8cc91e59c0a3b748eecf1f009a0e5418281ef23b9478e02680cf030e059a8ccd1992375473631380208f3720bc3cd5199a34e46648e691c503de013c17d839523bb0abc3c9883d23c9466602782fb234e47740f79199026a051c8f3883d0f260abc1ca8c6d1b46477c87891e2a3cf0bec8f2c78723c700d41b891b921c5477e056911ea33307bc0dc804f05f604ac098801b003a033406e80d3233231b46d180ad04ca00948ef879105520d9c16682cf06e204ec6fa89650462478630d86b6a3bf06cc71385790ad238642338e248f2307bc01a804f0f261e4441e88430e621e1c3a58013221e022421d864d099a113c70c5199817246648df51dd8172013c17d91a7194637e401980ad035e0e548ee8135028e370413b8025019e00f439a88410ebe1e3c0b381852381477605c81b903c9473e05c81dca34f469c70291cf1db9476e0dc814d0255473e78f830503de46dc0dc814d20be04ac0c280cd237d469e8e791a72396471a8d3d1cb234d476605382d30312474a8ebc0cd01a646fc8ead1d50312061c68f51d59a9a062c6da51d3809e0e5415787970ff61d1c8df800300b9469e8e281ef009e00d417d8395055e1e4c41e878706e2469a8c3c793107a1e1c01a82fb230d474615487970ff61d1c8cc805ca37f013c0d78395237e059a8e7d1cb239b0fa472151858c02)) (q (ReplayFast.packedGroup 6 0xfbe8f782cd00de02b40f782f708f239dc2608e6900520fbc01e51ef815a07bc1f151eb838a014c0f7812b025a0db41bd837520e61e1439991170e7a0aa401e82cd005201bc73484c121ca39dc010847908c641d473c85631cdd479e73b84c11cd1479601e802908f211ec7348e791cfa19042a784368ecb059c3b282aea1bf179c07c873903de0bdc0358db523be1cd487d912d046e0aa4157836d059a0e3c0e290df23bb067c50e45e781f21ce403591dd0bcd478e83a8230a3bb04d485251d989e617ca2f3c0b9037614dc85280b903de0bdc8ee87850e66445c39e82a923be4764166806f0982376c0a785e6a3bb42940f782f7046e44541b6864d1bba0fbe39a912d07de0aba6eec14f23be47646ee847908ce376c8218dd6a3b302b48ef803d0052374a8e9c37f01e94726095801b01ba46541b3822b0986471e320829a8f4702b417b82cf2199179e23c8ddc81f31ce40f782f701f21e8c8e385e71a99471e0f782f7238a179c62751c5826a46a28dfc1ef05ee362c2f3c2d30bcd1e8e07c81350f46039c63f484b90961e4a3d1c0b900d603e409a91ba8f17195426888468bcf0aa43c99127070608da07cc0f90142029c2f38d4d21d6313a2f3c0f9016a01ec050873905ee01ac029878b18fe39dc2f38e3b0f4644543c687b70d8639fc8dbc31d09d243f60e2809e8f471d5c73e864d0caa19447378e7f09ca0c7402184530246027a2f3c1ef05ee0b3c1548793224e08dc1b685e721fa36d23c5c32300d61ce43d181bb00ee02840f782f705521e4c3ca912721fe08dc1b691e918be033c0f181850f151e8e0a6853b8142010a07cc73903de0bdc03580f90f46353463f82d305521e4c8b791270e8e08dc1b6853b21fb05243ebc1c521e514ee6a691d50a7636d23d1c1ef05ee472c62782d305521e4c8b791270e8e08dc1b691e9189e47b429d8c5e8cb30c7432bc4f3013d14ee015805c81f301ac07c853b18fe02dc301c149008514ee0dd87d48a6f066c282c14703b903e639c81ef01f231fc42683e385ee1e8c15440f980a61ce40f782f700d606ec05c83cb18be033c2f38c9301f20b341688a1d00de0614852814f19e60f8c2608cdb006214f407b875521f644b411b90fd055d0f8e67884a9184a07bc03584c307c60db41bd8375023a41cc87283af0f0a1e3401091170fae1edc83a82af0a260e5c1f58cf909aa1b0c28286590cae180c81843eb863a0f6a1f1ccf107c619048ca8133216e447422f8ce487c70a6c8db40f9984a06ec0f782f7105a0aa43c983eb0eb2449c8528237029e0db41b9836f06fe33cc1f1818501f214ec29b8f53230633e287ec38f21f946ee0dd81e4a36f3d4c35a8a80a34f06c48ccc4dd0ea1465600d80dd06ce08c28c3c31d07a945fe3f487bca2fb02dc022517986da45561c783d4a2a71fac2ed85a8a2a31004218512b898201ba88fc47908f6118c7828f091df2153c320911d880210ca866c1ed004e0aa48be803c8e731ce48665119805a07b4881c05d22a20aa2866c3f11c8521361668743833e44d239cc06b0e721d0c42690cc8e87358405382d3220637040c5802b00ba1d0c89191cb1946443e09d803ca20735848418ca3028e008c05382d3037607940638f0301a604b40f0818500ba1d0c891803d028a118c782856d1df11ce639c825b04ee328c0a69020a19b09dc65147398e7201ac0dd87d51b82179c74a90a5219a02b40a68ca2a19b04d4067814d1946009401e873721de0dec1ba8125023a053c782813500a60f8c0c280f7075e14d429e8ef321ca008483a8533219a16f2872c407080a1bc2871c1bb03c542960dd90a381720792619c1b109a61d323eac14709fd1ce61e58ca304ee0f2c65180ad017201ac0dd87d51b82066c27f806d0e7204d40aa803d1e0a00a423c8ef309823c0a3eac0ad0172033c012813b007a1cd439b912d21de1f5439c818501ee053c782853d1de630cc166806f098211e47814f53863a0f72619c2f707de0aaa39cc735225a02e417b87388fab06ec09580dd075e0f5a3c5c3ef02cd179e17b82cf005e02221f1c1bb0172078a044c1ed06be0aa4109877f0f2501ae035836d0f1600d404487d51ea6381478f8c331ae20c041ca81af009a07bc15787930f2a445c8b7912721fe1d1c11e86fb214639440c480a507c605ac41f91630bce000c360872500be215c2e38824a1473d4c0f7908d1b920c041ca836d055e1e4c893823704b646e4849c0bf02a60102846c18b10a1421e4229081900a181a3eac7d523763c9a42ac1b9030a062c6e3814701a64202427c18520bd1f563c582f9011201ac1b681ef0faa34dc169884f05511f560f782f90faa213e3c9912704c608da425d12720e51f5615782a9072a0b4c6bb40898f16213c0448f5323ba3812044c08910951d268ef8dc709ff066c8e740898f160be4427803500d60db402781ef10aa42346668c351c0e397413280ad035202248398dcf0f0a1e2439991170ef61cf43a882a9099a0b3c75d84ff026a04940a587d51f36119c7c644ff859a421c0c28141015a1d240eb80bd09fe3e62846d08d04ca0fa463f508d83de0be41b690730f0a445c15783952389421e06991332103424c82bc12d0e220df242ac1ef05f20db482b8ccd04ca41cc3c28733222e1cf415482cd220221546e7505786da46e40f782f920e6) (q (ReplayFast.packedGroup 6 0x1ccc32a82371e8a07ac84a8ea2846b03e411a83f11c9508d607c8235014202b48758cb2846b01ac0dd873901f2098c70082f9239632cc11a8d6b004600f439a873721f61d04877874903623d0c1e5814f028e3d046e380cf031603d407b805d06ae0d7c29e82cd1d463ccc1bf823703d208ac8e382308797098c6598023007a1cdc87787410e6a43ec17c83cb046e07a400781eb1d461f1c6e380d3025a45ac2bc8f4108ce3cda3e3ccb30046062c07a805d06ae0b341158231053619043c78f3308de3cfa3a4c2631966008c01e873721de1d0439a91b305f2013401a83c5100e1d240a781471e82371c067818b02d2059c07a80f700be145c2e283b506b614f41cc87b10f661f443f984b309a616a23a4c03505f201341318cb3004600f439a8807099a43ec8d981bb079608dc11d800f0c9a1d24096801d01a611546e38f370316134426e81691e7e3d0c2cf90688e93193465987491e86134c26e8f3f1e6e410c2b68f3308e63d023a4c64d099a15e479b84df23ba3d1a1e5ccb3004600f439b90ef06da04ac8f480cd1b8e062c8e9423581f21ce417c8e0104c6472c659806b0376014c05c83cb010a06c47a1874b1e8e1d240a38dc7004a477c39a873721f61f1c11a823b0c9a196c79b84f10af2115400e840d081604cc1bd83750de108d670080cf009a0be436180350c9a08d432d872f1e6e0fd4614c4f123dd1f5617c86510d851e8e1ff87728e9306ec17c82631966014c05c83cb03623d0c3a58f470e9213fc8e787350e6e371c0c290fb21de033c01280f506fe08ec326865b0bce3cda3a5c31d20d9179e278920c879702e402982f90376013401a83cb028e371c06791df0e6a46cc40384cd013e0c747a384e109be3d0c79b857921be419a1e5c0b900a60be40dd804d006a0f143a484ff239e1cd439b8dc7030a46cc40390ef019e00940b48167099a03d407b85170b8a0ed404f835b063a0e647a387b309c247f21b7c35703d208aa0dac6210d0503e639c82f903de03e416982a90f26449c0da8263070641ca0dac73903de0be407c82d305521e4c8939123014e016c2f3826320e60fc41b68def23d2368c3a5802b18da213c88140f98e7201ac2f38d3704c606d409a836f01f205040738c6c86df04d40dd80b909fe368c09d82d1808631b20dac3f10bce34dc0358def03761f542f38d371bde1ce4131806b079631b43d18df51c4e02e40dd81ef05f20f146d191df0e6a43ec896907305520abc1b6836f059a0b441cd806f0f661ed40da8c291c4647240a784791c4930a66d181bb1852130470990a5029e3d4c71285590e3e1ad429e85fb17c1483e27385f69c4f06ec3ea8e27015a0f2c6364e279b4602e40dd826300a6013c17c8035079631b48ef873521f6201c88a84cd0c9a027c18e8e2b09c2137c7138e19241b15e42295125a24a075a905c4f10899446616a9118a2070b4c88147399bf21ce476a52098af21132903c01f045d481605e82ff03de00d40148f5f098201bc16682a9105a445c3269163208610f47b251ff804a02ac0d4804d05fe00f439a91ff011e309a901c4e50a11480605c850ea3ff02bc17f8035007a1cd48f98806a3fb1fcc2d450dfa1be078a8fdc7ad107147e62008567089947de00f843081f303e46f751f5a0ea08b2845c2f90ca2422c11c51f389a647cc0e48f70a3e7133426a91f1813e0c747ba51eb8ca219547ba86591ec9479e3da86e2a3bb0c7436851d1820646fe10c80208bcf0fc42f34ddd859a4772619d09b04551e1e35b861b0c5208c22f3c73904c603e21f7cd590eae364207cc73903de0bdc03580f9015a0fbc2f38d4d05a6008c15487932246465c01e45e787de03e439c82f700d606ec2f3808f018e1e1c09a8c270e6a051c3a54787815a07bc17b878723a246fc6ee8035009e05146c691e901a60db48b590731b1e449c61951d183de47ac0568ddd85a60f8a3c3c1bb015a07bc17b8ddd0f0e1cd487d8237234f0db48f44787807a008c6c580d308f2118c3c3812c9bbb06ec17b874b0e6a309e0f791e68e9702b48ef803d0046347a2f3c3ef01f21ce403585e7028e06ec05681ef006a0bdc02791d10e9605146c691e901a60db4096916b20e615b46c78733234e360a3a5c1ef0376474405687a31ab247a4069837b06ea0db409690730e661cf401e80291afe43943a58d8d0aca153c378863f08651d2e23e847908ce36446c58d8309ca15d483f45e787de03e4056873903de00d417b804f0bce04d46ee82d105a6309c68f80cf004a477c0a787350e6e448c6c690fb225a1cb48778237222a0abc30b837306de1d2c32683f5099a11042278d828e971d340af874aa3df15e422a4ddd826a07bc17b882d055219343c991231bb9179e1f785e6a3a302b417b804f05a6008c8e851eb8276347a2f3c06b0376068c0ee43ef81f202b439c82f700d6179c8cb83eea1bf167c86f5197809e04ec6da8135006a051473c81c501a604ac096916b06da15b473d90731cde06c43999198a1bf06140b443ef8bce03e4056873900d61e8c71d90df038a0fbc05e8e77232e052c23c8e78a3cf43ec89691e5846e45e41575197817a39dc069812b06da41cc399873d007a4794014847900ca39a48cb8e7887df034c3d18e3b015a0bdc8f5814b1cf247bc166806f07de0db483987330e7a00f4014847923cd) (ReplayFast.packedGroup 6 0x3c7a3a5c2ad00620a8465181850e9539461508ca3055a00c43a5d14b04e63a52156c0310176014c1508ca31bf23b547288e4301560ab47828ee9061e1d2c0138029004a3a547798dc105d201bc260911f1e051d2e05581a90066013401e873b22461dec0eb81c5013e13343a683031e1646dc3a591851e053c1676e8735007a000c002883e9dbb0e5418091b3225a3c1400782ae855b02ac05d818522963a540f68027143a00f41668735219a44b41808303055a3ba4785838f038a0faa728c03105423b546fc8edd1ca23db67748f6583763d7e18787769ca302ec6518e51033637040678025107e3c140f481ed0ec63a54891875905d200f407a806f015e0d5c781822b09820a3477984751e113c7e174822a9e0b0e540d781669dbb00c405d82a11daa37e40c28e5121c63ba2728cca322963a5401380bb06020e548e08793224600f40578f030176078c04d92008eef0f6c29dc3dd06960eba0a2c14502cd0a86150825b22ae00c227fc6b70dda07ec30d8367045d0a866fc8ed509fe390c3bb8d61006203e429d80a503120a8488c4777806237e476a84ff1c860f9c77480f90eee01e40a48e509d630b341984e519c0a3a546e08e27805e377642680889b930c3c0e491a28eef381474a8ddd0eee0a866e481ed019e00bc1af82350eaa1d748d98781205a0a841094e05861e0f2a3bbcddd061e37240f681a90182033c017835f046a02243ae90ef059a1e043bb806f042a075c19582911e1218c477984c102a23c0c3028f049bbb061c6e4c1491b8135c60e4874a8233044c08c80d706c932fe36886cf0e73188435b44ff89fe00c2015c02b0e7114ee8288e9489ff053407c43cb8516453a0a2c38f07b503e6060804280d70a2c89c403180d603e476e8e051e3e00d417f804d006204d41e58cbf237205040a2813b1ca23dbc6e481bb09fe47a40698d7106da45ac09680a320e63dc42b68733036246647b243cb826a3b741e5826b04be3dcc84a8eb0879704d429d81351dba3c7c0f7804d05fe44f46b891c51ca206a409c8143031237247b7911901a645ac0e28eb1025a3dc484a856d1ee63d9432a84dd108d00c607c8e05009a3c7c76e82ff006a01ac0188cbf237207147af8e51035202ac1e58d710046062401e87350e6e1cec40387410ef6309c266805f03ae023c25484fd0a123db21e5c0ab0352071402682ff006a014c6ee80bd1eda47fc23c8dc91ede034c0a5812b025a0db41e591289bbb014c05581a9038a013417f80351bba3d9471388070e6a00f490284631ed9377602980ab0352013417f8035214a3db490291b7007a3dd439a8ddd100d429605581a9038a013417f803523fe47cc6e4875101a61ccc839836d08f204cc2b68f6ea0d3034c0994f5f9e3e0bfc7af80a100f602bc0518f6d1ae2014c8db8f7520d23d9432d91150f1a1edc361506989ca48027afc1ef009a00d48348d71004600f439a873721f61d04877907306da47a46e480cf03161cb407b805f07ea14d4254841b085e3d7a834c1c503de0bfc01a8053017241a432690a51ee21d2c2f38f750cb63d92852c0b900a601340d890a5099a13848f850a5a2c6201c88b8735055200f4166802522023722834c2ff105a4454166873322021cf46e480250079377617f808509c248147b8803d0bce1cd43268775a1f64452018c0f91dba3c7c17f8e0523963944018825b04d6097c7b98eb10eae3db40228047011e024405b8d7103121dd42688ddd1ec91dd605981a9009a00d4403877503ae18140a88f6e9bbb13547ba86670da6113c20686b6806303e48e58e511dba3c7c0f78e05009a0bfc01a806b0062028405280b31ae23db4021814902a237247b780cf030e37747b290691d621d5c2328f72a0d300bc0448235059a1d54037872d09820fdc7af4ddd9c0a39446e48187019e014c78f81c5009a13948348eb10eae3dcc8f58ddd105941a60f782ff006a00bc11a875521f61cb488a83f50f17193422740319dba381472881a903de013417f80350f1605240a88dc91ede033c0c38765071e41a46b891191d6200c40a88f6f0122030c7b6860508d6117c0eb8f5f1eca1dd4200880707961132018c1491b9205447b790691ae200ac17f8045051e3dcc852803108ca3d92852c03522c6201c877877501ee16340eb4031899a00c400c906da10a1c6a834c1c503de0bfc01a8053016e41a47b28031100e211c3ba864d03ae179c2ff8f70806307140f782ff006a13348f9809f1eda0c747ba84e11ee2179c2bc864d206e44541fa84010f0a1cbc0188f5ea0d307bc17f80351c4e1d4442387330cb641cc7ba836d230d389e26684df23e11e2e76e8e05038a39440d481ef009a0bfc01a80e71ae2062488c8eb1008602440618f6d008e0a3c7b98e270f163d92713c7c7079615e42b688071ee23dbc3ba85ff03ad1f1e096801d08991d2612d80448e730b5404443cb89a2134c7b285791ee108d6017835f01e903e60358739006a0be407c8e01009a098c11a8135079632cc0568141028a04ec7258f411b8e06ec8f480d306da0dec1ba812d22d615942b68f430de23cdc0d884dd08d21d447a28733046e07ac22e8ea31e6618f42a7853da1ca10ca1e5c13504c6380402682f9006a471472580b1035204e40a18dc71e82034c0e2812d025645ac2b6836d1e863cdc26e87511086)))) (q (q (ReplayFast.packedGroup 6 0x445415786170e060e5c0af80f70a3220cc42b90c688833b047d041d78542000c17f81ef009e00d43d1843d055e0e541cb8c351aee008c01e87350e6e1cec87d88070e8243bc3bd9073222a13341b687030882373c8f48e5d0312017c0eb84a909fa14347cc4441a366110221ec2ff009e00d43c991172246449c8b1803d222a13340148023087a19346bf85f31b051e8e01882a100060bfc02780350f4621340378e510e6a43ec40391150c9a3b047d084e109be3e742f38f8c9d830c441984e51807a00a47c184c11f3211ec23c8f9f0e323e6a6fcc0cf004a061c01e87350e6e43ec87791d320e51e8e17f81ef009e00d41ca8f05055e06143c991172296448c893916322ea00f488a84cd005210f43268ec10be63b0a220c0cf03161cb40b4805f01ee185c220851f08361e8a426c2cd05d2433475d400380621d8400148498af217da417c28b2336067427f89ba8eff186c3214761838a3d7a3acc25f1c7505ae0dd83d523b603741d740d185fe07bc02780350e9a1d44893916f23c9000e15082ff03de013c01a803101a2030405d80c5019231b46668c7f189e13ec678839503121d843b282af1dba075c00191170e7e458c27e805e81a30a8401880d11c0e31b40b586c187ce37ba0b5c2ff02d606141e58d372232176e0358df48797066c6d18371029a44e484b825b1bea41cc1af82d78f121eac1c6416b85fe07bc1568d37029a425c6fa82d502d50ab617f81ef229644d46fa82cd02d7097c15483711095034615082ff03de013c01a8031055a0f2c27d85db0d8230946668c7f072a20fc4248edd0ec20abc00180d105ae1cfc0eb8795222e017c2e690ff22c620e48a9816a8d830bfc88c86c120a23aea360c2ff223207bc846895d0292425c1f38e3a8bb7016c17f81ef030a06248ea8c7f1cba0e5415787930efe475c0a4919b212e044412d8e3b06ae00b416a821287970bfc0f7804f006a0dbc1e58ccd072a06bc8468849055e317c1668793222e47a4893916306da08f483986c104b6141467c43cb85fe44641e5882e8a0b0c4419743cb85fe07bc1ca883f211a0abc0668793224e05348ed909706da36f4839825b21250dbe02d818520be47b40dc8504855b0a8417f81ef009e00d401882ad06de13ec1e58ccd189e31fc1ca80530ec20abc0eb8795222e43fc8b1816b099a167c2ed8cf5038e422404f8ce50622137c67c43cb879635dc1f38d4c87970a8401886031bf20bfc0f78dcf019e39447d083110796213415443cb8f261d6411a83cb1d7539466fc8dcf019e01143bac2ff04b60a2c3ba4df985fe07bc1ca883f055e033c3c991271bf225761f38db486df0ab415081ef06de3334627883f019e317c29bc1b90a6d0dbe15682a105fe07bc4ae8d77072a20fc15780cd019e1e4c8ed8d1f2336449c1b6836e92bb0ab415082ff009e00d401880531ca2417c0cd87471b9e37040dc814d013e425c266836b1d761d341af81b112ba3e7427a86b49d2b096c1954e5180620ab415082ff062241540cd87471f42373c067814d2272425c12d877585223aec7cf82350ca21dd43aa4dc1819e1d6411a882f80d63aea3a3c2ff03de0e541578793224e20bc89c436f84b641ca156c2a105fe07bc0278035055a0dbc27d8747199a313c1ca8053055e445c8b184cd013e071c67a84e1197e33e23a3cdc10e8d37e6417919a9b83370472e81870c06373a6e0c185226a0b340228a4b83de0bfc1548793224e20be12d874b86e241ca1b7c2ad030a0a8417f81ef009e00d482f8ccd189e0e540d78053055e445c8b184cd235d0ab60c282a100620c4482a82ad199a313c1ca914b06de324c19383ad0d6a097c52542ad855a1d1e30191d4855b061415644fb835e06a472e436f830a2872156d135064e0112150c0311bf23b541508ca3055a35841b7830f0e961d1c1818f0b09f602440648f0308f611bc2318f091de63be42008667089d13ee051802309f51d1e0188df91daa0a8465182ad1ac20dbc7288e4303521d2c18780a322323a54417808d01923c0c05180230e8e11ec23784631b823c247798ef9019e1904200814508621cfc254805e905f00c46fc82a119460ab46b0836f0e96028c7288e430352008c019804d105e1cd439b873b100e1d043bd84cd00be075c25484fd1e0d20be18780a3105d13ee77484fa9ca300c415082ad1ac20dbc6fc8ca3018a1d2c18780a300463944774c7370e823ac402e4145a3660512728c0a3018a0c3c417c02309f51d2e0c281890316390c6e080c50376141227dc03d04b60cca1b7c2a119460ab46b080a300463b546fc80311dd20c0427d91191dba3c1474a873f04b6017402f82cd09520dbc6e087471e060324195809d0a111d1e237911f1de50dbe76e8755019e42341b780f489f737e477481af1daa0e5418082a119460ab46b080a3004600cc0268031030a062472180c50e9600f412d8e5106560b34155911722de458c3a384cd105e12a427d8f078a123c0a728c0c520a91d2e0c48e43018a3ba40d783950602028c019804d0e6a46cc8968807055e0aac00782cd02da167c19883111e1613542708f03207a3c1a156c2a1194600c4156825b0e960c3c139914f1d291d2e3a58e4307ce3ba23a5c74b055a096c01882a119463b546fc8e51033637040128f6d019e3b7441f875503d207b407a8e9506ae) (ReplayFast.packedGroup 6 0xc40f885db019e0094329808900f20284156914b143a0e4475d4089804a07bc01a86c1051a3aec1af8089059a28740378185098208d47c187550eba1cb43c0841904291b0601c829905d207ce0f983308bb707bc21e8dce855b0ccc19a809d00d214320f9c09d240107c60f7843d1f3100ae0018079054200c40f88c6d03e6381c18782ad1a6e02a40528e231bde0f2c01590831b450f2e12d8434855b07cc703830f014238146fa82ad04be0f2c6f780b31c460ccc1988291059a38a4416864d0ca238ac1fec4e90da10f2e0dd819b02a60772156c1f31c0e3d941fe81f31c0e38146fa8da3005e01e46ee41f3855a07cc69b80a51bde054c84990971bea0b5452542ad80f2368c0f98d37015202947118def0056097c1358df50eae38a2015c02b0bb507ce36083cb055907c600182a1006207c40f987430882313c05287448e8f14842a8474383e60c3c05084410c061d0a3a2cf6518fd1d0e029830f014207141f78c7f016633c48db91a519f23394381c65b1d6220b21fec0a10e910fbe0cd90e283e70c3c0f7807700f207cc1f78c5f23da313c06780a50eca31fc1c781bb07b50fbe187807901420dbc8ea870307de071441783fd014a356427d8c270ea90ff66a6802b1c750fbe1fe8743014a097c13583ee8e87097c1358e3b0eae39f21fec3fd014a02cc6c543fd9a9a02a473b436f8346417a0f9c30f03de01ec03b80790142014c1b78c2518be033c7b281f318fe1d940598397072633c430181c5236e37248d28cf919ea339432d91150f0a1e3487c87c302d216842f285a50e42110c1fe90308c07096c12f914d19250dbe0508749014201e47b28053061e07bc0e2836f01661d148db91a50e860b34154882d0f261e5489390ff20e60db41ea838f205a180a3a2c0791bb638147138ec88c07377c32d8dd686df36d47028e271c7507c61b781f10006110466683e718fd0dbe0f880310542000c03c836f0c06333427e839501a606e40a391e9025a1c441be834306960e1c4a9460380f2054c3018d77015240e47cc4603a126096c0f78395055e13fe3c99127234e41ca1b7c19b20be0dba220c0a10c050dbe27f84fc83e30a840f7800300ea01e4050803103e20dbc22087450e8e373c72e80cf01663e648288ebb04be07bc01a802f011208d4166875500de43ec39684c1222a0fd47c1864d20760fdc7c6474783de20fc067895c8e8b1c0c067883f1aee029472e47039b6a029468f4441854207bc0188003014201e40f8844106dd1b8e3298dcf1aee00ac75d465383de10f2220c1ef0e8e373c0678dc10f260aa416691390eea11021b7cccd10a2317a0f8c18503e20dbc8ea914b0c62061c3ac463184be36f21b7c1f104b606141b784ff2272313a27fc25b229644e412f8c9283e313fc0f7843d03e113fe42784fd83de333421ec39506e2212c1574391859a02220f9cc5f030e31fa0f8cdcf030e3972001c0310ec2000a0a2c30f0661000e0a280031c0230c41508031063e3c9c18281af04d20dc421e8ea303e23d1414681f3060a09a41b8843d1d4606bc618831f019e009401e87350e6e46cc87d8741046e07a427e8d6b03160e4227ec269004a00f439b90ef019e0ba48a5822b030a0d5c07a41f19e4e0c141348371087a3a8c0d78c31063e07c40f9cdc703e635ac011803d0e6a1cdc8d990fb0e8208dc00784fd072301740b3816900be0e4481544fd8312392c42a91e883e70c141348371087a3a8c17491010e0507c6182826906e210f40d7804d186200d418f80cf004a00f439a8737236643ec403874121de08dc11d84cd03e607c432886531e8e0c4427e8d6b0316059c0b4805d01ee0e4428b82dd0f3e1b8a27ec0530176027c0dc8702887b07ac8ba90f1046d051600182a1006232cc3bd84fd061e32cc0608e01028a35ac21e832b05e2466c84b8e011ad618c427f89bb029a0672318c18b0312371c8498e4a887b030414582911d463d1421e802d03d6013401a80cf06be062c27d87550eba1d6c39687810e8a0fd410a805f0c5a18c425484311e651dce279844e828b32cc0608e01028a06a43b941459966381475180c1038a20cc21e830f019e08d40a287549067061482f8e4b030e371c0a480d3022204ac3d1c34306c913f612f84fc8ef7000c7938031196603041f38773a1d6392a381c3e71c9513f68288ea289f7033c11a443d8c06371a001c0310ec2000a21ac0c90665106e278845487ff0ffc6c8828d065d0ffe234847d08f6360c6c68d8b080215b481b415f85d20cc2001c00302be0a841ff8e0704d234dc011803d0e6a43ec3a543ff9c0e1b0470382ff03de09a41b890730f0a1ccc88b873d055200f416680252202368a0afc00305420bfc02780350062057c05d80c5019213ec1ff8d771cba3e6401182691bf211e401e8dcf1f361cd4069814b22d6201c2698f9c87ff13ec17f81ef072a0abc134843c82bf000c150826902bd075e6ac908d1b79058e0e3812a82bf000c15082ff03de013c01a803103ae06bc27d8c3509fa35dc011803d0e6a1cdc87d912d0e8243bc8399115055e0aa41b68703072e057c0b182d523d2017c3968ebb1b9e12a41fa861701ee14d428c841b0ee63e0c1ff84350caa19047cf44fd835e30d427d81b105fe07bc0278035109a44046e780cf004a00f439a873721f644b439690ef20e6)) (q (ReplayFast.packedGroup 6 0x18d2525c5150b06150a42ac51510a926ee38e85830bbe44fc4aec60912a7201442e48558b0644fc2a188518fba2162427c3cd218d21360848366909714a42dd483f81aa05f2419c3c5227d20be3758642900f0c541ee47f98a4615423e0c5950eb11e4e37988368c2f0ecc30b47898812113a3bdc06905e51dd63b08548897b12f42834765880610ba3b0c7e110891d762ee875b8b8618223acc5230aa51d561a283ae8e93148c2ab474582ee068a3a1c83710421a92396c6eb0c86101421747218a42154a381c1770dc7125c2df46c1885a1922337c2bb075d194e03384c68c63186c358461787920e72301c3c50755176e24b85b88b5b1f6c2ef85a59002181a2d0c1770b7514de30f80208a3f17742d644ff8fba150a27ec31507b513ee11187a28883187c30e80208323173c0c8443d903620e221dc5230b7108562e282148833043c1b4441781e2064a1ffc2bb0d650fde30d8644873f20e419d87ad073d0fbe15d83a887970aec1cbc34507510e4e0fb82c48723014402782a085a3043c1b54191809a012c1df81d103210a8630986a4842b145c2d741f3806a1f043df87330e9a002c11c41d780a2136c40341d380a602e404f416b837a031c8d041698c421ac20b3cd930cb6360a0a1c5eb027f14a42dc4139837e036c0be40f78b661de2052c6210d9d01e6070834502f901de060919c806304ac099856902b500be06a81b7032a05f2015c233045a0d1c1b340038062000c017802b19660a840a08e4a8077013401a8305035e43a2017c003005e00ec01780a1000604d41688079005e01ec03b80a101ee0bfc0f78003026a00c409f813902ce309463f81f3014a074c1878143189e180c679805301a607148db8dc9025604b467c8cf506da0dd41bd855b0aca41cc37887850f12183c88b87f9055e17a41cb83930b4a1684390903082cf00bc050910d000504fe03c802f000604d401880f918fe02cc6784139814204d4021813880f304fc03c908318d901e603c813f800604fc0eb8c6c827f00bc05080f7000600c40b3876102d60bfc09a81f3212e08543718169027e18c210ac2ff03de04d4810905f04b6061410a416b826a46ec82d81f282cf00c40dc8f5f005e00c400180f702ce02a417f813503e6425c0b58d5904be1b8a0b5c00301ee07cc82f818502d501e601780a101ee000c09a91bb00f10b5e279841280f3420c0f9402f800600bc03c82d7028237ba16bc079005e03dc00182d7000603dc0178079028208d472e436f8c52473216bc2ff04d205048cb42ad8cde19d437842a18372031409a81e4846b09a411a402f81ee0bfc0f78035009e000c09a803100f200bc6368c7f035204e415080c903e6050c1878cf301a607148b5812b025a33d41b6856d19ca13748b18751222e1ccc1549073059a3a52150c1a905fe00d4027813519e20a84666814319e6034c0e2916b025633d41b684d30ea21ccc1c59072854306a40f78035026a01ac26984d119ea339406981c70af204b209ccc7f0272317a11ac2ff0ca508562ed80cf107e04fe09f8f9a83e70bfc1c584fc83af368c09f905d1c4905ae00181352042096c07b82ff03de176c067883f027e41747cd416983de097c0eb416799e2376c09f905d1fe103de001802f194601e40a08e428113103420586f080f3000c09a8031037201d606281e480d7013c1808395225d00be0188003005704d407c400380620a8400180a100f201dc015802f196602ac05780a31c963cfc6b585371c0201ac751914b05d201bc15684c1051a3ccc23a8f4480d7371c130806b061e06ec044818503c501ae13081eb1b8e3c9c1af837105ae08da017c02b000601d403b8079054200c403584411c96380461880351b8e414406781871d4607ac01784fb06be1d543ae91b321f61cb43c0902d02d2147c12f81eb046e08e430b821306820edc1b8837323ce0e62035d08300d5022606781eb09f61d548d990fb02ce45e411b406b86de420c01882a10006028401580891c0201e46e3806b061e381475181eb20be061427d875521f608dc1b6816a8113097c1358ea3209e3d12035cf2706e2371c82f818500d63a8c0f584fb046e43ec3aa402b800601e405082a1006200ac05580af014602246f78e231a6e09a402980f7061e06ec8d28e1908ba384c260850681ef381c0f7837120e61e1488b82a9059a07ca044c0030056028c05780ab00ea01dc03c80a1054200c40448d4d1b1603dc10a8f651aed08560f78395055e1e4c89391e906da09a483940f7842a35dc18783cb1a3e033c10a8d7703760c3c01281ef006a309c3aa90e3030a1d9411a80f7071e35641ea836d20e61e1488b872f0552105c16683ff1afd085613486528113000c01580af01560284150803100a602241348215061e0fbc73b81c5236e469473f87031cdd08560448003005602ac15081ef00f2085421e8e5c842b07bc88082cd09fe0aa2044c00300560a84018808904d20c3c02980af015607bc03a8079014200d47b28db51cee033c01281c5236e469473f8e6f0cb644544168785059a1cbc1fb912b1cd107c6872842e8113000c01580af01560a840f7807500ee01e401a8031011239746da8e77072a033c01282af0eca1e4c0c291270026452c1fa8e3b04c2445421d864d207639ba044c02b054209a4001802b015e01d403c80a10542) (q (ReplayFast.packedGroup 6 0xcca8d9c3af05c64262415cded19fe20ac6824deda36637b26dac0231b6916ce07185b2a43f02dc036521d81a60524089521b851a0b8c320921983ee08b290bc5230b7548560e1883ea4271bc487292118c4a0082906c401206d48161d783dea403199c3b9499583fa26528ffc30506e2210a6dac0a31b6a00f2757c0e30b6e0f62749ce9304ca3aba8fec141015600f22dac4ed0b6a17d28f9c627092a1ac2881c403214a0d0c88151f1838a0f72365c1f504b11b26364809d0d9547be15d82eca3db1b94375828721ae0c3412951eb85ca28728f3c3bb067240c2884c65b2211479622b8cfca3af171428b8540a32f07ac8cb4da39b4618328eac59f0be1474e1158648a39f14cc3784d3b831a061c69d51cda39a11bc23a8fe0a39b3ed423d8fba9d5f0984757472f809e07bc39751c998f6320422b8c7c9a9711846a551c78c32190a8e2c4bf00d940661539018a38311942388cd8a37746ec7db847d1f7546ee23984751fcd46e622e846908ce3f3a8d9c46708c611a480051a783de211a88ac2ff22294676676845919c546668938238a32f097489548658b8a2192735ce6708c639aa892d12522e937b66f6847908f63f9a6f6cfdd08fa3f826a5c45b19b934d630c86448d0b184431946818d0a1b943404c5998b237b40c58d4a98b306340c38d3498af125c3584c4780d2132a622cc4518b2310c0c48c56988b3114623818b18c931160c681871889461e1088638a30b1f6c400917f8b96182285ed0bd0a9145e628a90d0a2c3170c88d515388c61184684514f88c63f92807c5150a813a4e74982711db53c5e12e826119853bfe8078f171dfe193c78c500fa01e3fac3288feca01f195432d900e814b1a0c0528684a29b31dc1338c789c8309b413d8e409b970b8c1954c5d9b9631741368dbea27b1864341513b8e0245fc86847e38fc61ffa897c6ad0d5e19f2895c2f9108d44a637586ef040d447e07080d7033d44661a583aaa21b07ac884c3070471440e2a88114a20341ec2274e578cda390a723ce5704ca391a875c4bf21d3100c24f45b38b660f6286fd0d704a143362d3816ca14b14ac84bc4110de14256045908d88060082844c147025908f617f823ca0b713bc3548411094140f641087f0a05b094c00b809ea0571484810c7110de13fe629284309f4310847cec6130c653e6e0dd8d908a731b7429c863690ab172c42a4f9980de06827bac49709913dce3e988128ecb1d9432144b9906e1f4425c4f718e2215fa7b7c349020e0da27b6c5c30bba16a27b2c06905dd1ce602c80570e713d7e31686989e8f014c02b82f09e8b014c02b822905e13cce02c8053098d3c162e586f51e093c9e02c80550b793c7e2f285df11f53c2634a82589e0f368c30447bd8f7a1f842a04f0586820f3c73c4eab8862155a751c6bb0e4d384637683649bff08941754d6f81ca068a6abc2d5059e35ba486cd5705a63aaa457c8af0416084444748af910e083445c48798c2618d2434c58f10cb145c2a140ef80b2015448640ed81de03b443280f110d103b607680eb115d03be430887101de21e26f4c5c30e3d243629185be90eb008c01e43d59e0a3a8c43a8015012604ac099809507aa243232fc65f0de1243604b80950126022c02c80570b323ac42fa81e3197e1ad4486888102c2241a486c05900ae01546ff8e071c1638346f48e110bfe1a7c4864f05879221d2781c8210f613bce41b88110c6510f621e86a29dd3214c3934e79876e39e26a8c22305e1235e46b8d509dbb37440c58d7a91af235c6d7818b1a8d35466a88de89dab028c89d803c9d93143c2634ec38bba16aa75dce0b1cc206246bd4eb180b201548ac4ea380a6015446091e9034523060298055034121d60298055118221d475191e903413a8e46088751d2b014c02a81a29a7306340c38d389b3b13fc41847618ec215026a8cd9d031a34c246bc1870312346246ac18b1aa123060c288c10126016404a83d5012e022c02a81e311ae46f40e883cd1cc616f42ee88d49cff0c4c0fe82529cfb0c340fa827f04a539ee35e882510ae381273cc2a710721eb41cc4203840608143784e6f86a239a63788205075d39463f688010c11392e02782f70ea1390e0fa828304a538ee26d83fb0cb6110a715c84b094d38a618281b30e99389e13081eb0425389670c8ff90c0239e270cc5fd0c0a39ea709c1c1074a05f2702c6fb0e4d380606281bb013d37e627984529beb0c2c1718ddf83ee0b0a663c01d1b0640740894cab9956331c1348ee0808302fc0204cab84f2098c13b8caa9bbb14ac2bb840d0de1375e29485a09b9f184c31b4dc9895a12ac68d4dc78c2218545ba4dc1a28a16aa6dec0c701723482192c67904b100b601683248013136c34f8303015212b402f873f225a1eec2438489001200440eb8165055d36d68b0805c9b4720144224d9180ae0c5404f4d8d8d6642426c5c0e107b1360e3118d7f8e1e1bc26acc091011e1b3a67ac2f703da0b3c1544325895a0b640309109064933360488044994715b4649c1bf01b604ca63fc56718db13c4229478989d61e2262fc3a50f2d313e35183c5053e0ea219ac0bb00dd0cb619a808f065930d603481a4986313d482449bb87da26ea4d7c3bb135e0ecc57849af8e161ba4426836507660efc4ef83bd1382088c1c089ae984f0efc4f54c258c22) (ReplayFast.packedGroup 6 0x1b7c1b053698bba4ca2982d30507514d9e38786250de14d961ee90a8a6c702ec50e536195f2171c58c5033a0663db29aac6eb0dce4d52978c34b25e203541d7535f877a2a329aec0590042100c26581990aad0b161d783ab062a0b129add35b13aa172458c535b8b86173c4e9535996d6170c5b15357869640aa9aac24d0d0d4d4e1e283aca6a311dc23884651f692fde2f28bf6a69f1bb41d453458f4e203c1b093450c6d4d262919348a69b187c10d8644a6970adc17853498aa24d1e2018430a68b10540728556a68716049a249f9a68617342e789f8a68b03943ac53439766175450a5341a6822be42ea89d4a68317342e789cca67f1af492490e71c09378e1a5870b0de12ae655e8ac11bc62ae2934d26905894cf65a485c316954cee55d85c315794ce699c85c30b92280299ccbd30b9e27fa99bc34b07614cd692490e726512d9e1bf8b66a4ff103c93f49bf877e0ef44df532f8ba64cba93fd27f0b3215fa934c61f24d1302e2e285cb18154cce2c6933188421502997c5c50b962832996c40308654cae1f38608a6531af437d8724a64f145c3b0530184924c0298ec3c1263940c61ad9030a64b0ef442253238b8a172c58c53218b8a17442e58ba8a63f05741d6531d84224bb298dc0b914394bc61a583af25e205fa98cc7090de114ee0bf853b07594c5e14f82a0a5fb4bf440953158bbe1c92989c70b06f949ae30a86bd24d514de29b8644a62307546d1527b900a1fa43f086fd0a2a177c93d530fa5f2123c0bb92430b761bac37790990756192425f81a1255e3e6a986c6ed2131499e2ef9266a61716dc37847618dea1d82984c837102242c2983c3c522354abe03281a1255e068a516c38714594c164ca9234a60707440e789589ee71c3c90886f0896f12dc7b98636a12f103c84b52498c2a1af4350523fa49248fc0bb8dd7034242240d153018e1e48d2924c01b003a49224f9d301260627cc2e68a00a607173c2ea8b96a60317442e585d313ed4bfe03682eea5fb1f842a4462b882218aa97dc29d243e0bca97cc53102f616ea8c2c5df230a292a97bc5df1e0d4bd620484eb09414bce7d18f9108ae3e1a29dc17f0a754bc61a583d307514bbe1d481c102fd4bb630992eba0ee18d2974c40f01c641ec25352e78976138c2a885250a46129a972c4e30a1d4b8e3838686a5c3024425352df820a008296ec173034516a62f285a8a5b71bf42f2911aa5b31a5438d52d7894e138c26552d582020082969c09b07b94b460e8893493b70eec4ed52cf803a129a966c5df17e14b2e021829aa593207c4078f9ca58f026c09552c586160b2a961c01b003a0b2c04e84a6a543026404d92a0a5830c5495fc1c107b54af600e8114a577006c1ec52b98a56008295bc4f9188d4ad637f83cd0e4d4ace1d386f0a563076404f52af83b60452956c411094d4aae28780c70341272e1dd89caa5531c342bf52a78e1215fa952d0af0429491e3f08812a07b13bc18b92a08e871d0c36a86d70d4a40f42d7474390721d0c3f59246a54708140fb8644a5430b2c00f84a6a53f0efc4ec525f8776497a94ec6eb0dca15fa94dc1bf2533036c0bf5297818e143a94ac4ef0d9d4a4e348861925154a4634b82250c95471e34891c6a51f40cc93e52878bca4a1a946c29b05c60a62945c7070cf94a262109078a50f10fc7f640f1944a03c45f75285870e0dfc52252838d7a306a940c6bd17d92f1e2ee85df178d49fe00e8709214a0d2c095527d8a2e3db293dc5410abe115c30352798b1a1614588527780420d4c41dc52d0de120ae41d882aa15b145c8568214a4eb3db4856d0ad0a8149ce2f28bf8a4e310847e6526f870e29f2530c38714c149b604c81e4a4d710fc32e46a78c2a1af43534b8987922e22934c1f70c91499e89f895322fd4996210909ea4c7113434352618dfa446a92fc3bf13b92c5689f8b14a4bb208442d8726a4b71a4c199525986fe2dda92bc1b7013d49562c0871aa44707446d150b18842373a6d7c6f32445276e1df89da831f07440c74bcb8b0e2f2a5e7c587179d24960ea89249b5b36b41f28dae9bc71af48584de19b7237843008de2a4a71af4595439f876a0e7a911c6130e85465618b86ce93970efc1d989ca9c8f06dc0f14031838e00c2035c1af00d5390606991949aaf3904723490d9aae2432714c0351c51422e133908aa37713e4911510f804a443a397c0350e5d352e2348d4aa37346e48dd48698b8a21a2866c1b12199389e0138e26a4a303249014e01861e3802927c1bd0bed147e2e1851e907b0c0c41e50618b864182926c159008116d60e185b4a3d702ec8f5508983724222192c31b0649292e2e58a4a8b67070c2d951ed8cc647b207bc1c301ed1e0e189878291c3170c2e688e0a47f48fc037524b88621542924c2c5013a1282923c6dd0b5d49160bb85bca48705dc920c5bb0dde0eba91fc08f01220b1400f84a0a47b13d491dc317013d47e627891f8a4730844170523782ee485a91ac34b06f948ce1868256a463034c00e8721086548be0fa8254a45b1bb434150f1847643c401e522b868a0eaa8a3c27f228d48a6098906902b5489e27783170d5a1b32912c1eb04be08da11ec1ef0479309e1d98c269dbb108c6e74d3b9dba382a46acd3b11aa37ca0afc0bb02bd488e23191cc9bdb1c3c30c867c907737b441d52218182))))) (q (q (q (ReplayFast.packedGroup 6 0xaf404f53c1889a1a0291bc055002e0b12569c0c721a9157e28784c281d74e4c2af842b01d62b4c29087090b4622f49d24ad38abe10b4283923701d617bc5698b26a46f148c91b81770b7e13b485053bf8bba2c7a542c3bd15094c461de8a888abf157c29180ef246e05dc2df92e709da4c429d7c6830cfa091c367455f8abe4e4e1a2938b821e0d9a96fc5930b0e25522afc0eb26ea4e2c593855f0a0e2b4e9ca92df27261c1c8488ad2a7272bfc5908b2d09064e4a96fcb1715fe2c845968b2b0bb24b7a9cac5df0bba2c3a9c5d38b275e154438c93950c852a461de8a90a77b2bfc5908b2d276a4eee2419352a7730ef451353b7a27e2c5a9dac3bd15254ece85183ab276306ec0cf53af8dd61bbc29286c12132066496b4ffd8bba1af42418ffca75b17342e18af6a7570eac1d6805727414ea602a805707594e9e045809303ca23029d2d3a1004205cc1624e5f9cbe3e943028e629cbf17fc2fe8e5ea74739847d186011f554e861a8835300414e7630f8206a72b18742d4805325ad4b1e96384a28b5f20e43f5915f0b5e262c241896ca147067c85181a2a5af4b5c2645357899202f428740eb81d6148c0bb85bf246e13b485080ef25ce4c469ba85f6a14310b45d7c4030941157e2f78baf26e903ae075855f175f10ac2f7852120de16542a981050b46008483d80930be9168e1a8861f0de1157e07593750bdd03ae85085a301d61bdc5d7855f07764c442c3890726ad4c4698885cd108a201428086070bbe4c442e684150972368c02d81cb034201549abd35717e94c462168bb08abf10b437b855f07824e522afc5c3106220e49a987e72046120c2af8587085a239c9ab8ba68abf1774994842d11ce2f0c9ab8ba70dfa1474392855f0d7610e494950bb8b264c425d7d0a1085a168c5d790bb1829420642285df0b0e420285dc4150dee17741dd88390fd64e7428084b92176016c0e581a102ba16ac36d939f87ce446a9cec42d17894e6e4cb90b717e94e5e30a86bd189e3812850c3bb2142168c9cb86f7176230542e6937510722fd481185df2652471c609539781d613241ab80530b524e2c36086430332426c34b822aa143168c07583bb0bba170c37b8839108a408c40290a1272e4d4c994848327354c7e14f931ea737471c5e153978b861bdc41c87eb204620c43f39396a7331a4438d53978bba4dd4602851d22be44fc0ae83c5260a0eac5bd86ef214e15442cd89a6a143428426484f90c0e16042a885590dd61bbc0cc90990d814e562ee8ab70906141c9c9c5011fe54e4638782490c321a4c33f52df89064cd28a0c70f2281168e2d18c0c8b531bac30f861d25be155a2d1c5a30b5230729abc42b0a424dcc2ca8721020a4d5c384802106a21bc29abc61f0c3244022d4c42d26ad168e60e80eb0b4616a41e08adc8b531bdc2d4538f8e16166c38d45a99772120c2e3937510722ff43f585a88b471bdc1dd85a309914c36321930d0c9538d6274850e8b474dd48e38bfd0d924a0c60d85e5266a4ca442b88250b4638d40cc938b8ab2155c38c882ea6af2b745dc84830b8e4d5a9bac5210b2a15429b6c6830cfe4d76279844c81d7016407584ed0b6a17d4973c099039242a25d6c37f16912b4e30c8691271503c61e2930481d703ac2409237212203c45d6937325ce128c277929326ba2b1c9b68ad2a6bb177499a8ae4975b03c491b909101d61bdc24083c126e64b9c25184ef25264d4c5d685cd106e20849248c12975b2e849b68baca5cf10b49ae86430e324b9c2a88559099606649ba53538b8620e43f588371042177428f8f6d02ba1b7436d86a522360a7c9a9538da0464cfc89f8c0281e303c4075535d8dd64d72078c0f115b94e2e949868309de0c6c36740f1890248dc07893568b5314742d4535787821bdc41c87eb106e20846069249183618649ab938986fe2dc29abc34b0e1e4d5c3788bfd0a2616a2078d237212212040785387885a471a9c2c42d1067166c419538387122662078d237181a171c5dc842d238e306c99a85e526e62ff2075c0eb0c062fbc0788c1c9adf1bdc41888370f4e1e6c1b082e100b635ba9c0c59926f31a548324603890203ac60e8bef0b96180a947c6890e35180e37b8ae726f20f040bb8dd7107216ec60290230dde180c89f49c58e0e05dc6eb92430926123c2dd8995232a1bac93140f1938a120437b80f1251d4dfe34b871aa6fb16342a451858712269a0c7c583230903c62e586f701e2289441888450fba1dbc5258c05109605740c7537ba4864c3c91f53798dee2b9c1e0928ea60b0d2c3859304a51f2f645f7928f18292f662e585c317b14dd637586ef24274264324503380420d4490940eba06648dc29185bb02ba30744e280eb14494a9e1089078a067424460e9033182a4a9c37b84810776170c9ba50338902305428986f70b860eec8195377880612929bad0330a3a30129b9c521254d4dc638c8642a6bb10b42ab86ed0c3e104416284a701aa026c271935d02fd4d0e7e48fdf08ba33f25d7c5cd0b862eba419c10b0ab11f06811883281d7173c37b88450ede063c9a185cf0dee21143b781d1031e3c1c07280eb0bbe1d643e0859b131527161e183c11389063e2e7818ea447173c91152cd8bba4b325d5c5cd0b862eaa9b7c3cd227d28ae108820f14554a9e2ca92a6a6db177c99a536b8f4e) (ReplayFast.packedGroup 6 0x484c1a58ae88fdf03ac9908345218a4c3492a85ef0b3a05743f753a583aa3c1a3f7c58d0bba3b0c80587ef0fda1f7440093ef23ad2b6e28b841d26d242b43b08483077a2b6a9b4c5850b222612986c34501d649540b9923727be459498649778b0e164c4bb530d885e40d432351658a56459295ac5dd2175169625480eb089616941a2925502de05cc862872d025a459638493df0de116b62c685ad213d42fe1de8ac68b4b2c9c25485a516061bd49de45a589524c84586858d0b49112e1ab844aa1771074280858d16cb42fc8eb4b458fde1f748eb4a61a7762f6a47dcbc517624da45e1469d82ee23ea2d8c5012175112e07585b1089605dc9f293e888970eec2d8869d01d629845a28707089645949908b6523cf0dfc5b44b658dee21143f9882510ae4c349a9815d0906479c5cf4b4594c216c434e8b65168949569ed93fe968b1bdc92a80eb2642209442b8b4518261af495a8b68968b4d4c2ee84832652213c5a2525581d60d2ca00815d264220e440d9255189e304a92ac8450fe6209442b93530bba3b0c241932917352d9653085b10d3a495407593e502ba01549c493c708524e949d086f71072206c1bf8c4f16c94f1e37b85c3104a211442b87f30b861774761932925024ad45a7525594c216c492a869ca7134f74321525586964f9c0ae92370dee03ac9c493a51072206c9e393dd0e16190c6f184150a2649543b053c7989e2f5a9d2c0eb0b962f6a9c4c34b246e170c2ee88450fe64f742d585131bc54c369a98ec30bba120c4278b3e94c316c4530869ca3cf479c98651658e0e18649f286450c863b240b7842927ae4e948b281f51ea619fa225c70701d6112c30c8de301d61cb2225c34b246e1864322864308524f1c9eb93c9274a45940fa83d108952986530837f16f5298637b834b27ce0574075881d97b221143f9938917dd16c61dd869701d616c440e817726f649a49ed93d30f321bbc2df84ed0942100c6198648903b1a5ca029284900f502ca0145b194c21a5c34e80eb1d924f2c0bb930f27b64f4c619864908524e842d88799875e201c1d545b182ee4f4c2eb93db0e321a44364869701d60d2c6f183af0756426428985290b620a7c1e2864918da17dc20a84e7098e016c3cc85cb0b1a1d823cccab925021cac42b8799103a0b84351820b0c2a297a9e5d40527f23b2434b93db1866192421493cb27420ebc18a91f0a7f31a747648a610d221a5c075815d27f21bb41a8822b0c9210a49d0540594c21a4434b869d01d60d2c9fc815d27b650129fcd3f90dee502e2e58839103621143f98c4f1d86304a9fcc6f727f2500e41c881b189e2fb29fcc5c3070e2962530c69d0dee03ac53093f926f6175c9349403104a17342e58b9ca807215ca05526982ee49a29fcca610d3a1bdc0759321104a2fbc9fc815d24d2500aa03c01b27b1500ea0383cd16f549a6075834b24d1298634b869d0dee03ac530940302ee4c3c2eb94098b96209442b94092817213c5bd5409a7b6172c1a58de32132144c324858d082a1d82a01c69d01d61a5c53085cb0dee500c0ae93db18661924a02842927960f14412940790ae2dec86385dd182950161a582c51bc6006c00f93d9024a14caa01c6f727f3172c42287f30b964e267618c1491f71bbc29893d88d3b23ec1dd869d0dee30749fc9388a8034f6c1a593ffa1320b149f58646a7134f9c1a59388a7d34f6c9f453f981d61a449fc88251072215c40d93ff26f6175c9948c1aa7ff30345dc8c1b090649229fcc0eb17c62fe62e88bb891f71a749f2869d0dee0eec47d8c1d104a215c9ed86970d2230cc941864908524f2c1e28e05183523ee34e80eb183a4fe447d930f0bae4f945fc88faa7cb3b249f24bf997f21a5c94253fd89264e825fcd3db0696378c1d783ab27ce144c294829f078a1a44941872b10ae216440e87e70d461b6430a8bf90b0a158247dc5c511f64ff49f24bfb8b0a2fea951c30b07511a769ff93f90d3a30728f3c41524aa4c9a34ec3bb0dee05dc42287f3104a215c0ae8c0d0a2e08542d585e517fa4a8c5b886ff256a1a748f352a38e1201549ee81771072206c1a58de3189e14ac60d93a50d220934951867f07520c7422553ff82ee4fe42e28c0ca7fb1a5c1c38a6ea7f71a5c3488719065a1b247bf53f981d62f8a9fbc6ff0e494fd641288570e494fce42b872aa7e313b42505269a4d20eba9bdc17726f616f29f4c7650e5a16fa9dfc4f90bae181a627ce7b0d7a18546275321a6424fa22d2c517083a14049f891d709061f6c9df85a4a7e31074280854109661f443ef52758a2e120c2c6841d24e94fbe2368606a4273b0c993815d082a4f6c9095269858a007c15e842f24d14fb60cf81a3017201ba9f5c01f085d4fa69f485cd0b862e529f4cb970b8e2f4a9f3d3db213219126bfc6191afd3b0e28b8ec2a7cb4f6c32186450852426c9d253e3885219229ebc69327ae1912225c70d0d0619fc848844b197d45968b2822b27c30d441d453df80aa4f7630f861d27494f6e376861f05894f2e1d593cb06a24e929ecc11527654f5e10d93a4a7ab118c7b453d381264b9a9e8c4e7091e130a987d30f24894f3e27685f69d93014c02c808b012e3b229e6c5150ec14f2e02a93aaa15b171485653c9a5464e92744d0011d12180480553c7a74a006c29985a2a78b4e841d453c3840e)) (q (ReplayFast.packedGroup 6 0x67c20a871b029a016c3448293102a0eec51686f31f3a4ad440585c3204644fc563498789fe0af44298987078a0eac1d686ef066e0a7c4ad83bb079a292c5508a99842235ba525c5cb2679261e27f85ef057a214c37980eb07762a644c38a4b06fe2d9c5ae85c324c12a6627f8a91163e1bbc4ad8abb0b86446c37e86ff15312aee5488ac715761bf42e5911a963f2a443cc81d9033e042c5d186f922362c562e5933a952317748da498790a60eec37990c50422261c377833706a208c45258ebf07423aa41bf8a910b864d4c412869f27e52a4630986f316aa1bf489f911b10b2172c9a28bac949717742ef837f16a9261e10883bb0de60ebc3cc829f03b2068402d82e106fe1e7c6f48b6890a71bcc862885306961c2c9828ba3078a20cc2cd8a4b082a1c6c3448f9d1016408c9db4853a18a2f34862885292b7042c49dc59b0aa50af6075893b09fe0af41a5834512b64e9c1a88987078a0eb485489950616023c04c81e5034208c458a493b963e0af41a2834b274e0d440758231152202640468331008624ec1498f090539260e2ee85df13052a469b2808f00862f941d6899506162a425f2c319061e2a4258fc2bd068a0d2c58f8bcd879a2bb258fc4ff057a0d14429c6f315260ef45908853276d2c560738a91852624ea15ec2bd07560f1484c84ff01d62a44385907d130d2a4615e93b307560f14162801b09fe03ac5d1810f179a261e4ad86f707762a4496685c3130d0af61d582c5075e081458f8de30f32180c38382bd011a0cc437983c5132a426427f85ef17ca41f40218b150e260a5c49d4e69a4ba2c2a5f2cb1f0e2a180a49dc38906fe0e1c49d4b1f89fe0eac9d982c5003e006c299854d163e2f361e9812c963f0b1400f84ff0f32023404d850f094e130a58ac6c925be4e54525925320192c2e30986a2957346549314987a4c2261a548c3891321292e58f8b151522214e2e1885289ff05dc27f881f0e123ac46eb85290bda17ac2df860309420d141a5835308064d949f69375011e04544e2c06f028e068240fc17725da1bbc29883af27da48fc9e985f7012201bc84481a089ff05dc27f87091d6214a42df84932742180e73482c489ff05dc07592690a4614bc21984ff27a64f442fb44ff82ee49a437785230a624c3c86292af07560f141d7829f0a2603ac2de8481138a123c9138f9b033e0684072805b0c0613fc5f2858d179913fe0bb85bd01ca1d7c24082a1103e1f7427f8ab90b96292c6d783bb26212ae615088230f3e2c2c1dd9239157113fe07281770b7a160427f4be5979a172c2a1938d0fb12f3699f8be489ff12041508bcd103e172c27f46038c062cb25e6c48117de0a84410885b227e4cfc5e6530f82ee49a4986c6ef213214c4291907d27b148fe0bb923f0b794bb60bb85a10b7e4f4c9e752b5a0ee3e7240ac3c10422461c170879f10292c2e585933f16111a76291869ca4d305dc2df85a1091e4f4c2fb52558b96170c5ed52478b96170c5ea4b038b96170c581521386fe4d628e9c3891341256e575838312b54596a0382c495a30ef45684987930e0e0c5ac50ad89de425c253501f8d1630927e2c37f16853f061de8f069da3120c21191d7215a1f7c0ae8821262e0eba6c0ca5d071625ea587c98307122c3a542c3bb15092e8e16283af00362e8a61fc08908a92e8e00f853304052ace37992ec9477491c31c454181ca16042a1444b883a3f1c7e084ad1b0103ae2a0844b01d62acc5864541889615045598b268a831bd42a08177089603ac51d8ab317464c3c2eb8a91281130ce04885f69477172c37a854102ee4f6c2258ab317464f9434887190d2e1b24619858d0c92494c21493fb1da24eac13783c5277239ec51d4ba3956615040bb93db01d64dec9e992690f321bbc374835106a616fc27684a10bee100c9f681150b321c6c34b91d2956715040bb8ab2972f14ac81a4b958136143257bc22720f92bce53b838b132d2b6e1de858f2749298627684a291f7089c323481d8a561bc2403c15d078a48aa3f7c415098516960ae85a48c7b4e7c78345418a821a4434b844b01d618f438c8b27161a2cb419686c924a616347bf8a93064228f231ec541068a1fbc389836506ce18f411086412132066437892e909911fbe07587ef17c61fbc60687ef183a15043f7869125062ee43f780eb156605749908345218a150434886c915b6120c20e9165094a10bc7e247ef8a82141c07586910fde1b245f79281173e140461e901f14c11fbe0758ab302ba4c841a285410d221bd43f7880710391fbe07585410d224c84559815d11f61fbc1de8ab08fdf03ac2a08691068a4c84559815d11f605cc91b841d0a0216b485f91650fdd23ee95a8ec30fe6217447d4ab3868a169684c907c8a83112c2d28ec9271210a45598b270b4a3b249c484291566112c0758b0d0b4a3b249c48429156610542258b210b96145c2c685410fb21fac761815d27c92ace9e48345075e05cc3f7d03520f916962d2844b01d64c843f78af9172e2acc5d48345261a1bd428b83bd24aa2e8c41c815d0bca2ba63f585aa8fdf03ac99085a508961fbc5568b9515e61774862930d12ee0ef44b585ef0b3a075461f8f068fdf03ac99085a508961bd43f78af715620ef4986858d108a49ec5d047ef8dea03ac99085a5089616343f78a850bba20e481187eb109e) (q (ReplayFast.packedGroup 6 0xce48628b26867305dc98692ec86470ce4382882885bb165439042bd92ba1ca2078cb0b21ce1caa02fc0eb09fe017c15e80f105ba30441918bbf184212149dd432385ba30445d590c521860c8c19f86f50dae2f9c4bd848303aa3db43f685011002418219fd3bb0b62267a191c9711732164c2ee81d50dea3c1a16ecbab07762b441de8a8f156a2b7c8619275157d03c627f80eb00be0af45d582dd064603c4966833f084a121637b8b28884b20949dd885717fe213c525913e867f2e9457d86fd0dee446c1e283cd260a2d0a078c0eb09fe017c15e8bab05ba17bc1918345259a0cfc07886f5084a4e2c5f344258dae120c99a8f6d18721fcc252840f082221743788de3109e1c1c5b940f181d613fc02f82bd17560b7419190c5259a0cfc2d280f0867f43141a28ba512e207542c48f070dea4e2c5cc432397e24b3437e832316361bdc88d83c5079a4c145b14323868a43144c881d50b123c1c37a938b17a90b7615e80eb07760b74170c3bd151d0b7607584ff057a2b4402f90c5077a2ad456f85af129d0af602f84ff0de60af417082dd06460cfc9dd85c30de6209442b85dd109e4ef45bd812523090cfe5e28ab70b861bcc3848aff263a0e243448975067b166438d42dd8b861bcc16e85dd06464eec4128857109e30142e186f3104a215c89f83c5260a2dea191c3bb27790b762e185dd0de62a144128857109e2e9c16e8b4685c313fc58f82bd0de6017c27f8bb10b9a0b845488ac715161bf41dd911b078a0f349828a9a85c32ec42e686f3077a28b44128857102a0cf419f9305078a44fc58742bd8de6017c862832305c2430c2ee8425057a1b6c24293ba8db7170c85d897e857b17742e183450de616c41de82bd21762b0a15ec2bd158916c62e185b0884b170c212894912d60ef428b858d08421d82212c5c30de607542c98f070c120ef44008aad0fb6145c99842e1a18a1bcc21282e101e212161de895081e317742e188252776215c4c5884f227e03c44b242e18bba170c0ea85a5077a16bc565851d05c216248538609090a2a7a2d7c1d50bba120c56685c30b12394480945a583aa17742e18f070b124eec60244258bba170c862842512da252437e851d077a16bc403911a884b17742e181d5084a2abc28e82e10b12429c3048a97090b1f043ff442583aa0ef47838589174d0c8e27f8c15064613fc3798af2864743141a286f300be13fc19185cd06ca42640ae86db15a90cfe4b18b55153607542c48fc0867b0f3437f884f223621741de90bf100a43244a5432397422ac44b785df077a07542c48f0727164c82170c6fd0bba1f943f487ed10ba457c403872885bb03c489f42bd8b1e3b4202fc4ff01d60af402f8c1115c217742e183bd05ba2ca437b882510ae213c5bb8389024a268216ed0c5218626845f481d50dea2d6202fc2bd095213fc58f85a515b6017c596837f024a2dea02fd0b70b3217742e186f30e12214c02f8a930776209442b884f024a2a8202fc6130bba170c3798185077a4c94412871f106e4d4c55d87f310ae1e7c4088051090a1a7c761884f02ba049457688cb04222a646e782dd05c20cfc19e8425064645ec02f48538de62c344298ac495b7169427f82bd163e17742e186f315b62cb457389a7078207545b34adb89fe0af458f85a5274e17742e186f315b62da44a88a9303aa163c1dd8f0696d314d430985dd0b861bcc1de9325104a4d4c55d87f310ae1a7c761884f02ba459419b834b15322bb256dc5dd0b861bcc56d8951152607541dd8b678b263c1a56dc5dd0b861bcc38483bd104a20dc42b8811265221a4290859526ea1c840828415084e373c8198211165521a658683891301169627f82bd163e17742e18345218a430c2d2895110d22b122d2c2bd2186431427f8b1f0bba170c37985a5134e2b6c5f74b598b1e3c1a2d2c2bd218643141a284ff163e17742e186f30e120ef499288250fe6215c9948b590b4a3b0a5acc3bd13022fb40ea838b1e0e298c2c092d8963f1bcc384855b15aa30545798b210712265c9cd859924aa214a579cad5077a241c3848345218a430c92a8af31072206c1b28367189e47446098089214a14ac8728623082521a60ea858f22fe20043ed87ed10d23b0c072815d27652aee2ee85c3104a20e442b87eb10361cac76186a3078a4c7a429d28f26390af615e815d09fe03ac42992cd1822300437e915f0fe62174427872901e22dda525c3c5260a2dd2429c2bd02ba13fc3798853218a205451685c314961fcc4228a7187764ed2525c5c322be3b0c8138bd10a26256a516c815218a1bcc56a8b21182a2fd41de82110c261bf41bf8b69260a0f1488d913f24aa215c419880d082a18da429c2bd02ba13fc4298a91159a2b544a8915f0b8607542c48e5090a71bcc15e815d09fe1b6c2e19255132e4e4c1c48b208f831f0498246db877a209441c88570fd62054427885322be409c5af86db130f4c1c9824853932e2fd40ea85891e0d20562ee85df17e90af607584ff102a0af48628b290776214c37b83bb259a0d2c3859305075e42645d183c507a2265408590b90662067c0a68293130e170c1c38a70930f446c37e8c0090a71bdc96688532426446c1e68b7690a71bf437f8b58902b0af427f8853130e0d2c3859305075e42645d183c507a20a7c4ca810b1066166c85c83310346) (ReplayFast.packedGroup 6 0x1c3441d4d6d80aa015c1d74bf597ea3e1a486d2bb05850b664868f1b1ace0b6474f4d5b80b24232655c1c90755313e6278f211ae60b547594c4f989e0b3c16c8d6c989f356c1698ea6952b0f341e48a9498730f241cd4be58ade2f9260ad159241e16f2195c08b012a0caa609c61d0852190a5ffc10302ea068a5facfcd0e463f424e2c17513892f96294902092db25b49e04bd386160c443594b95811a2e525e6c1bf02592f1e0fc822a978b06fc06d812a975b006c1154bab813a0b0a5d2c31505952e8e34f82a89743103c24f4b99838a037c95c8132972f043c2ab86ef06cd2dd61be81c50259074e30d81d296c72d8c56c8b9696e70c641294b69a79e16fa5b3c49309852d8e1a1902096c333047b0845d1ecd2d6622d8ce8968714c40ba8b4316ab4fc42df4b438b7216ec250817520f52cce2f681710b752c7e3878b1b8ade1bc2587cacb10992c2e2008aca95f70f348bb4af39eaa3af41678f2a95d3037c3784adf811e02341ed4adb9fd6454c8024ad98e2220ea56ace110c892b46081802095970d1c1a48020957710ac55d456f869a2b2a2b2c56f0aca1bc20e9c1d30d652b2e1a780208a13139c2844ac99eb233541328eec958f065c0cc815a9577043c55d4ac383aa2af62e685010c1926165e38984873b0f241d9872922b60e7255dcf6f06d20d1c010452d8e2214b41a786f0957316342c38b00956f14742f290d0956b407401081050aa52ac60d281a303b20f62557c069098d2a7e084836a953b1bbc1be439f8dee0e7a54dc3c9079a2cca54cc04305252a5e1f283e71ca5263e1e49016930b2f242f28bd29307260c4c785e5130925de2c6897695232a441f283f11cc52a467ab83e71ca92a3e5f1858517f92a160b885be94cb32ac13e827904d6326a4cac70b1329292e06b80d90de128b6048809b03c926561a7837c930f076c9584155834205540d14725837a070c0d041d38c361c94322821f044a190c35b840309de01644ca8987145a186c38386c70de2008406b911f01c2068c2dd81bd03a528b630d86b70e4a190c3228225043e2654201898709de01643688099004205d42dd85f70e121bc406b833d2145265620184ef00b2127c8758f6506220ccc0628021186a03540d047258c361adc27789950c82471c30d86b709de1b4410f861b0d6e13bc02c86bb01320c44392849d004214c438980dd0de11c967b286410452089430d86b70eee411c24f85f5003a103c51687191ee215449908a4b0e4a2054532838714a929961c38a772176298a392c38714b629bc53385170bca16143924a4b94962c824c5c5011315292e9908b27161a2bfc40a90ba945b087c11483550e261bc24e2c5310b752656178864505da018c188925b2091261e02c853100411dde30d82bb0d66261c0bb9241075a0c740e48776931710742c68fc685430f3415049878c360aec35986b709de265424f840f0806190c4c3904713161ba48e387190da2477404c83ad0bea15fc64949958c360aec35b80590d6601a47b2849505e20c44112821f0666031401081730341262e1d783a902de3d4a4c3c2bb0696360c8ee83a892ff1684922852f094125ee1e092a692df108495a496d8e1a19fa4b2c1630afd258e120912892bb05dc2df494f8a9a4b5a4a4c08f011a0f72465c40108a1214e28b851517e920a628a8a6490470c3c1ee481f8e1e19fa403d1bf06c91f9629590a508251f061908eb28f4b2ba441c47258dfa15843924323879a0c8a3cfc70d0de21cc631192108e0b189412186828db7109c2ab46d7803e08b22b0d1430ac11a7607284150ab116c61ee831d06321a022d5c42325fa3b722a0c52b1b050a862e585dd1d86451486340f1a5922c2a075d0950995017e02f80eb182e03c402f8c1c81e3017c56e854100be13fc15080f1164e16ac5f190b70b4916ae10885ab181916be2ca871a8b5717142d54541854203c402f85af218643141a287090de630344ce8be30b8a145c41c883110361f746278c1b0a820e2c53d45418d2a0d9c2a0871a8b5f0ef456e45ab8de64c2229fc6130de61454398880b0f4a373c29f836086471bf428e85e51b821ca2150c05f054203c41918425260a0f146068b2715ba08445fe86fd0bca1ca442b880d1b9e105441985a58712267227fc3bb26bd0c8e15080f10c261bcc02f832309fe0d2c212432380be2a345678abd15920eec2f283230b8a1bf44c344ff80be03c415084250e162e8c0ae85a509fe30322d2c6f3264a1fcc6068be30a2e16ac2f28bfc85430d149c580f100be16941508adc8b4b0d14862870b260a0f4c5d181730259162614184858b3a1c6a150c05f01e2431424282a109ff17145f14485877a1bcc41c902316e230345fe85e5109d10965b8833f86fe2c9a19cca530b8e29ba191ca8d159e2a7456483bb0b8a145c191883085432d841c1898e81e303c46eb852902ee1c243018353069617ac2f691bd1d624d94047812b0a5205dc38486031d624ff44e293ec81e303c429192ec81e30ce41ab817700be4bb440f86eb0dde14c491b83ab075e0b1484c83c5053e265418a92af05424d949e1848f248a175c27a84f126aa4a0c07842a182ee4bb437783af132a0a7c1d583c5246e0ce41ab869d0a5e1bac373805f0776026c0ec92e7157206842de805b09020a84411879f24724cfc56c433980be)))) (q (q (ReplayFast.packedGroup 6 0x2a40168ea09a93015c79e84611e9532be9b29316814f015402c8097012a1b3412d808b00a6012402b8ec90a1a246c6a48caf1dc200247718d89006e195426b8dfd1aca3c6405382d303621e826c4c053009201547808e211b123fb401a80a705a606c426c87a08013015c65780591a92014c02a86510c9e00246fb4caf9dae19443278ed285b3015c657828105b13b5e79e86551dad36867fe8da10b614eee32a8cee9b430254045805300ae36841984d41831635029dbd3ad0b621a246f69365012e0254367522d812a022c1984ffd812a022c1994da1844a0bc262ccc591b413dae367929285b3014c02b82d89bff014c02b8dfe9dc73b8c32a8f6a8b6316c49d6491f8dd248b2481cec90d92247a2d8c5b111b21c2c04b80950126016402b80550d1232fc8de86b50b7a240c764891f9236239c02c8911123e3ff44834903849232da46cc08b008916c62d8891b276e16c4481864f0d16025c04a809311b20f6c1e486d119ad4ede9d693b5869635b29d6c09501260f541ee93a8a66f016402b86b6996f025c04a80a4996b016402a85bd012e024c02c8055237916c665a8689012616c404b80950e1e0de40524cb5996a006402a93ab07a932d63838097012a024c045805900a6015c00b80550d124cdc9d98739197e46f419982ef045a4eb46578cb50e4632da9d9c2490d061bb41be475580ae01543aa53ad80a6015c1759317914a247c15388de920701546358057196201646728097012a024c65f91bd0b7a33bc35a93170d3e240a9d1c7892076131a9cdc223153d4e36178919105e54e2e00e852f260b16fc98285b893df173c2e58a0293d727bc2e485c513d527be4f785d317014e26213849309914dee30d801d05760d4c1ff91e1075e13bc0bd849ea6cb015c02c91e0a6c30aec8f7935f85e24d6605d806ca6ab187c10f86c0a6a7088c1765245a48a41f299ec6870ebe1ac2591c31d0d652b5e27791dc945728e4591820d1519082e5158ad7041629e2876d0ed0c654ce639a803c89831304036533584b20a4a998c6111de54a6694c8798a65f02ec0d2530b8c421aca922c2bb058208b290ac32905e5159e2b3875ea177148c2a990ab8b7e48542dc5021856e0eba7edc2250c893d8e2378f629e1710b42a84ef9a042008276dc4972489357e27a84ed02d132ae0e18caa974314a45d040099df63c0476d80091abd3b8618182ff05ee3b8a2b0c6fd0ac21ca275bd00f0a2a42aa74ed30b075d383602b8317217534b60d481ad0356383254ec18d030e34b213cc6e7153909d6272845284d73a7413c827504d63a4274ece9d04be09bc7704e9d9d6e098c74e4deb883e18ca6dcc6f50ba620926a4cd491df2193c7854d498caa19447ed4d339a66062c0c38d489a6734cc0c68dea9b43368468e4d9b9b36344a0dac6cf036a1b426d3cd231b4e06246dc4dab9b3e06246d84da19b6606246d04d9b9b3606246d54d6384ca358a986c02726194c9e18e86cea63f006c088405d803210c2011c02300b94c7610182c2a62f33ac2d38ce4a623167c0bf530f880e10c2986c27100794c2606f8132a60f12042dc5305838605f2976c04f009a34ba973c63f04614b66893910ca593007421852bb803e00741aa90e4942f190c1174933942e07544994e5f9cbe4e8a958c6190d221912189c1fd06260942957c0d3229204aa851d0a30372067a5e6c0db17994a9e05f81e4a4fb13ac2048454a4db0a140225269801a004442352618bbe24b60ea81d1125949761889181209147b68f68e7d0c911cfe30c873ea4b7039c149524181a604ba91fc10d06d51d6e2ec875aa473173c78352379596008407f8366a44f188c2248682a25b043c867510584121e8a42dc6eb0b7616fc20893f0903340742a847bb9032216a39fc6930c8912b611387a2857f12742dc42aba756036c01042a9857e0acc02f4061836e0154063910480131a7c17e84db095a00241698007000a121c154916f0f99002625682d30d3e0bf405a84db0012018439f912d0f760aac0b08488a42706640bf5211a1ae0952442c05700a60bac44251a1818607248d04205858e0b0c10286b08a13030c28451d18d5a46523e2c7db0f8946d631083fea2bf05848af518588ba3f2a8bdc3ff05764d3a8bbd0cf045d459603484c8a2b74cbc99c49bf877626fa81ec6ad207942260699088998f007c6635103881e440a8acc6f31e0d44960559124a223196c71d91110475450e0a58bc492a7181c4a98728a23f1bcc41250e7a13a044a864c22306c942fe1a48366a177031c89b50b9841218e2854c22320f9429e0e885cf0c1142562ee90c6a11b026404d86ce95ab089c56a508780a601642644b59a372337c5ac8d048b5b172c2d650218ade2b6280bc0b700dd404e9d693609f83187421586429edb41740d24a97952e3d541f88e609ecf192c322861d085d3d662e293269eaf09041034f2182420f6a33bc6770de125861e489609e371c3c3414f098a46149c1ec4edd89fa06ec0e081a09da33a5408593a69d87187c10f86449d7f023c9364ea9836e0f62753c1a101aa045274fc17501fa068a731c34f07b139567588b430041394e0108173275539462958412903b1c4440e4e118bbe421a0cac1951bd348ac6ebc1bb0f312d165a2927c9b830d0c6c14a8387662a0a6b9c483267d35be21684ca9077) (q (ReplayFast.packedGroup 6 0x136c68e8d250ace347a1f4c3e91a1d1ede2348d1c8cb32b6422643e987d2345a2bac009013e364417a8319061e34546898d1703de196411c878d0f6e11ec3ea8d210d3e15d468f53df89e611529eec00905ea469468e926d27b711a462153d987ce34628d7c0c5235d14ce1bb86f121ca037c80e8532a2d70a248b553d78512118469353d3a39625b2936c0c124d94f461448044a79711d422784011a35196600486550ca2347432c8d28904f34a404e8449104d4f2612d8265008a310a9e3d0591a494f0623c8c42a77b06ac9ddc3791a31473633c91cca76f0de409993ad81ba2ba2130c1ed05fe098411c53398182310c064931788c6348296cc4cf09a2134c68f8d1d1a4a0f8c93e52238ab604ca8edcee11a1d473668e8669234f11a469351a183921ab48ccc5bf0bf1464e34d82caa2d719b4666844ea29b030404f512b81923ff469050f19a2e09dc0e580390196056c09a80a1011e47f498680051a223634320912b1a2607d4141917704a11e8602783010e9901ee3d08c43099a049403d8d2109a23474845d1731ffb11bc68d407b8f42310c03d8087099a049409081351fda347426e85f71a493fb61b6917304ea113468d864d0e1e022401483771a2609a48784f3988ce348a78ec2f905fe345c8c98d148f4304940a68f391a423c7468c837506f63fb468e84df0f420c746944fed811240da79cc12509a2133c68e875f1a3d3c761f38d0e9e33053c8b54f01a1ca0082771c1a7035234340a8856901b604b271fc3a515bd371671f8d0f08c23712770ce3f1b7936fe6df8d0e9daf07d414082528f4313743d08d249da738fc6904ea188ca349a71fc46308be310c82e8d229c4302341994dff806a1d4c42387cf0022122a6fec04f234d36360d381ad1b1a3492000c23b108643ec00093388eaf1d5c0618d2708ca37de0218de782a2348a6edc26704ba09946938d11188637543ab8d209bab118469384631886413c05f896c98bf02c40d6800a8f43135c2688d1f1a4201648d0400b8ca2099c17c82c5009e01340058d151a1a422c11c83a5062a0b343c682c70f6e1e5e34d86c2858b0be401a88470ea21e840f481ef0ff60b3468a86c318be1e5c34d83a1058915d620484eb0ca21aec13382f91b22345488a878d0f6e1b0c34d92f50976346c23a8575188537261f28d189b4f07146d381310ad2348c22f84671a4240e46214da79b4e310c0a8814d1a46343c2328dc59a4e01dc6dfc3f11a2d369e0e2846708c6348c6908d8d8ad2483a167d05104be344205ac1ef016a34741319108816b07bc183904f1a220974167823920e619341b687891a3e1a7c05a8d21207600748ed896d87e2343a413cda1089915d669490370af234942ba87f78e4634622bacd29206e15e469284e10ada348c81d864d0aea156c27280c3038a364468a8303104e167c4b6866d0eae41fc6898d1106ea03740f791db1a1e06b42ff85e904be46643fb496d9a52071406184e51b22345418190370af23494270856d1a4640ec3268d270012027c18c830f1a2625b468b81ef0c42099c11c878d0f6e1b0c34f8d1f25ea12ec2388d1a904f34a40e280c309ca364468a8303206e15e469284e1207619344138d270012027c18c830f1a2625b468b81ef0c42099c25382391a3e1e3434f87b70fa9209e69481c5018613946c88d15060640dc2bc8d2509c240ec326866d0eae19846898d111b1a347c34f86c304be4b644134da18af219963918d248cbf199432f4d8980c606926bac553216a20fa6b1cd6319be118c7e34d6388ae117467d4d5d8c0a17f471f4b398226433a59bc3cd07922cda2bbc3cd07922ce22b5c56b0ac61bc21f1c5710aee435a05ac0b507c51b2e12b86cb053915f62be86f09aaf19e46fc44b19b923752257c4b11bb612bc69044b1896212ac68f4c55877e488a625c3af03820ea2624cc551aae312c1338c489aaf09b413d8d5c98ab35d46b18c5498c7355c8a68c869243318c4904d6987920f3459a4d658b96173c4d94c6383aa073c4dc4921928207444904c5d8bea32d404f402d98ba00b463182651b89316e070817c805b00b41338c5a90a321448eb4d5188c6115c6714d4988da3f726a2c5990bdd32de35684c699631d9421b4caf803e10ca44cccfd08d23f7a1dbc10f1d29029e05388ab076e2262656c1091d29240e02980571aa1235646a8da6913b10b484340a7876a0f0444e40098012006400a8017014e4402440c1891101029e04b801900121134344856d20c900b6136827b1b7d00260048097012a024c02c805700aa1b448de86b50b7a240a004c0090eaa029c344802d04920f520eec249053500260ee800891b332fc35a41dd8d12077404b808b00324eb4452859b0a1e3b24217886083bb4e9c0ee48618d1211a48e641dd8126022c0ee8860914b1c2c38d4861802a0444029805510c211a462c486190e20e2443040a7814e00222d8c0950116014c02b850d86660bba16ccd450316379a054c095012635b41ed40a784fa2252016c707196d00269db802d1b4216c446c8097012a4d943668ec9002e025412980970116143448d8009277632b2016cda1276e4eb42d880970126016402a91bd276a246c9b28dff00b23b2445280970116143404a809307b6029c366825b00a6015c65782d91a92193c1848cb11e723c746b48f370502) (ReplayFast.packedGroup 6 0x196c36143e9899a0074245848907f212a42188d1a85ef1334066801b09e613d42778d1d1a4a347c2d390cd07f60bda180c0371a2600d406d8d0d009a037400980cd00360f140d7830106060fa487f85f9099a13cc27a84ef0ea634746928d1f0f9e169c86683fb072a106c24545f987d243fc180830301b634340d783c5006e344c02680df01ba004c00a801b27ce196432682ad0cbe347469386650cf2345418485f90d361ab46928d1f09ba169c6ff4679835e004c066801d03de0e546fe911502da135c3c2859f1a3e445c253869b055d19969f3826704da345c8a68c428bf30c2435586ad0de216fc2bd85f88cb31b44180457da7be4f442be44d18af24f7a1f4c3010606036c68681af006e344c01a804d01be0374009801d0e9e196469283e909a2133c68e8d1f0af20ab493e43e9803a037406f830101b634340d7804d002600dc689803506061d3c00a93e7099a027c32c8d251a4236f48d183e88cb3137468e82ad0ee50c0e00a93e701424fe404f84e91a410c0600a93e71a520c0c05093f90602027a20dc69b06123452181cd2901b634340d780371a2600d40268013060619643a8874d0e661efc20d855b1b42347432d84430022463a20dc665006e344c01a80db1a1a013400981af0cb21d44399801d0836347432d837123fe48946ed82691a22345c8288c428cb3138426f84db1a4a347468f857924f90c0e69480371a2600d406d801d0c9a1964386870f060619e426a84df1a4240dc68e46799a5234340d7804d00261d3c87f87231a4a357c0d780cd27ce17e42cf83c902d90c0e06d8d0d078a00dc68980dd0026006c1848d1506e20c0a32ccd2901b634340d783c5006e344c01a804d01be037400980cd003a006c3788621061234540f783950cb20abc34f8d1f0cee1d3c87f816d0b3e41c43324677803a138426a84df1a4a198e6908d1d0af240da32cc04d002603343ca911721fe458c0b684df09b6167c68e90911a3d0c261d582ca860706bc1e28035009a0a7c1ca823d07622cec89386bf0e9900de9f38037023a0de468c83e507ce345c03a8d0e860334842738664806f037c06e801b04b200dc68e807f8ce619ec378403781be037400d825900fe094406d8d0d00260c041848c43060600dc0d88d2509ce4c5a181c0ad1a2e0a1c8d342f789160e3c8c9403780fe0c246218d2909be00dc12d804d05ee0c0a184c439239650146df43018036094400a93e7013e0c0462193d701863482180c01527ce027c05080df01ba006c12c807f1a52137c01b825104b6036c686804d00260bdc1808303a1c211a40138d2705063442180c01527ce027c0d48d0f08c636f217bd3e7026a04c438686f10cc6469a040c0c308c23482009c01505ea4f9c04083011a52006c009830304b21b1404f86691a4e0bdc68e84611a42030c9ed4303860234a4009834f0606037c03f430380260bd400d82530606345c17d93ba86074f9c33b43018612346417a93e707ba0c2468c837900250bde040801305ee347c1818d2906120c0468c4303803a006c19286790d520d3c3664301802a0bd49f382f71a3e13ac04f894905ee347c275808106063454357801d069e196217bc01305ee4eec1a780810026007418483011a52345433c86ab0d9b2b649ef42f78902020400982f50036096419281688103004c17a801b27ce020469482fd1a2e0bdc1288677850e0a146938c4327ba17a623d8d2085ef004c0408d2906124eea040c08109d213cc0f5cd21010f3474041c4632821020600982f5002a006c9f380810596345417b8d17229a310c8e686cc8103005417a8013003a4e8406f86d300ff19c433b401385ea344c1838d2900261b3c68982ff1a2a0c1468c807f074a007400a8013060e34a400d93e70d56020469280830af649da041d1a10a6217e2040cd1305fe34541838d290d5a347c34d83051a3201fc1d28d0d071e0be468b801500263804687940f1a42021c04180cd003a18042d390cd0ed21f3c3fe848b0bd20fec2ad935d1a3901fe68993e7060a346417f84fd1a29004e68983051a320bd49f383db060e34a42778d1f09e634741fd84f51a4a503c69082ff1a2a0be468b83051a32021c040807f019a007400a838f27420e9468685a7219a1d8c3b487cf09161a6c8d98d1103d6004c01394119b8a310aa07c3071a524f9c2748f1ca7a313bc3548e2a8403503c0ff82010ad6348c00f844f012211e49e88c42a81f007c228540d850e502e23d8d269e33118c68e403b806a07bc02793f904d20dc401d90731a1a449c71487a11a4a06ac68780db1e32502623c8d229bcf13cc9f38311229a002403b8d26801b344c0f58d1d22121e3489387330f860034a048d250aba379aa04d4031a42379c750c45f1a39003626f83070cb600d48e58d0f088600347508d25280634849fc845f0ea23b8c6914ea1a396343c0d6874d014202c40a880451a2e348c1488ea0a26f0c4489b5407829e4482a02c291050a1a025d1c3031745500e27380c30a1d14262848d27280301dc9f44509a802100468d850908da3482284d401080210242648508a80313c490453f9815e02cc9fc53ff84060b2a9fec09b011a143a9fdc0b1015a4fe668791cb18854fce056930ca7df346c8218d1ca7d3472c6df53e78372343c0e293d8a7cb19b412947d58282343a2b3c4df09c2))) (q (ReplayFast.packedGroup 6 0xa2c688825b2396343c328910d224e0bd43a681ad1a4a139c77184f11a423a8469142f59a4e344c32886bb00a2246468f84eb0d0106ae9e98d17050a344c12d94011a4e472c68782f506220c3c1858d291a32345432881ab1bfa13542708d21280634921fcc56d02590fa60d68d0e872b06cc9dd437ba8160a1c10093e4860731fca044301a7ce46240628d0f028203246908301281a48ca180ce7d1a22009c0628d0f0192348401980a1011e4ef418082731a4e00f4143912304a639fc96c8d150f424eea180c0c90bd10bde20686b0859f119c23993ee858b186c32442ad839a38d427c823d9b7a36fa0f9c4012401073627481b18192143a0d4c3790fed067600593e70ab61574096814f1a4502d662187b718864fec68b83111a520c3c68c80ab1a1e06740a780b4833b002c9f38da1025904c68d285e8823f0f6468640cd819244da058c65b1bb607cc9348442806f13d42fb401389ca3482008c4f109d634942d38d1e8017004c066801d01b6037406f8d0d009a00dc0ce800b1a520c4418e83170636345c68c8d151a264fec1ca80350162004468e84d11a4a15f468f90cd09b243da008c037001634a41888d170636344c131831d1a320c5c68a874b006e002c694831b1a2600d406d8d0d063a346418b8d15072a07bc1888d1727f6067404e804d0026033400e8785224e445c87c874d055e05b426b869b002102c601b800b1a520c6c68983171a2a07bc1888d1727f60c7468c809d01b6343406f80dd00261934156865f1a3a349c13386790ece08e2005c0370016345c187830b061a346468a8d1301621e1408f864d06e208f208fc0b10f0a00dc0058d17061a344c1878d190616345408f8d1d06e220f208fc037013a470a058c0db1a1a00dc0058d17061e34641858d15072a0c3468981ef033a027400980cd003a445c87c82af02da1a6c34f80118b3e129c68f400b806e002c68983191b91002e01b808f27924fec0ce8037013a036c686804d002600740058d2509c2004462180b11a3a1e2c9fd8dfd1a2a0c548ff8d1881634fec32d91971a2237543ab8d208023067401a80db1a1a0134009874d0f7e1d4439993e70162347432d910910860044002836d088643842ad8135026102c601b809d01be037400e93e7016241fc3e38d270ada02d623e8d228163007408f844c8017007400584d509be198a005c03527f6067401b80db1a1a013406f80dd002600743a88733001634640ce80db1a1a013401b809d003a482468e865b23fd002e9fd809d011e0c540058d151a4e07bc05a9109188602c468e419d806e027404780db1a1a037c06e801d002a02140d881a9035e34946878d191ae2472c70083191a52310c68b8d1304ca02c468e84630a1e3482058d3e70aea15e4693866b08a900de06d8d0d003a02c417b8d1d006e06c49048d24806f00549f380b1013e0b3c6878dbd039a34a48d78d1709aa067405083011a3200dc68980db1a1a013418182c4859f07346948677059d0c0e17b8d1d016200743c542cf81b634340d480b105ee347400e878b006e344c01a80db1a1a0134009801527ce02c404f80a10ea21fec3a790ff059e347c0e68d29033a0c0468c80cd003a210c1b683df071e05b42cf8797094d0bde0e68d29033a00549f380b1013e02841808d19006e344c01a80db1a1a013400980cd0cb6137c7708d0f03521d3c17b884303e6211c87f8d2506da004422185e522aa05b2167c1cd1a52136c00a93e70162027c05083011a3200dc689803501b634340268013019a0c0c68e82cf024e15e41ef8d25071e06c487b90cc859f0c0c68e81cd1a52136c240819d002a4f9c058809f01420c0468c80371a26036c68680df0026033400e84550c9a0b3c8cc8d248607073469480371a26196c18141cd81621b449f380db01ba037c1808d1906f6073468f864d055a0c0c68e41cd8d521ab40e686f086f702c43674303833a00549f380b1013e02841808d19006e344c06d8d0d0026033426b82cf1a4a0bdc0d491da85ef0134421836d1b4d0b3e01a804d0362210c3a7836d21fe0f7c1c790cc833b005405880371a26037c06e801d0cca349c0ce907f1a39067600a93e7016200dc6898ddb1a2e45340ce41cd86f64812058c0b104b600dc6898091008a06761348c42816300dc68980b105ee34540f784cd006a036c686804d01be004c0ce8d1d09e213ac2798d250b82347c69481b10b4e1a7c3a9884707f21f3c3288a7507d21a5c693419d833a020c690419d81620bdc68a84cd01220c0468c80371a26036c6868013002a13948db84e71a3a34a4692865b036237f2058c0371a26036c06f93e727f20c0c69084e509ce138c68e85c1059e02c462180ab1a1e501c79c40b19a1a4fe469084e31a3e139c69285a709ca34a48e58d0f033a02c468b81cd00ee1a020e6d1cb1a1e02c468b8d1327f234842728d1d0cb6284453981cd0516264c0068d10859f376c68b8269059e310a17bc0db1a1a0bdc0d881a91a4a343c27884e71da6347217bc2f709d6138c68e8d210122118c22f8df718850bde06d8d0d009a004c26680371a2600d43a790ff0ea61f3c17b809106023464066801b1a3e0fe4165838f219a349427884e71a3a34842318c431b4e047402143f99a3e34a4266804d002600d43a987cf0ea21fec34d863107d2169c69284f11a3a) (q (ReplayFast.packedGroup 6 0x1c68e93e70022113c6c8809f089a346418b88268023449c0068c430066004c9fd80850076344c17c80071a3a13ac68f805122c643e4132809d005234549f380b51a320f7427e836d071e0e9411b8d0d001e00440b64029800a348404280071a3a004c01d8d1305f20034621826527f600cc9f381ef1bfa392c326916f08de346c20087890ee6113c68f8d29013a1a7c15783c901a23462002c2ad000e3474272800d1886004c01d8d1304ca4fec9f38005033a364468a811f0c9a410c68d802901621f2c8919127007a020c83940b1800e3474272811f0c9a113c1fa80b11a3e34a49f38005033a364468a869f010a121c2549202823f02c468f8d29000e347427293e7000a06746c88d150d3e00ec68981ef010a004c17c800d1886099400591150f0a445c3e482af071e142c25484890b3e059408f40058162347c0288005001a310c0038d1d0c9a09d4167828a800b0214009803b1a260be40068c4304ca4fec019800b27ce211c421800506da0bd4870419d9a3213949f381b310923492058c0071a3a1024272800d188640dc0f58d1b08e60a2a042c0071a3a002c9f380b1010a04b2058c0071a3a002c9f3807b026602162bc8d2509a613840d48d20800f002c9f38007010a02c42ad812d00f604ca003c00d1886002c9f384671a46075c003836d026604ac2b4814f07d23492041c36d00164f9c17a4007810634840068c43002600ec68982f904ca0ab4694845d1a36001c0ce91111a3e098627181ea833b04d400593e70ab604b2003c03b1a26020c690819d001a310c009826505f208ec87d87350f1a1f0c0eb93fb08ce348c00593e7007a001c6c684431a1e156c100c14f0259075e01d8d13010634840ce801305f20034621826527f6002c9f380b10ab604cc096836d026a00020cec65b035102c605884d709ba347c0ce8d248163020c69080130076344c17c93fb016206a61568d28833b020c69084e7001a1364621403b80760c6468c80b587ca004a01dd3e7007634848838d1f033a02d468e419d807634849f384e5013e00640048d270cda40ea05ac03b1a424f1c01d8d2100260034621800b27ce11a42338d27055a348c69480b5072a06b4687814f025502d617e83fb09ae01449fd800d188600cc00593e70e9a1efc05a84430352488a05ac2fd27f60034621803303ae1cd49f3864d1c863444986813522421f5201dc00d188600eca05408786f2372201dc08700264fec0068c430066002c9f3866d1cae0c0c6888d25004e09c4269803b1a52080417e825908f20e5469187891a3e014414290e0807719b49f384f30261004e0068c431a2e004c693819d09be348401d8d13061a19b41bd403b801a310c13484df1a42345c05a800d18864f9c1308d110a12345488a8785222e15741fc8d1f00b2027c188830f1a52346426a803a87f3098468885091a2a345c05a91150f0a445c2ae83f909be34840ce80131a4e003462193e70902133c01d8d19061e027c44886610cce1ae4694869f112515760f783f91a2e067404e84eb09e6347c69491711745142626f8d211a2e004c693800d1886486c7fe426189be348468b819d016a003462193e704c10fe626f8d211a2e067405a80131a4e003462193e704b60a341438d111a2609861fc873521f609848868d151a5213cc8c843f9801a310c9fc800b27ce45d423c813507f2348a26fcd172082067226cc1eb08ba346a0f5c4bb0a1506760f5819d0a1d122e1858dca88370c4c8a382f0833b347405a8013033a0274199419d813a025c693800d18864f9c12d828d050e34446898027083634a4886878d21f61f0c39a91fd1a1e118c69091a309c6349468f819d1c75106e006848b188502d60068c43016a344c20d8d1d09a3196c694848b855a4c5a20dc64d0836348492890430f12132220dc00d188619342378d1b08021144180c479051715b46914285826a0fe20d5c7810e7904c604f8019089d02d632680131a4e0a1c1868e7d1cfe0bc41974013801a310c9f38009016a19340988d130602004c68e864f1a5203342f44013861a0034621837b002504c605a800927ce194432a8d291a3a0c4432b40b5801a310c13e81ab1a520024344800d27ce0a2c0988d130d020a148c8809f1a2a02d4187804f222a3464893800d188611d423e8d1b1a4647e42b38e291a4904c60068c4302621eda17ac135025504c60068c43061a00249f381308517003462182850f6e00349e58c42850b00240068c4327ce027423481311a3906ae004800d18864f9c06683111a42027c2798f1881034edc68c400d801a3474a008d27010206aa01ac311066500360068d291bce4fa2006c0351a42003481f4035806a371468e41ab801a011201ac00d199a5004693800927ce00d468993d31a2e03048c440358a1234943fb84e12802349c00491cb1a1e4f9c62f8d17061e4532006d3d31a2e030401a93f91a4241049e98d1727ce500469380092396343c006914d061e4f62006cd1d04b64f4c68b828b1a220a1468993e72802349c004803527f234840668d290ca244343c687c30016138c68f8e3b0ab600340964035a7a6345c1428d132802349c01a940f060e34846948de7035500d6a008d2700124f9c9e98d17006a34a40668de71a4206ae2308d1c806b5004693800927ce4f4c68b81ab229a13341428d13006a) (ReplayFast.packedGroup 6 0x235a299c377024a35c42994dad8292433a33ec281008a023c76b8047011607d4663867d050201140478ed703ea331c02381490d2245da69bc04b00a234da255cfd109563fea6d3c19d07520f626d0c055037e35c41814d9d81261d541ed4d8da03a155a40ec81d1df135c63788d638a6214bc0104a17845e186450b4d5f881e370233ec70f03ea37b433e822f0c4648da6a8c14901a645240964d2984e647f2693c435013a06c2692c61b15ab2b543314d23810213bc1ff4d21a02a0a4a68fc43f18b134768e98b289a3718a415c86b29a330aec1774d1784460daa16cc3e7078a0f9416c8dac97734a0c60e4a11942227ec2e78bb89a2b0a248b5866d003e011404782529a27015c91e4bbb973610845dd4d1196da10fc5ab4d0f8bca2c42686c6270c524b52288c511277e176a666cfd51e6a1a7c7e14c7f98fe3a142fe8e88998f0114047825098ff17fc7444c5fa182433c1eb418183021fdc5654c438dde149429391bf083130e637486ed0cfd302650e84c68f8b01a496b447fa13e1f1423f4bf38d1618446f54bc9857218a47ab4bb1899e1a1a360cf0b0dd61b025d1c5870a3a176489d4b638df6177439446e18de64ad205ac59501690e6e3d787ed07361b848134b43a15e147a3bec389125d084e3be8212967715bc010862920552ba6277849e95b3007408b4ad58d8e05a253ac3c9233d29ce10b80209433427408b4875814621d2330c6610be528462e685d5143512e66dc88010dea1074280858d09aa18340c684b89383172c4ea496d83a248e24b0c96112860e2451e4961870e0e2c4af495d8c36224e34b8fda8e9f1d3c50c81cf133522464ce81d1126d21262b481391095211e061829290871ba437793fe830303840c0483d879e431a1dac3b510491cfe2c2873e904f172c99947fd8dfa4c523fdc4611aa11fde249938a8fab06f40f247cf80362d0a1e1c5d30785075e38681d68f8f014c8c647c38292423a3dfc1fb25cd1ef60a492ae8f6f1c3491347a589de47423d0c04b25d9060e0df81828f2f1a5c56a44c1817a13023cac019198d1e3638891028a7f1c7429f478b86a24f0a3c0c6f50f790d3e1a78ae88eeb102493f45ab8e0e498a20bc5d10b550f0e1e184168ee70ecc61c47698b8a49d23b3c34d26cd1d8e2db92e88eaf1d7c90684c685a71ac435b84f32475008e16980228ea7100c25f8430823f047c6b1846708be116466e411f823e1d4c239846b19cd1d4e7da847919b1047e08f8fb68ea31b9437682fc8e9f0754968474d8bbe254a3a5c5dd12a51cfe2e5927a8e7b1c2438d473383aa163c8bf46d3849a081a366c6f51b391b0e98490690aa51afe2e481610f491aa63af84c28d471bcc345869b8c2241dc6f5423d843608f2346c70f27651976308868b0cb9047e08f8fdc8cf3148c8fa4677892610a426446658c421894165435581ba0d52331c6b70d620c5c368458b92ee4da44bc858b179113462a784d08cb3013c898465781a6259219ec70906791936189825706320ea2323c2c1040d17e62a7909d022917a60e083dc8afb0d0c5b145758a52176a2b3d1ad0f4515762c192668a17183c36c8ea30d65142621084d489c300a433f44df879244fa26ec36f0d6d1366210841f173d135e1de83b31381135637a877489a705f40c081c30b71134695e8432899f022422644438036044a1fdc01b003e14dc21943f982061cc21f4c08b0126078a06cc0d925710e663518f0307310e561a18dc11ee50dee22082290c910c0e06a817e860302e403642fd8112114217dc50117610bd635b82f109de43aa167c68b0d1a29f2156c01f05860b2418b91f28517055c81c4285803608b211ec4410c8d08ee15d82f08403104425241ef95960da20f5c1270041075e31184490cf906ce00e8110835b2fcc2ef8c0883532054606419d8696398a0b6c09d0d66129a0b2c09904a5047e6b1846f19d103460649058816b148478540b18b2e1c82043c34b010d028620a90b8810f16844ae8cab279d02161de911e810707242fb408185761ada03ec4970d6d01ee010901d0db500f6261803b899202f450e40298dda1b941be4013844a1cfa008c0d5242500361e6896080171b2436884ef0d6d001e0298e52800b07d47804001800a001c0648d210002003462184791a4615b478c40078002001c68e856d1a46003462184791a42345c00280c712d9001e0068c43000a118c11e400180164f9c09980111a2e00040438d128003001c68e800d188613440088d1705f200346218265000e347400593e7026604b403d813506da0014050845d047600042348d1b08c643ec03e8d271b7a1cd48788d0e8023001c68e93390009001e00593e7000a02440068c43000e08048b980112256032a008c00b27ce04b409a8133000a0284048800d188603247f68d17206e09d478e82fb0c461c3c0408d12800f002c9f3812d000a00340038dbd02b5001e691800d278100160068c4300164f9c0038d1d000a3484008802909e234940d68d0f00260804a0440298026001469080071a3a00348458c428027001469080071a3a00341808c4280230014690800d18863ff40148d1500ae02140038d1d002600ec68982f9001a310c9fd803327ce1004008874d00a2347c2758d91013e346418b803d104e1d7a01ec0071a3a014468f84eb0be500460148d1500ae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x107c4b551f98de243942a6842e96fb108420f8b7c99cf339c5a950198f5a2b7460e8b7120322e328edcb710b962d4a8dfc9970b8626726cec0951b39455622486869d633ac4294879e98170d0c0938541237d2f66585879e941f1d5481949e58b86173c50749e393c6174c2e289e493c72d242e489e29717302c5ec4b83a0e246fc1b54b81803a11248aa4acf959e2e0460582a717152e065ec82a71702170c5c151d3a48e2f725eccbd917c1467e565919ea3a312349d751cd87764ee24f3c05f13cd470e1df8a04a3770eec58b51b78776257a170c3bb05c146be27c8aaea34f0eec58651a587660eec57851a3a11a04aa8d0c05f1555294e02f8aa6949f294c52d85cd149d467e91b801b100d339e5f78ac520322e1a20cc10f0832339c2ab51998c4639428cbc91d072224528c9d1930a910cd61748334a32715142e88515174d1afe28e85e50d7d390e72190c0a31f07149144b6b8b8627da4f4cb6b0b9e27a28c6d18d140a173c5f1518d8b96174c50d518987764a7a8c2c0d302b53d4e27486ce9bcb07047a94bf7a59a2fda32cc69f0cb105e60bc8d9b0b7a1bbc6554d9b82f216fa6a0ccab0f311b2e365829a953b366c54e8d411bc906b60d6917f8bba49ca8bbc3bf077a26a28bac83f06cd45c65a08219150545ae00e91558a56259284cca9f204e0da406c8656a04f1bbc1a4896496832b2c1b24a8395962b441b349e787760ef454149e193c2173c2ea8b408bd30d1483e89e70bd242624f3c34520fa0e4c1d449e193c217344f349ef93de409c5ee4d65a2aa359452d4d4b90364e5a673c221203921864308d4b19b211b467351638b2e14846fe92d501614586565907106cd2aae1d983bd155545562e985cb13712a9e1d983bd154d453620e8bbe848f023c12392ca962b1cc433f4acf962a4cec2e28acea24f39fc89351499496044a8a3c9870349273e30c913d08024db24e0c9c1139e173c5825131a65244c49244bb5933a172c4c04b9b97362ed42e88bde973f2fe45f185cd173d2fe62e58bf889072bfc59684831641262e60d8bed13162f0a89bc21b004144c62eb9306a2571acc1e8800aa24f094c18682eca22329ec2e58a62a21b1d845864e358afa1e8a55ecd591c69266630d852c92670eec51c41cf9266073c0e88998905f074455e464b885a20bc78545378c9610a429b51098c3e4b52881c0910136078a5cdc5cb0b9a2e6a6b9c0730195267e20192d49323017c313881c80b7016c1774971933e26446b9897097ef2fdc6034b338a522cca102c2050d69294e2e585d114a530ce0468c32a1ff017c6ff49ed877e27b287cc5230de143de80e8b1ea1eb0f441e9809ea1e30d0c09680d306cd43ae80e85530aa2109c96a50e18c4a1bac31192d50aa543366b185b8a1730d2c5e683aaa15f14f426144d7877e135a5c5c5c50b962e2a4b6c3bf12d9428e2b7837ca11f148c8f149c18ba62702845c5df247141fe26f8b86a0e3041c0105055823a0e522b0c5e50a3a0df41e2856089c31c3c187831109c1412e6b18394a08704740105041869e2dd281cc24104320a62813c9ef0ba628527fec343219e412c1b24ff98a561e7a7f6c34506ca426486080d502250e6e24e808082c30ee41e790950bba05841cd88569fa712743584fc380d2068278cc5dd22c13be677c80691e311b1636286c7013d3ed683a822e9ee7080c1644ef38de63bca151c2a321e93d5e14f807c9e7340742a94f35821a433a797c3270652027a78ec08f20a93c663ac85530a4e37fe6ff81a29e073fe42ac42eb86660baa77cc5591ff2154a777d2bb08612ac60348ab09dc70bb41788ee181760cca07cc29901f20a5276bcbcd21452ec637586ef17613b4e0e093b080e302ec03843ff86de0ffa030c069186a311c8b2806103453a8e1a184ce9d4301a41784e179fa63f0c2d38e1689bb1b8c0bd8497074a137274dc2bb269e0202746c35105820ea273ecbd301760cc26dfc4f5237916860bb8dbf0b41398e07290c0857f358c15f80209caf0dbc3784e4b87122cb2721c0ff100d38ee0f192289c53490c2d082b71ac537fe75481a49bfb109c2a84df79a320aec04086b50dda312c0664ded80360adc7544deb818a0c2c199481f849a207a6f3c0d30259376e9d6812c9b8b117477a46cd8a2a1b3220cc10f1b8a10626eac27304d23a6a6e5cca5192a09746604c6388ba39c2078c2a701e10636631818d189137262cf849e9b8b1bbc2ab4dc19f663bbc32a8f968abb0f342ae4c8d84c63232138c271194d36fe3778d631b7b0b041d74db9857619bc1d686ed069607247a983fe9b5b148c3bc4d4f8de20e9c98e4d498ff633fc8c28fe085f7177417d4ced8d621adc18b931c90870c5442147fba3761fec6764b7f8a022dfa68ac5990e124dfa687cfb31f3e1a7c7974a2b94961534865420b8c3e07d4322418b841628aa0c3c187031606246db41878002061c6a74a09941a17945044cc780aa495a58cd3951a1e2c6250bc59920c919ce3918fa28a673a34302900489d713ac5d0875e850307d41408045198e011c045808f01223b5c2998d150ce6285c200856f103a113250bc70f0116285c1a18089246d19f622d8d488ce33f3c7f38457200114ce0fa8281198e14cc6d680468a670a04022867d011e3b5c338866903ea331c387808b008e14cc50b42d985b2) (ReplayFast.packedGroup 6 0x4ac046804323b144be0f38e410dde1ba43768345159604bc897902682c737e410c916102c600740975019803a40620b1cdf90432058a95ac099011a0cc20bfc17f0f3147065e287d70755058e8e0916106ce007480e816326e62c2c2b68554a3b30f5c6cf8a75107547068b08627203a0d8c98c4df986d637e408c51b999a211747c8519d86624cd28a6c08d025537e61b5924106d60d9437486ef01ae16544b28b0b26e92eae2298bab1bf144be2048ceca1d31bb45b48acaa1cf1fdc65a802085870b0c0055019893a4c125efd33710392f5e3138e9920f61b425b4c4950d6d0e6615386bd07312d2637986f517d125365b485ba90cb2fa44328c1092972d245ef909517ad251e80c8838891b12342094945a25e104a491c9451246251c4a6816112952a0e5a0821d15052e3e8ec882a95c32b8460b8b8f16ed42fe8a68be897672f7420e8bb2955b107c2108aac977b2f9c20e8bbc9ff3305c2108be2971f2fa46108f05171d3fbe5bb8b7b1f422d4a078cc1717722e3456e80f118393d8e6ea8c849ec30a7433682929ebb4aec2634d0b9fde4ad46854e97957a35646044c95992a09cc1348e969ba74bb42274ce390c2338c4154ca5886e218254ecc4504d22a7264acc9504be32926cac14b0afd327e64f92e69b0f47a485f812a997732ec1318c9e9983361c6ca4cbb9ba632ec23984791ec132ee660846b1975374e7b18cc29b634b1c00e84a499ef2684210898099c7153c8734cdf9f4611bc7c34cdd8b4e33da238cce319be11f4238847719b92d665ac91b92382467241dc83b1aaf355c22e846f1f1d20ee7c28cc908c63e020c6c621107500b60c6802c9b3f3164622845d1a6600046d881891b3d20ee41d8ff9004136ce8748662896311bc2318f5c895f12bc2588dd29b6336c422e8db2a607348c8ee4ce399be338c239846b19fd338e67184791f954bb604d90f2a55f29ec2808a54876f0edc9578b96a4cf0edc08792669e7310dc02e91f7021e3ce2974ccc327aa3dda955c5070ebe139426480650a1d34169fe8507003a124c25e848d07b24aaa66fccdf25d211b42378d04a5d333ec23a90009aaf332c22b8cce8d73016420191608cf71884209807f0cf6355c1a2931d0d71361e23c84631b0d3bc6974899c9bf31d7c6fc4dc59b8a098c7788cbd16c2115c65d52e98a0225d28f2c059092a467a77ac6e70825389e21b8433080647cc00e86270d6e0c5c1618113218137e66fc86b8993f327c65284731de9327e23c846b193d06ae0d58e269953097c654400b80161aca7e7cce123ca33aa78bc31705853b7e74c90490016189c83d4e998d661ad402c836e99bf3f3c7e3847b19bd09c61388f17192e099475942719dbe09c474c4ecb992e3b2c2318ec49ec73d8c7bb52e7994e3bdc2378f0ca5b3190435f52d1a5a2329422f8ca0a5a3119c23c8efaa59b4b34131826919854b3665382771dbd4b2e6538efd08c63c3295ccdf9082537166e292b88ea31d4446586428d7f1b5c21943b987721afa962c4e503614aee6ad8403044210ca748c27704e609a474852b9994a327c22b8ca09de309a46e2cdc508de118c7784dc59b8a3bea6a4ccbb08ae32f2430c8611a9146768dc919ca56b118c80452af8a9e499e2139266a53f10b4283527f8a0e047a0d4c815035149ee3768412a217442c5724abf970a0a9c55f4fa188424bf47d041a997fa17940d44bfb8de625ba0f3c1e706cd2f3e5e7858d17f52f3e5e78be09477108451d9264a4ef1bd441b8811084218cc36e8760941b11042b7902a8bab17342e385d514192d562918b55080616fa4fbc5c90b8e27da93ac9b90b9229ba923c34b0fee15ba6c1cd830e622c7a911c77b1d420c2c9ff51d382ea00828bac6bd16f12ede91185d10b962eda7a2c80d0fb6151e31986dd0a8d0dee7a2822922ea03fc1bd8429168145d6114836922ea1bb49f1517584523d140f74d8980f245d23a3c1db1b11165e2cb874686030c041794c07a3a6491c2e28c06942b301c2e48a14951b2a1c2e58a8c9e1745f403b82f29adb042c6b6927325a9227644e9355203a3c2a939c351056e0c0e1d78c4b060549a660990350a6d499e565836696ab148c5aa9216a4b70efc1de89228ba7173c2e98978a4af10a45b35251921e064443f52498c82311a91ec77b1bd63a8291dc50115fd48e617892c505e548ce86e8313072d489e6238d5b155d27261df83bb13912d265a58b4f16c62d22911cb9d0b9a2f825f5cbeb17e62e72551c3b3077a2a8a90dc30d04b1277e1df83b313bd249698189249c87407415b91289c53082407c4419844e10625b5c2ed05e6405492d49f596d627d269bc451081615424f3c9e7137d2aee1a28e4289c30c3427045a19e4e1682051cf271c51008e051802287f7005c1fd441995760edc20c481f8c4a207a694c0271a51310e1db8c428fab031c3ea47cf803a1f3a421c04d1a6d0e861d088428db7149436d42f585ea1aca784c6f310611e3600e878c8f17005c3c54d759e1235d2155d3a905551dd6384877486f73d141bd49d5a7524f12492c92513a927b61d989ec954b0ef41d98aa4a42b302c3d14abb876e2aea554c3bd07662aa2909c3b3170d48360339214a413107c5ce52059f2a335422e8f88a2ab1c343769155159547f617991fd05e1480e750877b23fb0c9c165496b8842)) (q (ReplayFast.packedGroup 6 0xbca16bc6ed0dde1ab416b86d090734324407c3471a2e088c0ab8ba88cf71a549bc938102ae10dc14c89450ebe40a435845559cca0fc47ad4547a6be0bb226bc6f310622acc83c880f08422faa16ac3c9079a2cc2039c9eb0f2e1554570811913d601cc3fb855509ae1bcc41c90231062203c16a93790a8e082410c901f1eba15dc4a5867b08421c2494790788a8f135c379871f0f6a20c43ee880f06d60d9407286e90e361a2467384210a8d1fde8ad87f7196a467a16ac9eb0f2e155416a8ae08c5f1bd46178abf17cd0b562aa811913d601cc16a85990c5e082410c8f5d0cf7135c3798831101e407c2bb89648c5f155426b86f30e3e1ed408c89eb00e60b542c0836b06ca055c1a38a010d1249dc67342d58f2e1a543838ec905aa086491b8f5d0c4612e401e911d1d2e4a2a25cc6232122474216ac36b06ca055c376829d05324d8c1868331012203249d78b0b099501ce3cb855513d6135c039820905aa4de457089f30de620c44078df9203e184c5108c1917d612e45e042d593d61e5c2aa8ae109ae27ac2aa89f300e608242c08df90de61b74309871f0f6a0b54317876119cd0b5683c9277241101ce3cb89eb086e15544f984d707ae0d9437786e900e63dcc33d93790e361a245d98ae10de60b5438f87b519cd0b5616a858d0de6251a16acebd1af63cac16a8f8697672cdc2bb86f31fd92ea638c8a01853a486c14c4793966e15dc3c992e711ad19ee1b581190b3216042aa80e50f2e27ac26b8ae113e61bcc418871f0fba1ed467384d92325155608c85551b0e0d9437786e90dda28022aac1190cf64de47b781190cf63d849bc85550f2e27ac21b801f0c4e2eac5d490e70232141c9bc879713d610dc4f983d70bde409c08f828f0e363624374935106ce3ec47c4815318fe2eca5d4c3d70aaa189c00e801f023219ec7b0850726f227ac1b286ef17520b0c2f78f1d17a6397c5478a969ec34de43848f611edf3dbc10c923700ae005404a8bd7266d3d8600f801d0c4e14ac1618ba919da026404e8409222519ee2aa879713d610dc08c85990cf63dbc10c9237012e1134863467b823216642aa879713d610dc00f86270a0e19ec7b08bab218d439e24e852f0825431e28383d702a220ea813c4d712c919ee2aa89eb023216641b5836502ae1ba43cb84370a0e0f5c33d883a8aab27ac4f9879709ae2cdc379855526f24b9c2bb8feda0ee235a2aac1190aaa3dbc10c92370792237a7b7c36b06ca03fc3768347266e00822aac1190b3227ac4f984d70aaa08243cb8b37086e141c7b085770c2237e27b0c6270d2a1c1c33d886105021a0a33dc6270ebe102c67645558c4e007408c85990f2e27ac21b84d706d60d940ab86ef17521554283869510c20a7414c875f17a619ea7aed0e70fee005491b4d899f0e3e8c23686709b0f08648f28bf30c4e3b2491b4bf38d6e3c5c3584ba9a60a016424e919e9707356c6764a01a3ca33b24f5c11913c704341b386ef1275259637988250352215c88d90c70dfa1bec5ad492b8b9624aa49ac611258d24a622b8f88924f118422d8f84924706e46c34555966e15dc97388d70aaa1e4a46bc6110c662fcc2108b7d078e2cfa3c9c8110f2515564f183cf13d5134e7d1818199a2118c7c841638882192208cc1190eaa0f5208cc1810446345c08c81812192088c3778345068e345c0b1907109a637f49bc8b6b064e4d6416582f089a744bc0c0428b8b9e2ea20c0c1630aaa3fb42aa816303020a2c1b583670dd2134c147871a89a72b2c1a486e90dde089c10483d703c24de438d828d11ae2a5c2c590271616102498284d3007a01cc49148d789ae0f5c0f08bc5006204ac097857f0b7602349fe840922b628746048929124e397c46b85911401249e4938b3692530f5c0f08a9685170a2c02180c102320a3c1eb81e10e361c242c58a968517110c0f3924121e61ba41b19027011a2e0a0c0c55502c616743cb828b06d60d9c10483491596060402180e7051e02346ac80c315c2075c6c489291eba132a494c4d703c227cc493c6f3106e20441eb8df9203e184c2bb88d71441060656583490dda1bbc10c82090f2e25940c090e7124e453450e492782564ff47b0492387ae0784006892311ae24ac498893512523c144934f618b3a15b40958099211a4ad47b086cb0d12456c26b81e123b2105483c8ae09ec31a540eb49658f2e167421b930c851715540b187970b3a1c2426b896501ce0a2c08c820906c6452429e860f099627cc5708df98de620dc26c88110c6d25962aa896485ab0b545564b8381324ad47b0919c92cb110c0f390f306c6026404692b5053a1a548ce4555970608648b0801d203a37e47b783670aaa1ba42008965025d3dbe10c901d06c600740978709011239026fccb830432458400e90e897070dac1b28f6f0dde1ba41a38b831bf24c5492090f30cae0264046844923394c568a68042a61b21242b68db1082537e66fc836a891b141c962848d036137e62ca924082c737e41118d1702c6046266fccdf19a14c1e02180e701820bca897d0c9069243a62ca812e9bf337e4713816303cd390638486569c4f0d1456582ad21d137e60b18df9044e44bc6fc82270a0e01cc0b182191c4e3902975c68b07062de2973c5770d162cda963c6f325d54aee04782c29c8316740f08bc503ce39042b6834506c6) (q (ReplayFast.packedGroup 6 0x91c202801d086e043c1688d1727da430c4ad867b034a405c0378335011e1b2a113c80f02fe1e4c00f816100e62e5c14890c906ca0d9c164822701ca248c481871b0dce1b9420949038a0e0f5c2c08903166e0b549738675084233345db49238c46091a407c0730f2e203c38c8f38901f141c0bf829106ca1c64147811e85231bbc93d417f82c2104412380730806007c0bf82910fcb088c9cd930714010a46283886105a6405c82e81a5228606820bfc50700e6100c5cb879302fe088c68b939b260e0a442ce811e852336c459990f282ff141c0398403172e103c3c9801f07ae0b2438c829110760a3c54f87f702fd0a460398b97152a047c148828f202e1fdc627479382c2189c3588507101e0584313824700e6100c5cb849d10c21e4c111939b260d1e4e28387e507ae1e4c481c903124e3e042368f8e92073e544948fa68f274c8454a83bd0f25203e0b08627048e100c00f80730e3249fc1478a9f00864c1c95d47f786d62a7c720858a8ceb2cdc16a857708424bf446b462f80e60a3c54f9314848f1a54945416180e605841db8247064a45c4200862f08022af4261424780e6091c333d171064b32b49d3424782c2007c192807309e619d436491950d9e199c9bc8311048e0a6c9a9810902b119d620683b709e6198c2008b97081610341db84490cea4de42ce939b19d91f9611382c48a731ba467643b780b210248b84371906e13543b088110a7105861b8816100e61e5c3f286c90d2a1c1c9bc83b70fee10cc039816106e21f9436486950e0e1fdc3829379076e1e5c1eb801d080a101c9d78683157a13d491385b923462a7c9c082090502203c4b24899954a209442b89850e55203e59b82d51536145440788271ad1203e37987df0fc220448588aa9171621123fbc6c9210e130c8b884e90c464eba3f2c7970c5e499c219801f003a101c5f98223244e07343bd462fa10e45948b884b98c4e0ab45b4437182c201cc02c9171092a124c36486950e0e12e20b0c79702c201cc1b8884d02121bbc376895b086e104c74a8b0e86e31e5c0b080730c5e0dc421b84312592043c62190c3080e345c1b393ed0dd219ec0d2806f19da35621b8d3a722e2007c00e837126f21c6c3388ef486e32e5c1b891990b3918be3cb816100e61a5436487e52192088c31782d1086d1f9634a86ab0f2e058403987e5086e4b24037810f1886430c9f6867b03491f9634a86ab0086141c0b0807306e2047a355c08f01221b4233dca2d1d52493c2dc43718d922e5c2ce862f06ca0d9c10c81030ce24cdc1b891708ce31b241b786ab012a2f5a317c6ef0dda18ba0acd01702b20692317c413266e45c20b0c07300b213bc8b8801d02c24e6c084867126f218ba338c07302c204249cd859919264fb2317c6d10d92023c24e806f1bfd05860b0822309de18bc8248b6a8c5f0584039805922e2141c111930708061a54430441794a62a945548417154517a6379862e879f047c14782d282ff047c16991a910a50586039805922e200745e28923025602347cc41198232117c23c8cee823334042338fe280e719c40b080730eaa046455d90a9079e19ec00e834502fe14bc2dc85f7013a13d48f985e88cf701cc08c86710eaa2aec8548099013617a4313867b0e0e198a33ec89908f6454c675467b80e61d5408c8abb215205843388345226643949fe84c4879f01cc3aa8119157605848548709079d19c60b080730eaa046455d801d21520d148f284930bd202640bf43cf868a425c872803c85a70b4c9a8867b1f96117c7dd42d38cfa19c20b0c11900e642a43aa8abb21822bdc859834502c20f3c3f2840d0f1202243848453013a024404d82d30bd11f962838149194919f633e8fc708c23eda33dc46b08b23f821e7d07d15ee1d5455d8345051e0f3c04487090e2e114c048809b1c750f3e28390b3086e1c6408f43718e121f9216bc0c90661058608c807315ee42cc860875515760d1434a870726f210dc283808902ae2182039c797023201cc111923f21920d1c374867b241a1fdc7ae8903233e0b5c510880f0e36432468b89030d120dc41eb83cf02920dc41eb8161179e17bc71d809b27fa114c6ab894717ee2afc370858513d905861b880e5068e1ba437783d7161636542eb90450246355c2fa809d04b24b444ef81610b1a305a0b0cb8517ba280c5ea81611699277e4ef8373157e3d1442b8728957f309c3708bee93bf277c55f86e10b1a2d421e7c3cf02a6214e1488a96879f0f3c71d809b27fa114c26943cf8dd21bbc5858d95208a134a1b8c0e5068e1ba419b86ef166e0b542108853079e163455f8b0b02920dc2585cb0b0f1211142af43719b2a411409185f506e2027412c92d0957f277c3708b6e879f2cdc16a8fa11fde0f3c5c9480f80e64324510880f0231288608c8073128a345a4f5ccd51f4e118c7ca42d7823201cc33d8903233e345c8648223247e1ba437686ef23ca2da48f982b5128a0b5c331911d013613d46ca906890a70b54429858d151d25960d4894799a63e4c2318fa490a72cdc16a85770de618440d48b8910a644ea4a2c14b26f119ee039822321920d1c33d82cb8a8e0b2c0478099013a01b49c6483999ae3e2c2378fa88cf7046403982230a8e345c86486ef0dd21bb491f8903233e19ec15a84370a0e20e438d82d70d62102408f921f0522) (ReplayFast.packedGroup 6 0x434c86787a302060864416836f086e141c2ce8bab079d088e0eb82d1021e2e5c62184190432088c1b386b9120614e2147c5bb038e25320f3c92700e5075e147807303ae0d0c09281e6851f075c03983430f2e40ac987937483af24a403987970e16203c1a18437124e03fc28387f70432251c38d828f03ae047a4a3c073101e24a40a58926925301cc385880f0686041c0868b7504821fdc140828303ae141c67149278686079a161c2c3013a36ca491c29b256a457482b49038dd6189c75548fb9a6636ac00048d7a1ca473a44ccadf06f921e685290ae90770a0c3d148399d32015c1b78fd3004120b6049812c9033439440c480fa19e01ca3fbc7a300e51f9633186ab09d230223e6c4f50cc51f2e5c685cb170d1e4e9a490ba8f231bcc998467b8f1210ec6148ddd18d919d68e48e6b08de318a2d0c1771a8216821c9c3930ce30ea462583dc8ccf027412c462f8192051495183308bd3330462945918246078a295c52b240915569a68a008a5714ac66484691f0114ae23a845b1995084e109873689b706e4361448d8c520a1a239d0970041111623984452371121e7ce8685134511ce7c08cc908ce3e1a222c47308b2332a209ce5b07e23d421dbc3cd07922cba1ccd103252d0d8e97284c885ef29d454d8d1f0aed0a1e1b7867100ae3a620ebc08920f630fa056c0ad1bfd069e1f283e718f2393c22e8e4c83371a2c4d240ad80de02341ec407380e602b41a2884d238243020bfd0c900be189c097416188a6047a098c09d25a504be2959318815b01cc056866681e3405c7b640ad803e0584039813123e605fc0d382ad015a304c078841524ce1004202812f03362b8414882870d162ee46118ae517223c145bc419b87ae3ecc79881d715c104be2bb8b370d16066a078c161026201cc056817f01e2304c00f91f3034e2e5c5708b97003e47cc0d382ad07ae04bc14884211f123c8c0ebc68b2216308a097c3d7172e3ecc7c5812f109a1ba438d859903ae0edc13a84c283af3e2c22d8f96825f108434592eb12f903c60398b9702c204c48f9801f034e02b4609817f166e1bcc16a857708424b9c7ea86851556091c83b40ad826201cc00f816123e6069c056926708522b840b0813123e601cc00f81a7015a10a40bf84050802100c933841503ae1a2415683d7050e04bc1b18a9f041218e440883d70bd203c417b43638b3a162c7d742f785ee324c2df428795560a44123907924ee08242c087f6848f0a442e58bb8825f105434491f3003e069c21483d7055a04bc1048639102217a4078801f23e6069c21487090a7a0cdc5528246825f1c242008019003e1c6484c40ad80e62e5c098801f02c247cc0d3879715c204bc2058073076e058409891f3003e069c0bf8b9703ae1a2415684a907ea0f5c1438f8b1e463e0c55582910d3e136c24387cb0f9a448c8b780ad18da2f3c2dc8acf24ed02b600e825b0e1202241cc828d051e0d8c7a78cc91b9a02b48874399953e3ae467a8f4f256a04aa143c12f081601cc1db816102fe04c48f98797172e075c00f81a7055a0a1c63685b908420bde1eb85e9052222645678f30850f075c0978161026201cc0bf844523e62e5c344801f034e0f5c210829105ee0824143887917dd0bde205840d076e2a7c17b879101ce131217bc839091a4a5c2aa4291a5022fba123cbef17da2e1c5628613073104be1eb8073172e007c098816123e6069c0eb82ad02fe1e5c344801d048e0a441b2884d04120a0c097841305ee2b82209cf8b1f023c8c7c18ee50d3e196c61142f79ca2183c31a828790161eb42108ce6848f01cc0eb83d71a0a20ec00e862e83af1a24039801f026205848f981a702fe1e5c0eb841524ce066a0ebc07302c204c48f98797166e1a2400f81a702fe2e5c16a84210335069e111920283370b5459b86f30aee1a1440880f1a34203c42e5883682ff058434a81d7026201cc3118247076e100495584c28263066c0bf840d080204c447d8073172e0edc205801f02c2069c14387e507ae0b2417b8ae10a0e1a2c5e184d9183614047c242f79f12343c5de842117dd0a1e973867b1a2e4e6c0728412834f05fc2068073076e0584358419b82fe01cc2248401172e4de42ce939b0212328c9f6413180e605840bf83b708022e5c34a868907ae102c00f850705ee1e5c3c982231a2e4e6c07293070826066c0988b9b176e1af441c419b876e4e6c11193071a2e1e5c2838b970cea47f40cc85bf19be2fa460f859112e104c6039817f081610045cb868902c20edc34a82f70f2e1e4c9cd8d1701ca104c1119307059a007c0c2825b0cea2dac8fe8327050e0b94194819b033216fc283840107ae20e466f8c9f0b16111409881a7101e484c210858d0b223ae466491251cb1203e3798837104a204442b880f084225bc79186851059203e5f586bd129519d62b6859c88272cdc16a8577001a235c2c8880b0cea408c40d84128f2701cc0b0817f076e10045cb869505ee102c00f82c90e322e7c03981610f2e2e5c344867b0f26082455584d715c11e4e1eb8b970bd2141c1b28a9f066e2b843c98f8b1f0a3e1c7c18f231de2164c34f859117c119ee59b857711ae202c811881b082619ea3c9c42116fa107c5568e79173919ee54a83bd1765104e5db91312641089e328864f1dcd05fe3cb807302c205fc4078227080e)))) (q (q (ReplayFast.packedGroup 6 0x34342c44ae38b364de22eac62d0c7201cc4df859b0e164e3c9bc85070d1204945aa8b69051617542a886ef05fa052408f45d58de618b420a91f708621b84872840706960b0c59693310d3a2b8a145c5d505152da629187930ff24c3c6f14b558b3618b4781893a93db1b8483c9331165a084457149659aba3b324b1c523129918e631c862d13da2196085859b12b643ac77c8217056e258a31cc6390d124e3a3c3c151053118e64f680730c5a219431c805f1066042c36d8a130f0e0f4424884bf12c918e64f68b5510ca082408586db216e256c37386ef0a4e2da44198415000a18e413c880b078a408c0d4872916d71bec37e8c0296d31bbc37586e7049245045b0c8ab1e4114ae120852b225121962cd895b21d61bac37782412252048413c84fd10ca017a5aac10b155b166c3ac49ed8c5a25ee419895b23ee407234ec21112f61a74556428b93da268c145420589220812556c6f31559034e0698b748acf01cc2b345399b061cc429c417982f2017a5a8c5cb24ed2d369298b2c848b0a6414e8245066241349974b498842298a598d17d008a030c2654b2f84921edc07c812714e52c3e15b93e09617092465f915d187245021aec35d165520b600a882c92d7357c0b448b7802e08ba343c70f06fa1a1c09083ea916b141c316843712d63bc47e348b1882e00823a3c10b0e8d11ce39c86c508e522ae04e831d24c521c607788b110e222dc455915f116924c621391f3092a4ae22e9c5d3125624c2581c01b069a09045ba4af780d23a9c61a4ae185723a823c3c23103ee1e1a3e6c7cd0d611c0e24a802081d701a491e8ea10ef630d40d082b5057210d406a833301d6131a0bcc7030dd605e2567d32316062c1255fc9c5057d2aee4c28ab4955b20c49b592c6955707dc1494aa9813a12445518204954b0b040054aa3892213a42614a95a59e0f62529c0c321a929468f986b3058200820bcc49718ae3b6c0bb81791b7d284e5098e5294430b043594a159f2a196c7764a138582275226eccb5092e020474d86eb09b9075e93a85cf03ad271e4e385c30b92286a4e3cc0d0b9e284a19ccadd0b9e271a181d0c106720d141814a0d877e0eec4eb4a0786a2191a501c6bb27e927fe3108b1e93fb0f148bd49f784224b1a323c6290c8d27d6291901893db17544fa49e580e6011a369c0730b61189631286d293bf01cc91949a38b8627da4c8c62716d126162928dfc92e31bbc6d0496f8de643b24b2ce95228d252e25891e2857f3c9c15f423d802e08f24a3c09d1a491d3637e874c928b175c63f49298102348c24f4923841e2a4a481cd5b2199092e125912691331bc4884855290f305ec5aa48658482191a12ece9304ba324241dc11702b520a632491270051203e093842b1419201e465937709ed1fde29187f68e430adc87b46d3869a1b4a0acc721024e04420abc15702b11fde6ba894c8fcb071c90b479798b6253217ac2bb05e91d5654d843f0aed1ae60ad8675837204ca2c4c4970fca315a2a7cbed087e2f42125ce7f04963b8a29cc24d0da614ae13c812109f914760818343043a2b447808d5f22c9145e0a590ce8a1b11046b844fb80a6022c28642eb80ae014c045809505d512c603991f4895b2e642bf425d9d26328412e8cbc88e7188499e433980e649120d3c1a706710d968729164864b163493b427f84fe27f428e89fe85a3145c414427f8a2e1454503421988464cc20f3c365043a45820ebc5c3136d069e2e185cd14a105fe4f28a1480e705fc0d38755068a01cc3878249219e1e8c0698c0b128a2dd20d3c073068605fc12481a70e1a0df46ce921502fd02b605693ec834f05fc03983430e1e09241be81c51b3a0f6c04e831d034e2ec482a41a786861c3c1be81c521e105fe10c81e7064a45c40d3834502fd069e0f381d704320c948b8801f21861c243cb807306861e8c0d388a5050621e440e808906fa4a7456f9058834f086438481e703ae01cc27d87970f460c948b890d30686007486185890a7a0b44491824504fe21e404493fd22420f6c0d3852a85a31e5c10c870903ce430c03983430f4614f4869858905060a341be81290ada2b7c1ed81e5013a143c11141e7843201cc09280730686203c0f3821903ae165429081071bfa3b24403422388e60fc433a4219843201cc1a1912d0e16434c86787a302060b4210cc79703ae01cc27d83430e16203c25684b101fe086438d81570a7a40e4111421990761c2c1a184fb0f2e075c3d1837d0432367491b853d212e00f2258c073101e249c256c70b068613ec0eb8107021a2dd412087a305061c6c2a7822288e72d842588d4888330aec18144179ac6124c2df85b9150a066490784c6844700f4843847283af075c1118755068a41f4860939322e243244268219020601cc4c884188447075c0398343095a434c867912d0f46040c10c841904463ce49d38507103a45c420683ce8447075c039834321a6433c89687a30206086420c82230e16105c72a8529214a15a42dc441780e60d0c0eb90d30f46433c38584fb095a44b40818219083216242838437044608240728581082e14e49d3881d22e210344304589850222640214539a642082434484d716924c8442287e110c9106638582d18b122dd2111c1d7044601cc0928343219e1e8c081821917be4e9c1b7422383ae088c03984fb095a) (ReplayFast.packedGroup 6 0x25c04a80590032015c12493810d2a113465f8680888f16142af435d8842153a1adc68b24ed0a3634584210f2105e62c68370814b14fc80740a186960fba038c0a1014a01c40398421234d01c609280a5084201c40bc828d014a10540508be306b62f442c384a90ffe177c8538607256e28121adcbed0d16463426b9165188e202c2718c250a1e08249064179814201c4052828d084201cc3798bd117da2c345f18ac50b0e084480f880b204612245f19255231a05e483f43358a2a40c4366428d814a105403880730c5a1c3c124811d27024de434a81dd0f0e0a34375862321950a369b6801f046107760e68a730e621a0c3af844709b20c1a0b6cbd1161a2f8c5628b8717de137c19d82a710ae1ebc4c740a5824a0294050871d00e6469c8dd81dd06ba1a2c0b68c1a83bb01cc19a8a70814b049403980a1014a01c40ee835b0519157e28a87010f01153e2c686fb087e15162ef8eb682db300c0b6858d0a7f1f643ed9023100214ae2ef932b227d0d6e2e58bfd18362c9c54785150e021844345868512de204c1ad87e10a890776385824927021a5408e81dd039a29cc39886830ebe111c183917309b3019c2af43078ebe1d5c26441cd852a1cc458a936d0d06073420086a883bb1a549bc85812702092438580730de618b40ee878704120c1c1b885cb0f962ff460e8b2706761bf429f43078c4212e49b640a580e2028418384d9014913862c3848889b32fb434586110c66202c26bcbe3024a12a65f686fb102e408c2a78bd10cba137c89f86bb052227f45c340a580e62c340928be317a2161c052430780e2028418341dd8d2a4de4124870b06964c041e8815103ba0a640af862f0a7a132a183d3790b024e0403986f317a22c345f180a5060e122637e85df273e4bda183d379231a01a418340a597c6177c379896d140a12245ed9255014a4b6a244cac504222f8c0bc8b870676137c42b880d0f5e18dc6e7898f0c1e3d5c5f743eb8d020fac34641578de613541af837080e3028426c80a100e2055c19a8073234e04948dd835d0d162f0c60d836d8a0216b21aec71d0b0a403c3ef881114761a141ae4335a6f21a54124807324be053c0a58151034a07741748298855f163428a85df21a1055e0508157173e0a342cc81190c5a10dc37993310a0e262a146c6f3106e20c440887dd02da1a2c342416d9806427c5f641578e1609249c093790d2a04742c08b9f02ae082458a86bb0de620dc1b888110c6e1b645e88be30bbe4fd20abc2490f0d02961f392f680e30284038937909b204640398b9f14e2029208cc6891149029603986f3106e4cc44088ae5230e2caa038c0a100e21664124807309b2160453880a50d162e6c60193cd17d902962c08a710de62e7c998883724ee20445849187158101c605081570b3201c438580a502a21c2c283862d086e0a6c14c811906960bf44304119a56a1c2c316915d04f2252a052c151023a0a6c14c92b509c20cc404881190696133c0524119812213846fa8adf02fa2c2c13c868d129a411a038c15101421a54344815713e601cc4df80710526082483c8935023101c60508717023a1a54344807302ae26fc03892b5051a0abc1a5814f029613644f9862d086e1bcc83c816d2662191c1b78e57138635c43bc88fa855f4ad4038811d02fa052c0a784d913e601cc4df862d086e1bcc47d82af2662270a0abc1570e320a6c14c8335060f052c0a781a4855f2e7c83c428b8d563b020b6c4d70dc22b9a08cc62d083e2eea050c16d0cf62b8c050828b024a12a4080863900e6096c1b6859b0e164e3c4c290eb0d121144539856f03d209041be812102920f141498f2f22ba133493982b70b3e1fe487c848f05e21054307843b0982175c3198119101646244ed90231a9504661c786331016408c40d81190dc20e3c08c872b2506173c9cb8a2282330464395852b25a20c1c9128785222e1f2415784891e7e32cc2318f368a574b2c18392250f0a445c3e482af09123d02145c1251a1a1a842928930814318e40b6867b0c5a02841a5859b0e162da493988191ad90286316863902da19ec57187f700e61bcc4e5859b0e164e3c3c98689051620dc408852b003e149416580a10aa114ae08092d514e614ac4a7c2030a8d1fde0808d0d0d4204943fb834b07de4c0c1ff47f78a4a007c03989cb13ea0a2c2cd938f0d12154420a8d5b0d621aec3798837266220440d686330db24fd2350c10125aa29cc2b78bc88cf705b45aa859b0aa643ac2edc2170482390c29545d5842e2f222c4c2111b9e202c3d6833b054e263a0e1c5db18ae01f43718c330386344a0b6c5d50c7218b42c4867b0b361c2c4c290eb0ade09041be812125360524350894b213607ec0fb854d07b60fac0b6803c8d430a4c9b1915d1cde191c4a7467b8c7217542c48073137e271c2cd938f0ab2154c8758689082a1b8483c82410dde01cc104852b0c8e2b9a2c4cae3024a01cc4df825b0c5a0db42918aad248e19ec2c4859b0e164e3c8758551211e43e4101868903d2090420a860f005218cc09081470292202c3fb829310360e3c1e893630c5e0cc42638c3309021a843708ae702311a86039825b16fa046435092831d9617ec4b241198d923b2c9688119060e08dc3c29117055e3a9423c8c8a96fb18b457386a12506173c35e89c295cf2cb41088ae68b13)) (q (ReplayFast.packedGroup 6 0x107c2e183ef0bf6110c53b43ef8bde0fba20fc1790c5a1c2c2cd871b00e21a6410885ef065a1a241068233083e120c1c38b190885120e31682330de647349639079156620c436f84150f4e15442ac86ef0a4e149407292d506c214e412686471659110e0f2903f2272259220fc5ef0c5a01c411983ef83523b3a106c071041908462cd90e10a461fe43ac90b50ece378c4cf90aa841b08344918a2e841b08341088a3c850b0d0c1f5835906d20a141f6cb7521b2026409643eb86861e8c8678103235a2dd2183c5cf125505e618383eb07da0fbc379862d071625444c08bb519ee0ef40bc43ed87d60c1c1f6437196920dc453143ed80e229ec4a186f30b2628bc8888b4914c60ef41b843eb80e20c1c1ad83eb07da0fbe1c5899c87db01c41f5912d06861c2c1c5862d24b60784196868f12a20c841f687b9126e22442e78e3907e62acc33c83c9134e0c0c4b443ed901a447c31a85c30b9e183c87c892e87d729ec89691770de6250c49081e10e1618b42c983eb137a422c53643eb8b2a14844a58e3c86c70d8c1c5838712b10d8e4a0838914710d6e038896086b3110c0b2c16516e6034a0b2c37d02ca379a183c07104121e8c4b0428f86c6141a141c6f308420dc20c5c62d031608341378273041e2a2c2ee8cc483cb3ad413b8c9883673ab413b8c8e8337375464c4087810e066a0d6ce3704d231d20cdce91191a3222043c26f04be09cc64d407b8036007429690f70b3901c603d808700e64ed403893a71395021e03d8095012601c40cd93b5010e0f6c141408780e201ec00a80730126022c0f288c1022218b404b805900a6006400b91010a1e021c21980ed098a12bc4734087833601ec04b809301de021c2fa9372833701ec02c8097012a015c39c86d10d6901ee03d819b03660c1c1a5807100e646dc92f8515030a06b41ac869526020714147435987c20fb4596925f0a9e2d3437d8e05267e39a442e8481053e20141d781771642120c8d79060851f2cbc9bc858104921c2c039828f06b227442b089d286b3379c76b430780e64692141c70b04924de434a899500521a3433f856d211a04b20d9c19b00f601c403981b306960fbc33782bb07a20c1c005828324bd0c1e12493790d2a12a4310856b1e350a0e0b9836e836701cc8d2807a835b0eec03d419b80f601cc538415983661b6a0abd0970949050e0cb82ee81f30d342ea407b80f603e40a1807302ae056428a84b30a9e163c1ad415980e60a0c0ab807b01f2165429081190aa210543708e4a82af01ec14180f9028601c40ab8981134e066c5fd41578b2a04649ba84150dc2269a0a1c07100e64de434a85810b2a050c3798073096616041248071084238a41b841438c5a257c4c08cf702ad03e6141807b00e603e40a185150b9612ca0a1c70b00e201cc2ca8521024e05640a185150b9a157a0a1c9851576432c2b7824104060df475081c500be2b7c8ae8a9881f303e40a180711769050e03885950a424dd408c8415090e202c811881b237e269c89889a481f31c2c03880730c5a09249bc86950b2a03e45da835906762ccc2b683ea81f309241a5930107a215b43408abd264e4a540a190af264101ee141807b010f06b43858071160601cc316824926f21a542c0808701f21bcc1c48b19274a145207cc38900e6404c9ad80f9046201a41838681123e2af48568aae810f01c48df807126f216044ce86f30912263203dc07b010d0a3e1248bcd051e0d7638586eb0dde410219dc3891381021e038859d26f20d7426b407b80e2021c039807b0a2a0cec1c492de86771364379848880f701cc31680710e162c0c03d428d979a1f944b1407b8a2a17342e7855f051a2aec19d84d100f605d44e281c712c5021e03880870b3a4de420f84d6810f0a0c385808686771d2408288b0810f148c03880730de6257c4c6899d134e161c24485cd0b9e184c4ba8937010e25a419d84df10b24d1410482112446254226cc389162d0a361c489dc85070a0c038807309b2158c2e884b30a2a172c146854e8ac7158c14144d9850601c403985630ba213643168bb50d1633dc3c844d989b2066c4be858d16a117462ca8521024e154416e8b3b06de1e3420087cd1ee1158e12493790d2a188478d87b70ac627fa141c28300e212a41aec07100e6107c2a785150712172c1ae8b168a9f0e24595441f8c5a269429a8cf7133a26345da854e86b30e24567428380e212a426b841f035b0a0c039851500e601c40d682830b260e240ea8b21162e1d6c3f18ab6850701cc03881ad0bde260c4ce868b0c2201c403986f3132e257c4c6870b087e161c5d1833706b20bf42b08ec705063faa28ac389164d06b626c81ad0a2a170c4d2859303aa456228ac99307122c7226bc07100e621a2259c3891619107e03884a900e614542e8841f0ba21a8c379897507122be457a92df0911107e37984d909ae20dc41287d11002140420f84b3090210ec2eb86070b0e164c4c445d18ba217342d2c5a5164d17464ba855f87122bfa28ac523179a1b8a26cd3831649135e57e838912e512a638586950492188433f86c720820d2c3778f1b09e61d7c6768cbf251a010c0468dda84331bcc2e88218892b12548b244478de61a6a038c12500e24ed403884a900e61bcc45e8911123623dc46f861106762e8c48380ef11de172c21084468953) (q (ReplayFast.packedGroup 6 0x1bdc58c8c2a872b06a478341e58d2e22940f2864286cb01c468e435d8352066a0d6c1ad04be09cc63b419b83363754654435b8dde1e5a195c6f50dee2c32142c4290add0796385854b08562c6a0d9c6f50dee2c1a0c5cbd31dbd034e2978b67241e16e2053c627014d02a63ca9070814f0e6c20c40a58e1e034a038c0a7014a01c43168343012a015c38580a909f6159c1be40a7836602941428125014e18b403888b705d632d40c541b3814e18b403880a5116e0a1404a808b06660bac44288af0905062e04980970be218b400c84330116011445b832b031606cc0f28f1f084223a2053c62d00e2029445b8285012a022c37980ef0b363d1c09293b51da20ccc053835b09b221143f9838710e10d6e077862d116e0024443888503ae1a72142c0a5002e01c4316835b0f461b4c116421d81de0d0c04b80930e1620b42ca85210bea1c6c37893730cc24dd2108c24d06b906361a18285219e059410e87a282f329644d98a570772291a052c211031a02940bc90d3231905e6108818d02f20d0c052870b00e20e541b283f91506425c8729165173d0fe61c585d286cb35945278a8309260d921cac395071646fa1cac39514b6171453743958b86172c52c4211831a05e43d1821d219e0d0c038862d1e6a041c10880a5031a44b44e34211a096142a0c6c3f9014a063420f8472831b0e5405281790e1601c4316859b0e3612cc1088395014a05e4038862d031a13661c3935a89671c2c2cd871b042206340eb439587f201c41b140d9872a03621fcc0a50b960fe425780a508e701c488843f98e160fe438d807102f202941ad862d08e6063405280710c5a0e1c108935a88e7173c2e18473031b42dc085818c88e726dc108c2110d310fe6052807106b6166c1f0c4b322210e561c3838b12ad036649f8389146d02960bc870b00e218b406c80a50686433c8698ffd1e6a1e8c07f801f072a145c38d90631ebe150482585ef151e06a47fc8fcc872b05e406c80a51ffa0d0c38583950f463cd486790d320c61c6c104801f01fe01c431686990a82412c2f7881507c2163493843e18d120d0c8e18bd117b62acc2c3856117de19a44b54395814a145c06c432582961a6438d418f90aa0f9c0c7429f8b060f820f3c1e714b5029606c8125014905a61dd8324814b05a403880a5083e24cc52d8a6724ca1f7478440a5814a0a7c26c82cb06e30e1c58b42cb8a7e499214fc4af0149083e1c38b00814b01c4107858d16920294536420f80e21bcc5198a57077613820f3c387160905a606c812501b2166c31680710e161c6c34c90e104221a240bc818d02160a7c80e8de30aa2272c20a816920f229ec1078b2682d31c2c0bc80d90b3618b4038818d0e361a6410890e102160a7c80e8de321d608bc16585511e1643dc20181690cd2048423985070bde079c04380c522ba397c1c383e7272a3d8a14fc70b003e0d34126927316c20df20f3c0d90c5a01c4385859b0e361a640bc818d0216438437990eb203a08bc3788de30a8e0cdc1b8829f0e3e1ed44c78a4c831b166c385871b0d324384108893b0ab21bbc29385250242407412691f706fa22ac1ed87210a761d1c1998f6481b314e41ad81790f4608741a18515031a433c06c81e70a220e5429680e50e160fe438d858107161a3c2a443f9868601c4316892707f2414a28ac5390a220d6c0bc90cf0f46079c385859d0b16145229cc1e70a720d6a2a4cfa1133514b61c58978872b05e41ad90cf0f4608740f385110a5a036429c8127072914e6316807102f227941a1870b124e1a64541853d0112425c8b2850710c114b60388179219e1e8c10e83430e1616744bb81650a2b249c28e838b116914460388a7b02f20d6c86787a3043a01c40f3851501b2082407283430e1618b45318b49128616342a481d50fbe1f6c40888010a7a373c561875d150229542888a768a2b433c3d1821d06861c2c0b2892714c62d24536851d255e16b21f0c48907c226ea0f3c35b225a05e41a181e7219e007c038862d0f2a142e38586990b5e0592262c4c51469135e033809e898b0e2449e43ef871625521b8c3b3077628c2106cb270b962c320bcc179041a049479a90d3231a05e4106851702f208341f78371098a01c4196862d1e6a434c1a1870b023a1e8c2b390cf0dae10cc865837d20d61bac090921d243222ac96684d187b63a7401e850719751316316848700e21a62243c70b0a2e1c6a1b8cf3521a60d0c38580710c5a45dc1b885810e361a243d185671566447c1be8bcf10ae0f1490c850b258d0fbe882820d82f208341f7848380e21c2c24185990e36121c88884b3083d121e3448071090e131427f838725122c12262c0710d12121c196862d04660e1c2548eb30b1a2c32254c3211525120e196862d0466131438d84a9090613441c38a8d160a0c8493c8eb289a30e1c55c87c11519120e53d84830b96161c52b44a98d12135c26884a909b30e1c55c44d78d12121e8e68486898b131422144d194f61a3c1c38b1114762c12262c58109061a3c25484b38b9612be1c38b0c89531bcc1c384a9077a447c400885710624b1c29587dd0dba209c58044a9951228ec54343718de60dc2243cb4920f1120e88886f3239a0dc21f7c179024a01c41f7844394f6107e1c38b2687df05e4316870b0b361c6c0388699042217bc196820d0466) (ReplayFast.packedGroup 6 0x48d41a583d105fa0c048be905f1aa248841778e132086425c0bc8307070e2c344e889cd0b0a112a0bcc179060f23ec46a845918b10c06161806d0e160b4413f834b05b30bf493f427f815a069c07c82af057e0b0c38582d100da1c6c17d811d022e141c0908139060245f482f8307209e41446198adf04f2253416c827f15210c1e16292388603056c881816085f739fc12991ed011e4bfa168c2af023a01b40d3844126e105e64d889b3083a05e213fc2fb141101b6161870b015a03e40d382af057e2864036871b0c823c2c0ad8835060101b60d382af057e0b0c385806d069607c2036c2af034e0afc161806d0242427438581a706b614320bcc9b1136626d41b689b880db04e4157815101f2053c4e58581034e0afc161909d143210544f9870b1a8a0cac0bc827f05a24d64036808f04a60d743208a6485a30b4454e427f93e609fc1c3910c82f310540bc42d186ee3c020bcc17905a21d82161c0f9034e0abc161871905c10bee17d838713a217644e942fb936a17644db42e19826410a161c2c3057e410c56c8b310242056c0f180c70172132a0eec1dd26850b0e2149042857f40742cd893b0aa210ac96a42af81f22582153c61d03d50a960e68828848b3b0c01041dd9f9e118c2378fb8839b187c10f8648838741d44a741a780e2070c07cc0ad01f2069c0e687110d2e4a447ed871b0c3a165421741cd815a03e40d382250d2e049c29b41a781f204941b24119836e01d207cc0ad01f208941528697271e3d9c08e853681f303e40388119182e30045df90bf06da2fa208cc0f9054a2b8c2cd897b00e22da460089f9182e307c60880e98b0e03a207cc2a5015a01c407c8c171802219408c8be9183e172c0d340f980e20a9405680f913de0a9c08cc70b04921a5408e81dd039a085c780911d123d03e63858071015a0a94571859b023243ac1a682410bb603e410b855306fa1544101812105da0bc48ae84bf24e610ec2eb8244854f305c6008be9034e307a122cc01183e091461042a5815a0d94153870b0d2e4a44152871b0bf23b5a153c2a706ca02b42838013044a1c2c34b929112ba2c0c7ed871b0d924bec30e859d065201b401091fd217221e487a85ef100d0a9e0568365054b1c2c34b92910e3610b42ce42a3898a0e1c1f7429f94da29fc8c5928714ed09d6636927d08a2102c2dc4247a4fa09d4123428d8c36002a123c8cb0985091637e93290f7649aa0f2c4531fc905b637d82bc81e719f456d40f18e7e217426f40e9956e1fa40f240d38926034a056c0e9088603a407883e1015a03a407880f302da04940e7420f8b1a3d620e7c17f03ae12bc1c38371039e2caa0ebca6d14c629fc0d3c58d039d03ce03881c281e303a4056870b00e2166c1968a71038603cc09281a90bde075c0d380f083af0dc41c3858709523dea078ca6d01e228f20e1d26f1651069e0d3938503ad05b63488a1702d905fe2c68587041e295a0b6c70b0d2234d48e38bad178e00144e740f38a461fe4215856f113103a6056870b02fe345434b82c3271e1c6c2c080e909fe1d449a68be317fa0cac60d8b2715ba10fc0798bf9231a171460681c30d92091c60e805f05921f2c1538f3c81e72ff437e8be302da175c0d4824501e63072122c77f0386427415f416da2f21fa499240e9815a05fc34b938f1a2a03a42e5918d173e49540e1805f02d903a6056817f1a2a1a5c161870b0e364e3c07441cf8df6177c39f82af10ba1f9c3948803265503ce30a833481d30cac0748bed053e300a074c32b14e216040e785d7035217842ef85e317a22c5c47988f5159a0a342818501048a2e9c23681c309aa1d8460280e901e61b7428c86bd087a0a94151428d8df64d346d18c5507ce282c73d8ee9138a301435d8838848b177c0d484f90c0214045d38c1308a2070c3648c050d7a342c82e8e8e839f1bec31e41c39826186c1fb81c30a6244da0bfc0ad024a01c40bf8c1700e2073c2e58be883cb21743f388030a55073e03881cf03660b842448c00839f16345e5417f80e2305c0568ae300e2073c2e7817f0a46256c50f417f8b86166c0bf85ef17e2303c4198bf70b0e10fc4658fe4839f01c41708b29180203c637b84e0815b25840e7870b06ca1a5c161871b269a03c40f2828d00be049c2208643103a045414280ad0ad2240a0f2c1cf06ca03c43858697090903c638586970e3607942d487bf085a17e40788244839f1c2c1b281cf0d22186438d8d35238e0b0c5d68bc7000a159482042c38e161a448e38d350c32092489e834f080244da0e7c1cf0b490a3634b934d0c360b0c1a5881c839f25841b281cf0e160d2c34b934d051a207430d86eb0c064a6c0bd844085870b0c294833a839f0d9434b88a5051a165418389bf05f60e6c42481ce86771a5c9a6870b0c3626645c1877e839f0b0c3a7882510ae073c37d86bd07ce1c9a17dc3650d2e2294146884906ca1a5c452828d0b2a0c1c2c0934d137e078416183b91b463c1c19d8643103a0a1417d43b98d921bd41488c2c86770c1c6d18f070c3a049c89b853705f50b0e34b934d0e16186c4cc877f1e020a14161428d86ca26fc34b88a5051a1672183c33b060d0e6e37b8924851b1a5c452858103ca186c1468395872a4d6c2e185cf0ef90e562f786c9072a49841cd86f7169a31021cdc48912590e562f781e1072a))))) (q (q (q (ReplayFast.packedGroup 6 0xdc000800921a60fa41a18073012e02540458f350666143c0228ea300764d947b5403b8a7a088a014c037012e024c0048d9d068601cc04a808b205a4c4a004c001024a000401b8097012a0064038802900764d942268f6b006e0004014808b012a011402b84fb001100ee45c8387111d00a601b801900521c3c124807b014900a601d8037012e006422a80a5006e025c04a80930116014c00c80550d2e22942878ec9276a05542178f6707b60fa49488643245a00a41408222814b00dc038891680772b8c01d407b8c321a4c9b6403b80761a5c9c7403b806e03bc03888f1121623fc48985c301d100060008037002a08749d38b38800300dc01d9365012e025402b801700021b3c958939109f608aa000c961006e00ec9b280150d2e4e9c4528cb5276a04444e580010b020b741ca89108013022c04b8095012640b400b8895065e08ac04340018012024c045805300aa077c0768dbb000222046d4403b806e01c44368389071622e4039888e806f01ec01d8037014a186471a40a58076049401b807300e229f41c589a080f700dc03d803b0f460884153857c811313f48ae82ee80f700ec092803b0e2200dc1a1807300e2433c3d180e501121c6c02385951b0214f4052812706fa044c2b2856d00f607ec14388610c56459428340a58e2201cc1a1871b0b2a14f43d190d903ea1594047809d03d610342878860811300dc039869880f71c440399219045a12c40fd85130a52301c03d912b00bd01ee37a807b0fc2150c60b858f134101ee5538844807700dc01d808901c601ec07f810d068635fc34892690e5901ee01b803b01120d0c07180a5049a18643878343273201ec78091c6811300dc05480e301fe00ec0568ffd003e412c3d18731021a0394869870f068601cc03880f301120df40a58d5125361c6c829840508161a1c97180a707a246cc7a98dc4811302a401d803701c603fc0568ffd003e412c3d18731021a434c3878343049e0a0408e808920c6357c94588610a0e4ff427484d70991047612790d3003e1c3c1a1866912d604746f192f112e20de4184411d8cda1e8c140824f068601cc0a59053080a3c8408e8435023d04762f7807121122fdc54840ad806e01cc19680a901c603fc01d8731021a0394869870f068601c424380f3015a0df4090814b1aa2414c04392cd0dae486435f88ab09a241aa056c567006d02a601b80a90f460d0c01d90cf014a0a04081870f00e60fac896859d0e3619b4002851d0b3a49fa054c03701c6249c01d80370686029412680a8807700dc1a180730076434c3d190cf02061c2c1f6403b806e02b401d80f984521e8a01dc0ad006e038c039870b01f20d0c1ac80ff0f4640d40a58d510e36190417e9097023e00ec28340f98e160d0c0398f35219e059411087a281e729a453c818f14b9038e8678036815b00dc056870b00e60c9486740ad868601cc385818d219e041c1f687a2806f00dc09282ae80db13b42fa4037834e03e430c870f055e02b403692b1238e1a449cc821f139e166c14080e30eca10bc84e872d08024a4c0798903150a00da079c5071a8a03ca071c61900d2304c0aa824501c62c7a07cc0ad01f2069c08e8ec3055e0b84385871b0b362e7c0e78442823b061c15780ad034e01b407c870b0e3204a408e830f066610d4910809102c10476157870b01f2061c05681a700da1c64094811d22fa44e402282ef1c7e068208ec0f90e160abc05681a7039a01b408e8163208604840bf815b033a0dd416c417f824207345b9817f05ce13f41d29089034505fe4198f6502fd04a631d8641023a04a4187833302420f6c3a38c330696028c46b41298ef60bb418a812107b60d2c15b812903e1061e15780ad034e01b407c870b030e07341529043003a06a438c81e702b606b409082e305d206740d0850703ae369a0f3d17d1aa206920d6c70b01f20abc05681a7039a01b4821883302b604840ce817f034e02b4036870b039a0abc821815b02420674283837705fa047a0cec06922ca105c0d0819d212d06a600e82a510661c2c89c8719035248d484481ad0a0e05fc1748dff03af09d408f417f8a0e075c65d817e83af4b3453d8a4f03ad06b600e80690cee2ac20d4c1cd04a60274229819ba52e047a0c3c1a70e160abc056806d01f21904465824b1e16265413c837d12b60d341428507030e1c646ad819b02fe06b464a8605151d066e385824b06fa0d340908279246a2a5c92e863124722b1c4a685ef06ba0a7a0c3c12112b6092c0ed814f030e05fc04383331bd6027417885f7032e16ec1ae417f82fe079c2c28a66830f076c4ad824b030e4b341998deb013a0bc42fb81970b76066c1c38b18830f293c0e78a7a825310ac821406d80da02b40d380f9030e1c441a68ec3043e1a44125939d06fa0adc158812907b5061e05681a700da0d3410f801b03521c3c1268625030e2dd20d4c06d069a02b40d3821f0c3e03e4385824b273a41040c3c37d056e0ac4790406d834e01b43879399030e16641574187830e069c03686190e1e02b48e386912562273c140827f0a0e1cb484e8cb1085e378c98284010bde03ce0d480f284ff471c348861908522c7c06f8244830f069c15f82ae80db0abc092806c82f3061c6f881871a723692036c2c30a0e1c2c05680f9034e0abc15f806d05a21c6c17d811d04fe) (ReplayFast.packedGroup 6 0x3ec7d7851b230503a657d8a3f20e60ecc3c283f321de1ee407a87af019e1dca052d1e903da084c57d80550f7a33447308141014a04241278a96814b01540f6821315f602943de8cd0814b015405291e900aa009c0f6821315f63bac1ab8e61035635ec074832d107e0b3475d8db48357452c9b18ebd059a06ac694424f81d243ca126ceeb04c63d52109c055004e084c8ab8055004e08bc1f391e91c8a09a4641422f9dd609a466841ed80aa0e5c83e81ed05c60cb2109d2cd21262a5a0f6c055218202968f48a9680ab009c4a483d7042641f40528055008a4b3202ac3d704260d146ce90c1045e03fc4a4919b028e0714914907d109a0154294879f23e20c7418a80a503da09347bf41eda3e20c7411783d7042643040a381ed07ae084c1a28d9d218208bc07f89492336051c0e29229109a0154294879f23e20c7418a824da3160dbc359422f84260f5c3eb90c0814b122c0524213842625240224213a50a009c8f8830f259a28f20f6c3f11d15009e0138079863247c2013c24f049a0c4c0f6821306ae0e5c57d8ebd15e60bb45148383152e24e40138a9f19a226a41299135212609441b48d3b013201e2109c1ed049e0934189821315e60bb4117421383da093c126831315f60994109917d05da313c117426586264f82117ca2706fe28a2109c24f04a20954047809d20ca19b428783e525d107b612690db03ea48bc140808f013a41940c6866d0a1e134c57d89df045d009e0138f2b03da3d54579821327e5094e442801f16810936127824d007209dc139827d1efa3acc86d922f011e0274336850f25d1093e1868ee108360cb2126c24d008a44e44a48a96849b330c1378c9721ba0f94668424b80022d2c1bf8381160a01cc52d4249928a14cc74442459e1e402432d8fe0847f3c4432a8fe2844705fc02f421d874a2e92108c6ad205d08362cf84a683b740d408b41d983b2076c1bf820c83b701cc0ec83812221076600091da81d71c2c1a187a321a603ac72b852907d903560348f7501aa315c68d86ed0dca3c0207ec17705760872075c3431b06412c758821081ab05d429886e280eb10cc86a407186fe28ca02ac123253101060208c351f86035402a8ea11eca087c1128d27244d01560388041186a3f0c06a81d900aa01a403a817f085219dc8b29097074e4a846c54075808230d47e180d503b2015407584410c9210a401082b700e903ae3bd830b00823f0c02a8c3501aa14dc03881d902ee4ffc2db8aaf0d2e10d206bc001245101c60208c351f86035402a80710e2614da03ac3d9011a026c950822280e3010461a8fc301aa01540bf871318250106038807503b2186c52580410e261dfa020c07500e2186c0ec8a4b01fa28b412580eb044a010406b84bb0c82421438a882a81d701c44ae80ea83b3035c9b2817f15c2008206bc429092901d61268069034601c49b280db01ad01c6034807503b2076c1228c47098e3ccc21482490346093c10f822502fe05cc0ba823f258602740388f64849f01a40d184c71d421dec8c8923d091e37b48fe8173244d092603a8245188e10a479980fd01ad091603a8ec90492094c122824f247909161248ec9048a01d403480fd01b6068a129c069044a1a5c7a38ec3048a48e407e92dc849f01a4320817f1d3e1f12124cc13085245942718248849b01a400f801d0852489c569828e80eb28b41258249182601d2125caaf018e088a03acec901ae28b403a84a684931a5c94b92492479035e122817f0d2e48f203aca2d00d205d429889c50346493c3ea81bd01ae1c2462380750de218fc3bd423f952a19dc8e9422d8bfe4a0a111c50f155d08766dc924283ff170c3a541f190a242520f5c6f70769079e2ef8587214d078639c86c483bf1b2418d9015001507765c78470835301cc89c40e389a606a407140a5868a02920ebcf0d1eee099467d41cf86fe257a0d9c23f03fe19c20d6c6f3036506a623c84671f1d069e2cf85ee833b001c263418d8e0e4e620c3c61b0eee0aec16282f500fa4d8206cc5210b2a1c24054d3750aa610ac6e9865680a700041eb402b80022522002c0050002166c293852126f244e435c400583c206340ce86950a42148c0028559249a28b40298b9720ce077406c82a30bb20d8a002c18d0d2a00140c386ef0a9600ac054832d1bd638041d48ef88057063400281870a4a4074218802b00a6063429285270a42148c37786eb145a069a015c69503ee3d9401541a78d2a48f40d3866903fa1acc87f41a78b56081c18b8cb7024d06762928521145a11320c6d0650dce1484377854b145a133c0f0929700762182002c187000a152c8e340058a4a1b9c29086eb0d224db429386ef0ab2001495841879da20fa20bfc21f004105960968be50255058e9d083b082c307e41aa4155946a0dfc5214129959204a413d826d1db104a665c82671939049e02f82c6824300043cc411d88e240ec5ac40ad815a116c23a8c7c823319bc3768080822747844a38dde81e715cc2bd907481df166c4ad86e70e3503b61d18d8a81d3026471040e39996117c66740ad9cce11a463d40a9813a4602053c47b08c2332a052c671061e0e5a04ac1a50232068a045cdd7075501ee84b849e80e303141994053945a4a5a01dc1a5034606dc953403789ea46aa014c01b0461002637989ec8003000409280290e1e)) (q (ReplayFast.packedGroup 6 0x13c30b87b30f6a201442f84df11ea036409f88ed0bae1ccc427886f024a2332040c0810305062e0268051009e23744828b430c2d055e026804f0f5a055c30b88d282af1fac02680510a3d0206050806902e602040ab85ef01b2243c472891d120a1da4476408183da02020abc0a1121e066403488e511c2055c384890502e601240268051009e147c2ee87f11e86208417383a7074a0adc8cb8e53088243943244157809a014402780e1123a24148678743077622ea050c0690b6a028448788e5014e080425184a50136007420783d91bc61dd4070c5cd009a2414466832311e9029e0bb82a28143038417385b5097a065c03181d3121e02844e281710b6e2afc74c9075042e0784389871512320b3c12440a1921e038417381d30412060c03482690332018c024816f02e6029c1ff8d5b12322b5c6c680a111c2062c0ab88e48317013446488eb054223f20abc0510096184425b842311d903862da819900d20124026804f02ae07bc0c580e111c624240d486f30766185c3da871f03b2171c13388f90aae47dc55f418b80c601a407e816f02e60aec8f780a704d207b40c5426580024052070c15701c212740c140e18092055c2da84bd01c20bb41328abf03050996031806904ca346c0b8849b03c24122070c19705720b9415a86af00424afc81280e10de21c4c38587070e2a4054135829515f6397a0f7c06903a60b141fb82b908061c6455a842e82af12f403481ef02ae243c151c8e50a020a7a0abd2f502ee0e9c9bb81570e261c54169429f8b9a0134028804b009e237430b84b50fa61eca0f7c0690b6a12f40cc804905da0a7c25284a103de05dc0b884ef22ba243c15185cd11c90a8e151804f0a023d2c7a487231e510a8e026804f115a0e7c468429f85da01a497a84bd00c6012420884030c920a7c0b884990f8e3cbc04f917d06224b8c34c8860853f103c208801d0b6a128c04d83d90eea378c6494287a5424b0c1ec428581d2257a13fc6ff073909f645f8381111109ee4638385111909de2e785cd10ed09d6000887282330aec74d81191bca1ad2133c5270a461494134802084c72c240398a5e840b027410240e9870603a2082c069051e311a06cd375216e0b7400085210e12165432b8401020a430c13a93a704c6099c86582031d423bbc95880d884eb42dc0008bc484e70324147426f9f6a0bb2136d16705e509a600f82658c520ae4132426780424e84810405980b21c0a132c6b315d21ada131c021274e044212fcb0f00bd094e3868b8082b30f040ac4251811e45b2127c5290ef109361768a1c847b20ac4658470843f087c96442399fba400c32d8f0c812f1144229801f0ccd00964c2842d0ff2009201bc0970e6200da11bc10d07160e044b3422f8a42195a115d2831831087e00d801521d646c20edc17313220dbc4ea8de50d65073e00b822a82b318444fb412f810e043206cd375101e0362056c0ad02b1043607f8213147903fe0008a45043e073c4de83bf14f6173c0868a4d216641f453182090b1a093453d810d149a42cc53190c101fe0d140e789bd03a2000452288950882076c0978236821b29ec0e789bd0b9e00045228895071e0f1c1a0822f01ca03fc0868a630dea08f40ed825114aa0dec1278239145d09462c685cf105e107485e424f86f612e20edc1db168108f653d858d039e26f41df85cf0a1229f2117ca7b039e26f40e883bf0b9e0dac1b3820913c6298c37a858d045e08f4126c28314f908f60008a4506820f1c53d81cf137a173c1ab8895203628bc71382399cf22a020e7c001148a073c087836707061bbc4ad8942845f4abc6d18a7a839f000452281cf1286431452683c7021229ec531858d045e072c0068599046f1574536422f833e06948be8ac70b32324a10fc3831285009e9b280268427000494241c1803608f2076c1c101d907b6310848c839f0e0c0008a44830f1bdc1e0884481ef03dc9594027804e061a0d4c001035106ae10182f0835306ac0d48a48835701cc577837f166906a61c08b34830b288c3458a1e82b339d4736845d190d00f61eb8a9b0079050600083de8277261401040fba2c6056207ac2ed056e0082074c00107120e2c067ca4500e62bb2053c6c5236901560008aec807b27ac0538f8f08d2333a01cc1cf12cd00d62db8778804f186c040821f26f612740104025a5ae2874970803c801f13e492b400d80aa009c775800d045e093412f90511d7900360d480a500aa37440138eeb03da0d5c668800d004a04ec1ea81391c16033c00780351eaa477c39b931b06d60d9c1738f2b15960fd439740358372008e06281e2801f374470580cf004a35ec69d8ed4801b00e40528055004e00341178dd10276003a006c0a506ce0d241b5803903da009c57d826904fa4b346e18f15018a04ec01a800d0d720f54196822922aa1a62007c0a506ce1bbc2a98349068e0cdc0c2803903da0d5c02a802715f630dc7758dd1004a06e409581d901d23d5417c91df0e6a1cdc87d874121de03d407d800f0a36033c11b82391c160dcc5638d7b1b6a008c16682db1e563c5c8c18fae81d302941b386ef0aa6009c02a81d903da2bec6e880251dd60cdc1b5818503960d5c18f80c51bea3cac0748373035605046bd41ab86d60ba41964141804a30dc43a8db50e6a1cdc16683bd21f643bc282911501ea) (q (ReplayFast.packedGroup 6 0x16697c85b909260126008804900a2013c43f890f123a49441df85cf0eda36bc41089150d4e05fc03440118002004404a80590002004403180eb00a6170c0268051113601d44534053879a014a02cc8c506fe22ca029c04d00a2147c8a2909480230004029834506ce014c02c816f218a0d14039809500c6017c0ca80110142029c03781d50145029e02480510096013c6a18d4d05820e9484b8e52814301cc028804b009e41bc03780a303aa350c6a98d4d074a1ab46a387231aa901be03988c70702223202cc053218a0d14039806300be0134028804b245637a41d7879912920b047698103014602846f78d2b00b201ba051c8670702218a050c1d504f50256031805300be012404f80a10129027e00088cd06fe22ea04ac3450b4101d60c387f30a3d014e00088dd00c6014c1eb804d00a2012c027861707921ed47038d7710be065c72e8075107a233203ac04d009e185c3da885f0f661fcc02885d700ea231c28f84df118a04fc46140758bae013402786170f6a217c3d987f30f621e6c02880751146147c9b788a1027e227a03ac3b30096013c1f882de80a7000402985d7009a013c03a807304fa0e7437f88cc80eb000402985d7009a013c03688a904fe229a036c00106fe2332029c04f00ea01b4029800107ae22fc1e68f2c80a701b402780750792014c796406d921e01d4053806d0096013c00083d71ace065c25e8e490c023ca2044c6a50daa1c7a03ac06d00c601d40938287013205d42db8f730e1201ee385813280eb01b4031807500f61abc73e819725822a4203dc07500da4b0402580a71af901d6031806d0112025403d806d00c6243c960809f014618040668eaf121e012c03a80a70e1216646a38ebf263903360b8818a8147012c04f85fd014e35ea04fc04b0e4635e204ac07b0d5e018c108806d0332065c25e890f1cfa027c04a80a3158e405c62b81828147166403a4095832e06643c180cd012a028a066c0490bfa36dc437813d1902405c06d8183037e0ab40b240a38316029c0b884fd1cc1027e3578e7d0f0601d42ff8601013e166409283d70ce5027e2ff8601012a3784437813701ce33ea04ac71901ce299414d810c80f71abc031821100da243c03d8197097a39f404a860107e23de204ac18b014e05c427e8e6480f701b403d870900c6243c3578211009602546cb85fd0c0236646aa8599036e3afc7578d4e812b01b4031808989c61abc108850f0a0e4ff40478c57121901ee48780758bbe23d2036c04d009e01b4487818b11ba212c1ce86fd11e901b6487818b0bbe212c47a406380ea01ec031806d0306210a036c07b00ea018c03681830f4101b603d8075207a01ec03a818300da01ec031804d009634f469f872300a634c2036c0630e4a01d403d806300da41bc4218d8b0b661bc42fa804b00a2013c6b5809d09ea13c43328167123101ee03a806300f6022404f806d0129027e044804d0096013c046809b02de34bc15d84a70806041204ac06300ea01ec044804d0096013c04a8d2f1a7a0acc3d28d3f00020f743918d30812b01ec04a83a51eca00044114095961e05cc031807500f6022404a808f1ab6041204ac17300c601d403d92270112012c25d84e3220e294c1398f651a320e9c3e292ad0ec6425c6f187070e2640543658c490219022602480510096013c2638d6b108637dc15b82b3043a3d4c6bb8d93208a027a03dc00100c6012c028807b009e35ac15b82bb108608746bb83cd119901ee03a807b0576298410084a50946103c04d809480f701d403187a102de000403d80a314c212943ba808880f703b409884a300f6346438588228147012411d8d190eee0aec8bd83cb0f42416c277816f12523cbc903409f8e46363a04ac7751bc6022603a890f01c2239203ac06300920134025804f011205dc07e8843034234bc15b82b300ea1f3c0518a2d012a01240bb8843009a013c0258d2f056e0acc03a897f03421d1404f924e8147261c24c907a813f05dc42d8709109614a437893f10bd60d144c392bc80eb05dc0d087450082123c249898715a2025404f81bd02d601d462e409f8e8a271408a409581b20722044c0630092028c04480d92712148c0e4895b02ea00841368095021e0a1400080e906fe219a044c0a300c6027c0448bff0092068c42181090926074a044c04902e20224066849315050336028804b03c1027e0ec80a300c607bc0b8824900820124028804b009e125c7ba80d5098e35ac18b84e907fa383406682b9013e2bdc1798abf086630cc9c092068493028c124804d009e236c1cf8b2c84930104028804f234a36bc48a41ef809a012c02781ee8147018c026804b009e028c0f7cd2f1dba029c69841e19aee029e1e488dc8147028c05381d9009a013c0d4824b0766185c37a91fa82cf059c1328d6083a72a0c08a40a380c6036405181c98342485c0de89628147029c4874081809a014402788f90352092c952861680c7020403180a281d70cfc46340a3809a014448789050316147c2ee87f10fe6208442e884f119a0d2c88c83af0cde0f14173919716c601a6958891880c70204034890f11ca140403183c5079a0f24466911911b9018e03480eb00c60134028804f1c46380c7048315053e028c27681c918b903ae25e8b951829028603990cf020603aa040c0a10102243c0bb88dd009a) (ReplayFast.packedGroup 6 0x33a479d8fe91f223bf470e8fd70d3e08d202ec46319a2341c653865b0aed016e7d182390aed003e01080270a0e002416681010a42256c09a805300421c242ca800104b6070c9ba8d5b22a2029c777805d02321b2409181470292016c104854701520e9c80a83a123d63cbc266800f0bd2025462684791b09025622f846718a1003e04a800f0166041e22f846719020f9c66740b3816602d666583e718f902ce23c8db5031239c2007c00f1ce602c61f38f90801f02c467d8cd11a0e329c64180b3035e196c00740b188c636d40c48e80812b02547168e1d08c631c204ac0951c3611e4635409588be066202dc001004214844ad85950e121c6c3449375082a00240298eef0202070c6ad811922a236542eb8a110246029c19b805d01ca02c40ab816b1e5e05741d3805b0d9202d404f8a0d012a1c7c3b887a903260d844eb40b1934602c405ad25f20f102c64d186c9013e283404a871f104a1ea442b836127ee2baa054cd210a8d0026290895b00a600843848595000201bc38d93810d12478c9ba8415001202c42189347080e052414981df015102c600485950a42014c010870900de478c0808ec90276052486b8292801301bc9ba84150b2a1c2438d8689270214844ad8053137e04040108001256a48b49b18823051602c407d813b2746080c6ca8e9913aa034405a80090672041c2e78b270352162460e410793ba27c42c48a24816b2cdc04f8f971f52117c7d740b180de4e042ca870905164dd420a871b0d1214844ad8053004200042189347080e02a635889bf1422002492c8b28806f027486f803680a7014c2ca80010e12278c16e822f26ea4bb42f94053a6ea1654000870913c60b7411782530a42041c50783d517b1008602980210e12165400085210151014e2ca818c80431c244f18d1500421a4430c82dd00a619142d881ce804314844ad80b50e1216549ba80b10856040439e86410042165400093750a4202c4384873d1a2a48443208149065a04ba0dbce5f088500867a381c3004106ce34b88a483473a0c73b85a71be106662338c6e832f177422141958036007c314802105823a6435b84ef1b91064615483af075a1bb4591413f827e055c62e418f826e039a0c5cd0919ba31ca0c3c1871ce23a142348c80830f061c2318461190d061e63e847b1ce9060e4a481310a1d05ee0008b7882ef03f42a9417581fa039a0b9c16502dd05c62cf83d8809316ec024416f8b7a01220b5c5bf0091059e2e0804882cb125c02441618b6e01220abc5eb009104fe2f68048827b05dc02441378a520122074c1fd01d103ee00c80fa8073000401c40d3880a034a092c00d221d0486006838c81d309040d9403981d200e2087d33714a1003e006800e821345f40238149034903ee00f80fa8207164403a40ff9c1e3ec42d38f9e813f027c60f40fd8a46012207cd17d20a245a2078c575009103b645b82ea81d70c9c15a82ed132229ca073c5b90091038690b804881ab38947f840d38a9a10ca066cc690b4e336a053d0e5086102964f38824804b227401240a38de22b2c9d081608143003457d404980920206039800d01fd01f6314801b05820d44040807d25dd027e35e8c20812b141c37b8c3d011348ec593408380ca2b4c0d0408186a236f2031c063048901d68c2883a80df0034086405580aa3702036c1bb104501a620983e507ce393a031c23f0ca2193c77d40599e3a440c66381e301160f4c1d5405780b201cc02b8b1280b30034535405780020dfc5ad4055844e2852029cfc125aa187c3218a2b0c89003e00791fe80a32dfc0d4404f8d561b241fe84e904c22b52026c131010500361c0800116e2013402789e304b6000402880530b322d4c2c680a521820dac62f8b3d04520f24196800d152d014e0008b5f009a013c4f1800116a6063c07880e521822cf2028c04d009e278c0ec825b00022d4c5bb858d00a22d7c2cc80a521820dac59e820907660a0a028c5870595013e12d8001046d01361c38054809717742f28b5680932c8400091e6804f1a6419e4013862a015c87e401189222a8c358400f801e004400980011135004e008800f00da225c0398381110500460088073013d0046086800100920efc025804f06420b7c024879d0ede06441c088c6801f004c0078011004e092c00088c706fe2c9c1c189e310d5009e47c85c9077e0134028804b0a6a085404087f50ee20f0c0c98e63164d0046008887d0027003c008801310f6014c13a4013877e003c009804d00a206443b587eb0a3e22cc1bf80011189004e03985cf001e00440268051009e06443b587eb02ae147c445801301f223f41818daf1201004e1c088c4801f243c007804d009e01240c8876b0f5a185c02c83bf0b9e1dc400988dd004e245202cc04d009e243c02481910ed61eb430b800f09ba2372009c6f30e3d003e48e800f00260134027861711b9004e0248051009e1ec43d988210ede0e44353891900b2004c45d405980b22452009c01303222422009c01304250126008887e801f003c48e8049121d016611492b08093004413b887f00a2013c1df81910eda1dc44108088801f003c298852f0091003e02c800f06a605ec6558120801f01642eb800f03b201242498985084e366c2ca80d2801f0044028804f10fe243c48e925100920efc0e887711b5e202448a800f0c15)))) (q (q (ReplayFast.packedGroup 6 0x66021803702ba0214011801906fe0f3402580eb0275012e040937927021604580874d0495010e00c837f01022c9c00c83cd01020dfc00180850086000c2c38b168033000401b8b5302ba166c00c804b0dd6154c68680d88033006479980ee8097008c0388697000205740018ae316d6166c0428081015203bc29290b50aa227249a38aed0dee04240ba80d90096280c35841098002175c3e693f522ea2dea077c15d0b36000401180710d2e0424571813d0006069c02580ee821303f492540ef9ffe3f7c22c84311f9102a6011815d0b362b8c000813d0006036405481a700963ffc7ef8d110b0e2d7a06cc02302ba166c5718001027a000c042808101de04240d480d8821305740118ae30d92166c000813d00063ffc7ef90071a22161c0ab40ef80062dac2cd85d7034e03f485a89c915da1bdc9fa917502ae42045b740a982ca1f3405440718102000457686f700062d7c000808102ba03bc4e4808521022dc2011c0810886020401b807100060554000815d0212166c04285870bbe1d347ff83e507ce3ddc74081bd00450556006800102a904262cd80030216256c29386b922720422042c03702ba02040ac80710b360214085818908850216006808102f60dfc04289aa82f700340008081135a173c221415982ba00040ac83cd03161a540bd81ab03b1062e0ac83cd02ba000419e81d90b362b8c077819916f105660ae808103160cf40ec8ae301de068c0c9837f02b1068e0ae81d90b3603bc000819906fe03aa0ccc1d913c2192c4f4868b2002068c5af418b82ba00dc000869503160dfc0cc8b530357000c2cd813d03532d7c21f8fdd0347161c5b8419983160dfc0c9c0370276000c02b815d0b3600045b680d90b0e3ffc0268fa2831700dc0ae808101d604ec2cd815902162c9c0c4c5c302ed056604289d881d700dc0ae8081161a000c2cd813d162e10fc7ee8587164d00de29a81d9006e020407583cd0dfe057400081590e120cf42cc84430b1a254c0ff8fa30bae04dc02480e707ae15fc1d1884082b300dc006808106fe03ac1e68a350b0a1d3422140eb806e0dfc0ae8081079a03ac0ac8b2916561a2c0c48b170b0a05aa0c4c00102ba02040ac803706fe2ca421086ff079a03ac3848599164e16344a981ff1f463f1c2eb8137026217cc2bf415982ba00dc1bf853501020f3468a8b271572010a075c08126f24e042c08b2700871d3458b403781020004576800d021a00040ae818903160eec5af88cf27020cf42cc8d1516e22de43448b770b1a08640ac84210dc22d1c5508fc716f600dc10f8b6501d6010a0c4c189031714d40ec41898b0a0eec37a800109122dc20b5cb2916562c5c210843f08fd01c6006800100e104ee006800102750576040803882af45d45ae40f981f208ca0a3c09f08420a4209fd3a1056e0ea209ec003119634da042c13d164e173c0ab86fd0bbe161c0e881e7057a20043ff83c507921fb481187fd0d7604fc5a681470c622ca4578808522f62a4a0abc003162d051e240901102c904fe59385df270e25b43798b28827b000c142859b0112141c5939341162e161c61d925f1c2101c60388a4082772d3c1bf82628273117c12e412386fe2d3c2238b3e82330204088c00102032d4c1bf8b0c805b04dc2eb85dd0059036e06d8170812b062c0808461012904060808cea820f0fec0e0410199ca169c63540fb803600a450040f7a6ae141a066c7fb08f611b42308cd88043008407b80cd01f611d404ac09518dd03ee7df85a71c29033623d846d019903de07b847b08da338207bccfd08ea3f22010c18b1c2e11bc01040f18e0e1a444e791c681db095c12a8099003604ca06cc0570bbe2db206ac16b009213b49278030816b4ff409940b3849e1e62007c3d7001d02ae7ef8fff08ce33f2054c16502e9029e11e8641023d01ae00480fd20e901762c681f080a712045a28164808705940788653027d00de2eb85dd01e100ce2c691d6805b04f40244027805a316462292d908ba23ea010ce2f200a169c7fa400980360d4484d81f718964c42001c2dd00421c242ca8001000608bc9ba91510006014c4b085210b2a26142a880010e12000c1178053004248c4879811101260264046809b01b22ad419880430be6252c1218695052d000e00481010a42256c02980210e121654000800315c603b401392a902463ed401b9375006646f46ad8753035500ce39880530e12148409c80f7206603ec2a340278b2a0084029800900062b8c076844925aa040439885210e1200040a385790e7a414c10193a104de0f5c693800f814206da001c009059a0404290895b00a6008438485950002003c07d85971d92048c0a381490276009c39e81e9042e080c90682f105da435c8e284c11e5e208c26689d5107e05ac02e85e703e601ac0538003006638b47058df31c6618046b44003800603549418ffa806700cc2d38e87201a3eac7a68f131a5a02ac1828658814f31c40538cf280d701ac0548c6718de31943028d68815300cc23c81a31bf6380c7118e311a5a02ac17f865880d702a40198479034602ac05985a7200e3e947a4869f00d502ce0018ff3045a3fda054c095014e000c70c928319f1029e2d38c8507ce334a04accf10b4e33f202ec7090b2a00042908d9518620174083809508f202d204ace7107ce3e3a02ec05b00ba) (q (ReplayFast.packedGroup 6 0x234047801f0036005c001800b02ee17dc01280e1263e05f401f93a1004e2294832894904ae3a3409f839304d60432013c01f002e006c0468009001605dc0128003012217dc070817d2742020498f803f02ea03f42a8808f004e1104850818d1549009e00d80170d321cc48294025801605dc0858003005d002e004800b004a009c08580470d2e4d32013c025001202dc061800b1ade020498f803f0032084c0444025801202dc061800b1ade0244002808d0006007c2268553034a36b400780190023286c28089fa801f235462c845f02f1002e00b801b0122007c00480c3004a47dc05b84c7041a0dbc0028003089a02040478011001e154c0d2807d004e3a640058669015203e4894402795be023400d81fd04f204ca008c01b011a01ec38d400f804a153400b801b0122007c00480c323ee02dc263820d06de023c00793a10582004432f800a801f00942a680090186005c00d8091003e47dc05b84c7041a0dbc002808d00064754040808d003605c406180b70e260684378931f069a00fc00740258012030c002808d016e020400d8559099600940b881a10f85009606080b704da005c0ca805f0f85002601380090582005c00d836f00c6023c0054009804e007c00b802b027e017c00b805b0056009c00f813f0012019400280250069016e0048003011a006c099805b00c61a64004800300ca007c00b80272742001400d870b04822dd4149815b021601aa01ac5071ae5004600d801706de2882004c06500b6009c048801f00c6113c00d80350d3232bc08f8073129203a438582930a0e004400490752136058407b4073803e005c01393a100e607dc1d44073804e018c01a805b0d320194074829280831bd408c40358122007c013806300b60104227811f039a005c00d84410122023404787130c9203dc84d85070da2168c087805f0069010600b801b0882016c34b8065004e020403180050122007c9f58641008212ec07a866300be01c2020c05b27d61a5c0408005008201c603a896080cb016c0138091003e018c22780c90176047c0328caf010a19049a5832c80cb0014001808d01ad016e031801f023a016c9f580030a0e08f202dc01b00b6009c76180170882018c048808f0da2043c29b801f274222941c9405b80c6007c08e80270122023465791f7000608f406480bd097617dc0ba826d114a007c00b93a1011a023c00d87990ce24c441608126804f0014046802700ca2294914402f811a006c0964027803e02440328adf00c604742278005011a023c00d801700061c241fd8caf01e607d40fc81fb03ee41d4110817f043606d409b8171005e045c02d80bd114a0cb40868129004e29d202dc32d030e02ac452805b0c0204346b4812880cb0004046800500ca1a5c0388003245101c6048801f00c6113c00d8caf023e01c4008850680e3024400f8063089e047c05e808d011e0f7c2228073000a006c0be81171b3e29d2032c081011a0244002808300ca17dc007406580e2024400f8063089e020c08f808100360234002800327d604ac03a80418082019419680ca810701c40408063011e005c00d844104ae007c0468005019202f404180030e1204ac03a81a102e204dc051812e8107006c046813280e31a64031d06500971a54037402f8dde02440cf81a1017a01948fc811f089a15c42758021026d00160488005003e00bc900906c805f007c0488005089a000c22780710172031c05f80c5005e19b43488caf099609b404080190466021c957402f803e0244002844d000642142278071018e02fc046801b002e2c5440f83130416435c1f1894913aa4c2c657813702e238ac0104005817e031c002804b03ba00ba025c00520c900be00d8017005e000c11e8731251500be08f8caf00c60fea002c005018e02fc08f802f195e19040388001017e03140478257025d00be00280c7017e047c02586410d82000c06380bf023e01c4048808f249e02ac041817701c205d40178baf05820a32055c0ab01a633ac22f8d0281a711e48a740838102065a025c00500e21a62002c0c7017e047c03880b9018a023c3838691195e00143b3907521be012c086400581a60012025c04b027209c2038c0c7017e007c04880710006113408f80a9047a1a5c21880b90d56131c9278001017e031404889490106007c00d8e9913aa08340bb80fd005e0122041d015155501c605c80c7017e0314048808f003e006c00b8085195e047c2279085089a1a541218b15052e1b3c2658a7303ee252c5d088d8802303640428011195e143c05e93fd03621a5438980f704da020c35580db00e2435c0748eae81b7007c0fd81f712961acc106816081b302140088caf003e143c06193790239021634b821b020d00462838caf09ce138c272809b013a007c00b91650022017c0a080850e1609048514085995e00448b2805f00e606b40ec89e7108a1f8404d809d02820212054c7070d2a1c12042c1330256063c06d8085033e053422282d51ad200dc107408583b203940a4844505aa35a401b937c802307b400840718a1e06c44234067823e000c3848433086e1014201916b0102252c55784c700ce040a031c11f0c824a4c39e80a680b7018c8f8867100b615dc038847d199d01c67f0846719fd012e0eb825d08ce372a021c2d50b1a35a201bc2d508422cda011ca1304bd) (ReplayFast.packedGroup 6 0x1e0008009000e003e1e68b70800f001c00080090e7a1a2400181d9001a096c1e68b77019e05a45a94009810200049bc8027000e1cf42ad800109f2001404080090a0200ec011800f1cbe004427a84f11f5e038c7c8865b05123baa008c081000e0004004800509f2140401d800f26f21cf42ad80230086214c071400f800e3b24001800109f200349bc83d7129204c400b8043038a0f746c888230022004c26583cf001e09340ed81908027000c9964011838a04c41eb8709000642bc1d191bd0959002600080810849001e000800526f202040038425004e13e4005843f0b0e177c008801307ce0022009c131009a0792008ce7318da3a1a004c01118da397a003c00126f20204003802f004d001e040800526f2000401288cb1ce602c49bc800d000200144658081004a39cc0038039043e0f5c4a48131231e208c026814523ba01dc93680931fca0ffc7f48fe71dfa1804328822a800f0fc47b44005800200a404e9379000a105400386c907fa2a8c0098018800f001420a8029220604c4015800d26f2002427184e50a0e4594003814700be007c01b84591f2d001e28384e322ca024435891f315520a3c3148006803f051c02f80371f5d00260028029005600349bc801900261fbc3c484910011004e009802b000a00b40ec8689001a4de404080890776007c7e2402d883a1404125401f8842048a002c029005604c4006801f000a13cc278911d17e900160149103010200b49bc800d00561094280803b09f2007c098809d0396001412c803309de2abc118904d23960a4a019c1d9035a00cc2eb84ed0c1200d4400403b81120dfc5a34035955e029410291f3033900ce27b932d17e900b600f80290056072c9bc808100321e3c27484e309ca0764212860d10021f6c016800b201e0402016c18f253a177401986b10522403200fc02b0102007a012c025001500a6014802b8002000c26d4029805200040ae8013039600349bc825b010200ac94b81d9003200d421c846308ae05348f4806718c2325c1af8b2716562c3406783cd005a334201ad297006a2cac01d803f008717cc2278409098500fe0a691e900ce37641af8ec4807710942808bc2806b4a5c01a84150076113c204840d0986198c04486c9028e0dfc2558b468077053408f403583b24a5c0e58035007605348f480671bb23b141af8b27161a0f347c8802d80ba05b41eb8949005a438a01dc5f3089e1024261837f011100d694b8689006a17cc2278409081a130c33180890d92371c7e8809f07763bca01ac135029a47a467480671bb202bc0928ec50e760d7c3d5812080574de4006815d000200aa017c43f001500ae229814d037204cc10f819a805300040408023004b161c21240238016000c00fc4250b1a0442005c00b16bd005e00f844f0009004e0098a2d252e004c39e9379235208f2009c013114a1cf40069379002e08f428393fd018e0e64082821f0265005e38d8023135e2294374801300521b9c39e800d26f2020405f81530aa606b40158025002e069c2f28fab25ce402a00bc71b0dce229439e800d26f200bc00c8035002e2cdc2bb87550d163f9a01ac75f18da039a015c023114a1c6c374801300521b9c39e937915362ff4015802f0032005c2808247174d00be9fe920f0a1e138c073402b8e7a22940118a9b0e361be478c4023914a1c6c374801300521cf4011402987ae25240988f9b00da022c0a180588027229439e800d26f2004c95a8081239603ec0994013914a1cf40068081002600a433a4013a3960a72006c69703661c6c374800d0e7a004c011cc930755004e00686970e361ba439e81b3038a324c3cc400d8d2e1c6c37286430e7a06cc9bc83d7001a1d4400b8019253e1a5c39e81b307ae00349bc871b0dca190c3a8801700324ff4907804f11264d343738013097618c416480e7004600ac7d68faf1f56193c8bf402b979e119468740239f223e347cb8f250d3e2f3a00bc01708ee117c7ca40179f5a11847c840138d2e07649bc873d03661c6c37286430ea200341eb88930c8a1be40408cb10a0e044c00c80a70d920224028828103d6015442b80570e4e44fc115400d8d2e1c6c3728643082a1be439e81b326f235a400681d905aa2a6c2c187550a8900360d9869707ae1c6c37286430c8a1b9c39e93790aa604f494f80a70eaa420c8288068800b007c00b800d274200140158caf010a01149f5801b0882008c326813123ba043c01780a70026081a017c131003e005c9d0801b08821c240e285a30f16088c0594023810200140428045003e4eac0118e4700e100360158caf000a021402283d70032003423c845f0142332a006c3d7001a2bec0c0402b800a047c1698045209e02141448019001e281c1eb801105aa00dc6b480430a020edc02984c2801f047c1698019051202043648009001e3f447db8ef70cb6009e5bc837f1655003e364845f1f7a0a442c68bb880170dfc58b40098d92115c23581471fd10016000808f011a001400480b7001e002c013801f002e4e8400d81330e12069405982030ce1009e00d8081022e2524011c01f002e008a012c5850b0e092a008d2f300223e3c22c8f84802311ac22f8f80801f01bc00480c30032002c05b8081000a0244046801f0036021401f93790866045401d844f099605f400780108017002406080810122))) (q (ReplayFast.packedGroup 4 0x3bfc02a8601001d004600680cd0266208c8d8822505160f9c02a4007800a000c0ae859b002e1c1c078804b000e1a043418621211a2af4099801923620332003c00302ba052c0258c93029e0014078859b002e004400980310266026c00a400580f2001c02580070e0e000c0ae814f0296166c6498017000a00c409980b50136006400a80cd00de006c06a816f0dd632c40b993ae803702a400c80cd1ab60254231847b1fb23fac2d38e1e802b1d7c8b9802102dd0016001815d0296001c3838c93029e067c2cd80170102006c00e80dd01be046c155807f0de2272c30c91b1015a033400c920f0092000c0ae859b008207641f392db0009001e001815d029e324c00b8081012e03b480a8007003e04cc00d8015003a09640b18251061a00f4013843f00d1007e001859b002e02649fe82590032021465780cc802f000c0a8815c80271d7c00e80dd01be46c490581670cd60082008c0030b3240dc00e80b480170894005400d88a2114c00e809b0265002e95886970aa9002604085990071001e38c800380de000400140058102002a001c081000e0064002800d26f2096c9fe800900061b0a004c18303b200245bb8b79019e2d4c345842107761e42004c1d906fe2c9c5948b0d16561a2c21083cd0b1a05ac0f88a970e1204dc96280d10afd) (q (ReplayFast.packedGroup 2 0x944003806f0536002c16b400780de000c0ae800f27fa04cc2cd91b101ba4c242838183241e0944003800d000a053c0a58c93002e020414d829901f603240af80610f32441c6cf82f702ce061407f400f80060574003800d000a053c2cd8017010200640c3806f004e0a6c14c80110132026c0e281c70da2) (ReplayFast.packedGroup 0 0x4001800900061c640028017001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36621 : (runProg 6 (evenMask 217) (s36621,get4 s36621 0) p36621).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z463 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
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
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4357 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 54] [57] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6585 := (m.poolC false [30, 43] [57] 0 0 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6689 := (m.poolC false [43, 46] [57] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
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
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h36 h54 h56 h63 h64 h66 h75 h94 h100 h124 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u92 := (R u28 Z1394 28)
  have u96 := (R u32 Z1606 32)
  have u57 := Z2931
  have u121 := Z2932
  have u60 := (R u124 Z3071 124)
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u127 := (R u63 Z3211 63)
  have u120 := (R u128 (R u126 (R u124 Z3301 124) 126) 128)
  have u112 := (R u128 (R u126 (R u124 Z3302 124) 126) 128)
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s36621 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3759,Z7844,(R u1 Z4 1)⟩,⟨(R u65 Z853 65),(R Z5014 u112 112),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1689 65),(R (R Z5804 u56 56) u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2463,Z7337,Z2463,Z2463⟩⟩,⟨⟨(R u7 Z312 7),(R (R Z4112 u56 56) u120 120),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z999,(R (R Z5187 u56 56) u120 120),Z999,Z999⟩,⟨Z1871,Z6788,Z1871,Z1871⟩,⟨Z2662,Z7479,Z2662,Z2662⟩⟩,⟨⟨Z470,Z4635,Z470,Z470⟩,⟨(R u7 Z1143 7),Z5373,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u36 Z2041 36),Z6877,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u57 Z3032 57),Z7617,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z650,(R (R Z4865 u56 56) u120 120),Z650,Z650⟩,⟨(R u32 (R u28 Z1399 28) 32),Z5543,(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,⟨Z2242,Z7012,Z2242,Z2242⟩,⟨Z3495,Z7769,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),Z3806,(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨Z899,Z5047,Z899,Z899⟩,⟨(R u36 Z1726 36),(R (R Z5857 u56 56) u120 120),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u121 Z2544 121),Z7382,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨Z334,Z4223,Z334,Z334⟩,⟨Z1025,(R (R Z5219 u56 56) u120 120),Z1025,Z1025⟩,⟨Z1920,Z6811,Z1920,Z1920⟩,⟨(R (R Z2740 u54 54) u61 61),Z7505,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u75 Z525 75),Z4733,(R u75 Z525 75),(R u75 Z525 75)⟩,⟨(R u32 Z1193 32),(R (R Z5394 u56 56) u120 120),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R u121 Z2112 121),Z6896,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u63 Z3228 63),Z7639,(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R (R Z4891 u56 56) u120 120),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1484,Z5717,Z1484,Z1484⟩,⟨Z2299,Z7061,Z2299,Z2299⟩,⟨Z3545,Z7786,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3866,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨Z945,Z5092,Z945,Z945⟩,⟨Z1777,Z6705,Z1777,Z1777⟩,⟨Z2602,Z7412,Z2602,Z2602⟩⟩,⟨⟨(R u71 Z366 71),Z4316,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1067,Z5272,Z1067,Z1067⟩,⟨Z1963,Z6834,Z1963,Z1963⟩,⟨(R u63 Z2842 63),Z7540,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u28 Z563 28),(R Z4761 u112 112),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u57 Z1248 57),(R Z5457 u112 112),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2157,Z6933,Z2157,Z2157⟩,⟨Z3373,Z7674,Z3373,Z3373⟩⟩,⟨⟨(R u71 Z745 71),Z4923,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u62 Z1518 62),Z5743,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R Z2347 u125 125),Z7101,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3649,Z7804,Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z270,Z3976,Z270,Z270⟩,⟨Z973,Z5153,Z973,Z973⟩,⟨(R u36 Z1824 36),Z6744,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨Z2642,Z7457,Z2642,Z2642⟩⟩,⟨⟨(R u65 Z430 65),Z4523,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1101 u54 54),(R (R Z5300 u56 56) u120 120),(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨(R u7 Z1997 7),Z6860,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2947 57),Z7586,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z609,Z4799,Z609,Z609⟩,⟨Z1313,(R Z5481 u112 112),Z1313,Z1313⟩,⟨(R Z2212 u11 11),Z6965,(R Z2212 u11 11),(R Z2212 u11 11)⟩,⟨Z3443,Z7707,Z3443,Z3443⟩⟩,⟨⟨(R (R Z807 u96 96) u112 112),Z4955,(R (R Z807 u96 96) u112 112),(R (R Z807 u96 96) u112 112)⟩,⟨(R u32 (R u28 Z1607 28) 32),(R Z5770 u112 112),(R u32 (R u28 Z1607 28) 32),(R u32 (R u28 Z1607 28) 32)⟩,⟨(R u63 Z2409 63),Z7163,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3713,Z7825,Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3764,Z7848,(R u1 Z11 1)⟩,⟨Z864,(R Z5022 u112 112),Z864,Z864⟩,⟨(R u65 Z1698 65),(R Z5818 u112 112),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2477 u64 64),Z7365,(R Z2477 u64 64),(R Z2477 u64 64)⟩⟩,⟨⟨(R u7 Z317 7),Z4135,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1006,Z5199,Z1006,Z1006⟩,⟨Z1895,Z6793,Z1895,Z1895⟩,⟨Z2666,Z7484,Z2666,Z2666⟩⟩,⟨⟨Z478,(R Z4651 u112 112),Z478,Z478⟩,⟨(R u7 Z1149 7),Z5377,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2078 u100 100) u112 112),Z6881,(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩,⟨(R u124 (R u121 Z3047 121) 124),Z7621,(R u124 (R u121 Z3047 121) 124),(R u124 (R u121 Z3047 121) 124)⟩⟩,⟨⟨Z654,Z4871,Z654,Z654⟩,⟨(R u32 (R u28 Z1406 28) 32),(R (R Z5556 u56 56) u120 120),(R u32 (R u28 Z1406 28) 32),(R u32 (R u28 Z1406 28) 32)⟩,⟨Z2249,Z7021,Z2249,Z2249⟩,⟨Z3503,Z7774,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3823,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z908,Z5058,Z908,Z908⟩,⟨Z1744,Z6269,Z1744,Z1744⟩,⟨(R u121 Z2551 121),Z7386,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u7 Z338 7),Z4259,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1046,Z5231,Z1046,Z1046⟩,⟨Z1924,Z6815,Z1924,Z1924⟩,⟨Z2757,Z7509,Z2757,Z2757⟩⟩,⟨⟨(R u75 Z538 75),Z4737,(R u75 Z538 75),(R u75 Z538 75)⟩,⟨Z1220,(R (R Z5405 u56 56) u120 120),Z1220,Z1220⟩,⟨(R u121 Z2121 121),Z6900,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7655,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z707 7),Z4904,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5725 u112 112),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R Z2316 u61 61),Z7066,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3570,Z7790,Z3570,Z3570⟩⟩⟩,⟨⟨⟨Z194,Z3875,Z194,Z194⟩,⟨Z952,(R Z5108 u112 112),Z952,Z952⟩,⟨Z1805,Z6718,Z1805,Z1805⟩,⟨(R (R Z2611 u118 118) u122 122),Z7425,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩⟩,⟨⟨(R u71 Z370 71),Z4347,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1074,(R Z5278 u112 112),Z1074,Z1074⟩,⟨(R (R Z1975 u110 110) u118 118),Z6848,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R (R Z2872 u120 120) u127 127),Z7552,(R (R Z2872 u120 120) u127 127),(R (R Z2872 u120 120) u127 127)⟩⟩,⟨⟨(R u75 Z574 75),Z4773,(R u75 Z574 75),(R u75 Z574 75)⟩,⟨(R u121 Z1271 121),Z5465,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2162,Z6938,Z2162,Z2162⟩,⟨Z3382,Z7679,Z3382,Z3382⟩⟩,⟨⟨(R u71 Z751 71),Z4937,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u63 (R u32 Z1557 32) 63),(R Z5754 u112 112),(R u63 (R u32 Z1557 32) 63),(R u63 (R u32 Z1557 32) 63)⟩,⟨(R u62 Z2358 62),Z7122,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3663,Z7809,Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z293,Z4012,Z293,Z293⟩,⟨(R u28 Z978 28),Z5159,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u36 Z1828 36),Z6771,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2646,Z7462,Z2646,Z2646⟩⟩,⟨⟨Z450,Z4556,Z450,Z450⟩,⟨Z1114,Z5316,Z1114,Z1114⟩,⟨(R u71 Z2013 71),Z6865,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2957 121),Z7599,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z621,(R (R Z4823 u56 56) u120 120),Z621,Z621⟩,⟨(R (R Z1339 u94 94) u122 122),(R (R Z5485 u56 56) u120 120),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨(R u75 Z2222 75),Z6975,(R u75 Z2222 75),(R u75 Z2222 75)⟩,⟨Z3449,Z7714,Z3449,Z3449⟩⟩,⟨⟨Z811,Z4960,Z811,Z811⟩,⟨(R u32 Z1614 32),(R (R Z5776 u56 56) u120 120),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2423,Z7298,Z2423,Z2423⟩,⟨Z3722,Z7829,Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3780,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z882,Z5031,Z882,Z882⟩,⟨(R u65 Z1704 65),(R (R Z5825 u56 56) u120 120),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2509 57),Z7369,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u71 Z322 71),Z4172,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1015,Z5204,Z1015,Z1015⟩,⟨Z1900,Z6799,Z1900,Z1900⟩,⟨(R u124 Z2694 124),Z7490,(R u124 Z2694 124),(R u124 Z2694 124)⟩⟩,⟨⟨(R Z487 u66 66),(R (R (R Z4664 u56 56) u112 112) u120 120),(R Z487 u66 66),(R Z487 u66 66)⟩,⟨(R u71 Z1165 71),(R Z5383 u112 112),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R (R Z2082 u100 100) u112 112) u120 120),Z6887,(R (R (R Z2082 u100 100) u112 112) u120 120),(R (R (R Z2082 u100 100) u112 112) u120 120)⟩,⟨(R u121 Z3060 121),Z7626,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z676,Z4877,Z676,Z676⟩,⟨Z1450,(R (R Z5578 u56 56) u120 120),Z1450,Z1450⟩,⟨(R u36 Z2257 36),Z7025,(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨Z3519,Z7778,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3833,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z915 u66 66),Z5074,(R Z915 u66 66),(R Z915 u66 66)⟩,⟨(R (R Z1761 u66 66) u100 100),Z6469,(R (R Z1761 u66 66) u100 100),(R (R Z1761 u66 66) u100 100)⟩,⟨Z2576,Z7391,Z2576,Z2576⟩⟩,⟨⟨(R u7 Z342 7),Z4280,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1050,Z5260,Z1050,Z1050⟩,⟨Z1937,Z6822,Z1937,Z1937⟩,⟨(R (R Z2766 u118 118) u125 125),Z7516,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u75 (R Z544 u67 67) 75),(R Z4744 u112 112),(R u75 (R Z544 u67 67) 75),(R u75 (R Z544 u67 67) 75)⟩,⟨(R (R Z1232 u96 96) u120 120),Z5421,(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨(R u121 Z2128 121),Z6923,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3321,Z7659,Z3321,Z3321⟩⟩,⟨⟨(R u7 Z720 7),Z4910,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1499 u125 125),(R (R Z5729 u56 56) u120 120),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2332,Z7074,Z2332,Z2332⟩,⟨Z3594,Z7794,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3879,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z964 u67 67),Z5140,(R Z964 u67 67),(R Z964 u67 67)⟩,⟨(R (R Z1815 u67 67) u100 100),Z6726,(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,⟨Z2620,Z7438,Z2620,Z2620⟩⟩,⟨⟨(R u1 Z405 1),Z4379,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1078,Z5286,Z1078,Z1078⟩,⟨(R u7 Z1984 7),Z6852,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R Z2876 u120 120) u127 127),Z7563,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u75 Z581 75),(R (R Z4781 u56 56) u120 120),(R u75 Z581 75),(R u75 Z581 75)⟩,⟨(R u121 Z1279 121),Z5469,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2183 u110 110) u122 122),Z6942,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨Z3388,Z7698,Z3388,Z3388⟩⟩,⟨⟨(R u32 Z774 32),Z4943,(R u32 Z774 32),(R u32 Z774 32)⟩,⟨Z1590,(R (R Z5758 u56 56) u120 120),Z1590,Z1590⟩,⟨(R u62 Z2365 62),Z7141,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3675,Z7814,Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z297,Z4060,Z297,Z297⟩,⟨Z982,Z5166,Z982,Z982⟩,⟨(R u36 Z1832 36),Z6775,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨Z2652,Z7469,Z2652,Z2652⟩⟩,⟨⟨Z459,Z4600,Z459,Z459⟩,⟨(R (R Z1127 u94 94) u118 118),(R (R Z5337 u56 56) u120 120),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u71 Z2021 71),Z6869,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7605,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z629,Z4853,Z629,Z629⟩,⟨(R u28 Z1346 28),(R (R (R Z5491 u56 56) u112 112) u120 120),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2226,Z6986,Z2226,Z2226⟩,⟨Z3458,Z7720,Z3458,Z3458⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z4976 u56 56) u120 120),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u32 (R u28 Z1623 28) 32),Z5790,(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,⟨(R Z2449 u112 112),Z7302,(R Z2449 u112 112),(R Z2449 u112 112)⟩,⟨Z3738,Z7833,Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3789,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z892,(R Z5038 u112 112),Z892,Z892⟩,⟨(R u36 Z1715 36),(R Z5843 u112 112),(R u36 Z1715 36),(R u36 Z1715 36)⟩,⟨(R u121 Z2535 121),Z7377,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u71 Z330 71),Z4192,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1020 u92 92),Z5213,(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨Z1908,Z6803,Z1908,Z1908⟩,⟨(R (R Z2715 u100 100) u120 120),Z7497,(R (R Z2715 u100 100) u120 120),(R (R Z2715 u100 100) u120 120)⟩⟩,⟨⟨(R Z492 u66 66),(R (R Z4699 u56 56) u120 120),(R Z492 u66 66),(R Z492 u66 66)⟩,⟨(R u71 Z1172 71),(R Z5390 u112 112),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2091 57),Z6892,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u128 (R u124 Z3114 124) 128),Z7631,(R u128 (R u124 Z3114 124) 128),(R u128 (R u124 Z3114 124) 128)⟩⟩,⟨⟨Z683,(R Z4884 u112 112),Z683,Z683⟩,⟨(R Z1469 u61 61),Z5711,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R u124 Z2278 124),Z7033,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3528,Z7782,Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z141,Z3840,Z141,Z141⟩,⟨Z940,(R Z5081 u112 112),Z940,Z940⟩,⟨Z1765,Z6661,Z1765,Z1765⟩,⟨(R Z2586 u54 54),Z7400,(R Z2586 u54 54),(R Z2586 u54 54)⟩⟩,⟨⟨(R u71 Z362 71),Z4292,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1056,Z5268,Z1056,Z1056⟩,⟨(R Z1950 u54 54),Z6830,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R Z2771 u125 125),Z7531,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u28 Z558 28),Z4751,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u57 Z1239 57),Z5426,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2145,Z6927,Z2145,Z2145⟩,⟨Z3353,Z7668,Z3353,Z3353⟩⟩,⟨⟨(R u75 (R u71 Z736 71) 75),(R Z4914 u112 112),(R u75 (R u71 Z736 71) 75),(R u75 (R u71 Z736 71) 75)⟩,⟨(R u62 Z1510 62),(R (R (R Z5735 u56 56) u112 112) u120 120),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R (R Z2342 u110 110) u125 125),Z7078,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3615,Z7800,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3883,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z969 u67 67),Z5149,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R u36 Z1820 36),Z6733,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2631,Z7453,Z2631,Z2631⟩⟩,⟨⟨(R u65 Z422 65),Z4400,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1088,(R Z5293 u112 112),Z1088,Z1088⟩,⟨(R u7 Z1992 7),Z6856,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2939 57),Z7579,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z590,(R Z4792 u112 112),Z590,Z590⟩,⟨(R u28 Z1290 28),Z5475,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R (R Z2188 u110 110) u122 122),Z6953,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨Z3415,Z7703,Z3415,Z3415⟩⟩,⟨⟨Z785,Z4947,Z785,Z785⟩,⟨(R (R Z1602 u96 96) u127 127),Z5764,(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨Z2402,Z7154,Z2402,Z2402⟩,⟨Z3707,Z7821,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4084,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u28 Z988 28),(R Z5172 u112 112),(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R u36 Z1836 36),Z6782,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨Z2658,Z7475,Z2658,Z2658⟩⟩,⟨⟨Z463,(R Z4623 u112 112),Z463,Z463⟩,⟨(R u7 Z1135 7),(R Z5366 u112 112),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2030,Z6873,Z2030,Z2030⟩,⟨Z3018,Z7612,Z3018,Z3018⟩⟩,⟨⟨Z641,(R Z4861 u112 112),Z641,Z641⟩,⟨(R u75 Z1384 75),(R (R Z5500 u56 56) u120 120),(R u75 Z1384 75),(R u75 Z1384 75)⟩,⟨(R u75 Z2233 75),Z7004,(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨Z3471,Z7726,Z3471,Z3471⟩⟩,⟨⟨(R u65 Z845 65),Z5006,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u1 Z1666 1),(R Z5797 u112 112),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2453 u127 127),Z7326,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3754,Z7837,Z3754,Z3754⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3760,Z7845,(R u1 Z5 1)⟩,⟨(R u65 Z854 65),Z5015,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1692 65),(R (R Z5808 u56 56) u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2465,Z7338,Z2465,Z2465⟩⟩,⟨⟨(R u7 Z314 7),Z4123,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1000,Z5194,Z1000,Z1000⟩,⟨Z1879,Z6789,Z1879,Z1879⟩,⟨Z2663,Z7480,Z2663,Z2663⟩⟩,⟨⟨Z472,Z4636,Z472,Z472⟩,⟨(R u7 Z1145 7),Z5374,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u36 Z2048 36),Z6878,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u57 Z3033 57),Z7618,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z651,Z4868,Z651,Z651⟩,⟨(R u32 (R u28 Z1400 28) 32),(R Z5544 u112 112),(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,⟨Z2243,Z7016,Z2243,Z2243⟩,⟨Z3498,Z7770,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3809,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z901,(R (R Z5048 u56 56) u120 120),Z901,Z901⟩,⟨Z1729,(R (R Z5863 u56 56) u120 120),Z1729,Z1729⟩,⟨(R u121 Z2547 121),Z7383,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4227 u112 112),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1027,Z5224,Z1027,Z1027⟩,⟨Z1921,Z6812,Z1921,Z1921⟩,⟨(R (R Z2741 u54 54) u61 61),Z7506,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u75 Z526 75),Z4734,(R u75 Z526 75),(R u75 Z526 75)⟩,⟨(R u32 Z1196 32),(R Z5397 u112 112),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R u121 Z2115 121),Z6897,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u63 Z3231 63),Z7652,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z4894,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1485,(R Z5718 u112 112),Z1485,Z1485⟩,⟨Z2304,Z7062,Z2304,Z2304⟩,⟨Z3546,Z7787,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u100 100),Z3868,(R (R (R Z189 u66 66) u67 67) u100 100),(R (R (R Z189 u66 66) u67 67) u100 100)⟩,⟨Z947,Z5093,Z947,Z947⟩,⟨Z1791,Z6713,Z1791,Z1791⟩,⟨(R (R Z2607 u118 118) u122 122),Z7417,(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩⟩,⟨⟨(R u71 Z367 71),Z4335,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1070,Z5273,Z1070,Z1070⟩,⟨(R (R Z1971 u110 110) u118 118),Z6835,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R Z2848 u56 56),Z7546,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u28 Z565 28),(R (R Z4765 u56 56) u120 120),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u121 Z1265 121),Z5458,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2159,Z6934,Z2159,Z2159⟩,⟨Z3375,Z7675,Z3375,Z3375⟩⟩,⟨⟨(R u71 Z746 71),Z4932,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u62 Z1519 62),(R (R Z5744 u56 56) u120 120),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R u62 Z2351 62),Z7103,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3651,Z7806,Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z287,Z3979,Z287,Z287⟩,⟨(R u28 Z975 28),(R (R Z5154 u56 56) u120 120),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u36 Z1825 36),Z6746,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2643,Z7458,Z2643,Z2643⟩⟩,⟨⟨(R u65 Z431 65),(R Z4527 u112 112),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1103,Z5303,Z1103,Z1103⟩,⟨(R u71 Z2007 71),Z6861,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R u57 Z2948 57) u61 61),Z7587,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z611,Z4805,Z611,Z611⟩,⟨Z1322,Z5482,Z1322,Z1322⟩,⟨Z2217,Z6969,Z2217,Z2217⟩,⟨Z3445,Z7708,Z3445,Z3445⟩⟩,⟨⟨(R (R Z808 u96 96) u112 112),Z4956,(R (R Z808 u96 96) u112 112),(R (R Z808 u96 96) u112 112)⟩,⟨(R u32 Z1609 32),(R (R (R Z5771 u56 56) u112 112) u120 120),(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨(R u63 Z2411 63),Z7167,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3716,Z7826,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3775,Z7849,(R u1 Z13 1)⟩,⟨Z875,(R (R Z5026 u56 56) u120 120),Z875,Z875⟩,⟨(R u65 Z1700 65),(R Z5819 u112 112),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2478 u64 64),Z7366,(R Z2478 u64 64),(R Z2478 u64 64)⟩⟩,⟨⟨(R u71 Z318 71),Z4159,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1008,Z5200,Z1008,Z1008⟩,⟨Z1897,Z6794,Z1897,Z1897⟩,⟨(R u36 Z2669 36),Z7485,(R u36 Z2669 36),(R u36 Z2669 36)⟩⟩,⟨⟨Z479,(R Z4652 u112 112),Z479,Z479⟩,⟨(R u71 Z1158 71),Z5378,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2079 u100 100) u120 120),Z6883,(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨(R u124 (R u121 Z3048 121) 124),Z7622,(R u124 (R u121 Z3048 121) 124),(R u124 (R u121 Z3048 121) 124)⟩⟩,⟨⟨Z657,Z4872,Z657,Z657⟩,⟨(R u32 (R u28 Z1411 28) 32),(R Z5559 u112 112),(R u32 (R u28 Z1411 28) 32),(R u32 (R u28 Z1411 28) 32)⟩,⟨(R u36 Z2251 36),Z7022,(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨Z3505,Z7775,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3824,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z911 u66 66),(R Z5066 u112 112),(R Z911 u66 66),(R Z911 u66 66)⟩,⟨Z1746,Z6337,Z1746,Z1746⟩,⟨Z2556,Z7387,Z2556,Z2556⟩⟩,⟨⟨(R u7 Z339 7),Z4260,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1047,(R (R Z5232 u56 56) u120 120),Z1047,Z1047⟩,⟨Z1925,Z6816,Z1925,Z1925⟩,⟨Z2758,Z7513,Z2758,Z2758⟩⟩,⟨⟨(R u75 (R Z540 u67 67) 75),Z4741,(R u75 (R Z540 u67 67) 75),(R u75 (R Z540 u67 67) 75)⟩,⟨(R Z1229 u96 96),(R (R Z5409 u56 56) u120 120),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u121 Z2123 121),Z6917,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7656,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z713 7),Z4905,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1496 u94 94) u125 125),Z5726,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R Z2318 u61 61),Z7069,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3585,Z7791,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3876,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z954,Z5111,Z954,Z954⟩,⟨Z1808,Z6720,Z1808,Z1808⟩,⟨(R (R Z2612 u118 118) u122 122),Z7428,(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩⟩,⟨⟨Z386,(R (R Z4357 u56 56) u120 120),Z386,Z386⟩,⟨Z1075,Z5281,Z1075,Z1075⟩,⟨(R (R Z1976 u110 110) u118 118),Z6849,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R (R Z2873 u120 120) u127 127),Z7557,(R (R Z2873 u120 120) u127 127),(R (R Z2873 u120 120) u127 127)⟩⟩,⟨⟨(R u75 Z576 75),Z4776,(R u75 Z576 75),(R u75 Z576 75)⟩,⟨(R u121 Z1274 121),(R Z5466 u112 112),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2164,Z6939,Z2164,Z2164⟩,⟨Z3384,Z7681,Z3384,Z3384⟩⟩,⟨⟨Z758,Z4938,Z758,Z758⟩,⟨(R u32 Z1559 32),Z5755,(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨(R u62 Z2360 62),Z7126,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3665,Z7810,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R Z294 u66 66),(R Z4023 u112 112),(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u28 Z979 28),Z5160,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R u36 Z1829 36),Z6772,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨Z2647,Z7463,Z2647,Z2647⟩⟩,⟨⟨Z452,Z4567,Z452,Z452⟩,⟨(R Z1123 u94 94),Z5321,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u71 Z2016 71),Z6866,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2961 121),Z7601,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z623,Z4849,Z623,Z623⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),(R Z5488 u112 112),(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨Z2223,Z6976,Z2223,Z2223⟩,⟨Z3451,Z7717,Z3451,Z3451⟩⟩,⟨⟨(R u1 Z814 1),Z4969,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u32 (R u28 Z1617 28) 32),Z5779,(R u32 (R u28 Z1617 28) 32),(R u32 (R u28 Z1617 28) 32)⟩,⟨Z2438,Z7299,Z2438,Z2438⟩,⟨Z3733,Z7830,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3782,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z885,(R (R Z5033 u56 56) u120 120),Z885,Z885⟩,⟨Z1706,(R (R Z5829 u56 56) u120 120),Z1706,Z1706⟩,⟨(R u57 Z2512 57),Z7371,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u71 Z324 71),Z4176,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1017 u92 92),(R (R Z5205 u56 56) u120 120),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z1902,Z6800,Z1902,Z1902⟩,⟨Z2696,Z7494,Z2696,Z2696⟩⟩,⟨⟨(R Z488 u66 66),Z4676,(R Z488 u66 66),(R Z488 u66 66)⟩,⟨(R u71 Z1167 71),Z5385,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2083,Z6888,Z2083,Z2083⟩,⟨(R u128 (R u124 Z3102 124) 128),Z7627,(R u128 (R u124 Z3102 124) 128),(R u128 (R u124 Z3102 124) 128)⟩⟩,⟨⟨Z677,Z4878,Z677,Z677⟩,⟨Z1455,(R (R Z5581 u56 56) u120 120),Z1455,Z1455⟩,⟨(R u36 Z2260 36),Z7026,(R u36 Z2260 36),(R u36 Z2260 36)⟩,⟨Z3521,Z7779,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3835,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z916 u66 66),Z5078,(R Z916 u66 66),(R Z916 u66 66)⟩,⟨(R (R Z1762 u66 66) u100 100),Z6509,(R (R Z1762 u66 66) u100 100),(R (R Z1762 u66 66) u100 100)⟩,⟨(R Z2581 u54 54),Z7392,(R Z2581 u54 54),(R Z2581 u54 54)⟩⟩,⟨⟨(R u7 Z343 7),Z4283,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1051,(R Z5261 u112 112),Z1051,Z1051⟩,⟨(R Z1945 u54 54),Z6823,(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨(R (R Z2767 u118 118) u125 125),Z7518,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u75 (R Z545 u67 67) 75),Z4746,(R u75 (R Z545 u67 67) 75),(R u75 (R Z545 u67 67) 75)⟩,⟨(R (R Z1233 u96 96) u120 120),Z5422,(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z2131,Z6924,Z2131,Z2131⟩,⟨Z3326,Z7661,Z3326,Z3326⟩⟩,⟨⟨(R u7 Z725 7),Z4911,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u62 (R u32 Z1504 32) 62),(R Z5732 u112 112),(R u62 (R u32 Z1504 32) 62),(R u62 (R u32 Z1504 32) 62)⟩,⟨Z2334,Z7075,Z2334,Z2334⟩,⟨Z3595,Z7796,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3880,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z966 u67 67),(R Z5141 u112 112),(R Z966 u67 67),(R Z966 u67 67)⟩,⟨(R (R Z1816 u67 67) u100 100),Z6727,(R (R Z1816 u67 67) u100 100),(R (R Z1816 u67 67) u100 100)⟩,⟨Z2622,Z7440,Z2622,Z2622⟩⟩,⟨⟨(R u75 (R u65 Z415 65) 75),Z4391,(R u75 (R u65 Z415 65) 75),(R u75 (R u65 Z415 65) 75)⟩,⟨Z1079,Z5287,Z1079,Z1079⟩,⟨(R u7 Z1986 7),Z6853,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z2877 u127 127),Z7571,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨Z583,Z4785,Z583,Z583⟩,⟨(R u121 Z1280 121),(R (R Z5470 u56 56) u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2185 u110 110) u122 122),Z6943,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z3390,Z7699,Z3390,Z3390⟩⟩,⟨⟨Z776,Z4944,Z776,Z776⟩,⟨Z1591,(R Z5761 u112 112),Z1591,Z1591⟩,⟨(R u62 Z2367 62),Z7146,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3677,Z7815,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4063,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u28 Z984 28),Z5167,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u36 Z1833 36),Z6777,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨Z2655,Z7470,Z2655,Z2655⟩⟩,⟨⟨Z460,(R (R Z4609 u56 56) u120 120),Z460,Z460⟩,⟨(R (R Z1128 u94 94) u118 118),Z5363,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u71 Z2022 71),Z6870,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7606,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z631,Z4854,Z631,Z631⟩,⟨(R u28 Z1350 28),Z5494,(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨(R u75 Z2228 75),Z6988,(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨Z3465,Z7721,Z3465,Z3465⟩⟩,⟨⟨(R u1 Z827 1),Z5002,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R (R u32 Z1630 32) u64 64),Z5791,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨(R (R Z2450 u112 112) u127 127),Z7303,(R (R Z2450 u112 112) u127 127),(R (R Z2450 u112 112) u127 127)⟩,⟨Z3739,Z7834,Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3801,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z894,(R (R (R Z5039 u56 56) u112 112) u120 120),Z894,Z894⟩,⟨Z1717,(R (R (R Z5844 u56 56) u112 112) u120 120),Z1717,Z1717⟩,⟨(R u121 Z2538 121),Z7378,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u71 Z331 71),Z4195,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1021 u92 92),Z5214,(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨Z1911,Z6807,Z1911,Z1911⟩,⟨Z2719,Z7498,Z2719,Z2719⟩⟩,⟨⟨(R u75 Z520 75),(R (R Z4700 u56 56) u120 120),(R u75 Z520 75),(R u75 Z520 75)⟩,⟨(R u71 Z1174 71),Z5391,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2093 57),Z6893,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u124 (R (R Z3121 u92 92) u122 122) 124),Z7634,(R u124 (R (R Z3121 u92 92) u122 122) 124),(R u124 (R (R Z3121 u92 92) u122 122) 124)⟩⟩,⟨⟨Z689,(R Z4885 u112 112),Z689,Z689⟩,⟨(R Z1470 u61 61),Z5712,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R u124 Z2284 124),Z7055,(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨Z3531,Z7783,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3841,(R u36 Z159 36),(R u36 Z159 36)⟩,⟨Z942,Z5083,Z942,Z942⟩,⟨(R u36 Z1768 36),Z6673,(R u36 Z1768 36),(R u36 Z1768 36)⟩,⟨Z2589,Z7405,Z2589,Z2589⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4303 u56 56) u120 120),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1058,Z5269,Z1058,Z1058⟩,⟨Z1951,Z6831,Z1951,Z1951⟩,⟨Z2825,Z7533,Z2825,Z2825⟩⟩,⟨⟨(R u28 Z560 28),Z4753,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u57 Z1242 57),Z5427,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2149,Z6928,Z2149,Z2149⟩,⟨Z3355,Z7669,Z3355,Z3355⟩⟩,⟨⟨(R u71 Z739 71),Z4917,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u62 (R u32 Z1513 32) 62),Z5738,(R u62 (R u32 Z1513 32) 62),(R u62 (R u32 Z1513 32) 62)⟩,⟨(R (R Z2344 u110 110) u125 125),Z7080,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3620,Z7801,Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z247,Z3884,Z247,Z247⟩,⟨Z970,(R Z5150 u112 112),Z970,Z970⟩,⟨(R u36 Z1821 36),Z6735,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2632,Z7454,Z2632,Z2632⟩⟩,⟨⟨(R u75 (R u65 Z424 65) 75),Z4407,(R u75 (R u65 Z424 65) 75),(R u75 (R u65 Z424 65) 75)⟩,⟨Z1090,(R Z5294 u112 112),Z1090,Z1090⟩,⟨(R u7 Z1993 7),Z6857,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2940 57),Z7581,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z598 u92 92),Z4793,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R u28 Z1291 28),Z5476,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2189,Z6955,Z2189,Z2189⟩,⟨Z3417,Z7704,Z3417,Z3417⟩⟩,⟨⟨Z795,Z4948,Z795,Z795⟩,⟨(R (R Z1603 u96 96) u127 127),(R (R Z5765 u56 56) u120 120),(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨Z2403,Z7158,Z2403,Z2403⟩,⟨Z3708,Z7822,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4091,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z989,(R (R (R Z5175 u56 56) u112 112) u120 120),Z989,Z989⟩,⟨(R u36 Z1837 36),Z6785,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨Z2659,Z7476,Z2659,Z2659⟩⟩,⟨⟨Z466,(R Z4624 u112 112),Z466,Z466⟩,⟨(R u7 Z1137 7),Z5367,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u36 Z2031 36),Z6874,(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7613,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z644,Z4862,Z644,Z644⟩,⟨(R u75 Z1386 75),(R (R Z5503 u56 56) u120 120),(R u75 Z1386 75),(R u75 Z1386 75)⟩,⟨(R u75 Z2234 75),Z7005,(R u75 Z2234 75),(R u75 Z2234 75)⟩,⟨Z3472,Z7727,Z3472,Z3472⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5009 u56 56) u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u1 Z1672 1),(R Z5798 u112 112),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2455,Z7327,Z2455,Z2455⟩,⟨Z3756,Z7839,Z3756,Z3756⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3762,Z7846,(R u1 Z6 1)⟩,⟨(R u65 Z856 65),(R (R Z5018 u56 56) u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1694 65),(R (R Z5811 u56 56) u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2472,Z7347,Z2472,Z2472⟩⟩,⟨⟨(R u7 Z315 7),Z4124,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1002,Z5197,Z1002,Z1002⟩,⟨Z1888,Z6790,Z1888,Z1888⟩,⟨Z2664,Z7481,Z2664,Z2664⟩⟩,⟨⟨Z473,(R (R Z4639 u56 56) u120 120),Z473,Z473⟩,⟨(R u7 Z1146 7),(R Z5375 u112 112),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2054 u56 56),Z6879,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u57 Z3034 57),Z7619,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z652,(R Z4869 u112 112),Z652,Z652⟩,⟨(R u28 Z1402 28),Z5545,(R u28 Z1402 28),(R u28 Z1402 28)⟩,⟨(R u36 Z2244 36),Z7017,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3500,Z7771,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3818,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z903,(R (R Z5051 u56 56) u120 120),Z903,Z903⟩,⟨Z1732,Z6005,Z1732,Z1732⟩,⟨(R u121 Z2548 121),Z7384,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4244 u56 56) u120 120),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1030,Z5225,Z1030,Z1030⟩,⟨Z1922,Z6813,Z1922,Z1922⟩,⟨(R (R Z2744 u54 54) u61 61),Z7507,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u75 Z529 75),Z4735,(R u75 Z529 75),(R u75 Z529 75)⟩,⟨(R Z1205 u56 56),(R Z5398 u112 112),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u121 Z2117 121),Z6898,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7653,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R (R Z4895 u56 56) u120 120),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1487,Z5719,Z1487,Z1487⟩,⟨Z2308,Z7063,Z2308,Z2308⟩,⟨Z3563,Z7788,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u100 100),Z3873,(R (R (R Z190 u66 66) u67 67) u100 100),(R (R (R Z190 u66 66) u67 67) u100 100)⟩,⟨Z948,(R (R Z5099 u56 56) u120 120),Z948,Z948⟩,⟨Z1802,Z6715,Z1802,Z1802⟩,⟨(R (R Z2608 u118 118) u122 122),Z7419,(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩⟩,⟨⟨(R u71 Z368 71),Z4339,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1072,(R (R Z5274 u56 56) u120 120),Z1072,Z1072⟩,⟨(R Z1973 u118 118),Z6836,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2863,Z7548,Z2863,Z2863⟩⟩,⟨⟨(R u28 Z566 28),Z4769,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u121 Z1268 121),Z5459,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2160,Z6935,Z2160,Z2160⟩,⟨Z3376,Z7676,Z3376,Z3376⟩⟩,⟨⟨(R u75 (R u71 Z748 71) 75),Z4933,(R u75 (R u71 Z748 71) 75),(R u75 (R u71 Z748 71) 75)⟩,⟨Z1553,(R (R Z5747 u56 56) u120 120),Z1553,Z1553⟩,⟨(R u62 Z2354 62),Z7105,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3653,Z7807,Z3653,Z3653⟩⟩⟩,⟨⟨⟨Z288,Z3988,Z288,Z288⟩,⟨Z976,Z5157,Z976,Z976⟩,⟨(R u36 Z1826 36),Z6764,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨Z2644,Z7460,Z2644,Z2644⟩⟩,⟨⟨Z440,(R (R Z4543 u56 56) u120 120),Z440,Z440⟩,⟨Z1105,(R (R Z5304 u56 56) u120 120),Z1105,Z1105⟩,⟨(R u71 Z2010 71),Z6863,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2955 121),Z7597,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z615,Z4809,Z615,Z615⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),Z5483,(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨(R u75 Z2219 75),Z6970,(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨Z3446,Z7712,Z3446,Z3446⟩⟩,⟨⟨(R (R Z809 u96 96) u112 112),Z4958,(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨(R u32 (R u28 Z1611 28) 32),Z5774,(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,⟨(R u63 Z2413 63),Z7294,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3718,Z7827,Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3776,Z7850,(R u1 Z14 1)⟩,⟨Z877,(R Z5029 u112 112),Z877,Z877⟩,⟨(R u65 Z1701 65),(R (R (R Z5820 u56 56) u112 112) u120 120),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2480 u64 64),Z7367,(R Z2480 u64 64),(R Z2480 u64 64)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4163 u112 112),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1009,(R Z5201 u112 112),Z1009,Z1009⟩,⟨Z1898,Z6795,Z1898,Z1898⟩,⟨(R u36 Z2676 36),Z7486,(R u36 Z2676 36),(R u36 Z2676 36)⟩⟩,⟨⟨Z482,(R Z4660 u112 112),Z482,Z482⟩,⟨(R u71 Z1161 71),(R (R Z5379 u56 56) u120 120),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2080 u112 112) u120 120),Z6885,(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,⟨(R u121 Z3058 121),Z7623,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z663,(R (R Z4873 u56 56) u120 120),Z663,Z663⟩,⟨(R (R u28 Z1418 28) u60 60),(R (R (R Z5569 u56 56) u112 112) u120 120),(R (R u28 Z1418 28) u60 60),(R (R u28 Z1418 28) u60 60)⟩,⟨(R u36 Z2253 36),Z7023,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3506,Z7776,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3825,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z913 u66 66),Z5069,(R Z913 u66 66),(R Z913 u66 66)⟩,⟨Z1755,Z6345,Z1755,Z1755⟩,⟨Z2560,Z7388,Z2560,Z2560⟩⟩,⟨⟨(R u7 Z340 7),Z4271,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1048,Z5258,Z1048,Z1048⟩,⟨Z1928,Z6817,Z1928,Z1928⟩,⟨Z2761,Z7514,Z2761,Z2761⟩⟩,⟨⟨(R u75 (R Z541 u67 67) 75),Z4742,(R u75 (R Z541 u67 67) 75),(R u75 (R Z541 u67 67) 75)⟩,⟨(R (R Z1230 u96 96) u120 120),(R (R Z5412 u56 56) u120 120),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨(R u121 Z2125 121),Z6919,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3317,Z7657,Z3317,Z3317⟩⟩,⟨⟨(R u7 Z714 7),Z4906,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1497 u94 94) u125 125),Z5727,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R Z2319 u61 61),Z7071,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3589,Z7792,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3877,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z958,(R (R Z5112 u56 56) u120 120),Z958,Z958⟩,⟨(R (R Z1813 u67 67) u100 100),Z6724,(R (R Z1813 u67 67) u100 100),(R (R Z1813 u67 67) u100 100)⟩,⟨Z2613,Z7436,Z2613,Z2613⟩⟩,⟨⟨Z387,(R (R Z4359 u56 56) u120 120),Z387,Z387⟩,⟨Z1076,(R (R Z5282 u56 56) u120 120),Z1076,Z1076⟩,⟨Z1977,Z6850,Z1977,Z1977⟩,⟨(R Z2874 u120 120),Z7558,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R u75 Z577 75),(R Z4777 u112 112),(R u75 Z577 75),(R u75 Z577 75)⟩,⟨(R u121 Z1276 121),Z5467,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2171,Z6940,Z2171,Z2171⟩,⟨Z3385,Z7682,Z3385,Z3385⟩⟩,⟨⟨Z769,Z4941,Z769,Z769⟩,⟨(R u63 (R u32 Z1560 32) 63),Z5756,(R u63 (R u32 Z1560 32) 63),(R u63 (R u32 Z1560 32) 63)⟩,⟨(R u62 Z2362 62),Z7137,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3668,Z7812,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4028,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨Z980,(R (R Z5162 u56 56) u120 120),Z980,Z980⟩,⟨(R u36 Z1830 36),Z6773,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨Z2649,Z7466,Z2649,Z2649⟩⟩,⟨⟨Z453,(R (R Z4579 u56 56) u120 120),Z453,Z453⟩,⟨(R (R Z1124 u94 94) u118 118),(R (R Z5324 u56 56) u120 120),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u71 Z2018 71),Z6867,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2962 121),Z7603,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z625,Z4850,Z625,Z625⟩,⟨Z1341,(R Z5489 u112 112),Z1341,Z1341⟩,⟨(R u75 Z2224 75),Z6978,(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨Z3455,Z7718,Z3455,Z3455⟩⟩,⟨⟨(R u1 Z817 1),Z4970,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u32 (R u28 Z1618 28) 32),(R (R Z5780 u56 56) u120 120),(R u32 (R u28 Z1618 28) 32),(R u32 (R u28 Z1618 28) 32)⟩,⟨Z2440,Z7300,Z2440,Z2440⟩,⟨Z3735,Z7831,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3783,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z888,(R Z5036 u112 112),Z888,Z888⟩,⟨Z1712,(R (R Z5832 u56 56) u120 120),Z1712,Z1712⟩,⟨(R u57 Z2518 57),Z7372,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4180 u56 56) u120 120),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1018 u92 92),Z5208,(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨Z1903,Z6801,Z1903,Z1903⟩,⟨(R u124 Z2701 124),Z7495,(R u124 Z2701 124),(R u124 Z2701 124)⟩⟩,⟨⟨(R Z490 u66 66),(R (R Z4683 u56 56) u120 120),(R Z490 u66 66),(R Z490 u66 66)⟩,⟨(R u71 Z1169 71),Z5386,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2086 57),Z6889,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u128 (R u124 Z3103 124) 128),Z7628,(R u128 (R u124 Z3103 124) 128),(R u128 (R u124 Z3103 124) 128)⟩⟩,⟨⟨Z679,Z4879,Z679,Z679⟩,⟨Z1461,Z5709,Z1461,Z1461⟩,⟨(R u124 Z2271 124),Z7027,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3522,Z7780,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3837,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z932,Z5079,Z932,Z932⟩,⟨(R Z1763 u66 66),Z6577,(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨(R Z2582 u54 54),Z7396,(R Z2582 u54 54),(R Z2582 u54 54)⟩⟩,⟨⟨(R u7 Z344 7),Z4284,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1053,Z5262,Z1053,Z1053⟩,⟨(R Z1948 u54 54),Z6826,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R (R Z2769 u118 118) u125 125),Z7519,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨Z546,Z4747,Z546,Z546⟩,⟨(R (R Z1234 u96 96) u120 120),(R Z5424 u112 112),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨Z2136,Z6925,Z2136,Z2136⟩,⟨Z3351,Z7665,Z3351,Z3351⟩⟩,⟨⟨(R Z728 u11 11),Z4912,(R Z728 u11 11),(R Z728 u11 11)⟩,⟨(R u62 Z1507 62),(R Z5733 u112 112),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2336,Z7076,Z2336,Z2336⟩,⟨Z3596,Z7798,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3881,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z967 u67 67),(R (R Z5145 u56 56) u120 120),(R Z967 u67 67),(R Z967 u67 67)⟩,⟨(R Z1817 u67 67),Z6729,(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨Z2623,Z7441,Z2623,Z2623⟩⟩,⟨⟨(R u65 Z418 65),Z4392,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1082,(R (R Z5289 u56 56) u120 120),Z1082,Z1082⟩,⟨(R u7 Z1987 7),Z6854,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2935 57),Z7572,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z585,Z4790,Z585,Z585⟩,⟨Z1282,Z5473,Z1282,Z1282⟩,⟨(R Z2186 u122 122),Z6945,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3412,Z7701,Z3412,Z3412⟩⟩,⟨⟨(R u32 Z777 32),(R Z4945 u112 112),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R Z1600 u96 96),Z5762,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R u62 Z2368 62),Z7147,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3689,Z7817,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u7 Z302 7),Z4068,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u28 Z985 28),Z5168,(R u28 Z985 28),(R u28 Z985 28)⟩,⟨(R u36 Z1834 36),Z6779,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2656,Z7472,Z2656,Z2656⟩⟩,⟨⟨Z461,(R (R Z4611 u56 56) u120 120),Z461,Z461⟩,⟨Z1129,Z5364,Z1129,Z1129⟩,⟨(R u71 Z2023 71),Z6871,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7607,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z632,(R (R Z4856 u56 56) u120 120),Z632,Z632⟩,⟨(R u75 Z1379 75),Z5495,(R u75 Z1379 75),(R u75 Z1379 75)⟩,⟨(R u75 Z2230 75),Z6990,(R u75 Z2230 75),(R u75 Z2230 75)⟩,⟨Z3469,Z7722,Z3469,Z3469⟩⟩,⟨⟨(R u65 Z840 65),Z5004,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1659,(R (R Z5793 u56 56) u120 120),Z1659,Z1659⟩,⟨(R (R Z2451 u112 112) u127 127),Z7314,(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,⟨Z3741,Z7835,Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3803,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z895,Z5042,Z895,Z895⟩,⟨(R u36 Z1723 36),(R (R (R Z5847 u56 56) u112 112) u120 120),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u121 Z2541 121),Z7379,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u71 Z332 71),Z4200,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1022 u92 92),(R Z5215 u112 112),(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨Z1914,Z6809,Z1914,Z1914⟩,⟨Z2731,Z7499,Z2731,Z2731⟩⟩,⟨⟨(R u75 Z522 75),(R (R Z4711 u56 56) u120 120),(R u75 Z522 75),(R u75 Z522 75)⟩,⟨(R u71 Z1175 71),Z5392,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2095 57),Z6894,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u62 Z3193 62),Z7636,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R Z699 u94 94),(R (R (R Z4886 u56 56) u112 112) u120 120),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R Z1471 u61 61),Z5713,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R (R Z2290 u100 100) u112 112),Z7059,(R (R Z2290 u100 100) u112 112),(R (R Z2290 u100 100) u112 112)⟩,⟨Z3533,Z7784,Z3533,Z3533⟩⟩⟩,⟨⟨⟨Z162,Z3854,Z162,Z162⟩,⟨Z943,(R (R Z5085 u56 56) u120 120),Z943,Z943⟩,⟨(R u36 Z1771 36),Z6685,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨Z2590,Z7407,Z2590,Z2590⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4304 u56 56) u120 120),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1060,(R Z5270 u112 112),Z1060,Z1060⟩,⟨Z1954,Z6832,Z1954,Z1954⟩,⟨(R u63 Z2836 63),Z7535,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨Z561,Z4759,Z561,Z561⟩,⟨(R u57 Z1244 57),(R (R Z5428 u56 56) u120 120),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2151,Z6929,Z2151,Z2151⟩,⟨Z3357,Z7672,Z3357,Z3357⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4918 u56 56) u120 120),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u62 (R u32 Z1515 32) 62),Z5739,(R u62 (R u32 Z1515 32) 62),(R u62 (R u32 Z1515 32) 62)⟩,⟨(R (R Z2345 u110 110) u125 125),Z7089,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3627,Z7802,Z3627,Z3627⟩⟩⟩,⟨⟨⟨Z268,Z3885,Z268,Z268⟩,⟨Z971,Z5151,Z971,Z971⟩,⟨(R u36 Z1822 36),Z6737,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2634,Z7455,Z2634,Z2634⟩⟩,⟨⟨(R u75 (R u65 Z427 65) 75),(R (R Z4411 u56 56) u120 120),(R u75 (R u65 Z427 65) 75),(R u75 (R u65 Z427 65) 75)⟩,⟨(R Z1098 u54 54),(R (R (R Z5295 u56 56) u112 112) u120 120),(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨(R u7 Z1995 7),Z6858,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2945 57),Z7582,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z599,Z4795,Z599,Z599⟩,⟨(R u28 Z1299 28),Z5477,(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2194,Z6960,Z2194,Z2194⟩,⟨Z3418,Z7705,Z3418,Z3418⟩⟩,⟨⟨(R Z805 u96 96),(R (R Z4949 u56 56) u120 120),(R Z805 u96 96),(R Z805 u96 96)⟩,⟨(R (R Z1604 u96 96) u127 127),(R Z5768 u112 112),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R u63 Z2404 63),Z7159,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3710,Z7823,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u7 Z308 7),(R Z4095 u112 112),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u28 Z990 28),(R (R Z5180 u56 56) u120 120),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R u36 Z1838 36),Z6786,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨Z2660,Z7477,Z2660,Z2660⟩⟩,⟨⟨Z467,Z4627,Z467,Z467⟩,⟨(R u7 Z1139 7),Z5368,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2032,Z6875,Z2032,Z2032⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7614,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z646,Z4863,Z646,Z646⟩,⟨(R Z1389 u92 92),Z5532,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u75 Z2235 75),Z7006,(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨Z3489,Z7728,Z3489,Z3489⟩⟩,⟨⟨(R u65 Z849 65),Z5012,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u1 Z1675 1),(R (R (R Z5799 u56 56) u112 112) u120 120),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2459,Z7331,Z2459,Z2459⟩,⟨Z3757,Z7841,Z3757,Z3757⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3763,Z7847,(R u1 Z7 1)⟩,⟨Z859,Z5021,Z859,Z859⟩,⟨(R u65 Z1695 65),(R Z5817 u112 112),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2475 u64 64),Z7364,(R Z2475 u64 64),(R Z2475 u64 64)⟩⟩,⟨⟨(R u7 Z316 7),Z4128,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1003,Z5198,Z1003,Z1003⟩,⟨Z1894,Z6791,Z1894,Z1894⟩,⟨Z2665,Z7483,Z2665,Z2665⟩⟩,⟨⟨Z476,(R (R Z4640 u56 56) u120 120),Z476,Z476⟩,⟨(R u7 Z1148 7),Z5376,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R (R Z2077 u100 100) u112 112) u120 120),Z6880,(R (R (R Z2077 u100 100) u112 112) u120 120),(R (R (R Z2077 u100 100) u112 112) u120 120)⟩,⟨(R u124 (R u121 Z3046 121) 124),Z7620,(R u124 (R u121 Z3046 121) 124),(R u124 (R u121 Z3046 121) 124)⟩⟩,⟨⟨Z653,Z4870,Z653,Z653⟩,⟨(R u32 (R u28 Z1405 28) 32),(R (R Z5548 u56 56) u120 120),(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,⟨(R u36 Z2247 36),Z7018,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3501,Z7772,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3821,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z905,Z5057,Z905,Z905⟩,⟨Z1743,Z6077,Z1743,Z1743⟩,⟨(R u121 Z2550 121),Z7385,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4255,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1032,Z5229,Z1032,Z1032⟩,⟨Z1923,Z6814,Z1923,Z1923⟩,⟨(R Z2745 u61 61),Z7508,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u75 Z535 75),Z4736,(R u75 Z535 75),(R u75 Z535 75)⟩,⟨Z1209,(R (R (R Z5400 u56 56) u112 112) u120 120),Z1209,Z1209⟩,⟨(R u121 Z2119 121),Z6899,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7654,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z705,(R (R Z4898 u56 56) u120 120),Z705,Z705⟩,⟨Z1490,(R (R Z5722 u56 56) u120 120),Z1490,Z1490⟩,⟨Z2310,Z7064,Z2310,Z2310⟩,⟨Z3566,Z7789,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u67 67) u100 100),Z3874,(R (R (R Z191 u66 66) u67 67) u100 100),(R (R (R Z191 u66 66) u67 67) u100 100)⟩,⟨Z950,Z5105,Z950,Z950⟩,⟨Z1803,Z6716,Z1803,Z1803⟩,⟨(R Z2610 u122 122),Z7421,(R Z2610 u122 122),(R Z2610 u122 122)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4343 u112 112),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1073,Z5277,Z1073,Z1073⟩,⟨(R (R Z1974 u110 110) u118 118),Z6837,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨Z2864,Z7549,Z2864,Z2864⟩⟩,⟨⟨(R u75 Z573 75),Z4770,(R u75 Z573 75),(R u75 Z573 75)⟩,⟨(R u121 Z1270 121),(R (R Z5461 u56 56) u120 120),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2161,Z6937,Z2161,Z2161⟩,⟨Z3378,Z7677,Z3378,Z3378⟩⟩,⟨⟨(R u75 (R u71 Z749 71) 75),(R (R Z4934 u56 56) u120 120),(R u75 (R u71 Z749 71) 75),(R u75 (R u71 Z749 71) 75)⟩,⟨(R u32 Z1554 32),Z5753,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u62 Z2356 62),Z7112,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3661,Z7808,Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z289,Z3991,Z289,Z289⟩,⟨Z977,(R Z5158 u112 112),Z977,Z977⟩,⟨(R u36 Z1827 36),Z6770,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2645,Z7461,Z2645,Z2645⟩⟩,⟨⟨Z441,(R (R Z4544 u56 56) u120 120),Z441,Z441⟩,⟨Z1108,(R (R Z5307 u56 56) u120 120),Z1108,Z1108⟩,⟨(R u71 Z2012 71),Z6864,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2956 121),Z7598,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z620,(R (R Z4810 u56 56) u120 120),Z620,Z620⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),Z5484,(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨Z2220,Z6973,Z2220,Z2220⟩,⟨Z3447,Z7713,Z3447,Z3447⟩⟩,⟨⟨(R (R Z810 u96 96) u112 112),(R Z4959 u112 112),(R (R Z810 u96 96) u112 112),(R (R Z810 u96 96) u112 112)⟩,⟨(R u32 (R u28 Z1612 28) 32),Z5775,(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,⟨(R u63 Z2415 63),Z7296,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3719,Z7828,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3778,Z7852,(R u1 Z15 1)⟩,⟨Z879,Z5030,Z879,Z879⟩,⟨(R u65 Z1703 65),Z5823,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2507,Z7368,Z2507,Z2507⟩⟩,⟨⟨(R u71 Z321 71),Z4168,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1012,Z5202,Z1012,Z1012⟩,⟨Z1899,Z6798,Z1899,Z1899⟩,⟨(R u36 Z2682 36),Z7488,(R u36 Z2682 36),(R u36 Z2682 36)⟩⟩,⟨⟨Z485,(R (R (R Z4663 u56 56) u112 112) u120 120),Z485,Z485⟩,⟨(R u71 Z1163 71),Z5382,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R (R Z2081 u100 100) u112 112) u120 120),Z6886,(R (R (R Z2081 u100 100) u112 112) u120 120),(R (R (R Z2081 u100 100) u112 112) u120 120)⟩,⟨(R u121 Z3059 121),Z7625,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z675,(R Z4876 u112 112),Z675,Z675⟩,⟨Z1447,(R (R Z5574 u56 56) u120 120),Z1447,Z1447⟩,⟨Z2255,Z7024,Z2255,Z2255⟩,⟨Z3517,Z7777,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3830,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z914 u66 66),(R (R Z5070 u56 56) u120 120),(R Z914 u66 66),(R Z914 u66 66)⟩,⟨(R (R Z1760 u66 66) u100 100),Z6457,(R (R Z1760 u66 66) u100 100),(R (R Z1760 u66 66) u100 100)⟩,⟨Z2563,Z7390,Z2563,Z2563⟩⟩,⟨⟨(R u7 Z341 7),Z4276,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1049,Z5259,Z1049,Z1049⟩,⟨Z1931,Z6820,Z1931,Z1931⟩,⟨Z2764,Z7515,Z2764,Z2764⟩⟩,⟨⟨(R u75 (R Z543 u67 67) 75),Z4743,(R u75 (R Z543 u67 67) 75),(R u75 (R Z543 u67 67) 75)⟩,⟨(R Z1231 u120 120),Z5420,(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨(R u121 Z2126 121),Z6920,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3319,Z7658,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z719 7),Z4907,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5728,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R Z2320 u61 61),Z7073,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3591,Z7793,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3878,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z961,Z5138,Z961,Z961⟩,⟨(R (R Z1814 u67 67) u100 100),Z6725,(R (R Z1814 u67 67) u100 100),(R (R Z1814 u67 67) u100 100)⟩,⟨Z2619,Z7437,Z2619,Z2619⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4360 u56 56) u120 120),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1077,(R Z5285 u112 112),Z1077,Z1077⟩,⟨(R u7 Z1981 7),Z6851,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z2875 u120 120) u127 127),Z7561,(R (R Z2875 u120 120) u127 127),(R (R Z2875 u120 120) u127 127)⟩⟩,⟨⟨(R u75 Z579 75),Z4778,(R u75 Z579 75),(R u75 Z579 75)⟩,⟨(R u121 Z1277 121),Z5468,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2177,Z6941,Z2177,Z2177⟩,⟨Z3386,Z7697,Z3386,Z3386⟩⟩,⟨⟨(R u32 Z770 32),Z4942,(R u32 Z770 32),(R u32 Z770 32)⟩,⟨(R u63 Z1566 63),Z5757,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u62 Z2364 62),Z7139,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3670,Z7813,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R Z296 u66 66),(R (R Z4039 u56 56) u120 120),(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u28 Z981 28),(R Z5165 u112 112),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u36 Z1831 36),Z6774,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2651,Z7468,Z2651,Z2651⟩⟩,⟨⟨Z456,(R (R Z4580 u56 56) u120 120),Z456,Z456⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5333 u112 112),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u71 Z2019 71),Z6868,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2963 121),Z7604,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z628,Z4851,Z628,Z628⟩,⟨(R u28 Z1343 28),(R Z5490 u112 112),(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨(R u75 Z2225 75),Z6983,(R u75 Z2225 75),(R u75 Z2225 75)⟩,⟨Z3456,Z7719,Z3456,Z3456⟩⟩,⟨⟨(R u1 Z823 1),Z4971,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u32 Z1620 32),(R (R Z5783 u56 56) u120 120),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R (R Z2448 u112 112) u127 127),Z7301,(R (R Z2448 u112 112) u127 127),(R (R Z2448 u112 112) u127 127)⟩,⟨Z3737,Z7832,Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3784,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z891,(R Z5037 u112 112),Z891,Z891⟩,⟨(R u36 Z1714 36),(R (R (R Z5840 u56 56) u112 112) u120 120),(R u36 Z1714 36),(R u36 Z1714 36)⟩,⟨(R u57 Z2521 57),Z7375,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u71 Z326 71),Z4191,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1019,Z5211,Z1019,Z1019⟩,⟨Z1905,Z6802,Z1905,Z1905⟩,⟨(R u124 Z2707 124),Z7496,(R u124 Z2707 124),(R u124 Z2707 124)⟩⟩,⟨⟨(R Z491 u66 66),(R (R Z4684 u56 56) u120 120),(R Z491 u66 66),(R Z491 u66 66)⟩,⟨(R u71 Z1171 71),(R (R Z5387 u56 56) u120 120),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2089 57),Z6890,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u124 Z3105 124),Z7630,(R u124 Z3105 124),(R u124 Z3105 124)⟩⟩,⟨⟨Z680,(R (R Z4880 u56 56) u120 120),Z680,Z680⟩,⟨Z1464,(R Z5710 u112 112),Z1464,Z1464⟩,⟨Z2272,Z7030,Z2272,Z2272⟩,⟨Z3524,Z7781,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3839,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z938,Z5080,Z938,Z938⟩,⟨(R (R Z1764 u66 66) u100 100),Z6585,(R (R Z1764 u66 66) u100 100),(R (R Z1764 u66 66) u100 100)⟩,⟨(R Z2585 u54 54),Z7398,(R Z2585 u54 54),(R Z2585 u54 54)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4288 u112 112),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1054,(R (R Z5265 u56 56) u120 120),Z1054,Z1054⟩,⟨(R Z1949 u54 54),Z6828,(R Z1949 u54 54),(R Z1949 u54 54)⟩,⟨(R (R Z2770 u118 118) u125 125),Z7520,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨Z557,(R (R Z4748 u56 56) u120 120),Z557,Z557⟩,⟨Z1235,Z5425,Z1235,Z1235⟩,⟨Z2140,Z6926,Z2140,Z2140⟩,⟨Z3352,Z7667,Z3352,Z3352⟩⟩,⟨⟨(R u71 Z733 71),Z4913,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u62 Z1509 62),(R Z5734 u112 112),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2339,Z7077,Z2339,Z2339⟩,⟨Z3613,Z7799,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3882,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z968 u67 67),Z5148,(R Z968 u67 67),(R Z968 u67 67)⟩,⟨(R u36 Z1819 36),Z6732,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2626,Z7442,Z2626,Z2626⟩⟩,⟨⟨(R u65 Z421 65),(R Z4396 u112 112),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1084,(R Z5292 u112 112),Z1084,Z1084⟩,⟨(R u7 Z1990 7),Z6855,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2936 57),Z7577,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z587,Z4791,Z587,Z587⟩,⟨Z1288,(R Z5474 u112 112),Z1288,Z1288⟩,⟨(R (R Z2187 u110 110) u122 122),Z6950,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3413,Z7702,Z3413,Z3413⟩⟩,⟨⟨Z780,Z4946,Z780,Z780⟩,⟨(R (R Z1601 u96 96) u127 127),Z5763,(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨Z2401,Z7152,Z2401,Z2401⟩,⟨Z3696,Z7819,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4079,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u28 Z987 28),(R (R Z5169 u56 56) u120 120),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u36 Z1835 36),Z6780,(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨Z2657,Z7474,Z2657,Z2657⟩⟩,⟨⟨Z462,(R (R Z4612 u56 56) u120 120),Z462,Z462⟩,⟨(R u7 Z1132 7),Z5365,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2024,Z6872,Z2024,Z2024⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7608,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z635,Z4859,Z635,Z635⟩,⟨(R u75 Z1381 75),(R (R Z5496 u56 56) u120 120),(R u75 Z1381 75),(R u75 Z1381 75)⟩,⟨Z2232,Z7003,Z2232,Z2232⟩,⟨Z3470,Z7723,Z3470,Z3470⟩⟩,⟨⟨(R u65 Z843 65),(R Z5005 u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u1 Z1663 1),(R Z5796 u112 112),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2452 u112 112) u127 127),Z7325,(R (R Z2452 u112 112) u127 127),(R (R Z2452 u112 112) u127 127)⟩,⟨Z3753,Z7836,Z3753,Z3753⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3805,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z897,(R (R Z5044 u56 56) u120 120),Z897,Z897⟩,⟨(R u36 Z1724 36),(R (R Z5854 u56 56) u120 120),(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R u121 Z2542 121),Z7381,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),Z4219,(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨Z1023,Z5218,Z1023,Z1023⟩,⟨Z1919,Z6810,Z1919,Z1919⟩,⟨Z2735,Z7503,Z2735,Z2735⟩⟩,⟨⟨(R u75 Z523 75),(R (R Z4712 u56 56) u120 120),(R u75 Z523 75),(R u75 Z523 75)⟩,⟨Z1182,Z5393,Z1182,Z1182⟩,⟨(R u57 Z2100 57),Z6895,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R u62 (R (R Z3194 u54 54) u61 61) 62) u64 64),Z7637,(R (R u62 (R (R Z3194 u54 54) u61 61) 62) u64 64),(R (R u62 (R (R Z3194 u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z4890,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R Z1472 u61 61),(R (R Z5714 u56 56) u120 120),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2295,Z7060,Z2295,Z2295⟩,⟨Z3534,Z7785,Z3534,Z3534⟩⟩⟩,⟨⟨⟨Z184,Z3861,Z184,Z184⟩,⟨Z944,Z5088,Z944,Z944⟩,⟨(R u36 Z1773 36),Z6689,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2596,Z7408,Z2596,Z2596⟩⟩,⟨⟨(R u71 Z365 71),Z4315,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1064,Z5271,Z1064,Z1064⟩,⟨Z1957,Z6833,Z1957,Z1957⟩,⟨(R u63 Z2839 63),Z7536,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u28 Z562 28),Z4760,(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R u57 Z1245 57),Z5454,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2154,Z6931,Z2154,Z2154⟩,⟨Z3372,Z7673,Z3372,Z3372⟩⟩,⟨⟨(R u75 (R u71 Z742 71) 75),Z4921,(R u75 (R u71 Z742 71) 75),(R u75 (R u71 Z742 71) 75)⟩,⟨(R u62 (R u32 Z1516 32) 62),(R (R Z5740 u56 56) u120 120),(R u62 (R u32 Z1516 32) 62),(R u62 (R u32 Z1516 32) 62)⟩,⟨(R (R Z2346 u110 110) u125 125),Z7096,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3645,Z7803,Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z269,Z3886,Z269,Z269⟩,⟨(R u28 Z972 28),Z5152,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u36 Z1823 36),Z6742,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨Z2640,Z7456,Z2640,Z2640⟩⟩,⟨⟨(R u75 (R u65 Z428 65) 75),(R (R Z4412 u56 56) u120 120),(R u75 (R u65 Z428 65) 75),(R u75 (R u65 Z428 65) 75)⟩,⟨(R Z1100 u54 54),Z5299,(R Z1100 u54 54),(R Z1100 u54 54)⟩,⟨(R u7 Z1996 7),Z6859,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2946 57),Z7584,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z602,(R (R Z4796 u56 56) u120 120),Z602,Z602⟩,⟨(R u28 Z1302 28),(R (R Z5478 u56 56) u120 120),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2210,Z6964,Z2210,Z2210⟩,⟨Z3441,Z7706,Z3441,Z3441⟩⟩,⟨⟨(R Z806 u112 112),Z4952,(R Z806 u112 112),(R Z806 u112 112)⟩,⟨(R Z1605 u127 127),(R Z5769 u112 112),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u63 Z2407 63),Z7162,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3712,Z7824,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u7 Z309 7),(R (R Z4111 u56 56) u120 120),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z997,(R (R Z5184 u56 56) u120 120),Z997,Z997⟩,⟨(R u36 Z1839 36),Z6787,(R u36 Z1839 36),(R u36 Z1839 36)⟩,⟨Z2661,Z7478,Z2661,Z2661⟩⟩,⟨⟨Z469,Z4628,Z469,Z469⟩,⟨(R u7 Z1141 7),(R (R Z5370 u56 56) u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u36 Z2035 36),Z6876,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7615,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z647,Z4864,Z647,Z647⟩,⟨(R u32 (R u28 Z1395 28) 32),(R (R Z5539 u56 56) u120 120),(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,⟨Z2236,Z7010,Z2236,Z2236⟩,⟨Z3491,Z7729,Z3491,Z3491⟩⟩,⟨⟨(R u65 Z851 65),Z5013,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1680,Z5803,Z1680,Z1680⟩,⟨Z2461,Z7334,Z2461,Z2461⟩,⟨Z3758,Z7843,Z3758,Z3758⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36621 ok36621)
