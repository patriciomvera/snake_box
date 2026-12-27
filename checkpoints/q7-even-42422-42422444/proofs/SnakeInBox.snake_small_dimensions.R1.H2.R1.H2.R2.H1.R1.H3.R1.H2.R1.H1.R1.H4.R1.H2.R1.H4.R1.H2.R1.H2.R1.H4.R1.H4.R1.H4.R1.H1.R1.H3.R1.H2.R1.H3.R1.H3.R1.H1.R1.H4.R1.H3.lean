import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1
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
private def s16393 : Store4 := (node (node (node (node (node (node (lf 188423) (lf 108856349032460) (lf 188423) (lf 188423)) (lf 48933972287513) (lf 3539321) (lf 1026937269984591924)) (node (node (lf 15436529831) (lf 6789149501329412243482) (lf 15436529831) (lf 15436529831)) (lf 9076870067985174806694) (lf 116553870278680) (lf 1116992771199860790)) (node (node (lf 35737953542169) (lf 828755793683021866) (lf 35737953542169) (lf 35737953542169)) (lf 7986667575) (lf 9150449837458353291292) (lf 981890278326222912)) (node (lf 44535388872717) (lf 3547567) (lf 1116987273641525292) (lf 981901273442500692))) (node (node (node (lf 47832447000599) (lf 118753161936908) (lf 47832447000599) (lf 47832447000599)) (lf 1558295504352788506) (lf 1026906483658555416) (lf 128649974775860)) (node (node (lf 26941055131685) (lf 118753161936928) (lf 26941055131685) (lf 26941055131685)) (lf 1071986469458690218) (lf 1117010363385823256) (lf 981886979388538938)) (node (lf 1414162721943142426) (lf 16376496348) (lf 8043744272225569259548) (lf 963882476215304264)) (node (lf 12396644407632502292552) (lf 3391829) (lf 1035922479141093420) (lf 8486529212276024311894))) (node (node (node (lf 12483526811) (lf 118753161674772) (lf 12483526811) (lf 12483526811)) (lf 53332690034775) (lf 116553870114840) (lf 864791190456238134)) (node (node (lf 4362477613) (lf 5369102372) (lf 4362477613) (lf 4362477613)) (lf 1648378493358686254) (lf 774704904257503260) (lf 1035930175722487866)) (node (lf 46734412161093) (lf 3260687) (lf 918828887084269612) (lf 1053959967663112264)) (node (lf 1098999269854716114) (lf 3514795) (lf 864793387331960884) (lf 9150621013826612281444))) (node (node (node (lf 2214846491) (lf 7969759134248457289750) (lf 2214846491) (lf 2214846491)) (lf 1876069) (lf 102259413696536) (lf 9150503894947532996662)) (node (node (lf 12416639143) (lf 999917870841004068) (lf 12416639143) (lf 12416639143)) (lf 2007251) (lf 7527091322972686172188) (lf 7896125303430559924288)) (node (lf 48933703852101) (lf 3375413) (lf 864785691287486508) (lf 1117021358502264904)) (node (lf 9076798001593970114710) (lf 3285391) (lf 112155286896692) (lf 108856348934156)))) (node (node (node (node (lf 221195) (lf 108856349065228) (lf 221195) (lf 221195)) (lf 66526963769369) (lf 3383707) (lf 981902372551442484)) (node (node (lf 1333096279248781348) (lf 118753161674784) (lf 1333096279248781348) (lf 1333096279248781348)) (lf 2040037) (lf 128649974579224) (lf 864793387868880954)) (node (node (lf 66524279119897) (lf 972870983906525226) (lf 66524279119897) (lf 66524279119897)) (lf 16712130743) (lf 981870486714122268) (lf 9150566950839874437184)) (node (lf 129757137707210) (lf 3293511) (lf 9150503889449974857772) (lf 1035944469373648980))) (node (node (node (lf 14362787991) (lf 891797393312530452) (lf 14362787991) (lf 14362787991)) (lf 999920078253867210) (lf 864785690750451736) (lf 1053968763756265524)) (node (node (lf 1351106279510458404) (lf 828753594659684388) (lf 1351106279510458404) (lf 1351106279510458404)) (lf 15906726117) (lf 125351037239320) (lf 1053944574500208698)) (node (lf 102816283967642) (lf 991297) (lf 8486484144393913319452) (lf 1035940071326974024)) (node (lf 1728595) (lf 3539285) (lf 9150620983040286703660) (lf 1026940568519573594))) (node (node (node (lf 1286173) (lf 91264834125844) (lf 1286173) (lf 1286173)) (lf 14967062742) (lf 125351036878872) (lf 9150449851752004452406)) (node (node (lf 3959857203) (lf 909828284765110308) (lf 3959857203) (lf 3959857203)) (lf 16040943847) (lf 819740897712701468) (lf 9150620990736868098106)) (node (lf 11953868503918762827842) (lf 3408153) (lf 1035922479140732972) (lf 1035947767908483144)) (node (lf 1761367) (lf 3457381) (lf 1053944574500094004) (lf 16441966612))) (node (node (node (lf 35736342732825) (lf 972859988790083606) (lf 35736342732825) (lf 35736342732825)) (lf 1603336999258325028) (lf 1116994970222805016) (lf 8634031089679745056822)) (node (node (lf 1515577) (lf 828753595465138214) (lf 1515577) (lf 1515577)) (lf 1859763) (lf 819740900531290140) (lf 8486421113790339317824)) (node (lf 58829979623499) (lf 3506485) (lf 864785692898099244) (lf 981896875395989580)) (node (lf 66526426882133) (lf 3359091) (lf 6443040820) (lf 122052099080204)))) (node (node (node (node (lf 1207006483456303114) (lf 909818389160312844) (lf 1207006483456303114) (lf 1207006483456303114)) (lf 14564376788) (lf 774704900767711256) (lf 1117010363385823284)) (node (node (lf 58827831877675) (lf 108856349163552) (lf 58827831877675) (lf 58827831877675)) (lf 1630363545429098570) (lf 981901273039798296) (lf 864793389479493690)) (node (node (lf 136902151184567) (lf 101160439021624) (lf 136902151184567) (lf 136902151184567)) (lf 16577650871) (lf 1053928081825792028) (lf 1116998268757999680)) (node (lf 15839494349) (lf 3195211) (lf 9150539918246993887276) (lf 9150611997831264501844))) (node (node (node (lf 48930482233367) (lf 101158828113940) (lf 48930482233367) (lf 48930482233367)) (lf 14832853205) (lf 94564442800152) (lf 7527109351664846848054)) (node (node (lf 15839109290) (lf 891806189405683748) (lf 15839109290) (lf 15839109290)) (lf 1941709) (lf 1117018059967332376) (lf 9150503897146556252218)) (node (lf 1532087) (lf 3514795) (lf 1116978477548699676) (lf 981901273039798344)) (node (lf 14430150867) (lf 3359067) (lf 918834384642424884) (lf 9150621008329054142554))) (node (node (node (lf 18143888187405) (lf 747680004065984534) (lf 18143888187405) (lf 18143888187405)) (lf 53332287299617) (lf 837769590141796376) (lf 981884780365283382)) (node (node (lf 1387139475112869908) (lf 1071957873766367268) (lf 1387139475112869908) (lf 1387139475112869908)) (lf 974931) (lf 981870486713958428) (lf 963875879145504832)) (node (lf 1753287) (lf 3178785) (lf 819749695013699628) (lf 126450683084872)) (node (lf 103367511432038939215151174) (lf 3408231) (lf 954868679756480564) (lf 84664140333068))) (node (node (node (lf 10625756950164884652056) (lf 84664811520026) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 61029808136231) (lf 963875879145439256) (lf 8486466144289054965814)) (node (node (lf 66524279136309) (lf 7969822193439333613606) (lf 66524279136309) (lf 66524279136309)) (lf 2007269) (lf 837755297430192156) (lf 8412670166292385923136)) (node (lf 15705145547) (lf 3506487) (lf 9150449846254446313516) (lf 1035940071327137868)) (node (lf 53332287348761) (lf 3539315) (lf 136347495497780) (lf 82466593488908)))) (node (node (node (node (lf 29139004497941) (lf 118753161773068) (lf 29139004497941) (lf 29139004497941)) (lf 52232909840411) (lf 85766739034136) (lf 1053962166686400564)) (node (node (lf 128655344107691) (lf 891813885987192864) (lf 128655344107691) (lf 128655344107691)) (lf 131407546245323) (lf 1117009263874179096) (lf 9150449853951027707962)) (node (lf 136352328261814) (lf 1121531563521802424) (lf 954848889352650780) (lf 8634112159970596012096)) (node (lf 7449747535) (lf 3211601) (lf 981879283209945132) (lf 981902372954128470))) (node (node (node (lf 10330573028833030774804) (lf 118753161642004) (lf 10330573028833030774804) (lf 10330573028833030774804)) (lf 14832803997) (lf 102258474123288) (lf 7527136373262611120182)) (node (node (lf 7449485359) (lf 101158828245028) (lf 7449485359) (lf 7449485359)) (lf 15906480301) (lf 6715389547731715719196) (lf 8486466146488078221370)) (node (lf 1581240) (lf 3326221) (lf 9150620974244193681436) (lf 1053958868151468104)) (node (lf 1531272257522516036) (lf 3490139) (lf 100062001020980) (lf 1117018059967332448))) (node (node (node (lf 1286298) (lf 909809593067274262) (lf 1286298) (lf 1286298)) (lf 7181475939) (lf 963870381587218456) (lf 1053942375476953142)) (node (node (lf 11437512781245968695334) (lf 118753161936932) (lf 11437512781245968695334) (lf 11437512781245968695334)) (lf 679987) (lf 1053928081825628188) (lf 1035933474257174592)) (node (lf 15436792007) (lf 3375405) (lf 8412535047308448284716) (lf 1053967664244621384)) (node (lf 122609976631495) (lf 3391851) (lf 1026926274868150324) (lf 93461307097100))) (node (node (node (lf 55528894341157) (lf 972862187813208090) (lf 55528894341157) (lf 55528894341157)) (lf 16040911047) (lf 1035933474257109016) (lf 9150566945342316298294)) (node (node (lf 3825655833) (lf 972868784883269670) (lf 3825655833) (lf 3825655833)) (lf 8121147479) (lf 864776896805077020) (lf 8412679173491640680512)) (node (lf 1679437) (lf 3506491) (lf 981879282807144492) (lf 9150621000632472748108)) (node (lf 53332287332425) (lf 3424633) (lf 1053954470104891444) (lf 972862187813158924))))) (node (node (node (node (node (lf 319495) (lf 5368971276) (lf 319495) (lf 319495)) (lf 66526426865689) (lf 3187075) (lf 1035944469373550644)) (node (node (lf 15436529831) (lf 909811792090628122) (lf 15436529831) (lf 15436529831)) (lf 1892581) (lf 117653516124184) (lf 9150611981338590085174)) (node (node (lf 66524816023605) (lf 93463052156970) (lf 66524816023605) (lf 66524816023605)) (lf 2040055) (lf 918820090991411228) (lf 8412697187890150195264)) (node (lf 1495239061920104516) (lf 3195205) (lf 918828888426643500) (lf 8412697198885266473044))) (node (node (node (lf 84023517438318590189256710) (lf 82465788182548) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 122610379350219) (lf 1035913683047514136) (lf 136347495694388)) (node (node (lf 26941055131661) (lf 972886377069330464) (lf 26941055131661) (lf 26941055131661)) (lf 1071986469458493610) (lf 119853210615832) (lf 102261024423994)) (node (lf 12550824107) (lf 1958111) (lf 8486466129995403804700) (lf 981896874993221704)) (node (lf 1513254010252525640) (lf 3424597) (lf 1053936877919010860) (lf 9150611998930776129622))) (node (node (node (lf 14631010459) (lf 91262686642196) (lf 14631010459) (lf 14631010459)) (lf 53332690034719) (lf 117653515960344) (lf 8412580088802280210486)) (node (node (lf 1369129474381430828) (lf 118753161773092) (lf 1369129474381430828) (lf 1369129474381430828)) (lf 16040943847) (lf 8412490002516081475612) (lf 1116994970223116346)) (node (lf 55530505183301) (lf 3293455) (lf 954857684640104492) (lf 1117010363385823304)) (node (lf 134154915848402) (lf 3375461) (lf 102259413696564) (lf 9150639028225121796196))) (node (node (node (lf 2214846487) (lf 82467935879190) (lf 2214846487) (lf 2214846487)) (lf 195719848542276) (lf 102261024309272) (lf 8043735279319965663286)) (node (node (lf 12416639127) (lf 6789167522324991524902) (lf 12416639127) (lf 12416639127)) (lf 2023651) (lf 7822239228152575868956) (lf 8043699256020504772672)) (node (lf 12101460473106039095364) (lf 3391797) (lf 7527136367765052981292) (lf 954875277631717452)) (node (lf 1777753) (lf 3309935) (lf 116553870278708) (lf 111055640625164)))) (node (node (node (node (lf 352267) (lf 111055640756236) (lf 352267) (lf 352267)) (lf 66526426767385) (lf 6443040775) (lf 117654187327540)) (node (node (lf 162731479318564) (lf 122052099211296) (lf 162731479318564) (lf 162731479318564)) (lf 16644882660) (lf 136347495497752) (lf 7527136375461634375738)) (node (node (lf 4362543129) (lf 118753162035248) (lf 4362543129) (lf 4362543129)) (lf 2023655) (lf 85768350007324) (lf 1026926274868412480)) (node (lf 14765629642) (lf 3408201) (lf 8043735273822407524396) (lf 1053958868151566420))) (node (node (node (lf 14362787991) (lf 84667764260884) (lf 14362787991) (lf 14362787991)) (lf 999920078253867162) (lf 94562832187416) (lf 1117019159478976564)) (node (node (lf 1351104630041640972) (lf 91264834125860) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 15906726093) (lf 126450683084824) (lf 1116994970222919738)) (node (lf 12953542839) (lf 794689) (lf 9150566931048665137180) (lf 1053954470104891464)) (node (lf 5839167571) (lf 3359063) (lf 9150638997438796218412) (lf 1035947767908532314))) (node (node (node (lf 18143888236565) (lf 972868784883023892) (lf 18143888236565) (lf 18143888236565)) (lf 53332690018337) (lf 126450682724376) (lf 918834384642572342)) (node (node (lf 3959873587) (lf 101160438923300) (lf 3959873587) (lf 3959873587)) (lf 1958125) (lf 837755296490618908) (lf 9150639005135377612858)) (node (lf 56630687899719) (lf 3490073) (lf 1053936877918650412) (lf 1053962166686400584)) (node (lf 48934106488855) (lf 3506533) (lf 1116994970222805044) (lf 134701583253540))) (node (node (node (lf 53328528777241) (lf 7969885235038023893014) (lf 53328528777241) (lf 53328528777241)) (lf 195719848296484) (lf 105557948629016) (lf 9150539923744552026166)) (node (node (lf 35737953558581) (lf 7305739406784581795878) (lf 35737953558581) (lf 35737953558581)) (lf 1728691) (lf 8486322014807327686684) (lf 8633995066380284166208)) (node (lf 99739700883462732043010058) (lf 3522869) (lf 8412580083304722071596) (lf 8412697194487219961932)) (node (lf 48934106603545) (lf 3391859) (lf 125351037042740) (lf 130849265844236)))) (node (node (node (node (lf 1207006484530044938) (lf 828755793682972684) (lf 1207006484530044938) (lf 1207006484530044938)) (lf 16644776150) (lf 85765396856856) (lf 119853210615860)) (node (node (lf 129205167038635) (lf 5369102368) (lf 129205167038635) (lf 129205167038635)) (lf 1630363545429098538) (lf 116554675683352) (lf 8412580091001303466042)) (node (node (lf 12886417590) (lf 7969885253729721565240) (lf 12886417590) (lf 12886417590)) (lf 2039929) (lf 1116978477548503068) (lf 8486529200181396406336)) (node (lf 5436465227) (lf 3457357) (lf 963864884700430380) (lf 8634112170965712289876))) (node (node (node (lf 48930482233365) (lf 4563664916) (lf 48930482233365) (lf 48930482233365)) (lf 14832853197) (lf 1026915279751708696) (lf 837769592691966006)) (node (node (lf 1933485) (lf 909820588183601188) (lf 1933485) (lf 1933485)) (lf 1941677) (lf 1117019159478976536) (lf 954865382027067450)) (node (lf 12886425782) (lf 3383707) (lf 8634103132980131954716) (lf 116554675683400)) (node (lf 14698586323) (lf 3391835) (lf 954863182198259764) (lf 9150639022727563657306))) (node (node (node (lf 1279039888305635348) (lf 828744798566613014) (lf 1279039888305635348) (lf 1279039888305635348)) (lf 6510288929) (lf 864791188308672536) (lf 100062001168438)) (node (node (lf 11363446580124630417428) (lf 108856349327396) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 974899) (lf 85768349843484) (lf 981890277923422272)) (node (lf 1884359) (lf 3408169) (lf 7527091331768779194412) (lf 128649974775880)) (node (lf 103367511432038939215151126) (lf 3424615) (lf 963875879145439284) (lf 2147647500))) (node (node (node (lf 3557138469) (lf 84666959003674) (lf 3557138469) (lf 3557138469)) (lf 13208400242012121219110) (lf 981890277923356696) (lf 9150548930943806783542)) (node (node (lf 4362543159) (lf 8191183122324250886182) (lf 4362543159) (lf 4362543159)) (lf 2007253) (lf 837755299040804892) (lf 8634031095177303195712)) (node (lf 128657491853515) (lf 3359035) (lf 918828887084433452) (lf 1053954470105055308)) (node (lf 66526426882121) (lf 3252619) (lf 112156629106740) (lf 84666958954508)))) (node (node (node (node (lf 46731190542357) (lf 101159633616908) (lf 46731190542357) (lf 46731190542357)) (lf 1558297154224275530) (lf 918820090991050776) (lf 1117012562409111604)) (node (node (lf 128655344107691) (lf 101160438923296) (lf 128655344107691) (lf 128655344107691)) (lf 131407411962059) (lf 981902372551442456) (lf 918836583665827898)) (node (lf 16644571321) (lf 2007277) (lf 8412670146501176623132) (lf 9150620994035402981440)) (node (lf 5302214727) (lf 3244369) (lf 8486484153190006341676) (lf 1026938369496318038))) (node (node (node (lf 1269787) (lf 91262015537172) (lf 1269787) (lf 1269787)) (lf 14832738461) (lf 105557411659800) (lf 7822284278442500816950)) (node (node (lf 7449468971) (lf 4563796004) (lf 7449468971) (lf 7449468971)) (lf 1957999) (lf 7084324429206577840156) (lf 9150548933142830039098)) (node (lf 4765294659) (lf 3162383) (lf 819749693805723692) (lf 1117009263874179144)) (node (lf 1531272257522515988) (lf 3277151) (lf 1026920777309929524) (lf 1053968763756265568))) (node (node (node (lf 14765236378) (lf 972859988789985302) (lf 14765236378) (lf 14765236378)) (lf 7181492323) (lf 100062001020952) (lf 1116992771199664182)) (node (node (lf 11437512781245968695318) (lf 108857020432420) (lf 11437512781245968695318) (lf 11437512781245968695318)) (lf 1666396739890462770) (lf 1116978477548339228) (lf 1053947873035092032)) (node (lf 44535120453701) (lf 3457325) (lf 9150404810258172526636) (lf 1117018059967332424)) (node (lf 122609976533143) (lf 3441003) (lf 1035933474257109044) (lf 3221389324))) (node (node (node (lf 6912663591) (lf 747682203089272858) (lf 6912663591) (lf 6912663591)) (lf 16040911015) (lf 1053947873035026456) (lf 1026920777310273590)) (node (node (lf 8120639543) (lf 7969885243834116915238) (lf 8120639543) (lf 8120639543)) (lf 8121147447) (lf 8412580074508629049372) (lf 8486466149786613104704)) (node (lf 44535388921925) (lf 3522875) (lf 94564443029548) (lf 963886874932985940)) (node (lf 66526963769429) (lf 3449251) (lf 1117004865827602484) (lf 3221487628))))) (node (node (node (node (node (lf 581639) (lf 118753161641996) (lf 581639) (lf 581639)) (lf 66526963769417) (lf 3219847) (lf 1053958868151468084)) (node (node (lf 3288653861) (lf 101158828146720) (lf 3288653861) (lf 3288653861)) (lf 16711999717) (lf 6443040792) (lf 9150620988537844842550)) (node (node (lf 3825639449) (lf 93463857463338) (lf 3825639449) (lf 3825639449)) (lf 16712130791) (lf 954848888547246108) (lf 8486484164185122619456)) (node (lf 1495237412451287052) (lf 3211591) (lf 8412634126500250615852) (lf 9150566961834990714964))) (node (node (node (lf 1491095) (lf 972859988789870612) (lf 1491095) (lf 1491095)) (lf 121510733373595) (lf 1116978477548142616) (lf 1053967664244621364)) (node (node (lf 24741897609229) (lf 999917870841004064) (lf 24741897609229) (lf 24741897609229)) (lf 1062978719843958954) (lf 1026940568519524376) (lf 1026922976333332538)) (node (lf 12550824091) (lf 16510730462) (lf 981870487116922908) (lf 112156629106760)) (node (lf 1513262256791076940) (lf 3473749) (lf 1116987273641721900) (lf 8634112172065223917654))) (node (node (node (lf 119859250954395) (lf 91264028819476) (lf 119859250954395) (lf 119859250954395)) (lf 105784551419033653416149022) (lf 119852807651352) (lf 8486367065097252634678)) (node (node (lf 1466419) (lf 101159633616932) (lf 1466419) (lf 1466419)) (lf 1958123) (lf 8633850931400998748188) (lf 8634103149472806371386)) (node (lf 55531042054213) (lf 3326223) (lf 981879282806980652) (lf 119853210615880)) (node (lf 134155184283858) (lf 3391845) (lf 102261024309300) (lf 9150639029324633423974))) (node (node (node (lf 6375612447) (lf 891795194289455126) (lf 6375612447) (lf 6375612447)) (lf 195719848542244) (lf 1026922976333217816) (lf 954863183003811894)) (node (node (lf 12282388631) (lf 765703200681836582) (lf 12282388631) (lf 12282388631)) (lf 2023635) (lf 7896026204447548293148) (lf 918839883542921280)) (node (lf 1477229061658452036) (lf 3424565) (lf 7822284272944942678060) (lf 963882476886474828)) (node (lf 53332287348821) (lf 3342703) (lf 117653516124212) (lf 5368872972)))) (node (node (node (node (lf 614411) (lf 118753161674764) (lf 614411) (lf 614411)) (lf 136903762043093) (lf 136347495497735) (lf 1035945568885194804)) (node (node (lf 162731479400484) (lf 828753594659684384) (lf 162731479400484) (lf 162731479400484)) (lf 1925227) (lf 1117004865827602456) (lf 7896071256936496496698)) (node (node (lf 8120705081) (lf 999917870841004080) (lf 8120705081) (lf 8120705081)) (lf 2023639) (lf 1026906483658915868) (lf 1035933474257371200)) (node (lf 15839371466) (lf 3490121) (lf 954857685445673004) (lf 1117009263874277460))) (node (node (node (lf 18143619768341) (lf 972862187813158932) (lf 18143619768341) (lf 18143619768341)) (lf 990912328639266970) (lf 954857684640038936) (lf 1117021358502264884)) (node (node (lf 1351106279510409228) (lf 828755793682972708) (lf 1351106279510409228) (lf 1351106279510409228)) (lf 15906726061) (lf 136347495694360) (lf 918836585008037946)) (node (lf 1581243) (lf 3187075) (lf 1026906483659112476) (lf 1117004865827602504)) (node (lf 6107603027) (lf 3424599) (lf 864791188308672564) (lf 1117012562409160794))) (node (node (node (lf 18143888236557) (lf 118753161773076) (lf 18143888236557) (lf 18143888236557)) (lf 53332689952801) (lf 128649974415384) (lf 954863182198407222)) (node (node (lf 12550856883) (lf 972878680487821348) (lf 12550856883) (lf 12550856883)) (lf 1949932) (lf 864776894657495068) (lf 918839882200711232)) (node (lf 98530627489893313900199942) (lf 3375389) (lf 1116987273641361452) (lf 1117012562409111624)) (node (lf 47834326425623) (lf 3539301) (lf 105557948629044) (lf 134702522892324))) (node (node (node (lf 53330676293661) (lf 909809593470238742) (lf 53330676293661) (lf 53330676293661)) (lf 134156258156770) (lf 918839882200645656) (lf 8043744286519220420662)) (node (node (lf 3825655861) (lf 7453313359374526644262) (lf 3825655861) (lf 3825655861)) (lf 1108019663920054450) (lf 8633895967397272535068) (lf 9150503900445091135552)) (node (lf 129207314784459) (lf 3359031) (lf 8486367059599694495788) (lf 9150566957436944203852)) (node (lf 53332287348809) (lf 3424627) (lf 126450682888244) (lf 82465788182540)))) (node (node (node (node (lf 9961593105864873558022) (lf 972870983906312204) (lf 9961593105864873558022) (lf 9961593105864873558022)) (lf 16644776148) (lf 819740897712504856) (lf 1026940568519524404)) (node (node (lf 12483657899) (lf 118753161773088) (lf 12483657899) (lf 12483657899)) (lf 1630363545428901930) (lf 1026937269984591896) (lf 8486367067296275890234)) (node (node (lf 136352328261814) (lf 909828285167910968) (lf 136352328261814) (lf 136352328261814)) (lf 1693419988264353848) (lf 8043699236229295472668) (lf 8634103152771341254720)) (node (lf 5436465223) (lf 3490125) (lf 8412679162496524402732) (lf 9150621005030519259220))) (node (node (node (lf 84628054252200188107210772) (lf 108856349032468) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 14832853149) (lf 1116987273641295896) (lf 9150422830154240180278)) (node (node (lf 3288719403) (lf 93463857414180) (lf 3288719403) (lf 3288719403)) (lf 15906676941) (lf 1117021358502264856) (lf 9150539925943575281722)) (node (lf 1581121) (lf 3178765) (lf 9150611967044938924060) (lf 1026937269984591944)) (node (lf 14698602707) (lf 3440987) (lf 963870381587218484) (lf 1035953265466703968))) (node (node (node (lf 1279038238836817932) (lf 765694402843934742) (lf 1279038238836817932) (lf 1279038238836817932)) (lf 6510223393) (lf 100060390408216) (lf 1026920777310076982)) (node (node (lf 1387137825643986964) (lf 111055641018404) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 811091) (lf 1026906483658752028) (lf 105559559307328)) (node (lf 15436792007) (lf 3457321) (lf 7896026213243641315372) (lf 136347495694408)) (node (lf 122610110881991) (lf 3457383) (lf 981890277923356724) (lf 2416082956))) (node (node (node (lf 6778363941) (lf 891797393312579610) (lf 6778363941) (lf 6778363941)) (lf 13208400238163494748198) (lf 105559559241752) (lf 981884780768084022)) (node (node (lf 35737953558553) (lf 8781478932684030279718) (lf 35737953558553) (lf 35737953558553)) (lf 2023543) (lf 864776895194464284) (lf 9150539929242110165056)) (node (lf 128657491853515) (lf 3440955) (lf 954857684640268332) (lf 1117004865827766348)) (node (lf 48934106505241) (lf 3375481) (lf 1026932871938015284) (lf 891797393312530444)))) (node (node (node (node (lf 46732801155093) (lf 909828284765110284) (lf 46732801155093) (lf 46732801155093)) (lf 1558297154224275482) (lf 963856087935844376) (lf 125351037239348)) (node (node (lf 15704998059) (lf 999900278654697504) (lf 15704998059) (lf 15704998059)) (lf 131407411765419) (lf 117654187327512) (lf 954865381221662778)) (node (lf 172627285393450) (lf 2007261) (lf 8486457122796149047324) (lf 9150639008433912496192)) (node (lf 6375989323) (lf 3342673) (lf 9150566939844758159404) (lf 1035945568885276758))) (node (node (node (lf 50031738724379) (lf 108856349065236) (lf 50031738724379) (lf 50031738724379)) (lf 995415378645057692) (lf 4832264216) (lf 7896071254737473241142)) (node (node (lf 7449468967) (lf 108856349163556) (lf 7449468967) (lf 7449468967)) (lf 61030076833871) (lf 774704902646890524) (lf 9150566947541339553850)) (node (lf 5033730115) (lf 3211535) (lf 864785690750517292) (lf 117654187327560)) (node (lf 1531270608053633044) (lf 3318163) (lf 1053942375476805684) (lf 1117019159478976608))) (node (node (node (lf 14765236378) (lf 7453232285785140805654) (lf 14765236378) (lf 14765236378)) (lf 15772459235) (lf 1116992771199516696) (lf 918834385984782390)) (node (node (lf 93696104703966975552176150) (lf 972886377069330468) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 2023669) (lf 7084369465202851627036) (lf 1116998268757803072)) (node (lf 48933166964805) (lf 3522861) (lf 837764095133827116) (lf 1053968763756265544)) (node (lf 9076798002144061571270) (lf 3457387) (lf 1053947873035026484) (lf 101158828015628))) (node (node (node (lf 1491111) (lf 765696601867190298) (lf 1491111) (lf 1491111)) (lf 16577781959) (lf 1116998268757737496) (lf 1035927976699232310)) (node (node (lf 66524279136281) (lf 972868784883367974) (lf 66524279136281) (lf 66524279136281)) (lf 7986798679) (lf 8486367050803601473564) (lf 8634040102376557953088)) (node (lf 44535388921869) (lf 3350935) (lf 1026915279751938092) (lf 8486466160781729382484)) (node (lf 53332287332377) (lf 3473785) (lf 981901273039798324) (lf 101158828113932))))) (node (node (node (node (node (lf 106507) (lf 101158828146700) (lf 106507) (lf 106507)) (lf 53332287234073) (lf 3416479) (lf 1117009263874179124)) (node (node (lf 3825606693) (lf 111055640756256) (lf 3825606693) (lf 3825606693)) (lf 2040039) (lf 125351037042712) (lf 9150639002936354357302)) (node (node (lf 8120639541) (lf 972870983906361386) (lf 8120639541) (lf 8120639541)) (lf 16712130775) (lf 963856087936204828) (lf 8634058116775067467840)) (node (lf 1495239061920055308) (lf 3227975) (lf 8486421102795223040044) (lf 1026937269984690260))) (node (node (node (lf 1753239) (lf 84666958954516) (lf 1753239) (lf 1753239)) (lf 122610245001371) (lf 94561490010136) (lf 1117018059967332404)) (node (node (lf 26941055082509) (lf 765703198936973348) (lf 26941055082509) (lf 26941055082509)) (lf 1941739) (lf 1117012562409111576) (lf 1035930175722291258)) (node (lf 12550758555) (lf 991329) (lf 8412697168098940895260) (lf 1026932871938015304)) (node (lf 1513262256791076936) (lf 3490133) (lf 9150611975841031946284) (lf 9150621006130030886998))) (node (node (node (lf 14631256219) (lf 891803990382395412) (lf 14631256219) (lf 14631256219)) (lf 14967070935) (lf 6442876952) (lf 8633941017687197483062)) (node (node (lf 3691421747) (lf 891813885987192868) (lf 3691421747) (lf 3691421747)) (lf 1958119) (lf 9150359765465805717532) (lf 9150611983537613340730)) (node (lf 55531042086981) (lf 3227927) (lf 94564442865708) (lf 1026940568519524424)) (node (lf 134155184308437) (lf 3424613) (lf 1035930175722176564) (lf 16441835532))) (node (node (node (lf 2080595991) (lf 82468741185558) (lf 2080595991) (lf 2080595991)) (lf 1603336999258325028) (lf 1035930175722176536) (lf 8486457137089800208438)) (node (node (lf 9076626847213796245654) (lf 828753594659766310) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1859795) (lf 8043600157037493141532) (lf 8412634137495366893632)) (node (lf 1663051) (lf 3473717) (lf 8043645201829859950636) (lf 8486466156383682871372)) (node (lf 48934106603593) (lf 3482023) (lf 119852807815220) (lf 118753161543692)))) (node (node (node (node (lf 42334217805837) (lf 828753594659684364) (lf 42334217805837) (lf 42334217805837)) (lf 136354006221012) (lf 136347495497739) (lf 1053959967663112244)) (node (node (lf 1400875) (lf 4563796000) (lf 1400875) (lf 1400875)) (lf 61030076604459) (lf 963886874261880856) (lf 8043645209526441345082)) (node (node (lf 8120639513) (lf 909828284765208632) (lf 8120639513) (lf 8120639513)) (lf 2023607) (lf 1035913683047874588) (lf 1053947873035288640)) (node (lf 129757137707210) (lf 3162443) (lf 8634031084182186917932) (lf 8634103163766457532500))) (node (node (node (lf 48929945346069) (lf 2416181268) (lf 48929945346069) (lf 48929945346069)) (lf 999919527894007962) (lf 981879282806915096) (lf 837769591081353270)) (node (node (lf 15839109290) (lf 93463052107812) (lf 15839109290) (lf 15839109290)) (lf 1941733) (lf 1053967664244621336) (lf 8486421110491804434490)) (node (lf 1581239) (lf 3318163) (lf 1035913683048071196) (lf 963886874261880904)) (node (lf 6107619411) (lf 3490135) (lf 100060390408244) (lf 9150612001129799385178))) (node (node (node (lf 15944730714125) (lf 999917870841004052) (lf 15944730714125) (lf 15944730714125)) (lf 6510288977) (lf 136347495333912) (lf 963870381587365942)) (node (node (lf 1387139475112869924) (lf 999900278654697508) (lf 1387139475112869924) (lf 1387139475112869924)) (lf 974947) (lf 85766739230748) (lf 954868679756546112)) (node (lf 98531217785703672605851654) (lf 3440925) (lf 7084369473998944649260) (lf 125351037239368)) (node (lf 52232641372183) (lf 3359079) (lf 918839882200645684) (lf 82464848642060))) (node (node (node (lf 53330676293657) (lf 8191327228716233981974) (lf 53330676293657) (lf 53330676293657)) (lf 1892455) (lf 954868679756480536) (lf 963870382258569270)) (node (node (lf 31339772813337) (lf 828753596270444582) (lf 31339772813337) (lf 31339772813337)) (lf 2040053) (lf 9150404801462079504412) (lf 954868680561950784)) (node (lf 14631403723) (lf 3408183) (lf 8633941012189639344172) (lf 1026932871938179148)) (node (lf 66526963769431) (lf 3506547) (lf 128649974579252) (lf 765694402843820044)))) (node (node (node (node (lf 1812127763) (lf 101158828245004) (lf 1812127763) (lf 1812127763)) (lf 1794139) (lf 864776894657298456) (lf 1035947767908483124)) (node (node (lf 15704883371) (lf 101159633616928) (lf 15704883371) (lf 15704883371)) (lf 1630361895557480490) (lf 1035944469373550616) (lf 8633941019886220738618)) (node (node (lf 16644513974) (lf 118753162035268) (lf 16644513974) (lf 16644513974)) (lf 16711884985) (lf 8043735265026314502172) (lf 9150611986836148224064)) (node (lf 6376005711) (lf 3178833) (lf 9150548925446248644652) (lf 9150639019429028773972))) (node (node (node (lf 10330573028832560988180) (lf 5368971284) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 14832804045) (lf 100059182432280) (lf 864791188845625398)) (node (node (lf 3288719399) (lf 972870983906312228) (lf 3288719399) (lf 3288719399)) (lf 15906676909) (lf 774704901304713244) (lf 963872581281824826)) (node (lf 1441187618644951072) (lf 3195149) (lf 8634112140179386712092) (lf 1035944469373550664)) (node (lf 1744981) (lf 3473755) (lf 981884780365135924) (lf 1053967664244621408))) (node (node (node (lf 1279039888305586188) (lf 82466593603606) (lf 1279039888305586188) (lf 1279039888305586188)) (lf 6913040483) (lf 954863182198259736) (lf 1035927976699035702)) (node (node (lf 1387139475112755220) (lf 5369266212) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 811059) (lf 1035913683047710748) (lf 1026926274868215872)) (node (lf 15436792007) (lf 3522857) (lf 819749696624312364) (lf 1035953265466703944)) (node (lf 122610110881943) (lf 3359083) (lf 105559559241780) (lf 91262015406092))) (node (node (node (lf 6778429477) (lf 84667764310042) (lf 6778429477) (lf 6778429477)) (lf 15504007367) (lf 1026926274868150296) (lf 8412697182392592056374)) (node (node (lf 66524816023607) (lf 909818389160558630) (lf 66524816023607) (lf 66524816023607)) (lf 8121147495) (lf 7822284264148849655836) (lf 963875879816708160)) (node (lf 15705260235) (lf 3473723) (lf 963864884029227052) (lf 8486529206778466173004)) (node (lf 66526426882073) (lf 3408249) (lf 1035940071326974004) (lf 84667764260876)))) (node (node (node (node (lf 46732801187861) (lf 101160438923276) (lf 46732801187861) (lf 46732801187861)) (lf 1558297154224209946) (lf 85768349646872) (lf 126450683084852)) (node (node (lf 1417261) (lf 111055641018400) (lf 1417261) (lf 1417261)) (lf 1071986469458690250) (lf 1035945568885194776) (lf 963872580610621498)) (node (lf 172627285393434) (lf 1941725) (lf 9150539909450900865052) (lf 954875276826345544)) (node (lf 53331750395977) (lf 3375445) (lf 1026915279752134700) (lf 1117010363385905238))) (node (node (node (lf 120409073885339) (lf 111055640756244) (lf 120409073885339) (lf 120409073885339)) (lf 1826911) (lf 112155286732824) (lf 8043645207327418089526)) (node (node (lf 3288719405) (lf 111055640854564) (lf 3288719405) (lf 3288719405)) (lf 13503516619794991923246) (lf 7822194192156302082076) (lf 1026922976333529146)) (node (lf 5033746499) (lf 3244303) (lf 94562832252972) (lf 1026938369496236104)) (node (lf 1531272257522401300) (lf 3342687) (lf 1116992771199516724) (lf 1117021358502264928))) (node (node (node (lf 1802397) (lf 765694403246637078) (lf 1802397) (lf 1802397)) (lf 15772475619) (lf 864793387331960856) (lf 8412634131997808754742)) (node (node (lf 12416639155) (lf 118753162035236) (lf 12416639155) (lf 12416639155)) (lf 2007267) (lf 819740898920677404) (lf 7822338327135587500096)) (node (lf 48933703852103) (lf 3309873) (lf 9150422824656682041388) (lf 1117019159478976584)) (node (lf 9076770979996205891734) (lf 3539307) (lf 1116998268757737524) (lf 4563566604))) (node (node (node (lf 1884327) (lf 828746997589901338) (lf 1884327) (lf 1884327)) (lf 15503777959) (lf 112155286896664) (lf 1053942375477149750)) (node (node (lf 4362543157) (lf 8191327237512327004198) (lf 4362543157) (lf 4362543157)) (lf 7986798647) (lf 8633941003393546321948) (lf 9150548936441364922432)) (node (lf 42336231399437) (lf 3408193) (lf 1053936877918814252) (lf 9150548947436481200212)) (node (lf 66526426865737) (lf 3506553) (lf 116554675683380) (lf 4563664908))))))
set_option maxRecDepth 524288 in
private def p16393 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc9c2274a2785e20c8250ec1fb03fa113a001c0031439063e119818e8987064c2614983846a260a512c0790155274600e89d0932b022c4cd83c506a5077618681b5048e077243cc247132920160a389ac8ff31fe44028878940717ac39a801f0a1926063ca81470ef1130e09e817b02d50e1613c815287070e0c25b807709850e0e039807509a905260b08181032a04ec4c08a03070a0cbc1c1839b029207f40d0498182c206040f581f1029226040d04a2383d607c40fb878c944306b40dc4a1f844e010a3fcc05100961fe250ec007016e0d12009c0a70025286e1d4836b01ad28664ed826a856b0bc415a8920930f0b9c17181de90eb250c06b4801846e261a3fac7f510ea013c40047f580a2012c3fa49df85e2277a033c16d053d005e0338016942f01dc1c34a1580f209aa509c25704c5284600e81be941f0f940674a0d80ee263e4c7899a9417031c03b825713360bfc1a14a09846a0c82503c01d129a0da41d389d0940b27144a64a03827605740a6483d87ba0a421dbc3dd076d146e1eb836088030dac2008314892b20f424a8421003a146a24ac019003e125241ec44909aa006c30041cb907a21040e58822926b032c01e893494030b1c4ffc30b064927f618882ec81a705140df83a507520f241b5826905ae034a4fdc14513f3096413142d185a20b4c4e449f7836a054c0f049f58286098a4f9c2d50375063e0b6818e93e30e541e5499384b2264c14849ef84b20f0c1eb829093db09644f5c265131f263c1e649e9846e0bcc20249e780ea09aa4f2c30305960c924f1c3ef13c30e9c0dc49df855e0c824eec26513b70f241b349d9818e006406849d7818e03421ffc3a707fe0c524eac25901220a4a4e9c1690435270e11889c287db0c041f649d1835607ac0dd48b380e602440b488b2939f096404889cd82d20a5a4e5c1ad03fa00744e4c1bb138f03444e2c36b0751270e0d9822c93830f741bb49bf8792098a4dec075133526ee12c8264937306d4123822e936f06d411649b587a6036a4d9c30706311fde028804b0fed26c616282cc900b013c402402386be047200bc017004526be0938040930706d44c149ad84b209a24d5c17d02f61f7a4d4c1130631269e10c816a934b049412380468047000401149a3857202c24d0c1d502ad267e0938094933b08ec02f499b84ae09924ccc1ab03ca06ea4cbc257068d26560da822a9327098c4c8c3c107b5263e1b580ce931b08c40d981c093170e841e2826305aa06e24c4c1b10385261e0d881c0930b24fc4a64983807e08aa4c0c383073125fe0d9822892fb0324090497b84b20a5a4bcc2b3064108860d6822092ef08cc1164391872209ca4bac337070925ce12f829e92e306d4114496f8302004a4b6c23712d70bcc190496984720c824b3c3a3076a086a4b2c197071d258e153832085470a9c16282a292c30ac4490440984a20682203c13b029910161588320854b0a9c1524403819204721fdc18100210fc6177832087d3072412443e7846e0c821f2c3e106c10cee1c7833a87c70c3419243d386da0d82009c0070025053e002814e829b00140a6416b801a05aa008c00700210e8e1fd83a2878f0fec1e943ad87f60eb21e0c3fb078d0e3e20184068703100c1c7437b87020dea1b5c38106d50d761c0835c86af0e041ab43b987820ee21d7c3c1075d0e9e1e083a6872b0f041ca438d87820e321eec3e707b90f561f383d487270f9c1c943c987ce0f221f0c40907d10f5e20483d6879f10241e7437d86fa0f921dfc37d077d0e761be839c877b0ef41f143bb87c20eea1c1c40507050b6e1f882da87df0fbc16d43e987d20b6a4afc12d01392526183894884db0bc413641c785e6071a0e1c2f30385070617981c0838b0bcc0e2431985de0c624aec2ab06410d6e1b3834187ce0d6a19dc397034901c6006895d04a201c419d4015868200524aec1930029256e13d807e87230fac1e8432d880a0e42011c015065a008a1a2c34500292566143811a924709344914407867600521f5c40707d60b6a4abc24d12ad075e0eb8026928b25141c3433d867a00524abc197124700540d3892306752556189811692a706bc120821c86a3101c1a84951873a0df419c494f86ce0d561f383548767101c1d943f987f60fe21d0c4070741253606480d087e7032408f43878192033a1b9c03d06c70324067893f023d0d7e204837286a30d8c0674337880a0cda1a3c26506870b6c4a683c2867f0cfc00a432f87e60e1a196c34707e60cfa061c0150686030c197835e80e30cb41a88070929b10241f443d9880e0f624a5c0e3004924fe49f837292930bcc1068318928f00f4029494587ee250e203836283a30bf40a581d092830c24177811106310db6204836c927f10241b0493d835a06ea1f6c02101b50ec6063807b01b10e8e1f682da86970d3c1fd83a286630cc41a5433386660ec410d493b873e24e620483b0926f0b741904935843a24ce16d83b507f60fb21d5c409075524c6068892f869e0d961fd8364925b0b2c190492b860207c401081d29253079c13ec1ab037109de0a9827704fa0bb2493c2b90641249617783030631248e2018396924308ec19043c5880e0f1248fc1690441247612081af043524660f6819f1231246e48d864f040a19ba48dc1ef03e6194a079c07b01e6022248cc14b02c5) (ReplayFast.packedGroup 6 0x87c16a8ac7847e0a4415d8a8e93a300744e842eb85d624c21ffc3ff157f08d44ef4775828224a2262c2bb06490ffe54f8131056a2b1c1ff8327098a04b455744c5864e2ae42628775159a06b41958327157e05a456b812d0db92afe06387610b5605040dc83a906d601cc06780ef09691dd60d686870cb62b2c56c44c5864e04b453243ff958e0ad40988ab907fe1a043ba8755157e1eb43df80c7028213145668a20953b06140528296898b1dd40b4839f1272086c11f8a01098a1ef21ffc3ff0e8a19d42cc81ff018e0bec078831507ee250c55b43ff86522b7456f82fb01e22a7419483ff028204b436a43ff87fe288256fc12d0c812b7609686e4958f2ae4563812d0de92b1e0988ab90f1a199439980c705f603c456383f7062a082c2494ac792862b1c0674adb835a05a40fc8ad78282067c56b4ad98282067c0b48ad78372060c56ac39307492b4e0d6821c9307091c4c14acd959a28b2568c1fb153b07fc101848481ef2b4407b8a9c95a304342d64acf8bae03dc2dc466785f60bdc3334acd83fa08043aa4acb8d0207e432d4ac9818e0bec06c4ac780e6163255fc7ad035a1e3250eca1d0be2188c0fc8606943b2afc50e82050bc52afe2f481ff0bfd2ace33281ff0ca528b6256848b03f21262511cab3157d07ce0f98a2d09061264511877e83e707cc5648ac683e71dec3c681f30e652b260f481ff0e792b06084810382062b02563c75503ce1e7a0fbc1f7087a07c42f241f7840e07b422141ef83de111c0fb860a83df08240f78442890708240f7820509052b1656281f704161cf2562c48503e61272229c10501da114a561c64701de11ea081c10301d6040422e4ac181da1922084c0f10212040c2294abf8d0203ac3884abd85f20bec3374abb81e2042422d4ab98472277a55bc073019d2ad60d8820d03812ace07881030c810eb61d683b495630c9c3104aad85620fc2058caad016205d254bca970e212abe3d6832b0e1124c604b8128816327a405843e785620f9a02ac0c7003203bc4988054955b02c4555c1b304620712553c9dd01ad25ae118896a954b0acc1664aa380f21e4e3c989ba95430cac2ee4a0f818e283a4f0c14513f627841e547178f720cac38b40b1816205da546c23b032129fe19383290e1529ae1a189ac9487051c0a2872a944f00740dd49c7835a26460fc8145037124de0a3883d94fe0e940dc44ff80ee13fa3c9c9db15091e3e01f805c8cd30ca41938568816302c415881708c03023c4bd458f938e06fa29bc0850fad13fe00f8a6f135913b653583ca89ab051c4fc42e1828e098a058c1710466289c0b8823309aa04b41708937057602c40b384ed0de21bcc27f856489db05c426a82e10262280405884ed0b1e1e3c3c98a8d0cd114d61b383c9137913b6119893705760fc40b384ed09fe0ca43c844ff84b201e44c844ed8652164226ac2e102e208cc49b82bb140202c40b385430c0a180c12d829107b60f0426a8a270c01135650089bd0c050b860b88233144e0b82262c25b14850b860b8823305c204b40988a01016220f426a84d9098a14cc27f8537151a13b226ac233126e0aec170812d02ce135429a825905220f6c1e08aa513f612f229ac2e109f60ca41f8853489ab28040b384d5096e2a8426b483d82e204b40588167154620f45534aa986ce0f244cd4aa784660fc451e4a7785fe031c1f28a44907b08cc49b82bb02620fc441e4a75818e290e17f83e0907b007c5008a77107a096414883db06ca0f04521857114ea1922521c01f14862a942a7483d8e2e1c4c321825b107a290a53bc01f14020ca453b825905220f6c1b283c1148a156c552c079137529de3e08a770d06096c41e89d6926f24dc1924aa384660fc454f4aa184b20a441ed83c113792a7e0968a56953b03f421d4a9b818e033a54cc1ff03f6142a54bc6811506169254ac01d083128ae51580d49527041421449d1938e27424c8c99105212a460368069088d2a3e1818324951b01e412b8a8b93ba2a12544c07914f7031c53d8367150f03b40674a85818e03ac0674a7b84b229ea541c0c701d601e40674a81830a27c4134483d907a0d9a53fc3c913f129f606380f1019d29ee1e4826494f30a1c3ab4a778d0603ac38b4a7580f2031c06a40b1816205c2533ca6709f30c9c19484f894e703641e989d694e3276c06a4a6f87960f341b583a701aa29b616c81bc94d70e9c0df4a69864e17fa52cc12d147b29641938a3c94cf14c4195850094cb1bb4195877494c701dc4cd4a41803e29024f9c3a713e529860cf81829467051c13e42e1807e0b82058ca330161297e18682ec94bb01b403484a8946f28dc27d4a33946605da52dc6f5147d296638e832b0f7d295e52b83270652175a52bc6230656177a52ac3a70795294e185828094a307ec0ff8752949f0fdc4a183a101a228ae16c81ba943703fc50d81ba927707f45154221835a088449d81b8949b007c00e841694970d941da493f92fa24fc1c34a4987460f6c14b4a47828a24a2519ca3304660b8611582e10641291607589d6948703c44eb4a4186d6275a51fc78d06521bba51ec3290e1d28ee11983f0932326441324a3983f207ec3ad4a3780d611da51aca1b037d1bd619583270de928ce093809c946307e40f286d0945f01bc2094a2d83f207ec0f28742945707e40f284829453)) (q (ReplayFast.packedGroup 6 0x71606d81030c461694096803e82cb0c9c31640cd80f229c44d6403f807e031403c80cd01b62b044f6403f825a036c51e8221007e1b8c0b2823901b609642b183290ad201e40e283290e0204c437b81af0c75158e110803f0dc6059411c80db0ac607160d881c48ac71eb412c879f026206bc2b146e381b62a7a0b2c32702c9087616c821c82cb08840b281b10b2708e40e244c5847e13120b2c12d0262036c2c98a3d0dc6088417980db04b20cac4b086ff0c92299406381648dc7036c52b4593825a164a370c02110a5164e06d8aaf007f00fc4984221825a08841ff8a7f0442160e09683ff01b61c5a110c12d0b06040c30081030b26160c110898301b628f41948a5704b21c0403c81ad026218ee3208a2305f6283a300c3290ad1164e096810301b628fa2c1c10301b61efc2d2812d02621c443408aa30c45040e19380db025a159406d832b026204b42ef871d0c9201e406389bb02060f321c0c93915a50cd61c083348acb0cac2b84221825a036c1108a3d147e295c12c8131144615941948abd0ad21bdc32080790356283a2b2c79f0356158e3408b0b152d088606d8221147a0c9c1958a5704b21bfc2b881ab00f204c432480c706020b6c081c36b0206033a1d9c30113c5088606d86f482cb05a443640db825a036c580816504420ffc57c876f0f6e036c4c187a902d21d3c0b9859f0f0e050430e807311a90bae00e82011391036e0b2822107fe2be43b781310cf61e6c17582390c3a158c3d481af018e0ffc38580eb06021edc254802101b60dbc1d98b13123d158e17582390f1d0bae0b2822107fe1e6c38581310cf61e1c30e80eb018e2744254422187fe05941958af905d6260c580822085d70ffc0b281310656190c2ec80c715f21b9c38a86f905d61c0c0b4886d04b60a1c38942eb8c760ffc19581650bb204c432186f105d61c0c4c5847687772b540c342218e06180437841658442260c57c8165026205cc58085651602160c1dd85470b32163403b859287772c042c185630dc201e437186f3079a0dac2c983ba8de7201458446e38eca19d2370cb010b06184c2ff80750b27051c0b488d48b07160c54187630be601e41b38647079226b22b1c2590ad21b942eb86ef0c821c0403c8147018e20142ee83cb03c60e9c510422195f2059409882210b461c3c3b986210cfe1d4c03c81430ac5088657c813102ca096437086f30442151c2cc85930aae15ec0638301035e050c1f083c313f108860b28af90262096437086f3044208e437186750b72194c03c8143135a0f0c5898ad68dc7059457c813104b21b8437986e302e61bf23b2c613162201e4542870793b626b237ec0750dfa05a403a80c1117d1bf63c986128de7160c54187650cba1da458685f28dc709642b486e50bae1bdc32086d50dc601e418081af018e050c53546e1844218ee57c863a84432be40b28131044215962d1870f0f161dcc310867f028e01e42b1ca8506ce0f2450a422185d6059457c813102e6096437087810de608842a385930aae01dc2b242218c8e096411089f907860f2c1eb83950ac605a454e88d48ac71e640f387448443191c12c8563044205a406288d500f22c1a379c65d0be601dc3c94647828e191a370c5690bae1bdc377864100f215922b1c7990ed206ac0a385628c8f051439245dd86060c6407489ea8acb031c12c81ab06022c3a079c3cd06ae03ca2b1c075037229544d64165865605942b2813116021bcc37181730052158c2b7864708f6177437e8ac300f2031c0108301136a033a2b1c32b04b2158c0b487070dc121b618081af12651c1e089845300ee2322370c43b0b5a174c2e68021033e21b22b1c6390dc2173c18081af018e0f942b146e38dc618fc2b387070baa1b4c03c8259018e050c13483cd06d6033c07784728de705942b2863b847200fc0d9822c8acb059411c8aac86670ccc1e1416585d6159457c832b02ca0cac12c8af50de606b431d46f395de1b8a175caf905d518ee1958af1126e1b322b2c32b0de61594098863b15121742584c9ad02861cca541c5f30dca2a0c32e43bb961217fa00ac01507760912589c03b00b52c463b481430e892c3e1f083c313751e063c085ff0ef619945848b0d835e2c2e18080c707c92c262c686ef15061992583c6130b72182c2ff85e9035e0c040f3814513c52c1600e80d0835306a40e24b0395e6279a1c6c38d079524ce499891c95df2bbc3694b0184722ad2229c0ff08a52bfe12c829295fb01e405589bb15f70d741e64af985de258257bc07913d92bd60fc8a4383fa11aa4a9c94306910eb603d827283a7008418081af0482254c1d681d29317031c07789ca8ac711b42b1863901de1bae03c8a9a8c031b9c36b8adb0e29059652186010db61bac0cf898b07160592577c19f028611cc577820704d22bce1e5838d02c918060fc81fd091108860b48147144208841d2803b07ba18040944af183f22782175c03f046a0bac116c17104592bbe03a856695af24e41eb8ad695db051c5108aeb94aa09aa1ffc28907fd2ba619486e495cf031c00e81410b1d2b9600e858e95b30bf40d589e28e5f2b6439781f10901127624e873d03d61212571c2070e752b8610085e895bf0aec11f8a8e95bb059c0c4449d83ce080424e4ad983da081c2474a87818e01cc54342eb807e0baa56bc169123e) (ReplayFast.packedGroup 6 0xd1606583ea867f01e41e28943153a099219ec1e514650cee00c801d09ed0b6e12b82fd05b50cbe064863a84f709ec04142bf897e2154053885e8537028c40942938bd617840a385e284ff029c05188a683d307a413f801b003e112a13fc4970032180a0c8c191046605dc0c5419d833a269a13cc29313820472128c2b312d500d600c80ef006a254c4eb41db80ee2a9a0ebc8051446188a033c2ab00cd02f603b80bd01ad05b60b682a2815b02b41324193846e2ab20a7c6150a8a26f430b413b828e27f205ec9db04cd02de03b89ec810f0ae4059407180e2145c00c85fc80e3006c00e84d080c7018c05180a511760604460406380c6029c48181811209018e457818111690036064807910e60244512804f01a9002e01d897c801309e40ab400180021fac3ed87d5010a076a000c7db00021f843f2800d04a100063f282bb0fb602dc3e980870f9e018c000800b00121f643e8815300e227fa000c7db010e1f3c00087e9017a064c3f340018fca066404387cf00021f6c05b87d300c60d141df824d067605e409d87e302a2075c0b7413b93561f92043c7db12961f7404387d4801b1f4c00687e3032a04ec3ed87df07120cbc05c815b00fe0ef41cd81a304de0afa09dc1950fbe056c09d807f04de053a12ec25d04d9094638b87d6817b02f401887d284570a6c0bb8171046608aa122c06512ad076e4ad87d683af072410b8244832714dc3ea40bd82a602f413f87d6817b05440ed87cf03b207240a987c7032609e413b87eb017a005c4d287d083271f940cc83850fd505360ad840680e3049c03887e3044e011a038c07103aa1f9a038c001006201c402489ae801b1fb40028193001a1f6c05b814d07360cfc03280630fd21f3c12881d70fcd05360c98005001a02dc0a687e900ca248a0a6c32f029a072419e8063004e1f3a19ec0b7000a00340c9833d065a0e3c1cb832f07d2064c3f389ab08110fa63ea85370fc21f7c0ad84c3029a085c1f44537934209fc29b40b7816e02e43eb895b0fd51fb60ad87de8e2f02143ea42bf857e05e414681708dfb26141f942038dfa080c568820b040a124a2e3c3270b8d159653f87168a8715942d2451d84ae09d225fc4bf014a02843f844bf8fda028c42b442d885a147425f801d096d147600c801b0a8510b62168411003e109a128c19504a2057c0d344d792a2068a0f4c4230a3a007426b41bb835607a40dd47f98ff220a2566c2b912412b2e0348019105d0d6e3c9835b01511fd64a783868b771fd42dd4ac5836a08ba561c2b307e10f8e12383e28def0c9c37b4ac1864e190222bc43708ae007c20a4abb864e111a559c3270b712a8e30e80750a8d2a7e03b80730b3d2a7616b80ce86a30d441b742638686098a53dc733003e142a53ac25714e908a6058822893a7113c03c84b08a3f147c00e84da92e70cac3de4969896600743154873819220e60488120875b0bfc1d647b9929e1ee2139c0c705fe01ec0768ab704e60f3c1b0481984be206241ac2f312d120ce03b8a7a83ab07540a845c7865211d206cc07b019603622b6c56d0e32024434a45498a92171c0488628866706b412c814704c605a4199482d835e274a0c7c25f031d1ffe161897280b70c7402d47f3846e071a028c051009e012c3ff40518fe6014443945bb8b761f82414c7e7105a013441c4827904e013441945bb906a0134414455980e601d4313453b8a7616ec03985588a7701dc03a853a952f003c21a4a898196047a297c52f084601bc27e4a8389d201ec297440982be102251fc2a9147d29c615980ae94d7007c4eb4a59846a0fc2528c2ab07e1066e123871c829b066c09f814c947f0974150438b87420e2a516c94d141f27144cc49fd80ee040a14ec29d02e127ae4bc803e93a303241f049c980d221421ecc3d915fe023c057418f854e20620c6c2ab031d062e0c6831f0315005e0048016936b10044a649138296244a4a3c01f12990d2e0d6801b03760d2c4a3490794a21ce4102878a900b288c5674765900a1d92480c2af016521b62ff8a210c25160e2c1810d821a21b2054c0910151230e0488793116f146c149481985860a82409c901115a029c4094815902a241c40c80a51185205645b80a1014e205245bc80d014622da49fc1b513f924ee048811c926703e408285be9263024449f48d5957623523cdc79b0d4607fc359479b83f61e6a48fc07b0f11235608784468f031e042a6480595660814402486d820e043c21d48058c9a194c0fd865a8907120c56247b980e602223cdc2050d391e4e03983868f03172c048862c8e3b06d438e47738de61bf2101c203090208243994203840607ec24246fd959a28b4571878c82131bf40844769837228840d587988ecb2b2c335472f92761cba2c1c58301fe041423e471d846a08a2383c0c9018e18ca37ec0ff020e1c42084c623021a175a07bc10901ed1bd61788a088de71bcc0ff820308551bce2ba820b08591b8e06380790c77286406741df804a077a300c6d10c6e008423545838bbe042c22743ff915a234414788c88523096414840db828e036a069c01d01a506964a881a4815b2bec0564221835624da06dc1450e5900fe01f83ff0442036c3dc812d14fd158e16c8ab684430c9c2c1803f81b600fc52c41c58862082c2bd41038e0e033a01fc1c5020604b4371803f0c01))) (q (q (ReplayFast.packedGroup 6 0x7f445183890c5a13c419585e902021212278c4cf09e2142a316c6d509ea0d2c235454b8656142a1c8c25701960bfc03d893515be0e420fec3db05de086c56688a3098a07f41c4c62d0da507f631d838900f20a1c0fe42db81921d4416d873c83fb03243bd832b08d607f42a5477b8ea2121412b87d685b71dec1b582da91471a24391c32b0d4514d629a877a8a9706b400e854b144d0f6e10d82b107b60b3227bc3270ca51186193850a87b70b1c14543a382ce13da147c2b11361087611d8a5082030404034821c815302a44dd421b84360f6c230828f0e561c8c34d871f0e4e0e8c097864a874706b448c88bb07460bfc451428f87b6118414787350e7204bc32688f79066178a147c21b07b611840b98929025e241448e874b04b2051c32882870e9201ec50983c301020f3c47b83ad051e0274472491d828e0ccc48e812f0cb124760d68263123924a63a386a50eb206b40b48a79074604bc32a43a384b60e8a230c2c505462a9404a43db87b61182491c9bd00ea0304054c0a90799248650385e092330a1c39444618d9a0cac39243db88c21cca1d1c0cb05fe0e8c4b383db158d1cce367832b0e65118610d84c508c2241448c86d30e96051c4fc83cd06d61dec2f34919828e0ccc36d8919123b0a1c3ae49198912042c50983cb079a0e9c1b587ed02c9241635083330d5111860a388c10546023c2308919078624141af84030bcd24660a38a1304d601dc2f64905811e0f0c1e5835f074e100c3978a2088c31a8435381ad14260f2c1d381bd0b86007423044c58dae0cac3a742a382de0a8a10dc21b0989228e12c83a306ea228c147811c917703242f048a387460f6c57f808f012229c42b944c58e5a0c9c392421b915e1b7410d828b118213144514757864e1d12262c4c507f30fe439d44c58eae0c2c26283270ea51d5e3b08259035a051c4fc84c507860bd418783e10196196a1fcc3270e65098e12b80cb05fe098a10dc7470e6a1d6c0d689030eb205a448c8757140204bc45d823f0caa086c1da83f905f6241248cc1ad0eb6096c17b812f117619541a283f7120b0c5407e848692070a2c460c16f09ed1b7646086dd064e1b52460c32b06521d5245dca390e9d22be42b86aa8667051c0b4833315be264a262c169028e0ccc2628992914f03a450385ea91471d14193874c90f31d6c42fc3270e9d215e19386a28faf00741f442a185d20c8c15040db8e76036c3ad44bd8ac210ac3eb806909791f4e119895c8f9f1f4c3e74855824e0112414c1cf02992016064898e90072214467824d11951fbe4b1803e84fb07ac13e47ed803a29b406847eb918e22a413888d08fd3097c1648a52801b0f0c1e6835f06ba0dac00647e78366010a3f2c16712391f8e06580c90b711f8611c81c687a70f4c06e404f953e2a8a025c04b009e013441b404b8002012c40140a986ba02a23efc059007e011a050c0a1100d1f76203801f0a950b060cc80b905811f6e016802f114505360a6897512dd0496092804084cf095c03b82668fb3251418a45178162145a3ebc5770856154429f803509791f5602c805f046a011a3e9c1c909061d540f8848a8fa3253c04640ad818201d405647cf890612843a182070f3d0e2e03b8aa90ef5058e0f389290716058a3e3c25713e90a060a882808ef703fc50b44f1883213c40648101139517f612b85fc8c4b01ac0828624870301dc2ee424b807a08744a3824b07020d821a5c06b03fa0d2a397c77b0e5e2b842ff477b887a111c0fc84408e5f081c0fe85e28e2f0cac21d463b8bd20cac2e6462d86561d12314c32b0f51189600c894d0c43254c30cc2070071183e089894889230ca434843eb89ea0064235434f84b60eb21a6c153130d087601e8947125e0faa038c0710922007c222405380a60d3c1a68365127208740684605940a24f228fc6050a3e006c00c86068c0b1264212801f089d180e06480b68bfb01dc1f445378a6e176408284768bf301bc03484f28bdf010443c45c986561c4a2dec41909ea01bc28543bd837e27141de454b938a035229bc10b01fe11221d7c2c507c50aa615483ae834706640d1414d832a053228bc23112fd13de15387fe89b303c456444bf844e092224ec247046205c44bf438d871a2462226c23513d510261598834875f2b3401f436f8602052c12b807b04e9059631081651541036617f80d882cb05943128ab1051218b20b2c3af0c42059409682870c52095c31085ef06de0f142fc436f8b92064c302844d0c420dbc26c806b05620d2c51d8618878b067c25f436f8c420dbc11f83c50c1e090430c8409064e279431644098c4229640b243c58c420f140b2436f956218b41b7860f078b0ebc1b8854b081217bc31083c51606067c57c85f8878b05145808604875f12742f7436f89ee0dbc1b8c2b301650dbe1b7812f0b7a03e4226436f807e172409785bd0196113457c85f9025e16f431083ed06de0dc41e283af12560b540d58605157218944fa85ee89ef059431044bf93ea050c579449d8c42081c226449784ae0eb2249c147146626fc1d2440985121892203c01f037d0fae00f805287d309944ed83bc877f1cbc24e8733092607d43bd42bf857e12fc3f74035804200d21dec0c901a90e6e03b8aa901ad039e03f80e687131584195857a8557095c17042a98556248212ec2a904b9) (ReplayFast.packedGroup 6 0x8e44b183270af61d4c39285e9139e146c375422190ae217c27b80cb075a03f419382210bd10eb602d82b312da085c481439b864e12121c8c2c715490e26193873c81fb03f4078843c868f0244524434389120fb43a042f988120bcc11c87ee85bf0254151403580d607c401a41d3807a074a16dc01907d10ae61e183d715fd03d607f85af01ea10f214cc64f04821942149c4850e7a194c03486e084fb01cc03a85ea84c71c9c32585e110661caa117c487087a1154419848882f708bc131817d02f6206a131c90f03022072117c81f122a05fc4884229820a03e42d74227827204bc08b4221816e1d4a031c0630be1086e03b85cc80c701e42c0405b80b604b403141bb81b62a52031c0630e6502b600780ac80c7016c03186d70daa1b741778a430b9a06ec36682a9050e13d436c801f00ee266c1e583cd074e0dac51541bb828e06ec27a8407074a0f2403b826905ae1f720ddc2ef055206ec10d8a5883771b340a386d30666288436d83a501260f244f3856080c7016c36e82ef00c6078c492828701d206ec154832b0e9e1d4428585e9003e0e6a0fec07501e726f406080f283771b7403181e3124a03a4143832b0e9e191c0fe83cb079a0e9c1b585e90fda1212031c6dd05de016c03182a906561d3c2f4828714f61d44113822104ae17a453d8745035a29dc0dd42278e7a06ac03b8a1a8443091c11983af036a08a2031c6dd00b60cac3a785e90e4a191c11080631306142c53d8131080e194c1d4836b1489018e392874f00c61d14049804f15d9088639e8a3300ee0ea41b58a850375086e153844c83fb191c509875080c7018c392409381260a8a0ddc1310ca504061e883ac81b7007c00d843c80c71d4c199874480b7016c08080db0376018c39a821b0bc60a1c39b825700ee032410885dc837706d412383af008217bc117823302e1018e02d810104fa07f4119822705be09f408081fd0466086c06d8063044e0a1c02d81ab0532079416d8263037507f613e80db00c6016c10d8293050e0ae40fe800d05b60884327874110661792110c2f90a1e17b432b801f04410be617e825703560be40648077068d0be612b853f0b5e26f40658342801b142c3a987510af617a400689bc8573036c02d8287052609f415c82df8a0e1d04390814709fe179215cc1ab0526036c031827d04360a640f282db05721d74394865704b2051c06583b285b708444a042b984c609f214cc7530e4a0a644a081e3126d0a4e06d82ef12c506ee2f6850f03761ca2131c1ab0436095c17e82630192282c4f181470c95098e10d829304c616ba14cc73d0c8e194c3a881ab04c509f614c80da844303b451640638e66016c08082210466018c0da8247075e11fa031c4c50436036c031827d0202086c06d84c5044208cc11382b900c5089e18f89b08443016c08085ef098a086c08080db044e018c110828705620bbc19586db0db209641ed8561012226f41e183d715ba0a5a110c21b01b61314113822100c50ae60f281ab06560ae43664063850e018a113c4c50436016c06d828f050e018c113827d86561b42113c1e506561b3427a85cd0377051c00f80770779018e0dd86d480b7040406d821b046a2b0c11385750e6a2be402d871f0e72024404c85e300c62bf2113c0db020208d4561821b15f2016c11382db04fa0b7c10883bf124a0be41c480990e82051c048890885f307944928389028e228412a891685bf2be413e85730afe15dc0d581e5126d09f657c857b0c8e1d4c39e8075135a12141e583a704f90b6e08080db15f2089c14cc3910435089e123829884430cac36686d10db628c411041bb8e7a17a40d582da81b70fe408080db0466089c2f780db044e0a3c36e821b10f206ec3a187550ec2144c2f881ab04b2032400f8999073e0f84180812f0cb506ee193873d0ea617a40d582f904b2032453d83ef074e06ea113c99d01b505b604a816c81b70fe408082df01b6089c0da824708ff01040b8822e844f036c11386dc81b70b7c08083af03e6083c43c83f109e20c9c39680db0b0211fc28944f18e4a191c285857b08ff003c41043f1858a2a92140c25f05010b7e36e810105be0c341238a01025e00944fb42df82021b7402d8227843607cc43c812f044e1d0c3b083f10cb606ac12c83a701960c041f74227864e191c39e87530ca62af40d582590196278a02dc235058a0a9c4b182dd05be0c9414f822700b50fc63968743067a1d521edc233124d0a6654782350532066a1c4c721071211fa14cc3f1053205c21c8c73f0422121c4538924871303a449042b9926e1b6a10dc101115e086c125c2331559086e45788a302021a74352869b0b8601dc351814704d60f0c1e583cf074e0cf434f8247025e18bc5478a010576125c35341fd85720fc2080c21b0562040409781fd0e6a193416682c511ee1ce20fec1fd04360f6c080812f049613c20fec1fd0d39092e57c8287049614242f3874900ee007c12b83e884972be41c481ad0c5a0e442f6875101da007c125860487132be4329838909bd18b62678a0b0a1d13c657c87470bd6143450184f1020a121a278c60504961d3a1c4c34b08a907f61ed81010d4a1a8414381ad0d4e170c505812f0c5d04061ed821b02021cc434e87350d9e07f4282803d0bc601dc07f836283fb0a1c39b82ef159a178c29a85748203)) (q (ReplayFast.packedGroup 6 0xa0c1fc840d03de103c19385b909a601ec007808104ba05940b8849d0c2605a4408434f85060d3c1fe83270aae16841ea807b062a0fd420cc36d09b10ff61938546869f0a0c07b834f00e60c9c1ea87d9062a0fdc4a18a87025a18ca1eac2f705f619f21a7c283055e0c9c2dc861f05f60c541fe83d504ba05941a782bb0599103e29f82050a8d0f9612d83e4821f043c0838436881b17cc10285e087f317b4102861e87e3129c0b4848c85030b14185828085730ae44dd43d9864e1302164c2a713610ab604e89a284470c2c15682c90ffe088c190410184b20f6408043ef864e19920f2c66b03ca19ca1f6c32711a907960f2868087d71dfc3ca814b0e750ede1db87c280a30144413800087d325cc38d422384460c92034c06f00d10f6e11885ee877b0ebc16f406980d213021d9c3b3077a01bc29843bd88fa0ecc28043b98ec21cb40b4874c875b0eb421243b78d8e02442d343b380d601a438843ad895a01b423e439f80c611e21c8c78702821dba1c0c143028a1d8a1bcc3270b450d8e03d842286871f3c241834286b323ec47c815b11f9063e0c78a3f05150d1e4f789ba86870d0c10381ed09410d0e25681f50f3d0cee1e7839e85b7006c0a284ed13f50b560a28aeb148d0a661a9808c82c705040a581628527260c09941bd85aa06f2148c233017509f615b86f4845f096c117420987aa09d207bc5c7065203dc104820b0da9048603b8a9a81ef03dc0904269819e0b4c18a422d80d615a210ac21503bd03de07b822c84c7293419d846e845f052c13a422d862603ec52b82fb062a0fdc4a184f901de171a07bc329062608bc07b8ab905f60c541fb89430459094612d8344845f03dc17d831507ee250c117424380ee01d429e422f8626295c53f807714f908b61938a5b14ae08b423a41bb81b606ec267422d818e2c1210dca910435087e10f8a5d146e1c2a115c2b1059908a6173822a81df03bc4ec41db820e076a110c06512c9087e27d842100de14b210dca2f09a507de06588388363227444d87fd112e22644148852835f059c5624189864e13a2090c329158103f6065834681eb007c2c740f1864e187a06fc32b0cf502ee123897080c714bc034806d0955016e38e804115890156193804e80a708dc0c4400d81be04bc06f812d00b6018c0c9805b01ea003411881b303ee0104116400d83ee0dc403180f500b600344a48287156a03a4040809b046e08bc022826300a602ec1348121035e090c01e827d001e21f443d805500f6152205dc6a50afa1d1c28685eb001e00f402a405380b6018c143820d01761952006c1f706e203d403181b1050e03c40068053045e06bc10d80fc80a7014c26f421b906600d43a041f786e2088402d41d3854e25b20d4c09d14e103f62f285e7087a07dc0e940538b5e194422a8299003200f4114806b00a503d602d82f3047210244b1803f00b603d40d9859281eb016c204806315f20bcc11c8963156a03d407e8173081200ac10d81a9043e2a1c06380ed06c20db44198342843f18bc328864f0c96196414c89cf076e20b20d4c5af0bca179c21e81650bc201d40d4421b8aa210ac2bc853f0aee15fc2b98077035300840b4885881fb018c57c805b081208e455a82f312c603d4351857b0e8a1cf432987530e4a1f8c18081a881eb15f432a87470e9e1d642f5873f0e4e2a1c1208a4b1059037e06f813100c60c0c02d89a9041a018c181805b01fa0bcc06f823112f203d20d7c4df099e20cc28840fd80c6016c30780fd01be018c181805b01eb26a40f1802b05f206c425e81af022603d403a88850b7a01b414941b18caa121c286874f0bd600d439f40fd80c6016c307806301be016c143808305e625e411b809302e6102401580fd03621b4c36c86370db61804366807b02d221720d8c32b0ea21cf4329848500f600844e440fd81fa14220d7c637043e13d206fc05b00c6037c0d784c504360bcc118896281bf018c02d8133098a06bc1798251129208340d880de81c7095c2ee40df81be038c52f8277130d0946148821b850e094434485cd04361b6c23580c9020a27b2128c2510e450a461628249151d0946195857b0ea2248c3a942438a7e180c2bf41af80b6018c20484c5050e228c0d7824306561d4424282510bd109a62e1862f10661aa2128c07704ae0b6a121c5cd0db20fac2fe421f8da2173436a803508d503c6078862e835f152c27a41218bce180c3a540f18d3e1a842e186a7035e282a05dc62f0cae16bc12b80c90701018e36e812d01e2087c28980bb0b021aac3ad805b13d21cb42f88063024208843b041218192003c12c80910156030c1ac812107ae00ec01e82970e9a059c4e1422193d20a9c4b582de843f03c405d85810d561d6c02d82f3047227a44b1872d0ec217c403180910186100a0d4c09104b205a40d48a48818709641ba837707820d041ee8269144a05fc14b40bb81e21d543ad86dd00b60944204812f13d2196c355874d0a260e443af803d151201141bb837907ba0ee43a6872d013e1034207813504ae0fc43b0817302d20a4414b8883043e02ec15e8243018503f6281850f09be1444283841902d2008403d885c81e31b7409680f100b60c9c555874481e31b74097885710be088407e803d09ee0c9c2bd85e901e201e41b140fd88c2217c42b822109ee03f402d89e905e6) (ReplayFast.packedGroup 6 0x1a140638091023a030c4ef87c081b706ec26780db0bc506ee0dd85050032120219ac4ef003e19aa0bfc5fb00e6162209ec13d02fe067419a801086970d2c2a643d380ee0f4a206c3d30ab201dc2a643d38ab2169a1d0c0c700f60f4c54340eb80f603ac54380c10f7103464a183a101a10e26206873f05120e243a140d181a20b64513440f812222dc4a644078182101a206c2610019101e039835a86ab0d5412144018336114a121c2430bb201cc2b540638a5e018c035870c87fb00fc04c41d983b209da1fcc435012211a21f3c289001905261f3886510ce1fc40a4886287eb2384486808511fd0f9e01888930ff6223c0a4889086c70d8c20a4119851204621c8c9d30869058e1c8848c80a3067c0b1404b80a216ec0ad804b10ee012c3fb882a87b701443fc815d0b750f161778acc86131d7c3d387950eea1de20cdc19b06110e4608285fa833704bc0cd82890a6d0e360978a5687030f0c1af840280af24bc02b43798f2a007c29c434b8b22007c263419b83360c26097858285a317c4082848a85430a8408280ff08e50a862ea810b0889098e19585da83370a840cd82b3025e0e041bc812f01d20c24143819b05420c641ea82b30702098c12b82d103c60e3408583c50b9e0e440b2834b026217021c8c10b05b627841c881ad14b217521a5c2ef0fa62be42ea834b09990e36097819b05420f541598717070303a418482870632078c08280ff08d611bc23c814504ce0f2c1d381bf1442293452c847286f30e342e642d18ba2042c220426384c6042c22542a185de0984074800d129204bc1ea828705a20a841bc810b07fa098a1bcc3d504c2003422582d307ce10fa168c0e9050e2524130800d05de041407f83f48543110c08585d284c711e408285da80eb01dc03a854483370de4097830901d20f5418c81e3050e0fe410883db06560e040cd81050ba2176c0a2899b16060f2c0cf83a70b9e06fc158801b151a0e420cdc43b08de0b440a283cb14de0e9c1318a2108e6066c1d783e302ce0a8423d43f981d20a1c1ea826105de25241ed800d02ae0fe408580ff0182110c225814b11790fe6130800d07f204142e985db07fb0b4c1f385ce87f3098400683f588e211e416983e708d90f6e1ed83ef821603fc21343db952614f21ecc20703f211ba1eac3d5021603fc22343d58bae041423a43918722042c07f84128723105c08284cc871b042c21e43818b9a04142354379825e098412183558656013a1a8c07500ee109a1a0c03d0c350bee01e83f285ef080450842d382860e343e341e783ce2b62168c429137a11e215cc091018621ca156c14502861b7a0c4c3ed03110a0604788188313062407b41ef8996024425b4189825a07bc0868189051a0ab20f7c18903de0a04419834085032bdc193870683df06240868261064e151c2e2809104560aec02782b8831304b40c482d1055a04320c4c10d13d204b40c4828105a20984193878b03de0032168c28f02190a06086828f02c90626140818905f60c9c28c84c109e601e454c87d885430aec1a34281864e134a086c10d03fe03c453f410d821a0c4c0ff8582821b04340ff81e0821b082c098832903fe03c41898a5700ee0a04086832e85030c9c348425180fa0a02105c1ff01ed080e00f807914de2852090c0ed0241018e09a8062818701e4061412382460a82038c04900e107fe09781fe8047024401141ff92aa04e20f7c1ff05a107161b680d8821b050c00640fb87020e42078c28301e1039649f81b501c903c6086837101e22ae412e80f1007e03ec189820306260c9c1948a570cd21c34348807305ee1f62078c0f1021b03ec08640f181e203ec18985c704161b72078c0f101f607120f0c32715d1071618983270652171c52b84f90e1a006417b89b502621a420bac3db048e145a087c1ab13a1039607281e081f704bc078c0f1021e03ec078c25d01ee07bc12e81c505e203c41578a0902ea00fc04d83270b7219fc32e86750aae22cc31941c581e22ae40e2825d01ee07be4af8a70838b0bc4078825d055e282401f8283038a09440f786f3150e0d841af879b03f7024420141ef85f60c540f783f7064e16342d0859903f61572128c25d038a0de448381ee83f706b412841c581e22ae41898a1d01e20abc1788a0905f60c541fb83a1064e17fc2f985e9028221b2078c1c5021e03c20e2c0fb01e3071407883ef06e2071414180f105a607ec1898773150e01cc1b3832706aa247c04542d386e207ec14181c501e2199c18a83f712862a1c193858c83f7071453480f183f6071407883130ec907ee1b881fa85a3007c16841fb83f603c414182d305a2007c270814109bd0b461688a4f06290b4e1a883f7062a0b4c17b80f509d50d464a183a1080e06e42b184b883f72acc078c0f7038a0a0c0fd835101e20bec18a83f506da04b406c83270b890d461898a1c83f707ec1b881ef05f60c541fb894314d60f620fdc28303fe07ec285875114d601ec20c8360869f045c09c41c586e207121a0c3270aad07be17d8401150d07161f6834f064e07140f7807305060c9c1a0865d0ee2031c03d835109b10d061a781ef00e60c9c07b8341123613a4007825d0cfe05c424e867502d2202a1a0c07305062a1c1b3835506820f54541808a87ab0a0c00780ab011601ec12e87bb012204b436041ef869e)))) (q (q (q (ReplayFast.packedGroup 6 0x78453240e58622039201ec01f007a1bf2083c10705120b42088c11f01b207fc311410181b2085c31140d9823e036409680b881b3044408f82b3050e187c2f4812f0b720a2430e80c301f203640b2810105762a9206cc28f0be603640ea87c6823f295c08f82870c3d047e2f48a57046e295c08f8193049602d40a28613035a0b240b2872f1079047e164811f0b7209bc1ea8126823f295c14481650be6295c30e811f016a0ccc30985e9016a04441598a5901861cbc16d84d2823f187452b819b0be609bc2eb81110812086c2f48143025605d411881b30c1607040a5811e825705942f9861302e605a444f41118466188c144861d048a187c2a389bd079a0d5c027817905320934045807b0b720444095809505290a66119862305121874122861f0a8e26f41e68357009e05e42eb80c101190a5614d8806849b08cc31182890c3a091430f8547137a0f341ab804f011a05e60cd81790b71091611982870c4508de144861c84670c4c0ff8a56835f024412383e3057624ec1bb83dd052a01040d7421786260e320ebc19b03fe075a0dec0790045069e03987d1156d02e60de8289037a02e40d341a5816a051417b40b98d7e02e40d241a7850e1a8c35f85c5034e06940cd86910d82095c03b8463037e15741e284f30bf2006405e814510ea02d41a48237156a00e40fa86b6837f01dc060833f0531069e0df86c30d461afc35681430b8a085c119812f0d22066c03b826b079a0d5c1b580d708c6007404680b5018208e40d342338d461afc35682330b89085e35186bf0d5a171410b82338c6608860a180771432048210bc4f30d461afc35681430b8a066c03b826b079a0dac06b801908c506f60de81ff0d8507561b683c2837f07fc24841a58b8a082c3618287034a1b020dec69106521b0a0d3cac30ab90696319870701da2832073c11b01cd042e229810b01f216b206ac0d701aa066c063845c834706040bb40c38346030c22441a3888e0a2451441278226049a0d0ca550f8d047e0aa821b062e2262061c11f04c2030c21f812d03420dc40264187833e061c4f887c68343068c22481a5034211020d2c449087a050c13583c3079e0db40d18439025e10dc0d2836f0886252407480d8834306840d2c2870895068e0ff844e8343095c17083c3034204b421c41a1825e0f3c12b843705fe032c1f081ab035a110c22283e30576125a0cec3f10969065e19a85be827f096c461413d827e04f20cac48d152e10920c0c23313be0602026c3510099060611982b1010e2ab4190812d0262160c08a87cd081a0ca4121417981f2111a0b5c51f000104fe0cd83ed1265006e00d80190b6504f60cd83ed089e03b422e40c38592059409e843d0512112455682370466110422280c3088d04f655d844e824f01ec0418004823f10ec1958446819b0a2424a40b58bfe019602a80b50f0d01560328055019a1bbc143878902620e2c35940cd80aa019405cc1110271019633285ff01da031c0328789016a28343c340b585120152032c28700ab1e34105812f14b5008e064838700460d82026c43300e61122023c5830e221efc2d286c3080e188a00ac0550819004e31180ed0d01001e0ca818102b6001a008c04d0279001e26b8010800b001440788e911de060447380cd064623d40d18399066e004a002c00511de23cc126888c800b23cc00a88eb101e2234003800511de065c066804704420192023c0b911de065c47380b511c6047c1cc832d066e05e4476813f02fa06740b58881042e049c02340b991ea239c003800511de033405c82451119005640788f311de065c00a8339073a047a00ac8f3002a068447688e7017202d447a88e302f30a740bc8012834323bc0cb81a107320cb419b88e711de02d4471880f11d2130c1fd82170432012442a88808343033447781a102fa203a00ac015101d047e06681a711dd01961cb81a1030223a200ac88d002a07240a8401591e6019400388ef032e03340d2838f002a0e5c10b81a102f205f408f41a58816033647780cd11e20584474411f82de23b2066c0cd070a23d4474811f11e623bc0cc88e7101e22340c08013049a069208fc1d5019b23bc475815b11d1004e00988a880c7018c1cf40c3835a2bc202bc3e900ae04b436440578186015c1458539056e04bc342862b023e1e544b587b1007a03341f9411f825e1a140618057051618ac07682b705e20c8429c80cb003e29ac1b3836107260d7c0de87b104661ef43bc8a2d023e1e9c01d8247158a1d7c0b3814114c106f60618539025e1a140768a6b06c20d7c17d40c38c56015c14582b7025e1a1441a827d0f2a1ef43d8898b0965015e0de805713d21de202bc62b025e1a1406185390b521ef400784b3003203bc0358056837b18ac06183790f2a06f40df87c50f7a16a409786850ebe08ac0fc82bb025a03b454386c906d227cc20741bf8b52030c1bc87950a721ef43bc800f0ebe067c0fc8141077606fa0dec0c306f214e42d4828f0ef2003c00041bb874e06f2066c4b306ea0d9407740c381860c243e040c3825e1a1406187950b5206ec3e2862b018e26744c0896901990c26061879503761f143de899d0ef20bc41578a090f622b6c3af41bb818616a4315899d025e1a140968a8706d20e9c1de830881870bcc11c89630b5226743bc862b04721f1401f86c9025e) (ReplayFast.packedGroup 6 0x204c14d80a51171019600f8a2d133218d452083a880bb015c34185bf0c6a01dc402405b8f6a01ec33d4059941e035a017c02f00ad013633981a50c2100be193879c8057066c33c80ed0c35002e005802b005e084c4c6402f801600ac11880bb02ce00ba015c05900560674017c059096a01342588259005612341b8839100b600ac0058245032900ae4f4800b8186002c28f8371086a00ac1d4836b00e60352015c4ad005e002c28f802b02ce12644cc84a10522129c49e8253049e20da017c02f06e210d2017c48d00161094007816a801700ac02c84b50186002c21a803f03aa00bc246819d046a277c2588b13057100be0058059096a00fc1fc823b013210144ef83910f95002e015805900160ad413e819c8017002c0478a70801712c402e83cb074e0f0c1af802b02ce126425680590186021c246819d067a08d4250802f136e002c0ea405d8932016425a84d5010e1232015c37100b212d4015847d00ba04b41fc405d886a030c03980c300b212d403681d500ca12c402e897a80cb0194036c059007e147c0ba883e80cb030c0ea8059096a0a0c02b825b052e01761ef837b0805016e540814309150166061804d09620a3c246802b08fa04bc22e82210915013602680558506015a026c26f005611f4097845d0186045c04081a480570cac2564029805200aa025c32b022101261478092808f0cac3b8404583fe082c08880790626075c022832909f2011c153813101720e1c0648361131e0d7c38682810239011e088809f007e1c3c0de80b8808b027c13080490312066c19483270222013c19f810d07ee01140f1804700961c3c241825903b6007c4008054809704440cd8131024e02e41b98700808f01240978188808b066c18a8269059e277201cc0e90272066c08540338682172a018c583022a015c0bd85fb034a1982016c09d015d00ae28f883080530ecc1d6401b870e02e2004c2470262016a003c00705060974157826d051204c4097830f013a05c417480f101ce066c4a582cd064602bc023880302f605fa003c2c9055e0642000c2870512006c1b880010012001c0158941039200a4018812d0faa07a200dc0010012001c0158941039200a40a8828907ce0dc40a580310fb621aa003c941000207244928029001203a40a883bf032602041ac802d06e20a24026801b11ba23644068049000d00b646f8085121500ae0f8803301b100263f08009063e071a004c039000207244a0802b151e09ec0968009131a011401680b303860b9c136800d07b60e0c02581f507ea216c0e788dc8097030c20d804b082900e601c8001039208c4124404b8442108201cc001039207040d982488037072c00d81e9092a01ec4ca402d805a012c00081c9128200ac01c80c3022207c4043818b097e1fe412484c9031a00840b2812d013607bc430404b805a00040e4823b00ba12fc0c5402d849626740008039018604440f881c9128200a40168241025a134402287f8805b213c437802d114900e60438af913d200040e48941077e0a1c01c884103d2036c0a5815511b900e6039842d109a0214040884a806707ac0f880648063209442080210a7500be11a878e80030a1c000402591ba23640ad88de8003016401980250001006e22b801b09c60074264402586e200940968094804b2504012892501d226242168815057e00bc061803903aa012c0628031156d012e18382ef02520d3417681b5008500e63c9803186ce0f240f489bd019900064a0808300660c1c02c89410002054c0ef8025036a010c018819307b60d8a018c06d010a20bc4208031104500060a9884300020534053883a806725040198459007201ec0258083043a0e22025c03300b210740618389003e123c0ab81c30fce012a019c389007201644a0822d046601ec0ab802901060d64019802f10a108ce2da801909c908b601c89410712055c014808300da087403d80850cde081c420421d9092212c0b08844825701ac30c4039871200e430689410ce208743b34039924a03a402c89410ce21fcc306849f0a4603bc1b4833100320e243be8201007201ac3ce405992820164143812b0c1a19c457c87670712087614482210f4104ae57c812a82df0804573414d90920004423814d1089016657c812b04de0e240aa805f04720efc4a0837101060d6402c807b133e20542aa412b92820dc402f8059046a00944cf87df02de04ac15241a580f603b4002418f8792099a0a4c28b0586063a07cc0f900f6041618b800480db052444a8869005a2132034c069082210a4036843080d301a411684ba81c704140d289b3063219bc182867d01c60be405a82d50ca5069610e865d046602d40a3826b07960e9c32981a508b508ce0748233043a197419781430ca5087608282ef05521c1c071867d060a0c6407489ed043a19fa071c70701c60416329810503c6116c11b824d8422091611c805e846f083406980b4820b041422d423385f202e210dc1ff0ab507860638a7283ab07840ea846883c3078422f8217865602e20f0c1e1050e119a0f0c1e108ca030c03b899b079a0dac090812f08a107860ea828908d1075619380b88377095c090807713b9068e18b88c6817b007c03b80d7017a06ec1b44193801a0a241cd848a82f3081c10080b482eb068c0b8416d81fe101a095c25f0699049e0c0816c823f)) (q (ReplayFast.packedGroup 6 0xf9a035c3cd06d60e1c05740678512019637b86fe80a30144496405d80a2076201ec05101c900e60288222806f01445044033911621c410c8886805b0144202402b858a0c9200fc0511599002e00582890016007c0158036803f01d401c800d0016000400f820d006600b4144803d0f06019c0b78614803f002c00f824d000100e601c800b00de0a243b5402d825e00ac005806f0059015608081f9037100f6037800a8057002c037802a8067002c037806a8057002c1448628801700ec00580330f5e01dc30d400b80661ebc042802b0c36007c20487ad0f0a035404a800a80572abc015812f0cf100ae042802b0c3600cc3d7859d00f22a6c1b383930792031c3d680390eda050c0cf87c70206060c02b83a30f6500ce480801f0066097401f403380aa167435e8aaf000e097430d86790f660bfc048813901d200cc02e403980a2258400f402d85121c0a00cc01900ee04ac43a8348803f007c01682890c5201bc016401f805a0a2400f803780de1c0a016c01f005a1c041938708805b0cac19487ac804301e4402401f825e007c01b8021005a07fc29586790f5e1e1406387ad010a03540a28038805b07fc00f8037004219e43d788330f66074c04282210ed9007e01b81ff006200f4010852b0f0a007c016859d04ba0a0c3d9812d00ae1af412d822b00560aec207403d80421eb433c80c70a561db40188785010a050406a8039805603d201bc02103fe186a01ac07701290086010806f006a01ac0378065000201bc106800d03c600dc2738527007a0a142944037807201c40958349128600744eb8662806b0004037867509461ea4142803d0f55008600081e3006e0084037803500d70a24252403580de00d4033c2890ced00d6037803500cb0a2430a403580de00d41448526806f0034304866d0f32148424d80ef00d6006401c86208043036429286750946006401c80ef00420da4198803680a300ec18e82f105de0bcc18d805f0166147c20687c8807b09bc04180f8801b0f9c006800704161b74096803d0b02003401686dc807b019c2f882d10d5601443a6865b001a0a0c12e803100ae1d8439d825b05fe00f40d680fd0a260ad41dc40518be2003455f8051025a1b72028c0670cb6031c289800d0eaa041c02885810d56097401887610e7606bc032838880cf001c006405192020032022c10511f500ee022820a80670db41af840301a218d2014c029061e082a014c3030052181c019803b1202189a01dc303061e0c2c02b830d0c2216fc04e85f080670c341818611035604441858057006617ec02885f080670c0c2a6830f0616015c06d830d0c220bd401983c1078e26f4313825d02ca08bc2f840338606153418785bf02220c2c02b82f505ca0dd41da806702ca096c52b812d0b96032c07e81f707c2059c01d83c312ee26f40198627056a136a033c2b1061a0c0c30882e3058a019c14f87e50c350166096858280530164014825d06060c2c02b830f0cd601ec18682f512021e5c2c8825b150e0d9c1f5820880530164181830b00ae0c3c18682f50052097448080a100f6043435d859700e6035a086c0c7035604342af86cb07ca2a1a086c1ab00f604342c085ab0296096c1a283d104e9043603a879301db0d841b680d0814319cc31a80750d0e240412d855b01da01761b0879280530164480825d007e04b4181802880b30c0c02c879100ba0c0c043c12d0ac901761818075061a1e8c04386c680b30164181830b0376015a02cc3030616015c12b80a1061e0c3416e866b0d0219cc03a80770926198402c82a900b90166335819700b10286181830d03e501b6409806d0142205a085c04f0036044207fc2c7045503de15d822a81e72a6c1c3863081e30cac06940ed85fa043a073c1ed03a1036e03d85be81ab08140fc8784805b0adc09682c9005900be01786fb06561e72017c0d5005d035e03a87f50115035606a877d0f3a0e2414487a10c1a04bc33880d7025a1ae206bc49f0c4a20cc11085230f4a1d9c11c8a5081ab00040db821081a7296c36782890ba21bc403b80b507b2034c18b88df04aa2222069c0b50ba21bc403b80751196095444240d180ea0ec2026c1150099033608887bf0b4a0d6c05c40c58cd2150a014c583023600a205dc03105e20c3400381b5052626e4092828904ee0852018c289000e02ec12e80f713d20a0c0408171006102ee0978289069d02be098868c808b0ca4193812f000e1c2c02283710ad1029e52d82c90c0e1e5c09686b5014e0dd41b2812f150e19aa053c1fb0c0d01360268056814b01cc498409d86de0cec52340758072030c20080e9027101be049837104c20a1c03785d50a8a02742db819b00ea053c1e680c106ae023204ec37100ea0dc403785450126175407980a480df02741b88075014a01bc4cd83cd06d6024c15081130dd622e4060863e813b0dc403a80a500de266c1e6836b03360e1c04981bf02621a3a037c28706e20274217831706e2024c2b383ef00ea22140378598813b0dc405380930ace0fbc03a8085085e034c2c5898915961fcc3f0809c814f021421782070b310296143861701260dc4382859b01fe06fa04fc0791515027629085290a4a0b4c28a4093812604e204dc20115c9025601c80d281270c5c00040858eae02140064087940e002a042c2890e99007600e80d080db) (ReplayFast.packedGroup 6 0x4c1818009003a26a200bc07500260a241b8801d06aa004c18183250006002400e8017134226a200bc0030012020c00e81130fd500563f583170049004e0048005003a0dc400180130646005c12e8175004e025c03f803500b201841ff40138006015c00e8009000a0dc40168325061a00a4018801302b2005402c81150fd500b61b8801d0012001415d82c5059602c4016802f007600e452b8a67018a080c52d403b8012001416280b1005e007413d802700b20184462402f85760b14165802d003a0dc400680710282062c08f402d806a002c1b8801d0062014c01c801500cd009e00e800902310076004812d000900260048051001a0b241b880070336000c0978131003a059402f8080803b0dc400382c902620024097819b001a009c00e835500fa087c44283171112071c0bc401d80060dc40cd8007059200340978131001200b412c835504ca0f341b5810b013200bc00e819f065615b445a402f86e2066c00382c9001a04bc0988009005a009c01780d90656173c29e84cd001f050c0078186805f04c40cd830f025e0dc400382c9001a00240138325047e298c05b860307860b6405c83ab15e20cac07380d3156a00ba013c03500b600e2004c31f059a0dc4164803b0006001c1458317026202640048157033604bc191802700da01a40d8403b800600240ab8371000e00340128383026201041ed4009801200f40c54009807a002411e8007025e2624106803a807b000c0a9808b048e0f8c11282290079022e1648176810f240400b40818d8a1edc2998625095d017e02f832b0ade1c64010869680fb030c0ea843302da11da039c9cb06560324349405f81721c3c3dd85350b45016e08180c5037a295a01dc02b007100160028093026500161b8800504ba005e001828a800b00140018057006a096c00b80bd018e03c406589e9005208ac191803a802f000c02b803504b6005c018803901ea277403e403b864a0aec13c4017800a000c02b8075002e016c03d82ff133a03e40f0401780ea000c02b8005002e021c07b813e802f000c02b82ff01da2a1a002c00300ae001406b80fd011a03941b880e3150e07141b040138006020a002c0030106017c12e8901001a00c404c800300ae01c40a0800501b603c4472400580be0974480800d000600c40388141000a015c01a825b0076004c04a80b90e0e028406682ff03ce026c13980a5017e0e8415e80168077017c12e8901006201c4006803515b600ec0054071814e02ba01dc00d03f2017c0068141000a0abc01b8075007628d2002c00300ae017c4808081022e01d400240619202000c02b81150b06001600280db00e6069402d405f80be0dc400a405f8072000c02b8aa90072000c02b825700be00d403080db017a031c03a82ff019609944cb8a5707860dc4038836d079e03bc06e81cd0a39018601c80750242018202fc05f00fb01d44198061870e021a02fc00300ae036c03a899480070b1c07f8283000604b4097800d06e20a1c01c801500be01c41f18035001605cc12c89bb07860f2c1e683d7072a0dac030814302d2273445f818501e2028c110821a80c3035c07e80f280bf0a0c001812f050e0dc400a813d022e084c1a188cc80070b1c1418aa5000501764588809014622f2001c959050e160c00a88b9058e234401c80ff140209bc40382c9059a232c01a831f03320b044dd837d079a0d5c04580030b06201c442806110fe017c08f8a1f02fa2322015ca57005601e41b880c480570c34130808f020a0a9c015812302620174145807d0fd1041601a808f14ae0414195883302620252082c08f14ae20cc09880b2811f295c1308103020a00d408383750806023c0a4410786ca160c1c34105820a040a032c01f00c9041652b80c90b0627b2032c103023e295c204806514b6041c01a81050212240401c41098212296c52b8103019204ec08f41079182097402b80390546023c1c082aa820b102452d80650016047c01a8adb0019040e10b80e880cf0d1c0b4811e807700ec0334039807600e206dc03b01b5033601d80cc820300ec0f2404d80760132053c03b014d03f601d8162802700ec00940f980760d2a07ac03b07a5015e01d805681e300ec3c040ef80761842074c03b0d31039601d866081c700ec2c440d7807617ea06ac03b0dd9034601d85de818f00ec2e540bd807616fa059c03b0c9102be01d8590814300ec2d2409d807615c204ac03b0d01023601d86b0810f00ec31a405b8076156a01ac2271479006e00d8100803b1abc1c385f6800302d4144804f01b2000403a801d006a051405e80d90862107c371832f01c604c405c401d816a0a2402780d9000201d42cf84a9003a0d4c045808d00b60304097870a80030a240f1808701b200040bc80750129021e0f18001010d02562188475037e12a2043c1f901e101160e4814b03da055c022408585121ed2035c569150e1902033c0310a3d00e62b28067025e1a0c01c85a70c4e01ac3d18071875e0a3c09682de80d7031c03a8ab706c20db40e4830104a2034402b4039825a01ac147828b00722302035c7c3051a06a2033c371010e0edc3638627027203a409784030d060dd41b2840d153501961598036804b009403288d702ba236a032c15f02c2234a017c07500ca0a1c01785d300ce1be403b81bb14c601ac31e406f8286))) (q (q (ReplayFast.packedGroup 5 0xdc12b80130022296a009c01301ad004600581ad026a051c15583c30796295c015832b14ea0e9c0808768801f0024001800f00ae0044068801506e200fc098825d016606ec01c4015801e00440048065000a066c007801101d203440018057013a001c0108038801f003c008c12d025e0012007c00f0566002401b800b0812007c006800301a600441568017009200140cd8014802f06b400b80190dca0ccc3874019835a271c57883a5031e1c6200bc11115e2059200ac009001e102400f800d00220ab415980370016034c0d68003000a00542ed85cf0342015200ac01513220bdc23a4015874a0ea41e4836b142e1a54155868a80230024007840901a60acc01b800b0512007c00685d90e16005c56d80750e2a01240398476801f000c0048289001e04c409780110592090c0cd83fd002a266c1e183cd07ae0d741b5810b0032170429e81650122275405488ad0156038413f815304e2017200cc24313360f341b583cb074e066c0068387019e0b644c8815301a608e455a868d0296068c0e340158d2617642b580230e290046007813103360a2400480030486176c389869500220cbc153806f151a1ba2008c5db0e261a543018718801f0a24006800900060014041899d025a00fc12182c502a601d400a86450bb61ba411087128013000c1b88009003a0034007801900220a2404180250e26090c3858643033e01ec4554011801a01d400480050022007400180570516045412e803102ea020c05d804d02ae083c0f98912804b003c006801106e2002400182890106054c02580df004a0cac042402580ea01ec0d280eb062e167c0ee80450b2900660078009000a00440c0801d06e2000c00b801901ae0a242fa401980320a2402b80e301d6039200cc7770b0a03ac32f401781aa0a24373400f801200140088181003a0dc4001800f002e009400c86e9037618e2012c5870376154a00cc00306e2002400e800500220604007801700ee01d419f80c106a6022400c807b008d0066195865c802f173c2fb85b103fa1502007c00d00120dc400e8003002e044400c84cd0a7a003c2ed4019801a000c1b88009003a012c00bc14300ea01dc110826b079a0dac06782d7002e0cac2ab80ad09d1005e322806b0a9e003c26e401381c6027c07240118022004c00e8003004a000c1b8801d00260a240088027001a00640148016803301d438684fd003211e2014c003003a004c1448011004e01d419f837f0182018c09b40278b920212012c26301b1005e19585a08023004c1448009000a005c1628043064602c41b8800b003a009418b8355006601d446288c910fe233c0088806804b) (ReplayFast.packedGroup 2 0x3c00480010566007c52c800b035a04c40db819b001a0cac08880fb0172032400882eb09510046088819b00ee0cba000c1b7000e0034007800306560002003c00f0006015c0088005010e001c01c819b026a295c062832b00f22aa400d401186e2002417c899d0006015c0078135007e04c412e82a70072)) (q (ReplayFast.packedGroup 1 0x1c144800f0012000c0cd80010016044405a82f9081202e4027810b01920d9c1e4800d0b3e03040d3400d933606fc2d0400b8656003a000c0070512) (ReplayFast.packedGroup 0 0x8371000a0024164803e8003)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16393 : (runProg 6 (evenMask 217) (s16393,get4 s16393 0) p16393).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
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
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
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
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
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
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  intro h20 h64 h68 h76 h84 h90 h94 h95 h100 h112 h116 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u7 := Z300
  have u71 := Z301
  have u31 := (R u95 Z1553 95)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have u66 := (R (R (R (R u68 (R Z191 u67 67) 68) u76 76) u84 84) u100 100)
  have u72 := (R (R (R (R u68 (R Z192 u67 67) 68) u76 76) u84 84) u100 100)
  have u69 := (R u72 (R u71 Z318 71) 72)
  have u79 := (R u72 (R u71 Z320 71) 72)
  have u87 := (R u72 (R u71 Z321 71) 72)
  have u103 := (R u72 (R u71 Z322 71) 72)
  have u8 := (R u72 Z334 72)
  have u70 := (R u72 (R u71 (R u68 Z361 68) 71) 72)
  have u80 := (R u72 (R u71 (R u68 Z365 68) 71) 72)
  have u88 := (R u72 (R u71 (R u68 Z366 68) 71) 72)
  have u104 := (R u72 (R u71 (R u68 Z367 68) 71) 72)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u74 := (R u68 (R u66 (R u65 Z63 65) 66) 68)
  have u82 := (R u68 (R u66 (R u65 Z64 65) 66) 68)
  have u98 := (R u68 (R u66 (R u65 Z65 65) 66) 68)
  have good : Claims4 f s16393 := ⟨⟨⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z6939 u70 70) u80 80),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z2257,Z3864,(R Z5376 u90 90)⟩,⟨⟨(R (R (R Z967 u67 67) u81 81) u84 84),Z7322,(R (R (R Z967 u67 67) u81 81) u84 84),(R (R (R Z967 u67 67) u81 81) u84 84)⟩,Z2665,(R (R Z4839 u76 76) u100 100),(R Z5492 u112 112)⟩,⟨⟨Z1406,(R Z7633 u88 88),Z1406,Z1406⟩,(R u57 Z3034 57),Z4989,(R Z5625 u112 112)⟩,⟨Z1937,Z3620,(R Z5256 u100 100),(R Z5761 u112 112)⟩⟩,⟨⟨⟨Z503,(R (R Z7012 u70 70) u98 98),Z503,Z503⟩,(R (R Z2320 u46 46) u61 61),(R Z4745 u76 76),(R (R Z5399 u90 90) u112 112)⟩,⟨⟨Z1077,(R (R Z7464 u80 80) u98 98),Z1077,Z1077⟩,(R Z2767 u125 125),(R Z4874 u76 76),(R Z5524 u100 100)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),Z5021,(R Z5654 u100 100)⟩,⟨(R Z2052 u8 8),Z3708,(R Z5293 u112 112),Z5802⟩⟩,⟨⟨⟨(R (R (R Z646 u69 69) u73 73) u79 79),(R (R Z7091 u74 74) u82 82),(R (R (R Z646 u69 69) u73 73) u79 79),(R (R (R Z646 u69 69) u73 73) u79 79)⟩,Z2402,(R (R Z4789 u76 76) u90 90),(R Z5436 u112 112)⟩,⟨⟨(R u20 Z1193 20),(R (R (R Z7517 u82 82) u88 88) u104 104),(R u20 Z1193 20),(R u20 Z1193 20)⟩,(R (R Z2850 u56 56) u63 63),(R Z4930 u112 112),(R Z5567 u112 112)⟩,⟨Z1723,Z3386,(R Z5197 u90 90),(R Z5676 u100 100)⟩,⟨(R Z2183 u98 98),Z3763,(R Z5327 u90 90),Z5855⟩⟩,⟨⟨⟨(R u7 Z707 7),Z7234,(R u7 Z707 7),(R u7 Z707 7)⟩,Z2560,(R (R Z4814 u76 76) u100 100),Z5462⟩,⟨⟨(R u95 Z1372 95),(R Z7561 u82 82),(R u95 Z1372 95),(R u95 Z1372 95)⟩,(R u121 Z2952 121),Z4955,Z5599⟩,⟨Z1829,Z3563,(R Z5235 u100 100),(R Z5703 u100 100)⟩,⟨Z2241,Z3823,(R (R Z5352 u90 90) u100 100),(R (R Z6894 u70 70) u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z6952 u70 70) u82 82),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,Z2261,Z3881,(R Z5382 u90 90)⟩,⟨⟨(R (R u20 Z992 20) u52 52),(R (R Z7407 u80 80) u82 82),(R (R u20 Z992 20) u52 52),(R (R u20 Z992 20) u52 52)⟩,(R u120 (R u116 Z2703 116) 120),(R (R Z4845 u76 76) u100 100),(R Z5509 u100 100)⟩,⟨⟨Z1410,(R Z7663 u98 98),Z1410,Z1410⟩,(R u121 Z3048 121),(R Z4994 u100 100),Z5630⟩,⟨(R (R Z1971 u98 98) u104 104),Z3649,Z5266,(R Z5769 u112 112)⟩⟩,⟨⟨⟨(R (R (R Z543 u67 67) u73 73) u76 76),(R Z7061 u74 74),(R (R (R Z543 u67 67) u73 73) u76 76),(R (R (R Z543 u67 67) u73 73) u76 76)⟩,(R Z2342 u125 125),(R Z4771 u76 76),(R Z5408 u90 90)⟩,⟨⟨(R (R Z1098 u30 30) u54 54),(R Z7491 u82 82),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,(R u126 Z2803 126),(R (R Z4883 u76 76) u112 112),(R Z5528 u100 100)⟩,⟨(R (R Z1498 u94 94) u125 125),(R u64 (R u62 Z3277 62) 64),Z5031,(R Z5658 u100 100)⟩,⟨Z2083,Z3715,Z5305,(R Z5817 u112 112)⟩⟩,⟨⟨⟨Z652,(R (R Z7102 u74 74) u104 104),Z652,Z652⟩,(R (R (R Z2449 u79 79) u103 103) u112 112),(R (R Z4793 u76 76) u90 90),Z5441⟩,⟨⟨(R u57 Z1242 57),(R Z7525 u82 82),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u127 Z2862 127),(R Z4937 u90 90),Z5579⟩,⟨(R Z1734 u2 2),Z3433,(R Z5203 u90 90),(R Z5682 u100 100)⟩,⟨Z2189,Z3780,(R Z5336 u90 90),(R (R Z6114 u74 74) u82 82)⟩⟩,⟨⟨⟨Z770,(R Z7244 u88 88),Z770,Z770⟩,(R (R Z2585 u54 54) u58 58),(R Z4824 u76 76),Z5469⟩,⟨⟨Z1394,(R Z7589 u98 98),Z1394,Z1394⟩,(R u121 Z2962 121),(R Z4959 u112 112),Z5603⟩,⟨Z1879,Z3569,(R Z5240 u112 112),(R Z5725 u112 112)⟩,⟨Z2245,Z3833,(R (R (R Z5356 u90 90) u100 100) u112 112),(R (R Z6898 u70 70) u74 74)⟩⟩⟩,⟨⟨⟨⟨(R (R Z269 u2 2) u8 8),(R Z6965 u70 70),(R (R Z269 u2 2) u8 8),(R (R Z269 u2 2) u8 8)⟩,(R (R (R Z2290 u76 76) u100 100) u112 112),(R Z4734 u76 76),(R Z5388 u90 90)⟩,⟨⟨Z1032,(R (R Z7437 u80 80) u88 88),Z1032,Z1032⟩,(R (R Z2740 u54 54) u61 61),(R Z4860 u76 76),(R Z5514 u112 112)⟩,⟨⟨Z1427,(R (R Z7743 u98 98) u104 104),Z1427,Z1427⟩,(R u121 Z3060 121),(R Z4998 u100 100),(R Z5636 u112 112)⟩,⟨(R (R (R Z1976 u70 70) u98 98) u104 104),Z3663,Z5275,Z5777⟩⟩,⟨⟨⟨Z553,(R (R Z7072 u74 74) u80 80),Z553,Z553⟩,(R u126 Z2380 126),(R (R Z4777 u76 76) u112 112),Z5420⟩,⟨⟨(R (R (R Z1126 u70 70) u88 88) u94 94),(R Z7505 u82 82),(R (R (R Z1126 u70 70) u88 88) u94 94),(R (R (R Z1126 u70 70) u88 88) u94 94)⟩,(R u126 (R u120 Z2812 120) 126),(R Z4892 u76 76),Z5540⟩,⟨(R u127 (R u95 Z1592 95) 127),Z3337,(R Z5040 u112 112),(R Z5664 u100 100)⟩,⟨(R u121 Z2112 121),Z3733,(R Z5316 u90 90),Z5830⟩⟩,⟨⟨⟨Z663,(R Z7189 u80 80),Z663,Z663⟩,Z2472,(R Z4799 u76 76),(R Z5446 u100 100)⟩,⟨⟨(R (R Z1311 u30 30) u58 58),(R Z7530 u82 82),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,(R u57 Z2940 57),(R Z4944 u90 90),(R Z5589 u100 100)⟩,⟨(R (R (R (R Z1813 u67 67) u97 97) u100 100) u103 103),Z3469,(R Z5210 u100 100),(R (R Z5688 u100 100) u112 112)⟩,⟨Z2210,Z3786,(R Z5342 u90 90),(R (R Z6885 u70 70) u74 74)⟩⟩,⟨⟨⟨(R Z780 u8 8),(R (R Z7293 u80 80) u82 82),(R Z780 u8 8),(R Z780 u8 8)⟩,Z2632,(R Z4829 u76 76),Z5476⟩,⟨⟨Z1398,Z7593,Z1398,Z1398⟩,(R u126 (R u121 Z2996 121) 126),(R Z4967 u100 100),Z5611⟩,⟨(R (R (R Z1920 u69 69) u97 97) u103 103),Z3578,Z5245,(R Z5733 u112 112)⟩,⟨Z2249,Z3841,(R (R Z5361 u90 90) u100 100),(R (R Z6906 u70 70) u88 88)⟩⟩⟩,⟨⟨⟨⟨Z452,(R (R Z6988 u70 70) u88 88),Z452,Z452⟩,Z2310,(R (R Z4739 u76 76) u100 100),(R Z5393 u90 90)⟩,⟨⟨(R (R Z1073 u69 69) u87 87),(R Z7446 u80 80),(R (R Z1073 u69 69) u87 87),(R (R Z1073 u69 69) u87 87)⟩,Z2748,(R Z4866 u76 76),Z5519⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z3120 u128 128),(R Z5014 u112 112),Z5643⟩,⟨(R u7 Z1987 7),Z3690,(R Z5285 u112 112),(R Z5789 u112 112)⟩⟩,⟨⟨⟨(R Z572 u4 4),(R (R Z7078 u74 74) u80 80),(R Z572 u4 4),(R Z572 u4 4)⟩,(R u126 Z2393 126),(R (R Z4785 u76 76) u90 90),Z5432⟩,⟨⟨(R u7 Z1139 7),(R (R Z7512 u82 82) u88 88),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u126 Z2818 126),Z4922,Z5554⟩,⟨(R (R (R (R Z1658 u80 80) u88 88) u94 94) u128 128),Z3380,Z5049,(R Z5668 u100 100)⟩,⟨(R (R Z2157 u46 46) u58 58),Z3739,(R (R Z5320 u90 90) u112 112),(R Z5841 u112 112)⟩⟩,⟨⟨⟨(R (R (R (R Z699 u70 70) u74 74) u80 80) u94 94),(R Z7209 u82 82),(R (R (R (R Z699 u70 70) u74 74) u80 80) u94 94),(R (R (R (R Z699 u70 70) u74 74) u80 80) u94 94)⟩,(R u57 Z2512 57),(R Z4804 u76 76),(R Z5450 u100 100)⟩,⟨⟨(R Z1363 u31 31),(R (R Z7542 u82 82) u98 98),(R Z1363 u31 31),(R Z1363 u31 31)⟩,(R u57 Z2947 57),(R Z4948 u90 90),(R Z5593 u100 100)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u103 103),Z3527,Z5216,(R Z5694 u100 100)⟩,⟨Z2226,Z3803,(R Z5346 u90 90),(R (R Z6889 u70 70) u74 74)⟩⟩,⟨⟨⟨Z882,(R Z7303 u80 80),Z882,Z882⟩,(R u116 Z2645 116),(R Z4833 u76 76),Z5486⟩,⟨⟨(R u20 Z1402 20),(R Z7608 u98 98),(R u20 Z1402 20),(R u20 Z1402 20)⟩,(R u57 Z3021 57),(R Z4984 u112 112),Z5619⟩,⟨Z1924,Z3595,(R Z5250 u100 100),Z5745⟩,⟨Z2253,Z3860,(R Z5369 u90 90),(R Z6928 u70 70)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z6941 u70 70) u80 80) u104 104),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z2258,Z3866,(R Z5377 u90 90)⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u87 87),(R Z7347 u88 88),(R (R (R Z968 u67 67) u84 84) u87 87),(R (R (R Z968 u67 67) u84 84) u87 87)⟩,(R u120 (R u116 Z2693 116) 120),(R (R Z4840 u76 76) u100 100),Z5497⟩,⟨⟨Z1407,(R (R Z7635 u88 88) u98 98),Z1407,Z1407⟩,(R u127 (R u121 Z3045 121) 127),(R Z4991 u100 100),Z5626⟩,⟨(R (R Z1945 u46 46) u54 54),Z3633,(R Z5261 u112 112),Z5762⟩⟩,⟨⟨⟨Z515,(R (R Z7039 u74 74) u82 82),Z515,Z515⟩,Z2323,(R Z4746 u76 76),(R (R Z5401 u90 90) u112 112)⟩,⟨⟨Z1079,(R Z7470 u80 80),Z1079,Z1079⟩,(R Z2769 u125 125),(R (R Z4876 u76 76) u112 112),(R (R Z5525 u100 100) u112 112)⟩,⟨(R u95 Z1484 95),(R u127 (R u95 Z3257 95) 127),Z5024,(R Z5655 u100 100)⟩,⟨(R (R Z2053 u8 8) u56 56),Z3710,(R Z5294 u112 112),Z5805⟩⟩,⟨⟨⟨(R (R (R Z647 u69 69) u73 73) u79 79),(R (R Z7096 u74 74) u88 88),(R (R (R Z647 u69 69) u73 73) u79 79),(R (R (R Z647 u69 69) u73 73) u79 79)⟩,Z2405,(R (R Z4790 u76 76) u90 90),Z5437⟩,⟨⟨(R (R Z1206 u8 8) u56 56),(R (R Z7518 u82 82) u88 88),(R (R Z1206 u8 8) u56 56),(R (R Z1206 u8 8) u56 56)⟩,(R u120 Z2852 120),Z4931,(R Z5570 u112 112)⟩,⟨Z1724,Z3388,(R Z5198 u90 90),(R Z5678 u100 100)⟩,⟨(R (R Z2186 u74 74) u98 98),Z3775,(R (R Z5328 u90 90) u100 100),Z5858⟩⟩,⟨⟨⟨(R u7 Z710 7),(R (R Z7240 u88 88) u98 98),(R u7 Z710 7),(R u7 Z710 7)⟩,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R Z4819 u76 76) u112 112),Z5465⟩,⟨⟨(R u95 Z1373 95),Z7568,(R u95 Z1373 95),(R u95 Z1373 95)⟩,(R u121 Z2955 121),Z4956,Z5600⟩,⟨(R Z1839 u52 52),Z3564,Z5236,(R Z5710 u112 112)⟩,⟨Z2242,Z3824,(R (R Z5353 u90 90) u100 100),(R (R Z6895 u70 70) u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z6953 u70 70) u82 82),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,Z2262,(R (R Z4485 u100 100) u112 112),(R (R Z5383 u90 90) u112 112)⟩,⟨⟨(R (R u20 (R Z994 u4 4) 20) u52 52),(R (R Z7408 u80 80) u82 82),(R (R u20 (R Z994 u4 4) 20) u52 52),(R (R u20 (R Z994 u4 4) 20) u52 52)⟩,(R u116 (R (R Z2716 u84 84) u100 100) 116),(R (R Z4847 u76 76) u100 100),Z5510⟩,⟨⟨(R u20 Z1411 20),(R (R Z7723 u88 88) u104 104),(R u20 Z1411 20),(R u20 Z1411 20)⟩,(R u127 (R u121 Z3055 121) 127),(R (R Z4995 u100 100) u112 112),(R Z5632 u112 112)⟩,⟨(R (R (R Z1972 u70 70) u98 98) u104 104),Z3653,Z5269,(R Z5770 u112 112)⟩⟩,⟨⟨⟨(R (R (R Z544 u67 67) u76 76) u79 79),(R (R Z7063 u74 74) u104 104),(R (R (R Z544 u67 67) u76 76) u79 79),(R (R (R Z544 u67 67) u76 76) u79 79)⟩,(R Z2344 u125 125),(R (R Z4772 u76 76) u100 100),(R Z5410 u90 90)⟩,⟨⟨(R (R Z1101 u30 30) u54 54),(R (R Z7496 u82 82) u104 104),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,(R u126 Z2806 126),(R (R Z4884 u76 76) u112 112),(R Z5530 u100 100)⟩,⟨(R u95 Z1580 95),(R u64 (R u62 Z3280 62) 64),Z5034,(R Z5659 u100 100)⟩,⟨(R u57 Z2086 57),Z3716,Z5308,(R Z5818 u112 112)⟩⟩,⟨⟨⟨Z653,(R Z7103 u74 74),Z653,Z653⟩,Z2461,(R (R Z4794 u76 76) u90 90),(R Z5443 u100 100)⟩,⟨⟨(R u57 Z1248 57),(R (R Z7526 u82 82) u104 104),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u120 (R u116 Z2905 116) 120),(R Z4938 u90 90),Z5582⟩,⟨Z1773,Z3437,(R Z5204 u90 90),(R Z5683 u100 100)⟩,⟨Z2198,Z3782,(R Z5338 u90 90),(R Z6354 u82 82)⟩⟩,⟨⟨⟨Z771,Z7274,Z771,Z771⟩,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R Z4826 u76 76) u100 100),Z5471⟩,⟨⟨Z1395,Z7590,Z1395,Z1395⟩,(R u121 Z2963 121),Z4961,Z5604⟩,⟨Z1893,Z3570,Z5241,Z5726⟩,⟨Z2246,Z3835,(R (R Z5357 u90 90) u100 100),(R (R Z6900 u70 70) u74 74)⟩⟩⟩,⟨⟨⟨⟨(R (R Z270 u2 2) u8 8),(R Z6972 u70 70),(R (R Z270 u2 2) u8 8),(R (R Z270 u2 2) u8 8)⟩,(R (R (R Z2293 u76 76) u100 100) u112 112),(R (R Z4735 u76 76) u90 90),(R (R Z5390 u90 90) u112 112)⟩,⟨⟨Z1058,(R (R (R Z7439 u80 80) u88 88) u104 104),Z1058,Z1058⟩,(R (R Z2741 u54 54) u61 61),(R (R Z4861 u76 76) u112 112),Z5515⟩,⟨⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z7750,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,Z3071,(R Z5000 u100 100),Z5638⟩,⟨(R u7 Z1981 7),Z3675,(R Z5278 u112 112),Z5779⟩⟩,⟨⟨⟨Z559,(R (R (R Z7074 u74 74) u80 80) u98 98),Z559,Z559⟩,(R u126 Z2382 126),(R Z4778 u76 76),(R Z5424 u112 112)⟩,⟨⟨(R (R (R (R Z1128 u70 70) u82 82) u88 88) u94 94),(R Z7506 u82 82),(R (R (R (R Z1128 u70 70) u82 82) u88 88) u94 94),(R (R (R (R Z1128 u70 70) u82 82) u88 88) u94 94)⟩,(R u126 (R u120 Z2813 120) 126),(R Z4896 u76 76),(R Z5544 u112 112)⟩,⟨(R u95 (R (R Z1600 u79 79) u87 87) 95),Z3341,Z5043,(R (R Z5665 u100 100) u112 112)⟩,⟨(R u121 Z2115 121),Z3735,(R Z5317 u90 90),Z5833⟩⟩,⟨⟨⟨(R (R Z675 u30 30) u46 46),(R Z7192 u80 80),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,(R u64 Z2473 64),(R Z4800 u76 76),(R (R Z5447 u100 100) u112 112)⟩,⟨⟨(R Z1312 u58 58),(R (R Z7539 u82 82) u98 98),(R Z1312 u58 58),(R Z1312 u58 58)⟩,(R u57 Z2941 57),(R (R Z4945 u90 90) u112 112),(R Z5590 u100 100)⟩,⟨(R (R (R (R Z1814 u67 67) u97 97) u100 100) u103 103),Z3509,Z5211,(R (R Z5689 u100 100) u112 112)⟩,⟨Z2212,Z3787,(R Z5343 u90 90),(R (R (R Z6886 u70 70) u74 74) u80 80)⟩⟩,⟨⟨⟨(R u20 Z875 20),(R (R Z7299 u80 80) u98 98),(R u20 Z875 20),(R u20 Z875 20)⟩,(R Z2635 u52 52),(R Z4830 u76 76),Z5479⟩,⟨⟨(R u20 Z1399 20),Z7594,(R u20 Z1399 20),(R u20 Z1399 20)⟩,(R u126 (R u121 Z2997 121) 126),(R Z4972 u112 112),Z5613⟩,⟨(R (R Z1921 u69 69) u103 103),Z3589,(R Z5247 u100 100),(R Z5734 u112 112)⟩,⟨Z2250,Z3854,(R (R Z5366 u90 90) u112 112),(R (R Z6924 u70 70) u98 98)⟩⟩⟩,⟨⟨⟨⟨Z453,(R (R Z6993 u70 70) u98 98),Z453,Z453⟩,(R (R Z2316 u46 46) u61 61),(R Z4740 u76 76),(R Z5395 u90 90)⟩,⟨⟨(R (R Z1074 u69 69) u81 81),(R (R Z7448 u80 80) u104 104),(R (R Z1074 u69 69) u81 81),(R (R Z1074 u69 69) u81 81)⟩,Z2757,(R Z4868 u76 76),(R Z5521 u100 100)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R u126 Z3204 126),Z5015,Z5645⟩,⟨(R u7 Z1990 7),Z3691,Z5287,(R Z5796 u112 112)⟩⟩,⟨⟨⟨Z599,(R (R Z7082 u74 74) u82 82),Z599,Z599⟩,(R u126 Z2394 126),(R (R Z4786 u76 76) u90 90),Z5433⟩,⟨⟨(R u7 Z1145 7),(R (R (R Z7514 u82 82) u88 88) u98 98),(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2825,Z4924,Z5557⟩,⟨(R u1 Z1663 1),Z3382,(R Z5193 u90 90),(R Z5670 u100 100)⟩,⟨(R (R Z2159 u46 46) u58 58),Z3754,(R Z5321 u90 90),(R Z5843 u112 112)⟩⟩,⟨⟨⟨(R (R (R Z701 u74 74) u80 80) u94 94),(R Z7211 u82 82),(R (R (R Z701 u74 74) u80 80) u94 94),(R (R (R Z701 u74 74) u80 80) u94 94)⟩,(R u57 Z2518 57),(R (R Z4806 u76 76) u112 112),(R Z5452 u100 100)⟩,⟨⟨(R Z1364 u31 31),(R (R Z7547 u82 82) u104 104),(R Z1364 u31 31),(R Z1364 u31 31)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z4950 u90 90),(R Z5594 u100 100)⟩,⟨Z1819,Z3531,Z5220,(R Z5696 u100 100)⟩,⟨Z2233,Z3805,(R Z5347 u90 90),(R (R (R Z6890 u70 70) u74 74) u88 88)⟩⟩,⟨⟨⟨(R u20 Z926 20),(R Z7307 u82 82),(R u20 Z926 20),(R u20 Z926 20)⟩,(R u116 Z2646 116),(R Z4834 u76 76),(R Z5488 u112 112)⟩,⟨⟨(R u20 Z1403 20),Z7614,(R u20 Z1403 20),(R u20 Z1403 20)⟩,(R u57 Z3022 57),Z4985,Z5620⟩,⟨Z1925,Z3596,(R (R Z5251 u100 100) u112 112),(R Z5754 u112 112)⟩,⟨Z2254,Z3861,(R Z5371 u90 90),(R (R (R Z6935 u70 70) u80 80) u88 88)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z6942 u70 70) u80 80),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z2259,Z3868,(R Z5378 u90 90)⟩,⟨⟨(R u20 Z971 20),(R (R Z7401 u80 80) u82 82),(R u20 Z971 20),(R u20 Z971 20)⟩,(R u116 Z2694 116),(R (R (R Z4842 u76 76) u100 100) u112 112),Z5501⟩,⟨⟨(R u20 Z1408 20),(R (R Z7638 u88 88) u104 104),(R u20 Z1408 20),(R u20 Z1408 20)⟩,(R u121 Z3046 121),(R Z4992 u100 100),Z5627⟩,⟨(R (R Z1949 u46 46) u54 54),Z3644,Z5262,Z5766⟩⟩,⟨⟨⟨(R (R (R (R Z540 u67 67) u73 73) u76 76) u79 79),(R Z7049 u74 74),(R (R (R (R Z540 u67 67) u73 73) u76 76) u79 79),(R (R (R (R Z540 u67 67) u73 73) u76 76) u79 79)⟩,Z2330,(R Z4749 u76 76),(R Z5404 u90 90)⟩,⟨⟨Z1082,(R Z7483 u80 80),Z1082,Z1082⟩,(R Z2770 u125 125),(R Z4877 u76 76),(R Z5526 u100 100)⟩,⟨(R u95 Z1485 95),(R (R u127 (R Z3258 u125 125) 127) u128 128),(R Z5029 u112 112),(R (R Z5656 u100 100) u112 112)⟩,⟨(R (R Z2054 u8 8) u56 56),Z3712,(R Z5296 u112 112),Z5807⟩⟩,⟨⟨⟨(R (R Z649 u69 69) u79 79),(R (R Z7099 u74 74) u98 98),(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,Z2423,(R (R Z4791 u76 76) u90 90),Z5438⟩,⟨⟨Z1235,(R (R Z7523 u82 82) u98 98),Z1235,Z1235⟩,(R u127 (R u120 Z2853 120) 127),Z4933,Z5573⟩,⟨Z1726,Z3390,(R Z5200 u90 90),(R (R Z5680 u100 100) u112 112)⟩,⟨(R (R Z2187 u74 74) u98 98),Z3776,(R (R Z5333 u90 90) u112 112),Z5864⟩⟩,⟨⟨⟨(R u7 Z714 7),(R Z7241 u88 88),(R u7 Z714 7),(R u7 Z714 7)⟩,(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z4820 u76 76),(R Z5466 u112 112)⟩,⟨⟨(R u95 Z1379 95),(R Z7570 u98 98),(R u95 Z1379 95),(R u95 Z1379 95)⟩,(R u121 Z2956 121),Z4957,(R Z5601 u112 112)⟩,⟨(R (R Z1844 u4 4) u52 52),Z3566,Z5237,(R Z5718 u112 112)⟩,⟨Z2243,Z3825,(R (R Z5354 u90 90) u100 100),(R (R (R Z6896 u70 70) u74 74) u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z6955 u70 70) u82 82),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,Z2271,(R Z4505 u100 100),(R Z5385 u90 90)⟩,⟨⟨(R (R u20 (R Z996 u4 4) 20) u52 52),(R Z7413 u80 80),(R (R u20 (R Z996 u4 4) 20) u52 52),(R (R u20 (R Z996 u4 4) 20) u52 52)⟩,Z2719,(R Z4857 u76 76),Z5512⟩,⟨⟨(R u20 Z1412 20),(R Z7727 u88 88),(R u20 Z1412 20),(R u20 Z1412 20)⟩,(R u127 (R u121 Z3056 121) 127),(R Z4996 u100 100),(R Z5633 u112 112)⟩,⟨(R (R (R Z1973 u70 70) u98 98) u104 104),Z3658,(R Z5270 u112 112),(R Z5772 u112 112)⟩⟩,⟨⟨⟨Z547,(R Z7064 u74 74),Z547,Z547⟩,(R Z2346 u125 125),(R Z4774 u76 76),(R Z5413 u90 90)⟩,⟨⟨(R (R Z1102 u30 30) u54 54),(R Z7502 u82 82),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,(R u126 Z2807 126),(R (R Z4887 u76 76) u112 112),(R Z5535 u112 112)⟩,⟨(R u127 (R u95 Z1583 95) 127),Z3318,(R Z5036 u112 112),(R Z5661 u100 100)⟩,⟨(R u57 Z2089 57),Z3719,(R Z5314 u90 90),(R Z5821 u112 112)⟩⟩,⟨⟨⟨Z654,(R (R Z7124 u74 74) u88 88),Z654,Z654⟩,Z2463,(R (R Z4795 u76 76) u90 90),(R Z5444 u100 100)⟩,⟨⟨(R u121 Z1274 121),(R Z7527 u82 82),(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R (R u120 (R (R Z2928 u88 88) u104 104) 120) u128 128),(R Z4939 u90 90),(R Z5587 u100 100)⟩,⟨Z1787,Z3451,(R Z5206 u90 90),(R Z5685 u100 100)⟩,⟨Z2204,Z3783,(R (R Z5340 u90 90) u100 100),(R Z6362 u82 82)⟩⟩,⟨⟨⟨Z774,(R Z7278 u104 104),Z774,Z774⟩,(R (R Z2611 u82 82) u98 98),(R Z4827 u76 76),Z5473⟩,⟨⟨(R u20 Z1396 20),Z7591,(R u20 Z1396 20),(R u20 Z1396 20)⟩,(R (R u121 Z2964 121) u125 125),Z4962,Z5606⟩,⟨Z1905,Z3572,Z5242,Z5730⟩,⟨Z2247,Z3837,(R (R Z5358 u90 90) u100 100),(R (R Z6903 u70 70) u82 82)⟩⟩⟩,⟨⟨⟨⟨(R (R u7 Z317 7) u8 8),(R Z6978 u70 70),(R (R u7 Z317 7) u8 8),(R (R u7 Z317 7) u8 8)⟩,(R (R (R Z2294 u76 76) u100 100) u112 112),(R Z4736 u76 76),(R Z5391 u90 90)⟩,⟨⟨(R (R (R Z1070 u69 69) u81 81) u87 87),(R (R Z7440 u80 80) u88 88),(R (R (R Z1070 u69 69) u81 81) u87 87),(R (R (R Z1070 u69 69) u81 81) u87 87)⟩,(R (R Z2743 u54 54) u61 61),(R Z4862 u76 76),Z5516⟩,⟨⟨(R (R Z1442 u84 84) u90 90),(R Z7754 u104 104),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,(R (R Z3095 u52 52) u58 58),Z5004,Z5639⟩,⟨(R u7 Z1984 7),Z3677,Z5279,Z5781⟩⟩,⟨⟨⟨Z569,(R (R Z7075 u74 74) u80 80),Z569,Z569⟩,(R u126 Z2384 126),(R Z4782 u76 76),Z5429⟩,⟨⟨(R u7 Z1132 7),(R (R Z7507 u82 82) u104 104),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u126 Z2815 126),(R Z4899 u76 76),Z5549⟩,⟨Z1606,Z3372,Z5045,(R Z5666 u100 100)⟩,⟨(R u121 Z2121 121),Z3737,(R Z5318 u90 90),(R Z5838 u112 112)⟩⟩,⟨⟨⟨(R (R Z677 u30 30) u46 46),(R Z7203 u82 82),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,(R u64 Z2474 64),(R (R Z4801 u76 76) u100 100),(R Z5448 u100 100)⟩,⟨⟨(R (R Z1313 u30 30) u58 58),(R (R Z7540 u82 82) u98 98),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,(R u57 Z2945 57),(R Z4946 u90 90),(R (R Z5591 u100 100) u112 112)⟩,⟨(R (R (R Z1815 u67 67) u97 97) u100 100),Z3512,Z5213,(R (R Z5691 u100 100) u112 112)⟩,⟨Z2220,Z3789,(R Z5344 u90 90),(R (R (R Z6887 u70 70) u74 74) u82 82)⟩⟩,⟨⟨⟨(R u20 Z877 20),(R Z7300 u80 80),(R u20 Z877 20),(R u20 Z877 20)⟩,(R Z2637 u52 52),(R (R Z4831 u76 76) u112 112),(R Z5481 u112 112)⟩,⟨⟨Z1400,Z7596,Z1400,Z1400⟩,Z3018,(R Z4979 u100 100),Z5615⟩,⟨(R (R Z1922 u69 69) u97 97),Z3593,(R Z5248 u100 100),(R Z5736 u112 112)⟩,⟨Z2251,Z3858,(R Z5367 u90 90),(R Z6925 u70 70)⟩⟩⟩,⟨⟨⟨⟨Z456,(R Z6995 u70 70),Z456,Z456⟩,(R (R Z2318 u46 46) u61 61),(R Z4742 u76 76),(R (R Z5397 u90 90) u112 112)⟩,⟨⟨(R (R (R Z1075 u69 69) u81 81) u87 87),(R Z7450 u80 80),(R (R (R Z1075 u69 69) u81 81) u87 87),(R (R (R Z1075 u69 69) u81 81) u87 87)⟩,Z2761,(R (R Z4869 u76 76) u112 112),(R Z5522 u100 100)⟩,⟨(R (R (R Z1469 u30 30) u31 31) u61 61),(R u126 Z3205 126),Z5016,Z5648⟩,⟨(R u7 Z1992 7),Z3696,Z5290,(R Z5797 u112 112)⟩⟩,⟨⟨⟨Z609,(R (R Z7088 u74 74) u82 82),Z609,Z609⟩,(R Z2396 u112 112),(R (R (R Z4787 u76 76) u90 90) u100 100),Z5434⟩,⟨⟨(R u7 Z1148 7),(R (R Z7515 u82 82) u88 88),(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2837,(R Z4925 u100 100),Z5564⟩,⟨(R u1 Z1666 1),Z3384,(R Z5195 u90 90),(R (R Z5673 u100 100) u112 112)⟩,⟨(R (R Z2161 u46 46) u58 58),Z3756,(R Z5323 u90 90),(R Z5845 u112 112)⟩⟩,⟨⟨⟨(R (R (R Z703 u70 70) u74 74) u94 94),Z7221,(R (R (R Z703 u70 70) u74 74) u94 94),(R (R (R Z703 u70 70) u74 74) u94 94)⟩,(R u121 Z2538 121),(R Z4811 u76 76),(R Z5457 u112 112)⟩,⟨⟨Z1365,(R Z7548 u82 82),Z1365,Z1365⟩,(R u121 Z2949 121),Z4953,(R Z5596 u100 100)⟩,⟨Z1820,Z3534,(R Z5228 u112 112),(R Z5698 u100 100)⟩,⟨Z2236,Z3806,(R Z5348 u90 90),(R (R Z6891 u70 70) u74 74)⟩⟩,⟨⟨⟨(R (R (R (R Z964 u67 67) u81 81) u84 84) u87 87),(R Z7308 u82 82),(R (R (R (R Z964 u67 67) u81 81) u84 84) u87 87),(R (R (R (R Z964 u67 67) u81 81) u84 84) u87 87)⟩,(R u116 Z2647 116),(R Z4836 u76 76),(R Z5489 u112 112)⟩,⟨⟨Z1404,(R Z7623 u104 104),Z1404,Z1404⟩,(R u57 Z3032 57),Z4986,Z5621⟩,⟨Z1928,Z3613,(R Z5252 u100 100),Z5756⟩,⟨Z2255,Z3862,(R Z5374 u90 90),(R (R Z6936 u70 70) u80 80)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z6949 u70 70) u82 82),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,Z2260,Z3875,(R Z5380 u90 90)⟩,⟨⟨(R u20 Z981 20),(R (R Z7405 u80 80) u82 82),(R u20 Z981 20),(R u20 Z981 20)⟩,(R u120 (R u116 Z2697 116) 120),(R (R Z4843 u76 76) u100 100),Z5504⟩,⟨⟨(R u20 Z1409 20),(R Z7639 u88 88),(R u20 Z1409 20),(R u20 Z1409 20)⟩,(R u121 Z3047 121),(R Z4993 u100 100),Z5628⟩,⟨(R (R Z1950 u46 46) u54 54),Z3645,Z5263,(R Z5768 u112 112)⟩⟩,⟨⟨⟨(R (R (R (R Z541 u67 67) u73 73) u76 76) u79 79),(R (R Z7060 u74 74) u98 98),(R (R (R (R Z541 u67 67) u73 73) u76 76) u79 79),(R (R (R (R Z541 u67 67) u73 73) u76 76) u79 79)⟩,Z2336,(R (R Z4768 u76 76) u90 90),(R Z5406 u90 90)⟩,⟨⟨Z1088,(R Z7489 u82 82),Z1088,Z1088⟩,(R u126 (R u120 Z2800 120) 126),(R Z4881 u76 76),(R Z5527 u100 100)⟩,⟨(R u95 Z1487 95),(R u64 (R u62 Z3276 62) 64),Z5030,(R Z5657 u100 100)⟩,⟨(R (R Z2055 u8 8) u56 56),Z3713,Z5301,Z5809⟩⟩,⟨⟨⟨(R (R (R Z651 u69 69) u73 73) u79 79),(R Z7100 u74 74),(R (R (R Z651 u69 69) u73 73) u79 79),(R (R (R Z651 u69 69) u73 73) u79 79)⟩,(R u127 Z2439 127),(R (R (R Z4792 u76 76) u90 90) u112 112),Z5439⟩,⟨⟨(R u57 Z1239 57),(R Z7524 u82 82),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u127 (R u120 Z2856 120) 127),Z4935,Z5575⟩,⟨Z1729,Z3425,(R (R Z5201 u90 90) u112 112),(R Z5681 u100 100)⟩,⟨(R (R Z2188 u74 74) u98 98),Z3778,(R Z5335 u90 90),(R (R Z6030 u70 70) u74 74)⟩⟩,⟨⟨⟨(R u7 Z716 7),(R (R Z7243 u88 88) u104 104),(R u7 Z716 7),(R u7 Z716 7)⟩,(R (R Z2584 u52 52) u58 58),(R Z4821 u76 76),Z5468⟩,⟨⟨Z1391,(R Z7578 u88 88),Z1391,Z1391⟩,(R u121 Z2961 121),Z4958,Z5602⟩,⟨Z1871,Z3568,Z5239,Z5720⟩,⟨Z2244,Z3830,(R (R Z5355 u90 90) u100 100),(R (R Z6897 u70 70) u74 74)⟩⟩⟩,⟨⟨⟨⟨Z267,(R Z6961 u70 70),Z267,Z267⟩,(R (R Z2289 u100 100) u112 112),(R Z4507 u100 100),(R Z5386 u90 90)⟩,⟨⟨Z1023,(R (R (R Z7436 u80 80) u88 88) u98 98),Z1023,Z1023⟩,Z2735,(R Z4859 u76 76),Z5513⟩,⟨⟨(R u20 Z1414 20),(R Z7742 u98 98),(R u20 Z1414 20),(R u20 Z1414 20)⟩,(R u127 (R u121 Z3057 121) 127),(R Z4997 u100 100),(R Z5634 u112 112)⟩,⟨(R (R Z1975 u70 70) u98 98),Z3661,Z5273,Z5775⟩⟩,⟨⟨⟨Z550,(R (R (R Z7068 u74 74) u80 80) u82 82),Z550,Z550⟩,(R Z2347 u125 125),(R Z4776 u76 76),(R Z5419 u100 100)⟩,⟨⟨(R (R (R Z1124 u82 82) u88 88) u94 94),(R (R Z7504 u82 82) u98 98),(R (R (R Z1124 u82 82) u88 88) u94 94),(R (R (R Z1124 u82 82) u88 88) u94 94)⟩,(R u126 (R u120 Z2809 120) 126),(R Z4890 u76 76),Z5537⟩,⟨(R u127 (R u95 Z1586 95) 127),Z3326,(R Z5037 u112 112),(R Z5663 u100 100)⟩,⟨(R u57 Z2095 57),Z3722,(R (R Z5315 u90 90) u100 100),Z5826⟩⟩,⟨⟨⟨Z657,(R Z7167 u74 74),Z657,Z657⟩,(R u64 Z2471 64),(R (R Z4797 u76 76) u90 90),(R Z5445 u100 100)⟩,⟨⟨(R (R Z1310 u30 30) u58 58),(R Z7528 u82 82),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,(R u57 Z2939 57),(R (R Z4940 u90 90) u100 100),(R Z5588 u100 100)⟩,⟨Z1788,Z3454,Z5209,(R (R Z5687 u100 100) u112 112)⟩,⟨Z2207,Z3784,(R Z5341 u90 90),(R (R Z6884 u70 70) u74 74)⟩⟩,⟨⟨⟨Z777,Z7287,Z777,Z777⟩,Z2613,(R Z4828 u76 76),(R Z5474 u112 112)⟩,⟨⟨Z1397,(R Z7592 u104 104),Z1397,Z1397⟩,(R u126 (R u121 Z2992 121) 126),Z4964,(R Z5610 u112 112)⟩,⟨(R (R (R Z1919 u69 69) u97 97) u103 103),Z3574,Z5243,(R Z5732 u112 112)⟩,⟨Z2248,Z3840,(R (R Z5359 u90 90) u100 100),(R Z6905 u70 70)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z398 1),(R (R Z6982 u70 70) u88 88),(R u1 Z398 1),(R u1 Z398 1)⟩,Z2295,(R Z4738 u76 76),(R Z5392 u90 90)⟩,⟨⟨(R (R (R Z1072 u69 69) u81 81) u87 87),(R (R Z7445 u80 80) u98 98),(R (R (R Z1072 u69 69) u81 81) u87 87),(R (R (R Z1072 u69 69) u81 81) u87 87)⟩,(R (R Z2744 u54 54) u61 61),(R Z4863 u76 76),Z5517⟩,⟨⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R Z7808 u98 98) u104 104),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,(R u116 Z3117 116),Z5013,Z5641⟩,⟨(R u7 Z1986 7),Z3689,Z5283,Z5784⟩⟩,⟨⟨⟨(R Z570 u4 4),(R (R (R Z7077 u74 74) u80 80) u104 104),(R Z570 u4 4),(R Z570 u4 4)⟩,(R u126 Z2391 126),(R (R Z4784 u76 76) u90 90),(R Z5431 u100 100)⟩,⟨⟨(R u7 Z1135 7),(R Z7508 u82 82),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u126 Z2816 126),(R Z4921 u90 90),(R Z5552 u112 112)⟩,⟨(R (R Z1627 u30 30) u31 31),Z3373,Z5047,(R Z5667 u100 100)⟩,⟨Z2136,Z3738,(R Z5319 u90 90),(R Z5839 u112 112)⟩⟩,⟨⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z7204 u82 82) u88 88),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,(R u57 Z2509 57),(R Z4803 u76 76),(R Z5449 u100 100)⟩,⟨⟨(R (R Z1314 u30 30) u58 58),(R (R (R Z7541 u82 82) u98 98) u104 104),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,(R u57 Z2946 57),(R Z4947 u90 90),(R Z5592 u100 100)⟩,⟨(R (R (R Z1816 u67 67) u100 100) u103 103),Z3515,(R Z5215 u112 112),(R Z5693 u100 100)⟩,⟨Z2222,Z3801,(R (R Z5345 u90 90) u112 112),(R (R Z6888 u70 70) u74 74)⟩⟩,⟨⟨⟨(R u20 Z879 20),(R (R Z7302 u80 80) u104 104),(R u20 Z879 20),(R u20 Z879 20)⟩,(R u116 Z2642 116),(R Z4832 u76 76),Z5482⟩,⟨⟨Z1401,(R Z7606 u98 98),Z1401,Z1401⟩,(R u57 Z3020 57),Z4981,(R Z5618 u112 112)⟩,⟨(R (R (R Z1923 u69 69) u97 97) u103 103),Z3594,(R Z5249 u100 100),Z5738⟩,⟨Z2252,Z3859,(R Z5368 u90 90),(R (R Z6927 u70 70) u104 104)⟩⟩⟩,⟨⟨⟨⟨Z459,(R (R Z6996 u70 70) u104 104),Z459,Z459⟩,(R (R Z2319 u46 46) u61 61),(R (R Z4744 u76 76) u112 112),(R (R Z5398 u90 90) u112 112)⟩,⟨⟨Z1076,(R (R Z7462 u80 80) u98 98),Z1076,Z1076⟩,(R Z2766 u125 125),(R Z4871 u76 76),(R Z5523 u100 100)⟩,⟨(R (R (R Z1470 u30 30) u31 31) u61 61),(R u126 Z3207 126),Z5019,(R Z5653 u100 100)⟩,⟨Z2041,Z3707,(R Z5292 u112 112),(R Z5800 u112 112)⟩⟩,⟨⟨⟨Z635,(R (R Z7089 u74 74) u82 82),Z635,Z635⟩,Z2401,(R (R Z4788 u76 76) u90 90),Z5435⟩,⟨⟨(R u20 Z1183 20),(R (R Z7516 u82 82) u88 88),(R u20 Z1183 20),(R u20 Z1183 20)⟩,(R Z2848 u56 56),Z4927,(R Z5566 u112 112)⟩,⟨(R u1 Z1672 1),Z3385,(R (R Z5196 u90 90) u100 100),(R Z5674 u100 100)⟩,⟨(R (R Z2162 u46 46) u58 58),Z3757,(R Z5325 u90 90),(R Z5848 u112 112)⟩⟩,⟨⟨⟨(R (R (R (R Z704 u70 70) u74 74) u80 80) u94 94),(R Z7227 u88 88),(R (R (R (R Z704 u70 70) u74 74) u80 80) u94 94),(R (R (R (R Z704 u70 70) u74 74) u80 80) u94 94)⟩,(R u121 Z2544 121),(R Z4813 u76 76),Z5458⟩,⟨⟨(R u95 Z1368 95),(R (R Z7557 u82 82) u104 104),(R u95 Z1368 95),(R u95 Z1368 95)⟩,(R u121 Z2951 121),(R Z4954 u100 100),Z5598⟩,⟨Z1823,Z3550,Z5233,(R Z5700 u100 100)⟩,⟨Z2239,Z3809,(R Z5350 u90 90),(R (R (R Z6893 u70 70) u74 74) u98 98)⟩⟩,⟨⟨⟨(R (R (R (R Z966 u67 67) u81 81) u84 84) u87 87),(R Z7310 u82 82),(R (R (R (R Z966 u67 67) u81 81) u84 84) u87 87),(R (R (R (R Z966 u67 67) u81 81) u84 84) u87 87)⟩,(R u116 Z2649 116),(R (R Z4838 u76 76) u100 100),(R Z5490 u112 112)⟩,⟨⟨(R u20 Z1405 20),Z7627,(R u20 Z1405 20),(R u20 Z1405 20)⟩,(R u57 Z3033 57),Z4987,Z5623⟩,⟨Z1931,Z3615,(R Z5254 u100 100),Z5759⟩,⟨Z2256,Z3863,(R (R Z5375 u90 90) u112 112),(R (R (R Z6938 u70 70) u80 80) u98 98)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16393 ok16393)
