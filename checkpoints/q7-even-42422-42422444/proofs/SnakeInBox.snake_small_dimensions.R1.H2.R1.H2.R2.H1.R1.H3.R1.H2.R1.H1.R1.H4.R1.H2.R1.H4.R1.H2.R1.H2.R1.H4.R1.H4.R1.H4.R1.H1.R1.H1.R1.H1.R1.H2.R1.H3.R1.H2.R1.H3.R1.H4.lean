import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1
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
private def s29473 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 11543085096) (lf 155653) (lf 155653)) (node (lf 102266058326154) (lf 1008918473160097844) (lf 102266058326154) (lf 102266058326154)) (node (lf 14027399313) (lf 828759097586614280) (lf 14027399313) (lf 14027399313)) (node (lf 3326221) (lf 909831590682116158) (lf 3326221) (lf 3326221))) (node (node (lf 147339658502148) (lf 116561118134336) (lf 147339658502148) (lf 147339658502148)) (node (lf 135802102669479) (lf 9150485882748046737466) (lf 135802102669479) (lf 135802102669479)) (node (lf 1794261) (lf 7674737324360576057356) (lf 1794261) (lf 1794261)) (lf 3244369)) (node (node (lf 152835740336151) (lf 1144008871808172072) (lf 152835740336151) (lf 152835740336151)) (node (lf 106115691389089) (lf 9150566957436944203852) (lf 106115691389089) (lf 106115691389089)) (node (lf 16040911015) (lf 7453232285785140805654) (lf 16040911015) (lf 16040911015)) (lf 3506559)) (node (node (lf 1008894837821472912) (lf 94565113954348) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 14027399365) (lf 7453115184498247565320) (lf 14027399365) (lf 14027399365)) (node (lf 958549) (lf 828759099465662500) (lf 958549) (lf 958549)) (lf 1117004867103031372))) (node (node (node (lf 1335443) (lf 100067101294636) (lf 1335443) (lf 1335443)) (node (lf 96768634470540) (lf 119853881704500) (lf 96768634470540) (lf 96768634470540)) (node (lf 1531287650685304900) (lf 7305793433487435923464) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 3211553) (lf 8781587035567761784900) (lf 3211553) (lf 3211553))) (node (node (lf 1302667) (lf 116561923440716) (lf 1302667) (lf 1302667)) (node (lf 136352328261814) (lf 9372062984415078187066) (lf 136352328261814) (lf 136352328261814)) (node (lf 17114587295) (lf 6272631656766815633428) (lf 17114587295) (lf 17114587295)) (lf 3277151)) (node (node (lf 88520954929289) (lf 864793387331960872) (lf 88520954929289) (lf 88520954929289)) (node (lf 13624729795) (lf 1008922871877861460) (lf 13624729795) (lf 13624729795)) (node (lf 59930565173291) (lf 7674737329858134196246) (lf 59930565173291) (lf 59930565173291)) (lf 13691314252)) (node (node (lf 15235080355) (lf 8486421102795223040044) (lf 15235080355) (lf 15235080355)) (node (lf 927853687049044106) (lf 5682272789415183171592) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 16577781943) (lf 7674737337554715590692) (lf 16577781943) (lf 16577781943)) (lf 10200973336))) (node (node (node (lf 10000343173) (lf 13422362676) (lf 10000343173) (lf 10000343173)) (node (lf 35737416605737) (lf 1144050653250650164) (lf 35737416605737) (lf 35737416605737)) (node (lf 14967005335) (lf 6272559594774731063308) (lf 14967005335) (lf 14967005335)) (lf 3522869)) (node (node (lf 7674638256168252833928) (lf 125358956118106) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 855786745484361882) (lf 9371981922920320254016) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1859683) (lf 8781442893991406600212) (lf 1859683) (lf 1859683)) (lf 3391851)) (node (node (lf 155035032051730) (lf 1026932871938015272) (lf 155035032051730) (lf 155035032051730)) (node (lf 125907840311491) (lf 1035947768177016922) (lf 125907840311491) (lf 125907840311491)) (node (lf 7449960551) (lf 7305649331493499338784) (lf 7449960551) (lf 7449960551)) (lf 9328558120)) (node (node (lf 1026915284114751620) (lf 8486529189186280128556) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 114912724082829) (lf 6493974564656153624584) (lf 114912724082829) (lf 114912724082829)) (node (lf 14093884496544902529118) (lf 999900283486847014) (lf 14093884496544902529118) (lf 14093884496544902529118)) (lf 774702702281457688))) (node (node (node (lf 40134926082057) (lf 123157516910646) (lf 40134926082057) (lf 40134926082057)) (node (lf 837769598262853778) (lf 8412670160794827784246) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 52232909840411) (lf 7305631306099873546252) (lf 52232909840411) (lf 52232909840411)) (lf 3227973)) (node (node (lf 1220629) (lf 139653412798566) (lf 1220629) (lf 1220629)) (node (lf 105015911309471) (lf 9150620998433449492552) (lf 105015911309471) (lf 105015911309471)) (node (lf 13134604257418382180388) (lf 6272586621870053474326) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3506553)) (node (node (lf 12819095703) (lf 1035953265466703912) (lf 12819095703) (lf 12819095703)) (node (lf 179227241013314) (lf 9372063007504822370404) (lf 179227241013314) (lf 179227241013314)) (node (lf 1007715) (lf 909828290536620064) (lf 1007715) (lf 1007715)) (lf 126453166161972)) (node (node (lf 126456052375686) (lf 918839882200645684) (lf 126456052375686) (lf 126456052375686)) (node (lf 14966972615) (lf 8191093033839028895752) (lf 14966972615) (lf 14966972615)) (node (lf 3252619) (lf 7453340383171314171946) (lf 3252619) (lf 3252619)) (lf 9150485864056349065240)))) (node (node (node (node (lf 1161964990027153412) (lf 12885426216) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 59926672416811) (lf 1117004865827602484) (lf 59926672416811) (lf 59926672416811)) (node (lf 6107603027) (lf 7453277314084833198088) (lf 6107603027) (lf 6107603027)) (node (lf 3162391) (lf 936856486981271620) (lf 3162391) (lf 3162391))) (node (node (lf 112709673787525) (lf 126456722931776) (lf 112709673787525) (lf 112709673787525)) (node (lf 135802505322663) (lf 918836585679126586) (lf 135802505322663) (lf 135802505322663)) (node (lf 1745101) (lf 6493929535256949604372) (lf 1745101) (lf 1745101)) (lf 3391829)) (node (node (lf 12282175639) (lf 109955995041832) (lf 12282175639) (lf 12282175639)) (node (lf 106115624272032) (lf 9150593979034708475980) (lf 106115624272032) (lf 106115624272032)) (node (lf 131407143526599) (lf 7231916392896497319958) (lf 131407143526599) (lf 131407143526599)) (lf 918817895927611416)) (node (node (lf 1008911880453030032) (lf 7822239236948668891180) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 13490495625) (lf 5534689829625983565832) (lf 13490495625) (lf 13490495625)) (node (lf 8121147495) (lf 855785095276511268) (lf 8121147495) (lf 8121147495)) (lf 1035947770123173978))) (node (node (node (lf 1089541) (lf 112161729380396) (lf 1089541) (lf 1089541)) (node (lf 401447) (lf 123152416636980) (lf 401447) (lf 401447)) (node (lf 1745093) (lf 8781532959386884407304) (lf 1745093) (lf 1745093)) (lf 3195173)) (node (node (lf 1695903) (lf 126457528238156) (lf 1695903) (lf 1695903)) (node (lf 1531963) (lf 918839884214009920) (lf 1531963) (lf 1531963)) (node (lf 193520556818512) (lf 6494001592850987663380) (lf 193520556818512) (lf 193520556818512)) (lf 3490145)) (node (node (lf 10268893321) (lf 102261695397928) (lf 10268893321) (lf 10268893321)) (node (lf 15235375299) (lf 9150611997831264501844) (lf 15235375299) (lf 15235375299)) (node (lf 109412288176133265261609002) (lf 828750302701420570) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 14630838362)) (node (node (lf 1351717) (lf 8043735273822407524396) (lf 1351717) (lf 1351717)) (node (lf 1679437) (lf 828744803935240200) (lf 1679437) (lf 1679437)) (node (lf 206716307161204) (lf 828755801064947750) (lf 206716307161204) (lf 206716307161204)) (lf 109961363914776))) (node (node (node (lf 11074117765) (lf 15033172020) (lf 11074117765) (lf 11074117765)) (node (lf 12953460881) (lf 7527136373262611120182) (lf 12953460881) (lf 12953460881)) (node (lf 2040021) (lf 7231790286609372577804) (lf 2040021) (lf 2040021)) (lf 3522871)) (node (node (lf 1812127763) (lf 139652607492186) (lf 1812127763) (lf 1812127763)) (node (lf 69823350956091) (lf 8486421118188385828936) (lf 69823350956091) (lf 69823350956091)) (node (lf 15504023779) (lf 936849887495585812) (lf 15504023779) (lf 15504023779)) (lf 3285391)) (node (node (lf 837756402512576650) (lf 1144026463994478632) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 125908377182341) (lf 9372063002007264231514) (lf 125908377182341) (lf 125908377182341)) (node (lf 17114718415) (lf 7231871362397781671968) (lf 17114718415) (lf 17114718415)) (lf 116557561364520)) (node (node (lf 1368103) (lf 1116987273641803820) (lf 1368103) (lf 1368103)) (node (lf 14027432133) (lf 7305631303900850290696) (lf 14027432133) (lf 14027432133)) (node (lf 140204310388959) (lf 7453367402570055188518) (lf 140204310388959) (lf 140204310388959)) (lf 900803493190074392))) (node (node (node (lf 1188989886728962057) (lf 136351656640566) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 1387172460461588500) (lf 9371900852629469298742) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 12765696388194831515674) (lf 8191093036038052151308) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3227975)) (node (node (lf 10182836929063844724740) (lf 94561490010152) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 864796144299327646) (lf 9372062992111659581512) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 15369543845) (lf 828750302432985110) (lf 15369543845) (lf 15369543845)) (lf 3375485)) (node (node (lf 1318945) (lf 136347495776296) (lf 1318945) (lf 1318945)) (node (lf 44535120453701) (lf 882786899080019988) (lf 44535120453701) (lf 44535120453701)) (node (lf 811059) (lf 7674728328156437577760) (lf 811059) (lf 811059)) (lf 864793392365174842)) (node (node (lf 26940786663433) (lf 1035933474257109044) (lf 26940786663433) (lf 26940786663433)) (node (lf 53331750395977) (lf 7010510420318724866056) (lf 53331750395977) (lf 53331750395977)) (node (lf 3514795) (lf 882806693846089776) (lf 3514795) (lf 3514795)) (lf 9371864807339775852568)))) (node (node (node (node (lf 1335429) (lf 14630469672) (lf 1335429) (lf 1335429)) (node (lf 59926403915789) (lf 1026937269984591924) (lf 59926403915789) (lf 59926403915789)) (node (lf 1745107) (lf 882806691161735176) (lf 1745107) (lf 1745107)) (node (lf 3326231) (lf 999907981276201030) (lf 3326231) (lf 3326231))) (node (node (lf 918813498284261508) (lf 112163608428616) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 9076653869361651925142) (lf 8486484160886587736122) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 192420978090074) (lf 8191029990041315360788) (lf 192420978090074) (lf 192420978090074)) (lf 3539285)) (node (node (lf 1253401) (lf 125351036878888) (lf 1253401) (lf 1253401)) (node (lf 1597507) (lf 1035940071595622476) (lf 1597507) (lf 1597507)) (node (lf 2040039) (lf 891813891356016662) (lf 2040039) (lf 2040039)) (lf 11543863340)) (node (node (lf 3422871587) (lf 8412553061706957799468) (lf 3422871587) (lf 3422871587)) (node (lf 1646729) (lf 828743704423596040) (lf 1646729) (lf 1646729)) (node (lf 7986798647) (lf 936849888569327652) (lf 7986798647) (lf 7986798647)) (lf 1035953267949748324))) (node (node (node (lf 4630585349) (lf 125355869110316) (lf 4630585349) (lf 4630585349)) (node (lf 516139) (lf 125351439925300) (lf 516139) (lf 516139)) (node (lf 1728711) (lf 7674755336560062316552) (lf 1728711) (lf 1728711)) (lf 3440941)) (node (node (lf 11879456909) (lf 119860995244116) (lf 11879456909) (lf 11879456909)) (node (lf 105015911276715) (lf 8486457142587358347328) (lf 105015911276715) (lf 105015911276715)) (node (lf 15101321425) (lf 7674593213570546450452) (lf 15101321425) (lf 15101321425)) (lf 3424613)) (node (node (lf 10268876937) (lf 1026926274868150312) (lf 10268876937) (lf 10268876937)) (node (lf 46734143692867) (lf 9371981933915436531796) (lf 46734143692867) (lf 46734143692867)) (node (lf 7315742821) (lf 7453250302382673575962) (lf 7315742821) (lf 7315742821)) (lf 15301927012)) (node (node (lf 29139809902597) (lf 954857686116761644) (lf 29139809902597) (lf 29139809902597)) (node (lf 59928820162629) (lf 8191029983444245594120) (lf 59928820162629) (lf 59928820162629)) (node (lf 1040507) (lf 7231916401692590342182) (lf 1040507) (lf 1040507)) (lf 125354526933016))) (node (node (node (lf 13221798021) (lf 16643981364) (lf 13221798021) (lf 13221798021)) (node (lf 3959857203) (lf 9150449851752004452406) (lf 3959857203) (lf 3959857203)) (node (lf 1843353) (lf 8191020978444014092300) (lf 1843353) (lf 1843353)) (lf 3350935)) (node (node (lf 12013707411) (lf 136354475212896) (lf 12013707411) (lf 12013707411)) (node (lf 69823216705591) (lf 954873079279550536) (lf 69823216705591) (lf 69823216705591)) (node (lf 15504007331) (lf 7305793440084505690132) (lf 15504007331) (lf 15504007331)) (lf 3424627)) (node (node (lf 8043618172539877081226) (lf 1117009263874179112) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 8412670170696942895236) (lf 9150621011627589025888) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1958065) (lf 7305676353091263610912) (lf 1958065) (lf 1958065)) (lf 918828891312324652)) (node (node (lf 56628540153895) (lf 1035927976698888244) (lf 56628540153895) (lf 56628540153895)) (node (lf 936861435992506508) (lf 6125057697579801018376) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 140204243271870) (lf 7674737338654227218470) (lf 140204243271870) (lf 140204243271870)) (lf 837753100688637976))) (node (node (node (lf 900803497552822404) (lf 119859250413626) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 11437512784544503578646) (lf 1026920777712959542) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14698569931) (lf 828755799320117260) (lf 14698569931) (lf 14698569931)) (lf 3162443)) (node (node (lf 954846693886673028) (lf 918828887084204072) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1144019321196298398) (lf 8486457149184428113996) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 13208400242012121219142) (lf 7674566193072293806102) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3473789)) (node (node (lf 158336117375009) (lf 837764092583641132) (lf 158336117375009) (lf 158336117375009)) (node (lf 1477224663142137864) (lf 909820591472197674) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 2023635) (lf 828753601907441700) (lf 2023635) (lf 2023635)) (lf 1116994971498381370)) (node (node (lf 1333091880732491784) (lf 918844280247222324) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 184724396580936) (lf 7674593206973476683784) (lf 184724396580936) (lf 184724396580936)) (node (lf 3211529) (lf 7305793455477668479024) (lf 3211529) (lf 3211529)) (lf 9150566928849641881624)))) (node (node (node (node (lf 1597575) (lf 868392) (lf 1597575) (lf 1597575)) (node (lf 95119232770189) (lf 1144030862041055284) (lf 95119232770189) (lf 95119232770189)) (node (lf 14698569923) (lf 1071957875511640072) (lf 14698569923) (lf 14698569923)) (node (lf 3244315) (lf 7674728344649111994430) (lf 3244315) (lf 3244315))) (node (node (lf 1187979) (lf 126457259802696) (lf 1187979) (lf 1187979)) (node (lf 106115288719513) (lf 9150620990736868098106) (lf 106115288719513) (lf 106115288719513)) (node (lf 14967070927) (lf 6493974571253223391252) (lf 14967070927) (lf 14967070927)) (lf 3473755)) (node (node (lf 18143619751945) (lf 954863182198259752) (lf 18143619751945) (lf 18143619751945)) (node (lf 13356277955) (lf 1144026463994724428) (lf 13356277955) (lf 13356277955)) (node (lf 2040009) (lf 7305766419586253045782) (lf 2040009) (lf 2040009)) (lf 12483387450)) (node (node (lf 12013838499) (lf 9150485875051465343020) (lf 12013838499) (lf 12013838499)) (node (lf 1486246156249423938) (lf 7453151213295266594824) (lf 1486246156249423938) (lf 1486246156249423938)) (node (lf 17114783975) (lf 7305793448880598712356) (lf 17114783975) (lf 17114783975)) (lf 136348770959466))) (node (node (node (lf 2483200005) (lf 139649520484396) (lf 2483200005) (lf 2483200005)) (node (lf 909375) (lf 1117019159478976564) (lf 909375) (lf 909375)) (node (lf 1826967) (lf 5682263784414951669772) (lf 1826967) (lf 1826967)) (lf 3391797)) (node (node (lf 14026940553) (lf 14227947604) (lf 14026940553) (lf 14026940553)) (node (lf 104466155454634) (lf 9150593972437638709312) (lf 104466155454634) (lf 104466155454634)) (node (lf 1843409) (lf 7453250299084138692628) (lf 1843409) (lf 1843409)) (lf 3359079)) (node (node (lf 12416458905) (lf 1026930672914726952) (lf 12416458905) (lf 12416458905)) (node (lf 55531042086981) (lf 1008926170412744794) (lf 55531042086981) (lf 55531042086981)) (node (lf 7315693613) (lf 6125057710773940551712) (lf 7315693613) (lf 7315693613)) (lf 1138794)) (node (node (lf 125905692565667) (lf 981879283881033772) (lf 125905692565667) (lf 125905692565667)) (node (lf 12249124496039062568972) (lf 7231817306008113594376) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1007725) (lf 882806693175001126) (lf 1007725) (lf 1007725)) (lf 139648178307096))) (node (node (node (lf 1368199) (lf 109963377180726) (lf 1368199) (lf 1368199)) (node (lf 12282388643) (lf 9150503894947532996662) (lf 12282388643) (lf 12282388643)) (node (lf 15101239449) (lf 7674521151578461880332) (lf 15101239449) (lf 15101239449)) (lf 3522881)) (node (node (lf 14161207443) (lf 136354743648356) (lf 14161207443) (lf 14161207443)) (node (lf 140200686117051) (lf 9150593976835685220424) (lf 140200686117051) (lf 140200686117051)) (node (lf 13134604257418382426180) (lf 7674737328758622568468) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3408249)) (node (node (lf 14966595743) (lf 1144034160575987752) (lf 14966595743) (lf 14966595743)) (node (lf 56629748359235) (lf 9372063005305799114848) (lf 56629748359235) (lf 56629748359235)) (node (lf 1007735) (lf 7305703374689027883040) (lf 1007735) (lf 1007735)) (lf 105562444922932)) (node (node (lf 127005875298467) (lf 1026922976333217844) (lf 127005875298467) (lf 127005875298467)) (node (lf 16040730831) (lf 7231862342004387381256) (lf 16040730831) (lf 16040730831)) (node (lf 3162371) (lf 8781559997477323096102) (lf 3162371) (lf 3162371)) (lf 7822320290746845429784))) (node (node (node (lf 1400971) (lf 12483117114) (lf 1400971) (lf 1400971)) (node (lf 101717107957911) (lf 9372062982216054931510) (lf 101717107957911) (lf 101717107957911)) (node (lf 122610245001371) (lf 882806691430170636) (lf 122610245001371) (lf 122610245001371)) (lf 3457357)) (node (node (lf 116558434312324) (lf 1026915279751708712) (lf 116558434312324) (lf 116558434312324)) (node (lf 175926223028256) (lf 8265123241897275113548) (lf 175926223028256) (lf 175926223028256)) (node (lf 15504007367) (lf 7674584207470803320854) (lf 15504007367) (lf 15504007367)) (lf 3383707)) (node (node (lf 106113677861009) (lf 981879282806980652) (lf 106113677861009) (lf 106113677861009)) (node (lf 114912455614601) (lf 6124949611188743929864) (lf 114912455614601) (lf 114912455614601)) (node (lf 1728691) (lf 828755800930730020) (lf 1728691) (lf 1728691)) (lf 918844284475113544)) (node (node (lf 102815948431523) (lf 1117002666804314164) (lf 102815948431523) (lf 102815948431523)) (node (lf 14027432137) (lf 828755799051681800) (lf 14027432137) (lf 14027432137)) (node (lf 3178765) (lf 7674737344151785357360) (lf 3178765) (lf 3178765)) (lf 9371972893730832941080))))) (node (node (node (node (node (lf 548869) (lf 426024) (lf 548869) (lf 548869)) (node (lf 1417261) (lf 1026932871938015284) (lf 1417261) (lf 1417261)) (node (lf 15101206673) (lf 7010555456314998652936) (lf 15101206673) (lf 15101206673)) (node (lf 3178773) (lf 936853188446388286) (lf 3178773) (lf 3178773))) (node (node (lf 1207006484530044932) (lf 119859653066816) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 105015642841255) (lf 7822338323837052616762) (lf 105015642841255) (lf 105015642841255)) (node (lf 1794253) (lf 5682272796012252938260) (lf 1794253) (lf 1794253)) (lf 3260753)) (node (node (lf 152835740327954) (lf 100059182432296) (lf 152835740327954) (lf 152835740327954)) (node (lf 106115691323553) (lf 8412724216084984234060) (lf 106115691323553) (lf 106115691323553)) (node (lf 16577781959) (lf 7674593214670058078230) (lf 16577781959) (lf 16577781959)) (lf 3539327)) (node (node (lf 1008911880453079192) (lf 1116987273641361452) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 114912455598217) (lf 7674476113383164837896) (lf 114912455598217) (lf 114912455598217)) (node (lf 958517) (lf 7231916400593078714404) (lf 958517) (lf 958517)) (lf 1035944471588290644))) (node (node (node (lf 1597587) (lf 102266124582956) (lf 1597587) (lf 1597587)) (node (lf 95119165653132) (lf 1117012562409111604) (lf 95119165653132) (lf 95119165653132)) (node (lf 1531287650685304852) (lf 7453367386077380771848) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 3244321) (lf 8781650085962545086532) (lf 3244321) (lf 3244321))) (node (node (lf 1695883) (lf 119860458373196) (lf 1695883) (lf 1695883)) (node (lf 136351858475160) (lf 9150485886046581620800) (lf 136351858475160) (lf 136351858475160)) (node (lf 9371954918371161129118) (lf 6493992585651732906004) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3342687)) (node (node (lf 101715631349911) (lf 918836583665713192) (lf 101715631349911) (lf 101715631349911)) (node (lf 14161600707) (lf 9150593983432754987092) (lf 14161600707) (lf 14161600707)) (node (lf 61030076801099) (lf 8191246163922941165590) (lf 61030076801099) (lf 61030076801099)) (lf 13691347020)) (node (node (lf 12013887651) (lf 918828889097732140) (lf 12013887651) (lf 12013887651)) (node (lf 981897982156300426) (lf 5903633718300100444168) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 2023607) (lf 8191246171619522560036) (lf 2023607) (lf 2023607)) (lf 100065759117336))) (node (node (node (lf 11074084997) (lf 13690830900) (lf 11074084997) (lf 11074084997)) (node (lf 106114751766673) (lf 7527109351664846848054) (lf 106114751766673) (lf 106114751766673)) (node (lf 1108007568218308758) (lf 6493920523659648335884) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 3359031)) (node (node (lf 1204243) (lf 126458467762266) (lf 1204243) (lf 1204243)) (node (lf 1564735) (lf 1116998268758081600) (lf 1564735) (lf 1564735)) (node (lf 6913040483) (lf 855785094202769428) (lf 6913040483) (lf 6913040483)) (lf 3441003)) (node (node (lf 155037179535378) (lf 1035940071326973992) (lf 155037179535378) (lf 155037179535378)) (node (lf 125908377182403) (lf 9150621008329054142554) (lf 125908377182403) (lf 125908377182403)) (node (lf 8523735147) (lf 7674584212968361459744) (lf 8523735147) (lf 8523735147)) (lf 100064618266664)) (node (node (lf 125355399856260) (lf 1026915280154820652) (lf 125355399856260) (lf 125355399856260)) (node (lf 13758980293) (lf 828750301493461000) (lf 13758980293) (lf 13758980293)) (node (lf 14093884496544902529086) (lf 1071957877524906022) (lf 14093884496544902529086) (lf 14093884496544902529086)) (lf 8264916047727113371672))) (node (node (node (lf 1188972293469052932) (lf 125356540198966) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 1387172460461703204) (lf 8486457137089800208438) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 12765696389844703002698) (lf 7453205258689818394636) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3342661)) (node (node (lf 46732801122323) (lf 16643981418) (lf 46732801122323) (lf 46732801122323)) (node (lf 140200551866551) (lf 9371981927318366765128) (lf 140200551866551) (lf 140200551866551)) (node (lf 15369789637) (lf 7305604289999667413014) (lf 15369789637) (lf 15369789637)) (lf 3539321)) (node (node (lf 14966579351) (lf 1117018059967332392) (lf 14966579351) (lf 14966579351)) (node (lf 15503843527) (lf 1144040757645885542) (lf 15503843527) (lf 15503843527)) (node (lf 1007699) (lf 936849888300892192) (lf 1007699) (lf 1007699)) (lf 136348770959412)) (node (node (lf 1035927981061849222) (lf 954868679756480564) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 16040714439) (lf 6272640657369000624136) (lf 16040714439) (lf 16040714439)) (node (lf 3260675) (lf 7453367404769078444074) (lf 3260675) (lf 3260675)) (lf 7822338305145354944536)))) (node (node (node (node (lf 1106053) (lf 13422362664) (lf 1106053) (lf 1106053)) (node (lf 24741897609229) (lf 1144026463994478644) (lf 24741897609229) (lf 24741897609229)) (node (lf 5704933443) (lf 7674638242969750470664) (lf 5704933443) (lf 5704933443)) (node (lf 3211543) (lf 1071964475802632260) (lf 3211543) (lf 3211543))) (node (node (lf 112711552868493) (lf 12885770304) (lf 112711552868493) (lf 112711552868493)) (node (lf 135802505322647) (lf 9150503897146556252218) (lf 135802505322647) (lf 135802505322647)) (node (lf 123159933780172) (lf 828744804740546580) (lf 123159933780172) (lf 123159933780172)) (lf 3424597)) (node (node (lf 12282159251) (lf 112155286732840) (lf 12282159251) (lf 12282159251)) (node (lf 106115624206496) (lf 1026932872340865100) (lf 106115624206496) (lf 106115624206496)) (node (lf 131407143297191) (lf 7305703369191469744150) (lf 131407143297191) (lf 131407143297191)) (lf 1116976279800709144)) (node (node (lf 2617548835) (lf 8412535047308448284716) (lf 2617548835) (lf 2617548835)) (node (lf 1712329) (lf 5903624711100845686792) (lf 1712329) (lf 1712329)) (node (lf 8121147447) (lf 882806693040783396) (lf 8121147447) (lf 8121147447)) (lf 1117012563684425818))) (node (node (node (lf 872488965) (lf 116559775957036) (lf 872488965) (lf 872488965)) (node (lf 516145) (lf 1117015860944044084) (lf 516145) (lf 516145)) (node (lf 1745045) (lf 7453376393276635529224) (lf 1745045) (lf 1745045)) (lf 3408169)) (node (node (lf 927828394321723526) (lf 13691076684) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 34638576050203) (lf 9150503900445091135552) (lf 34638576050203) (lf 34638576050203)) (node (lf 193520556818464) (lf 828753600833699860) (lf 193520556818464) (lf 193520556818464)) (lf 3514795)) (node (node (lf 12416393367) (lf 1116994970222805032) (lf 12416393367) (lf 12416393367)) (node (lf 8338874188302428700867) (lf 9371972926716181774420) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 109412288176133265261412394) (lf 828752501724708890) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 14630871130)) (node (node (lf 29139809902627) (lf 8265096202707324796972) (lf 29139809902627) (lf 29139809902627)) (node (lf 44535388921925) (lf 7231799291609604079624) (lf 44535388921925) (lf 44535388921925)) (node (lf 206716307161204) (lf 7453250308979743342630) (lf 206716307161204) (lf 206716307161204)) (lf 112160387203096))) (node (node (node (lf 13221601413) (lf 15301640244) (lf 13221601413) (lf 13221601413)) (node (lf 105564995944592) (lf 7822284278442500816950) (lf 105564995944592) (lf 105564995944592)) (node (lf 1745049) (lf 7305577262904345001996) (lf 1745049) (lf 1745049)) (lf 3359035)) (node (node (lf 5570256915) (lf 125359358771296) (lf 5570256915) (lf 5570256915)) (node (lf 4362592311) (lf 918844282260521032) (lf 4362592311) (lf 4362592311)) (node (lf 15369789635) (lf 999900282278887444) (lf 15369789635) (lf 15369789635)) (lf 3482023)) (node (node (lf 981871590588432522) (lf 1026937269984591912) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 8412670172896167502018) (lf 1026943867457142880) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 140203773452495) (lf 7305658338692754096160) (lf 140203773452495) (lf 140203773452495)) (lf 125353654517800)) (node (node (lf 30239321546787) (lf 1144008871808679980) (lf 30239321546787) (lf 30239321546787)) (node (lf 114912724033677) (lf 7453205256490795139080) (lf 114912724033677) (lf 114912724033677)) (node (lf 140204310388927) (lf 7674728331454972461094) (lf 140204310388927) (lf 140204310388927)) (lf 1026904284635496472))) (node (node (node (lf 684626317392527492) (lf 139650191573046) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1499191) (lf 9150566945342316298294) (lf 1499191) (lf 1499191)) (node (lf 14967070931) (lf 828753600296828940) (lf 14967070931) (lf 14967070931)) (lf 3260743)) (node (node (lf 10182981044251920580612) (lf 819749693805658152) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1144019871287689398) (lf 8043735291414593568844) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 125909249589412) (lf 7231844335302459260950) (lf 125909249589412) (lf 125909249589412)) (lf 3391869)) (node (node (lf 53330676293657) (lf 139646433312808) (lf 53330676293657) (lf 53330676293657)) (node (lf 40136939708425) (lf 101165808181280) (lf 40136939708425) (lf 40136939708425)) (node (lf 679987) (lf 7674737335355692335136) (lf 679987) (lf 679987)) (lf 981886982677020730)) (node (node (lf 26940786647049) (lf 105560230330420) (lf 26940786647049) (lf 26940786647049)) (node (lf 1513262256791060552) (lf 7231871349203642138632) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 3547567) (lf 891813893100847152) (lf 3547567) (lf 3547567)) (lf 8412670144302153367576)))) (node (node (node (node (lf 1597573) (lf 15033172008) (lf 1597573) (lf 1597573)) (node (lf 11068532859376786292772) (lf 1035944469373550644) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1794259) (lf 891813890416492552) (lf 1794259) (lf 1794259)) (node (lf 3490073) (lf 1071965575314260038) (lf 3490073) (lf 3490073))) (node (node (lf 7527046280383705464964) (lf 116561655005256) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 9076626847213796245654) (lf 981886980462428218) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 192422991364191) (lf 6272586620770541846548) (lf 192422991364191) (lf 192422991364191)) (lf 3359067)) (node (node (lf 18143619768341) (lf 126450682724392) (lf 18143619768341) (lf 18143619768341)) (node (lf 4765294659) (lf 9150621000632472748108) (lf 4765294659) (lf 4765294659)) (node (lf 1892553) (lf 936849887629803542) (lf 1892553) (lf 1892553)) (lf 1105972)) (node (node (lf 6644097059) (lf 837764095804915756) (lf 6644097059) (lf 6644097059)) (node (lf 1663051) (lf 7010429355525432049672) (lf 1663051) (lf 1663051)) (node (lf 17114800375) (lf 999900283352629284) (lf 17114800375) (lf 17114800375)) (lf 1144039659006836836))) (node (node (node (lf 1409392645) (lf 126455380754476) (lf 1409392645) (lf 1409392645)) (node (lf 909355) (lf 1117018059967332404) (lf 909355) (lf 909355)) (node (lf 1728663) (lf 8191291192222633558024) (lf 1728663) (lf 1728663)) (lf 3457325)) (node (node (lf 14026940557) (lf 123159530176596) (lf 14026940557) (lf 14026940557)) (node (lf 105015911276699) (lf 954868681233039424) (lf 105015911276699) (lf 105015911276699)) (node (lf 15101321377) (lf 8781397857995132813332) (lf 15101321377) (lf 15101321377)) (lf 3457381)) (node (node (lf 12416393365) (lf 105560230330408) (lf 12416393365) (lf 12416393365)) (node (lf 46734412161093) (lf 1117009263874359380) (lf 46734412161093) (lf 46734412161093)) (node (lf 7315742797) (lf 891813891624452122) (lf 7315742797) (lf 7315742797)) (lf 15301959780)) (node (node (lf 55528894308389) (lf 9150539918246993887276) (lf 55528894308389) (lf 55528894308389)) (node (lf 44535388872717) (lf 8781325793804024987656) (lf 44535388872717) (lf 44535388872717)) (node (lf 1007723) (lf 7305703377987562766374) (lf 1007723) (lf 1007723)) (lf 126454038577176))) (node (node (node (lf 7231862348606289805445) (lf 17046683700) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 3557187619) (lf 9150485880549023481910) (lf 3557187619) (lf 3557187619)) (node (lf 2040009) (lf 8781316788803793485836) (lf 2040009) (lf 2040009)) (lf 3375425)) (node (node (lf 14161191059) (lf 139653010145376) (lf 14161191059) (lf 14161191059)) (node (lf 8523341879) (lf 9150539933640156676168) (lf 8523341879) (lf 8523341879)) (node (lf 1035953273856082082) (lf 7453367392674450538516) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3473779)) (node (node (lf 10805829787) (lf 1144030862041055272) (lf 10805829787) (lf 10805829787)) (node (lf 8412670172895966150788) (lf 9371981940512506298464) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16040730801) (lf 7453250305681208459296) (lf 16040730801) (lf 16040730801)) (lf 954857688331354156)) (node (node (lf 3691307043) (lf 100062672109620) (lf 3691307043) (lf 3691307043)) (node (lf 14027448523) (lf 6272631650169745866760) (lf 14027448523) (lf 14027448523)) (node (lf 140204243140798) (lf 8191246172719034187814) (lf 140204243140798) (lf 140204243140798)) (lf 7822284261949826400280))) (node (node (node (lf 900803498022609030) (lf 123157785346106) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 11437512780695877238806) (lf 9371981917422762115126) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14698504347) (lf 7453250294686092181516) (lf 14698504347) (lf 14698504347)) (lf 3195211)) (node (node (lf 116558434312338) (lf 954857684640038952) (lf 116558434312338) (lf 116558434312338)) (node (lf 1581121) (lf 954875278302806092) (lf 1581121) (lf 1581121)) (node (lf 13208400242012121219110) (lf 6272631657866327261206) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3506557)) (node (node (lf 1297089473536073752) (lf 864785690750517292) (lf 1297089473536073752) (lf 1297089473536073752)) (node (lf 114912455614661) (lf 5460866824533992112136) (lf 114912455614661) (lf 114912455614661)) (node (lf 2023603) (lf 7231871364596804927524) (lf 2023603) (lf 2023603)) (lf 954868683447631936)) (node (node (lf 1400875) (lf 954873077803057204) (lf 1400875) (lf 1400875)) (node (lf 14027448525) (lf 8191102041038283653128) (lf 14027448525) (lf 14027448525)) (node (lf 3227913) (lf 7453367408067613327408) (lf 3227913) (lf 3227913)) (lf 9371954879332323426328)))) (node (node (node (node (lf 1204363) (lf 16643981352) (lf 1204363) (lf 1204363)) (node (lf 97318390243469) (lf 1008926169741606964) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698569875) (lf 7231979435594699227144) (lf 14698569875) (lf 14698569875)) (node (lf 3277083) (lf 7674737351848366751806) (lf 3277083) (lf 3277083))) (node (node (lf 1187975) (lf 13422641224) (lf 1187975) (lf 1187975)) (node (lf 136902151184567) (lf 9371981919621785370682) (lf 136902151184567) (lf 136902151184567)) (node (lf 17114587355) (lf 828750302298767380) (lf 17114587355) (lf 17114587355)) (lf 3490139)) (node (node (lf 10330320810210796666888) (lf 1026920777309929512) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 13624713411) (lf 9372062994310682837068) (lf 13624713411) (lf 13624713411)) (node (lf 136354878750920) (lf 7305793441184017317910) (lf 136354878750920) (lf 136354878750920)) (lf 12886040640)) (node (node (lf 15235063971) (lf 7822338316140471222316) (lf 15235063971) (lf 15235063971)) (node (lf 1486246157188956235) (lf 7674512142180183867400) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 2089207) (lf 7674728330355460833316) (lf 2089207) (lf 2089207)) (lf 1144050654123114616))) (node (node (node (lf 4630683653) (lf 12214255668) (lf 4630683653) (lf 4630683653)) (node (lf 1450033) (lf 1144040757645852724) (lf 1450033) (lf 1450033)) (node (lf 2023623) (lf 5903624713299868942348) (lf 2023623) (lf 2023623)) (lf 3424565)) (node (node (lf 11879587985) (lf 136353669906516) (lf 11879587985) (lf 11879587985)) (node (lf 104466155454618) (lf 8486529200181396406336) (lf 104466155454618) (lf 104466155454618)) (node (lf 1843361) (lf 828759098391920660) (lf 1843361) (lf 1843361)) (lf 3408231)) (node (node (lf 12416393353) (lf 1117002666804314152) (lf 12416393353) (lf 12416393353)) (node (lf 97926090784102505085681668) (lf 1026940568922259546) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7315497005) (lf 6493992592248802672672) (lf 7315497005) (lf 7315497005)) (lf 16644104312)) (node (node (lf 125905692565637) (lf 8412724198492798189612) (lf 125905692565637) (lf 125905692565637)) (node (lf 12249124497688531337228) (lf 7453178234893030866952) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 208915397509228) (lf 891813892429758502) (lf 208915397509228) (lf 208915397509228)) (lf 774702701744554008))) (node (node (node (lf 1630343) (lf 112162400469046) (lf 1630343) (lf 1630343)) (node (lf 12282388627) (lf 9371864823832450269238) (lf 12282388627) (lf 12282388627)) (node (lf 16711950537) (lf 6051252709085342334988) (lf 16711950537) (lf 16711950537)) (lf 3547567)) (node (node (lf 12013756563) (lf 139653278580836) (lf 12013756563) (lf 12013756563)) (node (lf 106115691372703) (lf 1026930673317609544) (lf 106115691372703) (lf 106115691372703)) (node (lf 13134604257418382426148) (lf 8781541973183208931348) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3424633)) (node (node (lf 10671579287) (lf 1026943867054456872) (lf 10671579287) (lf 10671579287)) (node (lf 179225227747394) (lf 9371981942711529554020) (lf 179225227747394) (lf 179225227747394)) (node (lf 974947) (lf 855785095008075808) (lf 974947) (lf 974947)) (lf 116557561364532)) (node (node (lf 100066766635142) (lf 1035930175722176564) (lf 100066766635142) (lf 100066766635142)) (node (lf 13893198023) (lf 7305649318299359805448) (lf 13893198023) (lf 13893198023)) (node (lf 3187075) (lf 828759099868315690) (lf 3187075) (lf 3187075)) (lf 8043681219631762702360))) (node (node (node (lf 1663115) (lf 136351925076026) (lf 1663115) (lf 1663115)) (node (lf 105015777091751) (lf 8486367067296275890234) (lf 105015777091751) (lf 105015777091751)) (node (lf 120410684874907) (lf 909828289194442764) (lf 120410684874907) (lf 120410684874907)) (lf 3490125)) (node (node (lf 1237015) (lf 1035922479140667432) (lf 1237015) (lf 1237015)) (node (lf 1441187619047604256) (lf 8412697194487219961932) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15504007335) (lf 828753600967917590) (lf 15504007335) (lf 15504007335)) (lf 3408255)) (node (node (lf 123708011454617) (lf 1008900880973856812) (lf 123708011454617) (lf 123708011454617)) (node (lf 1646791) (lf 6493884492663606050824) (lf 1646791) (lf 1646791)) (node (lf 135255098540210) (lf 7010528450110397169700) (lf 135255098540210) (lf 135255098540210)) (lf 109960491778120)) (node (node (lf 94569476931722) (lf 1144024264971190324) (lf 94569476931722) (lf 94569476931722)) (node (lf 15101206733) (lf 7305676339897124077576) (lf 15101206733) (lf 15101206733)) (node (lf 3195149) (lf 7674755358550294872112) (lf 3195149) (lf 3195149)) (lf 1035911484293300248))))) (node (node (node (node (node (lf 286739) (lf 12214255656) (lf 286739) (lf 286739)) (node (lf 26941055131685) (lf 1035940071326974004) (lf 26941055131685) (lf 26941055131685)) (node (lf 8265082710607389065360) (lf 7231916385199915925512) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3195157) (lf 891820490707484740) (lf 3195157) (lf 3195157))) (node (node (lf 147339658756109) (lf 123158187999296) (lf 147339658756109) (lf 147339658756109)) (node (lf 105015642841239) (lf 8043699252721969889338) (lf 105015642841239) (lf 105015642841239)) (node (lf 1843413) (lf 5903633724897170210836) (lf 1843413) (lf 1843413)) (lf 3342673)) (node (node (lf 100615582834835) (lf 102258474123304) (lf 100615582834835) (lf 100615582834835)) (node (lf 106115288670369) (lf 8486511192379956658252) (lf 106115288670369) (lf 106115288670369)) (node (lf 16577781927) (lf 7453250300183650320406) (lf 16577781927) (lf 16577781927)) (lf 10201653272)) (node (node (lf 1008911880453079184) (lf 1144008871808237612) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1646789) (lf 8190984947447971807240) (lf 1646789) (lf 1646789)) (node (lf 2023543) (lf 7305703376888051138596) (lf 2023543) (lf 2023543)) (lf 1035944471856726100))) (node (node (node (lf 1597603) (lf 105564659515436) (lf 1597603) (lf 1597603)) (node (lf 96768634421388) (lf 1026943867054456884) (lf 96768634421388) (lf 96768634421388)) (node (lf 12544308434414017740820) (lf 7674728314962298044424) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3277089) (lf 8191291226307494019142) (lf 3277089) (lf 3277089))) (node (node (lf 1302663) (lf 123158993305676) (lf 1302663) (lf 1302663)) (node (lf 1116998273120780440) (lf 8412634137495366893632) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1843297) (lf 828752501322055700) (lf 1843297) (lf 1843297)) (lf 3408225)) (node (node (lf 10805780631) (lf 981886979388424232) (lf 10805780631) (lf 10805780631)) (node (lf 15235342531) (lf 8486529211176512684116) (lf 15235342531) (lf 15235342531)) (node (lf 61030076604459) (lf 7674755344256643710998) (lf 61030076604459) (lf 61030076604459)) (lf 14228185172)) (node (node (lf 15235113123) (lf 9150503889449974857772) (lf 15235113123) (lf 15235113123)) (node (lf 981896882577490058) (lf 6124994647185017716744) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 2039929) (lf 7674755351953225105444) (lf 2039929) (lf 2039929)) (lf 102264782405656))) (node (node (node (lf 13221568645) (lf 14227767348) (lf 13221568645) (lf 13221568645)) (node (lf 12953460909) (lf 8412553067204515938358) (lf 12953460909) (lf 12953460909)) (node (lf 1843413) (lf 828743704692031500) (lf 1843413) (lf 1843413)) (lf 3408183)) (node (node (lf 1543675923) (lf 14630600794) (lf 1543675923) (lf 1543675923)) (node (lf 35738356244535) (lf 9372062987713613070400) (lf 35738356244535) (lf 35738356244535)) (node (lf 7181475939) (lf 882806691967041556) (lf 7181475939) (lf 7181475939)) (lf 3457387)) (node (node (lf 1270064576834265106) (lf 112157300195368) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 125908377247941) (lf 1117012562409242714) (lf 125908377247941) (lf 125908377247941)) (node (lf 8523735143) (lf 6494001599448057430048) (lf 8523735143) (lf 8523735143)) (lf 100064886702120)) (node (node (lf 1026915284114751620) (lf 9150611975841031946284) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 112713566560397) (lf 7010483398720960593928) (lf 112713566560397) (lf 112713566560397)) (node (lf 14093884496544902398014) (lf 7453340380972290916390) (lf 14093884496544902398014) (lf 14093884496544902398014)) (lf 8412490000317058220056))) (node (node (node (lf 1188989885655097348) (lf 126456051843126) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 1387172460461703188) (lf 954863183674900534) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 12765696389844703002650) (lf 828752500785184780) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3162439)) (node (node (lf 46732801155093) (lf 17046683754) (lf 46732801155093) (lf 46732801155093)) (node (lf 140200551866527) (lf 1117002666804592712) (lf 140200551866527) (lf 140200551866527)) (node (lf 15369789605) (lf 7674539171474529533974) (lf 15369789605) (lf 15369789605)) (lf 3187075)) (node (node (lf 14966841503) (lf 1144039658134208552) (lf 14966841503) (lf 14966841503)) (node (lf 8486430125394151096454) (lf 1144050653250650218) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1007667) (lf 999900283084193824) (lf 1007667) (lf 1007667)) (lf 1026920779927552054)) (node (node (lf 26940786663461) (lf 981890277923356724) (lf 26940786663461) (lf 26940786663461)) (node (lf 16040845519) (lf 6494001586253917896712) (lf 16040845519) (lf 16040845519)) (node (lf 3416479) (lf 7674737340853250474026) (lf 3416479) (lf 3416479)) (lf 8412634115505134338072)))) (node (node (node (node (lf 1138821) (lf 13690830888) (lf 1138821) (lf 1138821)) (node (lf 59926403964965) (lf 981901273039798324) (lf 59926403964965) (lf 59926403964965)) (node (lf 6107586627) (lf 8191147077034557440008) (lf 6107586627) (lf 6107586627)) (node (lf 3227927) (lf 909835988728627270) (lf 3227927) (lf 3227927))) (node (node (lf 112711552835717) (lf 136352327729216) (lf 112711552835717) (lf 112711552835717)) (node (lf 7010591510958326464662) (lf 9371864826031473524794) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1826911) (lf 7305586274501646270484) (lf 1826911) (lf 1826911)) (lf 3473749)) (node (node (lf 12282224791) (lf 119852807651368) (lf 12282224791) (lf 12282224791)) (node (lf 869299194036617376) (lf 9150611993433217990732) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 9076870067985174806694) (lf 855785094336987158) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 1105960)) (node (node (lf 2885984291) (lf 9150404810258172526636) (lf 2885984291) (lf 2885984291)) (node (lf 14027399305) (lf 6124985639985762959368) (lf 14027399305) (lf 14027399305)) (node (lf 8523800679) (lf 891813892295540772) (lf 8523800679) (lf 8523800679)) (lf 1117015861950873696))) (node (node (node (lf 1409359877) (lf 119858310889516) (lf 1409359877) (lf 1409359877)) (node (lf 909361) (lf 1144037459110920244) (lf 909361) (lf 909361)) (node (lf 14295802005) (lf 7674737322161552801800) (lf 14295802005) (lf 14295802005)) (lf 3457321)) (node (node (lf 9731940489) (lf 136353133035596) (lf 9731940489) (lf 9731940489)) (node (lf 11585104751532957909034) (lf 9371864829330008408128) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 193520556703776) (lf 7305658332095684329492) (lf 193520556703776) (lf 193520556703776)) (lf 3375461)) (node (node (lf 10805780629) (lf 1144016568389681192) (lf 10805780629) (lf 10805780629)) (node (lf 1613893) (lf 1035944469642133588) (lf 1613893) (lf 1613893)) (node (lf 109412288167125515646877738) (lf 828753601236353050) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 15033491552)) (node (node (lf 29140078370853) (lf 8412670155297269645356) (lf 29140078370853) (lf 29140078370853)) (node (lf 44535388921869) (lf 7305586267904576503816) (lf 44535388921869) (lf 44535388921869)) (node (lf 25233924212) (lf 7674611237864660615206) (lf 25233924212) (lf 25233924212)) (lf 116558433779736))) (node (node (node (lf 11074183301) (lf 15435874356) (lf 11074183301) (lf 11074183301)) (node (lf 1466419) (lf 8412580088802280210486) (lf 1466419) (lf 1466419)) (node (lf 1843401) (lf 7453151215494289850380) (lf 1843401) (lf 1843401)) (lf 3391803)) (node (node (lf 10134659219) (lf 126458870415456) (lf 10134659219) (lf 10134659219)) (node (lf 69823350956087) (lf 9150503904843137646664) (lf 69823350956087) (lf 69823350956087)) (node (lf 15369789603) (lf 1071957876316946452) (lf 15369789603) (lf 15369789603)) (lf 3359091)) (node (node (lf 981886983952621706) (lf 1035944469373550632) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 7822338331541218279556) (lf 9150612004428334268512) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 139654017630414) (lf 7453232291282698944544) (lf 139654017630414) (lf 139654017630414)) (lf 136348502523944)) (node (node (lf 3691323431) (lf 918834384642424884) (lf 3691323431) (lf 3691323431)) (node (lf 14027432077) (lf 7674566185375712411656) (lf 14027432077) (lf 14027432077)) (node (lf 140203773386943) (lf 8191237165519779430438) (lf 140203773386943) (lf 140203773386943)) (lf 7822239225953552613400))) (node (node (node (lf 7379382255801213173892) (lf 109963645616186) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 34638307581975) (lf 9150593966940080570422) (lf 34638307581975) (lf 34638307581975)) (node (lf 14967070923) (lf 7305658327697637818380) (lf 14967070923) (lf 14967070923)) (lf 3342663)) (node (node (lf 83418980840614172431630340) (lf 837764092583575592) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1144019871287689374) (lf 8265096220299510841420) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 1892455) (lf 7305631311597431685142) (lf 1892455) (lf 1892455)) (lf 3416479)) (node (node (lf 158333969637400) (lf 1144050653250650152) (lf 158333969637400) (lf 158333969637400)) (node (lf 44535120453641) (lf 101166076616740) (lf 44535120453641) (lf 44535120453641)) (node (lf 111830139851395718072385586) (lf 7674755349754201849888) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 1035930178205564986)) (node (node (lf 1333091880732508196) (lf 1116998268757737524) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 184723389907016) (lf 7305658325498614562824) (lf 184723389907016) (lf 184723389907016)) (node (lf 3383707) (lf 936849889374634032) (lf 3383707) (lf 3383707)) (lf 8486457120597125791768)))) (node (node (node (node (lf 1204359) (lf 15301640232) (lf 1204359) (lf 1204359)) (node (lf 97318390292645) (lf 116555346772020) (lf 97318390292645) (lf 97318390292645)) (node (lf 1728707) (lf 936849886690279432) (lf 1728707) (lf 1728707)) (node (lf 3162395) (lf 936859785516154954) (lf 3162395) (lf 3162395))) (node (node (lf 918828891648401546) (lf 119860189937736) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 9076653869361651826838) (lf 9150593969139103825978) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 17114603743) (lf 7305604288900155785236) (lf 17114603743) (lf 17114603743)) (lf 3391835)) (node (node (lf 13745439023113) (lf 136347495333928) (lf 13745439023113) (lf 13745439023113)) (node (lf 5033730115) (lf 9371981929517390020684) (lf 5033730115) (lf 5033730115)) (node (lf 2040037) (lf 999900282413105174) (lf 2040037) (lf 2040037)) (lf 1138740)) (node (node (lf 11208532131) (lf 7822284272944942678060) (lf 11208532131) (lf 11208532131)) (node (lf 58829979623499) (lf 7231790284410349322248) (lf 58829979623499) (lf 58829979623499)) (node (lf 2040055) (lf 1071957877390688292) (lf 2040055) (lf 2040055)) (lf 1117019160485757030))) (node (node (node (lf 2483134469) (lf 11543593004) (lf 2483134469) (lf 2483134469)) (node (lf 516135) (lf 1144039658134208564) (lf 516135) (lf 516135)) (node (lf 1827015) (lf 8781587002582412951560) (lf 1827015) (lf 1827015)) (lf 3522861)) (node (node (lf 10805715081) (lf 125358553464916) (lf 10805715081) (lf 10805715081)) (node (lf 105015911211163) (lf 9150539929242110165056) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101321377) (lf 6494019607249497178132) (lf 15101321377) (lf 15101321377)) (lf 3506533)) (node (node (lf 101715631349897) (lf 918844280247222312) (lf 101715631349897) (lf 101715631349897)) (node (lf 55530505183301) (lf 1144030862041235540) (lf 55530505183301) (lf 55530505183301)) (node (lf 7315742765) (lf 7305793443383040573466) (lf 7315742765) (lf 7315742765)) (lf 15436144742)) (node (node (lf 55528894341157) (lf 9371900847131911159852) (lf 55528894341157) (lf 55528894341157)) (node (lf 12249124497688531386436) (lf 6125012661583527231496) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1007707) (lf 7453277330577507614758) (lf 1007707) (lf 1007707)) (lf 10201415704))) (node (node (node (lf 1122439) (lf 102266795671606) (lf 1122439) (lf 1122439)) (node (lf 3959873587) (lf 8412634131997808754742) (lf 3959873587) (lf 3959873587)) (node (lf 1646745) (lf 7231799293808627335180) (lf 1646745) (lf 1646745)) (lf 3408193)) (node (node (lf 10403111059) (lf 126459138850916) (lf 10403111059) (lf 10403111059)) (node (lf 106115691405495) (lf 9371900862525073948744) (lf 106115691405495) (lf 106115691405495)) (node (lf 1876069) (lf 7674728321559367811092) (lf 1876069) (lf 1876069)) (lf 3252619)) (node (node (lf 10805829783) (lf 119853881704488) (lf 10805829783) (lf 10805829783)) (node (lf 8412670172896167501956) (lf 1117015860944126048) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1712305) (lf 828759099197227040) (lf 1712305) (lf 1712305)) (lf 94567328989228)) (node (node (lf 6912532515) (lf 1116992771199516724) (lf 6912532515) (lf 6912532515)) (node (lf 14027448519) (lf 828752500516749320) (lf 14027448519) (lf 14027448519)) (node (lf 140203706269886) (lf 7674755353052736733222) (lf 140203706269886) (lf 140203706269886)) (lf 8265006119719660945432))) (node (node (node (lf 1155211) (lf 125356808634426) (lf 1155211) (lf 1155211)) (node (lf 105015777091763) (lf 1116992771199942710) (lf 105015777091763) (lf 105015777091763)) (node (lf 122610245066955) (lf 7231916387398939181068) (lf 122610245066955) (lf 122610245066955)) (lf 3342667)) (node (node (lf 954846693886673028) (lf 981879282806915112) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 35738356162593) (lf 9150539935839179931724) (lf 35738356162593) (lf 35738356162593)) (node (lf 13208400242012120989734) (lf 828752501456273430) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3539325)) (node (node (lf 106113677910169) (lf 918828887084269612) (lf 106113677910169) (lf 106113677910169)) (node (lf 13490512069) (lf 5534653800828964536328) (lf 13490512069) (lf 13490512069)) (node (lf 1859795) (lf 7305658340891777351716) (lf 1859795) (lf 1859795)) (lf 1035933476740448320)) (node (node (lf 3959791659) (lf 1026930672914726964) (lf 3959791659) (lf 3959791659)) (node (lf 14027448521) (lf 8781397851398063046664) (lf 14027448521) (lf 14027448521)) (node (lf 3260681) (lf 7674728336952530599984) (lf 3260681) (lf 3260681)) (lf 1026904285038542872)))) (node (node (node (node (lf 1335435) (lf 17046683688) (lf 1335435) (lf 1335435)) (node (lf 96768634470564) (lf 1026940568519524404) (lf 96768634470564) (lf 96768634470564)) (node (lf 1744981) (lf 7305766411889671651336) (lf 1744981) (lf 1744981)) (node (lf 3326235) (lf 7674755369545411149892) (lf 3326235) (lf 3326235))) (node (node (lf 1302673) (lf 136352864600136) (lf 1302673) (lf 1302673)) (node (lf 136902151184537) (lf 1116994970223198266) (lf 136902151184537) (lf 136902151184537)) (node (lf 140202699612367) (lf 7010483405318030360596) (lf 140202699612367) (lf 140202699612367)) (lf 3162463)) (node (node (lf 101715094462613) (lf 1035927976698888232) (lf 101715094462613) (lf 101715094462613)) (node (lf 14161584323) (lf 981901274113589332) (lf 14161584323) (lf 14161584323)) (node (lf 61030211084363) (lf 7453367393773962166294) (lf 61030211084363) (lf 61030211084363)) (lf 13422878792)) (node (node (lf 11476983971) (lf 8043699245025388494892) (lf 11476983971) (lf 11476983971)) (node (lf 113813212455107) (lf 8191020976244990836744) (lf 113813212455107) (lf 113813212455107)) (node (lf 17114783927) (lf 8191237164420267802660) (lf 17114783927) (lf 17114783927)) (lf 10200875032))) (node (node (node (lf 4630814725) (lf 12482723892) (lf 4630814725) (lf 4630814725)) (node (lf 3288703017) (lf 136347495776308) (lf 3288703017) (lf 3288703017)) (node (lf 1630359) (lf 6051198665889813790732) (lf 1630359) (lf 1630359)) (lf 3473717)) (node (node (lf 14027071633) (lf 139652204838996) (lf 14027071633) (lf 14027071633)) (node (lf 104466155389082) (lf 1026926275271098432) (lf 104466155389082) (lf 104466155389082)) (node (lf 15101206689) (lf 7305703368091958116372) (lf 15101206689) (lf 15101206689)) (lf 3457383)) (node (node (lf 6789122479188201341064) (lf 1144024264971190312) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 97926681079912863791333380) (lf 9150612001129799385178) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1957999) (lf 828752502127362080) (lf 1957999) (lf 1957999)) (lf 16644137080)) (node (node (lf 94569074278532) (lf 1008900881645305900) (lf 94569074278532) (lf 94569074278532)) (node (lf 114912724082885) (lf 6051252706886319079432) (lf 114912724082885) (lf 114912724082885)) (node (lf 2089087) (lf 909828290939273254) (lf 2089087) (lf 2089087)) (lf 83566373699608))) (node (node (node (lf 1122313) (lf 116560447045686) (lf 1122313) (lf 1122313)) (node (lf 12550824099) (lf 8043735279319965663286) (lf 12550824099) (lf 12550824099)) (node (lf 1117015867118911640) (lf 6125039685380314759180) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 3178821)) (node (node (lf 14161240211) (lf 15435907174) (lf 14161240211) (lf 14161240211)) (node (lf 140200686117047) (lf 9150611991234194735176) (lf 140200686117047) (lf 140200686117047)) (node (lf 13134604253569890156580) (lf 7674755343157132083220) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3449251)) (node (node (lf 12819095707) (lf 123152416636968) (lf 12819095707) (lf 12819095707)) (node (lf 1468229558448218178) (lf 1117018059967381604) (lf 1468229558448218178) (lf 1468229558448218178)) (node (lf 974931) (lf 882806692772347936) (lf 974931) (lf 974931)) (lf 123154631229492)) (node (node (lf 126455045701766) (lf 102261695397940) (lf 126455045701766) (lf 126455045701766)) (node (lf 14966972619) (lf 7453223270889304653832) (lf 14966972619) (lf 14966972619)) (node (lf 3195139) (lf 7453277332776530870314) (lf 3195139) (lf 3195139)) (lf 8412616101106624823320))) (node (node (node (lf 1155085) (lf 139650460008506) (lf 1155085) (lf 1155085)) (node (lf 105015777091735) (lf 864793390150582330) (lf 105015777091735) (lf 105015777091735)) (node (lf 999919527894007962) (lf 936849886958714892) (lf 999919527894007962) (lf 999919527894007962)) (lf 3178833)) (node (node (lf 1252030384833749010) (lf 94565113888808) (lf 1252030384833749010) (lf 1252030384833749010)) (node (lf 175926222913568) (lf 8486484170782192386124) (lf 175926222913568) (lf 175926222913568)) (node (lf 16577847527) (lf 7231871356900223533078) (lf 16577847527) (lf 16577847527)) (lf 3441023)) (node (node (lf 123708011454609) (lf 1026915279751774252) (lf 123708011454609) (lf 123708011454609)) (node (lf 13490512009) (lf 7231754255613330292744) (lf 13490512009) (lf 13490512009)) (node (lf 991349) (lf 7453250307880231714852) (lf 991349) (lf 991349)) (lf 1117002668079775816)) (node (node (lf 102266125508746) (lf 954875276826345524) (lf 102266125508746) (lf 102266125508746)) (node (lf 14027432081) (lf 7453250292487068925960) (lf 14027432081) (lf 14027432081)) (node (lf 3244301) (lf 882809992917844030) (lf 3244301) (lf 3244301)) (lf 9371981900930087698456))))) (node (node (node (node (node (lf 548883) (lf 12482723880) (lf 548883) (lf 548883)) (node (lf 26941055131661) (lf 112157300195380) (lf 26941055131661) (lf 26941055131661)) (node (lf 1728595) (lf 7305703361494888349704) (lf 1728595) (lf 1728595)) (node (lf 3227925) (lf 909834889216999492) (lf 3227925) (lf 3227925))) (node (node (lf 95117487743109) (lf 125357211287616) (lf 95117487743109) (lf 95117487743109)) (node (lf 100617327796375) (lf 8412634134196832010298) (lf 100617327796375) (lf 100617327796375)) (node (lf 1843405) (lf 6272568606372032331796) (lf 1843405) (lf 1843405)) (lf 3375445)) (node (node (lf 10268893331) (lf 105557411659816) (lf 10268893331) (lf 10268893331)) (node (lf 106115624272048) (lf 1008918473831350348) (lf 106115624272048) (lf 106115624272048)) (node (lf 15503777959) (lf 828759098526138390) (lf 15503777959) (lf 15503777959)) (lf 10201686040)) (node (node (lf 8265006124671624741008) (lf 7527091331768779194412) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 13490495625) (lf 8781280757807751200776) (lf 13490495625) (lf 13490495625)) (node (lf 8523817079) (lf 7453277329477995986980) (lf 8523817079) (lf 8523817079)) (lf 1117009265149542484))) (node (node (node (lf 7158066364012550996100) (lf 109962706092076) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 401451) (lf 1035951066443415604) (lf 401451) (lf 401451)) (node (lf 1531287650685190164) (lf 8191237149027105013768) (lf 1531287650685190164) (lf 1531287650685190164)) (lf 3326241)) (node (node (lf 1695879) (lf 125358016593996) (lf 1695879) (lf 1695879)) (node (lf 136352328261784) (lf 8486421113790339317824) (lf 136352328261784) (lf 136352328261784)) (node (lf 53332689952801) (lf 7305649324896429572116) (lf 53332689952801) (lf 53332689952801)) (lf 3440993)) (node (node (lf 101715094462601) (lf 1026922976333217832) (lf 101715094462601) (lf 101715094462601)) (node (lf 14161633475) (lf 1026937270387376212) (lf 14161633475) (lf 14161633475)) (node (lf 109412288176133265261609034) (lf 6272613645666841002010) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 14228217940)) (node (node (lf 8338730055520019054755) (lf 9371864818334892130348) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 981897982089117834) (lf 6493929528659879837704) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 206716307161204) (lf 8191291207615796346916) (lf 206716307161204) (lf 206716307161204)) (lf 105563317338136))) (node (node (node (lf 10000375941) (lf 14630469684) (lf 10000375941) (lf 10000375941)) (node (lf 11879686289) (lf 9150422830154240180278) (lf 11879686289) (lf 11879686289)) (node (lf 1745097) (lf 7010429357724455305228) (lf 1745097) (lf 1745097)) (lf 3424567)) (node (node (lf 1812111379) (lf 136354072559706) (lf 1812111379) (lf 1812111379)) (node (lf 4362592315) (lf 8265060189303468556360) (lf 4362592315) (lf 4362592315)) (node (lf 7181492323) (lf 891813891221798932) (lf 7181492323) (lf 7181492323)) (lf 3506539)) (node (node (lf 120409073868947) (lf 1117004865827602472) (lf 120409073868947) (lf 120409073868947)) (node (lf 125907840311429) (lf 1144034160576118874) (lf 125907840311429) (lf 125907840311429)) (node (lf 17114718439) (lf 828753601639006240) (lf 17114718439) (lf 17114718439)) (lf 116557292929064)) (node (node (lf 125355869642884) (lf 9371972904725949218860) (lf 125355869642884) (lf 125355869642884)) (node (lf 13758980237) (lf 7231844327605877866504) (lf 13758980237) (lf 13758980237)) (node (lf 14093884496544365527102) (lf 7305793449980110340134) (lf 14093884496544365527102) (lf 14093884496544365527102)) (lf 774702705905336344))) (node (node (node (lf 1188989886728839172) (lf 12214681654) (lf 1188989886728839172) (lf 1188989886728839172)) (node (lf 11363716796102272647188) (lf 9150539923744552026166) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 12765696389844702937114) (lf 7674584201973245181964) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3211591)) (node (node (lf 46732801122309) (lf 139654620758136) (lf 46732801122309) (lf 46732801122309)) (node (lf 140200551833759) (lf 1144024264971468872) (lf 140200551833759) (lf 140200551833759)) (node (lf 125909316706469) (lf 6493974572352735019030) (lf 125909316706469) (lf 125909316706469)) (lf 3219847)) (node (node (lf 8191210140627843104918) (lf 1144040757645852712) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1646665) (lf 101165002874900) (lf 1646665) (lf 1646665)) (node (lf 811091) (lf 7305793446681575456800) (lf 811091) (lf 811091)) (lf 1116992772475125814)) (node (node (lf 22542605918217) (lf 1026926274868150324) (lf 22542605918217) (lf 22542605918217)) (node (lf 1712209) (lf 828753600028393480) (lf 1712209) (lf 1712209)) (node (lf 3449251) (lf 7674755355251759988778) (lf 3449251) (lf 3449251)) (lf 9150503878454858579992)))) (node (node (node (node (lf 1204357) (lf 14227767336) (lf 1204357) (lf 1204357)) (node (lf 26941055082509) (lf 1008922871206674484) (lf 26941055082509) (lf 26941055082509)) (node (lf 6107586579) (lf 855785093397463048) (lf 6107586579) (lf 6107586579)) (node (lf 3277079) (lf 936857586492899398) (lf 3277079) (lf 3277079))) (node (node (lf 774698310208405636) (lf 139650862661696) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 9076653869361651925158) (lf 8412697184591615311930) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 69825498701915) (lf 7453160227091591118868) (lf 69825498701915) (lf 69825498701915)) (lf 3490133)) (node (node (lf 6715326495144419672198) (lf 123151745187880) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 106115221553312) (lf 9371972922318135263308) (lf 106115221553312) (lf 106115221553312)) (node (lf 1892581) (lf 882806692101259286) (lf 1892581) (lf 1892581)) (lf 1138728)) (node (node (lf 2886000675) (lf 7527109346167288709164) (lf 2886000675) (lf 2886000675)) (node (lf 14027399305) (lf 6493920521460625080328) (lf 14027399305) (lf 14027399305)) (node (lf 8523800631) (lf 909828290805055524) (lf 8523800631) (lf 8523800631)) (lf 1117015862219309152))) (node (node (node (lf 2483101701) (lf 123156845821996) (lf 2483101701) (lf 2483101701)) (node (lf 352295) (lf 1035953265466703924) (lf 352295) (lf 352295)) (node (lf 1827027) (lf 8781541966586139164680) (lf 1827027) (lf 1827027)) (lf 3522857)) (node (node (lf 10805715085) (lf 139651667968076) (lf 10805715085) (lf 10805715085)) (node (lf 11585104751532957909018) (lf 8412670166292385923136) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1843423) (lf 7453232284685629177876) (lf 1843423) (lf 1843423)) (lf 3391845)) (node (node (lf 101715094446217) (lf 954868679756480552) (lf 101715094446217) (lf 101715094446217)) (node (lf 42336097181763) (lf 9150621005030519259220) (lf 42336097181763) (lf 42336097181763)) (node (lf 109412288176132714901618730) (lf 7305658335394219212826) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (lf 15033524320)) (node (node (lf 55528357437477) (lf 8486457131592242069548) (lf 55528357437477) (lf 55528357437477)) (node (lf 42336231399437) (lf 7674521149379438624776) (lf 42336231399437) (lf 42336231399437)) (node (lf 2039993) (lf 828759099599880230) (lf 2039993) (lf 2039993)) (lf 119856968712216))) (node (node (node (lf 13221666949) (lf 868404) (lf 13221666949) (lf 13221666949)) (node (lf 3691421747) (lf 8486367065097252634678) (lf 3691421747) (lf 3691421747)) (node (lf 2040033) (lf 7674512144379207122956) (lf 2040033) (lf 2040033)) (lf 3440955)) (node (node (lf 10403094675) (lf 15033253984) (lf 10403094675) (lf 10403094675)) (node (lf 8523358271) (lf 8412670170690432434248) (lf 8523358271) (lf 8523358271)) (node (lf 15504007363) (lf 7305766418486741418004) (lf 15504007363) (lf 15504007363)) (lf 3391859)) (node (node (lf 981886983751221386) (lf 116555346772008) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 8412634141899923931268) (lf 1035951066711900256) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1958097) (lf 7674593220167616217120) (lf 1958097) (lf 1958097)) (lf 136348770959400)) (node (node (lf 6912548903) (lf 1026920777309929524) (lf 6912548903) (lf 6912548903)) (node (lf 13758931085) (lf 8781370829800298774536) (lf 13758931085) (lf 13758931085)) (node (lf 140204243271902) (lf 8781532975879558823974) (lf 140204243271902) (lf 140204243271902)) (lf 8264961083723387158552))) (node (node (node (lf 900799099506311300) (lf 112162668904506) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11437512784544503578662) (lf 8486529194683838267446) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14967070875) (lf 7674593209172499939340) (lf 14967070875) (lf 14967070875)) (lf 3457353)) (node (node (lf 83572884127876) (lf 864785690750451752) (lf 83572884127876) (lf 83572884127876)) (node (lf 1144019871287656606) (lf 8412670172889455689804) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 61029808136231) (lf 7453205264187376533526) (lf 61029808136231) (lf 61029808136231)) (lf 3441021)) (node (node (lf 158336117121048) (lf 819749693805723692) (lf 158336117121048) (lf 158336117121048)) (node (lf 44535120437257) (lf 909820591069544490) (lf 44535120437257) (lf 44535120437257)) (node (lf 2023651) (lf 6272640672762163413028) (lf 2023651) (lf 2023651)) (lf 102263910383674)) (node (node (lf 1333088032240467976) (lf 1144019866924613684) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 184724396580940) (lf 7453232278088559411208) (lf 184724396580940) (lf 184724396580940)) (node (lf 3178761) (lf 1071957878195994672) (lf 3178761) (lf 3178761)) (lf 9371900836136794882072)))) (node (node (node (node (lf 1335431) (lf 15435874344) (lf 1335431) (lf 1335431)) (node (lf 97318390292621) (lf 1117009263874179124) (lf 97318390292621) (lf 97318390292621)) (node (lf 1728659) (lf 999900281473581064) (lf 1728659) (lf 1728659)) (node (lf 3195163) (lf 7305793463174249873470) (lf 3195163) (lf 3195163))) (node (node (lf 918828891447050372) (lf 125357748158536) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 9076653868811560468630) (lf 1026922976736215098) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101321375) (lf 6125039689778361270292) (lf 15101321375) (lf 15101321375)) (lf 3440987)) (node (node (lf 18143619768329) (lf 139646432870440) (lf 18143619768329) (lf 18143619768329)) (node (lf 5033746499) (lf 1117004865827848268) (lf 5033746499) (lf 5033746499)) (node (lf 1876169) (lf 1071957876451164182) (lf 1876169) (lf 1876169)) (lf 12214951990)) (node (node (lf 11476967587) (lf 8412580083304722071596) (lf 11476967587) (lf 11476967587)) (node (lf 1486237360156401730) (lf 7305577260705321746440) (lf 1486237360156401730) (lf 1486237360156401730)) (node (lf 16712130743) (lf 7305766427282834440228) (lf 16712130743) (lf 16712130743)) (lf 1117019160754192486))) (node (node (node (lf 4630618117) (lf 136350985551916) (lf 4630618117) (lf 4630618117)) (node (lf 909351) (lf 126450951569460) (lf 909351) (lf 909351)) (node (lf 2023647) (lf 5534689831825006821388) (lf 2023647) (lf 2023647)) (lf 3375413)) (node (node (lf 11879456905) (lf 126458065109076) (lf 11879456905) (lf 11879456905)) (node (lf 102816351084699) (lf 9371927879724791709760) (lf 102816351084699) (lf 102816351084699)) (node (lf 123710025113761) (lf 7305676346494193844244) (lf 123710025113761) (lf 123710025113761)) (lf 3539301)) (node (node (lf 10805780617) (lf 954873077803057192) (lf 10805780617) (lf 10805780617)) (node (lf 55531042054213) (lf 9372062998708729348180) (lf 55531042054213) (lf 55531042054213)) (node (lf 7315693645) (lf 7674737332057157451802) (lf 7315693645) (lf 7315693645)) (lf 15436177510)) (node (node (lf 88255274378863047984037892) (lf 8412697176895033917484) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12248998395249496195084) (lf 6493947543058389352456) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1007675) (lf 855785095410728998) (lf 1007675) (lf 1007675)) (lf 136349643374616))) (node (node (node (lf 1237127) (lf 105565330604086) (lf 1237127) (lf 1237127)) (node (lf 12550856883) (lf 918834386655871030) (lf 12550856883) (lf 12550856883)) (node (lf 2039961) (lf 7453160222693544607756) (lf 2039961) (lf 2039961)) (lf 3440961)) (node (node (lf 12013723795) (lf 15301689444) (lf 12013723795) (lf 12013723795)) (node (lf 106115691405471) (lf 9150566955237920948296) (lf 106115691405471) (lf 106115691405471)) (node (lf 59930162274341) (lf 7453376399873705295892) (lf 59930162274341) (lf 59930162274341)) (lf 3375481)) (node (node (lf 12819112095) (lf 1117012562409111592) (lf 12819112095) (lf 12819112095)) (node (lf 1630279) (lf 1144037459111002208) (lf 1630279) (lf 1630279)) (node (lf 15973613744) (lf 7231916398394055458848) (lf 15973613744) (lf 15973613744)) (lf 1116987274916986924)) (node (node (lf 6912663591) (lf 981886979388424244) (lf 6912663591) (lf 6912663591)) (node (lf 14966989007) (lf 7010501413119470108680) (lf 14966989007) (lf 14966989007)) (node (lf 1148553160883421374) (lf 8191264187117543702566) (lf 1148553160883421374) (lf 1148553160883421374)) (lf 7527172385566955733016))) (node (node (node (lf 1269899) (lf 126456320278586) (lf 1269899) (lf 1269899)) (node (lf 101717107957927) (lf 1144014369366818870) (lf 101717107957927) (lf 101717107957927)) (node (lf 122610245066907) (lf 7305703363693911605260) (lf 122610245066907) (lf 122610245066907)) (lf 3391821)) (node (node (lf 116558232961156) (lf 1008900880973791272) (lf 116558232961156) (lf 116558232961156)) (node (lf 175926223028272) (lf 9371900864724097204300) (lf 175926223028272) (lf 175926223028272)) (node (lf 16040911075) (lf 7305649325995941199894) (lf 16040911075) (lf 16040911075)) (lf 3359103)) (node (node (lf 123708011454623) (lf 954857684640104492) (lf 123708011454623) (lf 123708011454623)) (node (lf 14027399367) (lf 5903588682303826657288) (lf 14027399367) (lf 14027399367)) (node (lf 1859763) (lf 6494019616045590200356) (lf 1859763) (lf 1859763)) (lf 1116998270033264704)) (node (node (lf 58827831877675) (lf 109958276907060) (lf 58827831877675) (lf 58827831877675)) (node (lf 15101206735) (lf 6494019600652427411464) (lf 15101206735) (lf 15101206735)) (node (lf 3326217) (lf 8191237171017337569328) (lf 3326217) (lf 3326217)) (lf 9150611964845915668504)))) (node (node (node (node (lf 1597579) (lf 11543150636) (lf 1597579) (lf 1597579)) (node (lf 792728653582860428) (lf 1035947767908483124) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 46734814781461) (lf 7674701293364533772296) (lf 46734814781461) (lf 46734814781461)) (node (lf 3178785) (lf 8191291225207982391364) (lf 3178785) (lf 3178785))) (node (node (lf 1695889) (lf 139651399532616) (lf 1695889) (lf 1695889)) (node (lf 105565532897432) (lf 1144016568390074426) (lf 105565532897432) (lf 105565532897432)) (node (lf 17114587343) (lf 7305631310497920057364) (lf 17114587343) (lf 17114587343)) (lf 3244383)) (node (node (lf 10268893333) (lf 100062672109608) (lf 10268893333) (lf 10268893333)) (node (lf 15235326147) (lf 9150566961834990714964) (lf 15235326147) (lf 15235326147)) (node (lf 61030211084331) (lf 7674728322658879438870) (lf 61030211084331) (lf 61030211084331)) (lf 13422911560)) (node (node (lf 12013854883) (lf 8412634126500250615852) (lf 12013854883) (lf 12013854883)) (node (lf 8043708269824413548682) (lf 8781316786604770230280) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2023655) (lf 8781532974780047196196) (lf 2023655) (lf 2023655)) (lf 94568200896536))) (node (node (node (lf 9463472261) (lf 12885426228) (lf 9463472261) (lf 9463472261)) (node (lf 4362477613) (lf 139646433312820) (lf 4362477613) (lf 4362477613)) (node (lf 2023575) (lf 6124985642184786214924) (lf 2023575) (lf 2023575)) (lf 3506485)) (node (node (lf 14027202705) (lf 123159932829786) (lf 14027202705) (lf 14027202705)) (node (lf 102816283967642) (lf 9150611986836148224064) (lf 102816283967642) (lf 102816283967642)) (node (lf 15101206689) (lf 7674638249566820237332) (lf 15101206689) (lf 15101206689)) (lf 3359083)) (node (node (lf 1269787) (lf 954875276826345512) (lf 1269787) (lf 1269787)) (node (lf 117111747289283) (lf 9371972930014716657754) (lf 117111747289283) (lf 117111747289283)) (node (lf 69826438324327) (lf 7231862355198526914592) (lf 69826438324327) (lf 69826438324327)) (lf 17046790270)) (node (node (lf 125355869642914) (lf 9150593961442522431532) (lf 125355869642914) (lf 125355869642914)) (node (lf 14027432139) (lf 6125039683181291503624) (lf 14027432139) (lf 14027432139)) (node (lf 69826438225983) (lf 936849888703545382) (lf 69826438225983) (lf 69826438225983)) (lf 1026904284635398168))) (node (node (node (lf 40134925950981) (lf 119858981978166) (lf 40134925950981) (lf 40134925950981)) (node (lf 12550824083) (lf 8265096208204882935862) (lf 12550824083) (lf 12550824083)) (node (lf 1794139) (lf 828750301761896460) (lf 1794139) (lf 1794139)) (lf 3195205)) (node (node (lf 7748434236364146507923) (lf 136354877866086) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 140200686117023) (lf 9371972920119112007752) (lf 140200686117023) (lf 140200686117023)) (node (lf 107598678076771388835266596) (lf 8781587009179482718228) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3473785)) (node (node (lf 14966579355) (lf 1117015860944044072) (lf 14966579355) (lf 14966579355)) (node (lf 179227241021511) (lf 1144039658134257764) (lf 179227241021511) (lf 179227241021511)) (node (lf 974899) (lf 891813892027105312) (lf 974899) (lf 974899)) (lf 125353654517812)) (node (node (lf 1035927981061849222) (lf 1116994970222805044) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 16040714443) (lf 7674584199774221926408) (lf 16040714443) (lf 16040714443)) (node (lf 3227907) (lf 909828291207708714) (lf 3227907) (lf 3227907)) (lf 900803495471939608))) (node (node (node (lf 147337511018500) (lf 112163071557696) (lf 147337511018500) (lf 147337511018500)) (node (lf 101717107859607) (lf 9150449853951027707962) (lf 101717107859607) (lf 101717107859607)) (node (lf 1843419) (lf 7305793435686459179020) (lf 1843419) (lf 1843419)) (lf 3211601)) (node (node (lf 152833727062034) (lf 1116987273641295912) (lf 152833727062034) (lf 152833727062034)) (node (lf 106115691389105) (lf 981896876067078220) (lf 106115691389105) (lf 106115691389105)) (node (lf 16040911047) (lf 7305658333195195957270) (lf 16040911047) (lf 16040911047)) (lf 3473791)) (node (node (lf 864779649745617040) (lf 1035922479140732972) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 13490512009) (lf 7305541231908302716936) (lf 13490512009) (lf 13490512009)) (node (lf 958565) (lf 8781415881189735350308) (lf 958565) (lf 958565)) (lf 112159515033676)) (node (node (lf 837764100167843978) (lf 981896874993221684) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 15101206729) (lf 7674611221371986198536) (lf 15101206729) (lf 15101206729)) (node (lf 3260685) (lf 891817192172601406) (lf 3260685) (lf 3260685)) (lf 1116976278525526040))))))
set_option maxRecDepth 524288 in
private def p29473 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19ba359c6cb0d65178e37c85e28d731be435f46a38df21ae2328c6510d451a1632886848cc7194433146a18d921a82312c6c90c49177637385dc8cbf1b9c32f46298dce18a22ddc6f50b751bbe37985ba8dd71bac2dd46d38de216ea366c6ef0b7515b6369856c8bc71b342b640098bc600222efc5df001117762ee80088bb317640044f6185b2080278ac0ad007e3b32773c5831dcd04d60ab81349cf701e473d439f80f60e7a04bc075012d024e03a809283b701640ed43a180f60e821d2c07b0749077e02c81de83bb01640ee41e180b20782100c079040107ee03c81fa83ff01e40ff436580b60d92087c057021d01b602a806c80e70154039409180ea0242047c075011d025603a809480df01540374e2f80ee38ba0a5c0770295052603b8148829f01dc0a7411d823a3c52724c0431c9139360228e4c83c701640f14f5f818e0502319c63d0d9618ca77fcf5f1dfe05b27afc26d1e0d18262f786e50c123cca7aec67d07dd19d632886749cd7010c73546158dca18527adc0c5022603f27acc1951eaf016428081dc9eab041406f4e41808a39027a9c055008601ba7a8c3d70aad3d3e00b801106fe01ba7a6c0bf07aa02aa035c0b7002e00440354f4b9d8e17ba75dc04f1d7519962f786e50cca0d6a7a4c0bf1e893d1e33386738dce19ca7a2c07901550e8e03d83a29e8302ec7a04f43848e02aa7a0c30502fd3b1630486e51d890e9e03d83a69e7f01640554f3d86de0faa79dc4a507dd3ce601580829e6f0c5c79ac36d06b93cce08b80fe9e63143c0e14f2f8be61a0255bc461156d1b3e37686cf0ad93cb606480fe9e4f3c9c795c1e7005e018a794c0c91e493c9e2ed85ee9e4b05042f086189e4713b42a64f21894e0fc278fc11702013c7606280fe9e370324155826d02823c1c78cc60d0c31198636a86609e2f065c1104f15819a3b7a789c30b054d19b6328866c9e23012410c819703793c3e17f82969e1b09141104f0b80fe0194784c5f30bf93c1e06480fc9e0b0574176462d8c5a3bb62be8eec8c5b18b436f4f0384820bf2780c2c905ed18b6365862d03d91936376864c9dff18343114efd8d0a19443004efb8162086c1254ef98db6195a77bc5af054d3bd64278ef38f6a039445c45a98b523bc62dd86d90dda1baa777c6cb0c593bb62c385a89dd71bec34ac6ed0d291b6e36e86da8d131bb43444ee98b0609441324ee784a2098a772c15d05e117962f285ba8def1be437b8ea49d9f02b47674edf80ae058413e810e826b04d476f4e69808639a2771c05501720e3c0394ee18056020276fc301016a05fa035c12700d53b7631185f38daa17ca2fdc1e90bf5192e37c864a9db702a41784ed98b06098c75185a88bf700b403145ed8dce17ea2e2c5ed0b893b5e2be85ed1d493b062b68ec10d593b3e03a8ece8cd31b543344ed580f60f4c055460d8daa1832769c53f12fd3b4637286089d9f00fc047461b8d92186a2edc5db0c1203fa766c05500d5185e37386169d970894764c079032e0802763c6e50cc93b1630f816e8bc3178430680fe9d87182437285ee8c0b1b9c3024ec18df21b320fec07903f9395603d8e549d7f00fc03546c18df6071e37686c0837f06fc00881c6829b01dc0a64ebd80b206540ed407180aa01c275dc42d01e93ae602c819503b93ade2c385c31d6b38cc2d34eb3802600940de4383808a0e0a758c58d1d5f170c2f6c6f70bda1ba637485ba82a301dc0a84e358b0e38d2756c0a905d919262a385d08bd717ac3244e959d2a192a755c19f034215ea754c10905253a9e2c485a69d4b161c74c4e8b9d16192a751c6d90c731bb431c45e78db6179c32b82f69d4308ec17b4e9f8336009a74ec58f0b893a6e0b582f88c871be43214e998b62171231dc63b05f2179c32b4e978dee3a5637c86369d27099472bc5bb1cae18ea748c24f03a209ba368c6d10ad93a3e1fe85568d171b7434546138b2617422f4c5e90c251a4e37c86929d1b1a4c745c6f90dad3a2605d824a9d0f15b434b86dd0da13a1615d82bd04ba07ea741ce7d0af53a0636e863a9cff09240554e7d8042008c2694e7b834a07ea73cc6db0dba1a9a73bc58f059a09ba73ac00f00460d32739c199032e0afa738c2bf1cdf01e40cb81fa9cdb0b6415d4e6b80aa02dc0354e67890a399a734c055072201c2733c1830302055c1834e4586423912732c07b07b60c841d34e63813e02a40c04e618cd6183e364860e9cbf0d9427c85030af5397605180a7004d396e2bf84e11cb316ec3588e578dba1bba0cdc199033615ea72ac3dd074d394e2d7813908b939461f280aa9c9f02d40aa81210301393605a8055026e0e1c036469d825a11720c4c6e50d39060e0c4809d0305392e02a838f00dd392602a80b700dd391e02a838900dd391603d83db073d12ce0ac84b3030138fe03d831b1c7d0dce1ea805b06e60c641b2438380aa02e41c1806e9c87056425b83d70945390602a80b9070601b271fc3bd07a60e7a715c5bb05ee1bac37686548bcb1bbc2f3863b0dd6179436c8e2a9c7b16d41ca853308c638ee2dd86930df21ba271cc57d0b52136c71bc6d90d5f1bb43574e358b52170c719c6d71c631be437b4e2f81ba052a2d6c57d0b5916ae2be858b0b5538b62be8e2b8b56157c1314e298b6e095416282ac83c706740f14e2783a207b22d3c57d0b4d) (q (ReplayFast.packedGroup 6 0x32ca284c435064a173c2848364a02700ac1d68080a02311841cb500f809a03d2806c0c90281402e35486eea01303140648c38a00f17742f8500580a2400e27481c29e4b03147925001816a04dc0364fff899e16842bd4ffd84863fee04582209fd30f6c7f44c91992210d46464ff9856a07fa7fbc5291feb0b0c0f982b89fe702c40494ff19d02195a7f7c2d51fdb095c15c4feb8986136a07cc6a90e0103ce07c800f01e53fa6190836486ab1aac361434b8696004c1aa4fe780960f1418d834c9fcb1a3c3774fe3849e0b3417b8e7703ca098a7f0c48f09553f7e34486af09b2159c210452b8dd21ae42954fdd82123f6e2d184429fb3168c1484fd78da61afc2964fd5868a13aa7e9c2c30575119e24784669fa31a3c37085a69f9f1b642d34fcd8db6108c2ae85a69f933f241324fcb899a132c0134fc98abe169a7e3cef905f13f162cd85d29f871afc3694fc18b7615642d34fbf8936174a7dec2450aad3eee2d38fb78db61b0a7dac6971f4f1b6c2d34fa5898a14b2234c40908d13b9615a8ee49f2f166c2eb4f9380ea02bc0554f4d801e06f22b6c4f30d7a15b2785c16d1f2e01fa783c04b01213bee24383a29def17b43334e5f9da217e2723c03106d60d746f3cf4b00c9378e23f84870296003c0484de1807e02426efc015029536d60ad80d5029111de23b8e2e9b5701fc7cb816e9aa702dc682c0451c8d32e613680fc8deb13a41c2834e8da3054c0a44135806e0ecc041412f872201ba08ecdb50da21bd46d5812f17fa04d46a98119022e377c65c8d05023a378209acddf02220c1477b412f826a354c6ef8111016e04bc65c8ecd0226003c6828edf1bc104d66ef81351bc11bd611786f49bb3134c2bd4dc58176011c048848901f1340605d817e995f16742e746f58da237645f786f51a9a046408b8dbd195e340408e8dc486470c94191857a8deb36f46da86d102220c1405d86f51b8b08c46e24dd99b6a37640978dbc9bb336d436880b7195e37646a681131b7a34041188fa71b8937661188dc5026a36f25b7c3d506c91b466ec8db51f6a1b447db8b6f1bbd31ce2a485ce96e310242314b6f85fe2dbc0f38d7d1df615546398de700562dc465c804d1f5e378c27481bf0386080c0128f0b06ce34c6216835096e30bfc5b781e71afa3bec639802b0aaa379c6988faf1bc601442748e5f1a0a09f47d28b710c32185c30d8d530be618842ff806502de0fa40404e5f96de079c6be82ff1df631cc69880c71cbe07347834b7182ae0ba473981c296df0bfc1618d3116de2dc411d8f4d1972047468280c91f7631cc01580630df217bc2f8826b0c2a17b403f8081028214ec1548f9305d2055c6a94fbb9972047468280c905fe3bec7938d7c9e9b34c401680630bde18547d28f4d1a093e960638f731f493d3601680630bde3b447a64e5f8056182c30785ed0c0a17d403f808101d601941018333037e13a46f146d19f6a34c46da8bfd1f6e377c05b82ff1f4e04bc368824b1a0a32e46398203019200cc72f4fb986fa01b27dbcfb51bb2378611a8de09f6b08bc6ec4fb386ea0d927d8c05702c202aa25bc4b7030d12562cd84950ba53ebe015836f07663eb60328f0901013eae2fb8fa98d0a0fc2097c0b7025d3e9e0938edf001e3b327d2c16105fe09f4174412f808204ba6eccdb51bb236aa7d1c16505d13e861778f9f84ae0afa6ecc2330aa237627cec2d701553e6e189835a8da3015409d86d09f3305bc0408f978bda18827cac31d06a10a2e14582850af53b7676e816e9f2717d43128e2b02d93e4612882ac9f1f3b9c74a82ac9eff0ecc0404ddd870e01c26dacf7f1b6a08bc6ee4f8d804a070a7c5c6030c3e03a40b68f8984c618e432a82f69f0f066c0e14f8581fe3e0e30780089f030f542024f7f844e08a46d54f7d8c961ba27bdc5cd0a993de618c834c9eef00941a7412f825e3b3278cc0ff1e32050a2edc0eb0bb6180a7bac01703793dce15481409ee317cc0334f6f87c63db618c83649ed7080c0474f698b36173a7b3c0cd021d3d9618c837506a13d8e72c84de9e9b031c07f4ed789d20d4275fc60d1e653ade06485fd0bf217fc30686150c4a03f40a0816d04d60aa417982e89d3b0c641a84e5f80fe17862f085fc9c6b02f40c0431f8b76196417c431d863e0c742bd46f980c63b0c78346f582ae05fa379c59b092a173a378c0411d991bb637786a909511bae05e84048dcf168c14b42958b460a3a146c28d0ae60a522e2c5b10b891b9602d8e5e8dbb16c476b46d58b6238d2368c0b71d7d1b2e02d8f4c8d9316c475b46c58b623a72297c5b30a5d14ae2d9852a8a5b16cc29645298b6614a2293c5b30a4d119e2da846688c716d423144dd8afe137226fc57f09bd099e2c1826684cb160c13242698b0609a2213c581084d10962c084248847160421142638b06098a2e0c5b10b810ab62db82ac88d316d423444658b6a1192157c5b7055d10862c084208b8716c42e145c78b62171a270c57f09c113662bf84d889b715fc26d46b18dba1b42323c6dd0c8d1aae36e86b08cef1bb437546718dda19da2efc6d50bbd181e36a86068bb31b942ec465b8dca19c232cc65b0cb1190632d86408c6b196c31a462f8cb618ba354c6ab0d511a6e355869a8d1f1aac347467b8d5619ea35fc6cb0d891af636586bc8cf31b2c33c466f8d96) (ReplayFast.packedGroup 6 0x16402a909b97ce08dc1148c190aa2300284cd0911825047629c811ca12f0154608509380b6424c84ac36d06de3342849c05b00aa2e565cb83691729422e02b8055211542461b6836f1c093bde77b80809f1303942134e47849e3e226d9c3131c8d35d602d805900aa2fb46ba81eb1b65423e36a8262a107015c02a90830222112484285af2112422e645908b1722015c02a908d82262ea2845c057191601545e14c8ba116045c08c8c8aa117326c08a8ce8a113005400580f4a10f04546895085814a026c0c04d15982e345408a8ccaa107115c3825081859a1b1483fc2f70e071964381507d85b20c2a6b7cd6f0e0941ee02c805517ce36bc0f58d70a0f307a40f38d80a0ef015c02a8d13182a045c6b1507583d237aa839c00b002e070a838c515038541be1c88072a0db17d4335836d06b6000c032506b8402095c15d506987d63dc67b88680a0cf00fc056806c9bbb01146ee4e5d9cba0d92832c3e306c9418e2838eb8a0c3027c7bd505f86360e7a82ec0bb060612d40c2505b818e050a82bc59d0ba1413e23081449f9b1054194857a9efb03240898f189c9702b40374e0b8af635fe1ef8329074135f636986bf0a4d1a6635f86989af71ae431b4d7790961ec407288b49adf1c4c07287249a4f01640ee801d015533ce36c86af09b133862a385990b9d32762088c978b4615ea5e9c53717a5324e0208070990f0cdc642c4c509b1320e2ae855f20ad31c62ce82dd0ba52f4e19a84d89713055c7a2472f866e3f7a393c4c30a6e13641da867b0d69118e24784628e47382c60c836b1c251c7e2c18c848e232f9c6dc836b1b751c1e6d48dbd0a4a370a376cf0d023508362d9876e82371c6408d844f041a1cf2324c5990c91148e16185d08237083408d873c8413083c638411d835e138208dc449023a16dc08d80a101321cbc22b845303020824108c555061d082639385810e220844376871f00f601d400f800d07d21c8c28a835107a104765c482090e562f4c03d807700f20474050809900360034230844908ae060407887110a461c1a2b6c1d10ad931566418c5907563152641c3ad075e347a5e9c01d03b52e2608d80a10132412c22b82f103020c223c9d00b09551e461f483331c111d963478420841b083438842118a6a1ce2106c11b0e2e162c2be85b700ea01e438a85a70db218e433b8ee70422083463845e98a7617a208dc11b209d1d5629987548e9714f42e8474580ea003403c801d0386088a3a0c07500f20882387c4db0dab1acc31e464f849e099208dc11b0e3118d67408ee68a4701e403b873903ee338464981131a4d116e0da8e38823708245c4811b0e1e0074101800d037a148c00e81db0132003403c8d6f0c6a35dc0f4845b17a518d603c801d03b60bfc6414523835a1c5222dc51700dd046e5c4811b0e66080c00e800d03821c3c29c807900f600740ed8099001a06bc6be8d6f1afe1ce429184db0d6e18d4109823b03d22f4c72585568237080c00e800d03822e24104811b0e7a15f405080790a7a116c3a0864f0daa0bc43c981af1af5193e101801d001a07040ed80790c9e06bc6b787170a8e074439b464f8eca162c12a82ad0c9e191c13781d10a8e1e423a0c203003a00340e082c30e8200740ed80791905116e101801d001a07040ed85b700f21d143a582550a72321c15682c30e82116a643c57d1ef9321672b8ee69907116c38b475f8db218e477347418e8206b40da874a8e831d040d7875e9717131426d4b8983ee1ce23bfc57d0dde1b343478fcc8bd314d43bf445b9af633cc1368d6e853b1024211411b88920a7422d811b0e2d116e383871501ca1c9a08dc72700360a7400680ef003a076c04c8ecd0412028403c80770e321c1c38a870f04aa099431b863f0c861a3c08d845b0bd22e345c4826d1726108c178840920961caa2f4c255022e320c138855d0845116e64b8b8b190a09b40f48c9d05fe326208dc2550e2a099431f85e90e1e0a74383801b001a03bc04c8ecd014205a418081810236018422d871e8237046c5c9826d1719320e64382ab190541661ca852ca0af108c82ac2650d2319043485053801a00740de44f789ee15ea104c2090036028408784570e79414636986b309b11c6e35f852884131c6438d8208a09b003400e81c28e370b0c38b82c505a21c6c39f859b0ba24134827cf0d0e21413629e82d10e7e0b0c2be85b70c921cdc39c84c70a6a07dc7e1cfc30a51082638c82090e2e09542be8f0d0e2240cc39c4f0d80ea01e4786504b80f601dc824c413093611f2819c5b72065082638b857d0e3216dc07d807500f209542c5871b04e21914323864d0cee195c71482f7047608241108710a08f10242478e3ca08b162c8225007862e401a822c2712087169c2f586e2a083123c232503f84ca40de3209036a07b0914187503b9fca108281cc57d0b4e1b6435786770ac2136a81bc6e30b4d40d60ce81dc926f252c49f8335126d3ac62d885350a7e3ac2819c53503ee1ba432582aca063068c0d2857aa05f062c2ec4fb386323eca816c4ef06bd40ae1d08483074d40a60ae82b50291409e2c685c2a04b02ec811c1570155408605d901f82b202aa80eccc906de331280dc215032e07fa37bc6f70dad406626284dea02f0eb41d58c489c3b0cd41ca8e1c9bcf379c1ad501587c6173a659c229045a))) (q (q (ReplayFast.packedGroup 6 0x260c9800917262ed45e84b9383264272004c1930012016c02a8b93182630441b48c14972700240c98bb517252f1e02d8055178e2f341b48bc897c30da45f84bab97060da45be4b8584522e125cec05700aa2eac1b48bae972701548498b9a970b08bc5fb419397c22e740c9805b1726153c5c28e1297272ed45c94be1973a0dbc0c9805b1c1e2ed466c4bb1841e020a5cec05b0012064c7028bb519a10b1e36f85ac83270db41b5800900b601640c987951b7215541148de8832700241b5836d058e04cc0c942c780120dac1b682c703251d3624886510c21064e5ce8cd48013002400a800b17e62ec43a6836d03252f1637185ac8e9b1d345c9c05900b632b41148237197a154466d474d981a00223a3c56f0885002600487470aaa2f123a3c00906ce00640058b9306a20cb423285150aaa09b43a3874d17c216b25c9c009085a01645c941d78aaa32ea004c05b00aa0024216812d9722331c1b68cc8801301541b3805900ae30bc0048cc9182a344c6df8465025a364483b8d63005e079c03185ef1d8e3b440808f33000e075c1b04009985e01541b68009172130be02d8009198d04b60968c2e99bf15e4667c5730885330636a84e0997f083c79c8f0900c532de11d81e91ae91bde37b8eec9967121c1a64cb18136002c0484ca998620ebc5c14ca7a06e3ba264acd6306da357a648cd6706da35a2617c42d21113036216813321112fce216813301e12f8e0f38d9097c31b643448426971b113c841419380aa01645c6823704522e7c2a88b8e8323064c0c885e297af169c2f186d697a3015402c85550a9e32cc5c74bcf898a14c426d4bc580b201545f38bb9845230025dac133058d2ece31c826897632e7402c8cb1176232fc2a8823719bd2ec602c822919612e762a7855500b22e746598ca8973b08dc1148cc0972732ac2a7823719992e1602d805906d608dc6dd47959c1e1e261b58e088e1336e40f48de888cb00640058ed684db41e483d4009802a002c07b400586ce420c02d805900ae015400c80150016005c0048005182636ec6888e1121221194663842d08ba1a741a88111086e10bc6af84e309d215ec6c68f2b0bde3b447998101019209ac1368d3304c20acc6ff4465800a016c00480551826424470880571a2201646dd80a501c2045406284650bde3b4465c8dff0f121c2482e813c8e13002402a805b000a304c02b8d11022a1c223c4c05b00b236ec3c1c2291bd5119602a805b1826015c688811500b236ec7958d8d039b13a4839416d805602042fe85f30c1a018c0e680fc800b11941b7800906ce420c02d8057000a04443c1908502da346c08b8d668f07001408884650012029404d80570f06060423c47838232045c648447980b6015c6768115193d0016232836f00120fa41b3805b00b2015c00c800b002e11e4384844b000a0d448498d1b1b8e04e40628d671e66182c30785ed0bea3cac2fd8d991be21e0c0e040058f120d9c00c800b000a0d323c4c36f00b6016402b800b002e424c68d8dc7027203146b38f330c16183c2f685f51e5617ec6cc8df1037a1e0e101821b1e7231fa002d0830136016c02c805709c613a409c800519fe374c6a58cad086e10bc01680c50af63ccc305860f0c2e17b42fa80631aea1e0c14c824b04063ce41e78c6c8f07005400b826100b601641548f5f1a5e120c076400589d2138c02d8057002a005c0028c911a4633dc21b842f1e5615ec2f78615046a346413a826105520acc7af8ce2800b135402d8783040600147958da3194e10dc21785fb0af636143c4827505fe0a82002c05b0bde17c4768862901fe04040008005018a329c0e681b68f07026c02d87830bde3cac65385fb1b0a092c17f8789846a365a3c1c05b002e3b4407f8101018a03241368c95199e08bc7fc8cb68e130fa41b390830e121d0e244845c8d0f161c2e0447982661c12232c0550012016c02c8bed046e08a46178551180d0d6609c818082db04cc216845c82a314d4778400986d20db41f49083014e029402a80091822309c0b684810946015402c815117d50b1e00a800b01dd05b602a836900ae0db45d5836708ba394c0888133178e424c06280ff0c1619cc0b6845f1efa2ee423c8c2303ab0c5c1cb416d80aa01645f580a7014a128c0a8c235183608dc2e68c2880130db402c8055213610a41b3908307d20db45c2859b08ba044400c800b06a2138c02c80551ca604cc5ce842f093615ec0a88009171a08d45c982370b9a2e7a0a8c05900aa2efc11a8bc5046e17345e740098032002c1b3835109d2143c1b4836d00b2015c02a8009174a08dc1148bb30aa22e9a076c0a51bbd002602c8055018a03fc308866d0e860d640ea8bd10072031407f860d0c46182c30286170c1e0934052805900aa0054004818d17c603b40b68f7d176a0adc0a840ed80721d1c0d580ec82db102421086870d26192c2328f5f02da0b1c15641d5818a03fc30781d48e871e0c3ca83610b5a0c5c36b869316e21e220eac23500aa0d640eb81cf03aa00243a1803904ea2f5a5cec05900aa173c5f98551045230325c2d08308ba044400c800b06a213a41a6805700aa429c60b8be1176204cc5ce8039018a03fc30585ed00aa0f3c0408b84a14f0064005834d014e029424184a2a14b1b64851c63904c542860d98ee6a13f06d429c84e0a13b) (ReplayFast.packedGroup 6 0xcdc2da873108ae1c942c0816d02220024062805900aa1cec28785ad01fe1cd436b860b0b1217b42ee808103222de25d6c05500b22efc1148bc09757016402a8beb0c122df2303c3670972029c04d8c20839b03a40b681110012181c02a8c2500760c4c0e680c50f0617b4302818f0bba2ffc0c58bdf01d60ccc0408f1117551e0e30580fe8c0f05b40e58139178e044400480050f2917ee074805502da15542a885fb0c0d1c8e73083608c0f30d41b48c288bf703a40b68555046e073602c805517c22faa0b6c1cb027203a41b5872302da073423c85fb0aaa355a2fdc05908f208a46a441cd82da1c8c074836b001200b40e5813902220d9c02c85fb1a9231740e68b7f1a720ea42aa8d4503d632fa2fdc7230aaa05b439181cb01d200243c1836716fe0ef41d48139022217ec3034b7f814e026c00c800b080a11641a64607818a3c9c0e68d3a8bf700b406285fb0bde181c63181cd062e40bc62d46078bf6181c2f8478382da03a41b581cb027208a46ab416d8e4603a41b58009022203141b380a7013612e420283a907920f343c18bc90aaa05b463a4795818a2f423c1c0590a9e15546e7822d1b611c8e00480e903960db41b5802d02720444062836700b6016400c800b0e4632446a7842908ca0d346a183c31e56062c8038d6c8e4703a41b68009018a0d9c391842904da3ccc00c800b069a0ea401680590c16183c2f685f50102018c63781e708ca319a391c0e906d60db402c8dcb045208dc6fa85511c41072e00480e10396422c088805501d2015c3c18ba906da1c8c84347838012072c08a878300aa002407081cb21160444074909706d21c8c60a47838f060d9c5c947838396044400480e1210a422a391c4bf210918a61d4834c839701540e580592135182601980c5010217f430685df03a603f2136c01900160f3c39641cb81d20db402d8059039609b43ca8dbf1e5607346c8426d8012072c074836b00b209b46dc85fb0aaa37a2136c009005a072c0318555039a09b20e5c5f103961824314800901d20db402b8d13018a0d9c30285ed005a00640058723069a32c420e8bb518f91c8e1d483c5010231f2314c00901d20db402b8d13018a01646df85ef005a0d9c70a8317205e364421484648c13015c304854f0aaa345c1168d068c1300242f78ed11e39072e074836b06da382402d80550a9e1554391822d1bd103a607484bb0396016c02c8dbb0f06072c0748609014a026c18181848c13016c02c8dbb046a37fa303c02d0bda020223cc09b00160f2c048432f841e01fa0e5c0e9014a026c09c8181097603a20dbc0a5013604e425f818081d32dfc004805b01d206dc6ac832f1962016c1e683cf03950cbe02d805719da031402c8d4b01c211e401683670032002c63086070bfa01fc040820307522eb46a08f2b031617c42ee8605065e03ac6b3841d0699181e02d805719da031402c8d4b01c211e401683670be6181c79580eb1a82107423285550397359c1b78d6a836f00240748b7f00b6015c67680c501c211e402c8d4b0bf617bc2f886290c0a17b4016836701d610740db8d6b0396359c19983310102063c6308d511e2240bc6a041cb80b60064005834d07520f2c0408c60836f016402d8d4b03d20d9c04d801900160f9c1b78c9108ca0d341a88d41075213540c58081036e3dac63040e9839603a45bf80090232016c02c80570c1237446908df9179303145f9460996fe002408c802d06ce016c02c805706de00140b786230be6181c0318bfb179217ec67f86091b8d2f2602d80571be2342c304c465018a10740754005894a0012074c23b03962dfc004811901c2016c02c805700aa1c1409e8c0d179237446908d3701d24034154860905e60bfc77f8e1a8c13015c02d8d21023200b4304805700b6348402c8dd1014a026c7958da10496086c80d82031902379403f8f1b1d6e386a074c0c5023200b430c86150be6181c3068f2b01d232e47ad824f1f152f265bf800902322f22606cb7f001204646068bc997921c32606c01500b601646e88235045e386c8148de48c1303143044bf38c1217ea396c42906991c36002872c83972dfc0048119005a0d9c05380a50136016c00a8bf3080a0ea46068c2b0912120c1e4814b0e4a30b419881cb0bfa02042aa8c7703d21c320e5c119005a016c02b85f300c617ec0e585551a15072e30680c51eb6072c2ef4c2d814a016c02b8c7f1a3634d404080c51d6e17f470b860d197130ae053809b06ce30861e68404981b029c04d8367080a2dfc02d800900b230341e68c6c981b015c02d805919fe0314053809b080a0ea401680811d7e17f25fdccb700b635d40f38d8497e72dfc0048119179311443824bad80163dd25bfc05b00aa002402b8c13175a03145f98bc9022603fc306862316fe129402a805b00ae2eb4089816e97a33b1407f4b7f80aa016c02b8bad0012304c5f98bc9018a044c07f860d0c46182c1b38b7f185a05bc002c4a700092dfe02a805b014e026c2028bd1006600ec5bf83cb18412f461d485ed00aa016c02b8bad018a01645f6808116fe0f2c61083c117a230ac5fd8315031d2f4604d800b011e016402d805517da085c5e8418f831e17725fbc03301012fce09c805900b601545f680a5013605fc1828bd18452301a5dac03301d52e4e00c800b090a32ca0c9c5350b51)) (q (ReplayFast.packedGroup 6 0x160c27581f30af632445e68c910b0a160c0f98be1195932e6247908110c532de2a88f96990f0ca419383930af616144238845190e2142659c3a706520c9c6104ab395662f845574cb189060e9c15b8329064e07e41e38225196215ec1df859b17d132c61d38caf8026070a656c8c1190e2362648c8b90b0a23144718c879f6a11a2640cbe1144931fe0fc824518ee0e9c0118013064e0ca463f83c7044a0efc2ab8c8105623d842bd84fd0a99320612281f9057615cc2e98be9038531fe15a814b02a60c2a63bc3f318eb0f7c2ab4c6f9cf216b2636ce79095914b61aa852c98b7316c297c4c70a7e14ba633c19709d5318e37f85c298c33f1c2d54c5d837613aa62dc6b10d8531662be8581142d30d60a980aa986314fc2878a26985f160c5f088ca985b16cc7eb4c2b8b0e14fc2638fbb0a5d30a62c38e38984316542bd4c0d8b02213c5f0884a8e3b332464d84a719950016002871c98131a441344c03942228545ffc57f17c12ff60b587a097f740c41004bf5833a0802316c1d10c592fce2c985d297df033c07b4be98aae143c2a64bcd8b662f3445a4be5942228544ee857f17992f862d98bcd8a622f325eeceed11c52f46211856b04c92f362628fd6979723945e4c5b1178f161c2d44bbf9de216b25dec9eb0a62279a4eec5b70b662772295c5b30a552eee0ad8442976b16c42d98a3e976327b44f589e713de3bb42628fb70a592ebe2d985a88a1310ec28446f580a21bd25d6c3df20551c9e19a8726975715dc15d470d8a621c325d2c03517612e8e2988c86839b04dc0e640ed816203b25d0c53120312e76059809082db13ec0b647558a761d52106c5b704192e4e01f8e4a88ef057c23b4b87802207ea5c2cb8517ba07a46c34b8583ca079c6044b838b621b4a5bfc5830b6e1b4a5bdc57305712de612b828e96ef0b7482b4b75835e14e47f549358042003c0e1478d8b3617423c1c02105823aac209814a8e6b06540ef47318af20a4a396c0b301291ca61f281650b9a128a390c04d01ed1c3619c90188e0b0afc10a8e708c2b0ce419b89348c1302b46f04603905220c419c882a8bf713a40cb81c08bc3134401341d38b0e074a2ecc31507560e5a232c2bf05e1107e27f906484db06740fd41cd816a41ba0e5c2ed195e0ba20dbc1b70396207c0d98830839706b40d7884a836f200440a81b51005063e00980ee82e70584177416d8ade15d40a0ceab03b903b610b804b011d03a618981350bfa0296334835a813701141c4806c80b302dc83740178a6e1362005c589098633cc2d340098a6e38e2002c05700aa00140e580e9014a026c0c7800900160d645d1400b86ce029c04d8019001605041b5836d014a026c02b801700ae06dc1e48cea802f0d646784009831e00140748009002e00b41b5836d083e09b402b8059090603b40b683c9039905b624483a906ce016402b816d1a06316467283c308ca02040638d2502e633e220fc367014e026c00c800b02831014396816c802f063c0028367014e026c02b8055002e10143868bae802f0024002805700aa107c5ba803300b22e940c78017075202042fc86150e1a2ebc24180ed1742031c0a08555170a0aa4100441f800a063c074826d86ce30ac136816c831f12e40c741cd99fa15541148d08831f0d9c0748005172605b602b8b9d06d60db468f4005831e072c0b685af0012045401680050bb105b600481cb000a073420f811302da0d9c05380a5013616bc22e8489030210145e345d986ce17622edc40908411766062845d083a176a20fc0050e09074e75a85c0839b002400284291add063e004800502db11146b74005801203140e580e906ce016402a8019001604e40b6818f039a074c0028033172610a41a6846507521c340408bbf17962ef40b9c5f9062e40ba002c0e90012072c0b6818f039a074c09c805900aa05cc5df800500aa016409c8bbf02221e520b9c45101d200240e5816d031e07340e981390222031422b841f000a03fc3c6860d046a188c114817308f3179c2d6441f86ce01541368b7683a704e408880c506ce016402a80190016107c019847918622fc45e6831703220ea41a6841d01d6180c76885d903a63d6a23cc41f06ce04445bf83a90321116680584ac883f016402a841f08f22de42aa8458883f0d9c02a826d170507360c783670032002c0e6844b069907360c78111001203141d483c5039a17840b6805900aa2de42a88237170d07360c783c5075205b402c80550c1204440048191818a17820c7c16d0396044400480c501d20d9c053809b00aa17ec0e6818f083e10141d483c103222df42f0c5e117ed06461b38313014e026c20283c100b201540c8860996f211661148b7a8323029c04d84050752016402a860917ca08b40c8441f822204e45d684a508b21c84189803b083e0ea41e0805900aa1ca45f2860916f51ca602c80551f3208a45bc41918a9e2fd20c7c16d0bf6063c02c80550322300c11a8be48323016402a822904562fa20c7c0e902da044400480c500b2015400b819117de308c189803b0f06185c2f685dd031e062c5fe8bdd0e523fe40ff8bbb05524032394c203043201fc5c0472180b201545f582291809181e0de84ea883f1c941998720832303a418b816d039a04440048367014e026c30384b9080a0ea45d58483091200ec3928729083e) (ReplayFast.packedGroup 6 0x14cc61686ef0ace1a3c2108333112e144c46a4d378b0616a250ac53314292ace7f284268a5b07cc0b38393176a300c2c08d3708a614b422b8ab29a930fa41da4ab39806213c2c08ab317c21bbc5018d770d1e0ccc21344d99086212c19c84d89a6f0e4c0b381f3073a300c2c08d37146228fc6a48a069a6f160469b4d7584ae3ffa67eccfd147d352629b8bc89a6f2acc5f08bc91469333e19083db07412ace2998bff140514b629689f6873b28cc5ff8a3c82cf059c2418e65199e059c2418d671a6e0f1c11181bb1aea06e4053807b1a920e7401384e504be0afc7178d3b1cca2aca6bace6505720af42bc825f1776052a69bc1670906359c053807b078e088c49a8d751a6e3614054815d074e39cc6574d8582963e8269bc2b9057a097469b81c29aeb2dec1728d49029635b66398573057d2dee5bd85d29ad714c433b4ccf81520e9c1938bbb977605740b08ccf057d2eee15c82bd0ae62eea6b4c4091a0d359e12283c7044135662d984c50a62355e72c84da9aa3093c8524d4f8a622f226a5c5b3098a14c46be4d499e863fec0554d458992167c2bd4d39813a34e26a1cee904ca093c5224cb39966169a6a0cc2d0d9a156c7d34d3f81520bba69dc59b0af534e60a5809f00460e9a69bc00f002634d60a580a9074d34ce36186ab190934be2be857f146531861628c609a470b346304d218152043a07ac023002603d25f2c58317c9347e0728264814f00640534d1b882a009a68bc5311f49342e2c18be116c12f965f08b3c8baf163c16685c2814f029c1d341a585c6175a0b3c48302ce06945f24d078b66131c2c48bd68baf16742eb4c5b9d2a3e420d2c58303e60e4c0d28d0b17c222d40d28d071a160e4c0f9858317c2230420488db10ea094462d88d50a22236477686d90d2a324424388ca98b716cc263858d18b5342e45c81a51a0e231460681f30726342c47188e510f2345c7de888b1a330b247768e8b1f21345e1fd8c2f119d342e20485b50b06144428c88191136235c472887911ba06cc19b82510986163476084dc9a133ba47518eec9a0f30347cb8201004a0e9c05483f31f7a072a606c3df1a0d2f960b38be5034b08040d28197078613aa5f2c1f3072630345f24d07840200941d34cdb9f6a3242631ce970b851b1e2c6853f0a5e1b1c35f82c318c51b1e20485b3098e163429786c30d8e1ac434d824d19b611a2681c29119ff056c06a814a99fb0b344e94bd18b4e1b6431c868917a133e62b5842299ef238c46282a905860b8c433824f0b56411436c86390d2a11a413280e51e5133c685285ac99db0b548354ceb8b0e3eea672c6770d9a1b647408fc899c73f341d34cdb827e0aea668c45701e5332e71d8c908d331a646484cbf8b5e2f0a5cfc061173d32f622b8ef2997340745c84cad83a209ca640c0e50f712f3619380230b2a110c7e68257021d28562638c2c82cf120c73281f3072631fc0b380a907e60e741ef8487078e0f0c2ab8215179a308450a8cad0b0632045f088b50b062f8446588db118230bc46c4c81917232044674cb397661b62640c8e517bb231420484630d2e1b6c5ee4a15942a3204656c4eb0a2e15d42bb856f163a110c0a5845d057604241774c8198b2300c6408be1143a28d46178a32992310242314a15942a28845148a3d147e30be20484630b0e3ed2610c59b18e52f3610a809f014e07e403d85110a321454269859508ae03cc0398053004e097c5dec4170af52ec62c98c72963b110c083845c8a5b2f844fa44d9898a14b426c4ab392d60bba526c88d111e25a4444496b882e042c7ed49698a7e1b223d3c0e50f4d247e2ba810b01bd194e085841701bd15b60d9896882cf120c63f81f300f60e4c1d38019064e0ca418d8bcd156608ec12382151e863bec27583bf0ada059c2c1891f05860ac417282e10af616144b5888b11ca0bdc32b86530db638c474c85a7195a2d5248fc1f903e60e4c15d906b0ae60a842e9891f0b0625ae65c8a4c923f07e4835888b11ca233c48f8b1d036623142478d9282cf07cc1c98c5902ce0b941708c2e82cf0e9c193801903f239940f9807b07260aec835824d0ae6174c648816701f62ec22b6c3a706360ca410a84eb04760c9c659856d18420e9c18d81f9057641ac126851912d607cc1c98583177a32e65f088cb163b230465c88da92d7222c4b58b21166a299465f8b1c92d7233c65e8169123e0bf432b8e8104c606cc46b491f92d6247c65f8954997b226c40c8cbd16762d7c5388cbf891e420265ec3370366367469f84a71b3515b61d38327065232cc18d821509d607cc1c98c03109e15b4610c2b1184115b65da81f903e60aec835824d0b0214445f085811222287451a8a2f139e1024263858d0a7e15b2659c59319612ace5e68483074e0ca41938ab3077e155c5f48cb10ae6172c15d4ab383f2120c1d3801303862aca658c57b0562174a648cc91015532b62478b4495670f1c1124a4d8b062acc1278be1149930be4278c81108e2144429883b108a10242d58e8d08c52ace2c18c2f156616cc2c18883111a223c44384090b0e1314743846299232e240aa8ccf0575321e24786f6977b160c5f08886976331646488bb117c228d45198c87139d2ec65de8bb0992327ac51e89d3147e321e1669044979b120c1d3831b06520c9c1c9813f056e32c410a8cb3190e)))) (q (q (q (ReplayFast.packedGroup 6 0x229629e85568c07002c2c08e050c0622ac47288350a7616c445288d70a2a2f1c47148a58a7631d2301c00b1c0a16041c985b30c06143c28a88a5115a239c46f8e2d8a66377a658cea711c125a641c8969106522962d988a50a6a1e442c088e1195b16242d44c83915e36c445448a58b6620a445288388c07002c65886030b6616045f486d30d7e0e4c6568de511b623646d88c82995b16cc5f486d30d7e0e4c45688af1b621444454460397d2160441488310c0632b2709c8a710b638460da8e0b849e098a658c5b3196138162c08393176a210c429881f109e14cc702850f1bbe2132702c84f176a0e4c421884b1bcb0ce429985810dde1b345f0867b0d560ee4105870c9bbf1b4c6e9c6bf1b61373e2c08d96933f14c44cf4607804a004c3034a15813e28526d8c4c70a7e149a6d1c5350a6625d26cbc339195b13142d986cd0d56005a641c51111a931d62d88af1836a0ce472d49c384ae0b5415d49a3938614e429b89a29387270c29d8b0a933f14d4299899e942b092c601460786520c6c303447389d6145c1a6439d9f76149a00cc0490121002e03d8167073a002c23982bd057e097412b8af1142a2ec41d0801900263d0c838821c942b28541774af1813a02a41d08013012241c4111400b8016059c5788ce1117222ec2d98845114222dc5e8c5331777162469b4af1801622e40b3800b0b66228442288bd1176229629987918b0e34da1dbc1b312d9002e1ce83b716f62c8459982c30016213c471888b10ce16ac12786d90dc618e432c826305ee06a423dc23b0439002e0b383b7166633841c9800b111a21fc4448533098e16242d386d9038e149c29e8f688017059c1ce83b716f60b9423f82c316662c84670807b001607841508473057e09342b9857718e60e8400c831b0a2e3d0c05584eb044202cc0d4879119e222b446f8869103611ec44e47919092210c3c88840801716cc2c08be9001616ec36986770cb2190435986d9114a236445684c50672005a452c2f7047608740d48e2c8017214442588430016213223dc1d1066636e21dbc3b708f611fc467447b876e059c23f85b30b022344469847b1149215e6418bd08eff14cc2988a028bd716cc2c08a2b145a280423dc533178d0ede0b3839d142a0e4c23d884f11c62394455888b1032161c2d386d90dae1b8c31c86430cb20edc7f18866876f238c2c385a70dc6196436c86890ce218e4252825705720b0c17c82f702d608ec3da8455076d11ee1ce8167142a1294578847b199e17ac447888d107e20242c385a70dae38c4321877f10ae093c5dd82ef057215cc221850f01f632b44444a15848a300c10e822107420124012809101663ef4798854c88f715e423d82be8eff22342c38257057e0ae423d82c30b8614fc50a88888bd716cc2c0877f10a222b4473881b0a6616ec32c86410bd631d47f1886898eb095c15f82b908f60b0c17c816b1fb604243db477f8b66365c63a8d370efe161c2c58c8110d604242098fda98eb14cc45785870b4e1b5c7188c7510b6150c2eb4c758a6622bc2c385a70dae38c41c98257057e0ae423d82c30b86147c50a8c749b2f214c2c385a70dae38c46cb883b0bae14fc6cec50f1099365e12b82bf057211ec16185c30a7e28544264d498b0e16cc2c085a893d314fc4f44b038a6614c45814af182ce2bc447188d711ca22ac29b8ced8b6230aa578c581073a059c1c985b319da2e8446c8af111592e86299853116192bc637786d3067219ec35983b915e22e82676c5b302ce32c65f48c2a98db0ce400b8e371dd930ae2c08bbe97d314cc29888a695e306a403e8222942b168422181090a261172238c53f1a950e760b3839d08e228542a88f68942b300c1d083290b3632c21cec167073a14545f481f30a1e22e41c98c6d0b062bc457a8a15165d2bc62c1839315e2285445b4af187262bdc6158af098db31644fe8a1514252fa66a488e302ce0e746a4884f08fe07e4287847311ca22ac46788dd0b0e31b41228ced17d2219c0b4824f1dda206418586d703a20b0c321826e98db23942c3888b0b4e1b6437186390ce21a2432c8c6d04760bdc16182cd20d6219a636c3930a2e0ede467889b06660fa41db842100fa15ac11281a904c52fa66018be907ce31b47764d49873a059c6ce850f072607cc2c08d9703e60e4c2878d489b3b07cc1c9850f18ea22b26cbca1511bd352629985b30b0235245e388e09a93160450a4c75915e30ac4544c0387a631d25b4c1b31fd51c9e1f4872696670b642e98473165b15cc736452d87a60e821cec1f302ce0e4c2968b690739002e19c800a873b33841ce8c0317fe35245998af3165a130c2c480090366253a6a4cbff11560ce429b88e319c22ffc00588dc980733841ce8c031b2e2c9a601c5831567229c50a88d4873b300c1ce858115662ffc5038a37067214dc0054b698b262fcc2e782b108e2382a590c2e315a316742e94ab3940628c450a8a2e8a5b07cc0b383930a5a160c5598b6917fe2bcc59a85370b621bbc33d8bcb1666114c2278ad116420cd46a44bcb8b062f225b4c58315de2cac5938a150b6214cc5928c2d0ab6144469b8b28956714b40f98167072636745ff85831796114c1a5845701e63bcc45583390a6e2da45594bcb97fe160c45585371796238a6cec52d03e6059c1c98d97914e235c2c185b3142a) (ReplayFast.packedGroup 6 0x1454005807d07261a6c47285b10b02233c462883511ae324429c8e3a8d37002c0a88e6502ce0e8c1d280a90d33115c5e64693946228a45038a370e4e27da0a8c00b02a21a6c03e815111ca1364349442381ca108a349c5b1109e121c4d1883511ae2bc445545eb942a0e8a26cc07d11ca213c0b385b111ae22ac40c8537067206cc72d4469899a319a0a8c00b00fa0e4c0a8807d11c905465ee88ce80fb01f4005839302a2145426c8487074a267c012851103f606dc23484c509b61ab435c8c830d2610242f5446991b6230423488d489b30e4c35885310d32136426285310b0206dc71b84db0d5a3cac36346999092214c42386991ce11ac62d985811196236c4608eff106111a620485b30b02131c29f858d1b6211a436186fb0d622d842e1415180fa1604005839302ce0e8c1d280a907a60f7c01185151f7a14446c281f317c22aca03ec00b00fa054434dc3b70c0e121c1d243b787f6121c1d183a501520f7c601802306520c6c7de8d85042a13aa0a8c07d02a21a6c1db43fb87a60fea34dc4870d351b1e4168b3311811a6e1c984d90d3622b441b8de511b11a6e4cf8cec8bd7228c4168de5118113662c088db166620e21dbc15110a2214c7508d4882a301f400583b709b2121c0a845e5898a06cc26d452b80a20d420a8c39307460e9405483d307be300c011823b1f7a17940a8852a8bcb2fa45e544d98016059c1c983a3074a02a41e983df00463ef43bf8d8503e613620a8c1f31b0901f62c0800b072601f42f2850f02a217ac6e988368bd716042f58c2f1ba620ba2f5c5811ba620b20a8c5b30b0220e44738151196111a626384090b66160434a81c70d9e11a4778852e8bcb01f42d98581072617942f586c70d36059c58485330a1e1ba47098b508d371604005839302ce0e8c1d283d307be0c6c287851713d21024648848f0d361c042e08e3d1625170629f858d0b8127a65a18b0115ae14fc19983e91c411b1e500800b0726059c2878a1b0ff210242c08b050d8e14fc4f48d0694371fe457c4a0180160e4c6178167074a0ca418d850f09d606a43fc8eed0db2071c57e8cf10a7e14bc4f4c6c9049a3fd22f5c5e500fa002c1c9816707460e941ef831b0a1e145c2f58a23145628244f489f9091e0ccc71145eb8bd630bc77689ff143e1b642998e948bcb01f42d9800b10a6059c28b85e516362ba45a485330666102473645e582ce002c2d983a5064e0ca418d84eb0352280429985810bc92806678824d049e15ec2d18a5a936f093c5eb46938672392c346842080fb01f4005839314022f1c4db85b30b02286c78885310dd21a4c64888d0943730bc50d8193137526de4638a1b032626da5e3cbc71d4216cc2c08c6d199628aa636cc2f10912f1e75085b30b022f1c5114a018726160468b88da80fb002c1db807d02ce28025b0c2c3049a0ae2500c39314022d8476b8b4c96c33b5c2c08b3d208e2c32500ca0116062f2a500c58719b6280450dc5311795280657d87f98a662f2a03ec3b70016059c1c987f91466282403e8a228ff31fe45128a01143601f6204807c8ff3161c3fc84c519b631b44ff47f98b0e336c50e43b78016214c0b385b30b020e4c3fc8b6116362e8436686ab076e1c323fccf5b0ff23dae07288569eb7160468bcbff15bf08cc6a547f98b662cfc58787f9081214cc736833308aa2b7a03ec5310672108434686b30cf21afc38683b91a2e06a403e81f304453cc601281fa9e571a4c64843fb87f60e8a77dca151df53bc60f98ef09e4f181c50a83a69e3700840fd4f118b6616045a689c5167a3bfe29a8cca8a572ffc2d9858117422c346858abf167a14ac2048e3d0b7e38aa778c13f049a0afa6c2c14b1b0a0af2213d055084d3b5e2c085431a953b4e12b8fef05aa165c14d826d051d3b160d989009bcb16cc6f24ec18b2e0a6c147400b8906002a75fc3931d7e22d429a84c5036a149c1aa8bce9d7f26b44d989af0a6213147538fb70a4d3ade533898914c2298c29a84c5036a3ada351c6a30dad35f62d985811062235429a84c71af93ade2c48e389d47093c2c885e29d4314c429a897c9d2f0b0c7504471935a11c44d741938b0616c40c94e95838e36c26e9c5b10a6a1b4c6e9850f1792237a746c50f11113a1e0b584589cf319647814e719b6214444264e6d8b0240ea71bc4c50a62144426d88cd0d5a384e35c8db09aa303943d44c759aa216aa599c1b51ab127be1368b7893a33a9c2d589d093d3290429f8a388c0727a44f744df9da626120c9c5870325002e005860319c22c845998c7509be228441588b9116e217445a88450a6606d4263870f8e1e382a702c5930b9d373e2d985831a961b3429e8e810b9e164c5338e111365365e2c8857f0b5131d63038c7489bf002c3018b2119c2365c6e788ab106a237443389a311ae0ce40da84c3049e423c26f4dcf87262c846708e13133e338471b8dcf098a20a442d88ad036a093c2c98e0504c538de2d9858111aa38dc46c4e13933e39b44cf85b30b021b346e78e811c2620a2736c5b311aa218c2c88d369b2f1604421884f109614cc6cb4e4b8d663212702ce050c7938de26386d30b26381635f85cf0a7a149a63aca150741180e0058603117a16c44228583117220ac29a83930da61afc6d888b718ea143c45a4c75917214d42d885830d9a1aac26281b509b5)) (q (ReplayFast.packedGroup 6 0x342c5868b4d135a123c4d446fb8fee27a41d183df07a61a5c34ccfbd01520e940118d8506360ca427582150aad1a5e3fb89e902a20e9401183a30152052c3038ba1004a07ec19483df1cca01ec1c9895b1fde3a1426c82c30d32160c2d986770d2e1bec47388df0b83123c2e0469996861a645a446dd8b4213442bd452f836a06cc47f41518fee27a41d18c210fee27a40a8800b0a5e12141d183a5004a0f7c1e98fbd03f63fbc363877f0652008c0548e6500f60e4c0a58e8509b20b0c50787270d32289c50f848f0db91c9e3938984941f28d434c8a2e83b315d42b881d889b31364506c1fb057d28062be8bbe82a31fdc0058a0109120e8c1e983df1f7a1c040a849698afa33920a8c4890d8e0e8c1e983df1f7a0e9401281fb0652008c0548e6500f6052c74289c3057e0b0c2b9815109120f4c1ef8fbd133e15f42d98a0d166625a2506c57d0d9a1b6c77685a70b122d6a500c7f713d20e8c610852f801612143fb89e9074a0e8c05483930a5e131429880230afa26b2297c7f713d214ba442c3e9095114be1c9852f110a221c447888310fe143c24785330dd22222297c3a500460e8c054857d0b660e4c6c281f31a820e4c2998be9115e143c454852f1d4d27a6244800a91eb06d447a41d983b214324d6cd8503e630b24d5c57d0b5126a62b38e3c92ef35d4578495b874a00941d181fb004602a46c2494b84ae32723fbc48100151c9e2be8d59035e245a360c57d175d1a5e2d98b0916a238b45ac45e78b4e17962c3858911c114be29f86d90dae071c718852f204e175c0f982c31fda216a238c5870b122c52233c1ad12b5064e29885351061059e63a8862814f112c3fb407d891e1a5c37e84671d4a04fc7e9400b80fa22e40c9851502ce064c03e872700162804288847080171c9c0b3819300fa002c2888a15074e0c9c19485e50b060e4c053853d0bce2fcc16185830b66352c55789ad129614d4316c2411c55179e6a58b2b155e2c9453089ad059a3ac2053ca15014e11c645e8583072611c429a862c82cf059c2f3462d8b0616cc3168ddf0b062c9459989ae8d3314fc6d886c1204d18b62c18b2b166626d22f3c00b0746064c05483a51cca1a622f2c2570b2e15ea0c9c07d001639941c981931402179436389e90786121c2878607074e02a463b823b0a2e25dc2348fef0c5a179c58f8b3713662c8c4d48b2e8c5b06a427585750aee15bc15f8b1d0295179e2c185b30c5a14d436685e71d02382a316c9b511e6262431689ae88d311a40fd4977941a28644bb8a0f142626a629a845a8d8f0e8c1d283d307be3ef430345e5832601f400589a91356160c4f485e516522ccc4d945e5801627a403e85830b66286c363858b0b4e1b6435785e50a6a19da2f2c9ad11e614c42f24a1b9fde270c0fd8021004a34d24f4cc7f1acd26ae0c98a0100fa316450b8a191a9e28424d4c19300fa002c1d183a507a60f7c0128fbd03f621144d48b291f7a26cc2c18b3293530f4c1ef8fbd133e3fbc42285b30d8e26562c58d368ff3160c33b4791876631a2363c58314c22ccc4c445e794d2298c52e8a5f08b7123c374419380fa002c39381930bce2ad450d807d1642292c6708ab1098e162c0058aaf0a621b1c0b3845b1329179e0c98b210e4e01f400587911e4e059c1d183a507be31cc194831b1f2e161427582c30352300c11d8e470bce299a3c8c727032601f400586c702ce2c841c98791165214c46e747919642338475b858b0f2214f475f47919f2e029c16185e7980608ec1dbc5e70b4d064e005879113d2002c03e87270f220edc1c9850f03262c7c59b8b23165e123c0b386e90a6a26ca0c9c5830ff201f400581670326161c4d589af1352123c75a85c08ff316cc03e8167136a14d42878cad16610ede1c983a506520c6c303850f09d60edc0d487f9163e2cdc5918af5165e123c29986e88ff3160c2d987f91dda1b6431c869504c615ac57585330ced2bae575846315d91fe62d98af717a22cc23c8c07d11761c9c3fc879100fa121c57747f980fa22d23c8c7270ff21e4256fc25705811fe61c984c50a62160c56f8c2c8f23002c03e87270ff216cc5958b290f2214d40b389ac8ff30e4c3fc4af18b3e05423fcc7f90a622bbc58f8b371646123c3748af1165d2bbe5778af18b0614c42d986d30d66144c6ac8c85036624da577c5310b062bbc5e58b3095df14c42d98cac8ff32cac59487f915dd27a61db8f268e4f01f442246e99b621b042e0407d801601f45008a1b00fa002c73289e9001601f439386e919c22c840b38a5b0726166c67b85d2956714e433b4a5b944228c44c08a3d146e274c2da85391b2d286e793816707460e940548c731806008c194831b0ae6052c38284ea8ecb1d9435a472780fa2804393800b0dd2059c7934a0180160b6438085d502ce0f7c1d149e997e62ec41728699074d23be0da81b311dd1c9e005807d0dd2059c3808a1519c216041c980a70a7a352c6be40a7874e0094053807b1f2e173c172857303f602ac69c82be8e030b642ea8b7b07be3cc41d346e980fa002c363cc2107451ac672c8c848d3706d472d46938a321a4a26cc57302a3076c286407d82a21454005869b02a201f473284d91df6121c76983a3074a213c41a88d711560f7c0128013063606d419c81db038a14446cc8d9f1ae613bc46e469b82a2) (ReplayFast.packedGroup 6 0xf861f083649a3f2a841628a789a2f0b2417c4d0b94ce3fc47734c0b981637d41b58df8992b32545e14d0798060e8a4f5c93b12be0fa44a346fd8dfa27aa67ec02d00c92d465a88bd520f235c267cc1ad03d933de0d68ee692b3254c2ed895899db14d47364a3d93be07dc51e4ce58b462ef266dc57d1ad1324612c8c90887f10fc665c4330af532c604f854c995b094462dc57d1a0d2d465a88c5a9923096c0134c8387ae101253fc16b095927ae53f82d114a112b61f484ac8c07180c4f54a99953a14fc54c46798a6619e25a8c1eb03ca2f9a5a1c5a3082e096c2bd45c78b8e409c5a1848f16a131fe2d18ea898ef09446784c6d8b4615e41474c699fba1172633c2c90559316e6d79079180130ce130831c8dfb0b341648a468c8f191c37e40d381a2034c2bd4187813e02a40c34c2f882a0caa616cee70592316a3afc75f1dd930860e88e7697ff154410e4be592be07445a84be1866e1ac226bc1b509ad2f76551833515552f5e04e82ee97a335e46ca85251b1d149e2628526979b0b8c3244b358b6216cc59a4bcb859a0bda514c33914512b3616c84948e071c0c2e14a29866e2b322f0cb25145105460a884da899f167c2bd84cf0bc12f263428626858f0b1c26d49c98a7214c44e44bc7891e2abc77586c497633bf41f54baf8cb617e2163c6b3058d2e2e6998b60936f162c4db4b7b849e347a47ac1b516f51aae0d988f48d4f1aac3534b7b9d8a2612518c0e50d9a28c43458cf896c313142944b5783662d5a358c5b30d612d7e0d787bc96b70cdc2ed4b579c161b545c54b498b6a16cc4dc4b47a11e2e2a38dc6d3098a1c6a132ce9b1fe209925a0c1d109e50ed61ca83b4934702d4039499f933e268a59cc57f1ab11c362d985811cb21c32213c0e5084d2cce0548404965f14f41618612965b15f45e44b2b82d639e42dd4b2587ba0e8a591c4150af52c7e1e983a2963b1a2c2ed4b158ad6256a589c0e520aa0a72584c3e91d0d2c1e1368b0584f60ae257ec2ef0575283e16c8a0e95f316c42d98b6495ef0f741d04af181ca0a72577c48d0ba52bb62cd89ee8cf310241ca833307d210841da86790d192bae2d98994940f162c7e885da9337266c29d85331361266e5798535133526066d18a0713012af608486e692ef0b544bb4ab5802200941a64a158aba39b234cc5b30d3116a650a864104c615942af85a8955f10248204aa98aca098a53ac58b0b12298a534c24f0b1609ba533c24105ed298651c82b894bf161c2c5858914e529761ee83df1c09281e29d8a0694b70aec15e80791471292e03b8079057928fe2088d3a9473097412f8026946f13340d34a0f857a01e45074a318b063a4a514ce65074634842214a21965a27ba50dc5b50b662d1250ac6e31f81283e16c8e8493ef0ae473d857a93df0b642e949e986360e824e9c25d099a15ea4e5c9cb0a6614d44d349cb939614ec58c49ad898e14fc7fb9026935326a42998535134926a64e4853b162d25de2d18b7892d341fc2e1495b835a098a3fbc4cd099239723c8c1a91db11a6e0cd81bc8d3316c42da8b468d2f095c17182ba8d27095c17182b88bd706b470545c59fde0b544f7456d86360e9226cc9690ab2159481f44d79dda069671c86d90ad2428a0a8c55f211d002e005848502a20e4c4f484d70bd615b40a889e909ae281c2f58a310a6e1fdc1d183df07a613647de8a29144216d41d283290016171451f8ce1034a28dc6cb89d28b8b15f44f58587091e16f42e2894b19f917ae26c815113d2135c5038a290fee28841d2831b06520e8c1e9809f1cca145c275869713ee3d4c34c8a3e89b3054426b87f713d20e941c9860709b215b651e85110d25136626b81510fee27a41d28607004a0e8c19483df1cca002c2d2894b15e2296a26bc7f713d2054400585eb09ae11242c183a506522d745a28b170a6e16d43668e81129629d42b68e0a89af17ac3fb89e9074613640a8869b184205443fb84d7168e2cec57f87018b62161c2c2c5371355135e0a887f7074a0ca419385b509ae2c645af8537135616142c5857b04ae29da26bc7f707460f7c1e9815107263ef438084d7155214dc55e44d7891e3bb437b86d90db60b3435786390d2a01f4231824d04ae159c1318a7114ae135c00b47018b0e25da34dcb3916962c1c2da8537135616142c38c7316ad17ae26c87f713d20e941d186970bd51a661f4848f1c3e38941b58c328d2f0c6c19484eb015231cc6018573042a1a5a2f5c3a307be0f4c34c44d98fee27a41d28013004a0e8c1e9809f02a2002c3038093038a13642f587010f22112434d479188922d5234dc9a3168a27245ae8b1716ca16d40da869b091e1e446d344d993d205443fb83a50c0e268c01283a303f60ca401183df015239944ad87011fde052c26c89a9168e26e459d8aff1682161c0da84c3001126a62c185b50cee1b642c18bc91d4e2d8a4adc9e90fee0e9401283a303f6008c054814b1ada256a4bbc5b513551dfe0d988188e4f1b547f546fb91ae14e441a4151801611240a846e9836a06cc47b4151801612143fb89e9074630840a846978046052c15f41518fee27a41d28329064e00941d183df02a239941c98697144628245158a410a66123c374897714711a5e3fb89e907460f7c1e986971f7a160c1d28023015205441c98d8503e61bec5ff8ba117ca))) (q (q (ReplayFast.packedGroup 6 0x418e11c8c46a0bb09ac75b82331881415675b82311881401611c8c529b672dcc0ca90631d72312c2768db3200a31227eec23318a6089c62185011fb940ee81d8c40a08f08ac11c8c4318a602fc1ec8f3ea08b0c541cc472384524102080c0b9070601bc6248011062607742768723020141062a88c42a003107c1f1801f01553b0e7618f1e9fbb08bc61f900118963f740ee5001817630ec05b8b73017e2acc6274fdd845e30fc0d0c19f03422b1202ac055016e02aa7a4c229045e310c7a48c409e9f311413f8c369a0334044b3c967188534061c88fdd188931b62a88c5292cf089c114822d188230fc7758c5286ff3d3c04f837f004a141c1b2450d82ae3402193c00f20010b4613f8c4480d7092c2bc821520822fd461f8c3d0aea15c4100832701520f7c1ed83dd18a6312c2868c5118e613bc1768c470b7e0b444b38c6d052e079c0358b72864f0c9c20983a6a083002c23ac3dd08e940ee75b903984f6311281bc13b188932261de8c88825704ac6224127824e311227bc4fd09ed3fc61ba841e9537299c7f8895a952702ac7118f5118e5171e2d98a928b87170c2c385c694e714e429b89a685a30b4454d82c514e52b1621d84310af51bf637e8ac48fdf32043f750178f3e20ac072881e952716d42db8a929ee3405c66a4cdd9ee233741d78c4e9ee30ecc1d58c4c9a973dc480c4353804a06846a58352a05f17f4815c60d1c6d409e0098364a03b3fec79c501b809e03da80cc3ab07d9403608880f2a01735dc3d081b30f39401e08384429fff06cc4af4ffb9dfa0fb27fcd0351d72088a7fbc00706b53fd615f815d05713fb63d988b701ca2132640cc8110a53fae05983cd19053f963ce881302d62022381c58d0e053f8e09d8ee29fbf036c0a4493183ba0a5a483c90711de24c27eec0b7027601ca7ebc04500dd3f4e05b80729f9f004401283509d17028404c8f0d030938a62d58e8b1c511dae2da85b70ed5328e1288b128417082c1038ca29f930b7424a4fc78bfa3f063348e809f3f01e403b8f9e841307dc1044fbb80f201dc1718ade9f6f104c23e4fb5804a008c1304b578a622d5a62ec34918b93e9e1118fa5816202427d0c2b70af5345e24d8f688e070b243818d169f1b285c19c8a0882a314dc0a84a2591b606cc40e49bb878a3c1a4bdc90f144a06bc4bd46e980a23e341a844678dd2119c4dd45698ad2098a7a5cf4b1d013cc629c8f309f33022c112465d9d8e19727cbc3cb1e0d3e3e74083ad1ded3e2e26190508d6314c43584f83893e31ca7bfc8bb01ca21427bbc1b30ebd2d062c88b40944305640a98a209eeb0adc23b89f69eb70b1471482f703e611ea7a6c2511f1d11d61938475074d148e29e85229e6306d40a84f2b9fbe3f3a793c0111eed3c4602380969cef06cc0a84ce599ca009a53dc3e52041293e2cd84a10ba5036620980d88d0f074473b4171894e05c226bc5870a72135a186cea105ba415c18681791c45024e2478686807f00fc0494971932225c40d988ec85a32b0453d82d1149d391e2c881d11c8d3bfe71085d29df7258c48a81b511fd28ce0d681af14653aae75589cf035a262a755c1b3035e25ba3bdc0430d351496292877a850307840ee82811d55032606481429de340c40ff4eeb833a3d5a76bc45f02953b4e015806499130f4c4f44ba7801e3b4a157c255055d2e3e6448ba7171d0716028802706860712769c023069d30ce01280231865198e33186009d8b23343d9816b11113afe430881303a2233275bc19d03b53ad644788d302d61ee2758c16d1d7213aa752c31b15ed06967c18ea482a306942ad8150834b06942d349b78b0626da0e2c05103893aa62bf90390ab615646ab4ea581fe09ca750c17505b60c3274ac53d1f7938f626286b30d7e38f426d4e93848a0c2a38dc57f0e352c5e5ae8537162d3a1e75581de9d030c5c1ad412382aa048c0c04c898232045c6444e7985ba0a8a577c2c315dd39de12a826e9ce3104c24d84429cdb15dc2b782928bc716dc12885e29c972f9c2778c129c8f0954162826e9c7b2d840d481f3043938ee2bb8296865f00cc1974e3782263c72293c5310a4d2d862988b60990b14c46424a9f8b622a7a697c5831a5d1e0e12e87829bcf0dbc01880649567045c836836d0c1e3ccc00380011bcd12a62bf8ab281f312a407c8e988487090c0554e2d9cea03c2712c04100d9388e2a480aa9c430b7c0554e1f891e1b12709cfef05aa08541854df9808a01c26fac10b052533966488ce4820b04141494093815a024a5d3c11902262e9a6f2c16505d9347e1e98404958b347c5624dd39b6e079c6074dcf899a352a6d3c25718fd2c8e2d18b229b4708041114d9f82ae2bf2631c2c918c63b9a109c1f70425322e6458bc3211a2e426bdc1f719ee35ec2944a9f8b6e16cc54f4bbd8a7614d4544459f8b3e2ef2685c2c91a1508266ed82091af1116629d83e908b1365e1478abd054d325e2098c969b0b181c1d042ad83ee0ab2599c09d166507c612081f09afb027c1254d758c0e0e9a6b6c0371efd35a64e182a29acf056c06a810e9ab300847a64d4f874a132c18d84ea9a97004401284729a9309141124d4198060e9a69cccb10aad34de1228d358402087268dca3d13050366193839e80af015c06c8d1a8c7718ec1314c598b063162699c28f02560a5a690c1dd18fd) (ReplayFast.packedGroup 6 0x222a71cc3391e5538b677c8eec9b6728544d546878b221a1a6d2c54716ed127624e8c7281f3123c07c4cf3848a30946a445619356169c2b08cf29afb40d415c4d4b8b3a1a5c12b82e31a0534c62d7903c9a4f15fc26185371cb22f4a680c98113550a5614a810e959f131c29f84f28b0315fc2c08ace9997165406c857a89a313441004c6d81ae098207ac42d01e9314e25f86ea98a3013c6984c4f9f6a0c8a626c04f085a38b2148c29118970a3412c81dc989310b40794c4782820a4a622cd4719f6045c5f34c4382ba0bba620c58b13550c2616c830913dd30fe0d98c36987b16dc12a86ce987700dc19d8663010130de2c186d30b761acc3208c36987314e40da86af0c7230de2b484da9463160c5184c25837e3c5c0e14c239bf636940f28dd497c303944404bbf8a622f8253dce21149e388a2a5c54b0b9d27ce2c48ed886130c241838a7b0ba127c661283ad184524de62a8d1c8c2b185449b894081eb013c07a8350927327c419c89f2926f24dc30a83331271185630a8936973b02bc04a4b7389060e9c1e8496785d2174a1cfc3d3073d1c6e0238b9c8e0b02bc37cc047012119d6240869911ca1124473857d091222bc2998bbe872f06cc1cb82688c3b30046f6836f1bd1149602180708a170594324450786520e92282c2511db11376298871a81ab270c7f782d501aa40d414b44938ac238e21cbc6d509b90d762ac8a00831f008c0c742d181ca212213fc07b07ba407a0d0cd131992045460a419f848a0c1a0b6c5971d820a440b68cca8257395c2f541278aee15bc1474101822203cc6454041819e052a00ac0411f71000e1d684610286187430d86750bfe0e5c001808080030004135819f20f230fa000cd0105a2000400a8c43024e030200ac19f187e04ac61b8001002a3f7462040158342311c0cf8c3f020204ac61b8d0116e60b4461d8117002a06748148c390df200a40178c3d042a06f20d0c2392082314a080c101187e067e1148237033d04061688c3b000202646808b73020206846239047189e09fc82a42d1800202ec4b341a1a07204ac61b80011a022dcc0f08ebd187a07ac62180bf0176141c6278c3b1566312a095c12b034230fa0edc4a70925068683981db1d8e00040d080bf189e34045b9836d205a31b20edc67d0002068405d8c3b017e313c6808b73087a10e46258c5106da3c820d0cc43034204ae00a810102560b44087405b80620dbc03340018002016c0d0c229187d049e2a7812680b7000402d8501024f08b4629405b8002142c0ee40019886000402d81a1187d016e621800100b604040938f4507c60d72093c22f188101ae018836f1a9500062aa80010202049c620807900d5049e0938c4d189634045b98c4f06da0004080822f187e349c0ed8f3f0a26149462941278002040403d806b9e7e36ca000cc4b0e0a00046be85510aaa314c6278237187e05b47fc8c450a0a144c2878c49189a08cc620806b024e15ea624cd0116e60db479b86690d0240641f68c4907523b36214834a9afb09140004c459d6e3af411140018aa2314c6808b730aaa313c6be8237187e311418282ff1876311c00090549d870db403347058e0a36ce61f855106b9341602d80ab003e0d92382c4ed206a31042a890768a1706741138c4084ff3114000c26b04fe09ec13b8c370002311a0edc5011a4d076618c8ff08343141c0d081dc824f09dc6224015802a00840ed801503b2314c11c812683b300540108f56802b005400d8021020230fc114822f188631040ec8f4303f5076661f822f18820084100823718a60f7c62683e318960c5c1f28c51002a0764627822f188208a46218235188e030c011800f00360aa451c82b51872118482786190c3a19d42ec8c490e0a30f40c585df005e354c5b941d9846e314c08083d91e9103f612c81d90db9000608b80011d8601941b68c4b02da2b12000c003000200bc07e8c3d0c223ae433684ed1e6a312c28590048e470fac1d48e4506ff117c248435d846e314a10fc6851e410816009806c8203040461f82050e46314a102c101046e30fa0cfcc6d188504be1b48f9a820304040b08c4720aa0b44080c19f013a0d740804127a072311a080c12f024e314c61b809d040a312c08084ed20e108161bf850703b9067e61b8db31a09049e7ab809d0022049c81b8ecc824f049c6d98c36824f06540ce8c41033e049c61d815302ae30e41608c47055615446208c3d1886087c10288ec9a0b30ec0ab8c471a0a3d5c8024d059876055c62381531872049c0cf819d1a0a31026d9cb73024e045c6d98c531eae065461e802f00c617bc76890092082311a6d9cb73022e3d3c0178db318793d3e831812720ba1be461c823902ba311a682c2c10556201a097c1db013a04ba093c09d1a0a30dc81d8f4f03b600440938ecc9e9f3d3c682d0791a0a40ea83cc1e10a0241e2804c0ff02ba402283cceb720f1341683d84ed013a14042838c53189604041aec11120dd040604e8d05189209ac1ae8c4f071e04021aec31306d208e41ae8c470cd605743079009020541ee04e907183ba04be008812ea0772dcc81d8eb9206a41c483ccc4120ef08cc629503b8a02314c11c82332076311a820c22b208141c661e81eb2081418e83190711875418e08b8c3702c2418a838c15520e230da839c43d189541c608b8c3b02ae)) (q (ReplayFast.packedGroup 6 0x27da863c6a9095943160598220a18702cc00c50c188960a8a6d9cdb30ac7158c21050bfa16a0872078c0d301e142f62bb8abca17706b43af4fb188060fdc7d850b9904e14ec44850b7906614ec4544af795ee002a85ac019044142ce6488c9ca1630ff41f980aaa15f027c05481849bbf14cc1ca8dde962314dc2988b109afb095c6be8abc8383009400981c0a15b40d475c821ca12f16dc84b47938afa1e4a855c1b7194942a62088442a14f00940ff4db59b6a3eda486c6ab121942961fa84010155428e17080aaa13b344c08b8c14a0c7087483182208ecb1d9444b509b98e20f945bb5099832e3fba681c25705aa340c4e1410584b60412757c5b11d5d425e2d98a96a127033414942db85b602aa3c8c24f0f21423e3218a68a11b387c845cfe1058605a47494e3d8a6238f2844c2210336418a81dc25702be0aea812ccff052d408e2bf9050965714e4595441b8836112470a4e8f84923a3a7dfc24f13e5385644e841b112e385429b84891121385644b88411cee202a703c59b1f7d2d860fb8b6099531ab435c8b60899f10442674c7b893e02aa63cce1517032e041d683ab18f12e0670383b318f527c64f88ca907560ecc5c04e1598fa38541d78e088a97166c24f854a895719dc2554e5182c2110a53dcec114f50ae62e88573057127de23b814b04be27da713c0b10129106e20d8892946306bc5ba82410d6e18bc713441b8836225c8448457146100160028e5080ef001403b4419800a1062184c00506112c8e0028b229c6700147194e9f800a3a7a52dc00514b509fe002827e899f00142674a7b800a29ea800c00520013b560028ed4a04300148114a93800a2a4a7e5c0051f950c36002830c9dff001477f41c5800a0712530c00514c1090e00282429c4300147104e23800a388a7cec0051f3932460028c909473001451c4b89800a2e227c9c00520413d160028f449e8700148124e7f800a3d0a5e6c0051f2516060028e7e815700140554027800a009a20dc89d0836160444b9089179940b629e8ccb85861e325e6d0810d9a1b6c2d58ea710b22f3444c4a31a102210451887a895970ce43eb46b1a0ca110a20dd02d0d62164c24e84830826126c68b8bf319c2106c23e8329199e0e8466584430046115c142903a883705740a4841b1ead1ac68168483112640b444b849b19c21ac2564cccf08f91ac684085810eca1b3436d8ac90b0228a43588ae495933a9c00b8ac88ecb14dc2988aca8abb126c6384017867238e42ad855d0eca005a843cec916a140b64499087112a210422b902c8847428436a8b7484cf1024072826708454226298889aa10f225c842c89b0a624204500889c8a4f0e5429350838b1226aa56ec25f020e037a514cad314522b72840c5b311352e3624d8bf296fb0ad40a6450d860614324f8c9f116f900165c680049b970dac6e54ca786260cea389c0e5194d001638980049adf0b647494713888e1c4a39dcd3d1b26129c6c847259786305c2538c148e27115439d8d6f0e4a215c389507f8b6a1b3271cc5371c7141e683c8d8ca0f736346b8907989de36521ffc3ff0aad3bc62998a00856f15ec15b8ef086130b6452583089dfb16242c5891c9a4b40d45bc4ce589963acc1a184ea98af0b9c5274a7b94f638843c64c35875a3ce2293cc8506ab0d54293497b863e2232233c46712f501de03b8c3498ab0eb41f58efd01052c8e5918ce4883315ec20d8419004d24de62a893718ae0ecc69250778086070a839c721203613aa838c3cf1e0d418e02481c2a0bb100c2ab505582663122827c14b0581411e1ef83a081bf051c20d80de9ca301e4728504582ba0acc7ef4e33860e0c3c0bc902285730b6415c49178b5638cc2eb48f591ea245c0d781b313090e3e2ab85cf01720e3c6415041893211f2105c20b000140ee0b0810e80c700b408c80629e8f07547a38e80a07340e4586853b138940e629c8537134927264e489c50a6a2d7281bc1b30e4e42825e9c4c317a53d5612d8f549d3316342478e98a05b1ea4651886ca05314546bb501f8a2a230280cc5b50b6e275a80ac515109503760a7814d19fe037401180a906ca110a804c57f0d6140160af814c9ea7166c18c8e8506c93a6e05a8f5289571a9432a816b09563a6a577c8c103662042255caef09553fc6328862702dd3fae2638b409fbb190437185aa9c5b38b417c4c81990222f27dcc44501e503de011801301ed247e2bb891e9ecb01442748f6489f313e47d94f0185921b8c3648659045a3c027bfcf7f0f6d3e5e0e982390ded0abe16282ae9f0715dc6234f579fbe3a0c0a4478384a206cc3c14f4f86461b92686c5a50a35150e16685430d91330e6618d5b0226343211ac235046236a2348ce57119d099e34882669e9314cc4274f3f86f6110a79bc53311ad3cae2b9857917f53a1624f9014975b292c7424acf8b1a2b3a06ac25b01a90ca61948bac842714d410944b782b212da1eac37707a93be61d59044802b04c400a44b189623faa76cc2450439019e01580669d430a647504ec18b363e0a5a3c0b31f2d03a61b480e88f0714c45a345a98b0616a2386c5370e1906760ce8782971714c45c547f789961fda36ec2590db90f561ea8c528e9b1d3478e4ebd815e3c1a511c57d0b06288a74fc04d1d3d1cc61e286088ae315c43984e59a132383a72bc7b502d6) (ReplayFast.packedGroup 6 0x44445c819301c6143c462881911ba0edc0d581d11842145c20982c304e60694472878d01f60c442cd849b0d6106c606589171156032c0d888b88a43032c17e858b089638e2212c5670849102e065888a84ab0ccc84041b18b16169c36c868901960bf442789951b660ccc22a90808327102450389b7065a130427540cb911e0bf4088844b0816064c0d8882b0b16169c36b86430db216cc4d580cb104506c62d985351881032e16280ca83270bf42d5888f0326102c3ae81b0819719342c58255055e148413880cb08123c623aec58b0b66143c24189ab0b16169c37186590db219343ae8f5b0a4206a42048c75108d1d7641e887710e2150e1278cda8817064c2d582fd0816150c2c585b30a1e26ac29a84830b6620cc40f90cd1059150e225858b0b6626ac29a882a88170bf42d581930b16223c2d386d71c62121c0d885430eba102c5168c310bad1d76243858b0b4e1b7c35e850f1d82435c20781a918ea243c513875d098e39fc85888a51681150e17e85ab111e064c0d8858b0b4e1b5c71889e30816214c1668e1f0906211a205c58b0b4e1b6431c8c750c9e038c07385430a1e162c2d3824f0dae190c08888e118b6102c40e81ab03a206924f1c5a50a2e162c2d386df1dde143c86b848303c20a8420781a918ea1c5440188471082213485881d1140e36fc1b781ee881f103c4c7c07900ea088a207cec121ae39fc7cc80aa881b2e4c5f341b18896044428784830b16169c36b8643108a22dc40788b1049e31d462d81ab03620744207840c8327263c2c585b3032626aa4c7c9e3111e162c2d386e30cb21b6432685b3135614c443a898f1eb5278e2d5888f21ea14c44f1854311b5278e3a28ec121ae39fc055808b044a263e0d48c75109524be04583d0921314d4500488fa1e60bf42c58be11212223c2d3898f125d2426225858b0a1e24242d3892f8dbe1af47468feb101124262cd853d0f1a173c161848d125e16cc2c585a713561b6428e869512122dc44f249098dae190c746890914d124be2c589e3156224bc2d381d1211e1b5a5f0c4830b55263e29f8e8c930b131c29f8b40881b10340d245ab8b1643a42d982fd0222245c4d58533108616ac36b86430db218e42d9858b049e31d432780390a1e2284071880d115206ac2638ea303a2102c0d2491788960bf2484c1d1101114862c5857d1c52148461e48258a66263a3f7cb931aa6089212ec25d03f20afc7fa80408fa70cb480447bd8a661eaa17ec2fd10ce0bf43de858b0b4e1b8435486d90c72213c705864f103206cc77988d70912145c24290ee8f7b0bf444547438366382a17ec2fd0f460bf43a1883b05fa3dac42e4743890a1ef417e85b31402434c2d285170e851ef617e82c79076218c40284c50a6206cc16343b78b16382c1db81e514d10bf68758ccb05f91e9e72a800a85fb0bf43d387bd1006162c2d386df0d7a36742638b41122e14f437988528f7b162c2d386df0d7a1b6431c864f0a1e1ef42228fed098e2d0448b853d0fa61bcc3f747d396f61bcc45e47bd8c7211143ce8b7b101d1e9e2c585a70db218e441f84850c9e11663d38be10fa50bf62c585a70dc6196436f86bd0f7a209422c82fd17fa3c0c17c8d230a1e25fc1618985098e43c45a042fd8306162c2d386e30cb21b6431c85a5054a382c287902d05fa07940f58d471786077c008807088b316942be8fe508ba16cc244880b1026203422c8800904b162c2d386d90c72202441f85eb10491ef60c1858b0b4e1b8c32c86e10d5216941528ef10352149487c8c7517fa2f0c287845d0e6a351c24487bd03d20bf23dec90f0f7a242453f890aa1f33bc40d4858b0b4e1b6431c8e0b107d3bc62d2845d0a1e060c2c585a70dc619642d282a51de243e487e8bfd05fa43ec69e50fd8306162c2d386e30cb21b6431c85a5054a382c87e902d8b16169c36f86bd1d8a131c48b81d116823ad48169042a1fb0bf487dc23b03ca087475b8d46a1f3162c2d386e30cb23f9417e822b05f13bc624485b31de221fa665c51721d50bde11d855119960bda87bc2471e560872875c58b0b4e1b6431c90eb21ee35dc327884aa1ef122487450f58b663102879c58b0b4e1b643578887179e20fc0d9880892e716cc50048ef91de241c0d78972a1e314f43c64e7d9cfa34ea7becf7d04e138e671c88d6a1df226c3da88cf14fe22aa876c53115d543ae2d98531188143a62d9858b17d226aa63dc4a118f540ee29d83331b6535466a888409d0b2ef44c945298a7e14a2186c29906191426742850896fb0b8481d45e38b06178a249c55909250d4e0ca835282bb05745be4e858b363a1225bc0bd096d439e1588f2a9eeb0ad47ba4fc38b663f0a0b6c29b02d913762d984dc892716e4249435380220d4a751c5831d4543962db871e94c3292c53050e382a62f32870c6910a62437e44387b102d6232a5fecbfd109138e64558e3911711f8e19b83350fc53fce3c6849f1c412abe14e8f5f155d245e29f89168437086c7f950dd82c2174a86dc4a11ed12d2e2c5858914dd2c0e5818b4aa16b42d476c42159cfe08547fa50d98b6e16cc49450d785ca293a06fc25f01bd435640685331031434e42d853310cd1bee0c986faa1a316c48674a778b6216cc53b50cf8b662392866c4c7081226da865ce210a9943260578220a087410c53449f782be))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb0c16c8a6903a22cc2138c50f0776032c53a85a70db218e4605880e83cb0eec06589fd109e14cc65040cb8776032c2878dcf03be00e42d281e5048a352476c860903e6219c42d880510ca131c2998b510b120a8c09c85a71a6e3a4c36c82d9038e14a443541e583ca032c28782710a2e216c199885884e309c436c85a705e7162443242718c721a242108805162a20820f2c83b0197162c0f285a70dbe1af4065850f0776373c0ef80390b4a260442782451a9214cc3048a0512162d444c282a30272282c6b78d3683cb3284065c50f0776373c0ef803901960bcc2c585a70db218e470586d70c86093c7b58dcf21aa17ac63982451a923b643048b510a2e394c1858d3705860ad41548a6904e2079c0f28f29176d0bce2c580cb0b4e1b6431c850f0776373c0ef80390b4a43542f5851718e609146a48b9316a205ee22882a281970eec0bd850f1b9e077c01c864f0a2e032c57588188197373c17980cb048a352476c8b9316a2394c7b0830a8197301c413882f019620a2327c17b00720bcc28b8b2d11a6227c40e88af0197301c065417b8b16143c1dd80390b4e1b6436f86390d7a145c596817b08a21bcc29e864f16f63bcc7f68feb0f3905ee2c585a70db21b5c3218689113e207447088af066607446038c1f14d220e40bd82c31d2519be24d8aec81970ccc06543bb8a2e2d221b8c0b70449032e2d686df0cde1b6433880cb07d20dc41dd805f00c23c2a5a4cb49007225542d28d491db209145c98eb721822d425a4d0d50a1e3bf42d386db090215f483f881092ab2554410895519322d246204c9992aa31ce64c882892ab32a44aa8c0718e614ec29a8a5692ab20046658a010b6a16cc4aa4ccb8a762032654c9811943318450045658b4e1b6431c895b0aca26aa5a4c48116913266299883498e706b42d4495589022552637c9ab18c316cc427492d965a28042db892c987b1b642d98676986315f433b8b2d0b662c62610c59b09362e3c4f78260983f1ee44298f89117930766ff8e0306da303a60dd0811401302e422882b0bd62172603c1ad18e930166d98b2d11790ede6d983b697e3203429d88008ac7158c33b4beda04a0aea582d03516092fae6a98d391fad26762aa83d0812b0254658872c8ebb26ac3ae899b0bb6267429989b897c310844cd4bdfa06a2d425edc5370a72261a5ecc5370a7223c2543ca870a7626425dec5870b623bb44d586d911f212a429b88f0904b3a145de882491f323e429d89409797374c6c44bc19f9610625aecf151dc60f423f8c55116b91f9e00e801f09a51756861822087b31fc41ca87e687af0f641eb85d496bb153c0608e22967b2c3459e839516b92efe6548bce974328344f88e2e97373fd40a54b95833637620fbc1f72066148c7e1421b8092086a58bc6770c8a391a57fcba1162d1cb6713872d0aad1d764cd853b0a6a176c57f42c798161d741634b8f882634ea047c011011d2dc604c806c94531d445144b538afe3d8a594c3df0b9d2b5620b8e7c95a710e44b34acb8b6e16cc54e4ac1971e32645e0811519cd00be0178ec2955f082c65047fd8afa2cb44d5858908e21ff45608ae316122d4a539ca73155d2b26446816b11a12ac6658905c955f2c3c29d89c6953315fc7c549f183f63fd249bc6cb13e2045449b4a2d8a76229a513c54d0aad1f663ec8acb0fb9245e5e189171ab9281e54c8aa0858b15e416249e38026009403d8419074526de56986c915a91d567d3821c8ea326dc4f18b288bd317a43aa875093c70ccc19b8b0c936f0cd419b8af4925f10d4564491786d6357a487c57f1aad09ce1398bc28ef301ec03a8c790ef122961fe80af07a1223e1b58da08bc3178401183a48007031c00145ab911e16ac1b5836f1c35223e70c8c1b06da385a3c6cf9d04011e2684a8cd506d633623aec36f06da37c238bcb9517351b2e66e8f7119a51ac601183508d470e8c5928c728bbf2ccc36545d7899a13aa2d5cc1d06d2307a2b3cbe71b760db46df44bd897a38d21dfc3bf1a3d14861e4834a881736341b68d9084e709cc6b1432b877e14b217ec2fd06550ede596895286ab2f6c5ef836917b10cae1958bf086630d545e7432b97d60da45f642fd85fa0dbc1b68dc685fb372c6e842c7980a0da460342af9cb20abc3c48c14858b15dc19542afa1220da4608427386de3572129c57f177d08560ee829281cf3f2c85940e38d46169a065cc6f095900e6065803910cd032e065845105f9032e01c88610b66032c50080390a6a2082065c039107600e4065891704e616b436b86d90d12217442b80e701c6145c42c82af08420cb4198850f10ca131c62d824d04a6177c30c82150b12178a10ac7170b5a1b6434a868910aa120c42f8aaf10d6166c2078ec121ae085467190b1125e2a4a157c4090906217a139c039058d06c61288cda819700e42d990d3140100e60658039109e162c2d386d90c72069641a85eb1031064e79888348073162c065840b0b4e1b5c32186d90c9a213c63a81a9049e40fc01c81a5091222e40d888790b6e0b141578c6103263df20d8c0cb0072213c2c5840b0b4e1b8c32c86d71c6231d40d4840f11ca175c1168bca834b032c46b858b0b4e1b6431c884f0e86206207dc5b7188100e60d880cb0816162c2d386d90c72213c48b85b90a42193c63a80390352093c36b864305fa) (ReplayFast.packedGroup 6 0x3a4c7218dd68ebb3c34122853314e22cec049848f1c3e14f444282c30aae2b6c0bac1751d25005e77686d90c72161c2d88713135614c429b80170e7f1d0c52b47138b0e16c412a86f78dee26aa380c29905aa067a37bcbe911ad1b5629b87f882ef158c2568d4908a205dc36a86f7090a161c3d5870101ca1c4c65981b312451c065418f77127d1bde38086d5895a158c6a4845102ee095424286919aee342443a41778b4a05dc15182d513863a4c0a9817d1bc505de81e819f02ee2f3416183f71d2a1b22338c3391431158e2b188528caf3ef429e8e3c802f251400b894e8ac7195c2b1417582ea429232bc7011085158e12a884a895b09542b184ad0cae29cc7988e771201195e42984ad8ac6095425644d7940a0ce450944ad977a195c26b84ad0a6e20a232bceed0db216c4254881e8ac7095446d8255106209542b1464f8daa427a2f2cbd506d636322e1c33909c1158e5168b2c8a53095446d44ad9cee207a24bcbc91e4111ee29c8bdb0a6e1d0c4ba447197b223e21dbcfb51f990d76157877885f3325c209835c85ef0ccc1db42558a1e032a082c56f020a3f2a0a3c10b188d049e5f68b051a95032e0658255088a051c225857d0b5a30f40c185a50d2228041538b6a8197145c12a844b0b5a1b843548445028e0be443f8147024e032c2ce82550b5a22ac29a86e30cb210442d28829054e11c417b8bfb04390be62998691119e12b444d412784aa145c0a380cb0b4a168c222847b099a112c0c185291d6a125c15381dd0902049c5b58d4f19fe10e416187fd1ac234a46b282f9156d14a60658255089611ec266814703ba3bb436b8e31088a16941538481024e0b0c2e18b2c892f0a9c1a4447b819609540a385a51296327412c844b054e179432744718b3a0b8c6928692876f15f41db86d90b4e156450a43b78d12158a17cc2f91c5a195c36d85a70b1211c42998b6286bb0a14221425586ba14a42d2835d028e09541538dcf019611fc1db8c570de6352c1008da30eaa01d423d43b784aa11fc6e7835d03ba16940a382a701960edc24b85e50a2e1bda2f2cda300ea1cfc27586710bc91cfe0ee85a30692049c0b082ec8def11fc06585a304ae3e7c5f6829305863ec423c823b044a2ac42ab860920e2428c29e83e316a20abc364893c8dcf0b8c6be435d84aa032c6e784510dee0d7417382e30402368c245875500ea345c23dc0871c450d761ae814704aa114424b80cb1b9e1bdc161847b0dcd1bde0ee8abd1afa15dc87b8da31e0e13aa373c5ad0dae38c42d285c38dce14cc45788a90a7e170a373c8cf11ca237474c88c48bcb13ac0258b2288f7077406581090b4617946d186e70aee0a5c161820108f611e2373c4eb192e19c687b8f068bcb032c12b8f9f1b4e35f464b82c305c2132c23c8af7026608ec56e8225043a3f2c04382b51e8a12647db449790fe14cc4454255892e0954294c5170b4a117224bc47f0a2e125c29442558a2e125c12a80cb140214a42db85b309362c8443c4529940216d42d988c4892f266c85c85ad0db231cc3448535207622aa12ac51704a90ede34c85e51355095624b8147058614a41db86711402156412a46718b5a1b8c32c899b0666435443f8a6718e50d761ae867084ab169c36c89ab1862095459a467193562cb48674497892e032c6e784eb0aee077455e4497865a0ede2d686d90c721a241db8c0513022f842b5895b18e50ede5f883b68777145c22e43498aea3e0a1a1cfef138640d437341478a2e048a073c3490686039a091c50f0246091409180cb0ce2125c06581470dee193a0a3c4810d320eec2d181468def0b547f789c3090209b613686e799fe0a3224bc123048a032c0918671092e193a338c55116ed193e54f83bb94020eec4c08c73104a42ec4e5449781963fbc0fd8421956a175a091c50f02450a060ac8bcc8247032c140812305ba31c421c838398963f62091c28102460e0c24b830e8247112c091414784ae0b547cf8fef13862c14812814712962e1c7e542818196048c2108c710b3a0b742088281085210e471d84ea8a5342e460d442181960a641c1849708420c2a24bce630dd6289a210c0cb024609f41618411085213ac26586750dee1b24246853d1fb62dbc2ab4383888a048a138c2d50401048e2d280cb04e2048c210845d1b9e3a8469085790aee096c7ef84eb20e6122c084855d070604f40bc892f18d2320c24c8a2687070e0c5f544218b4a09c4065829908b9048e2d18421044a3fbc0fc80d51f3e0b5412b81dd16f22fb414b8bc1010e048c74944218b46270c7f782d504ae09b414b8cff0826274c0fd42718842032c2758577099a09c469a80cb084213ac2bb856f0aea125c623810b084213ac2b78575019615dc24b8c47021214a224bc47f0842032c275857704e20a6407985290ade247c0a6849701b914a621080cb1f9203cc27584cb099a0254558807300a6009c2f48b2d0e7d09c616a847f060e2c14138442181963f245588f071a92032c7e4847f0d320cb421084510a5216242d386d90d12307a294cfed1662215c51d44218b0e3bb436c86890eb90eee5f8892c84e3095c16a89c319fe1b9a0f2c53b1659032e1dd80cb10ba0eec0658dcf007207941388d490c12143c53a85a70dae190c36f86bd0072203c45c88b7130a09140ef85a516a20a8c09c8d371d26)) (q (ReplayFast.packedGroup 6 0x283621e8c4494070d3c62883a917ee32aa4fec0bf13eb08b46d749f197ce36fc2b3836f1f6636e24f3cd4717ce311408c8f67195527762c98e051f46174231ac1ad1a1518c624d8ce08427084c31a863093b31f9418348939aa2224a212c68f0849058e5fa8f2b213631c410081fd052e058c0cb8e93179a35224e9cd7700123dfa4e2c5150835260e2c8858d14f1258e28a834a8d8b251c50481ad13490c5618a83af20222ebc040400180022aba297cefb0d8a28cc29789828d8b258c51989c48c8f05947a2458f8306326a137c58f04de191c3624265849e0b3413249d18a6a35ea4e7c2410c6706b4109863319ed272e2bf858313e9265e0068b70932314cc6d8497f89d6132c57b497d90a2239c43d8c2d111925ce5748aa305922a024b8c89b0a6622424a9c86911be074440d494f96a2206a4a2c1bb0372009a4a0c5b119022d9a49fc57b127b0664636492d9f8a126c5924019815e0062483cae115d214fc572475d8a1e145c7f4446788ce05ac3ae890713ce06b44cb4927a04e01c2491c45300e601c404e800f021d05862c9843902c22fca48fc58713550ba604e82e882c30584569491b87563cf2486c0b9015a0f42482c36907d9240e7688ec71fee03fa3f9cb0f14aa0b3455247d582ae05645f947cf8fe61f3c16687d4830f061c37549019b3e0aea358c00f0d610dc678a837100e523e64f8814b141923be0c780ef1922424a2f2c5e51b1523b612d8e828197122406548eb9cce0c3a46ecbcd04491fe63fc84ea91a70d041a384e319222c8a467c011037602346d141478b4632440a38026914f07743c44885899a06e4275486ba19242fa3c4c5a30f110d4e758835303b9194e12d8652906314d4414c4c71f851ff62d885b5167d1fe60298fca8b430d041a38c9086870b541a185a11a051fae0d98b388f83022c0604291909e06cc14846ab921a1aac0d789788523213c0da88fc8417165c14840018002082c1078cb48ef31de43dd81b30f811e2612d8df48e2f1e2438b416d84ae0b540b643a59f9a0e923f2c221044a065c13847e3866e27f23ecc5390fb11f765e682208fb306d448747919b32366c1b683548ef306d45af475d89aa23ba32ec65d194d1cfe17390b08e2740f40bc80fa8def02a42a646919672213a32bc1f3171509fe13f8b288b0b00946574017837e005a2b0c4d5036d002600484890ac2161487685610a6216cc615885c8b0b158429885b3188220ea2b2c24507f2195a2b0c84f10ce1dfc63a41938326213a2adc19f0a2640f478681571cc642942a68fbc8ab3008c0a541518b161e4426b400982a2002426b81a918ea216a0a8c8430013002426b81a902a1002641d858b09ae06a442784c50011135e12a84d7114e156426b825512e6235a2acc4d704aa3cda26bc4d7115616cc2988a0089af158412a85a50a6e156419a8e15088e16142b2855b0ac20b8c29b8559109e16cc4d585890c92135a2b0c5610a6e1204338c699140115862b08537165a39dc2ac833912a515962b285370902171c50045658aca161629b8e770ab20ce4407456593ba158e29b8a008ac314dc59686710ab1156e00b80388ab315f42b0855b0ab24142294cf49140512b62db890e88f72cb464084d888e31f943f583330fb90a063f187d882ef16cc6ef40fb848a42d200bc0fb002e35240bb82dd18e2426c1408e9282ef005c07d8ed91a9211c4294817703e611ec29e854709ba436477e8585128911c600b80fb1db207cc2388529036612b429e8547177e39dc29b8b111f7e295a256c4ad002d14a600b80fb1a9209540bb84ad0a8e2d2c12a90970ded11c612a801701f6352412284710a5214f42a3884f1c7a1b7c4e84529802e03ec256cd4908f73c347de80b314f511c60bb83d793b2280c4e785b70b163d244d5417785b23a4c5108bcd0a920f5c7de40fb802e09540bb80fb1b4a267c238847b21b212b47988bbb11f512b6841891288f7267c6d28e7713ba1594841897e88e331c42ce8fef1eea270a07dc177002e095429480fb08f611c42b1447b88f639da07dc01704aa14a42568471120a03ec48144ad802e09540bb852908f612b42b2c1af1d5112b64b7858b0959158e79888ed01f623aa256c9ab1d5216dc0d7897088f711ec7ee8bda82ef005c12a8177095a369440a899f0ac6425c2be89ab0b76157c2c4864112b627022b1cc6f0b1228ba256cc7116ee167416e8fef04ae10e4775829682ef095400b852902ee11c449380fb123505de12a856302ee162c52a898b1d56291429d90e482ef09542b1817713561594256417782ee158e4be8a03139e276429d80fa8a53169416c8a4b0b363b0453d90d7061216041518179061512b62db899082ef2a1c2d382510db218e44ad8830802f005c0bb8563115e207429b8e7682ef14a400bc1770ac612b412a85a51db235240f980170eba0a8c38986910e7e2cb2348ceed0dc21aa436c864d0d22120446588751182422c7c8475da07a067c73180af17111c4e16a89c31d26398c8714017965a1c4c00b85630e7f14c429b880d1eee2a2200bc4ad1dda1b6431c85870b62158c3808017135614c429b873f1289005e256856302ee35243048701002e120477686e10d521b5c71885870b6226ac1228d071db23adc12a8b030eba25045858afb14aa024c2478e1f0a7a14741618557170a) (ReplayFast.packedGroup 6 0x16c27b818918d602dc6a380b501762f9c6d7828502ba36ec21e8cfb00fe0324696831d064308ac6db407f8056186430d85f30bfe019c11e807e863b411401742f589f236f2142c9fd1b7e13dc02d8dc109221a8434183f0816f062463589fd1b7e016c6e0802f09ee02740b484a7016e36dc1428cfb05ea36e4248869f0ca218343138e3702de32ac18e8c4485eb0ecc5d88d6c816f016c6e089fd1b7e129c0b4818918d60dec0b7817105ea36bc05b8be7188a10f41908dba86f7016c6e089fd1b7e13dc24b418993fa36fc02d8dc1005e027405880af1b5e351c253837b050a36dc17a81710c3e0624248428581ae0a14087849102223fc21bdc9fd1b7e016c6e080af1a8e129c05684f7188a05bc7d48626863b0e1c0988c92856f00bc2bb85730af2080c10382b680b727f46df831d1b720dec02d8be71bce17bc763812f08e90dee1bd805b80b611d621a8dba80b70c746dc80ad18d600dc4fe8dbf076604bc33385ed00b50dee21c831d1b7227f46df84351b76027c04e8c45179a31ac1d98660856f0adc6d4431d805e27f46df831d086a10e46dd8cfb096a11d45f3906d0c1e0dea23acdbb016e0e1c23a8dae896b04446ee8111005e2f9c08a8cab01a23aea1bdcf2d208a34b218ecdb70132027c1bd8d471f260c721bdcdb7096a0dec5f344b593fa36fc251c4350a0636ea02dc0ad010231aa017c54518d600bc02d8db913fa36fc1d980b71b5e13dc1f6867f0bda28821bdc0b7063b08ac6d7405b805e02dc6d7854518d627f46df805b075a36f4116835f1b85016e01780b71b5e151463589fd1b7e13dc02d8d711ff62e9202dc02f00b60e1c0228437085e0c742bd84e70bf63e52017c54518d627f46df837b1b76016c27b809f013a02642e58d47096a3e4c2ec802f0cc236e41c2860109d236f420d84a308be3d1a330c9fd1b7e24143408669025d00be6d78d71005e3c245d2460186360e1402884e90a5617ee244834e8bb30ea402d854518d627f46df83ad1b7a0ecc7528db88b972f9c4fe85031b7d15164fe8dbf00b60dec6dd80ad17ce02bc6a3850388722acc67d437f89d22d421bdc43500b7027c02d815d1b76076e1bd843b08623d3a0aec09d013e27f46df8dc1094e351c5e68c6b03b636f41bf809d013e27f46df84a71a8e2f3463580bb1b5e057404e809f13fa36fc2538d47179a31ac05a8be709ee40720edc9fd1b7e129c6a380bb1b5e027404f8bcd18d602d45f384f702ba3f1c61a415d8406083c1038a191ae1016e4fe8dbf1b8213dc0ae8dbb00b631ac0ed8d47016a02ec5f38daf005613e46de83ad18aa08f483444f9816a2f9c01580bb1b5e27f46df84f706fe0fac834867f16a217b479c8203040e28621bfc9fd1b7e027c1d483b313d236e20edc1db09ee0c845f380b71b5e089c6d485030d0219fc33485ed06fe3a046de437f93fa36fc1af8ba51ae239bc101808486bf0ea41d99047063636e2190c9fd1b7e13dc04f83210d021a7c1f583a9075a0ecc6de8db906fe417a190c05d02d213dc4fe8dbf0cd217cc7698111188a046465580cd025e3aec6dc41db9b8608b46d780bb1a8e13dc4fe8dbf1e421a0433e8321031215140ed432189ee19a41af405b82ba36ec0588daf00b6196c6de8317016236bc0568be713fa36fc27b853d09f20c846dc44f98062246c1d590690d0219fc0f586610ce6089c19e8bbf1df10c860588daf1466012c6de80b1015a27f46df8321005e08642fd402f97ce2d440178d7086430c5c27b866480b727f46df84f71f5627f46df84f707e21a0433480b11b5e02b45f389fd1b7e027c115822d1b6e370c02d83a11afe0c444f18f350b963c8a02dc0b11b5e089c6d480ad17ce27f402d8dbe82bb27f46df8dc102ba36f419084f918d602b40588be71b5e08b411385031b8636a434090470be6016e04583c51cde36e45a8805a89f313e430086850a0513e66e0815d1b7a0c8427c8be7016e36bc1168dc3208e120c73244f982ba36f42ec8daf017613e22ecc32109ee08b42818dc30d02411c2f983a900ce08f479c44f982ba36f44fe8dbf09ee13e42f785f703121a1439144f980ba13dc27c415d89ee140c340867f0be619cc0ae8daf016202ec05b8c6b17ce13e65068ed282bb27f46df822b045a089c6db8dc31b5213e42ec845f08c20574696450389ee27f41f88dbe89f307646dc44f794060d9c4fe8dbf013e13dc0ec84ff086a27c47f48dc1016e02b405a8b811b5e31ac6a38a210bf206240ed85bd0a9913de50189fd1b7e027c6e18a2d1b8213dc6dc8fb309f2140c21e8cfb1476196c6d780bb1a8e31142538795195610b4069901a948b08e46db4a3b816e27d227bca2d1b8227f46df836f17ce02dc05680b51b5e31ac6a383b309ee2882516c43514070d9c4fe8dbf0ace36ec05b83691b5e36e423ac4750cb708b46e14475816e36bc4fe8dbf015a31ac50185f9045636dc30086850cb6289c5168dc108ea36f40ea845f1e761ca223ac0b71b5e08ac6db84751467089c6d44a2d816e36bc0568c6b13fa36fc05a8d471406289c27bc6010d0a129c1f74475a1ce11d427b9060944f27f46df809f07520eb44f48dbc9407011451083a9075a36f418d8a03069a10b46554a21974a2fdc6b88cab026239a2501ca03065e13a46b84a199cde36a24fec9fd0a9e370a50ac4391889))) (q (q (ReplayFast.packedGroup 6 0x32418d8dbb005e0114036834d0752033c655802b025233ec5fb89030bf1032618d83e7019e32ac1b38567008a1cc47268ddd08960d346358d4702520ea45fb902f19f501a621a8dc106ce0f6c7f4802f0192391422f80691b7e10142878445069501a60678cab005600bc21e8cfb0e9a0fa4098806881930d9c01783a9077a0f14635813119f63f5c0644131819e32ac015819081df2f9c0158db91f5e36fc1e980c78716314a04dc1450bfa1834063809b1a59031e0158f2d19f604a4771409b819e32ac015802f1e3a33ec0ad8ed480c70f4c01780c700c62f9c1c681310809018e03185f50c4a0f4c017809b0716101204dc02b094a05ba031c0cf195600b402e802b00c60194388831b0dea026a063c0cf195600ac69680c701de2f9c016815d0c4618842f9861700ca050c09a871082bb36ec0778be7019e32ac01683d3005600bc0b784a5080a0d9c1c080651b7217bc7638f9a81df34b41e9802f071a10140778de118d505160678cab07520f045fb8c6a826b117c71f4131894a04c425f8d468263033c655802b005e05bc3118ed50c1a056c07440ef819e32ac01984a50056031c25f8d4702de36ac31082030c2e050c7af845f055207d41cf90a71b5103a678e8cfa81a70df409b807281a3379c797891a819f00542288fb8819b0ea41f540c9887a159a04dc55516a1019e1f280aa809f0dd46dd403180563b747694015802a115403380f2802b00540338cd0802b013c6dc80670056117434e8131023e351c5f38cfb00620054032809b0bde3b4478f826b0187002444e4015809e36e400a80b7808236fa04dc031005600bc03285ef0be217dc7638ed10cbe1a147998007067a0ea404d8dbf1f023e6c6dd409b89463c846e0404f809e019c80d40858a3615541bf40699e0e31aa027c0cd19f6033c696802b1e5a182c2f680671cea0ea4358804f1b7601a422e869d0262351c5f38ab31b7e0f2c7708c6a80d3165427180d2809f013c0338e9d06320d341d480691a5a406c01080c301a2033467d80850992167a042c31900563fa41f08f6f1b7a370479684610c16185c339814507360aa4100870680d3019c0278bee806f04bc01b83b30cb9019e22380411b7e01a4224844b00cd01a622580411b7e10b46dc8015083a00ac0178e2517ce00c46f385ef0be23b4432f8ca7067636ec003843d01fe33ea00ac02f06d20dbc6dd801517cd019e2168db901c200ac1d983b118d6419c5f3836f0f9213643f040418a9e15544fa8dc2805701046df802b1a8e044401784bf0302055c6db82390456370c2a98dae8083044402080671e2a2f9a033c02b1a8e04440178069008200ac6a3811102ae05540338cfb030604541838dc51955019e02081111e2a00ac6a3815519f604445f381151f7232aa020c08500ce33ec0208db917ce0454655842d201902160208db9022200bc04d4067887a31ac0158d4702aa04440428f67195600cc033810f001e0f9c0178dbb016e36f47c7836700da159a05bc02b1a8e05540888d67021e008c0078021005e02dc6db82311b52296c10040b782aa043c00d83031e8634fc2cd827e810b019c3c4802b1a8e0554088802f02fe0c0c4bb8db7052a1b4412c823120d636a203fc0cd1d75019e0208db9070a00bc08880411b72026c5f3802b1a8e019c5a884e901ea32ac08a8cfb02aa01a625d818080cf00bc08880411b72026c6d783e71016159c0ec865a80b73fec0404041822200bc020836706de01cc5f3404198d60ecc1f6867f0bda35b2015c111005e00ac5f3804119f6044c3788caa808300ac5f38111008236fc02cc02f013636e421e83911cd201646dd90671ae236bc635820f01d101060158be702223b8a01acf1518d500ae0b4805d188a10f402e8169142a370408c8cab188a03340888dbb005634b4079841d085a12046dc871100620c4c077818f008e31ac18a8c3b076636f41d4839f1b7d00ae02e8169023232ac6228111005e056c01a802b18d500d602084830df100ae6dd80cd0056016c6de8ebb006a36e474083af1ded016e0ad80cd005e3aec01a8db91f36199c2f68d6d1daa36fa01ac0cd1d76017421e8710805f026404e802f0ae6019c6a3803518d602b45f3805b022204644f38cab008e23ba02dc03518d602b45f380b11b5e016c6e080671a8e27f46df84f7044e36a403f821916a201a410f85f680ff00d463580b11b5e00bc0d181ff05620c8201ac05b1b82019c6a389fd1b7e129c27b807f07d619fc34185ed0c4a05c40b78081022200d40158d7117ce39ac6d7823f010901fe4fe8dbf0766289c6dc4067805e027c04e8bcd017631ac6d78067195602dc30c807f0406081c15b8da91a5a068c0ff80c71ee501fe05b85fd013a027c5e68c6b016a2f9c015807f13fa36fc09a8c35010636e46de83a920bd02de0338cab013a027c5e68c6b016a2f9c02d84f70cd217cc769811519f610f46dd815d1d020bd2033c09d013e2f3463580b517ce00ac01785730af213dc4fe8dbf0132034405b806703323a7c18881c3037a135427482031b720ecc09a86630679019e04e809f179a31ac05a8be7005602ec6d789fd1b7e13dc5a88d7100ce083c2f8822d0bda370c61a808306be36f205bc0bb1b5e027404f8bcd18d602d45f384f713fa36fc026804f16a235c46dc8067041e3c2409a407f88be) (ReplayFast.packedGroup 6 0x405c77a8f7f1902064629a8b2c831313a416289448247095c5f640ff88a203fa03cc09900f203ec006801d037a048c39e417f8f2e1e6c29f879882e33bb436c863904d22604596416f8a7e238a0b2c84f0a7e29020b1c6071ca90576531894d142617ac4d7415b95022b944cc89f91276051626389d082871d84872876c82572dbc1b9812a826f241c5748aa30e062a0209ac8e30a7e239a098c58d11cd04be5fc8ddb03d635e2095c32509d504962968c89099613aa090cdef1b2a07ac60c411f90ee21343af88e081ff0a9c15740ef801e008c6ac847281db22bc421886f1a3221fa075c5a31b2d03a60e880e383c20012069c8f512ca271c0d68a3480ff047c03f40d190a2238c46c886916ae206a067cd89046235e2029cfe30266014a01dc779007503360588d38819342c42ab40c78512050205bc1a9177d02961718257209d026e2ab873f20ad023e0e8800480db162407184f280d330640f48dee80cb392c60c405b845e30b202cce93033e0a8c0bc8a7a809f0b243644045848a0b7484d8c710b3a3a4c0ac81630fb901062c1812a80771f143e581ad0f7d00d624384d6806330dc348402f92be2ae45aa89bf152a273c51540019efe1b2c00089a4805b3fcc7b4402b8b12260a003cc79128e074452c4005805a2f9c0038db9000a0dbc05b4005819e32ac0168be7000a00ac036860f0bea33f2003c02d17ce00140188d47000e36f401781d91b8601046df806d0c1608e411985ed045a36dc6d48daf0606092c1018217186a31aa016c0050062351c01780d2800b00146dd80311a8e001c6de80cf195600ac01d80351c9e2f9c2b3802d00b500d601d8dbf0062351c00284a5006a048402c4035807636fc5f38567006900ee0188d47097e00c46a3800502aa00bc0928180806b00c46a380071b7a033c655802b005a03440328db90bee1a141f583a9075a3af46354005808a00d467d80071b7a36ec01d8e81009e182c33981d508be00146e084611a5a00c46a3815306ce0c9c0a540059b76001c6de831719f600d401d8361009e182c33981d508be13b40188d47005e056403480051b5202046db808f1a5a052c802800f00462982047c0cf195600ac1558f2481030f947bd40699b76001c6de831719f600d401d8361009e182c33983990a82370a031c2b50401013e67d80cf195600ac78e403b819e32ac015803a808b33ec6dd80071b7a033c655802b008a00ec7404045819e32ac01a8cfb018a001c6de8dbb062e00ac2b3854f1b8603fc30586110ce619b41cc854106c100ee335860f1e3900d605b83a9000e36f40188d47075a0eac6358ebd1b7100c60178041008a31ac01d8db900620ea4783403180820114635803b1b72013c67d8031006a07646e1822d046636bc0768da8806b00d4020804518d636ec03185670252419a031c0071f8236f2018c041006236fc253868107dd013e0678cab006201046df84a707de40ac340403b806a01040228c6b006236fc25380071b7a00ac068840c806b00c40208dbf094e001c6de802b006a36ec01d8db901a20df45f3403b809e00d61b38041008a31ac0188dbf094e001c6de802f062e00ec6dc835b0cd200d201dc0071b7a0c5c01880411b7e129c1d583eb014a1a0201ac681019a3c1a018cdc1086a00d40188041008a159c5c98c6a8063370421a8dbb000e36f40678031195500d621a8dbb000e36f40678cab06ce00c621c8e81018e33ea003c069006a31ac0188d47019e32ac02280071b7200ec01580630752026c5f387111f5901a60188d47006a31ac0678cab008a0f4c015802f06ee10f40368cfb0c161e542f684a5028a101201ac035078236fc0188d470102370425383a900d23d72040c08100f600bc05581651b6e08d41158daf042e023c0fd4081806a0f046df80311a8e00ac1ee8dc10102129c0b740c79cc238da01ac0351b7e001c6dc802b0c122f9c6f380690bdd0206034861e806b00c46a380071b72033c655802b005e018c1bb8e451fd23e04240850f08a20a046bb4031806231ac01a83d30782031a01acdbf000e36e401580690bde379c5f38137006901a60038db91d8e3b44097806d1b7500d601a803180d200c4022406997ce033c65580071b7200ec01580690e223eb41d480ee80d301140678cab000e36e401d83d5075203240404031826e3b8a003c031000e31aa02dcf4b00c901166df80cf195600cc03480451b76016c6dc8e4d1bba001c6a381291b7a33ec1d68e371cbe0202022c0cf195600cc015837d087a33ec03680c50c1617b43028d6d010203ac6dc83a9083a01147bc405b87660da402d40699b7e033c655803300562f9c7d78db900d23eb41d680071b7901a66df802b17ce3ebc6dc856700d236f480980c98bfa1834036c0cf195600ac21e80e8806300bc4dd4007870a0c6c0678cab0056001c034843d19f63c74305860f0bda17d47698be7008a3774225862917ed001e0038dbf07a60ef40318c531a8d001e0038be700da112c6ee4007819236ec0678cab006600ac83680650c3617bc2f88ec70bda0d6c003813119f610e46e080311a8e04d4696905b0102117c1d4856c8063129c01841359b76032401580cf195600cc03285ef1d8e0d6c003813119f6056c03d802f024a04d41ef80aa826b370c522850d13e904c6015906d0c1e03fa036cfe718d6)) (q (ReplayFast.packedGroup 6 0x2d0c2ce8c91004e15ec0ca8d97052e11046384159807635dc80b81af0605019e0ac80668723309c6e681e91bed06660cc8197173639ca1c6c64f1c210e2e1a8804b04490e263d1885d01ca20ea1c3c41f16de3ef21c2c225008630921c0c4bb20790dfe0728c08826f04dc46f437d9f761da2036c4c700d90dee122903d13b2122438243779dd221ca1bac1eb1b190dce5f18c1486e315444ee418f831e0d921afc5bb16a619042b4435b9dce21ca1a9c98b001226321a6cbcf109d015e084893d00ae15ea1a4c5a3171a15746cb433d89861f6219dca5d07410cce7608c57015501f628e807c864f0c9c29887b1066612242d284a507750cce3de83278b0e1b02190c1b304d20e5c212863e863b14c448f431b8a6e30fa181c80f01ca200a17fcb510f390be674b809a85ef06a412a407980f22bda01bc369006d04a6094892285eb15bc1a442e79bba2d72168c9f720090ade2ae8c20855b168c17c42ab87121fba06ed00501b90aa629983b4852b09dc5824289886224ba142c935029509fe1228d491db22e4c5ef42798a7e318a125cbe514d9038e28a80e311a108fe27490711a91038e28788cd0b12212407182c310c23afc82140e381c6067c11cc1391d25038e2d282a30a1e3afc07142358a4a0dc20f1c73503c63b62113c2d11165087e29990588437213c2d98d6a842b0b9c73f41d988162f520eac4771f41073e5b08523055905ee16a812282ef012c6d141718b5e332208bc3350a6e06cc660874281ff18e43a140ef854e085204acfd504a901e624187a6800311fc243809504aa139403c8001022e00e412a81a9109e03fc0dc81bb01de04d612b8f9f1645045e00084bb0a1e0254243825500f2045c07f81b91c2609141008ab1217d045e25d8487012a01e400080ff0a2a05ec81e40ff91ca20d40f288aa81df23943af8878800312ec257809501de171c07f8001007103fe243809504aa01e442784af035231c463a886681e3080485f40ef964200e483e82d9196d01e62d98487012a1114287851701de045c000807901fe22a443283330b163f4407840ff8a2e143c04a848704aa03bc22284e9022e16cc000807900721b1c39a84c701fe200c423884310760e5419981d11b9103fe04a8039090e09540d485890b4e141407f8acd10e103fe36c86890dae10242ed8ea30666216a03cc895113221042a1885880031454243809504aa13a403c850f0002145c257859d0b9e153c07f897111322eec42040ff98e20d5c07f4117914222dc45885330b12131c1ca86f30a7a0e72077c095088a143c24380ef114222dc4588135117903be24380950a1e145c077868f0dc2179a077c0ef022e0ccc44f8895113204d61ca8ceb1321045e457880d11523a9c36f86bd039e2b3a077c0ef0bb6228a078c5db118503be29985db05ee225204ac4450a1e145428b848711be025447188ad113a22ec46381ff0666264458e86c2812b025428a88e6812b025428a84450002121c76083a308a2206c0ff8f7f01e61edc0308b98812b145428b889c80f3111422880f30976025408b85550a2e1454228843d087603c43798487088a143c1a98fe9000201e40078e751f4a04d47de80ef043e15dc78782a2826b0a9c3c481d880f3145c28a8451012a045c2aa80f1088a0004243807904363e94713825500963ef47bf82a71972227203cc4450a2a316425d8095022e155428b8451087a10ec07886f30a1e3fa4000848706a608ec0bb80791f7a087c15182ff03aa0a5c1268257044e05c4274825511be227440d8135173d05c634c87f90d9606a411a817116022bd41338a08846b25244d38853151a18cc58c42278d321edc12a81a909d205c436587e8843f1a6464587b704aa1ea40d484e9197205c46404177854e322c3da87af0f561ecc0bb87b8822f03c425c855681e3145c2878fe9088a14540008487097612942a8854f1ede089c20f843b087a004c192841508a215ec078811f000a2ee408b8c8b043e08be114861c823f0a8c13a8f12822f08bc11a8239045235346e48117023d08e6560811f1be508d668e8c8f19de046408f422f9bf608a46ea42278a1e3d646e781dc812b114404a411f9bce0dbc7d540958a2e14542228001090e12ec04a811f0b460a8c6af8c131a22045c1138e0f0f5242442748c4d04aa08d2113c4bb0a2a047c2d182a31abe000460980951a22045c287848707f615547068deb032208a412a87350009047e25c84450a2a145c04a84af0886337c2438001074a12ec079811f04aa3dfc66b8b97193e323408b8190823f1454079850f09d2047c66382af1125047e0d4841701e610541d282a3054e31c403c8945023e42645d0411f823e07fc7bf8cd6812b3ee422285150a2e000428784af090e12ec25c8cff045e09546e7823505460a9c113896b138631c469b8079087e025427187f8846b3dfc663422f89d2139421f82271abe304c66382af02321ea2113c279054505c60b885871dea405c29a89aa843f1f6c3ef83950fad07fe47188c7072a22b20c8c3d90ffd047e0c88699023e16242d386d90c7207fc0b889ab133603944c041ff990209a442941918f3e1ee40c887b483eb31e444841d98072001e00388de800311440004007800e0012000c517090e419c28a8ee31fa601c42928df91926341c0088255090a08940fd800083ab) (ReplayFast.packedGroup 6 0x112c292904d02ee111400c889d028607bc13a820d9d260a9a0fac44b04ae05dc22284d7113a006412c8da3131e419c0a18217016207bc07d82a683df075481e805483ab09cc2ef8916837b1d9420d88970f523aa40de417782ee096412d81d500ea009c0738585067e095c87b8090814f225c55f8b4d161a2c2405341d582ee096412b90031b4505de12c825700a205da00cc019089611142bb8c5d030609140a14019888a0754244825904ae006479581c30ea9050e12c82570b4610445fd9062803307bc244825b04ae15dc07384eb003207d4182814283eb15dc0f7825b01ce13ac2448019048a27620f7c4851d1507562258182837b2a8c4b989f915b205ac31d40ed92fa16b450080ed0db214dc31c8263109506c64ff875f150906565fe883e82b7135c0c182a700aa00146ae8d3d1786358462f81e7075e251a0a4cf7f193503be085825b0042168c077405595921eda00dcc4920aa096c010801b0046105c007845518a235140a3405386b62122012c49b1b6a39c200ec06d1d821674012802f13d20074026c49b1ce22c846da401d80da007401784e31686039c245402f80aa415c2a8802500da015449680b515a2126c82b853d0a2e00742878eb100a614540178c5709ca2d0c0ca814b128a0124021804d08d21fc456f848b0936171c0b4848d089610e40a482c7045616aa0a4c7a92172056c49b8793158d0156017850f1d62014c012806d0b3a01542ab84e501020ab405dc48b08220a2c854405585ba0b8c28b801d00da00942878eb100a61454017833318ae3b0402a8e7f016236146ac81492092122c22582a7055e07d205ac4cb185d00be28b801d00da00942878eb100a613ac28a80b501760b742ce85d704023b0426583a10aee09541998c57005e39c4077819d8896122a017c8df0212042c76f8183000a00bc2ab90791cfe02c463c86c4805f14f42a88081043a00bc0ad873b055e1b1478a8c788177167427585770a1e3ac405d8ad0816b15dc2ce82e306920a5c67f8baa80a706742ce805304ae0b8c16083492049014e029854f20ad014e012859d18ae014c0a4810b12d639c480240538b3a014c2a784390b9d014e00e806d004a16740d882dd0526153c28a8053054e04cc3294053803a0ccc059859d0a2a173c15380b509ca014c7e540b5804a007403680b503630ccc05e80bf017216742bc824d0aee096c27585150a9e06a42e88d1704ea0a2c68382c51d3e04f464583990f6d06762879035018311a42ce88850402095c1718b21017710e414b4025803a0ccc2878ec10a2e16747a98365004a004c265832309d6095c0de80bb1e560e5a05dc01d0a1e145c7608365004a004c7a984cb09d606f42ce832304ae315c73f81dd082a008c036875d040208845c98bcd0292412424584350ba6112c13a828b11de322c002822f0f5101b600e83330a1e315c7608517216201b47a983651fd2009400984cb07a213ac04581bc80db145405d806d033a206a036c01d066601b405885150912145c0d840bb98ae00742878515066601b40588ec1179a42c42ab80c1091214f40458517017606740d8c30d08b9067600e833300da02241e783c7033a0b14648419d803a143c62b90b1066601b405885570a2a3b045e680c1079e3ac42ce851709122e4c6cb808118d2101c17b8163858e08a417e40c18b3a095c171907d1b2e06740ee40bb91be20dc62c80bb109e28f441840bb90f60514471406d8a2a01b440d801d0a1e315c85880bb00da3b0406085a109c634ec2038819100e205c6568802818342c4183406d803a315c8588ec1060e145400e8c57216202ec0368acb1d820cb41a284e909c6168469d840706fa20dc45d8ced11c502ee760859d04ae2c842418ce307a21a5c34984e303a901b600e8c5721623b042ce806d1cfe154468b85cf02c60f4427185a1016b10bc69d406d8176007462b90b10666143c76085170aae06c429e8347068a13a427185a1044a325c59181fd0b8e28dc0e480b501820174036839b035a07bc3178bc4816b072411280b500da08340d6839b9212213a106ce5303b101b641a806d106502ee28a801d18ae42c4199850f1d82145c10680bb0aae06c429e84e909c616841128b43192e34ec0a584070d2e0bdc0adc15b11bd083628a8517041a22721bece7f0449083600e8c5721623b04106830796e60f440d88e7f0c0d083628b801d0a1e083427185a11a76101c17bc841113221b4656889a841b315c8588ec10b3a095c171848319c6415c1e887f11afa37e20d8c59d16e60f447e6860704ae050e7958220803b026400e82dd16ee31c42a8830706160a64259401d8e72412c3958143041a143c244801d0ee61dd41be81b10eb100767dd8143041a143c24487150e3201d400e82f70f0a1d242c489cf0a0a1d4c0d48da285ef09442048c5b0e6d083628a873c82873eec106904b01323b0428b840507361454287839d05ee050c3bb87630f1e1e2c3c0877d0b0619e4584878708961c2a1cec01d0a1e077428a807b16ee3c342a8905304aa1e3c3c587990f021df43a7839507d2308a1cdc5e90e820264006851700de01d47dd801d1b463b04202801f00361674272850f09d2154472e85d10b9e0d7413a842f0af50bde427876f0f320bdc87241438ed609540d489ab0b12050a1ccccf10f410e5e2aa90c4832b)))) (q (q (q (ReplayFast.packedGroup 6 0x356416242498892112c0008147003a046c53d824905460c3a041c46901060b6415c408381062ddc08d85150002143c758859b1d82436c53d84110b023a3c1c7869b09d60954272844b0546253a041cb770236145423482c70ade174416f8ec114f6112c2c08e8f05461cb4272825501050b1e5bb8011001e0b161308a3e8583340428288251401051e5768a0f05b219bc250814b1e36051a15ecc8b027a1eda145c04308b9036606c8fda84ef3ab41b18930839721247a6887280b3072c02c4273a04240f2132c939066a1f8a0e3c533038d096629c8c36841b1124106422f8b5e023a115c539036a1c3a10bc50b19c108362de80bf118a094c45842098b5e0aba102c2051cfe42c405587c101160e12102ce7f179a42c424482250b0a14ac5b942038b5e0e020ffcb93070907de804884e817f232405f88950a32231a0eac53504a207da05fc0bf1129072e0608044817f072c28b88c10012167416e8da5017e091402290ad0245072e0e581ff0836075450e90190a26287c2c4884f0a6226aa0eac203151e144c548858903aa07d2101c2511182204428981b313e6230a05fc6ab017e25e47988b39137107fe28b8894839716940e580390d26095c171859d0a2640d46cb41cb8396106a0fac5a70db218e4773887083ab06cc492414d81aa41da0a4c16b116502e65b780b90409051e0a6814b001e051a02ac2a701e6060c02a8148838f261435d86bd038e1bfc4d641cb807206f6000801c836309dc58341958a1e03320c8c46d001505ee7378fee818300044e182d51fde0914749870102a6398c25e8bcd0aae35242878f5909d203042a641778d2e11bc59040e18d7e2e0a061c4570f4102fe79885391941020e4718837041221ea025c4d71159011e16f8245152500de53f86a717a500ce1bb8848800710ac2408043088e0374222844b054a060c0bb8c9b0096317c0018d5f017e3584061831700662dac101841d006e35740238d63075a020c2fe866906c200e457f8a991679011e1528183166639040878c8b008d00de01b8c5e818705dc1528183083a2e9c6ae8037875e00dc6b18b3305de356c3f98009115902fe02184450902112c0bb8183054a012c0018d5f18be10742b68d5d006e2c7c6b14003888a112c0c180dd088e010c101843d086a333c0018f81017e2f5c6aa822b1ab5000e6b08ce91936031462f80330006358c1d680830bfa183478e81030186310c66140c385a60b2c55640039936358c6b28c5f1a52000c6b0404b8c120374223804300960384382871b0186112c216844502ee09cc44b800902f5030e02180c28097010c02580c388960a92025c44501ba111c021844b0c12060c02581770322030c44b419184e6245c0598f808097060c3048075174e3c9c5a3804b1e0e009c04e8bd70632043c64587a9183a32543e780551d6a0c9c72b417b8f522a8c5748ad914a609944fc417780aa002486f40dd889203720a1d0890439037602184110b36037401c848908960a8c0a1414f95da0b64250849f1496090c63d817920f903762258043054603720a3ca610ab20af206ec0dd0912166c208814386122fec076c24510d640f206ec44500aa060c02182a50b36104424080dc81cf3b041be40dd891217840ff8d6081ab3c5c11240a780860022023c2a5030600e40c880551ac1001e15080068087111c00cc04701aa112c05381a9008e112400c85a3082232740cd80dd01da003c22280510902010c024848901ce05ec0a782450fca41ac83140e78982168c6cb82a703060b0c736843d087233840a18699122e1d946978a0101cd050e02a90df21c230a475a40ed8822011c2d18f87014d037600c84fb1939029e225844701ba006464e84fb008e11242d180a7043a091424480ed0586365a076cd2f088a135c57f848114360154073c31f0dde2ae455190c71555029e4c780dd0032327427d84110dba011c224842b1a5e111407384cf014e122410b8da301da0b0c13882e309021a6426b8aff00aa25ea076c5a3052e0a3c0868f410419029e26080dd088a011c22485a3044a023424084d71436029c09184d0814f2bfc69782c304e2015418f80a717ba408a073c5a30216194c031829681bb011c06ac4490a35032e3c8835506de223a023c0190822351464e844b0196011c26684490b46120415381dd1db205ec10040cb8032327428b8047099610446a28449054e10ac24080cb1e1a2512065c5a301aa03743294047888e006464e84cb099a10446a284490b46311c690810b090a1224240850701da051c073894503ba08d4065804706f6056a065c019193a13342088d451a42112426585a3188e042c242848901da051c11a894501ce0434065843d0ff2021c0c0903d023f227402a891681db003404c80a3132e263c3fb840509ce0d7200cc44901da05dc2bb84eb023e3174225807103521224222801904b2095c126850f003a12040ee8675028640f413a8e92828700741538143113a015448b8273087a10d4599854f03960a320a1ca9f0b5a280436c86e10c721aa40298263109e06542998fe10361047e28b80ed8892111c244844b02ee111400c8257049a12042e381f503524134292814303de03b412282a7037a280487081d481db09640e180490352095c1269063023e27640f980ec83df096412b83330402091c831414383ea) (ReplayFast.packedGroup 6 0x3cc0998104802b0154035898f09061454287802b0002138c1a08345068e0aac51c808700ee09748398bef03ba006c15d803905422bf469f88df002a1bdc7d9907900ca079c40d407780aa0d1428a851700021174000802b00aa01ac060898f068e0d0451c80770556138c24185150a1e033467f813d0542234c0fc8295034d0336000802b00aa01ac060898f068e0d0451c80770556145415f82bb03f2234c1508173027901de8578077030a240417082ba8183091c7cc406b8a2e1454287802b0002021c03580c1019a008426685d701b2089411d8d5304463fe40d1845d158a10fc83980df18fe04f4175803902d21bf460e813681bf0a8407582c3016b02d423c8a4d111502d605a88de81b301ac07c40cd80d6368a060c48900a901ae04380550a2e00ac03a808d00d6030444284eb09963f2c06c8043019903662b785770aea1b940858276819b0304275856f0aee15d4442802b0a2e01ac04385150a1e00040ee828b18d2379469940c1879e0152035c055079a1454043802b00721bf417585171726015428781e1079e0f1c1508e011c062f2c6fe806b181d021e02a85170b363b044c78087079e022c27585750a12035c0554087931e3b04112837d0aa2436a042d057042a155a02ac08504aa1454287802b0002007402180551b9e04240ee80cd09d615d42bb8abd0916021c7568f051bca076c06c847c810f143c04280431b9e077428b8001003a00ac12a851500aa03342758577157a0b0c24581091cda04cc06084cb0aea263c46f80df1f96021c851849918d204ac20f8557047602d6473858d02de02d2066c0850086373c000801d0a1e138c0668da304ae03c2066cb47019903c60218c97091503360668f06810b145401582a10a1e145c0f080f10fde145c00082550a2a143c07880050496021440d40f98aaa0892042c00511be07440428a5314b20fa41b940f18a1e22140ef851500560a8412a80ed92a60012060c001110a0894123823b09d615d428781dd09ae145401580c101da0b0c05a817f0086088c6d1806312fe428c820848a81db15bc2bb828f217a0a9a060c4d70a2a143c09888de816b239c4b4888c80b3074c424848f13ca013c4eb40578b5a1b6431c88531dce21f2015c00100b200ac02b806f8086122a02bc245016a155c01580c100b2015c7fe808b181a352427483d080af00ac78685170912015c00082db0101015e12280b50aae14f401585170182015c28a8001013e0f8c06a88cf00de08fc0768299051503b60cf82af05862274364889e81ab42fc10080918022024406a40b580560304122813b110a03b405a809f01e103b609d88850056030412283cd0402088205ac5170056091400086eb080a3a4c05987e48057145401580fb033d00ae0768059016a3ef40158515000209147868ec905ae42c424580e381c602f4860903c81c7112c15188ea805702d47de813b110a0f9c02b85150a1e03b4000851701c601646a484eb016615dc1e680910916135c599800f11be08040a5867500560aec16180f914d6255c5a281c7160104ee2748b471a9102d605a84e91a92153c02b850f019a08fa05ac515027e0a8c09d80b500ae03b4287854f206a06441f1854c832309140b1413f816a015c287854f0a2e40f42a68cb107c608fc1578e9b020f2e4c6a440b58a7a03b428790350a2a145c02b880b10b202d40cf80050586074446f86c915c502d628a82a3048a015c076850f04b2153c02c8f0d000203ec394854d19620f8c76d81f9047e02d4225848b07a2023410c802709d6041c20b874681f708e415140ed8002016428a80fb01da067415140fb8a2e015c287824504423ff41e685570dee400402c8057048a145c11083cd0aae143c1e386f701f6052c00084891db23c34040818908c903ee122851704420f342ab800100ae016428786f70a7a122476c84e90a2a078c5c980e300460e1c04082f104be0afc09f82c302c626dc42c889f0d922f1c56b4081833e394c74940598a2e120c02b824500b2088407d824903290166241848100b2030410240598322143c209805700b23b94122808108fa0966601854c8323016424084831e1a3ef410290e703220ad40fc8fb7096235240dd84e5086e106202cc0010902067c74985171ca5015e02c8e0700b2120c2408f0d037a0b6428b859b040a145476c80ed054606ec0dc84e500ae106415b8e7101b60a2202ccf0d14f60374000824509163ff404580d50a2a3d8402c4249848a175476c420584023b2421041c5836a096207fc4c30b2203fc32286bb1d222cbc5a041879d82081208fc5830955035e2508e51149d012e1278a9a807f21245aa89bf042621ca003c4810096000400e8039091214544d48a1b000e1d9c3ab876300821d3a003c59b0822000400e850f1d0e145c08f851509123b046c2804b007200fc28a8001089610b40038f1102b500fe000801d00960a8401c84890b3610442878e870a2e047c7608d8508961edc003803f038a003c06b8a3f012e138c0ad403f857a061c74481a116a227aa003c03f1dc637e400341c588724374087411f8a1e012c000801d00721044760859b033635643bd8eb3038a0d94225844903060a9408f40838072001a025c4290902000404185491aea051c00e84890a2e10442cd844b089209245ce86eb054631e402584e50336)) (q (ReplayFast.packedGroup 6 0x231c0958009118104ae09388c7108e00ac42f8c75105a06b4408412788ae11243d788470a3203e442f88b1049e109c19b901e8247083480f411b835e07c2052c04f02360b8c56882570c922df42408ad51296037473d80a4823704240048862821309ac01c40fb83ce001207cc0f90a22226407d858d113614fc0848897139614c426e82311d5d041627680e881f703e407d810513f6160c57390810a621b4c3598b691015042628a80f8820b271407c40fb8a2a225a07cc89d01f215f484085ad0db219dc44d8535104d03e68428015112d03be45c84d501f2106c0778337109e206465e832081f3013c28c88e281df013c47140bf83662aa461f404f81de013c2d980d90efe213a027c0ef017e16b436c8639009e15f42cd86770a6214dc455884f103206cc850826310f209341718483024d03be00e80bf0b5a1b5c36c804f0afa22d446b88d5109616cc263858910ae19dc6bb8be90906212c46084090bc61b9c43a404f81de0076027801d017d03be023857d017e16b436c86e30cb203bc44388d70e6616cc33b8be90c92151c17c40ef8b5a1b642be821b01de22e43f5880e81df16b436c86890d5e144c20d8b5b174618c446240e18b5a1b642be867701b316e42d985a9109d02167608084819b0024425404f817e121c24a80010b5a1b6423f857d05c6171c33b84d7035216b436c86af009e0d34294404f89ae06a42d686d90c72013a05fc04700710226566808901ba051a044c2d91c0e122a02bc3030f39011e02b802b008d015e02381bd017e03342cd811b00ae01ae760854f00ed015e0238517008e033405f811b00ae166c76085c70a1e01dc044853d0abe169c36f86bd140201ac050c84f0a6a03bc474408980ae166c02380bf1d82028406680e107a2046c2e385a50afa143c53d80770aa22294044830f06160a8c2e680d90b4e1b6431c80f901f613ac2bd81a9080e098c367884f098e213207dc57509963f2c372900681f315e42bb869b09d5038602380cd017e046c02b859b1d8212242e381fd065a0d041a3850f03c201dc06c84e309d214f42d386d90dbe18e434486bd01f6093407c80e1140103e607c8a0081f715ec51b8417004d03e60768835105a176c4c48feb02b903be427884d1fd625ba076c53512b6213a070c8010a6a206206fc3df014103662c582f2819b011c02b80bf0a1e171c12a81a914020b042c490b6817f166c16c89ef00ae0b445074047819a015c2de804706ce02fc2da857d01b216b402280ed0db10366070805701b203342de804706ce02fc0048b4b01de00242d289d30b4e1b6431c86891a86037a077c447008d03b637d867681c3115402340df853a284206cc513008d03360a38aed093e0b6452584a104860c2c02b859b18f602bc112814f061216941428d68816b14ac1c540479a1a02d4066864905b21bb42a3859909ae005c76482451f7a431402340cd816a343432482d90dda151c2cc854b00ed02d66d28d0c81430edc1d340778ba23a3c71040578936120c638800900ae01dc04dc4d70352059a03bc48318e2002402b866f07ad015e02b855d0cde115468b8e0705be021c2418076810f166c82480251fbe14245c740778b360edc823406d90f214d44114063909e14d440f405780ae120423f85a508ba1574337849b0826166c272893f1e7d016e80b89091de9015e241825480a7382c7738a42809f3b9c43c853310dd00be7038b8f0566412200ac04f00560054274800100a600bc01c4053809e0004015850f0a2a00540668062809f145401580150a1e01dc06c80010056145402b801509ca06e40d4850f00da016c1c9804f11be214454f858300a618f432086bf0b76021c04d8b1b0a662d9204dc8e3132202d45554087953a2a844c88a8a80a7160c7738a9d15422a2c4c8853301c1013e1c981a90bce1b6431c869500a6013c1318ee70ad609342af8c9703ea118c43e404f8afa2a7c427883d009e19da036c0a103ba0bb4036857d010e0934075406d91be1dc43cd87990ec602d43bb405b81b200ac28a8057002a06a4287804318b201b4126825b03120d5c04388e711be2144131863d0d7a05bc02d4087953e179c36c86390cee098c427883d009f14cc4548a0b13c214fc027405b8b1a13c427a84c7109e2b0c02d8a9c80db00540dc84e503762c8a02bc087002a13a4000802f00ad01662aa854f0135015e0368001005600540d4808701b213a427281b90376143c241867100ae01641268b2300ea01ec4ce874080b316b436c864d0c72098c42780590c0614fc28f8c6713b50366043801509ca06e40dd813480db021c00a84e5037206ec09a851500da2142066c4e9005d01b628a887b0a2a00ac4468515002a06a428788df010e13a4000806d16aa02d40178b58816b163413c406d8a2a00540d48ee70c6e38c428788df010e0004036848311ce238c2e088c6810f145401580150a1e01de39a805480d7093c128885480c71cd40314055854200e4076401b93aa074448a401580d60154207802b0a1e145400d8039002a22140ee8063854203b200dc02b00aa01ac060801509d6132c03c856f0aea143c44281dd0a2a263c241812321460fcc1e8808d1f96006c07782c31eaa018c10e823b0169006e00a84eb00d6263c02a84cb00f20304241856f0a1e22140ee812321460fcc1e8808d0912) (ReplayFast.packedGroup 6 0x92a0b2c00902c9034600480d0847f002446f4239801214ba11bc00913d508c60048d1a844700247c6421b80122bfa10cc009145108560048a06841b00243a84205801240e2100c0091efd07e60048af883eb00244d441f180121e020f2c0090ec5078e004876683b700243c741d3801229620e5c0091349071e0048a088377002455541b98012206a0d7c0091159069e00488d0834b002441b41a3801227b20cec00913bd065e00489d4832b002450b4193801229420c8c00912bd0626004896c830b00243a7417f801226ca0bdc009137d05de0048b1a82e7002459b416f80122a2a0b5c009148d059e004877082bb00244c64151801222320a6c00910f504fe004892a8257002447341278012251a070c00911fd03660048850814f002448a4095801221a2049c00912a101f600488ba80db00240158afe80b716741718ad116fa192412b82bb002a11dc0bb88ed0295013e00488e2808f00240de89c8806b095c2bd401d972639240a6401784c215ea004c0090a1e016c24080390b5a1b5c7188035009e00740368093008e16b436c86390db615f400b853520fd011e023805b00fa002412b8fef13860b541a18b0719fe0a5c2b7812b012901b603e802b0011016e02d804680c70084453405b80fa00242d686d90c72013c00e806301c233dc0d680d904d200ac2d686d9014e01b402d8fef13860b54241829904d90386031800900fa013c0538009009e01f401585ad0dae38c401a84830a1e024c01c406d8afa01b433b40a7805616b436c86390afa09540d4817b1dce2a7c412867680c701f4004802b0b5a1b64027857d176a018c33b407d80fa00d4004804f003a00540538c730a6a14ec45540a7802a16b437186590dae38c424180390a1e024c29a888b11ca0b3c5334093906a20e441785c1106501f6004807d04aa06a4070407d809e120c33840358002002200bc835109e33dc43c40098012005c02788db0df62cb200bc04f002e002446d4017802e002446b4017802e3bb436d8009090e11fc01a80390352049c5f485a8802f00244658009002e3bb436b8e310db600245968be9014e21d412b8483007201f404940a797d2002405388870592321c08440a79dda1b6432686390012212c3af8ee903523b640f98f910586067c14c80431aed013e02780dd0b5a1b6c027857d014e00e483f8007009e12244cf40a78902013a00ec13f003a207409f801502a20424053848f1f2d054640081e51019029e053813f80122052053c00110250026004815d02a216b436c86af027e06a45e780a715e6124c2b14151827e16b436c86af035205445e780a7115504fe26b80a78afa16b436c8689027e03e4053804f090600e45ad81670a6222e20b3c72f166a19da0aec04302b9029e053815c827f115424383f9088e013c09f80090b5a1b6431c86df02ba059c12285570aca144c65886f71dea06045d98ee91d2606cc16a892882cf111c2d2804f027e0a9c23d818301e6135429890e11dea326a09fc13f0912013a09fc5ad0db21abc1a6884f0a621354596813e82bb064c2d686d90d5e15845e74159890200e20a8c5370b85053e0ab8f4311b904fe51288528277166c24e81379b0a04d6287859b037a009468b8c4f0a2e4192099c1cb1ffe2122098c22d046e07b2096c1bf01e607640ac812c81db040417f40cd866a0aa2050c57f1655026e008801309a5011e04d80cd009e00542d686df0d7a011c26480ed109e2ed45008535014103b62d686df0d7a1b6431c804f21a2280407681a510cd03b629a80ed100104262418038808f026c287809b002a03340278a5f0b4e1b7c35e804709d606a4084884f109a200c4298985107504260278a5f0b4e1b6431c81091c162012084c04f14be169c36f86bd0212013c52f85a70db218e42f58a77140214d4433404781360004066804f14be169c00a832d09d209542418046821320d4076c8391066261441040a1802a213c26f80a0808f1b5c71886d90d1218e436d857d0072176c459907f0212011c29a80ed109e093c5324047809e262402389b4821300e42ed804f12b2011c48c40cd8912255400a809b8012005e00b810910c5011e1698e1e802f011c2418016808f00244318047001203343fe809b0df6265200bc017013703340988009013504c609880091196011c00488db1dda1b8435486d71c62218c241908d007104c6066800910c6121c0a841278afa14a483f40a5855e03e201cc039014a231a091c33701f100e609385ad0db204c4091804f119216c401c88c10daa121c4514131807204c4091804f007219c429b848713fd04c60008a1c824f000401c4123888a00e2052c44f0073211c45f80a502621ebc0b58039102214544608123119216c409381830a3203e403081c5197e08d44164123824600e2098c4570071029609388828073049c44188c7024e288c01c85ad0db2029400a81bd0d3219dc4628535105902960988871024e029434c85ad0db2288c33b88c10a622312098c847026206a463b88c6826309440988cf1118d04c646384d715de1224287804f0bce3c04464412b832e356447c4127824e231c0238671024e231c02388c90b62231418e8535118200ac416412788ae11240798847024e0a6c28a851901f21ebc0958131172201844084131972614946a490aa825703944584127824e))) (q (q (ReplayFast.packedGroup 6 0x6e006823f0b2217ac31e86370d7a190c74882c30e962d02003c00d047e001c0e3812702de074c00d808f054200240e585eb0c6e190c34382c3009e166c3a58144803700340f04007803e0054000801b000e06440bd823d007d001e00f8015000e145c03e80f9009e19e401c801f002a04ea00dc01f002a145c07c8001000e013c029801b035a05ec028817e8037003411f801f002a001c0d48dcf03be145c07c81fd009e0004424801b046206541f48dad0cf2049409a803880a7007c00a851701f2001c02780010322024c028c6791d8204dc01c4049802a003411f82a1000a006c0dc81ad011e057200fc00d047e09546978537003e08e400481b90366065c0ce81a30b6e2c5a00fc2550a6e003411f872704aa14dc006823f0986007c256819c803f09540248743003d012612a8537001a08fc26184db0d662dfc09f401f9dce05aa006c0010a8e33843248049001a143c00f82d905ba144c07c80510a22081412a81bf0472345c0278039164a13145e786ad0d6a1adc35c867b0c82014c19a8395043e03346c383b90462081c11b811706a5014e02981c680a3007c2888008803f01242a3800d0a1e007c288855719c200042898c830166026412a8217009e2ce40d480e6803f007c28881bf001a08e46c08547045a365200fc1bf0a220a84324823904f60a9c00685110a26012422580f9069608346c182291ae5003628985471a2e3b04006850f0a2234bc12a80490c9200e42da80f904760b0c10b8e7f0b02081411c8e5b066a01e2006c0f900920004006801f00f602640518405209600e4288850f03b6013c0f88255069e0fa470e404980a2012410b8ce10a220224123850f04aa1d1485880ab07ba0f443e9804e81131444287807584aa08e459c804e80a3012410b85470aae0fcc1fe85110a1e3d1412a804f0b6614c426282210472243a024c2170a8e01d4064807519c202c463d4001890e113c0d7844f08fe00e40278395089e013c0008255089a1bcc024853d0661012602781a901f2135423f86f3088a00e429e8049090e083429381c7036a072a024c0f90de614f4222804f09aa121c1068b8b03e62ffa022c39502b100b60168489005a002400a8002805b00b4028821d04760114161804f002a086c024408187d203e2028c1a9008a013c00a805080f338ac0dd405184aa06bc386807c808b02041fc8045004f00543a28483126a16140cc8079004e023402883d0808b013c00a82550a62002424180390b6a00b410e823b18b20b0c02240818102005412a408181f20204027403189aa31642da80308103094c03e4049801216cc69780459c560542016c04f0b6600b407c8045002a095410d84c5035e0cd48114045805a03e42418039009e16cc00a848904aa34bc29880318d9a1a2c12a8b5b00f900b6289823f002a34bc12a81f3005a013c29885b3037200c441481b302c900b617180d080571e0c0c240098012121c004802b09763a4a015c02b005a00641a58219001211fc07c8245008a155c044809d02fa0c3c0408ed90442012428d8609038624d42a384ff03321c84178871705320802040c2450aae14f4015808104a9022612280450aae14f4015802d0032086412a90bf010307cc5c5804e808b0024786824507ee100c85f80910f19002601680190056095412280090432122c02285570a7a146c27e8413009e195c0a1404580120064245854f1a2e006401680810a9e00b4015851b001200642458245008a42fc6418f81077e022407e827081133b947db4045803200ac0168009043209540278c850d6e18bc12280b3044235240f981a9171604c40dc4009801200640168245005602d4009858519e603048384009803200b400e80f9005609540048337032a024c3f5804e803b00ac00e8106801300b407c802b048a00241e685570a3613fc28081628013120c122802b1a9216140048d4107a1002601582450442120c02282551e1a0ff41f98a7b011200240dc4089833e2e2481e400983e600e414c81391d6e0c2c1618f9d0c8e00241c8848f0255011600c802d08b900660168019005a091401580450aae146c27f81ff0896019e07c82a308520aba022c24501c500b6016804e806702b41c2402d80560954122802d07f2155c29e80331ffa02bc060403380560954122802d0a2608fc1fc85570aca1bfc346863d088e0114054854900ce0b0c241803901120c3c24384550546080416a8033053a3a640b94089805a011422a84871cc5019e749819f090e0d62022c245005a0fe42ab85131e1a432c749854d00ce166c77f402d808a00b47de840107ea3c34139819e805b011412283ff1f7a0fd42008089054603540228fbd080202dc786802c81ab10041fa8f0d1f3a05d205bc245008a3ef420090bf03e6144c015825509ba08fc29f821502ca1e0c0c440899e1a091416d8e93033e0a6485f818102a6024483540458a2609140228089061e02dc73c8cb105460b5406a40b7848a0224187802b05320342044c455008a055c18082450a263c340448e230976156a057c1f3016d022665880af01123b2c43540458a263a4c0cf813302f232c40448045054504ce0cf8e930a2604cc05484bb06b104ce12280d501121532004c0090265095600488d8849b00244a9401b8012006a01fc009007d092e00482bc849300243db42438012) (ReplayFast.packedGroup 6 0x2502006c4d50501002e03681f4800f046c254862a8003009c00380010036003428a81e110c608bc46a40078016000400d80070906007c008800d09aa146c00b8021005600a455380ff149100ae4d080ff130d00a6000800d0022006c00f80070906005c01081b31872090431581ed10b60744454402193c228144e68a3112e9005e00580f90002005c19a81f6802f0cd429b81b309c21adc32080be8017006c00384830022007c00685170a3208140df823f04aa08e415084c316da243a000c0070906005c000890b0042002c07c8519014d008605385151221002e00b8001001631846934017803e2022000c1b90016006c00384830022000428a8519100a03e440a84c3045623dc4788457006e1eea005c01b000e120c008800d047e145428c894311f624744b0891301f20cd41c64007802200340138515000e002c003800d109a0034008801f000e22244198001001a004400d801f00420b0c0138515000e005c61c865504820bec22b8ec4802f29bc4e08abb009628ba005c0390b6a23ec4b081c51225001e0138519002214540df800d0036078400f8001005615440039065002616bc21e84570892060c03880ec800f003401385930a2a006c003802105ca00ac00b85cd0016153c28c80110b5e00a422b80f9037e37e40db81d8805316bc07c81bf036e032c767845700e200a46c58d8f1a56364c18a8c648057009c28a8011036e009c2c985cf086a009c0088515037e003400d81e10b5e41ea013c00d0036007c0f08054804b0cd407c40219f8a0084008801b175a001a010c01f0036001c008800d08ee057c0a5802104be00942cd80171d0e15ec0fd8515009213940674025804e057c00680170b920092013c01f0036145415040258036007c30982a0803f004400d8147000d006e00881bd0036146403a401b803e00342ce8c57002206f400d8ec106ca0c9420a80351eae412419181c1002634147d98001086a10f42e78ad10a9e154413a8283004e122448688a501ee00aa00dc01f18ae03e40de859d001a009401c80170d2e00b401784890872006c2e6851b001a16bc105401b802216740fe81bd001a00045bb803108ae16bc0df82e70036060c080803b17a100c600881bd006100be00f80250002122c008800d18ae06f42ce80170d2e00e42da80f9089208fc02782551a4e00ba016c01f004a00e407c859d00022b4401680bb002206f42448033006309540238030806716742e7854f002206f422b82e70b5e04b2016cad10b3a173c2a7801f004a03e400881bd001a00042ba85770fce026c7ed833304fa009c2448c691f2a243410440278916025c766844918f206ba012c59d0099007e0068fe9003e381c24d8d1706520ab200fc00d1fd201ec76081bd0b3a1a8c1d380590786004c07c851b08ae01c410440118b3600940038011002a007c01385d105ca00b428c8186804f0094003801f0a9e009c207401f80020374245801f1c0d00ae5a8813d02021e7200fc025000e000406e848b093a004400a800d05ca00b40558e7f0a3200cc07c801f0696082424e801105ca39fc0558015001a153c05985cf0442089423582b10b0a2e52012c015001a016c02885b300a608fc12a8531004a120c240806b1532088c19c831b0125009600a806f00a609540288b39035200942a88225011600aa012c06f002a014c006851b002a016c1fc8025010901be000806e80d705bc0939037038d014e28c805b002a00040218c570e8a07bc0c3848b01e2345c6bf808680a3005446b80dd01dd006e427801b164e2a5c65187f4803716d400d829100a223f43ce895d126614e408f40518b6a0144029899314fa02843e8405384a23b9c31e86b300a626c458987c680a714e45ba80530ff501464398b4f084626f200dc051036601ac43988b304a2006c13387c280d714c42da80530e3e1e92029c5b5023e22041bf8af080a314c42da879d00a2094400d8b1311e50146439811f124100be0e5816f0036071a015c745066500960b3804f04aa00ac0f2401f86ca3fa4192802e802f052c71780db1d05004600a8744800f007c0038593001a1464760806b02c2005c008842f0b9e3f144b382e90faa014407c85150b5e153c8378025055d01460038593003e01ac00685191d82005c008842f0b9e105407c80530a2a0a7c11a80510a9e02d41574017989e0d92008cec1000e164c28a80d700221d1473f8bfb028500460038593003e01ac0b0844300ee0034743851901f2145400085af00a201e415780710022003c00b4079837e12dc771891716a21794233879c80ef001c28c80530b2614540068c330d620d440088261013634ea035c457000d014e224800680a3007c1b88006802f026c00b401f800e112400f4025837e03e407a8ddd191600ec0ec401f9d82001c2c986ed00a216bc03b85511c66003400385930a32007c01280df0dda014403580f90b5e1454173820914f604b4619852b018101460128001091500fe0798057198900960038519000e120c01f8593001a345c00f8024807f164c1db833a803f313c832401b836a3b9c31e86370d7e192c12881ce800f00340f0800700120a84006824d0009001e06c804f0b06003411f84c70b36001c09f81d501c1001e2cd81a5001a08fc2638007035a006c0f1816b139e051410981930a7a08ec2e78f5100ed)) (q (ReplayFast.packedGroup 6 0x2c17a8009004206fc019819b008a418a026c05d02422d4481a8233025d012600d800300390116005800917ea0a4c873828c808330440f58de8806f002c02083828043002c75c8570802b007c7f680491935002e00180250036008c0238043003a002c7f680e90711002e00e80f3002a008401b800b008a1e8200ec0f3003e015c00e8c9a80970014034806509de41d2007c3751bd5002e007800a8093003c7624041801e3ab201cc00f08b100de00790de803b003c7f240098b2e002200cc0090a32002422b800f0012006422781828033002422780091ac6000c00e8cc900321eb401b804f1c1100de00480030a2a003c00c879d0f421ba486f81b31b21007600180f28033006400e8c1480330024229800902223c5463e8037192637e42928fd3199238246c88ded00320cbc094843d0bfa165c70784330cd20c4c1b0822909da050400240378222010c00fc00f030500760078111003a358c0218182803b002402e8119213a332403f843d08a6012200ac009001e113c2c7400f801216bc004800f003e006c00180f3008e146401f8b91002a009c407401580121464007801f0036000c07980470f3a1fb400a8171006e05b408287cc801f0024001801b00ae007c28c80010072011c7f68011001e0094020833d105640f400e804b033e398c374858502ae0d9425e80a4804b1454004401f8012146400f4021807e009200fc009003e006c00180010022011c007804d01ca3fb428a804102460cf43cf804b0dd20082027c12320510136004801b000603cc023803f172200540b8803702da078400281e903ad00560048003003603cc023803f172216540158015198a10c47b28ca5028203ea01fcdf91dc601cc0388cc51992027c009803106ca331a00fc0090a32002428a801f0036000c02b80f3037e42aa00fc0090a2a006c00180f300ae40f400e8245033e1d0400f8b9102ae398c25e814f19921ba4015803e809709fc023c5110011011609183208087113c00440418012000c22b8d76806f0024001803708ae03cc02b854f0aaa33341168cba806f00241088037039a1444122819f0e82055c25e90b10e2640d48434037801214540048211037e115c00484bf017a06044d185110aaa05540ab8b510416078201acd8d1b1600bc5ea4025804e2e42010c0090a22145429281bf1d72304412287088037115c004400f8012113c4248519001e0204421801b021200044018853000621140048519089e212409185db0d1a1a2435986a5023a3f8440f81691a61006e80a8008802b2e440168cc6801f200c00485150002030c28c8027002a10e421e8433089e21242d785110042009460a8c17001e153c51a8a2f183216fc032801b181d009600484570a32000c78a8c931fa614944d18ee3046a1c7401b9016801f002400a810d0b5e14640018c15004a30441e4800e804b002428c800304ca048c1fe83f30eb602aa010c0090a2216bc28a80c30a32009c00a843d000604a40f08c150aaa153c5a880650dd228bc50981231821005600480c3089e212401285af0012115c00180f3002a322c7718009003205c200ac00908ae000c0798519089e398c0e681a1017a1bac0008515096604240df8d15002a0082012c00908ae030c28c8017000603cc00e819f207a06840ab84bc8047146400440178b5e002200ac48f01a5003e4b18008801722040a487ac801303640dc800f0012002c0d681a48017003c004800b002a43940a6400f82a2003c06c81a5000204ac0058022801f00040074015802a0954298804e802b005400b4023829a18d40dc402197aa33d408a8ca4801f00540fc8255009e14c406c8c3f0371002e00784870015003e011800b8042002c06c8001001e02540fc8024804703640078095004604242da8025834a01040dc4023821203640078095049e00040d2812b034e14e424782550a1e06e411f81d105a609ba010c00f012a000406c824f034a054409582cd153606e2007c5a304ae003c4e18fef0b8a0b540d882970216043476b80212062011a00bc04f0a6a0692007c25701b206940a881b9000204ac00782c301d607241208583009e14d45c18eef19f1003e2d885830c5a14d40274003891211240078025001e1124001400f8852143c00a8447089200042158489088a00d422582a3001e008c00b80430096019a021cee30089005e01a8449088e10ac2228489002a143c2258411001e008c1518001086a10ec3ae8e87000a090c0218017008b12f4125404382b20a8c124804320ce07347e9830f0105010e1258d1503422e742478b8102ed008e04e80a9166641bc0338ce506c9003e225850f091211142238449006a10f40f0800f013a2ccc8378066801f0a8c00a810f001e008c04b80711ab2019c2aa832b097a0c3c0ad4035806a145401a850f047e010c222848902b200040fa8675009e06bc0d3804508b5012e7e98d3900e501267048c15005e383a01ac4490069011e0fd8fee806b12240218025840a095406c81a5035e06d40ac85b5006a111c012400d801a11c201cc451088a113c100403798fa37b41078d908033344c0898d628007006400140358afe0d7a019c5a3006900c61b480f8805f0dac07c402d86da03e2015c36f01f100a602f80f8804f018407c4021882600e200fc2030011006e06381e0802f0de405c401181e6) (ReplayFast.packedGroup 4 0x5c0008043008e002400d8023001600940078003087a10c417a8033000e003401b800b04d6063c1b28013062201c46088ba9172200f406281030c1617740c5818d000a40d45fc400d97aa00dc49340078b0a00dc1b24003801e002400d802300061494052854f0aaa30641168c008007003c01280090036008c003800300762f546c68d8b1dc600c400c4003804a006c0118003046a3044052800d0aaa0052003c00f004a00240118003003e001c60880a517aa18542aa8b51206a08740db40078036008c11a801b1dc600640118003192600fc1138081004a0024001801b002200744218d77202e001c01c401f801e002400d8023003e3b8c7e982e704b2155a00fc025004602945ea8555036e00561e68224801f002c031800900363aec00d8ddd1722000c01280230dd22f5480582270a42007c08084390e490026011800300ba0124013802900120064016802b004a003c05286e91f9e36340f381dd0009003e00d87a10046002c21e843105ea00cc01b8f6d031e0d946878cc5062216140628d8b03563e12004c00b0092018c02e801b00060024012854f0aaa008421e8433001e403c0df819b20c640d40258014801f10f402e80230006002c0048b51001e0a1c017843f006a026c7ca40218aaa153c0128021009900d602080348043))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29473 : (runProg 6 (evenMask 217) (s29473,get4 s29473 0) p29473).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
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
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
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
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 33] [60] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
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
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  intro h14 h23 h28 h30 h64 h78 h84 h90 h107 h108 h110 h116 h117 h120
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u8 := (R u23 (R u7 Z305 7) 23)
  have u5 := (R u23 (R u7 Z309 7) 23)
  have u3 := (R u23 (R u7 Z312 7) 23)
  have u15 := (R u23 (R u7 Z314 7) 23)
  have u39 := (R u23 (R u7 Z316 7) 23)
  have u87 := (R u23 Z1129 23)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u46 := (R u110 Z2348 110)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u128 := (R u126 (R u110 Z3202 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u118 := (R u126 (R u110 Z3207 110) 126)
  have u94 := (R u126 (R u110 Z3209 110) 126)
  have good : Claims4 f s29473 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4904 u14 14) u78 78) u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z1075 u87 87) u117 117),(R Z5366 u90 90),(R (R Z1075 u87 87) u117 117),(R (R Z1075 u87 87) u117 117)⟩,⟨(R u120 Z2075 120),(R Z6829 u28 28),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨Z3380,(R Z7735 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u14 14),(R (R Z4981 u14 14) u78 78),(R (R (R Z269 u5 5) u8 8) u14 14),(R (R (R Z269 u5 5) u8 8) u14 14)⟩,⟨Z1376,Z5530,Z1376,Z1376⟩,⟨(R u126 (R u110 Z2380 110) 126),Z7017,(R u126 (R u110 Z2380 110) 126),(R u126 (R u110 Z2380 110) 126)⟩,Z3691⟩,⟨⟨(R (R (R Z518 u3 3) u15 15) u43 43),(R Z5072 u84 84),(R (R (R Z518 u3 3) u15 15) u43 43),(R (R (R Z518 u3 3) u15 15) u43 43)⟩,⟨Z1638,Z5730,Z1638,Z1638⟩,⟨(R u116 Z2646 116),Z7221,(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3885⟩,⟨⟨(R Z806 u78 78),(R (R Z5204 u90 90) u117 117),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R u108 Z1855 108),Z6725,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7512 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,Z4548⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4922 u14 14) u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1126 u94 94) u118 118),(R (R Z5393 u90 90) u117 117),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R (R Z2157 u44 44) u46 46),Z6856,(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨Z3470,Z7811,Z3470,Z3470⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z5002 u14 14) u78 78),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5586,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u107 Z2446 107),Z7083,(R u107 Z2446 107),(R u107 Z2446 107)⟩,Z3754⟩,⟨⟨Z577,(R Z5102 u84 84),Z577,Z577⟩,⟨(R u65 Z1698 65),(R Z5770 u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2726,Z7273,Z2726,Z2726⟩,(R (R Z4078 u14 14) u78 78)⟩,⟨⟨(R u65 Z853 65),Z5263,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1920 u117 117),Z6748,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z3059 121),Z7547,(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R (R (R Z4735 u14 14) u78 78) u90 90)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4940 u14 14) u78 78) u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1193,(R Z5417 u90 90),Z1193,Z1193⟩,⟨(R u107 Z2228 107),Z6889,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3570⟩,⟨⟨Z386,(R (R Z5030 u14 14) u78 78),Z386,Z386⟩,⟨(R Z1499 u125 125),Z5646,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2507,Z7127,Z2507,Z2507⟩,Z3803⟩,⟨⟨(R (R (R Z620 u5 5) u14 14) u15 15),(R Z5142 u84 84),(R (R (R Z620 u5 5) u14 14) u15 15),(R (R (R Z620 u5 5) u14 14) u15 15)⟩,⟨Z1744,(R Z5828 u117 117),Z1744,Z1744⟩,⟨(R u23 Z2838 23),Z7404,(R u23 Z2838 23),(R u23 Z2838 23)⟩,(R (R Z4128 u84 84) u90 90)⟩,⟨⟨(R Z913 u84 84),Z5298,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1954,Z6782,Z1954,Z1954⟩,⟨(R Z3232 u64 64),(R Z7594 u28 28),(R Z3232 u64 64),(R Z3232 u64 64)⟩,(R Z4768 u90 90)⟩⟩,⟨⟨⟨Z161,(R (R Z4959 u14 14) u78 78),Z161,Z161⟩,⟨(R Z1282 u90 90),Z5467,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2310,Z6939,Z2310,Z2310⟩,Z3635⟩,⟨⟨Z440,(R (R Z5050 u14 14) u78 78),Z440,Z440⟩,⟨Z1591,Z5700,Z1591,Z1591⟩,⟨(R Z2586 u52 52),Z7176,(R Z2586 u52 52),(R Z2586 u52 52)⟩,Z3863⟩,⟨⟨(R u71 Z748 71),(R Z5178 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R (R Z1791 u3 3) u39 39) u43 43),Z5862,(R (R (R Z1791 u3 3) u39 39) u43 43),(R (R (R Z1791 u3 3) u39 39) u43 43)⟩,⟨(R u57 Z2942 57),(R Z7447 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R Z4296 u90 90)⟩,⟨⟨(R (R Z968 u84 84) u87 87),(R Z5341 u90 90),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨(R u71 Z2021 71),Z6803,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3322,Z7654,Z3322,Z3322⟩,Z4847⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R Z4908 u14 14) u78 78) u84 84),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z1080,(R Z5371 u90 90),Z1080,Z1080⟩,⟨(R u57 Z2089 57),Z6833,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3422,(R Z7743 u28 28),Z3422,Z3422⟩⟩,⟨⟨Z286,(R (R Z4986 u14 14) u78 78),Z286,Z286⟩,⟨Z1385,(R Z5538 u117 117),Z1385,Z1385⟩,⟨(R u126 (R u110 Z2391 110) 126),Z7042,(R u126 (R u110 Z2391 110) 126),(R u126 (R u110 Z2391 110) 126)⟩,Z3708⟩,⟨⟨(R u107 Z529 107),(R (R Z5076 u84 84) u90 90),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R (R Z1655 u94 94) u128 128),Z5736,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2651,Z7240,Z2651,Z2651⟩,Z4006⟩,⟨⟨(R Z810 u78 78),Z5212,(R Z810 u78 78),(R Z810 u78 78)⟩,⟨(R u116 Z1860 116),Z6731,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u57 Z3020 57),(R Z7522 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4630⟩⟩,⟨⟨⟨Z35,(R (R Z4926 u14 14) u78 78),Z35,Z35⟩,⟨(R u23 (R u7 Z1135 7) 23),(R (R Z5399 u90 90) u117 117),(R u23 (R u7 Z1135 7) 23),(R u23 (R u7 Z1135 7) 23)⟩,⟨(R u110 (R u108 Z2173 108) 110),Z6862,(R u110 (R u108 Z2173 108) 110),(R u110 (R u108 Z2173 108) 110)⟩,Z3489⟩,⟨⟨(R u71 Z331 71),(R (R Z5007 u14 14) u78 78),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1447,(R Z5604 u117 117),Z1447,Z1447⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z7096,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3762⟩,⟨⟨(R u108 Z581 108),(R (R Z5111 u84 84) u117 117),(R u108 Z581 108),(R u108 Z581 108)⟩,⟨(R u65 Z1704 65),Z5777,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2741,(R Z7297 u28 28),Z2741,Z2741⟩,(R (R Z4090 u14 14) u78 78)⟩,⟨⟨Z864,Z5269,Z864,Z864⟩,⟨Z1924,(R Z6754 u28 28),Z1924,Z1924⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z7568 u28 28),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩,(R (R Z4739 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4945 u14 14) u78 78) u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u120 Z1228 120),Z5432,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u108 (R u107 Z2271 107) 108),Z6893,(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,Z3579⟩,⟨⟨(R u1 Z398 1),(R (R Z5035 u14 14) u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1557,Z5658,Z1557,Z1557⟩,⟨(R u121 Z2535 121),(R Z7132 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3823⟩,⟨⟨(R Z646 u78 78),(R Z5147 u84 84),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1758,Z5837,Z1758,Z1758⟩,⟨(R u120 Z2859 120),Z7415,(R u120 Z2859 120),(R u120 Z2859 120)⟩,(R Z4152 u84 84)⟩,⟨⟨Z917,(R Z5308 u117 117),Z917,Z917⟩,⟨(R u110 Z1961 110),Z6786,(R u110 Z1961 110),(R u110 Z1961 110)⟩,⟨Z3254,Z7606,Z3254,Z3254⟩,(R Z4787 u90 90)⟩⟩,⟨⟨⟨(R (R Z166 u3 3) u8 8),(R (R Z4964 u14 14) u78 78),(R (R Z166 u3 3) u8 8),(R (R Z166 u3 3) u8 8)⟩,⟨(R (R Z1314 u28 28) u30 30),Z5472,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R Z2320 u46 46),Z6956,(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3645⟩,⟨⟨(R Z461 u14 14),(R (R Z5057 u84 84) u90 90),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R Z1600 u87 87),Z5707,(R Z1600 u87 87),(R Z1600 u87 87)⟩,⟨(R u116 Z2602 116),(R Z7192 u28 28),(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3873⟩,⟨⟨Z758,(R (R Z5188 u84 84) u117 117),Z758,Z758⟩,⟨Z1819,Z6139,Z1819,Z1819⟩,⟨(R u57 Z2946 57),Z7463,(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4372⟩,⟨⟨Z976,(R Z5347 u90 90),Z976,Z976⟩,⟨Z2041,Z6809,Z2041,Z2041⟩,⟨Z3337,(R Z7689 u28 28),Z3337,Z3337⟩,Z4858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4913 u14 14) u78 78) u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1095,(R Z5376 u90 90),Z1095,Z1095⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z6840 u28 28),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3430,(R Z7751 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R Z295 u78 78),(R (R Z4991 u14 14) u78 78),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1390,Z5561,Z1390,Z1390⟩,⟨(R (R (R Z2423 u15 15) u39 39) u43 43),Z7050,(R (R (R Z2423 u15 15) u39 39) u43 43),(R (R (R Z2423 u15 15) u39 39) u43 43)⟩,Z3715⟩,⟨⟨Z546,(R (R Z5082 u84 84) u90 90),Z546,Z546⟩,⟨Z1659,(R Z5743 u117 117),Z1659,Z1659⟩,⟨(R u120 (R u116 Z2697 116) 120),(R Z7250 u28 28),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,(R (R Z4056 u14 14) u78 78)⟩,⟨⟨(R u1 Z825 1),Z5229,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u116 (R u108 Z1864 108) 116),(R Z6738 u28 28),(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨(R u57 Z3033 57),(R Z7526 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4676⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4931 u14 14) u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u23 (R u7 Z1143 7) 23),(R (R Z5404 u90 90) u117 117),(R u23 (R u7 Z1143 7) 23),(R u23 (R u7 Z1143 7) 23)⟩,⟨(R u108 (R u107 Z2217 107) 108),Z6869,(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,Z3530⟩,⟨⟨(R u71 Z363 71),(R (R Z5013 u14 14) u78 78),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1484,Z5612,Z1484,Z1484⟩,⟨(R u110 Z2482 110),Z7102,(R u110 Z2482 110),(R u110 Z2482 110)⟩,Z3778⟩,⟨⟨(R u108 Z587 108),(R Z5121 u84 84),(R u108 Z587 108),(R u108 Z587 108)⟩,⟨Z1714,Z5782,Z1714,Z1714⟩,⟨(R u62 Z2777 62),Z7337,(R u62 Z2777 62),(R u62 Z2777 62)⟩,(R (R Z4098 u14 14) u78 78)⟩,⟨⟨Z878,(R Z5273 u117 117),Z878,Z878⟩,⟨Z1936,Z6761,Z1936,Z1936⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7580,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩,(R (R Z4745 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4950 u14 14) u78 78) u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u57 Z1242 57),Z5441,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u108 (R u107 Z2275 107) 108),Z6898,(R u108 (R u107 Z2275 107) 108),(R u108 (R u107 Z2275 107) 108)⟩,Z3613⟩,⟨⟨(R u65 Z421 65),(R (R Z5040 u14 14) u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1566,(R Z5668 u117 117),Z1566,Z1566⟩,⟨(R u121 Z2548 121),Z7145,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3837⟩,⟨⟨Z651,(R Z5155 u84 84),Z651,Z651⟩,⟨Z1762,Z5845,Z1762,Z1762⟩,⟨(R u120 (R u116 Z2911 116) 120),Z7427,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩,Z4212⟩,⟨⟨Z926,(R Z5322 u90 90),Z926,Z926⟩,⟨(R Z1973 u118 118),Z6793,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R (R Z3259 u125 125) u128 128),Z7613,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩,(R Z4822 u117 117)⟩⟩,⟨⟨⟨(R Z191 u84 84),(R (R Z4971 u14 14) u78 78),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R Z1364 u28 28),(R Z5495 u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u110 Z2326 110),(R Z6972 u28 28),(R u110 Z2326 110),(R u110 Z2326 110)⟩,Z3661⟩,⟨⟨(R Z488 u78 78),(R Z5062 u84 84),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R Z1605 u87 87),Z5712,(R Z1605 u87 87),(R Z1605 u87 87)⟩,⟨(R Z2634 u52 52),Z7197,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3877⟩,⟨⟨(R (R (R Z782 u8 8) u14 14) u15 15),(R Z5194 u90 90),(R (R (R Z782 u8 8) u14 14) u15 15),(R (R (R Z782 u8 8) u14 14) u15 15)⟩,⟨(R (R Z1844 u44 44) u52 52),Z6471,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R u121 Z2956 121),(R Z7491 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4416⟩,⟨⟨(R (R Z996 u28 28) u52 52),(R Z5352 u90 90),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R (R (R Z2055 u8 8) u39 39) u56 56),Z6813,(R (R (R Z2055 u8 8) u39 39) u56 56),(R (R (R Z2055 u8 8) u39 39) u56 56)⟩,⟨Z3352,Z7705,Z3352,Z3352⟩,Z4881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R (R Z4917 u14 14) u78 78) u84 84) u117 117),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1108,(R Z5381 u90 90),Z1108,Z1108⟩,⟨(R u121 Z2126 121),(R Z6847 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3445,Z7771,Z3445,Z3445⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4997 u14 14) u78 78),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1426,Z5579,Z1426,Z1426⟩,⟨(R u107 Z2438 107),Z7071,(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3738⟩,⟨⟨Z557,(R Z5092 u84 84),Z557,Z557⟩,⟨(R u65 Z1689 65),(R Z5749 u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u120 (R u116 Z2709 116) 120),Z7258,(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,(R (R Z4068 u14 14) u78 78)⟩,⟨⟨(R u65 Z845 65),Z5256,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1894 u5 5) u39 39),Z6742,(R (R Z1894 u5 5) u39 39),(R (R Z1894 u5 5) u39 39)⟩,⟨(R u121 Z3055 121),Z7539,(R u121 Z3055 121),(R u121 Z3055 121)⟩,(R Z4716 u117 117)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4936 u14 14) u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u23 (R u7 Z1149 7) 23),(R Z5410 u90 90),(R u23 (R u7 Z1149 7) 23),(R u23 (R u7 Z1149 7) 23)⟩,⟨(R u108 (R u107 Z2222 107) 108),Z6885,(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,Z3564⟩,⟨⟨(R u71 Z367 71),(R (R (R Z5017 u14 14) u78 78) u117 117),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1495 u94 94) u125 125),Z5636,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u110 (R u108 Z2491 108) 110),Z7112,(R u110 (R u108 Z2491 108) 110),(R u110 (R u108 Z2491 108) 110)⟩,Z3784⟩,⟨⟨(R u108 Z591 108),(R Z5132 u84 84),(R u108 Z591 108),(R u108 Z591 108)⟩,⟨Z1729,(R Z5819 u117 117),Z1729,Z1729⟩,⟨(R u62 Z2790 62),Z7398,(R u62 Z2790 62),(R u62 Z2790 62)⟩,(R (R (R Z4108 u14 14) u78 78) u117 117)⟩,⟨⟨Z897,(R Z5288 u117 117),Z897,Z897⟩,⟨(R Z1949 u46 46),Z6771,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u62 Z3181 62),(R Z7589 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩,(R (R Z4750 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4954 u14 14) u78 78),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u121 Z1276 121),Z5462,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 Z2281 108),Z6912,(R u108 Z2281 108),(R u108 Z2281 108)⟩,Z3619⟩,⟨⟨(R u65 Z428 65),(R (R Z5045 u14 14) u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1583,Z5691,Z1583,Z1583⟩,⟨(R Z2581 u52 52),Z7153,(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3859⟩,⟨⟨(R u71 Z740 71),(R Z5171 u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1768,Z5852,Z1768,Z1768⟩,⟨(R u57 Z2938 57),Z7437,(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R Z4264 u90 90)⟩,⟨⟨Z958,(R Z5334 u90 90),Z958,Z958⟩,⟨(R u71 Z2013 71),Z6798,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3317,Z7622,Z3317,Z3317⟩,Z4839⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z4975 u14 14) u78 78) u117 117),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1370,Z5508,Z1370,Z1370⟩,⟨Z2336,(R Z6993 u28 28),Z2336,Z2336⟩,Z3675⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R Z5067 u84 84),(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5725,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2642 116),Z7210,(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3881⟩,⟨⟨Z801,(R Z5200 u90 90),Z801,Z801⟩,⟨Z1851,Z6718,Z1851,Z1851⟩,⟨(R u121 Z2963 121),(R Z7502 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4472⟩,⟨⟨Z1054,(R Z5361 u90 90),Z1054,Z1054⟩,⟨(R u120 Z2068 120),(R Z6819 u28 28),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨Z3372,Z7713,Z3372,Z3372⟩,Z4893⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R (R Z4905 u14 14) u78 78) u84 84) u90 90),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1076,(R Z5367 u90 90),Z1076,Z1076⟩,⟨(R u120 Z2076 120),Z6830,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨Z3412,(R Z7736 u28 28),Z3412,Z3412⟩⟩,⟨⟨(R (R Z270 u5 5) u8 8),(R (R Z4983 u14 14) u78 78),(R (R Z270 u5 5) u8 8),(R (R Z270 u5 5) u8 8)⟩,⟨Z1378,Z5532,Z1378,Z1378⟩,⟨(R u126 (R u110 Z2382 110) 126),Z7037,(R u126 (R u110 Z2382 110) 126),(R u126 (R u110 Z2382 110) 126)⟩,Z3692⟩,⟨⟨(R (R (R Z519 u3 3) u15 15) u43 43),(R (R Z5073 u84 84) u90 90),(R (R (R Z519 u3 3) u15 15) u43 43),(R (R (R Z519 u3 3) u15 15) u43 43)⟩,⟨Z1640,Z5732,Z1640,Z1640⟩,⟨(R u116 Z2647 116),Z7222,(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3886⟩,⟨⟨(R Z807 u78 78),(R Z5206 u90 90),(R Z807 u78 78),(R Z807 u78 78)⟩,⟨Z1857,Z6726,Z1857,Z1857⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7514,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,Z4570⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4923 u14 14) u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5395 u90 90),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R (R Z2159 u44 44) u46 46),Z6857,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨Z3471,Z7816,Z3471,Z3471⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z5004 u14 14) u78 78),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1444 u84 84) u90 90),Z5596,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨Z2451,Z7084,Z2451,Z2451⟩,Z3757⟩,⟨⟨Z578,(R Z5104 u84 84),Z578,Z578⟩,⟨(R u65 Z1700 65),Z5772,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2731,Z7275,Z2731,Z2731⟩,(R (R Z4080 u14 14) u78 78)⟩,⟨⟨(R u65 Z854 65),(R Z5264 u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1921 u117 117),Z6749,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z7549,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩,(R (R Z4736 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4941 u14 14) u78 78) u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1222,Z5420,Z1222,Z1222⟩,⟨(R u107 Z2241 107),Z6890,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3572⟩,⟨⟨Z387,(R (R Z5031 u14 14) u78 78),Z387,Z387⟩,⟨Z1553,(R Z5648 u117 117),Z1553,Z1553⟩,⟨(R u57 Z2509 57),(R Z7128 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3805⟩,⟨⟨(R (R (R Z621 u5 5) u14 14) u15 15),(R Z5143 u84 84),(R (R (R Z621 u5 5) u14 14) u15 15),(R (R (R Z621 u5 5) u14 14) u15 15)⟩,⟨Z1746,Z5830,Z1746,Z1746⟩,⟨(R u23 Z2840 23),Z7406,(R u23 Z2840 23),(R u23 Z2840 23)⟩,(R Z4130 u84 84)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5299 u117 117),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u110 Z1955 110),(R Z6783 u28 28),(R u110 Z1955 110),(R u110 Z1955 110)⟩,⟨(R Z3233 u64 64),(R Z7596 u28 28),(R Z3233 u64 64),(R Z3233 u64 64)⟩,Z4777⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u8 8),(R (R Z4960 u14 14) u78 78),(R (R Z162 u3 3) u8 8),(R (R Z162 u3 3) u8 8)⟩,⟨(R (R Z1310 u28 28) u30 30),Z5468,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R Z2316 u46 46),Z6940,(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3641⟩,⟨⟨Z450,(R (R (R Z5052 u14 14) u78 78) u117 117),Z450,Z450⟩,⟨Z1592,Z5701,Z1592,Z1592⟩,⟨(R u116 Z2589 116),Z7181,(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3864⟩,⟨⟨(R u71 Z749 71),(R Z5181 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u107 Z1808 107),(R Z5865 u117 117),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u57 Z2943 57),(R Z7448 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩,(R Z4308 u90 90)⟩,⟨⟨(R Z969 u87 87),(R Z5342 u90 90),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u71 Z2022 71),Z6806,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3323,Z7661,Z3323,Z3323⟩,Z4849⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4909 u14 14) u78 78) u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1082,(R Z5372 u90 90),Z1082,Z1082⟩,⟨(R u57 Z2091 57),Z6834,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3424,(R Z7747 u28 28),Z3424,Z3424⟩⟩,⟨⟨Z289,(R (R (R Z4987 u14 14) u78 78) u117 117),Z289,Z289⟩,⟨Z1386,Z5540,Z1386,Z1386⟩,⟨(R u110 (R Z2396 u78 78) 110),(R Z7043 u28 28),(R u110 (R Z2396 u78 78) 110),(R u110 (R Z2396 u78 78) 110)⟩,Z3710⟩,⟨⟨(R u107 Z535 107),(R (R Z5077 u84 84) u90 90),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5739 u117 117),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2658,Z7241,Z2658,Z2658⟩,Z4044⟩,⟨⟨(R u1 Z814 1),Z5216,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u116 (R u108 Z1861 108) 116),Z6733,(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,⟨(R u57 Z3022 57),(R Z7523 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4644⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4927 u14 14) u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u23 (R u7 Z1137 7) 23),(R Z5401 u90 90),(R u23 (R u7 Z1137 7) 23),(R u23 (R u7 Z1137 7) 23)⟩,⟨(R u110 (R u108 Z2175 108) 110),Z6863,(R u110 (R u108 Z2175 108) 110),(R u110 (R u108 Z2175 108) 110)⟩,Z3509⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R (R (R Z5008 u14 14) u78 78) u117 117),(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨Z1461,Z5606,Z1461,Z1461⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z7097 u28 28),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3763⟩,⟨⟨(R u108 Z582 108),(R Z5113 u84 84),(R u108 Z582 108),(R u108 Z582 108)⟩,⟨Z1706,Z5778,Z1706,Z1706⟩,⟨Z2743,(R Z7310 u28 28),Z2743,Z2743⟩,(R (R Z4092 u14 14) u78 78)⟩,⟨⟨Z866,Z5270,Z866,Z866⟩,⟨Z1925,Z6756,Z1925,Z1925⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),Z7572,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩,(R (R Z4740 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4946 u14 14) u78 78) u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1229 u84 84) u87 87),Z5433,(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨(R u108 (R u107 Z2272 107) 108),Z6894,(R u108 (R u107 Z2272 107) 108),(R u108 (R u107 Z2272 107) 108)⟩,Z3589⟩,⟨⟨(R u1 Z405 1),(R (R Z5036 u14 14) u78 78),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u23 Z1558 23),(R Z5659 u117 117),(R u23 Z1558 23),(R u23 Z1558 23)⟩,⟨(R u121 Z2541 121),(R Z7134 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3830⟩,⟨⟨(R Z647 u78 78),(R Z5151 u84 84),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1759,(R Z5839 u117 117),Z1759,Z1759⟩,⟨Z2868,Z7416,Z2868,Z2868⟩,(R Z4168 u84 84)⟩,⟨⟨Z919,(R Z5309 u117 117),Z919,Z919⟩,⟨Z1963,Z6787,Z1963,Z1963⟩,⟨Z3255,Z7607,Z3255,Z3255⟩,(R Z4793 u90 90)⟩⟩,⟨⟨⟨(R Z188 u84 84),(R (R Z4965 u14 14) u78 78),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1341,Z5486,Z1341,Z1341⟩,⟨(R u110 Z2322 110),(R Z6961 u28 28),(R u110 Z2322 110),(R u110 Z2322 110)⟩,Z3647⟩,⟨⟨(R Z462 u14 14),(R Z5058 u84 84),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R Z1601 u87 87),Z5709,(R Z1601 u87 87),(R Z1601 u87 87)⟩,⟨(R (R Z2611 u118 118) u122 122),Z7194,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z3874⟩,⟨⟨Z777,(R (R Z5189 u84 84) u117 117),Z777,Z777⟩,⟨Z1822,(R Z6311 u28 28),Z1822,Z1822⟩,⟨(R u57 Z2947 57),Z7469,(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4392⟩,⟨⟨Z982,(R (R Z5348 u90 90) u117 117),Z982,Z982⟩,⟨(R (R Z2052 u8 8) u39 39),Z6810,(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨Z3339,(R Z7690 u28 28),Z3339,Z3339⟩,Z4862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4914 u14 14) u78 78) u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1098 u30 30),(R Z5377 u90 90),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z6841 u28 28),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3437,(R Z7753 u28 28),Z3437,Z3437⟩⟩,⟨⟨Z296,(R (R Z4992 u14 14) u78 78),Z296,Z296⟩,⟨Z1391,(R Z5562 u117 117),Z1391,Z1391⟩,⟨(R (R (R Z2426 u15 15) u39 39) u43 43),Z7056,(R (R (R Z2426 u15 15) u39 39) u43 43),(R (R (R Z2426 u15 15) u39 39) u43 43)⟩,Z3733⟩,⟨⟨Z547,(R (R Z5083 u84 84) u90 90),Z547,Z547⟩,⟨(R u1 Z1663 1),Z5745,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u120 (R u116 Z2698 116) 120),(R Z7252 u28 28),(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,(R (R (R Z4058 u14 14) u78 78) u90 90)⟩,⟨⟨(R u1 Z827 1),(R Z5231 u117 117),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1871,Z6739,Z1871,Z1871⟩,⟨(R u121 Z3045 121),(R Z7528 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩,Z4692⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4932 u14 14) u78 78),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u23 (R u7 Z1145 7) 23),(R Z5406 u90 90),(R u23 (R u7 Z1145 7) 23),(R u23 (R u7 Z1145 7) 23)⟩,⟨(R u108 (R u107 Z2219 107) 108),Z6875,(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,Z3531⟩,⟨⟨(R u71 Z364 71),(R (R Z5014 u14 14) u78 78),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1485,(R Z5613 u117 117),Z1485,Z1485⟩,⟨(R u110 Z2484 110),Z7106,(R u110 Z2484 110),(R u110 Z2484 110)⟩,Z3780⟩,⟨⟨(R u108 Z588 108),(R (R Z5123 u84 84) u117 117),(R u108 Z588 108),(R u108 Z588 108)⟩,⟨Z1723,(R Z5784 u117 117),Z1723,Z1723⟩,⟨(R u62 Z2780 62),(R Z7355 u28 28),(R u62 Z2780 62),(R u62 Z2780 62)⟩,(R (R Z4100 u14 14) u78 78)⟩,⟨⟨Z879,Z5275,Z879,Z879⟩,⟨Z1937,Z6763,Z1937,Z1937⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7581,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩,(R (R Z4746 u14 14) u78 78)⟩⟩,⟨⟨⟨Z87,(R (R (R Z4951 u14 14) u78 78) u90 90),Z87,Z87⟩,⟨(R u57 Z1244 57),Z5452,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u108 (R u107 Z2276 107) 108),Z6900,(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,Z3614⟩,⟨⟨(R u65 Z422 65),(R (R Z5041 u14 14) u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u23 Z1571 23),Z5670,(R u23 Z1571 23),(R u23 Z1571 23)⟩,⟨(R Z2556 u117 117),Z7146,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3839⟩,⟨⟨(R u71 Z733 71),(R Z5156 u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1763,Z5846,Z1763,Z1763⟩,⟨(R u120 Z2914 120),Z7428,(R u120 Z2914 120),(R u120 Z2914 120)⟩,Z4216⟩,⟨⟨(R u23 Z928 23),(R (R Z5323 u90 90) u117 117),(R u23 Z928 23),(R u23 Z928 23)⟩,⟨(R u71 Z2007 71),Z6794,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R Z3260 u125 125) u128 128),Z7615,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩,Z4828⟩⟩,⟨⟨⟨(R Z192 u84 84),(R (R Z4972 u14 14) u78 78),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R Z1365 u28 28),Z5502,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u110 Z2330 110),Z6976,(R u110 Z2330 110),(R u110 Z2330 110)⟩,Z3663⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R Z5063 u84 84),(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨Z1606,(R Z5713 u117 117),Z1606,Z1606⟩,⟨(R Z2635 u52 52),Z7203,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3878⟩,⟨⟨(R (R Z783 u8 8) u15 15),(R Z5195 u90 90),(R (R Z783 u8 8) u15 15),(R (R Z783 u8 8) u15 15)⟩,⟨Z1845,Z6713,Z1845,Z1845⟩,⟨(R u121 Z2957 121),Z7493,(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4432⟩,⟨⟨Z1023,(R Z5353 u90 90),Z1023,Z1023⟩,⟨(R u120 Z2059 120),Z6815,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨Z3353,Z7706,Z3353,Z3353⟩,Z4888⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z4919 u14 14) u78 78) u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1114,(R Z5390 u90 90),Z1114,Z1114⟩,⟨(R u121 Z2128 121),Z6848,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3446,Z7777,Z3446,Z3446⟩⟩,⟨⟨(R u71 Z319 71),(R (R (R Z4998 u14 14) u78 78) u117 117),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1427,Z5580,Z1427,Z1427⟩,⟨(R u107 Z2439 107),(R Z7072 u28 28),(R u107 Z2439 107),(R u107 Z2439 107)⟩,Z3739⟩,⟨⟨(R Z567 u28 28),(R Z5096 u84 84),(R Z567 u28 28),(R Z567 u28 28)⟩,⟨(R u65 Z1692 65),Z5752,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 (R Z2716 u84 84) 116),Z7265,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,(R (R Z4072 u14 14) u78 78)⟩,⟨⟨(R u65 Z847 65),Z5258,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1895 u5 5) u39 39),Z6743,(R (R Z1895 u5 5) u39 39),(R (R Z1895 u5 5) u39 39)⟩,⟨(R u121 (R u107 Z3056 107) 121),Z7541,(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩,Z4732⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4937 u14 14) u78 78) u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1182,(R Z5411 u90 90),Z1182,Z1182⟩,⟨(R u108 (R u107 Z2223 107) 108),Z6886,(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,Z3566⟩,⟨⟨(R u71 Z368 71),(R (R Z5019 u14 14) u78 78),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1496 u94 94) u125 125),Z5638,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u110 (R u108 Z2493 108) 110),(R Z7118 u28 28),(R u110 (R u108 Z2493 108) 110),(R u110 (R u108 Z2493 108) 110)⟩,Z3786⟩,⟨⟨(R u108 Z592 108),(R Z5136 u84 84),(R u108 Z592 108),(R u108 Z592 108)⟩,⟨Z1734,(R Z5824 u117 117),Z1734,Z1734⟩,⟨(R u62 Z2792 62),Z7400,(R u62 Z2792 62),(R u62 Z2792 62)⟩,(R (R Z4114 u14 14) u78 78)⟩,⟨⟨Z909,Z5292,Z909,Z909⟩,⟨(R Z1950 u46 46),Z6773,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R Z7590 u28 28),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩,(R Z4751 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4955 u14 14) u78 78),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u121 Z1277 121),Z5463,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 Z2285 108),Z6932,(R u108 Z2285 108),(R u108 Z2285 108)⟩,Z3620⟩,⟨⟨(R u65 Z430 65),(R (R Z5046 u14 14) u78 78),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1585,(R Z5694 u117 117),Z1585,Z1585⟩,⟨(R Z2582 u52 52),Z7157,(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3860⟩,⟨⟨(R u71 Z742 71),(R Z5172 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R (R Z1787 u3 3) u39 39) u43 43),Z5856,(R (R (R Z1787 u3 3) u39 39) u43 43),(R (R (R Z1787 u3 3) u39 39) u43 43)⟩,⟨(R u57 Z2939 57),(R Z7444 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4276 u90 90)⟩,⟨⟨(R (R Z964 u84 84) u87 87),(R Z5335 u90 90),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨(R u71 Z2016 71),Z6799,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3318,(R Z7633 u28 28),Z3318,Z3318⟩,Z4841⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4977 u14 14) u78 78),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1372,Z5516,Z1372,Z1372⟩,⟨Z2339,(R Z6995 u28 28),Z2339,Z2339⟩,Z3677⟩,⟨⟨Z493,(R Z5068 u84 84),Z493,Z493⟩,⟨(R (R Z1631 u28 28) u64 64),Z5726,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u116 Z2643 116),(R Z7217 u28 28),(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3882⟩,⟨⟨Z803,(R Z5201 u90 90),Z803,Z803⟩,⟨(R u116 (R u108 Z1852 108) 116),Z6720,(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7503,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,(R Z4500 u117 117)⟩,⟨⟨(R (R Z1072 u87 87) u117 117),(R Z5362 u90 90),(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨(R u120 Z2070 120),Z6822,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨Z3373,Z7718,Z3373,Z3373⟩,(R Z4894 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4906 u14 14) u78 78) u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1077,(R Z5368 u90 90),Z1077,Z1077⟩,⟨Z2078,Z6831,Z2078,Z2078⟩,⟨Z3413,(R Z7741 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u14 14),(R (R Z4984 u14 14) u78 78),(R (R (R Z271 u5 5) u8 8) u14 14),(R (R (R Z271 u5 5) u8 8) u14 14)⟩,⟨Z1379,Z5534,Z1379,Z1379⟩,⟨(R u126 (R u110 Z2386 110) 126),Z7038,(R u126 (R u110 Z2386 110) 126),(R u126 (R u110 Z2386 110) 126)⟩,Z3696⟩,⟨⟨Z522,(R (R Z5074 u84 84) u90 90),Z522,Z522⟩,⟨Z1649,Z5733,Z1649,Z1649⟩,⟨(R u116 Z2648 116),Z7232,(R u116 Z2648 116),(R u116 Z2648 116)⟩,(R (R Z3974 u14 14) u78 78)⟩,⟨⟨(R Z808 u78 78),(R Z5207 u90 90),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨(R u116 (R u108 Z1858 108) 116),Z6728,(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨Z3018,Z7515,Z3018,Z3018⟩,Z4572⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4924 u14 14) u78 78),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5397 u90 90),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R Z2161 u46 46),Z6858,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3472,Z7824,Z3472,Z3472⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z5005 u14 14) u78 78),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1445 u84 84),Z5602,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨Z2454,(R Z7085 u28 28),Z2454,Z2454⟩,Z3759⟩,⟨⟨(R u108 Z579 108),(R Z5107 u84 84),(R u108 Z579 108),(R u108 Z579 108)⟩,⟨(R u65 Z1701 65),Z5774,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2735,Z7278,Z2735,Z2735⟩,(R (R Z4082 u14 14) u78 78)⟩,⟨⟨(R u65 Z856 65),Z5266,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1922 u117 117),Z6751,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z3071,Z7552,Z3071,Z3071⟩,(R (R Z4737 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4942 u14 14) u78 78) u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u120 Z1223 120),Z5425,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u108 (R u107 Z2269 107) 108),(R Z6891 u28 28),(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,Z3574⟩,⟨⟨(R u1 Z389 1),(R (R (R Z5032 u14 14) u78 78) u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1554,Z5652,Z1554,Z1554⟩,⟨(R u57 Z2512 57),(R Z7129 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3806⟩,⟨⟨(R (R Z625 u5 5) u15 15),(R (R Z5144 u84 84) u117 117),(R (R Z625 u5 5) u15 15),(R (R Z625 u5 5) u15 15)⟩,⟨Z1755,(R Z5833 u117 117),Z1755,Z1755⟩,⟨(R u23 Z2843 23),Z7412,(R u23 Z2843 23),(R u23 Z2843 23)⟩,(R Z4132 u84 84)⟩,⟨⟨(R Z915 u90 90),Z5301,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1957,Z6784,Z1957,Z1957⟩,⟨(R Z3234 u64 64),Z7599,(R Z3234 u64 64),(R Z3234 u64 64)⟩,Z4778⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u8 8),(R (R Z4961 u14 14) u78 78),(R (R Z163 u3 3) u8 8),(R (R Z163 u3 3) u8 8)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5469 u117 117),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R Z2318 u46 46),(R Z6949 u28 28),(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3642⟩,⟨⟨Z456,(R (R (R Z5053 u14 14) u78 78) u117 117),Z456,Z456⟩,⟨Z1595,(R Z5703 u117 117),Z1595,Z1595⟩,⟨(R u116 Z2590 116),Z7183,(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3866⟩,⟨⟨(R u71 Z751 71),(R Z5182 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1814,(R Z5871 u117 117),Z1814,Z1814⟩,⟨(R u57 Z2944 57),(R Z7450 u28 28),(R u57 Z2944 57),(R u57 Z2944 57)⟩,Z4348⟩,⟨⟨Z971,(R Z5344 u90 90),Z971,Z971⟩,⟨(R u71 Z2023 71),Z6807,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3331,Z7668,Z3331,Z3331⟩,Z4853⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4910 u14 14) u78 78) u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1083,(R Z5374 u90 90),Z1083,Z1083⟩,⟨(R u57 Z2100 57),Z6836,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3425,(R Z7748 u28 28),Z3425,Z3425⟩⟩,⟨⟨Z292,(R (R Z4989 u14 14) u78 78),Z292,Z292⟩,⟨Z1388,Z5541,Z1388,Z1388⟩,⟨Z2401,Z7046,Z2401,Z2401⟩,Z3712⟩,⟨⟨(R u107 Z538 107),(R (R Z5080 u84 84) u90 90),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R Z1657 u128 128),Z5741,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2665,(R Z7248 u28 28),Z2665,Z2665⟩,(R (R (R Z4050 u14 14) u78 78) u84 84)⟩,⟨⟨(R u1 Z817 1),Z5220,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u108 Z1862 108),Z6735,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u57 Z3029 57),(R Z7524 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩,Z4666⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4929 u14 14) u78 78),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u23 (R u7 Z1139 7) 23),(R Z5402 u90 90),(R u23 (R u7 Z1139 7) 23),(R u23 (R u7 Z1139 7) 23)⟩,⟨(R u108 Z2177 108),Z6864,(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3512⟩,⟨⟨(R u71 Z361 71),(R (R Z5010 u14 14) u78 78),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1469 u30 30),Z5607,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z7100,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,Z3775⟩,⟨⟨(R u108 Z585 108),(R Z5114 u84 84),(R u108 Z585 108),(R u108 Z585 108)⟩,⟨Z1712,(R Z5779 u117 117),Z1712,Z1712⟩,⟨Z2744,(R Z7322 u28 28),Z2744,Z2744⟩,(R (R Z4094 u14 14) u78 78)⟩,⟨⟨Z875,Z5271,Z875,Z875⟩,⟨Z1928,Z6757,Z1928,Z1928⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),Z7573,(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64)⟩,(R (R Z4741 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4947 u14 14) u78 78) u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1235,Z5437,Z1235,Z1235⟩,⟨(R u108 (R u107 Z2273 107) 108),Z6895,(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,Z3591⟩,⟨⟨(R u65 Z415 65),(R (R Z5037 u14 14) u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1560,Z5661,Z1560,Z1560⟩,⟨(R u121 Z2542 121),(R Z7136 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3833⟩,⟨⟨(R Z649 u78 78),(R Z5152 u84 84),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1760,Z5841,Z1760,Z1760⟩,⟨(R (R Z2877 u87 87) u117 117),Z7417,(R (R Z2877 u87 87) u117 117),(R (R Z2877 u87 87) u117 117)⟩,(R Z4182 u84 84)⟩,⟨⟨(R u23 Z922 23),(R Z5316 u90 90),(R u23 Z922 23),(R u23 Z922 23)⟩,⟨(R u110 Z1965 110),Z6788,(R u110 Z1965 110),(R u110 Z1965 110)⟩,⟨Z3257,Z7609,Z3257,Z3257⟩,Z4803⟩⟩,⟨⟨⟨Z189,(R (R Z4967 u14 14) u78 78),Z189,Z189⟩,⟨Z1358,Z5492,Z1358,Z1358⟩,⟨(R u110 Z2323 110),Z6964,(R u110 Z2323 110),(R u110 Z2323 110)⟩,Z3651⟩,⟨⟨Z464,(R Z5059 u84 84),Z464,Z464⟩,⟨(R Z1603 u87 87),Z5710,(R Z1603 u87 87),(R Z1603 u87 87)⟩,⟨Z2613,Z7195,Z2613,Z2613⟩,Z3875⟩,⟨⟨(R (R (R Z779 u8 8) u14 14) u15 15),(R Z5192 u84 84),(R (R (R Z779 u8 8) u14 14) u15 15),(R (R (R Z779 u8 8) u14 14) u15 15)⟩,⟨Z1825,(R Z6363 u28 28),Z1825,Z1825⟩,⟨(R u57 Z2948 57),Z7474,(R u57 Z2948 57),(R u57 Z2948 57)⟩,Z4404⟩,⟨⟨(R (R Z992 u28 28) u52 52),(R Z5350 u90 90),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R (R (R Z2053 u8 8) u39 39) u56 56),Z6811,(R (R (R Z2053 u8 8) u39 39) u56 56),(R (R (R Z2053 u8 8) u39 39) u56 56)⟩,⟨Z3341,(R Z7692 u28 28),Z3341,Z3341⟩,Z4863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4915 u14 14) u78 78) u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1103,(R (R Z5378 u90 90) u117 117),Z1103,Z1103⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z6843 u28 28),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3441,(R Z7754 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R Z297 u78 78),(R (R Z4994 u14 14) u78 78),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1392,Z5570,Z1392,Z1392⟩,⟨(R u107 Z2433 107),Z7061,(R u107 Z2433 107),(R u107 Z2433 107)⟩,Z3735⟩,⟨⟨Z548,(R (R Z5086 u84 84) u90 90),Z548,Z548⟩,⟨(R u1 Z1666 1),Z5746,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u120 (R u116 Z2703 116) 120),(R Z7254 u28 28),(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,(R (R (R Z4060 u14 14) u78 78) u90 90)⟩,⟨⟨(R u65 Z840 65),Z5237,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1879,Z6740,Z1879,Z1879⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z7530 u28 28),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩,Z4702⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4933 u14 14) u78 78) u117 117),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u23 (R u7 Z1146 7) 23),(R Z5407 u90 90),(R u23 (R u7 Z1146 7) 23),(R u23 (R u7 Z1146 7) 23)⟩,⟨(R u108 (R u107 Z2220 107) 108),Z6877,(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,Z3534⟩,⟨⟨(R u71 Z365 71),(R (R Z5015 u14 14) u78 78),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1487,Z5615,Z1487,Z1487⟩,⟨(R u108 Z2487 108),Z7107,(R u108 Z2487 108),(R u108 Z2487 108)⟩,Z3782⟩,⟨⟨Z589,(R Z5127 u84 84),Z589,Z589⟩,⟨Z1724,(R Z5785 u117 117),Z1724,Z1724⟩,⟨(R u62 Z2781 62),Z7370,(R u62 Z2781 62),(R u62 Z2781 62)⟩,(R (R Z4102 u14 14) u78 78)⟩,⟨⟨Z882,Z5276,Z882,Z882⟩,⟨(R Z1945 u46 46),Z6766,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7582,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩,(R (R (R Z4747 u14 14) u78 78) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4952 u14 14) u78 78),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u57 Z1248 57),Z5458,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u108 (R u107 Z2277 107) 108),Z6909,(R u108 (R u107 Z2277 107) 108),(R u108 (R u107 Z2277 107) 108)⟩,Z3615⟩,⟨⟨(R u65 Z424 65),(R (R Z5042 u14 14) u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1580,Z5671,Z1580,Z1580⟩,⟨Z2560,Z7147,Z2560,Z2560⟩,Z3854⟩,⟨⟨(R u71 Z736 71),(R (R Z5168 u84 84) u117 117),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1764,(R Z5848 u117 117),Z1764,Z1764⟩,⟨(R u120 (R u116 Z2923 116) 120),(R Z7434 u28 28),(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩,(R Z4240 u117 117)⟩,⟨⟨(R u23 Z930 23),(R Z5325 u90 90),(R u23 Z930 23),(R u23 Z930 23)⟩,⟨(R u71 Z2010 71),(R Z6796 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R Z3261 u125 125) u128 128),Z7618,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩,Z4831⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4973 u14 14) u78 78),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1368,(R Z5504 u117 117),Z1368,Z1368⟩,⟨Z2332,Z6984,Z2332,Z2332⟩,Z3670⟩,⟨⟨(R Z490 u90 90),(R Z5065 u84 84),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1614,Z5715,Z1614,Z1614⟩,⟨(R Z2638 u52 52),(R Z7205 u28 28),(R Z2638 u52 52),(R Z2638 u52 52)⟩,Z3879⟩,⟨⟨Z790,(R Z5197 u90 90),Z790,Z790⟩,⟨(R u116 Z1847 116),Z6714,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u121 Z2961 121),Z7494,(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4452⟩,⟨⟨(R u23 Z1025 23),(R Z5357 u90 90),(R u23 Z1025 23),(R u23 Z1025 23)⟩,⟨(R u120 Z2062 120),Z6817,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨Z3355,Z7707,Z3355,Z3355⟩,(R Z4890 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z4920 u14 14) u78 78) u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z5391 u90 90),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨Z2136,Z6849,Z2136,Z2136⟩,⟨Z3449,Z7803,Z3449,Z3449⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z5000 u14 14) u78 78),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1439,(R Z5582 u117 117),Z1439,Z1439⟩,⟨Z2441,Z7073,Z2441,Z2441⟩,Z3750⟩,⟨⟨Z575,(R Z5097 u84 84),Z575,Z575⟩,⟨(R u65 Z1694 65),(R Z5764 u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2722,Z7266,Z2722,Z2722⟩,(R (R Z4074 u14 14) u78 78)⟩,⟨⟨(R u65 Z849 65),Z5260,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1898,Z6745,Z1898,Z1898⟩,⟨(R u121 Z3057 121),Z7543,(R u121 Z3057 121),(R u121 Z3057 121)⟩,(R (R (R Z4733 u14 14) u78 78) u84 84)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4938 u14 14) u78 78) u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u23 Z1183 23),(R (R Z5413 u90 90) u117 117),(R u23 Z1183 23),(R u23 Z1183 23)⟩,⟨(R u108 (R u107 Z2224 107) 108),Z6887,(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,Z3568⟩,⟨⟨(R u71 Z369 71),(R (R Z5020 u14 14) u78 78),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5639 u117 117),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u110 Z2495 110),Z7121,(R u110 Z2495 110),(R u110 Z2495 110)⟩,Z3789⟩,⟨⟨Z593,(R Z5137 u84 84),Z593,Z593⟩,⟨Z1735,Z5826,Z1735,Z1735⟩,⟨Z2825,(R Z7401 u28 28),Z2825,Z2825⟩,(R (R Z4116 u14 14) u78 78)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5294 u117 117),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1951,Z6779,Z1951,Z1951⟩,⟨Z3211,(R Z7591 u28 28),Z3211,Z3211⟩,(R (R Z4752 u84 84) u90 90)⟩⟩,⟨⟨⟨Z141,(R (R Z4956 u14 14) u78 78),Z141,Z141⟩,⟨(R u121 Z1279 121),Z5465,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u108 Z2294 108),Z6933,(R u108 Z2294 108),(R u108 Z2294 108)⟩,Z3632⟩,⟨⟨(R u65 Z431 65),(R (R (R Z5047 u14 14) u78 78) u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1586,Z5696,Z1586,Z1586⟩,⟨(R Z2584 u52 52),Z7158,(R Z2584 u52 52),(R Z2584 u52 52)⟩,Z3861⟩,⟨⟨(R u71 Z745 71),(R (R Z5174 u84 84) u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1788 u3 3) u39 39),(R Z5858 u117 117),(R (R Z1788 u3 3) u39 39),(R (R Z1788 u3 3) u39 39)⟩,⟨(R u57 Z2940 57),(R Z7445 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4288 u90 90)⟩,⟨⟨(R (R Z966 u84 84) u87 87),(R (R Z5336 u90 90) u117 117),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R u71 Z2018 71),Z6800,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3319,Z7637,Z3319,Z3319⟩,Z4843⟩⟩,⟨⟨⟨Z247,(R (R Z4978 u14 14) u78 78),Z247,Z247⟩,⟨Z1373,(R Z5517 u117 117),Z1373,Z1373⟩,⟨(R Z2347 u125 125),(R Z6996 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3689⟩,⟨⟨(R (R Z514 u3 3) u15 15),(R (R Z5069 u84 84) u117 117),(R (R Z514 u3 3) u15 15),(R (R Z514 u3 3) u15 15)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5727,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2644 116),Z7219,(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3883⟩,⟨⟨Z804,(R Z5202 u90 90),Z804,Z804⟩,⟨(R u108 Z1853 108),Z6723,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7506,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,Z4508⟩,⟨⟨(R (R Z1073 u87 87) u117 117),(R Z5363 u90 90),(R (R Z1073 u87 87) u117 117),(R (R Z1073 u87 87) u117 117)⟩,⟨(R u120 Z2072 120),Z6823,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨Z3375,(R Z7733 u28 28),Z3375,Z3375⟩,Z4897⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4907 u14 14) u78 78) u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1079,(R (R Z5369 u90 90) u117 117),Z1079,Z1079⟩,⟨Z2083,Z6832,Z2083,Z2083⟩,⟨Z3415,(R Z7742 u28 28),Z3415,Z3415⟩⟩,⟨⟨Z285,(R (R Z4985 u14 14) u78 78),Z285,Z285⟩,⟨Z1381,Z5536,Z1381,Z1381⟩,⟨(R u126 (R u110 Z2388 110) 126),Z7041,(R u126 (R u110 Z2388 110) 126),(R u126 (R u110 Z2388 110) 126)⟩,Z3707⟩,⟨⟨(R u107 Z523 107),(R (R Z5075 u84 84) u90 90),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5734 u117 117),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u116 Z2649 116),(R Z7238 u28 28),(R u116 Z2649 116),(R u116 Z2649 116)⟩,(R (R Z3976 u14 14) u78 78)⟩,⟨⟨Z809,Z5211,Z809,Z809⟩,⟨(R u108 Z1859 108),Z6730,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u57 Z3019 57),Z7516,(R u57 Z3019 57),(R u57 Z3019 57)⟩,Z4584⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4925 u14 14) u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u23 (R u7 Z1132 7) 23),(R Z5398 u90 90),(R u23 (R u7 Z1132 7) 23),(R u23 (R u7 Z1132 7) 23)⟩,⟨(R (R Z2162 u44 44) u46 46),Z6860,(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,Z3475⟩,⟨⟨(R u71 Z329 71),(R (R Z5006 u14 14) u78 78),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1446 u84 84) u90 90),Z5603,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨Z2463,Z7088,Z2463,Z2463⟩,Z3760⟩,⟨⟨Z580,(R Z5109 u84 84),Z580,Z580⟩,⟨(R u65 Z1703 65),(R Z5775 u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2740,Z7295,Z2740,Z2740⟩,(R (R Z4084 u14 14) u78 78)⟩,⟨⟨Z859,Z5267,Z859,Z859⟩,⟨(R Z1923 u117 117),Z6753,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R (R (R Z3092 u44 44) u52 52) u64 64),Z7558,(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R (R Z3092 u44 44) u52 52) u64 64)⟩,(R (R Z4738 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4944 u14 14) u78 78) u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u120 Z1224 120),Z5429,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u108 (R u107 Z2270 107) 108),Z6892,(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,Z3575⟩,⟨⟨(R u1 Z392 1),(R (R Z5034 u14 14) u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u23 Z1555 23),Z5656,(R u23 Z1555 23),(R u23 Z1555 23)⟩,⟨(R u57 Z2518 57),(R Z7130 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3808⟩,⟨⟨Z644,(R Z5146 u84 84),Z644,Z644⟩,⟨Z1757,(R Z5834 u117 117),Z1757,Z1757⟩,⟨(R u120 Z2856 120),(R Z7413 u28 28),(R u120 Z2856 120),(R u120 Z2856 120)⟩,(R Z4150 u84 84)⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z5302,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u110 Z1959 110),Z6785,(R u110 Z1959 110),(R u110 Z1959 110)⟩,⟨(R Z3235 u64 64),Z7605,(R Z3235 u64 64),(R Z3235 u64 64)⟩,(R Z4780 u117 117)⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u8 8),(R (R (R Z4962 u14 14) u78 78) u117 117),(R (R Z164 u3 3) u8 8),(R (R Z164 u3 3) u8 8)⟩,⟨(R Z1312 u28 28),Z5471,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R Z2319 u46 46),Z6954,(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3644⟩,⟨⟨Z460,(R (R Z5056 u14 14) u78 78),Z460,Z460⟩,⟨Z1598,(R Z5704 u117 117),Z1598,Z1598⟩,⟨Z2596,Z7191,Z2596,Z2596⟩,Z3868⟩,⟨⟨Z754,(R Z5186 u84 84),Z754,Z754⟩,⟨Z1818,(R Z6131 u28 28),Z1818,Z1818⟩,⟨(R u57 Z2945 57),Z7461,(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4364⟩,⟨⟨Z973,(R Z5346 u90 90),Z973,Z973⟩,⟨Z2030,(R Z6808 u28 28),Z2030,Z2030⟩,⟨Z3333,Z7673,Z3333,Z3333⟩,Z4857⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4911 u14 14) u78 78) u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1088,(R Z5375 u90 90),Z1088,Z1088⟩,⟨(R u57 Z2102 57),(R Z6839 u28 28),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3427,(R Z7749 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R Z294 u78 78),(R (R Z4990 u14 14) u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1389,Z5560,Z1389,Z1389⟩,⟨Z2404,Z7047,Z2404,Z2404⟩,Z3713⟩,⟨⟨Z540,(R (R Z5081 u84 84) u90 90),Z540,Z540⟩,⟨(R (R Z1658 u94 94) u128 128),Z5742,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u120 (R u116 Z2693 116) 120),(R Z7249 u28 28),(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,(R (R (R Z4052 u14 14) u78 78) u84 84)⟩,⟨⟨(R u1 Z823 1),Z5224,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u116 Z1863 116),Z6737,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u57 Z3031 57),(R Z7525 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩,Z4668⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4930 u14 14) u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u23 (R u7 Z1141 7) 23),(R Z5403 u90 90),(R u23 (R u7 Z1141 7) 23),(R u23 (R u7 Z1141 7) 23)⟩,⟨(R u108 (R u107 Z2216 107) 108),Z6868,(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,Z3515⟩,⟨⟨(R u71 Z362 71),(R (R Z5011 u14 14) u78 78),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1470 u30 30),Z5611,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u110 (R u108 Z2481 108) 110),Z7101,(R u110 (R u108 Z2481 108) 110),(R u110 (R u108 Z2481 108) 110)⟩,Z3776⟩,⟨⟨Z586,(R Z5117 u84 84),Z586,Z586⟩,⟨Z1713,Z5781,Z1713,Z1713⟩,⟨Z2745,Z7325,Z2745,Z2745⟩,(R (R Z4096 u14 14) u78 78)⟩,⟨⟨Z877,Z5272,Z877,Z877⟩,⟨Z1931,Z6759,Z1931,Z1931⟩,⟨(R u116 (R u108 Z3117 108) 116),(R Z7578 u28 28),(R u116 (R u108 Z3117 108) 116),(R u116 (R u108 Z3117 108) 116)⟩,(R (R Z4743 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R (R Z4948 u14 14) u78 78) u90 90) u117 117),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u57 Z1239 57),Z5438,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u108 (R u107 Z2274 107) 108),Z6896,(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,Z3593⟩,⟨⟨(R u65 Z418 65),(R (R (R Z5038 u14 14) u78 78) u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u23 Z1562 23),Z5666,(R u23 Z1562 23),(R u23 Z1562 23)⟩,⟨(R u121 Z2547 121),Z7138,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3835⟩,⟨⟨(R Z650 u78 78),(R (R Z5153 u84 84) u117 117),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1761,(R Z5843 u117 117),Z1761,Z1761⟩,⟨(R u120 (R u116 Z2910 116) 120),Z7418,(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩,(R Z4184 u84 84)⟩,⟨⟨(R u23 Z924 23),(R Z5321 u90 90),(R u23 Z924 23),(R u23 Z924 23)⟩,⟨(R u110 Z1968 110),Z6792,(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨(R (R Z3258 u125 125) u128 128),Z7611,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩,Z4806⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z4968 u14 14) u78 78),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z1363 u28 28),Z5494,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u110 Z2325 110),Z6966,(R u110 Z2325 110),(R u110 Z2325 110)⟩,Z3656⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z5060 u84 84),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R Z1604 u87 87),Z5711,(R Z1604 u87 87),(R Z1604 u87 87)⟩,⟨Z2632,Z7196,Z2632,Z2632⟩,Z3876⟩,⟨⟨(R (R (R Z780 u8 8) u14 14) u15 15),(R Z5193 u90 90),(R (R (R Z780 u8 8) u14 14) u15 15),(R (R (R Z780 u8 8) u14 14) u15 15)⟩,⟨Z1831,Z6469,Z1831,Z1831⟩,⟨(R u121 Z2955 121),Z7489,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4408 u117 117)⟩,⟨⟨(R (R Z994 u28 28) u52 52),(R Z5351 u90 90),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R (R (R Z2054 u8 8) u39 39) u56 56),Z6812,(R (R (R Z2054 u8 8) u39 39) u56 56),(R (R (R Z2054 u8 8) u39 39) u56 56)⟩,⟨Z3351,(R Z7696 u28 28),Z3351,Z3351⟩,Z4867⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z4916 u14 14) u78 78) u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1105,(R Z5380 u90 90),Z1105,Z1105⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z6845 u28 28),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3443,Z7769,Z3443,Z3443⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z4996 u14 14) u78 78),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1393,(R Z5573 u117 117),Z1393,Z1393⟩,⟨(R u107 Z2434 107),Z7069,(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3737⟩,⟨⟨Z551,(R (R Z5087 u84 84) u90 90),Z551,Z551⟩,⟨(R u1 Z1672 1),(R Z5748 u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u120 (R u116 Z2704 116) 120),(R Z7256 u28 28),(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,(R (R Z4064 u14 14) u78 78)⟩,⟨⟨(R u65 Z843 65),Z5241,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1893 u5 5) u39 39),Z6741,(R (R Z1893 u5 5) u39 39),(R (R Z1893 u5 5) u39 39)⟩,⟨(R u121 Z3048 121),Z7532,(R u121 Z3048 121),(R u121 Z3048 121)⟩,Z4704⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4935 u14 14) u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u23 (R u7 Z1148 7) 23),(R (R Z5408 u90 90) u117 117),(R u23 (R u7 Z1148 7) 23),(R u23 (R u7 Z1148 7) 23)⟩,⟨(R u108 (R u107 Z2221 107) 108),Z6884,(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,Z3563⟩,⟨⟨(R u71 Z366 71),(R (R Z5016 u14 14) u78 78),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1490,Z5631,Z1490,Z1490⟩,⟨Z2489,Z7111,Z2489,Z2489⟩,Z3783⟩,⟨⟨(R u108 Z590 108),(R Z5128 u84 84),(R u108 Z590 108),(R u108 Z590 108)⟩,⟨Z1726,Z5788,Z1726,Z1726⟩,⟨(R u62 Z2789 62),Z7378,(R u62 Z2789 62),(R u62 Z2789 62)⟩,(R (R Z4104 u14 14) u78 78)⟩,⟨⟨Z887,Z5286,Z887,Z887⟩,⟨(R Z1946 u46 46),Z6768,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7588 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩,(R (R Z4749 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4953 u14 14) u78 78),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u121 Z1274 121),(R Z5460 u117 117),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u108 (R u107 Z2278 107) 108),Z6911,(R u108 (R u107 Z2278 107) 108),(R u108 (R u107 Z2278 107) 108)⟩,Z3616⟩,⟨⟨(R u65 Z427 65),(R (R (R Z5043 u14 14) u78 78) u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1582,Z5685,Z1582,Z1582⟩,⟨Z2579,Z7152,Z2579,Z2579⟩,Z3858⟩,⟨⟨(R u71 Z739 71),(R Z5170 u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1765,(R Z5849 u117 117),Z1765,Z1765⟩,⟨(R (R u120 (R Z2928 u118 118) 120) u128 128),Z7436,(R (R u120 (R Z2928 u118 118) 120) u128 128),(R (R u120 (R Z2928 u118 118) 120) u128 128)⟩,Z4248⟩,⟨⟨(R u23 Z935 23),(R Z5332 u90 90),(R u23 Z935 23),(R u23 Z935 23)⟩,⟨(R u71 Z2012 71),Z6797,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R Z3263 u125 125),Z7620,(R Z3263 u125 125),(R Z3263 u125 125)⟩,Z4838⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4974 u14 14) u78 78),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1369,(R Z5505 u117 117),Z1369,Z1369⟩,⟨Z2334,Z6985,Z2334,Z2334⟩,Z3672⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R Z5066 u84 84),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5716,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2640 116),Z7208,(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3880⟩,⟨⟨Z794,(R Z5198 u90 90),Z794,Z794⟩,⟨(R u108 Z1849 108),Z6716,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u121 Z2962 121),Z7501,(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4464⟩,⟨⟨Z1032,(R (R Z5359 u90 90) u117 117),Z1032,Z1032⟩,⟨(R u120 Z2064 120),Z6818,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨Z3359,Z7709,Z3359,Z3359⟩,Z4892⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R (R Z4921 u14 14) u78 78) u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1125 u118 118),(R Z5392 u90 90),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2145,Z6851,Z2145,Z2145⟩,⟨Z3469,Z7809,Z3469,Z3469⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z5001 u14 14) u78 78),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1441 u84 84) u90 90),(R Z5583 u117 117),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨(R u107 Z2444 107),Z7075,(R u107 Z2444 107),(R u107 Z2444 107)⟩,Z3753⟩,⟨⟨(R u108 Z576 108),(R (R Z5098 u84 84) u117 117),(R u108 Z576 108),(R u108 Z576 108)⟩,⟨(R u65 Z1695 65),Z5766,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2723,Z7267,Z2723,Z2723⟩,(R (R Z4076 u14 14) u78 78)⟩,⟨⟨(R u65 Z851 65),Z5262,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1919,Z6747,Z1919,Z1919⟩,⟨(R u121 (R u107 Z3058 107) 121),Z7545,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩,(R (R Z4734 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4939 u14 14) u78 78) u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u23 Z1184 23),(R (R Z5414 u90 90) u117 117),(R u23 Z1184 23),(R u23 Z1184 23)⟩,⟨(R u108 (R u107 Z2225 107) 108),Z6888,(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,Z3569⟩,⟨⟨(R u71 Z370 71),(R (R Z5029 u14 14) u78 78),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5641,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u108 Z2498 108),Z7123,(R u108 Z2498 108),(R u108 Z2498 108)⟩,Z3801⟩,⟨⟨Z599,(R Z5138 u84 84),Z599,Z599⟩,⟨Z1743,Z5827,Z1743,Z1743⟩,⟨Z2836,Z7403,Z2836,Z2836⟩,(R (R Z4120 u14 14) u78 78)⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5296,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u110 Z1952 110),Z6780,(R u110 Z1952 110),(R u110 Z1952 110)⟩,⟨Z3231,(R Z7592 u28 28),Z3231,Z3231⟩,(R Z4762 u84 84)⟩⟩,⟨⟨⟨Z157,(R (R Z4958 u14 14) u78 78),Z157,Z157⟩,⟨(R u121 Z1280 121),Z5466,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2295,(R Z6936 u28 28),Z2295,Z2295⟩,Z3633⟩,⟨⟨Z436,(R (R Z5049 u14 14) u78 78),Z436,Z436⟩,⟨Z1589,Z5697,Z1589,Z1589⟩,⟨Z2585,Z7166,Z2585,Z2585⟩,Z3862⟩,⟨⟨(R u71 Z746 71),(R Z5176 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R (R Z1790 u3 3) u39 39) u43 43),(R Z5859 u117 117),(R (R (R Z1790 u3 3) u39 39) u43 43),(R (R (R Z1790 u3 3) u39 39) u43 43)⟩,⟨(R u57 Z2941 57),(R Z7446 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4292 u90 90)⟩,⟨⟨(R Z967 u84 84),(R Z5338 u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u71 Z2019 71),Z6801,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3321,(R Z7646 u28 28),Z3321,Z3321⟩,(R Z4845 u117 117)⟩⟩,⟨⟨⟨(R (R (R Z268 u5 5) u8 8) u14 14),(R (R Z4980 u14 14) u78 78),(R (R (R Z268 u5 5) u8 8) u14 14),(R (R (R Z268 u5 5) u8 8) u14 14)⟩,⟨Z1375,Z5519,Z1375,Z1375⟩,⟨(R u126 (R u110 Z2377 110) 126),Z7009,(R u126 (R u110 Z2377 110) 126),(R u126 (R u110 Z2377 110) 126)⟩,Z3690⟩,⟨⟨(R (R (R Z515 u3 3) u15 15) u43 43),(R Z5071 u84 84),(R (R (R Z515 u3 3) u15 15) u43 43),(R (R (R Z515 u3 3) u15 15) u43 43)⟩,⟨Z1637,(R Z5728 u117 117),Z1637,Z1637⟩,⟨(R u116 Z2645 116),Z7220,(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3884⟩,⟨⟨(R Z805 u78 78),(R Z5203 u90 90),(R Z805 u78 78),(R Z805 u78 78)⟩,⟨(R u116 Z1854 116),Z6724,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7511,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R Z4540 u117 117)⟩,⟨⟨(R Z1074 u117 117),(R Z5365 u90 90),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u120 Z2073 120),Z6824,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨Z3376,(R Z7734 u28 28),Z3376,Z3376⟩,(R Z4899 u117 117)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29473 ok29473)
