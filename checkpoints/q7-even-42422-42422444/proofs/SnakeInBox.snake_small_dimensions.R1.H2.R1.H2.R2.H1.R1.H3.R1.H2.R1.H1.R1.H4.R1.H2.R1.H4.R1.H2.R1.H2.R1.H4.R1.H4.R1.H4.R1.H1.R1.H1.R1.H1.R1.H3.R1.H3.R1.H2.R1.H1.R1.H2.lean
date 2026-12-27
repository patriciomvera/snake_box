import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s36769 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3473749) (lf 82472499068936) (lf 155653)) (node (lf 53330676293663) (lf 109960491778120) (lf 107764890763326) (lf 53330676293663)) (node (lf 8338874188302428700867) (lf 9150485875051465343020) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 122610245099679) (lf 8412724209487914467392) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 13490069641) (lf 112159246352395) (lf 6125012663782550487052) (lf 13490069641)) (node (lf 88858040197222780681601030) (lf 8412490002516081475612) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14564270279) (lf 954875276826345524) (lf 14564270279) (lf 14564270279)) (node (lf 61030076604459) (lf 8855446078252865290324) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1812111379) (lf 1026915282369413164) (lf 87970996813846) (lf 1812111379)) (node (lf 16040468655) (lf 8486457122796149047324) (lf 16040468655) (lf 16040468655)) (node (lf 6107586579) (lf 8412616117599299239990) (lf 6107586579) (lf 6107586579)) (node (lf 16712130775) (lf 1103500665357533196) (lf 16712130775) (lf 16712130775))) (node (node (lf 972865490509791368) (lf 1080963975187660854) (lf 7969849213937586257956) (lf 972865490509791368)) (node (lf 9076653869361651925158) (lf 1116998268757737512) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 66526426865737) (lf 1035944469373550650) (lf 66526426865737) (lf 66526426865737)) (node (lf 3211543) (lf 1103475378334548006) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1597575) (lf 3375457) (lf 7453223270889304653832) (lf 1597575)) (node (lf 12953329821) (lf 1117009264881107028) (lf 130856380121176) (lf 12953329821)) (node (lf 125907571876035) (lf 1116987273641803820) (lf 125907571876035) (lf 125907571876035)) (node (lf 1013431976714764448) (lf 954873079279550536) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 81000834017446539126980612) (lf 85771235573788) (lf 7305658327697637818380) (lf 81000834017446539126980612)) (node (lf 1333091880732508196) (lf 85769020932124) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 119860392116362) (lf 1117009263874179124) (lf 119860392116362) (lf 119860392116362)) (node (lf 110620845065368920025317422) (lf 8855473100950141190230) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 46732801122309) (lf 109955995041803) (lf 130851950936086) (lf 46732801122309)) (node (lf 91882494649641645491191824) (lf 9150620974244193681436) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1531272257522515988) (lf 8486466144289054965814) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 1121531563521802424) (lf 1103503964429336596) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 981870491076804746) (lf 116557561364538) (lf 8191237165519779430438) (lf 981870491076804746)) (node (lf 483381) (lf 1026940568519524392) (lf 483381) (lf 483381)) (node (lf 14564368585) (lf 1117012562409111610) (lf 14564368585) (lf 14564368585)) (node (lf 3227943) (lf 1103492971191943216) (lf 3227943) (lf 3227943)))) (node (node (node (lf 2483200005) (lf 3391851) (lf 7453250292487068925960) (lf 2483200005)) (node (lf 11208532131) (lf 1117015861950873696) (lf 11208532131) (lf 11208532131)) (node (lf 8412670170696942895236) (lf 109955995090996) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1603336999258325028) (lf 1008916274808094792) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 647185) (lf 94567328481320) (lf 122055186694156) (lf 647185)) (node (lf 3020251173) (lf 954848888547131420) (lf 3020251173) (lf 3020251173)) (node (lf 13758931085) (lf 123152416636980) (lf 13758931085) (lf 13758931085)) (node (lf 16175177905) (lf 1117018059967381604) (lf 16175177905) (lf 16175177905))) (node (node (lf 10256777044239291965446) (lf 125353386082356) (lf 6493992592248802672672) (lf 10256777044239291965446)) (node (lf 3691421747) (lf 105557411659816) (lf 3691421747) (lf 3691421747)) (node (lf 48934106488855) (lf 900825483422728250) (lf 48934106488855) (lf 48934106488855)) (node (lf 3195139) (lf 1103469879971020826) (lf 3195139) (lf 3195139))) (node (node (lf 88521223348365) (lf 126450682773515) (lf 107763548586026) (lf 88521223348365)) (node (lf 12953575607) (lf 1008900880973856812) (lf 12953575607) (lf 12953575607)) (node (lf 122610245066955) (lf 7896107289032050409536) (lf 122610245066955) (lf 122610245066955)) (node (lf 3391797) (lf 1103503967650562116) (lf 3391797) (lf 3391797)))) (node (node (node (lf 188423) (lf 3473779) (lf 107761266884616) (lf 188423)) (node (lf 55528894341157) (lf 954848888546983964) (lf 55528894341157) (lf 55528894341157)) (node (lf 963880284776317062) (lf 1008911876090232884) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 13208400242012121219110) (lf 8043744298613848326220) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 3288473613) (lf 126453166161960) (lf 7969714097152671875092) (lf 3288473613)) (node (lf 1062944631225090188) (lf 8486367050803601473564) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 15101173905) (lf 954863182198292534) (lf 15101173905) (lf 15101173905)) (node (lf 1859795) (lf 1103492968507588616) (lf 1859795) (lf 1859795))) (node (node (lf 12416458903) (lf 100064618299446) (lf 7305658340891777351716) (lf 12416458903)) (node (lf 34638307581975) (lf 116553870164008) (lf 34638307581975) (lf 34638307581975)) (node (lf 122609976533143) (lf 1026930672914726970) (lf 122609976533143) (lf 122609976533143)) (node (lf 3178765) (lf 1103492970118201376) (lf 3178765) (lf 3178765))) (node (node (lf 4228112407) (lf 981890281211904064) (lf 972881985465417790) (lf 4228112407)) (node (lf 106115624206496) (lf 1026915279751823404) (lf 106115624206496) (lf 106115624206496)) (node (lf 14832804045) (lf 8043735284817523802176) (lf 14832804045) (lf 14832804045)) (node (lf 3260743) (lf 5903588682303826657288) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 286739) (lf 3490135) (lf 6051252706886319079432) (lf 286739)) (node (lf 10625612834976808796176) (lf 1026932871938015243) (lf 111063828348996) (lf 10625612834976808796176)) (node (lf 46734412128323) (lf 8265096202707324796972) (lf 46734412128323) (lf 46734412128323)) (node (lf 1843297) (lf 9150611986836148224064) (lf 1843297) (lf 1843297))) (node (node (lf 221195) (lf 85770966990876) (lf 7453178237092054122508) (lf 221195)) (node (lf 100617059360931) (lf 9150359765465805717532) (lf 100617059360931) (lf 100617059360931)) (node (lf 119310502109321) (lf 1026932871938015284) (lf 119310502109321) (lf 119310502109321)) (node (lf 1630361895557480490) (lf 9150666041026793046100) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 12013707411) (lf 100064618266676) (lf 8191102048734865047574) (lf 12013707411)) (node (lf 12819226791) (lf 8412679153700431380508) (lf 12819226791) (lf 12819226791)) (node (lf 14295916691) (lf 8043699250522946633782) (lf 14295916691) (lf 14295916691)) (node (lf 2023607) (lf 1103464382010146836) (lf 2023607) (lf 2023607))) (node (node (lf 972878685320413320) (lf 105557411708935) (lf 111061680865316) (lf 972878685320413320)) (node (lf 9076653868811560468630) (lf 1117002666804314152) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123709622509781) (lf 981902372551442490) (lf 123709622509781) (lf 123709622509781)) (node (lf 3326231) (lf 1103492970520854566) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1335443) (lf 3514795) (lf 6494001586253917896712) (lf 1335443)) (node (lf 123708011454621) (lf 1008923973604081750) (lf 123708011454621) (lf 123708011454621)) (node (lf 117111747322053) (lf 900819985864507444) (lf 117111747322053) (lf 117111747322053)) (node (lf 7181492323) (lf 8412679177889687191624) (lf 7181492323) (lf 7181492323))) (node (node (lf 112710479126669) (lf 963856091224653852) (lf 7969759128750899150860) (lf 112710479126669)) (node (lf 58827831877675) (lf 7379517370382741323804) (lf 58827831877675) (lf 58827831877675)) (node (lf 182524098199564) (lf 1035945568885194804) (lf 182524098199564) (lf 182524098199564)) (node (lf 132507192058031) (lf 8486511200076538052698) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10537312403) (lf 116557292929076) (lf 7231844337501482516506) (lf 10537312403)) (node (lf 132504104607919) (lf 819749693805658152) (lf 132504104607919) (lf 132504104607919)) (node (lf 117112149942421) (lf 8412697182392592056374) (lf 117112149942421) (lf 117112149942421)) (node (lf 16376496348) (lf 1103469879702585366) (lf 16376496348) (lf 16376496348))) (node (node (lf 18143888236557) (lf 117657073008698) (lf 108862791794726) (lf 18143888236557)) (node (lf 532525) (lf 1117018059967332392) (lf 532525) (lf 532525)) (node (lf 16711950553) (lf 1080987063388209210) (lf 16711950553) (lf 16711950553)) (node (lf 3408169) (lf 134703329247300) (lf 3408169) (lf 3408169)))) (node (node (node (lf 10000343173) (lf 3539307) (lf 7453277314084833198088) (lf 10000343173)) (node (lf 11476983971) (lf 1117018061242564708) (lf 11476983971) (lf 11476983971)) (node (lf 56629748359235) (lf 119852807700532) (lf 56629748359235) (lf 56629748359235)) (node (lf 125909316706469) (lf 1026930673317609544) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1187979) (lf 9328558120) (lf 6272586620770541846548) (lf 1187979)) (node (lf 11068262641749675245580) (lf 1026906483658801180) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 130305886822541) (lf 125351439925300) (lf 130305886822541) (lf 130305886822541)) (node (lf 974899) (lf 1103463281693196296) (lf 974899) (lf 974899))) (node (node (lf 14429642899) (lf 126450682724363) (lf 7969741125347505913888) (lf 14429642899)) (node (lf 3691405331) (lf 117653515960360) (lf 3691405331) (lf 3691405331)) (node (lf 103367511432038939215151174) (lf 981890277923356730) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3318163) (lf 134702523695130) (lf 3318163) (lf 3318163))) (node (node (lf 990879889489084564) (lf 136348502523962) (lf 891813893100847152) (lf 990879889489084564)) (node (lf 12819292319) (lf 1080958476085526572) (lf 12819292319) (lf 12819292319)) (node (lf 999920078253867210) (lf 8486403099391829803072) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3359031) (lf 1103503967784779846) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1237127) (lf 3408249) (lf 118756383326216) (lf 1237127)) (node (lf 94569074278532) (lf 1035913683047612444) (lf 94569074278532) (lf 94569074278532)) (node (lf 1035945575395639430) (lf 1080969471201902644) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 131407143526599) (lf 9150593979034708475980) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 9731940489) (lf 136348770959400) (lf 8781397857995132813332) (lf 9731940489)) (node (lf 3288719399) (lf 7822320292945868685340) (lf 3288719399) (lf 3288719399)) (node (lf 16174882961) (lf 1026920777309962294) (lf 16174882961) (lf 16174882961)) (node (lf 2040053) (lf 1103512759717183496) (lf 2040053) (lf 2040053))) (node (node (lf 14564139159) (lf 918834388870463542) (lf 7969759141945038684196) (lf 14564139159)) (node (lf 11437512780695877238806) (lf 125351036928040) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 9076770979996205891734) (lf 1117002666804314170) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3293453) (lf 1103512761327796256) (lf 3293453) (lf 3293453))) (node (node (lf 10805829783) (lf 1080969473014235200) (lf 999906881764573252) (lf 10805829783)) (node (lf 5033730115) (lf 1116987273641410604) (lf 5033730115) (lf 5033730115)) (node (lf 1826911) (lf 9150539929242110165056) (lf 1826911) (lf 1826911)) (node (lf 3457353) (lf 7305541231908302716936) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 1106053) (lf 3342681) (lf 7305631303900850290696) (lf 1106053)) (node (lf 10625756967207516209168) (lf 963886877550231636) (lf 122058944790596) (lf 10625756967207516209168)) (node (lf 55530505183301) (lf 8412679162496524402732) (lf 55530505183301) (lf 55530505183301)) (node (lf 193520556769312) (lf 8043699260418551283784) (lf 193520556769312) (lf 193520556769312))) (node (node (lf 1269899) (lf 774704907143184412) (lf 6272613637970259607564) (lf 1269899)) (node (lf 1035923583015338118) (lf 900805692213329948) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 50033081294923) (lf 1117004865827602484) (lf 50033081294923) (lf 50033081294923)) (node (lf 15906676941) (lf 9150566962934502342742) (lf 15906676941) (lf 15906676941))) (node (node (lf 14161207443) (lf 9060171828) (lf 891813891356016662) (lf 14161207443)) (node (lf 1450033) (lf 8486484144393913319452) (lf 1450033) (lf 1450033)) (node (lf 14698569923) (lf 8043735279319965663286) (lf 14698569923) (lf 14698569923)) (node (lf 2039929) (lf 1103473178103300116) (lf 2039929) (lf 2039929))) (node (node (lf 85231410240267290920763402) (lf 109955995090951) (lf 7305703377987562766374) (lf 85231410240267290920763402)) (node (lf 16711688377) (lf 963886874261880872) (lf 16711688377) (lf 16711688377)) (node (lf 123709622509769) (lf 117654858416186) (lf 123709622509769) (lf 123709622509769)) (node (lf 3293467) (lf 1103478677137915946) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1089541) (lf 3457381) (lf 7305658325498614562824) (lf 1089541)) (node (lf 123708011454609) (lf 1080981567373705302) (lf 123708011454609) (lf 123708011454609)) (node (lf 125907571875973) (lf 981884780365135924) (lf 125907571875973) (lf 125907571875973)) (node (lf 15369789603) (lf 9150548940839411433544) (lf 15369789603) (lf 15369789603))) (node (node (lf 112711552835717) (lf 1035913685262712860) (lf 7969786150348663422988) (lf 112711552835717)) (node (lf 783720904639398026) (lf 8043600157037493141532) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14832738507) (lf 1008926169741606964) (lf 14832738507) (lf 14832738507)) (node (lf 1974385) (lf 9150621008329054142554) (lf 1974385) (lf 1974385))) (node (node (lf 14295408773) (lf 117653515960331) (lf 855785094605422618) (lf 14295408773)) (node (lf 132504104607889) (lf 963864884028997672) (lf 132504104607889) (lf 132504104607889)) (node (lf 9003002018649834406084) (lf 1008906379203444790) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16040845503) (lf 134702523662358) (lf 16040845503) (lf 16040845503))) (node (node (lf 18143888187405) (lf 119856096297018) (lf 8781623047872106397734) (lf 18143888187405)) (node (lf 368669) (lf 819749693805723692) (lf 368669) (lf 368669)) (node (lf 52232909840411) (lf 1080989262411497530) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244331) (lf 134705074077790) (lf 3244331) (lf 3244331)))) (node (node (node (lf 11074117765) (lf 3408241) (lf 891813890416492552) (lf 11074117765)) (node (lf 15235113123) (lf 136348770959466) (lf 15235113123) (lf 15235113123)) (node (lf 56630687883331) (lf 7114014772) (lf 56630687883331) (lf 56630687883331)) (node (lf 1099004218327990436) (lf 8855473093253559795784) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 1302667) (lf 109960223064104) (lf 7453178241490100633620) (lf 1302667)) (node (lf 130303739125925) (lf 1116978477548388380) (lf 130303739125925) (lf 130303739125925)) (node (lf 7449731147) (lf 1080990361923141684) (lf 7449731147) (lf 7449731147)) (node (lf 1666396739890462770) (lf 1103472077786349576) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 100615985488019) (lf 7113965579) (lf 96767761055776) (lf 100615985488019)) (node (lf 3557187621) (lf 7113965608) (lf 3557187621) (lf 3557187621)) (node (lf 119311441748119) (lf 105560230330426) (lf 119311441748119) (lf 119311441748119)) (node (lf 3514795) (lf 1103472079396962336) (lf 3514795) (lf 3514795))) (node (node (lf 1302559) (lf 900825487650652224) (lf 7305793455477668479024) (lf 1302559)) (node (lf 4362477601) (lf 9150404810258172526636) (lf 4362477601) (lf 4362477601)) (node (lf 999919527894007962) (lf 7822338327135587500096) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3162431) (lf 16443326538) (lf 3162431) (lf 3162431)))) (node (node (node (lf 40134925950981) (lf 3506553) (lf 6124985642184786214924) (lf 40134925950981)) (node (lf 1026915284114751620) (lf 774704901707366428) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 48933166964745) (lf 963880277192015924) (lf 48933166964745) (lf 48933166964745)) (node (lf 131407143297191) (lf 8043744303011894837332) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 10805715081) (lf 819749699241558060) (lf 7305793440084505690132) (lf 10805715081)) (node (lf 4228243499) (lf 8486403079600620503068) (lf 4228243499) (lf 4228243499)) (node (lf 131955087179920) (lf 1116992771199549494) (lf 131955087179920) (lf 131955087179920)) (node (lf 8121147495) (lf 1103469879031496716) (lf 8121147495) (lf 8121147495))) (node (node (lf 12416360585) (lf 981884783385329718) (lf 7305703376888051138596) (lf 12416360585)) (node (lf 105015777091751) (lf 136347495383080) (lf 105015777091751) (lf 105015777091751)) (node (lf 53332287348821) (lf 1026932871938015290) (lf 53332287348821) (lf 53332287348821)) (node (lf 3260687) (lf 134702523777060) (lf 3260687) (lf 3260687))) (node (node (lf 12819095707) (lf 954873081225707592) (lf 13289062470) (lf 12819095707)) (node (lf 13624713411) (lf 8265006130714777223212) (lf 13624713411) (lf 13624713411)) (node (lf 105784551419033653416149022) (lf 963875880487796800) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3293515) (lf 76974940848136) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 1597573) (lf 3473755) (lf 6125057697579801018376) (lf 1597573)) (node (lf 12953329823) (lf 1008922873824018516) (lf 118760544075846) (lf 12953329823)) (node (lf 55530505150469) (lf 9150566939844758159404) (lf 55530505150469) (lf 55530505150469)) (node (lf 15101321377) (lf 8043735289215570313288) (lf 15101321377) (lf 15101321377))) (node (node (lf 42334217707533) (lf 85771235524636) (lf 7969714092754625363980) (lf 42334217707533)) (node (lf 26940786663461) (lf 981870486713958428) (lf 26940786663461) (lf 26940786663461)) (node (lf 120410282221763) (lf 1026937269984591924) (lf 120410282221763) (lf 120410282221763)) (node (lf 1957999) (lf 8486529212276024311894) (lf 1957999) (lf 1957999))) (node (node (lf 1220629) (lf 105562176487476) (lf 107762206408726) (lf 1220629)) (node (lf 62126769446953) (lf 1008892085552283676) (lf 62126769446953) (lf 62126769446953)) (node (lf 48933972369477) (lf 9150539923744552026166) (lf 48933972369477) (lf 48933972369477)) (node (lf 25233924184) (lf 1103486372243030036) (lf 25233924184) (lf 25233924184))) (node (node (lf 120407060603027) (lf 112159246352442) (lf 972878685722574886) (lf 120407060603027)) (node (lf 3959775259) (lf 1117009263874179112) (lf 3959775259) (lf 3959775259)) (node (lf 16711885015) (lf 1026940568519524410) (lf 16711885015) (lf 16711885015)) (node (lf 3277089) (lf 16443064362) (lf 3277089) (lf 3277089)))) (node (node (node (lf 4630585349) (lf 3408231) (lf 91268592222216) (lf 4630585349)) (node (lf 2885984291) (lf 1008926172627337306) (lf 2885984291) (lf 2885984291)) (node (lf 125908377182341) (lf 100062672109620) (lf 125908377182341) (lf 125908377182341)) (node (lf 1876069) (lf 8855419050058031251528) (lf 1876069) (lf 1876069))) (node (node (lf 7527046280383705464964) (lf 1116978478555529244) (lf 107761535320076) (lf 7527046280383705464964)) (node (lf 95668988559498) (lf 8855256896282189807644) (lf 95668988559498) (lf 95668988559498)) (node (lf 130305886871749) (lf 1080983764853276724) (lf 130305886871749) (lf 130305886871749)) (node (lf 24696987696) (lf 1080987063388291168) (lf 24696987696) (lf 24696987696))) (node (node (lf 47832447049751) (lf 119856096297012) (lf 107762474844186) (lf 47832447049751)) (node (lf 8855301943827497320592) (lf 94565113888808) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 9003002018649834291348) (lf 9150620988537844842550) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 15973728446) (lf 1103500666028621846) (lf 15973728446) (lf 15973728446))) (node (node (lf 88521223397525) (lf 123154631229498) (lf 96768432144426) (lf 88521223397525)) (node (lf 11732417495893935505438) (lf 918828887084269612) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1558295504352788506) (lf 136347495776314) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3178801) (lf 1103500668712976446) (lf 3178801) (lf 3178801)))) (node (node (node (lf 13221798021) (lf 3506545) (lf 7969849198544423469064) (lf 13221798021)) (node (lf 29140078370853) (lf 85765799608348) (lf 29140078370853) (lf 29140078370853)) (node (lf 98531217821735768226848774) (lf 918839882200645684) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 61029808365639) (lf 9150666034429723279432) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 1433759) (lf 119855827861544) (lf 6272613642368306118676) (lf 1433759)) (node (lf 130303739076749) (lf 7896071240443822080028) (lf 130303739076749) (lf 130303739076749)) (node (lf 15101173961) (lf 1117024657037197364) (lf 15101173961) (lf 15101173961)) (node (lf 2007219) (lf 134702523547656) (lf 2007219) (lf 2007219))) (node (node (lf 10134659209) (lf 131950724382772) (lf 108862389141536) (lf 10134659209)) (node (lf 1387137825643986964) (lf 963870381587218472) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 119311441649815) (lf 954873077803057210) (lf 119311441649815) (lf 119311441649815)) (node (lf 3227913) (lf 134702523744288) (lf 3227913) (lf 3227913))) (node (node (lf 6375612447) (lf 918839882200645643) (lf 7969885249331675054128) (lf 6375612447)) (node (lf 106115288670369) (lf 954857684640153644) (lf 106115288670369) (lf 106115288670369)) (node (lf 14832853149) (lf 8412634137495366893632) (lf 14832853149) (lf 14832853149)) (node (lf 3547567) (lf 16443490398) (lf 3547567) (lf 3547567)))) (node (node (node (lf 79791760605864921497911300) (lf 3416479) (lf 7969660049559096819724) (lf 79791760605864921497911300)) (node (lf 30239321546787) (lf 7822194192156302082076) (lf 30239321546787) (lf 30239321546787)) (node (lf 1477229061188648968) (lf 1035937872303685684) (lf 1477229061188648968) (lf 1477229061188648968)) (node (lf 1071983720075411622) (lf 8855401042256591503444) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1319057) (lf 918828887084204043) (lf 108861583835156) (lf 1319057)) (node (lf 7449600047) (lf 9150503880653881835548) (lf 7449600047) (lf 7449600047)) (node (lf 5839167571) (lf 7822320307239519846454) (lf 5839167571) (lf 5839167571)) (node (lf 7986798647) (lf 1103478675124649996) (lf 7986798647) (lf 7986798647))) (node (node (lf 14563942537) (lf 1026920779659116598) (lf 891813892295540772) (lf 14563942537)) (node (lf 135802102669463) (lf 963875879145439272) (lf 135802102669463) (lf 135802102669463)) (node (lf 66526963769431) (lf 1117004865827602490) (lf 66526963769431) (lf 66526963769431)) (node (lf 3195157) (lf 1103500666968145956) (lf 3195157) (lf 3195157))) (node (node (lf 14966841503) (lf 981894679258415176) (lf 14899675230) (lf 14966841503)) (node (lf 14161600707) (lf 7822320301741961707564) (lf 14161600707) (lf 14161600707)) (node (lf 123710025195679) (lf 8412697187890150195264) (lf 123710025195679) (lf 123710025195679)) (node (lf 3490125) (lf 7305577260705321746440) (lf 3490125) (lf 3490125)))))) (node (node (node (node (node (lf 286725) (lf 3490133) (lf 5903651732698609958920) (lf 286725)) (node (lf 53328528777233) (lf 1117002667811340360) (lf 108864402407486) (lf 53328528777233)) (node (lf 1613893) (lf 8855355984270085161004) (lf 1613893) (lf 1613893)) (node (lf 14967070879) (lf 8486511185782886891584) (lf 14967070879) (lf 14967070879))) (node (node (lf 900799099506311300) (lf 116557292929035) (lf 6272586616372495335436) (lf 900799099506311300)) (node (lf 88859811084653856798556166) (lf 8486276978811053899804) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13490512009) (lf 963882476215304244) (lf 13490512009) (lf 13490512009)) (node (lf 1630363545429098570) (lf 9150593983432754987092) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1812127763) (lf 94565113888779) (lf 90170020102166) (lf 1812127763)) (node (lf 11745452199) (lf 954848890023739420) (lf 11745452199) (lf 11745452199)) (node (lf 14430150867) (lf 900819988146356278) (lf 14430150867) (lf 14430150867)) (node (lf 16712130743) (lf 1103503963892465676) (lf 16712130743) (lf 16712130743))) (node (node (lf 972878685320429716) (lf 1080963975456096310) (lf 104464611000356) (lf 972878685320429716)) (node (lf 9076653869361651925142) (lf 918844280247222312) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 66526963769417) (lf 116555346772026) (lf 66526963769417) (lf 66526963769417)) (node (lf 3227927) (lf 134702523793446) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1204363) (lf 3408225) (lf 7969732104954111623176) (lf 1204363)) (node (lf 15100813469) (lf 1117009265149542484) (lf 15100813469) (lf 15100813469)) (node (lf 117111747289283) (lf 9150666019036560490540) (lf 117111747289283) (lf 117111747289283)) (node (lf 1859683) (lf 9150539933640156676168) (lf 1859683) (lf 1859683))) (node (node (lf 81000834017453136196747268) (lf 864776894657298439) (lf 7969741114352389636108) (lf 81000834017453136196747268)) (node (lf 1333088032240467976) (lf 1080949679992504348) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 1679437) (lf 981902372551442484) (lf 1679437) (lf 1679437)) (node (lf 13503521126143666798638) (lf 9150621006130030886998) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 10182836931262867980292) (lf 109960491499572) (lf 6051252716781923729434) (lf 10182836931262867980292)) (node (lf 91882494649641645491159056) (lf 1116978477548781596) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 1531270608053633044) (lf 8855401025763917086774) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2007277) (lf 16442884116) (lf 2007277) (lf 2007277))) (node (node (lf 981871590588432522) (lf 117653516009479) (lf 107763280150566) (lf 981871590588432522)) (node (lf 483373) (lf 1117012562409111592) (lf 483373) (lf 483373)) (node (lf 16711885013) (lf 1026943867054456890) (lf 16711885013) (lf 16711885013)) (node (lf 3260711) (lf 1103500667773452336) (lf 3260711) (lf 3260711)))) (node (node (node (lf 4630683653) (lf 3441003) (lf 828759097586614280) (lf 4630683653)) (node (lf 11476967587) (lf 1117015860944044043) (lf 11476967587) (lf 11476967587)) (node (lf 8412670172895966150788) (lf 112155286782004) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 195719848296484) (lf 8855446071655795523656) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 385055) (lf 3489988615) (lf 130851279847436) (lf 385055)) (node (lf 24741897609229) (lf 963856087936090140) (lf 24741897609229) (lf 24741897609229)) (node (lf 14832738445) (lf 1080987063388209204) (lf 14832738445) (lf 14832738445)) (node (lf 132507124990128) (lf 9150666049822886068324) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 84023517546408279781031942) (lf 125351036878859) (lf 90170691190816) (lf 84023517546408279781031942)) (node (lf 3959857203) (lf 109955995041832) (lf 3959857203) (lf 3959857203)) (node (lf 52232641470535) (lf 918839882200645690) (lf 52232641470535) (lf 52232641470535)) (node (lf 3227907) (lf 1103472078994309146) (lf 3227907) (lf 3227907))) (node (node (lf 121506840682637) (lf 7114014731) (lf 7969903260431649685546) (lf 121506840682637)) (node (lf 12953575599) (lf 1026915279751774252) (lf 12953575599) (lf 12953575599)) (node (lf 122610245066907) (lf 8043681241621995257920) (lf 122610245066907) (lf 122610245066907)) (node (lf 3473717) (lf 16443277380) (lf 3473717) (lf 3473717)))) (node (node (node (lf 319495) (lf 3506547) (lf 108860778528776) (lf 319495)) (node (lf 88253503491431971867082756) (lf 963856087935942684) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1035937878814244998) (lf 1026926274868150324) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 13208400238163494748198) (lf 8265105227498765598796) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 2214731785) (lf 9329000488) (lf 90169885884436) (lf 2214731785)) (node (lf 1062946280693858444) (lf 864776897476165660) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 16174915729) (lf 963870381587251254) (lf 16174915729) (lf 16174915729)) (node (lf 1859763) (lf 1103500665089097736) (lf 1859763) (lf 1859763))) (node (node (lf 14563942551) (lf 100059450884107) (lf 7969741127546529169444) (lf 14563942551)) (node (lf 11437260579116744491030) (lf 117653516009512) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 9076798002144061571270) (lf 1035937872303685690) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3195149) (lf 1103500666699710496) (lf 3195149) (lf 3195149))) (node (node (lf 6375596055) (lf 1008911878976176192) (lf 12752191550) (lf 6375596055)) (node (lf 106115221553312) (lf 1035922479140782124) (lf 106115221553312) (lf 106115221553312)) (node (lf 14832803997) (lf 8265096213702441074752) (lf 14832803997) (lf 14832803997)) (node (lf 3293511) (lf 6124949611188743929864) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 548883) (lf 3178841) (lf 6125039683181291503624) (lf 548883)) (node (lf 10625756950164884652048) (lf 112157300195339) (lf 8191327254005001420868) (lf 10625756950164884652048)) (node (lf 55530505150531) (lf 8855392013067104190508) (lf 55530505150531) (lf 55530505150531)) (node (lf 53332690018337) (lf 1080969471202246720) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 352267) (lf 85764591550475) (lf 7969687071156861091852) (lf 352267)) (node (lf 127005875298467) (lf 819740897712701468) (lf 127005875298467) (lf 127005875298467)) (node (lf 14564270217) (lf 1035940071326974004) (lf 14564270217) (lf 14564270217)) (node (lf 16175177957) (lf 8265123247394833252438) (lf 16175177957) (lf 16175177957))) (node (node (lf 14161191059) (lf 100059182432267) (lf 91269531746326) (lf 14161191059)) (node (lf 16040452263) (lf 9150548916650155622428) (lf 16040452263) (lf 16040452263)) (node (lf 14698602707) (lf 918834386655871030) (lf 14698602707) (lf 14698602707)) (node (lf 16577781975) (lf 1103466581033435156) (lf 16577781975) (lf 16577781975))) (node (node (lf 1269787) (lf 105562176487482) (lf 118758262374436) (lf 1269787)) (node (lf 12953526455) (lf 954875276826345512) (lf 12953526455) (lf 12953526455)) (node (lf 119311441764553) (lf 1008923970718318650) (lf 119311441764553) (lf 119311441764553)) (node (lf 3162395) (lf 1103500667102363686) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1597587) (lf 3375461) (lf 828753600028393480) (lf 1597587)) (node (lf 12953329809) (lf 1026938371845161046) (lf 12953329809) (lf 12953329809)) (node (lf 125907840344261) (lf 918834384642424884) (lf 125907840344261) (lf 125907840344261)) (node (lf 6913024035) (lf 8486466154184659615816) (lf 6913024035) (lf 6913024035))) (node (node (lf 112711552868493) (lf 1008892087498440732) (lf 93467883945996) (lf 112711552868493)) (node (lf 90067113590792198824411146) (lf 7527091322972686172188) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1495237412451287052) (lf 117654858416180) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 16175194287) (lf 1008926170412744794) (lf 16175194287) (lf 16175194287))) (node (node (lf 14295408787) (lf 116553870114827) (lf 7305631313796454940698) (lf 14295408787)) (node (lf 106114751766673) (lf 94561892663336) (lf 106114751766673) (lf 106114751766673)) (node (lf 121510599237829) (lf 8486484158687564480566) (lf 121510599237829) (lf 121510599237829)) (node (lf 16577847519) (lf 1103472078725873686) (lf 16577847519) (lf 16577847519))) (node (node (lf 2214830107) (lf 119852807700487) (lf 111061815083046) (lf 2214830107)) (node (lf 532509) (lf 1117019159478976552) (lf 532509) (lf 532509)) (node (lf 16711885001) (lf 1117015860944044090) (lf 16711885001) (lf 16711885001)) (node (lf 3457321) (lf 134703463465030) (lf 3457321) (lf 3457321)))) (node (node (node (lf 11074084997) (lf 3162479) (lf 7969786148149640167432) (lf 11074084997)) (node (lf 12013854883) (lf 126453166194790) (lf 12013854883) (lf 12013854883)) (node (lf 47834058006599) (lf 123151745237044) (lf 47834058006599) (lf 47834058006599)) (node (lf 130307497435301) (lf 8855464086054305038408) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 1187975) (lf 9060171816) (lf 6493947549655459119124) (lf 1187975)) (node (lf 97318390292645) (lf 1035913683047759900) (lf 97318390292645) (lf 97318390292645)) (node (lf 8707854107422429315212) (lf 1080989262411497524) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 811091) (lf 1103464381204840456) (lf 811091) (lf 811091))) (node (node (lf 12282224791) (lf 126453166161972) (lf 8191102054232423186464) (lf 12282224791)) (node (lf 12282388643) (lf 119852807651368) (lf 12282388643) (lf 12282388643)) (node (lf 103367511432038939215151126) (lf 1008911876090232890) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3326211) (lf 1103490770692259866) (lf 3326211) (lf 3326211))) (node (node (lf 990879889489084556) (lf 136347495383051) (lf 972878686393663536) (lf 990879889489084556)) (node (lf 864796144030826654) (lf 1116987273641361452) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 999920078253867162) (lf 900825485704495168) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3424567) (lf 16443293766) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1368199) (lf 3424633) (lf 122054918258696) (lf 1368199)) (node (lf 125355869642914) (lf 1116978477548240924) (lf 125355869642914) (lf 125355869642914)) (node (lf 1646665) (lf 1116998268757737524) (lf 1646665) (lf 1646665)) (node (lf 131407143526567) (lf 9150611993433217990732) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 10805715085) (lf 94567060111404) (lf 96766955749396) (lf 10805715085)) (node (lf 4228259887) (lf 7896107269240841109532) (lf 4228259887) (lf 4228259887)) (node (lf 16175079569) (lf 1035927976698921014) (lf 16175079569) (lf 16175079569)) (node (lf 2007269) (lf 1103463281961631756) (lf 2007269) (lf 2007269))) (node (node (lf 10805747849) (lf 954863185621057590) (lf 93469494558756) (lf 10805747849)) (node (lf 11437512784544503480342) (lf 126450682773544) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 9076798002144061472918) (lf 954875276826345530) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3162383) (lf 1103473179177041956) (lf 3162383) (lf 3162383))) (node (node (lf 12819112095) (lf 1116998270033264704) (lf 13154844740) (lf 12819112095)) (node (lf 5033746499) (lf 7379562415175108132908) (lf 5033746499) (lf 5033746499)) (node (lf 53332690034775) (lf 8043744292016778559552) (lf 53332690034775) (lf 53332690034775)) (node (lf 3490121) (lf 7453115184498247565320) (lf 3490121) (lf 3490121))))) (node (node (node (node (lf 1138821) (lf 3359067) (lf 7453205256490795139080) (lf 1138821)) (node (lf 10805829789) (lf 963886874261880843) (lf 130855037943876) (lf 10805829789)) (node (lf 55531042054213) (lf 9150548925446248644652) (lf 55531042054213) (lf 55531042054213)) (node (lf 15101321437) (lf 918844282260521032) (lf 15101321437) (lf 15101321437))) (node (node (lf 1400971) (lf 85765396856839) (lf 7231844329804901122060) (lf 1400971)) (node (lf 1035927981061849222) (lf 918820090991247388) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 58829979623499) (lf 963886874261880884) (lf 58829979623499) (lf 58829979623499)) (node (lf 15906676909) (lf 8412724221582542372950) (lf 15906676909) (lf 15906676909))) (node (node (lf 12013756563) (lf 3892740107) (lf 972878684648833046) (lf 12013756563)) (node (lf 35737416605737) (lf 981870487788011548) (lf 35737416605737) (lf 35737416605737)) (node (lf 14698569875) (lf 8265096208204882935862) (lf 14698569875) (lf 14698569875)) (node (lf 206716307161176) (lf 1103475377126588436) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 85232590831888008332066826) (lf 109960223064122) (lf 7969786164642314584102) (lf 85232590831888008332066826)) (node (lf 136352328261814) (lf 1008922871206674472) (lf 136352328261814) (lf 136352328261814)) (node (lf 15101272279) (lf 1080981565829988410) (lf 15101272279) (lf 15101272279)) (node (lf 3178785) (lf 134702523826218) (lf 3178785) (lf 3178785)))) (node (node (node (lf 872488965) (lf 3506533) (lf 7453232278088559411208) (lf 872488965)) (node (lf 8265006124671624773776) (lf 1080981567642140758) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 125908377247941) (lf 1008906378532012084) (lf 125908377247941) (lf 125908377247941)) (node (lf 15504007363) (lf 8265123239698251857992) (lf 15504007363) (lf 15504007363))) (node (node (lf 112711552966797) (lf 85769020735499) (lf 96766418878476) (lf 112711552966797)) (node (lf 783720904639398026) (lf 8264961085922410414108) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 15906480331) (lf 1026940568519524404) (lf 15906480331) (lf 15906480331)) (node (lf 24696987758) (lf 9150612004428334268512) (lf 24696987758) (lf 24696987758))) (node (node (lf 954848892909928580) (lf 119852807651335) (lf 972878684917268506) (lf 954848892909928580)) (node (lf 864788446912544912) (lf 1008900880973791272) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 9003002018649834406036) (lf 9150593966940080570422) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16510730462) (lf 1103486372377247766) (lf 16510730462) (lf 16510730462))) (node (node (lf 2214830101) (lf 123151745236999) (lf 122056931524646) (lf 2214830101)) (node (lf 1564735) (lf 94561892728876) (lf 1564735) (lf 1564735)) (node (lf 1558297154224275530) (lf 1117018059967332410) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3309867) (lf 2007224) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13221601413) (lf 3441009) (lf 972878683709308936) (lf 13221601413)) (node (lf 8338730055520019054755) (lf 774704900767809564) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 98530627489893313900199942) (lf 131948912001076) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9003074083391570215076) (lf 9150620998433449492552) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1433739) (lf 112155286634507) (lf 7969687075554907602964) (lf 1433739)) (node (lf 97318390243469) (lf 7379562406379015110684) (lf 97318390243469) (lf 97318390243469)) (node (lf 6375989319) (lf 1117019159478976564) (lf 6375989319) (lf 6375989319)) (node (lf 2023669) (lf 1103473177297993736) (lf 2023669) (lf 2023669))) (node (node (lf 118209782145171) (lf 9329000500) (lf 12349341728) (lf 118209782145171)) (node (lf 3557187605) (lf 131948911951912) (lf 3557187605) (lf 3557187605)) (node (lf 122610110881991) (lf 1080969471201902650) (lf 122610110881991) (lf 122610110881991)) (node (lf 3547567) (lf 1103473178908606496) (lf 3547567) (lf 3547567))) (node (node (lf 2214846491) (lf 900825483422728203) (lf 7453367408067613327408) (lf 2214846491)) (node (lf 106115691389105) (lf 864785690750566444) (lf 106115691389105) (lf 106115691389105)) (node (lf 15101305051) (lf 7896125303430559924288) (lf 15101305051) (lf 15101305051)) (node (lf 3277119) (lf 1103512764146368586) (lf 3277119) (lf 3277119)))) (node (node (node (lf 40134926016521) (lf 3539321) (lf 6272559594774731063308) (lf 40134926016521)) (node (lf 125355869642884) (lf 7084324429206577840156) (lf 125355869642884) (lf 125355869642884)) (node (lf 48933166948361) (lf 981894675969933364) (lf 48933166948361) (lf 48933166948361)) (node (lf 135805189808295) (lf 8265105231896812109908) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 11879456905) (lf 94561892663307) (lf 7969876226739257507860) (lf 11879456905)) (node (lf 7449468971) (lf 8855337961075482624028) (lf 7449468971) (lf 7449468971)) (node (lf 131956429389968) (lf 8043645207327418089526) (lf 131956429389968) (lf 131956429389968)) (node (lf 8121147479) (lf 1103472078054785036) (lf 8121147479) (lf 8121147479))) (node (node (lf 14563844233) (lf 981884783653765174) (lf 7969786163542802956324) (lf 14563844233)) (node (lf 105015777091735) (lf 900825483422728232) (lf 105015777091735) (lf 105015777091735)) (node (lf 48934106603593) (lf 1035940071326974010) (lf 48934106603593) (lf 48934106603593)) (node (lf 3293455) (lf 1103486373316771876) (lf 3293455) (lf 3293455))) (node (node (lf 14966579355) (lf 954873077803057163) (lf 972888582535184458) (lf 14966579355)) (node (lf 14161584323) (lf 8412580083304722071596) (lf 14161584323) (lf 14161584323)) (node (lf 12913153249393488019486) (lf 8855401031261475225664) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3375437) (lf 5682263782215928414216) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 1138823) (lf 3490139) (lf 6272631650169745866760) (lf 1138823)) (node (lf 15100813471) (lf 1008922874092453972) (lf 122059079008326) (lf 15100813471)) (node (lf 97926090784102505085681668) (lf 8412724198492798189612) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15101305049) (lf 8265096218100487585864) (lf 15101305049) (lf 15101305049))) (node (node (lf 42334217805837) (lf 819740903148535836) (lf 7969732107153134878732) (lf 42334217805837)) (node (lf 22542605918217) (lf 1008892084880834588) (lf 22542605918217) (lf 22542605918217)) (node (lf 981896882577490058) (lf 1035944469373550644) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 62129856929895) (lf 1026938369899003990) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 46731190509587) (lf 105557411659787) (lf 7969885235038023893014) (lf 46731190509587)) (node (lf 62125695639569) (lf 9150593952646429409308) (lf 62125695639569) (lf 62125695639569)) (node (lf 46734814781461) (lf 8043744286519220420662) (lf 46734814781461) (lf 46734814781461)) (node (lf 136905708437720) (lf 1103489670777962516) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 711654513434574986) (lf 112159514787898) (lf 999900283486847014) (lf 711654513434574986)) (node (lf 34638576050203) (lf 1008923970718318632) (lf 34638576050203) (lf 34638576050203)) (node (lf 123709622493385) (lf 1035947767908483130) (lf 123709622493385) (lf 123709622493385)) (node (lf 3195173) (lf 134702523875376) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1409392645) (lf 3424615) (lf 8781397851398063046664) (lf 1409392645)) (node (lf 2886000675) (lf 1035947770123173978) (lf 2886000675) (lf 2886000675)) (node (lf 8412670172896167502018) (lf 1080963973643681844) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 55531981545509) (lf 9150566955237920948296) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 7527046286980976582794) (lf 1116978478823964700) (lf 7969885229540465754124) (lf 7527046286980976582794)) (node (lf 1417261) (lf 9150404801462079504412) (lf 1417261) (lf 1417261)) (node (lf 112713566560397) (lf 1117012562409111604) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175194349) (lf 1117015860944126048) (lf 16175194349) (lf 16175194349))) (node (node (lf 10256632915856606773254) (lf 123154362794036) (lf 7969903251635556663322) (lf 10256632915856606773254)) (node (lf 1080969475564880016) (lf 1116987273641295912) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 1761367) (lf 1080963973644107830) (lf 1761367) (lf 1761367)) (node (lf 135255903944894) (lf 1103503964563554326) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 88521223397517) (lf 125351036928011) (lf 855785095679164458) (lf 88521223397517)) (node (lf 11732417495893667069982) (lf 954857684640104492) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 12765570287405265141786) (lf 1117024657037197370) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3211569) (lf 16443228222) (lf 3211569) (lf 3211569)))) (node (node (node (lf 7231862348606289805445) (lf 3359091) (lf 104462731952136) (lf 7231862348606289805445)) (node (lf 55528357437477) (lf 864776894657396764) (lf 55528357437477) (lf 55528357437477)) (node (lf 118210990497987) (lf 954868679756480564) (lf 118210990497987) (lf 118210990497987)) (node (lf 56631493189671) (lf 7896161338824648720460) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 783713206245867654) (lf 123154362794024) (lf 7231844334202947633172) (lf 783713206245867654)) (node (lf 792728653582860428) (lf 8043645193033766928412) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 16174915785) (lf 864791188308705334) (lf 16174915785) (lf 16174915785)) (node (lf 2023651) (lf 1103486371437723656) (lf 2023651) (lf 2023651))) (node (node (lf 12416376981) (lf 136348502523956) (lf 118757993938976) (lf 12416376981)) (node (lf 1499191) (lf 105557411708968) (lf 1499191) (lf 1499191)) (node (lf 135804250415255) (lf 963880277192015930) (lf 135804250415255) (lf 135804250415255)) (node (lf 3260681) (lf 1103486373048336416) (lf 3260681) (lf 3260681))) (node (node (lf 2080595991) (lf 954868683447631936) (lf 108863462883376) (lf 2080595991)) (node (lf 869299194036617376) (lf 963864884029112364) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 15101305045) (lf 8855355995265201438784) (lf 15101305045) (lf 15101305045)) (node (lf 3195205) (lf 16443621486) (lf 3195205) (lf 3195205)))) (node (node (node (lf 9740205152082650513412) (lf 3383707) (lf 81373255860236) (lf 9740205152082650513412)) (node (lf 30239724216359) (lf 7895981168451274506268) (lf 30239724216359) (lf 30239724216359)) (node (lf 13490512069) (lf 109958276907060) (lf 13490512069) (lf 13490512069)) (node (lf 1108012517094375590) (lf 9150548947436481200212) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1450129) (lf 954857688331354156) (lf 118757188632596) (lf 1450129)) (node (lf 11879702699) (lf 7896161312436369653788) (lf 11879702699) (lf 11879702699)) (node (lf 6107603027) (lf 7896107283534492270646) (lf 6107603027) (lf 6107603027)) (node (lf 7986667575) (lf 134702523580428) (lf 7986667575) (lf 7986667575))) (node (node (lf 14564139169) (lf 1026920779927552054) (lf 909828290805055524) (lf 14564139169)) (node (lf 105015642841255) (lf 981890277923356712) (lf 105015642841255) (lf 105015642841255)) (node (lf 66526426882121) (lf 963886874261880890) (lf 66526426882121) (lf 66526426882121)) (node (lf 3227925) (lf 1103503965503078436) (lf 3227925) (lf 3227925))) (node (node (lf 8191210140627843104918) (lf 1008916276754251848) (lf 15973417070) (lf 8191210140627843104918)) (node (lf 15235342531) (lf 7896107278036934131756) (lf 15235342531) (lf 15235342531)) (node (lf 15101321431) (lf 8486484164185122619456) (lf 15101321431) (lf 15101321431)) (node (lf 3375445) (lf 7969660047360073564168) (lf 3375445) (lf 3375445)))))) (node (node (node (node (node (lf 548869) (lf 3359063) (lf 7969687068957837836296) (lf 548869)) (node (lf 53330676293661) (lf 954875280248963148) (lf 118760007204926) (lf 53330676293661)) (node (lf 46734143692867) (lf 9150503889449974857772) (lf 46734143692867) (lf 46734143692867)) (node (lf 14967038111) (lf 1008911876761583680) (lf 14967038111) (lf 14967038111))) (node (node (lf 1138699) (lf 117656804573195) (lf 7231817308207136849932) (lf 1138699)) (node (lf 88859811120685952419553286) (lf 774704904928591900) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14564270277) (lf 981896874993221684) (lf 14564270277) (lf 14564270277)) (node (lf 1630363545429098538) (lf 9150611997831264501844) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 10134659219) (lf 94567328989228) (lf 7305658333195195957270) (lf 10134659219)) (node (lf 12819226795) (lf 9150539909450900865052) (lf 12819226795) (lf 12819226795)) (node (lf 14698586323) (lf 8855337975369133785142) (lf 14698586323) (lf 14698586323)) (node (lf 2023655) (lf 16442818572) (lf 2023655) (lf 2023655))) (node (node (lf 972878684649324680) (lf 1116992772206690358) (lf 107763145932836) (lf 972878684649324680)) (node (lf 9076626847213796245654) (lf 954873077803057192) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12691792317210438565960) (lf 1080980466318344250) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3277079) (lf 1103489671985922086) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1335435) (lf 3440993) (lf 90169080578056) (lf 1335435)) (node (lf 106113677893777) (lf 981902375571374166) (lf 106113677893777) (lf 106113677893777)) (node (lf 125907840311491) (lf 100059450884148) (lf 125907840311491) (lf 125907840311491)) (node (lf 6913040483) (lf 8043744296414825070664) (lf 6913040483) (lf 6913040483))) (node (node (lf 95117487743109) (lf 918820094950866972) (lf 91268860657676) (lf 95117487743109)) (node (lf 1333091880732491784) (lf 1116978477548339228) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 42336231399437) (lf 1008923970718318644) (lf 42336231399437) (lf 42336231399437)) (node (lf 13503521126143398363182) (lf 1117010363385987158) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 10182981046450943836164) (lf 112155286732811) (lf 6125039693076896153626) (lf 10182981046450943836164)) (node (lf 106114751783085) (lf 9150666010240467468316) (lf 106114751783085) (lf 106114751783085)) (node (lf 1531272257522401300) (lf 9150548930943806783542) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 2007261) (lf 1103512760522489876) (lf 2007261) (lf 2007261))) (node (node (lf 1286173) (lf 117656804573242) (lf 7969885243834116915238) (lf 1286173)) (node (lf 483357) (lf 1026943867054456872) (lf 483357) (lf 483357)) (node (lf 136904298930377) (lf 1035951066443415610) (lf 136904298930377) (lf 136904298930377)) (node (lf 3309863) (lf 16443113520) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4630814725) (lf 3457387) (lf 7231916385199915925512) (lf 4630814725)) (node (lf 12013838499) (lf 1117015862219309152) (lf 12013838499) (lf 12013838499)) (node (lf 8412670172896167501956) (lf 116553870164020) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 130307497681093) (lf 9150593976835685220424) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 647215) (lf 9060122664) (lf 6051225691885624573972) (lf 647215)) (node (lf 26941055082509) (lf 981870486714007580) (lf 26941055082509) (lf 26941055082509)) (node (lf 15906480269) (lf 1117015860944044084) (lf 15906480269) (lf 15906480269)) (node (lf 974947) (lf 1117024657037197418) (lf 974947) (lf 974947))) (node (node (lf 10671546515) (lf 125353654517812) (lf 6494001599448057430048) (lf 10671546515)) (node (lf 3959873587) (lf 112155286732840) (lf 3959873587) (lf 3959873587)) (node (lf 47834326425623) (lf 954868679756480570) (lf 47834326425623) (lf 47834326425623)) (node (lf 3260675) (lf 1103473178505953306) (lf 3260675) (lf 3260675))) (node (node (lf 121506572181645) (lf 9329000506) (lf 118758665027626) (lf 121506572181645)) (node (lf 12953575583) (lf 1035922479140732972) (lf 12953575583) (lf 12953575583)) (node (lf 122610245001371) (lf 8265042170506912530496) (lf 122610245001371) (lf 122610245001371)) (node (lf 3506485) (lf 1103512763743715396) (lf 3506485) (lf 3506485)))) (node (node (node (lf 581639) (lf 3252619) (lf 7969903241739952013320) (lf 581639)) (node (lf 125905692565667) (lf 1008892084880736284) (lf 125905692565667) (lf 125905692565667)) (node (lf 8486466154191170060422) (lf 1035933474257109044) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13208400242012120989734) (lf 8412679180088710447180) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 3288473609) (lf 131950724382760) (lf 7305658332095684329492) (lf 3288473609)) (node (lf 1433647) (lf 8855301932278463594524) (lf 1433647) (lf 1433647)) (node (lf 16175079625) (lf 981884780365168694) (lf 16175079625) (lf 16175079625)) (node (lf 1728691) (lf 1103503963624030216) (lf 1728691) (lf 1728691))) (node (node (lf 12416376969) (lf 100064886734902) (lf 91270471270436) (lf 12416376969)) (node (lf 11437512784544503578662) (lf 119852807700520) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 8191327264458147414166) (lf 109958276907066) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3244301) (lf 1103503965234642976) (lf 3244301) (lf 3244301))) (node (node (lf 6375858207) (lf 1035933476472012864) (lf 891820490707484740) (lf 6375858207)) (node (lf 1597507) (lf 94565114003500) (lf 1597507) (lf 1597507)) (node (lf 14832738461) (lf 8412670166292385923136) (lf 14832738461) (lf 14832738461)) (node (lf 3342663) (lf 6493884492663606050824) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 548899) (lf 3227993) (lf 6493974564656153624584) (lf 548899)) (node (lf 10625756967207516225564) (lf 1080976069815566412) (lf 118760409858116) (lf 10625756967207516225564)) (node (lf 55531042021443) (lf 9150539918246993887276) (lf 55531042021443) (lf 55531042021443)) (node (lf 193520556818520) (lf 1116998268758081600) (lf 193520556818520) (lf 193520556818520))) (node (node (lf 614411) (lf 774704900767711239) (lf 6051252709085342334988) (lf 614411)) (node (lf 127005875364007) (lf 85765799706652) (lf 127005875364007) (lf 127005875364007)) (node (lf 972888033719779464) (lf 112157300195380) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16175177933) (lf 8412697199984778100822) (lf 16175177933) (lf 16175177933))) (node (node (lf 10403111059) (lf 100064886702132) (lf 828759098526138390) (lf 10403111059)) (node (lf 16040583343) (lf 8265123215508996046876) (lf 16040583343) (lf 16040583343)) (node (lf 14430134467) (lf 8855355989767643299894) (lf 14430134467) (lf 14430134467)) (node (lf 16577781943) (lf 1103469879568367636) (lf 16577781943) (lf 16577781943))) (node (node (lf 50029725442067) (lf 105557411708939) (lf 130852890460196) (lf 50029725442067)) (node (lf 136902151184567) (lf 1026932871938015272) (lf 136902151184567) (lf 136902151184567)) (node (lf 136903762043093) (lf 1026938369496236090) (lf 136903762043093) (lf 136903762043093)) (node (lf 3244315) (lf 1103503965637296166) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1597603) (lf 3391845) (lf 7010510420318724866056) (lf 1597603)) (node (lf 15100813457) (lf 1035945571099918422) (lf 15100813457) (lf 15100813457)) (node (lf 125908377215173) (lf 954863182198259764) (lf 125908377215173) (lf 125908377215173)) (node (lf 15504023779) (lf 963880278534307912) (lf 15504023779) (lf 15504023779))) (node (node (lf 95118293049477) (lf 1008892087766876188) (lf 828759097855049740) (lf 95118293049477)) (node (lf 90068884478223274941366282) (lf 7822239228152575868956) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 182524098150412) (lf 1080981565829988404) (lf 182524098150412) (lf 182524098150412)) (node (lf 16040911023) (lf 8855446081551400173658) (lf 16040911023) (lf 16040911023))) (node (node (lf 10537312389) (lf 116557561364532) (lf 7453205266386399789082) (lf 10537312389)) (node (lf 132504104607917) (lf 918828887084204072) (lf 132504104607917) (lf 132504104607917)) (node (lf 119311307415701) (lf 8855419040162426601526) (lf 119311307415701) (lf 119311307415701)) (node (lf 16577847487) (lf 1103473178237517846) (lf 16577847487) (lf 16577847487))) (node (node (lf 15944730714125) (lf 119855827861562) (lf 8191327237512327004198) (lf 15944730714125)) (node (lf 434221) (lf 136347495776296) (lf 434221) (lf 434221)) (node (lf 9150593986187843240136) (lf 1035953265466703930) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 3522857) (lf 134703731900490) (lf 3522857) (lf 3522857)))) (node (node (node (lf 13221568645) (lf 3285391) (lf 96766150443016) (lf 13221568645)) (node (lf 15235080355) (lf 1080990363735162982) (lf 15235080355) (lf 15235080355)) (node (lf 56630151028807) (lf 125351036928052) (lf 56630151028807) (lf 56630151028807)) (node (lf 1099008066820260036) (lf 9150611991234194735176) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 1302673) (lf 9328607272) (lf 7231817312605183361044) (lf 1302673)) (node (lf 97318390292621) (lf 85769020981276) (lf 97318390292621) (lf 97318390292621)) (node (lf 5302214727) (lf 1117018059967332404) (lf 5302214727) (lf 5302214727)) (node (lf 811059) (lf 1103466580228128776) (lf 811059) (lf 811059))) (node (node (lf 14429708439) (lf 7113965575) (lf 91270202834976) (lf 14429708439)) (node (lf 12282388627) (lf 123151745187880) (lf 12282388627) (lf 12282388627)) (node (lf 103367511405016791359471638) (lf 1026926274868150330) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3350935) (lf 1103500666297057306) (lf 3350935) (lf 3350935))) (node (node (lf 990878240020267148) (lf 136348770959418) (lf 999900284157935664) (lf 990878240020267148)) (node (lf 1581121) (lf 819749694074175532) (lf 1581121) (lf 1581121)) (node (lf 999920078253801626) (lf 8855337980866691924032) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3522871) (lf 1103500669518282826) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1630343) (lf 3449251) (lf 130851011411976) (lf 1630343)) (node (lf 1026915284114751620) (lf 774704901304713244) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 48933166964805) (lf 918844280247222324) (lf 48933166964805) (lf 48933166964805)) (node (lf 127008828350631) (lf 1117004865827848268) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 11879456909) (lf 94561490010123) (lf 972878684514615316) (lf 11879456909)) (node (lf 7449485359) (lf 8043681221830785957916) (lf 7449485359) (lf 7449485359)) (node (lf 131956429390024) (lf 100062672142390) (lf 131956429390024) (lf 131956429390024)) (node (lf 2007253) (lf 1103464381473275916) (lf 2007253) (lf 2007253))) (node (node (lf 12416458901) (lf 954863185889493046) (lf 828759099465662500) (lf 12416458901)) (node (lf 101717107957927) (lf 7114014760) (lf 101717107957927) (lf 101717107957927)) (node (lf 9076798001593970114710) (lf 981896874993221690) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3211535) (lf 1103475378200330276) (lf 3211535) (lf 3211535))) (node (node (lf 14966595743) (lf 918844284206678088) (lf 972886383511928902) (lf 14966595743)) (node (lf 6644359235) (lf 7822284272944942678060) (lf 6644359235) (lf 6644359235)) (node (lf 53332690001999) (lf 8265105220901695832128) (lf 53332690001999) (lf 53332690001999)) (node (lf 3162443) (lf 7969624018563054534664) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1204357) (lf 3391835) (lf 8191075019440519381000) (lf 1204357)) (node (lf 106113677910173) (lf 963886877818667092) (lf 7969903275824812474438) (lf 106113677910173)) (node (lf 46734143692805) (lf 8265123224305089069100) (lf 46734143692805) (lf 46734143692805)) (node (lf 15101321433) (lf 9150503904843137646664) (lf 15101321433) (lf 15101321433))) (node (node (lf 1663115) (lf 85770967089180) (lf 7305631306099873546252) (lf 1663115)) (node (lf 1035927981531652230) (lf 954848888547082268) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 99739700883462732043010058) (lf 981901273039798324) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15906480301) (lf 8855446079352376918102) (lf 15906480301) (lf 15906480301))) (node (node (lf 14161240211) (lf 9328607284) (lf 12349259798) (lf 14161240211)) (node (lf 62125695672361) (lf 8412724189696705167388) (lf 62125695672361) (lf 62125695672361)) (node (lf 8043744303020015894674) (lf 954863183674900534) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 25233924214) (lf 1103478675661520916) (lf 25233924214) (lf 25233924214))) (node (node (lf 87421711769747) (lf 109955995090955) (lf 96768163708966) (lf 87421711769747)) (node (lf 4228341787) (lf 1026937269984591912) (lf 4228341787) (lf 4228341787)) (node (lf 136903762043081) (lf 1117010363385823290) (lf 136903762043081) (lf 136903762043081)) (node (lf 3211553) (lf 1103489672254357546) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1409359877) (lf 3539301) (lf 7969741112153366380552) (lf 1409359877)) (node (lf 1335331) (lf 1117010364392734806) (lf 1335331) (lf 1335331)) (node (lf 117111747289221) (lf 1026920777309929524) (lf 117111747289221) (lf 117111747289221)) (node (lf 15504007331) (lf 8412697192288196706376) (lf 15504007331) (lf 15504007331))) (node (node (lf 6346382602072256233604) (lf 1080949681536499740) (lf 12349177868) (lf 6346382602072256233604)) (node (lf 95669055742090) (lf 8486322014807327686684) (lf 95669055742090) (lf 95669055742090)) (node (lf 13758980237) (lf 1035947767908483124) (lf 13758980237) (lf 13758980237)) (node (lf 202317723713584) (lf 8855473106447699329120) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 1237015) (lf 119855827861556) (lf 12349292570) (lf 1237015)) (node (lf 1080969475564880044) (lf 1026915279751708712) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 9002984002601856041108) (lf 1026920777712959542) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16510730430) (lf 1103489670912180246) (lf 16510730430) (lf 16510730430))) (node (node (lf 2214830093) (lf 123154362794042) (lf 130853024677926) (lf 2214830093)) (node (lf 35738356244535) (lf 864785690750517292) (lf 35738356244535) (lf 35738356244535)) (node (lf 1558297154224275482) (lf 126450951569466) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3326251) (lf 134706147819630) (lf 3326251) (lf 3326251)))) (node (node (node (lf 11074183301) (lf 3457393) (lf 999900281473581064) (lf 11074183301)) (node (lf 1351717) (lf 85765396955164) (lf 1351717) (lf 1351717)) (node (lf 98531217785703672605851654) (lf 136347495383092) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1099008066820014244) (lf 1080973869248757832) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 1302663) (lf 116557292929064) (lf 6051252713483388846100) (lf 1302663)) (node (lf 130304007577765) (lf 7527136358968959959068) (lf 130304007577765) (lf 130304007577765)) (node (lf 7449731143) (lf 131948912394292) (lf 7449731143) (lf 7449731143)) (node (lf 2007267) (lf 1103475376321282056) (lf 2007267) (lf 2007267))) (node (node (lf 7896026205551422750854) (lf 131950455947316) (lf 104464342564896) (lf 7896026205551422750854)) (node (lf 29140480991253) (lf 136347495333928) (lf 29140480991253) (lf 29140480991253)) (node (lf 122610110881943) (lf 1116998268757737530) (lf 122610110881943) (lf 122610110881943)) (node (lf 3178761) (lf 1103475377931894816) (lf 3178761) (lf 3178761))) (node (node (lf 2214846487) (lf 900825487919087680) (lf 7969876242132420296752) (lf 2214846487)) (node (lf 106115691389089) (lf 900814488306401324) (lf 106115691389089) (lf 106115691389089)) (node (lf 14832853205) (lf 8043699256020504772672) (lf 14832853205) (lf 14832853205)) (node (lf 3309887) (lf 16443441240) (lf 3309887) (lf 3309887)))) (node (node (node (lf 9740061023700435124228) (lf 3187075) (lf 7305577262904345001996) (lf 9740061023700435124228)) (node (lf 1368103) (lf 7379472334386467536924) (lf 1368103) (lf 1368103)) (node (lf 1477229061188665412) (lf 1008916274136809524) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 1108016365720846534) (lf 8412679184486756958292) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 1187977) (lf 94567328596012) (lf 107762072190996) (lf 1187977)) (node (lf 4228243495) (lf 9150485866255372320796) (lf 4228243495) (lf 4228243495)) (node (lf 131956429357200) (lf 8855301946572114755638) (lf 131956429357200) (lf 131956429357200)) (node (lf 8121147447) (lf 1103473177566429196) (lf 8121147447) (lf 8121147447))) (node (node (lf 14564139157) (lf 1008906381149601846) (lf 96768029491236) (lf 14564139157)) (node (lf 101717107859607) (lf 918839882200645672) (lf 101717107859607) (lf 101717107859607)) (node (lf 66526426882133) (lf 112157300195386) (lf 66526426882133) (lf 66526426882133)) (node (lf 3326223) (lf 1103489671851704356) (lf 3326223) (lf 3326223))) (node (node (lf 12819095703) (lf 954873081494143048) (lf 13557497930) (lf 12819095703)) (node (lf 15235326147) (lf 864785693569187884) (lf 15235326147) (lf 15235326147)) (node (lf 123710025195735) (lf 9150548936441364922432) (lf 123710025195735) (lf 123710025195735)) (node (lf 3391821) (lf 5903624711100845686792) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1204359) (lf 3318163) (lf 828752500516749320) (lf 1204359)) (node (lf 123708011454623) (lf 1026937272333533268) (lf 118760812511306) (lf 123708011454623)) (node (lf 97926681079912863791333380) (lf 9150593961442522431532) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15101304993) (lf 8412670170690432434248) (lf 15101304993) (lf 15101304993))) (node (node (lf 80999653353768227677749252) (lf 85770967138332) (lf 90169349013516) (lf 80999653353768227677749252)) (node (lf 26940786663433) (lf 1026906483658752028) (lf 26940786663433) (lf 26940786663433)) (node (lf 112163810721930) (lf 116555346772020) (lf 112163810721930) (lf 112163810721930)) (node (lf 62129856929871) (lf 8855464093750886432854) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 46732801122323) (lf 105562444922932) (lf 108861718052886) (lf 46732801122323)) (node (lf 91880723694654925561987088) (lf 9150611967044938924060) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 48933972254741) (lf 8265105215404137693238) (lf 48933972254741) (lf 48933972254741)) (node (lf 136905708437688) (lf 1103490770289606676) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 8043492070650799079562) (lf 116557292929082) (lf 12349390886) (lf 8043492070650799079562)) (node (lf 11584834533905444192282) (lf 1026938369496236072) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 15101272277) (lf 119853881704506) (lf 15101272277) (lf 15101272277)) (node (lf 3162407) (lf 1103489672657010736) (lf 3162407) (lf 3162407)))) (node (node (node (lf 2483134469) (lf 3457383) (lf 6494019600652427411464) (lf 2483134469)) (node (lf 3422871587) (lf 1117012563684425818) (lf 3422871587) (lf 3422871587)) (node (lf 7822338331541218279556) (lf 1116992771199516724) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 195719848542276) (lf 8412724213885960978504) (lf 195719848542276) (lf 195719848542276))) (node (node (lf 7527046286980775231620) (lf 94567060045864) (lf 108861046964236) (lf 7527046286980775231620)) (node (lf 26941055131685) (lf 864776894657544220) (lf 26941055131685) (lf 26941055131685)) (node (lf 14832738501) (lf 1026943867054456884) (lf 14832738501) (lf 14832738501)) (node (lf 132507192107185) (lf 9150666047623862812768) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10256777031044682629126) (lf 123151745187851) (lf 118757591285786) (lf 10256777031044682629126)) (node (lf 1080969475564863632) (lf 100059182432296) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 52232775721031) (lf 1116992771199942710) (lf 52232775721031) (lf 52232775721031)) (node (lf 3162371) (lf 16442900502) (lf 3162371) (lf 3162371))) (node (node (lf 86322065875085) (lf 125353654517818) (lf 972878685991010346) (lf 86322065875085)) (node (lf 106115691372719) (lf 963864884029063212) (lf 106115691372719) (lf 106115691372719)) (node (lf 122610379350227) (lf 7527172407557188288576) (lf 122610379350227) (lf 122610379350227)) (node (lf 3244337) (lf 1103490773510832196) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1105927) (lf 3391859) (lf 7453367386077380771848) (lf 1105927)) (node (lf 55528894308389) (lf 900805692213231644) (lf 55528894308389) (lf 55528894308389)) (node (lf 127008023060679) (lf 963875879145439284) (lf 127008023060679) (lf 127008023060679)) (node (lf 61029808136231) (lf 8265096220299510841420) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1140957193) (lf 125353386082344) (lf 7305631310497920057364) (lf 1140957193)) (node (lf 1062946280693907620) (lf 8265006121918684200988) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 13758963857) (lf 900819985864540214) (lf 13758963857) (lf 13758963857)) (node (lf 2023635) (lf 1103489669972656136) (lf 2023635) (lf 2023635))) (node (node (lf 14563860629) (lf 136347495333899) (lf 130852622024736) (lf 14563860629)) (node (lf 34638307680279) (lf 109955995090984) (lf 34638307680279) (lf 34638307680279)) (node (lf 122609976631495) (lf 981894675969933370) (lf 122609976631495) (lf 122609976631495)) (node (lf 3293449) (lf 1103489671583268896) (lf 3293449) (lf 3293449))) (node (node (lf 4228112411) (lf 963875882433953856) (lf 8191264192615101841456) (lf 4228112411)) (node (lf 106115624272048) (lf 981879282807029804) (lf 106115624272048) (lf 106115624272048)) (node (lf 15101305037) (lf 9150503900445091135552) (lf 15101305037) (lf 15101305037)) (node (lf 3162439) (lf 5460866824533992112136) (lf 3162439) (lf 3162439)))) (node (node (node (lf 9731907717) (lf 85770966892555) (lf 82472767504396) (lf 9731907717)) (node (lf 56628540153895) (lf 8043555121041219354652) (lf 56628540153895) (lf 56628540153895)) (node (lf 119310502125765) (lf 1080973869248479284) (lf 119310502125765) (lf 119310502125765)) (node (lf 1108016365720617126) (lf 9150566961834990714964) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1204243) (lf 1026915282100977708) (lf 122055723565076) (lf 1204243)) (node (lf 11879702695) (lf 8265096193911231774748) (lf 11879702695) (lf 11879702695)) (node (lf 5704933395) (lf 8043681236124437119030) (lf 5704933395) (lf 5704933395)) (node (lf 2040055) (lf 1103489670241091596) (lf 2040055) (lf 2040055))) (node (node (lf 14564139145) (lf 1035927978913873974) (lf 972878685588357156) (lf 14564139145)) (node (lf 105015642742935) (lf 1035933474257109032) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332287332425) (lf 981901273039798330) (lf 53332287332425) (lf 53332287332425)) (node (lf 3277077) (lf 16443015204) (lf 3277077) (lf 3277077))) (node (node (lf 1318945) (lf 1026930675263766600) (lf 7305793463174249873470) (lf 1318945)) (node (lf 14161633475) (lf 8043681230626878980140) (lf 14161633475) (lf 14161633475)) (node (lf 15101321375) (lf 8855419045659984740416) (lf 15101321375) (lf 15101321375)) (node (lf 3391829) (lf 81372987424776) (lf 3391829) (lf 3391829)))))) (node (node (node (node (node (lf 286731) (lf 3424599) (lf 84671522357256) (lf 286731)) (node (lf 53330676293649) (lf 1026932874287022156) (lf 108864805060676) (lf 53330676293649)) (node (lf 55530236715075) (lf 7896161321232462676012) (lf 55530236715075) (lf 55530236715075)) (node (lf 1008928926708973726) (lf 9150593972437638709312) (lf 1008928926708973726) (lf 1008928926708973726))) (node (node (lf 106507) (lf 136348502523915) (lf 7305604284502109274124) (lf 106507)) (node (lf 88859811120685952352403462) (lf 8855211860285916020764) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13490495625) (lf 1008918473160097844) (lf 13490495625) (lf 13490495625)) (node (lf 1630363545428901930) (lf 1117009263874359380) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 10403094675) (lf 1116987274916986924) (lf 7969741119849947774998) (lf 10403094675)) (node (lf 16040452267) (lf 8265105201110486532124) (lf 16040452267) (lf 16040452267)) (node (lf 14295916739) (lf 9150485880549023481910) (lf 14295916739) (lf 14295916739)) (node (lf 2023639) (lf 1103512759985618956) (lf 2023639) (lf 2023639))) (node (node (lf 972878685320429704) (lf 1116992772475125814) (lf 108862657576996) (lf 972878685320429704)) (node (lf 9076653869361651826838) (lf 1026930672914726952) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12691900407449987481672) (lf 1117009263874179130) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 3293463) (lf 1103490771497566246) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1597579) (lf 3490145) (lf 8781388844198808289288) (lf 1597579)) (node (lf 123705863938193) (lf 1008923973335646294) (lf 123705863938193) (lf 123705863938193)) (node (lf 125908377182403) (lf 864791188308672564) (lf 125908377182403) (lf 125908377182403)) (node (lf 7181475939) (lf 8265105225299742343240) (lf 7181475939) (lf 7181475939))) (node (node (lf 95118293082253) (lf 954848891969896476) (lf 7453250294686092181516) (lf 95118293082253)) (node (lf 1400875) (lf 819740897981153308) (lf 1400875) (lf 1400875)) (node (lf 182524098199620) (lf 1026938369496236084) (lf 182524098199620) (lf 182524098199620)) (node (lf 16175194343) (lf 9150666042126304673878) (lf 16175194343) (lf 16175194343))) (node (node (lf 10182981059645083369476) (lf 112159514787892) (lf 6272613645666841002010) (lf 10182981059645083369476)) (node (lf 132503030849709) (lf 94561490010152) (lf 132503030849709) (lf 132503030849709)) (node (lf 119311307530437) (lf 8265123229802647207990) (lf 119311307530437) (lf 119311307530437)) (node (lf 1941725) (lf 1103466581167652886) (lf 1941725) (lf 1941725))) (node (node (lf 18143888236565) (lf 117653516009483) (lf 8191246172719034187814) (lf 18143888236565)) (node (lf 532533) (lf 1117015860944044072) (lf 532533) (lf 532533)) (node (lf 15101272265) (lf 123152416636986) (lf 15101272265) (lf 15101272265)) (node (lf 3326247) (lf 134702926594110) (lf 3326247) (lf 3326247)))) (node (node (node (lf 9463472261) (lf 3506539) (lf 7305703361494888349704) (lf 9463472261)) (node (lf 15235063971) (lf 1117018060974129252) (lf 15235063971) (lf 15235063971)) (node (lf 47833655337027) (lf 117653516009524) (lf 47833655337027) (lf 47833655337027)) (node (lf 130307497681061) (lf 8486529204579442917448) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 81605370723245044590002182) (lf 3489988619) (lf 6125012668180596998164) (lf 81605370723245044590002182)) (node (lf 3020201997) (lf 1008892084880883740) (lf 3020201997) (lf 3020201997)) (node (lf 121509793800333) (lf 1035953265466703924) (lf 121509793800333) (lf 121509793800333)) (node (lf 974931) (lf 1103458883646619656) (lf 974931) (lf 974931))) (node (node (lf 12282159251) (lf 126452897726516) (lf 7305658338692754096160) (lf 12282159251)) (node (lf 3691405347) (lf 116553870114856) (lf 3691405347) (lf 3691405347)) (node (lf 52232641372183) (lf 963875879145439290) (lf 52232641372183) (lf 52232641372183)) (node (lf 3285391) (lf 1103478676064174106) (lf 3285391) (lf 3285391))) (node (node (lf 720662262378037388) (lf 131950724382778) (lf 882806693846089776) (lf 720662262378037388)) (node (lf 12819292335) (lf 94565113954348) (lf 12819292335) (lf 12819292335)) (node (lf 120410684874907) (lf 8412616123096857378880) (lf 120410684874907) (lf 120410684874907)) (node (lf 3522869) (lf 1103500669249847366) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1122439) (lf 3375481) (lf 8191327221019652587528) (lf 1122439)) (node (lf 125905692565637) (lf 1026906483658653724) (lf 125905692565637) (lf 125905692565637)) (node (lf 1035945575462789254) (lf 105560230330420) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 108203214782563297027211302) (lf 9150548943038434689100) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 3288604689) (lf 136348502523944) (lf 91269397528596) (lf 3288604689)) (node (lf 3288719403) (lf 9150449837458353291292) (lf 3288719403) (lf 3288719403)) (node (lf 15101141137) (lf 1008906378532044854) (lf 15101141137) (lf 15101141137)) (node (lf 1108019663920054450) (lf 16442785800) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 14563860617) (lf 900819990092513334) (lf 828755800930730020) (lf 14563860617)) (node (lf 11437512784544503578646) (lf 123151745237032) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 9076798002144061571222) (lf 1080973869248479290) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3260685) (lf 16442982432) (lf 3260685) (lf 3260685))) (node (node (lf 10805829787) (lf 1080969472745799744) (lf 972885284000301124) (lf 10805829787)) (node (lf 4765294659) (lf 1080958476085575724) (lf 4765294659) (lf 4765294659)) (node (lf 8265136760400524181660) (lf 8855392024062220468288) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3408201) (lf 7231754255613330292744) (lf 3408201) (lf 3408201))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277145) (lf 7231844327605877866504) (lf 77978150488493595035746308)) (node (lf 10625756967207516225552) (lf 1117004867103031372) (lf 8781623064364780814404) (lf 10625756967207516225552)) (node (lf 46734412161093) (lf 8265105209906579554348) (lf 46734412161093) (lf 46734412161093)) (node (lf 1585320401457315872) (lf 9150666030031676768320) (lf 1585320401457315872) (lf 1585320401457315872))) (node (node (lf 1155211) (lf 774704900767711243) (lf 6125039685380314759180) (lf 1155211)) (node (lf 819750800901554310) (lf 864776894657495068) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1663051) (lf 1080976068271767604) (lf 1663051) (lf 1663051)) (node (lf 16175177901) (lf 8486484176279750525014) (lf 16175177901) (lf 16175177901))) (node (node (lf 12013723795) (lf 3892740103) (lf 7305703369191469744150) (lf 12013723795)) (node (lf 8781505959783715651750) (lf 8412697168098940895260) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14430134419) (lf 7896161326730020814902) (lf 14430134419) (lf 14430134419)) (node (lf 16577650871) (lf 1103472078591655956) (lf 16577650871) (lf 16577650871))) (node (node (lf 50031738724379) (lf 105562444922938) (lf 828759099599880230) (lf 50031738724379)) (node (lf 16711622839) (lf 1117004865827602472) (lf 16711622839) (lf 16711622839)) (node (lf 14564384981) (lf 1035945568885194810) (lf 14564384981) (lf 14564384981)) (node (lf 3277083) (lf 16443031590) (lf 3277083) (lf 3277083)))) (node (node (node (lf 7158066364012550996100) (lf 3424613) (lf 7231871349203642138632) (lf 7158066364012550996100)) (node (lf 15101075617) (lf 1035945571368353878) (lf 15101075617) (lf 15101075617)) (node (lf 117111478853765) (lf 963870381587218484) (lf 117111478853765) (lf 117111478853765)) (node (lf 15369789635) (lf 8855401035659521736776) (lf 15369789635) (lf 15369789635))) (node (node (lf 112710479093893) (lf 1026906486007955484) (lf 7231916387398939181068) (lf 112710479093893)) (node (lf 96218878664867) (lf 7896026204447548293148) (lf 96218878664867) (lf 96218878664867)) (node (lf 13758980293) (lf 1117010363385823284) (lf 13758980293) (lf 13758980293)) (node (lf 131957436235950) (lf 8486529214475047567450) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 14295474325) (lf 117656804573236) (lf 7969714100451206758426) (lf 14295474325)) (node (lf 132503030833297) (lf 954857684640038952) (lf 132503030833297) (lf 132503030833297)) (node (lf 121510330671253) (lf 9150566945342316298294) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577716415) (lf 1103478675795738646) (lf 16577716415) (lf 16577716415))) (node (node (lf 1946378261) (lf 119852807700491) (lf 118758396592166) (lf 1946378261)) (node (lf 434205) (lf 1117024657037197352) (lf 434205) (lf 434205)) (node (lf 1794139) (lf 125351439925306) (lf 1794139) (lf 1794139)) (node (lf 3195179) (lf 134704671424600) (lf 3195179) (lf 3195179)))) (node (node (node (lf 10000375941) (lf 3309935) (lf 882806691161735176) (lf 10000375941)) (node (lf 12013887651) (lf 1117019160485757030) (lf 12013887651) (lf 12013887651)) (node (lf 56630687899719) (lf 126450682773556) (lf 56630687899719) (lf 56630687899719)) (node (lf 1099008066820260004) (lf 1035937872572366920) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 1433745) (lf 105562444922920) (lf 7305604288900155785236) (lf 1433745)) (node (lf 95119232770189) (lf 1080949679992553500) (lf 95119232770189) (lf 95119232770189)) (node (lf 6375989323) (lf 126450951569460) (lf 6375989323) (lf 6375989323)) (node (lf 679987) (lf 1103469878763061256) (lf 679987) (lf 679987))) (node (node (lf 14429905047) (lf 9060565044) (lf 828759099197227040) (lf 14429905047)) (node (lf 100067571941522) (lf 126450682724392) (lf 100067571941522) (lf 100067571941522)) (node (lf 122610110882003) (lf 1035933474257109050) (lf 122610110882003) (lf 122610110882003)) (node (lf 3482023) (lf 16442933274) (lf 3482023) (lf 3482023))) (node (node (lf 990879889489035404) (lf 900825483422728199) (lf 12349472816) (lf 990879889489035404)) (node (lf 35738356162593) (lf 7896026213243641315372) (lf 35738356162593) (lf 35738356162593)) (node (lf 990912328639266970) (lf 9150485886046581620800) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3391803) (lf 1103503968053215306) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1122313) (lf 3473785) (lf 6051198665889813790732) (lf 1122313)) (node (lf 125355399856260) (lf 6715389547731715719196) (lf 125355399856260) (lf 125355399856260)) (node (lf 40136939708425) (lf 954873077803057204) (lf 40136939708425) (lf 40136939708425)) (node (lf 135805726941351) (lf 9150666036628746534988) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1187981) (lf 94567328546860) (lf 12349243412) (lf 1187981)) (node (lf 3154468903) (lf 8265042150715703230492) (lf 3154468903) (lf 3154468903)) (node (lf 123158994157712) (lf 1080963973643714614) (lf 123158994157712) (lf 123158994157712)) (node (lf 2023543) (lf 1103466580496564236) (lf 2023543) (lf 2023543))) (node (node (lf 14563942549) (lf 963870384875814966) (lf 7231916400593078714404) (lf 14563942549)) (node (lf 101717107957911) (lf 131948912001064) (lf 101717107957911) (lf 101717107957911)) (node (lf 1777753) (lf 1008918473160097850) (lf 1777753) (lf 1777753)) (node (lf 3244303) (lf 1103478676735262756) (lf 3244303) (lf 3244303))) (node (node (lf 10671579287) (lf 954873077803057159) (lf 999907981276201030) (lf 10671579287)) (node (lf 13356277955) (lf 7896071249239915102252) (lf 13356277955) (lf 13356277955)) (node (lf 53332690001951) (lf 8412679173491640680512) (lf 53332690001951) (lf 53332690001951)) (node (lf 3195211) (lf 8190984947447971807240) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 1335429) (lf 3440987) (lf 87970057289736) (lf 1335429)) (node (lf 123705863954589) (lf 981901276059746388) (lf 111063962566726) (lf 123705863954589)) (node (lf 55531042086981) (lf 8412697176895033917484) (lf 55531042086981) (lf 55531042086981)) (node (lf 123710025179297) (lf 7896161336625625464904) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 1155085) (lf 85765396856843) (lf 7453205258689818394636) (lf 1155085)) (node (lf 8486322024707295297670) (lf 963856087936040988) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 99740291179273090748661770) (lf 1008922871206674484) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1080994217999302828) (lf 9150593984532266614870) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 7748434236364146507923) (lf 105557411659783) (lf 7305793441184017317910) (lf 7748434236364146507923)) (node (lf 62126769446957) (lf 8486511165991677591580) (lf 62126769446957) (lf 62126769446957)) (node (lf 1744981) (lf 8855392018564662329398) (lf 1744981) (lf 1744981)) (node (lf 206716307161176) (lf 134702523645972) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 120407194837147) (lf 109960491499578) (lf 891813892429758502) (lf 120407194837147)) (node (lf 3959840795) (lf 1080980466318344232) (lf 3959840795) (lf 3959840795)) (node (lf 14564384969) (lf 1008926169741606970) (lf 14564384969) (lf 14564384969)) (node (lf 3244321) (lf 1103500667370799146) (lf 3244321) (lf 3244321)))) (node (node (node (lf 2483101701) (lf 3359079) (lf 8191102041038283653128) (lf 2483101701)) (node (lf 2617548835) (lf 1117010364661170262) (lf 2617548835) (lf 2617548835)) (node (lf 125907840311429) (lf 1035927976698888244) (lf 125907840311429) (lf 125907840311429)) (node (lf 1035953273856082082) (lf 8486484168583169130568) (lf 1035953273856082082) (lf 1035953273856082082))) (node (node (lf 7526974222789667537028) (lf 1080949681804935196) (lf 7305793435686459179020) (lf 7526974222789667537028)) (node (lf 94569476931722) (lf 819740901202378780) (lf 94569476931722) (lf 94569476931722)) (node (lf 121509793849541) (lf 119853881704500) (lf 121509793849541) (lf 121509793849541)) (node (lf 202317723713584) (lf 9150621011627589025888) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 47832446984211) (lf 119852807651339) (lf 7305793443383040573466) (lf 47832446984211)) (node (lf 1080961229026328720) (lf 1035922479140667432) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 9003002017000365523092) (lf 9150611981338590085174) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16510599358) (lf 1103490770423824406) (lf 16510599358) (lf 16510599358))) (node (node (lf 1946329101) (lf 123151745237003) (lf 7969786166841337839658) (lf 1946329101)) (node (lf 35738356211759) (lf 900814488306352172) (lf 35738356211759) (lf 35738356211759)) (node (lf 1558297154224209946) (lf 1117019159478976570) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3522861) (lf 1103489673596534846) (lf 3522861) (lf 3522861)))) (node (node (node (lf 13221666949) (lf 3482023) (lf 12349145096) (lf 13221666949)) (node (lf 55528088969251) (lf 819740897712603164) (lf 55528088969251) (lf 55528088969251)) (node (lf 98531217821732469624815622) (lf 900825483422728244) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1892455) (lf 1117002666804592712) (lf 1892455) (lf 1892455))) (node (node (lf 1433735) (lf 117656804573224) (lf 6125039689778361270292) (lf 1433735)) (node (lf 130304007577741) (lf 7822284264148849655836) (lf 130304007577741) (lf 130304007577741)) (node (lf 7449862223) (lf 136347495776308) (lf 7449862223) (lf 7449862223)) (node (lf 2007251) (lf 1103478674856214536) (lf 2007251) (lf 2007251))) (node (node (lf 10805764245) (lf 131948911951883) (lf 107762877497376) (lf 10805764245)) (node (lf 3557072917) (lf 864791188308672552) (lf 3557072917) (lf 3557072917)) (node (lf 135804250415303) (lf 918844280247222330) (lf 135804250415303) (lf 135804250415303)) (node (lf 3211529) (lf 1103478676466827296) (lf 3211529) (lf 3211529))) (node (node (lf 4228128799) (lf 918839882200645639) (lf 107763951239216) (lf 4228128799)) (node (lf 106115691323553) (lf 918828887084318764) (lf 106115691323553) (lf 106115691323553)) (node (lf 14832853197) (lf 8265060184905422045248) (lf 14832853197) (lf 14832853197)) (node (lf 3350935) (lf 1103512765085892696) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9740205138888510980100) (lf 3219847) (lf 7453151215494289850380) (lf 9740205138888510980100)) (node (lf 25841275035683) (lf 7527046286976412385308) (lf 25841275035683) (lf 25841275035683)) (node (lf 1477229061188665352) (lf 1026930672914726964) (lf 1477229061188665352) (lf 1477229061188665352)) (node (lf 1108016365720846502) (lf 963886875604074580) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 11879587985) (lf 900814492802809900) (lf 7969885233938512265236) (lf 11879587985)) (node (lf 7449468967) (lf 8486421093999130017820) (lf 7449468967) (lf 7449468967)) (node (lf 1728595) (lf 9150449851752004452406) (lf 1728595) (lf 1728595)) (node (lf 7986798679) (lf 1103475376589717516) (lf 7986798679) (lf 7986798679))) (node (node (lf 12416458889) (lf 1008906381418037302) (lf 882806693040783396) (lf 12416458889)) (node (lf 135802102669479) (lf 954868679756480552) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332287348809) (lf 1080976068271767610) (lf 53332287348809) (lf 53332287348809)) (node (lf 3178773) (lf 1103490771363348516) (lf 3178773) (lf 3178773))) (node (node (lf 14966579351) (lf 963880280480464968) (lf 14497022040) (lf 14966579351)) (node (lf 13624729795) (lf 9150449846254446313516) (lf 13624729795) (lf 13624729795)) (node (lf 15101321435) (lf 8265123235300205346880) (lf 15101321435) (lf 15101321435)) (node (lf 3457357) (lf 7231790284410349322248) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1335431) (lf 3342687) (lf 7305649318299359805448) (lf 1335431)) (node (lf 10805813393) (lf 1035944471588290644) (lf 130855440597066) (lf 10805813393)) (node (lf 97926681115941660810297348) (lf 9150611975841031946284) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15101272225) (lf 8486457146985404858440) (lf 15101272225) (lf 15101272225))) (node (node (lf 81000833945388945089052676) (lf 85765799510027) (lf 7231871351402665394188) (lf 81000833945388945089052676)) (node (lf 26940786647049) (lf 1035913683047710748) (lf 26940786647049) (lf 26940786647049)) (node (lf 119860459298954) (lf 1080980466318344244) (lf 119860459298954) (lf 119860459298954)) (node (lf 62129856929839) (lf 9150611998930776129622) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 46732801187861) (lf 109960223064116) (lf 118757322850326) (lf 46732801187861)) (node (lf 91882494582086001678942224) (lf 1035913683316555804) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1531272257522516036) (lf 8412679167994082541622) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 1121531563521802424) (lf 1103500665894404116) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 981871590655615114) (lf 116553870163979) (lf 7969876236634862157862) (lf 981871590655615114)) (node (lf 532539) (lf 1117010363385823272) (lf 532539) (lf 532539)) (node (lf 136903762026697) (lf 1080983764853276730) (lf 136903762026697) (lf 136903762026697)) (node (lf 3211559) (lf 1103490772168654896) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4630618117) (lf 3359083) (lf 7305676339897124077576) (lf 4630618117)) (node (lf 6644097059) (lf 1035951068658057312) (lf 6644097059) (lf 6644097059)) (node (lf 8412634141899923931268) (lf 105557411708980) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 195719848542244) (lf 8486511190180933402696) (lf 195719848542244) (lf 195719848542244))) (node (node (lf 253969) (lf 94560953106443) (lf 118756651761676) (lf 253969)) (node (lf 26941055131661) (lf 900805692213379100) (lf 26941055131661) (lf 26941055131661)) (node (lf 15906480325) (lf 1035951066443415604) (lf 15906480325) (lf 15906480325)) (node (lf 16175194289) (lf 9150621013826612281444) (lf 16175194289) (lf 16175194289))) (node (node (lf 10256777044238822162438) (lf 123154631229492) (lf 6125057710773940551712) (lf 10256777044238822162438)) (node (lf 1466419) (lf 3892740136) (lf 1466419) (lf 1466419)) (node (lf 52232775720983) (lf 9150666024534118629430) (lf 52232775720983) (lf 52232775720983)) (node (lf 3187075) (lf 1103512760656707606) (lf 3187075) (lf 3187075))) (node (node (lf 121506572230797) (lf 126452897726522) (lf 12349423658) (lf 121506572230797)) (node (lf 106115691372703) (lf 981879282806980652) (lf 106115691372703) (lf 106115691372703)) (node (lf 122610379350171) (lf 7822320312737077985344) (lf 122610379350171) (lf 122610379350171)) (node (lf 3309873) (lf 1103500669115629636) (lf 3309873) (lf 3309873)))) (node (node (node (lf 73735) (lf 3424627) (lf 8191237149027105013768) (lf 73735)) (node (lf 55528088969221) (lf 918820090991149084) (lf 55528088969221) (lf 55528088969221)) (node (lf 127008023044291) (lf 981890277923356724) (lf 127008023044291) (lf 127008023044291)) (node (lf 13208400242012121219142) (lf 9150539935839179931724) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 2214731789) (lf 126452897726504) (lf 7453205263087864905748) (lf 2214731789)) (node (lf 1062946280693907596) (lf 8412580074508629049372) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 16175079629) (lf 918834384642457654) (lf 16175079629) (lf 16175079629)) (node (lf 2023603) (lf 1103490769484300296) (lf 2023603) (lf 2023603))) (node (node (lf 10805764233) (lf 136348770959412) (lf 828753601907441700) (lf 10805764233)) (node (lf 30239992635415) (lf 112155286781992) (lf 30239992635415) (lf 30239992635415)) (node (lf 118211661586583) (lf 1008916274136809530) (lf 118211661586583) (lf 118211661586583)) (node (lf 3326217) (lf 1103490771094913056) (lf 3326217) (lf 3326217))) (node (node (lf 6375596059) (lf 981890280943468608) (lf 118759067680816) (lf 6375596059)) (node (lf 106115624272032) (lf 1008900880973905964) (lf 106115624272032) (lf 106115624272032)) (node (lf 15101304989) (lf 7896161332227578953792) (lf 15101304989) (lf 15101304989)) (node (lf 3227975) (lf 5682227753418909384712) (lf 3227975) (lf 3227975)))) (node (node (node (lf 13490004101) (lf 9060122635) (lf 6051225687487578062860) (lf 13490004101)) (node (lf 30239724199971) (lf 8264916049926136627228) (lf 30239724199971) (lf 30239724199971)) (node (lf 110514274869385) (lf 1117002666804314164) (lf 110514274869385) (lf 110514274869385)) (node (lf 61030076801099) (lf 8412724220483030745172) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 1543675923) (lf 1026915279751708683) (lf 130851816718356) (lf 1543675923)) (node (lf 12819243183) (lf 8412670146501176623132) (lf 12819243183) (lf 12819243183)) (node (lf 6107619411) (lf 8265042165009354391606) (lf 6107619411) (lf 6107619411)) (node (lf 16712130791) (lf 1103490769752735756) (lf 16712130791) (lf 16712130791))) (node (node (lf 828750302433935496) (lf 100064887128118) (lf 12349374500) (lf 828750302433935496)) (node (lf 7010591510958326464662) (lf 105560230330408) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 66526963769429) (lf 1008922871206674490) (lf 66526963769429) (lf 66526963769429)) (node (lf 3162391) (lf 1103512761596231716) (lf 3162391) (lf 3162391))) (node (node (lf 53328528793629) (lf 1035937874518523976) (lf 7969876249829001691198) (lf 53328528793629)) (node (lf 15235375299) (lf 8412616112101741101100) (lf 15235375299) (lf 15235375299)) (node (lf 14967070935) (lf 9150566950839874437184) (lf 14967070935) (lf 14967070935)) (node (lf 3424597) (lf 7305586267904576503816) (lf 3424597) (lf 3424597)))))))
set_option maxRecDepth 524288 in
private def p36769 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd8499a446980da11a29bfc0f909e11f5640e87d48f1721d43c5537d873e2b129bdc08701c20b1401e809ca6f301ac18580daa6ef03fc09d53758056110a9b9c02b002a121c220537184ba49029b7c1e901b54db60168442a6d709041375369828e045a9b3c45d0ad1491604992448ee3019c0258082818f1dc4063534780c64d1a3f1c7e301411df6426877ca6cb036c07680f7039d4d8e3ee8754a5d74bac06352c985de4b223f7c8770fdd4d8604982fb01b5127e04a849ea6bf0cbc06d52ed818e4bb409e535d81f64c9a9adc0ed264f01ac9935359845e0f829abc30126a9098e13183a706394d5607d80da8f4b0d843d25353806602829a8c7590f611dbe063876f0eb201e23bac775018d4d3e02f813ca69b0ed4104476b8ed6031a42ec87910ba1b429a5c05f053600dc03a53498eb21ef297ac0e3053a0ba43d252d783a2033406c86a507761ac41e6833a8f4b017c97a881d0f4a0a04004800325ad4bd602f875d0f0e4bd2975d2eb05091f4e42687d2a68f040c0ed808b07360d840c893350f1b1e0c3c652df801e031c96f87408f6720743d952e181264b8299fc243267d4d1612182de8fcb1f5c3f2534387422afa3f1c7e3018d4d0602882cf048609a23b6c76d018d4c660499318a67f024c16582b6a67b4c0c104533b86e20f82984c05526114ce602f80dd013a01dc99bc7590ec94cd6081813a85570e6c155533389fe17ac2da533189f6147a997c08b05554cb61d38c40a6570e7c6e553299aa24c4e1d3839f18a135469898d50a64f0bf406d531fa63e3142992c3a318a14c8e1d08be4a6430bec15c531f873e319a98ec3a1074e35423e7c8790f9d1da63d9881d0ed14c6e07682d306652b361d08acca5fb023c07682d325f94c66124830305714c5e17e828e8f57215c3d55315a502183a989c3a118cd205643c8814a623183c940871690d721b443547738ee6031a3fec8790ff94c3e5b683a116a14c3611483e08ef31de443b8756a6172cac1d08b26a6130904134530794da4c161d08a70850f08ec32e82868f4321943d053038f2e1d664328758a5ff018c14e92fea603018406392ed02854bfe01a80748ec721dc3b152cd8da24b3441552fd80a202d23d7c8770f5d4bae97587a0a5f708a41f152e9818e027c3f1c76b10ea1d823cec0e1058a0c7a3a6c047009207323a4c7e5018e1d343ba473f8f3a1e9439f87490eaa1f8c97452f98ede031a974d2e900f11f7e43287dea5ef1e9440e87e2a5eb01d4000813a86430c8406352f381f2036a978c09d063a1eee3b188770f754bbe04a80da8e8f1d1c063478390ca1e0a976c78325d721943b747478e8e1dc2190c77306421efe3a487bea5d3001422a477f90ea1dfa963c075018e4b1c3aa478f861201ac1b8828e8f0b21343c747478e8e1e1409d52d3a5a61e72973c1db02754b961848384a5c721d43ce52e184860ae23eec8750fb94b7e43b876ca5bb1e4c10552db81ce082406392c70f25067e048819ea5b3033419947a38f0a21343d152d7827601d496ac77f25a721d43aa52d18f2a4b3e43b8778a59b21ec42d4273812609ca965c7490f49210643c884084e70c1415a426b84d6005c13941a38122068a964c23b0501068e08681a28f730c7406387b9258f21d43b552c580d60c24120828e90ab01ac184824105211d3e3a78854a4af01b492b52c3803200b41345255809a4952960c09103454afe3538734a57b1c3c1c5814f06960e0a95dc58325091f3637684290bc214c23a9c7530f990936125824d0dcd4a262f29288a5731ba42cf871aa56f14843a8c8030e2e1d4443852b5829e0e12959c6f10e254ac643487c190f21f02957c6f7089e1522956cbe107422f0a955c247005d1f2643d87c8a55304bc0e452a78dda140c2c785e3025e14ca952c3a717854a8e27d8520a543175c394529f8e021664949529d868209f41b2485f90be1b423ffc86d0ffd4a6e37e8734a53303e41f1529780aa09b294ac7fb102721ec40952938dd21c6a948c5490ff6201643d8804a5174a2c373528f87c24a36198832901b54a2e014802b0c6d4a2611280a903950ac618282b0a50f0c0c15952858e264a0e306928190d621b4412527f8ae649f627c851ea4f70054015843ca4eb0fdc24d44a1812a0fdc25047d190ea1f42231d26b24ea15a2230c06d08c61c2c23052798fc249de4268784a4eb1c1c9354247848a091c37345658e161594939c06d08c549c60368460a4df0254250526d8db61b842b3526b83da181a390c6ff0e4149a606580d50465499e34a8728a4cb1ba437e871ea4c7186427a526181b208ca92fc06701e6020a24dc095093515ae2b586dd0ac9497630e8728a4b7184c3945251812a0fc4928525980da11ec92bc3ef08c5495603380f5090e020a929c0670906118a928c4af0935493e2418460a49b120c27a524b8d2a492636b92478bca1ca2922c3070569490e2498686a4831c5431f923f90d220b643c882ca47b1b5c91dc6952473177439452378dca1b740f781f1070548d624985b89d2b139c06d4e818dc21b7433d867506160a3a73cce791d0215d474a4e798af215fc73c52338b061c62918c6f50e2d48be916839f07562b3a916cae5074a354a915c5070a1200ba914c5eb09fe16ca913d2270af215ec6e252279b82160c6f6522584fa0a82911c44f08e9) (ReplayFast.packedGroup 6 0x51ee2198652a8f31c3c0a78382a8ef08a41ef54758c5e1932a39c8370fe551c6411860ca8df1c3c0a7858f0acd51b6318802ea8d721a438b54698dd6425aa33c823104a1ff443585210d8e1c5aa32c6310c5e00baa31c57f0a4204640e7946183fa1842a2fc5050b914d7e193935ea8bb1aaca2642278d56036a10bc227042e036aa2dc12f0a65516618686ae93830cb41f0494992920e844e054578fee2062a2ac08d010e12a2a29c08d0116512aa28c86b1085513e999881710d61c5aa26c4eb01b5512e3138688a89313ec2dc54478e0e1cea003d2f9000e0a0aa22c08d09a21daaa21c08f01d6036aa20c01504d14a262f2928901b650fe04781caa87b175c2e7543b87de11f4938543984124efc04e543780a602daa1ac05504dd4f5607c93d4a8671154a18d36300f150be0f692f2a85b00ec03080df2852217ca15c77f0ec150a60d8809ca84f1bac13751d58bbe073a8e8d1d523b211cc8e851d588de11c48ea5425808e02daa11c3010d7e1abaa10c50b0b91507e0f7810d0335507634a84caa8371c1c39a541985fe4f4419b5417813a4efc1055415879e075c99e541383c20d8409d54118a16174c2fa85c8a81f041c0f381b903354e3e177823b271d50360cd819f022a1722a05c61b0e51502631b86e6a80f1784a02c6ed0e51500e04781cca8030a6c96453ff8bc61ca29fec7090e650fe61fd83f90dcd1e8e1b093350f460a029fdc4c3038602da9fcc36101fe4b243d1813aa7ef4ce421e53f58902119a9f9c83b102e16ca9f8c2ff01ee0f5c19953ef89f616ca9f6c2bb04d54fae1808734a7d308dc9a592d305014f9e03481f501b54f9638385fb0e6d4f8e03b93e1a66e027a96ec77f25b94f7e3048606a6df01a49b753dd8946027a9edc6c10e514f6607b84ef09e21b0492e53d7a4ba13ba9eac61904654f4e0fc83caa7a31a3439453cf8d1e0b829e6c2ff03f24d529c2c1f927094f2e3cc8744a793162c28187cca78f0f9c22953c5820a05529e1c1f500d24e129e0c20b013e4efe3b18794a77b048c9ddc77b0ec94e461619390a6ef1d643bd878326ee01da9dcc5e10a654ede0198074a76b00b413753b3848e09ba9d8c13d24ee1d129d7c0ef038a130c05b53ad87de10f29d5c02d087d4ea63748728a74f14740924193827a1e340c9539da73a0f2a3bec77d0e894e961f78468a7470b6439453a1848e09c29cfd2d325914e761868732a7371c1c399480990121b429ccc8130b654e5e08181d30eca1d9c3c18799027608241ad83cd07954bc604e92f10ec94e5607784c101714e4e1f78440a72300f411c938f813a1da41565377824a15cc09e5351a6a201e29a9c1c30e514d3e2ee8232a6730fd41f986e6a5ef4b549c552f58e0e17ec39952f18eb201d2975c2e90532219296bc5e303952196070803d058a219243dc0f909dd21e627d8877881e147a1c3c3a102450dfe1bf86df070d21d697b845490db135c96b4865810e4bc23f1c0870fc5218e03192ea8e7f019439f45658aca159a155c08b05550a1e032828690c3021c99c485f83aa4dda42bc06d26a9213e0ea934e909b075497a484b810e4d4a422c05504d101e602f807880eb017c03a407b80be01ea03bc05f00ed064604481908503018c14040a1810e0282051c08701450ab604582ac832702240c9445780ca115a22ac06508a90276043809c892f023424b445380ca114a22cc06508b10a0e0318282850b018c142414380c2050a09ec061027904fe030813e828301840a0413b80c204ea24ac08d0929027e043809e8b2b1ba42ca483b90da217a417c86d1075201e43688068f9721b43e5482990da20ba3fac8790fe91d0e4328742901b2194406477b90ca1dea3b5c8750ed51cf643a873c8fdb21d442547d990ea1fb23e3c7d90f8d1ede3ec87b68f5b1f643d648279052209a40dc829103520264148808900720a440147f990521fe23f5c8290fd520fe42b8844907b215c41e47f790ae1fda3f4c8570fd120c642b88308e9721ec3a5483790f620fa40fc87b106d1f5e3eb881e90231f5c408481d903a213a407c84d101d1e6642687988e8321dc3a047db90ee1f6a3cdc8770f351b4643186d090b72184368474b90b61b42007c74b001d1d163a2800e8e871d0c00747418e82003a39ec73d001d4cf6071805f26794e3618282b8a593018c964538b82064b9e03092e6a5ff074c97f531780d64c5a95cc6ff25714a1e04992868563024c15847218dd21c82927c06d249d493607a924ca4c703e493140bd811e02f205cc08f0171193e375864e851f01ac147449d812a127214bc06b052d0a4e0358292852301ac148429580d60a5215cc09305710ace04982b2856b024c15a42b781260ada299c6ed0a6505560348154816f023c05b40b5811e02d205dc08f01751936375864c8cab1bac32a46518dd61942329c6eb0ca514e637685388a6b1bb429a45318dda14c229bc6ed0a6d020e03380828e3b1ba438e471f8dd21c7a0cec0910339066e048819a834302440d0446580da1192233c06d08cd4c860499320a7131bfc949538787ee49c292fc04b24bd4e1618680daa67b4cf403a5383857609a297fc0890202069c0c850df81ca4bfa84bc6910e511c6e34a82dc8b2b1654380871aa0ef425c0d481a720ed425e84b81ad21bd4e0617580e7079e0c7299ac1dd00c6)) (q (ReplayFast.packedGroup 6 0x503ca47555b83d65362a9cc4132919525e39393758396072402780b8a2f718b432651678ff220ca526c627292e1a0a525c627105620dc34149bd8d3618a434149838d2a02cc16f497f884210c40174915802a4dd2472c59d291d238e18886b491c3034c012828f2a4a21cc3e388e1130623944668a4c91c3549443987c7122a238406988e30d5e1a6c8fd4915aa4a21cc3e380d3012a024c48a91bf23ea1abc525868123f52456069952510e61f1c35780d3004a0a3c466891523f525964148852922b1a6c4bf48cd84fa467235bd52510e6271c3e38095011e024c48a896505b60b841888693119a27144de862704ba18fc8bd9167105a1a0442886b692cb259448a834104aa556c4e686f50e2a0ebc43488a10f8254e4aaec11906b1556e3e395598dfa1c72a9cc08f012208840e35525aa4a54e447a5557aa4e26c2aaad1bf216a0afc8e752bf8e0a4afaaa9c095012217642e655518dfe1c72aa7c025051d55361a786e6aa4b0e8ca92554b8a0617ec3838566aa9308bc1f155478d321ce2aa2c6d12a87200c28f553d8d161ca2a89c4932451420e2cb8566921b174c84147c78722544ca9e890d0f8d432e8658299218924364869525874223ba486c90d2a0a549418886f5292b1c54a4a886eaa83023c0098093004a09bc170552590e60e844ac5505811e024c16f82db0d265452864c59b0a6121ce0478093065a43223e3c3912a262594a9e88f50f8e541445047c7aa4a0954aa08119122a0d041ac87c710e654daaa0c08f012602440e381cd07b254fe39382deaa7b0e8ca9c553b811e02442f1812f039954d604780912a6954e61d68914aa6f1bd438a50d98e164d9a3b9c5db0b1251f2352c4d10d4a20743b9506fa1aa06a483750918c4e18fa841c095012217dc2e650738126420c83981a9035a4362839d083011e024c83981a7212154d62ef8229039554ce349826eaa63124c341552f892616caa96c58d0e024a4aa93c09501221754a935513aa262732a95c627055254a62498688aa4f14142e75525811e024c04882db05c20f64a91c72703955486009951f804a09a2a8ec13506cd546e0478013012600943949127a84e0b82864c68f05bd420e04780930122420c89381b12191546616f80d301920ceaa8bc2e12a2b004c012826e8ea71d4c38a5511812a0244a86c50b0bfe17428f0c6f523c1542e11791baa3c30d9c38b87538ea621ca8e1d25f07c546f627d8521100621c491851bb8bf6188200dc01b2a220e9489dc3a1113144c604a80910a16173a4bbc033125b01dc99b884a8037544401180d102aa542ca8a950d12ee543401180d12a160554953951101a6006c04780910796088494489db03961764496490d87422432496c3a1125a249c49f89390afe254c04a80930122124c8e18399227525de4bb89e384420f7a4bbd1bd254e024c04889db12ee46ec1cc913093b7023c04885df0446072a4bbc9770afe276c1da896c92ef278c1da8976a37b024c0489133237a0e6c8f05515811e02440b0815b038d543601180d12a160554a88951504420584a86839f13d5545601180d12a1605540478091038e056ca8695138742257aa88c02301a20554a8288a12a1654440ad95132a1a2732a89d5051142008c068951102ae04640aa92a71342259404780910dea072c2ec85df136226e427d857f256d5446a8288a1011e02440e382212a1f263c1d38914aa1b1c0438f550b811e02440ae8163038d542606980c9066d541e38085990e3d54161d78914aa0706b484c5501860609241484b9585fa53f25c5c05301712e165ca8b8b08222e12a7fc24f04a21b9aa7ec241052153ee06684f2a9f303ec27954f780c608dc39e44598cba1162a7ac10325d953ce24e926f0bae5292a78c08d099e1daaa77c0e101ce3f82a76c1f1033553ae07b94e983d6036aa73c0f729cb07b406d54e383d60bfc1eb83caa9c3189c92054df89f616d2503c64313fb48fc38a436b80d20daa4f6c9fd13da104c50349fd882e103c4fe54dd8d6a536e3a7886e902318943148d348cd320443af436b80da15aa1b1c3630d920daa1fdc55307f61ccc33492728ed30afc04e8769265d4f7606e803327aa186427781a527b94e9e02193a68d471a0435154d981260c1406d54d7853a4292a6ac309051d1de6239851d00ee1de409254d3898a02e434784f2a9a31314a4954cf8e821d5a976c06125d91e360ed81910f1a04f2a66c059005d532e31994c98e1a1b9aa63c32b0d2a02ac16f54c585ce08e415e82aca98707bc0868154a983154c23354bf83e20c141e55467a8ce1832a5ec2d7067b03b405c4335867a033c19a54bb8bca02cc0e754b98c42169c27854b7a79a0f8aa59c391296552d61c885a324c9526611785db293152ce2d49264a9632b041d58d44a95f07f430754ad8c4a18faa55c4f90ae21482a54c81f1055529e2ed8530a94b142c2e554a3820e066a3e6c5050f9952862828530a93f03bc279549d87221c7aa4dc3f724e5526631083e3279a0f7aa4bc63d1052210a222d473095510ee21d8019088952563a786b8a92703bc05c549180a612ec1f8843ca91f17542828532a91b1ff4416863d0d96147aa45c6eb0e5152262828536a90f053c387856ca90b1c3c1c15483885a52062818534a8ff10b429c43f38dc2193c326805907e610f2a3ec5030a65) (q (ReplayFast.packedGroup 6 0x28642c095b728ce08045208a190b0224ec2358021002243f4220843d0dd61a444c550fd88de483249dd4670402290446d88ab1432160449d8175277524ee03692189157519c46d812f11560ebc49d48db8cfa11ac06595bb08de11c4ad190fb21ea43f430a95a6847f0a7446d423d847e08f43a555bd8e2656b63a58866a8cf1824a3395ad2b77019c7fe55ad8c1256b2adcc27d11cd56b610095ad28ce019c82b817528ce56de0339068ab6b18b432755b3803a00442f085e5026556c637086db0ad127c64f890388f4b0bd43d255afa5c60a0aad6c5830afa288409795ab92b656a61d788b8ab4311ac06589b509e9566e4ff8728a8cf56a4a3395ab0402566c2b795a0ab5756a4a33846f08e256ac0ba920cab5711c423594672b5205d406584ef097a27fc7ea8728ab5311ac065867d08de568c87a95a789de27fc4c5467d80da43e233cc67d0db619e2ad2c5e128f9568e01080110dda1bac2208f1aa8cf43bca33816f08d6032c03695a31f5e47b423784ef13fe262c8f355a3840256862c1857d0aee28847fa8a34ab3f47dc23891f0a8cf01a4033818728ce11ac100806d0b5a14b4aced1eb08de47c2a33c56f0b1e4eec237846b019613d4277946700d646748f58fb3053a12f49ed91cea8cf0804473946711a94eee03691f0a257021c019809f0eca1d843ac87830ed601d413d813aa12b06c49dd5087a10e44ac0d69094a10f06c40d39086941b1bac39486910d16283246ec70b11b9566e03681752431566601080110d1a1a2c21f49b58e0a26d2acbd3150e3156561f58494a9eb076ca7a52ff81aa0074923819c870f13ec28f87fb102616d40d3838725fd400e099817e9feb1c1ca514ff38baa1ca27eecfdf1fea3f740d48ff29fbf3f7c7f081ad20053f7e0d881a71fbd4eee04f93bb0249564e346849ca86700340019432ab231a2c326558f883a1f6c3ab558d8c4a18f2957c4f9255d562e19683e29327247c1d08992a5434a8446a55898e060e3438e558784de56163498728aaf30d04abc501984ba4062ac1d0312323458414f91908403080491749fb93f615c42be89f693f727ec2b98a26ab0315dc2be88d729462352abfc2990536412aabed349063d55e631294ad0df24b32a51c06d00d2140c2b452a1943e09f44b5522f8dfa4a4a8b6c06d243545564ee83a7125d4546516896f04fa235a6f3c0cb09de4a844ffc0cb09ea1a3427749f1853241324f2c011003e1a4434a827093a30d848aa49b580da01ac353867c931712f439449758c0e1cda47ec3a1133923aeabc88eb04b2097447e49678bb21ca2468c9b5074224ea442c3a113150ede14e829b22d9080637e871d0b32168c2d586fd0ade032c036806b07220e3c0ba817b11a227940358067040227fc51f8a1f145a25f427c86fb0c1a208c41287fd100e147c2a4846f20710806036806b00d2259c4fb8a27110a25bc4ee892f0df20d048a6910b2352439c3068207040203fc226882525da1f2c1db836492cf25d44fd89f112ce18324bac06d00d6113c8d4496789f2209440392af13a20e9c48f48df8d261952468c8d11bce237c13e896712ea25bc410896a9bcf032c036806b13cb19f435384f491bf27941d3894691bb01b40358d3a91a301b403588db11ae234446a84f90c1a208c41287fd100e49fc957841311be237469dc62d0cf5345e036806720a20a748e448098dee2024957482189f24abc306880510413436035806907820dfa682c70f07f11cfe39f828295e71b843728252957317640e7481d87ce11b422947f1961215e458a47b385ee0a0a3c8d151053a45323c2c3f109351da638487348b87170c96046a18bfe4b0224bc24d051d002624b86a1103a1fc2000c39b057e1e140c8800100121da23c2c7910f0a1ecc3b382ab000602723b4c2e70ed1050e0ed8103028528ce1ff86e693d306f4a51419383b6040c0d38192930303a404148b78dea28cc2fd88b71302354c4f3c3a718a52606ab18cee916f28cc9f286f5074a22dc2ef8ab9078248ba45bc3a5073e22dc1d08a330bf64bd49f286f513ce31a41869563078a2604aa549e7873e28cc9f286f513ce34341e08dda93cf1bd451993e5073e348c68b83a5116e4bd418685fb0d8e1b144f388430ffe2bcc0f589e91a0a34b62c0887693d316441b58e94916f27a4a9a88b69a0b34141e08dcc95e718842b7859109e203bc5794d179a2e0f046f34af38a3e14842078119039e2bca4f3d2f50d3217ec69689e72ac654c469d554b89c2036aa08c1cb23aa3a8608392c09c170ffc24e4d238b121dcc8dd81572a9528ce37986ef0dea1bc45198df3073e364a67ac83f103128ce6918ea10782558c2fe87350d5a28cc51880db04620e2c1ef49e79a5a4f9497a830d0d32279c4f48cf50792036c7058683092613846ed4d2da5ea1a649f28d2d078237f4a08957d1c1534b697a86991a5a504469d957d891e1a0aabdc06900ce08bc0c05579aaf2237412c8940aaf3098412d88c4aaef01ac148802501b555d6434882d0c7955ce35395718e0a1ccaab7c5030e1e1b9aab6c469091955ae283843eaad31b341ac556788265596313863ca107053c38790832ac1558e38483c10e6d558628585c9293615b2958c4110c791b2636488310c7e1b14366871525620d62364c7c310de0d643648714aabf141430c861f0b96) (ReplayFast.packedGroup 6 0x354065806d003a3d2c27789ff094645c490692150e5217842f285d7097a0674843887d114e42dc20291370eca47bc85e513781c600d4036806900ba1d6403a911d222f1e0c07f885f04f21d0a85bc0d701aa01b403490b7222e44dc8f780ff272e1d948fe87832825485608c846b00da01a43758725143a3cdc7de8eff039e03fc0d89095082622ba906c0cb08d627fc277806d09863f2c394517180da01ac8d450a1853645c27a5c67d047e48343cb90a11e961d64071803500da11ac0358069242a44147c380ff26ee407c8d2521581c6019c08c846b00d24d2c9058181203f186c80f520b80da004400f94271eed428633e823f006a1e543b1811900da01ac034806700ba4754905887d030215bc2ce85930b52229c45488b909f21bcc389886f10ce1fa440284750a9a103c20280ff23de1d0411e90a0a41b182433e80e30416482e036823f0cfa3d2c0d890bc9e97069c0d2806d08d60354065801d002202dc2ee84c11e9606749058fbd203d482e0658011016e12d42ee806d08e6482c36b8fc70c2a1722905c0cb002202dc2ee846b203d3d2e036846b1e96407a8f7c1b123dd08ee045823b0e81481e01d91ef81be027a8f4c70f0711479e50c85831441479601d81ad024927b601080110bb627b28ecc5dd27a147460d893c0a23700ec06f9094a227019c0348180a1ef1b8429b467d80ce01b4831423f847e19f4889806721ed444e33e806720ad407e39480cb098a407c278477583fa019c02e903d0eea53bc06f8fe4a07b0ba481e511189a6076430487d70be543e623580cb09e21a2c4e4c46b139143de0ba8ffca177536c359503d85de40f27fbc06900ce400245ec361109919f685d88bd1fee19f245ec8bd00da5672879c2c5014143c630f89fea1db21bc38c50bb88de22f411f806d2b3a05d487a504f887a1674277501185ee1f8a7fdc23705013fde0ba823e9a2f11ac7fb861b1a2d3fde23580cb09de12f468b48bd88d622f468bd3e9140b287439448bd88d608fc01080110a5622ae25e843c847f11ac0658021002208fc45588bd140a12f421e85db09dd28160368067140a414423991e4940b11c4236904e917b22ac11f846b00da019c876905323da281423791e6915708fc2358021003a004445585dd0bbe176c21e88bd0266345a46bc6f30e2d22f600e8011026601b403388bd1ff211cc87848bd88e211b47fb48ab847e22ac2f4836b08d6032c034806709de12f42f085e511ae345c45e8181072249a268bc06d00ce3fec87b846f21e5235e11f846b019656cc27748bd88d627ec8f78a10847f01a4808823f08e2447c45588bd202208fc2388d170bd20dac46b91de9a2f01ac8d7423f80da01ac8d4806d00d2447445e901108d601b411f91d11f3e519a11fd011053a22ac45e8d17047e17a41b591e900da482c87b423f8bd20dac11f806b00d242ec8ef91af11ae447a85dc5e906d608fc23580cb09de01b4035806900ba476488d91a513ca03940f1829d05d212bc2609215217653c4019875500e908fe0368471047e289c30590f902da456211fc47100da01ac034853f0aee443c11f91049a2f404403688bd115617a41b5806b00d2345c8f691132332472c46bc547053a235a68bc06d115617a41b5806b00d211c488891971a2e47a629f88d6a023019c82b9207115617a41b5920d2b6e05b48f4806d00d2019c80854699dc61ca2906c8ab240e17a4905c16d0c41481e235806d00ce482a45ec46b00da019c45e920724173fe47648ffb08da519c7fb5207917a11ac33e846f08e2568ca3390f2a0233ffc808853f0c16289a8f4c0670a7a289c3059016917b11ac065806d00d2019c45e920720a2414c76c846d27b6413c8f484f4a40f01b4acf51e9a7d249740c348bd917a22aa8b6c3af115127969038473243122f6235806d117a28744f2893b91b63f1c2398fbc91b711bc238920c917b17a4235872902da18844ff48ab88d6236c455893b117a45b4237847128d247a4309920aa8d322f48b6893b08d611bc23894692b3328747df546988e211bc235872927d248328b6c93b00da486445e8473115645b4309846b00da481c7e594678e524fa606584bf2b3213c29ddc29b27d147be2bd8573144147a601080110a5e27b62ee843c917b22ac49d89ed117a56dc8f4846b143a032c278959924b547a60368067208f4eec831501f8022524c7f4c68f0e5122f6455893b13da47bc45e89e580da019c7718edf08da3b7245ec06720d2279426f946724b6019c036901f00d640c406b80cb003e1a54262833705663fa482391e9053222f2a33c067277711b483049e58022007c4f2942724b547be45589ed08d612fc50e925aa3d30afc162901aa0ab0b0c81e4a1d8042004437686eb088128160108011097a14bc21e49ed80ce41aa49dc8ab11b6019c49d861502ea41524e4c9ed140a104450e498b8742272249dc8ab11b624ec237806d0c2a262a49dc8ab11b6185449d498b82ea47ba49dc46b0c36167449d817523d124ee0108011088251a421e48aba8ce0804520893b115615bc4c58a3f089e1bc4513871310d21ff49dd846f0ade163cad353bb91564eec46d55a78a4a28624c5c8ab11b6262c9ddc06702ea415a4c5c20108d601b4010801102ea567429685ad11ba1102455c8ab13153fd62278ff5144d262ea3382011482)))) (q (q (ReplayFast.packedGroup 6 0x78c80a47759bce1ca406b8067003e3d2c251941d0566405c035806720720fac266806700ba09fc3ba8fef0a8e44427c6c06b00ce0174817900f04fe3f9a7a5c06721f241826f3c0670e461bac76e84cb1391220e26680ff08d601ac03388830c2a407c7728ecf1da63b5c68bc1e30a8e039c17492ec910711ac06584ef13fe130c4414a3f80ce405a441c0671dce1ca2440ca3f011a019c44084c3096a13147708728910311ac065806709de22042ce901f1106103c76e4a3f810e019c7f8476d8f021db4225813c8893001c2f882770cfa112411f4a0d8362213e06f9438889305ec23580cb00da01ac0338ee708921b0435f867920da213c30d8de709de4bfc2f284c31fbe22c432e9038909f019c773877ba7b6112623580cb09e213d413d861b24cd09ee06b80cb066d09e630d948a800f001c33e846f0be209dc0bd8d1722ad02d606580210022413a003c67d08de08fc2f880ff08d6032c02e80e303aa02d430d84ef09ea128c25e84c309622834003884f215e474c0d884cd225502d633e846f047e17c4235805d04f6001c05a89ff04f21d1c7e1872884f311ac06584ef094613d402e800701c611bc01a80ff0ef6213c8578279089245ba427c1d501c603fc35f90b9242606c426a912a8ef711ac50e959a816b0754071803501fe008400886090c2a167405a877b087a128c26f91d1109e21f4860484f81c6035c06587830f2e083c1e6833b21651dee0ea80ff0ef61e0c3cb820b036242e205ac60903aa038c06b80cb00221d1c3bd878324ee1e5c3ad820b041e4d2c0d283cd016e02d426f833b1f3a4e8c8b7477b90fa48423a3ca1d0e8d09ee0ea80e30cfa11bc11f80350be203fc235806b0ef618542ce884f04f621f47c68747234109ee30480e3019601ac00887830f2e082c0d2827b016d213e2f886150c12075411f80ff0cfa01ac427909f234206c496e887c909f17c430a823f0cfa11ac0358021002210f425180ff214a46cc8f7942b10f91dee07180350ade03fc065806b09de128c4278a0d095e42948d58387a3de425426683eb0eca1d843bd87830f161f6443e83870929283603591a2909f032c277806b04f713048d1400783aa038c07f90df053a0ba43aa87590efe4b8c427844f0896001a13cc1b1010e038c01a805d0022007c506807504f21e043b19383013909e60ea80e3006a03fc42f884f04f609e4223844b25bd28360d881d501c600d43ab875b0ec61e644fdc09d07520822224c087046e11249a58447299d112611b829b010e03749a587550efe4b8ca7b813d0892030c14141938b62064a46ac92f089e251a444c8d51112047c46245f1847e046403480670be2060230ec1b1034e422a2f8c61d0be2236c33e461d93f61874235867d0be211c4237959928cd27ee33e827713f628342f4854706d628d41c89154941b19f44fd85f1047e09dc08c806900ce0604100846b08e211bcacc80cb09de27fc394806b23fa12f41ea838b233e47fc1b0898493f719f44fd85f108d6032c277847121fa12f427a86b10946008400895a1147e3fd4506844093f719f42f884710e3221c4413823f023227b6034806728c206022f8c23f0be219f42a08277023227b44fd86192af6088c1b589dd075622a24fdc46b019601ac0338011003e13bc7a589fb144e28442c185e10a6628d429c86dd071e4e24219892f04de56048a8901914553d2e03680690ad656942f4820123ce15f42c08a4093db046488945f1847e046403480670302019c771806b206a09dc33e823f08d6032c2f884ef13fe27b41ea90590e520d841c582210bc225ac44d811f121127b6033867d019608fc2f8846b09de47f44ff94688be303fc06a80cb00ce007400886090c320dac83381e309a6151c43e878904461f5c45485f10b5e067480281ad0b623fb483284b5016d09de033827720ad09fe01d808701fe07548f780df0eca1d843c187430ed609fc09d4747a7d2032c26084ef13da1ca213bc46b019601b413b80dd01c65674acf90b522a6130430f84ee84ef01b4ace846b143a032c03680210022567c13b91f5095e413a13bc67d1e9608fc035919d21be473c9a5917f00d2445407f806d2b3e00d403a846b00ba023426683eb04ee1e04a0991e30e8e454c42f81d5222e09ec97c47478196187c1eb84ef09ea47f49ed427780d24454035919d01ae032c02e8741047609e413b91bf0e8e0b2c0ea81e10666454c1eb91e29e9719f411f803508d6035c065806d00d601a402e801f0eae1d8cace959f233a445485b861f01fe13bc25184af098247d485a83eb014208ec15d82b3237d21f60f18547027919f6036867d10fa567468b823f00d221f40338119030921f643e867d00da43c48ed926908d644dc50e887d047e19f47a5806d08d6032c8b8921527ad3d2e7a580ff01ca046423580d5019601b4035805d217a49448d4921705d2437c3aa87570efe1d8ca09920307aa4f749a7921aa4a3008400884af24a2523c21e534f83c653c2934c17b10f94836162809ca26f21f433e806d02f62792878d0f1226e4832878c46b21e24856235806d27d22792906c46b27b20f648fe87288f4b07843d251fd81aa032c2f2934ea2e313044f2513780da3f2a43ec87d00da456285bc23f023201a4033817e90fb21f40ea8f4b80d201b488e487d8cfa08fc071803508d6) (ReplayFast.packedGroup 6 0x7cc350506581c6082a82fc1e127f11e8e17a87a2a02b03dc80a4f358de63cd282ec10123c9279601e90f291b7236c4f2504f8bb6557a824c6ed2add406607794d288b3135422c4a0b85fe53aa504c5932a151e36081878c930300eca1442ab85e20aaa143c2f3050d2186019886092af176c864424b8496406211dc1f3047524f601d91ee924b07b49ea490381d64fea42fc06110bd212e06e884a8b8707cc2e148ff808e260247cc3912a0d234e02793ae917f18a4344473f8cba1cfa424c30701b5206e09785368fe70e9c1d0898c89570b2425583a113851f3e117862089570e841d684ab0d2623ca343c86b0e2912ae1d084ab011a021c04586870d12211c3fc84a88d0f189c4dd45b984820a3a255c4ab0d261a442dc44ab8956282434a83ad11fd16e61d688f889570eb425586951416514c313884310520e7446944ab9206514c3138843105222fc1cec25d0c7d0b261ce8957059216e44928695095516e63438943011a021c25487f3106e514c4a844ab91da0c54463439d8e4e022404680870d1a1a2c4a889251286514c42387f9103612ac2018411082e248449587cf127a0e7449b85b9245213dc49887b78b1614c21cec72712a21a2c4a19453108e1fe404680870d1a249425584111242105c4958403108621ac28285310ade167c2c5895d11ae24c2164c08701160e744ab868f0d1623b44a8894328a621243db82c904b6231a42cc7f910b11f3e044808d0806105c495859b209214c21cec9510f9e0e744a447cf8f9e2104428869b0d69412627b85050b7224da1cec7cf108620a41ce895d209e23b4349869512862494313863d0822105c49092b912551f3ea2989430d0f1a4c82788ec873b0224046808b20ba412434386992082242c37a871510d21f3c4a8869b0d12252436687050e6a0ecc1ce89128d0f0234045868712a14126421886b20921c5437a890aa0bb0224046891b12a241744218847108221ac40d88510e2a1ad436386ef0de61a6449887330bfe17a42dd8936a0bb514c4a18693075223b2827c3a31225412642088510d6a411634c904187821da2819c5970ad540be12d94aca0530bf414a47a9905a1ea2093c51d024d407e014801504dd40661b68292a02b0f64119501384820a4a807d4510e2d401635c94db0e313fde37283849feb4b5403b4fef87ce115a7f6c0ef01753fae15e93809fcf0c1c357473fa8661cfa7f2c7070a1617fc2b14fe18bfe52927efc05502652b5ea58839f074a2b5a7c6c7fd0a413d2e8fa91fb0d0246fa79ac57509f215326f3c3af07622f2a30ec61d2a0644ba68bc5db0a652e0e386862d0ce928fe20b84131705289e85c9061110300cc44045c3822a170a50cc0e92849281631a802e93ff33344e4c3a11b6523761f7927091070924943488181ba4bc23d9c1f106e604340aa81692582142c35087070ac51dee8c8829d21411dd69fe83ca8edb1db43ba8a6d04ba2a023bac25904b62a723b6ca5314ce098452a474986661a3c19d47478bbe3fa233ec2fd0521186e044810303b64b7a0efc08900ca14f40ef8749103917c637886252aea1c52224c449143215e450844498afe15d45134447ab5a1c521c3c65d0f65001e034867d000e0e1c7fb8471223d0e1e22480070cfa11ac1c3846f088e17c4acd8069097a44622f8c46b019613ba25cc5e5039d12de0d8920c8893001c33e846b070e11bc223861b00d21ca49f49118888f01a450e8f34870f001c7fb427f8bc214da13bc6d70da615b211fc1bb016d080634886eb247103163fe88230c2102d601d91d0800f17c411f82770cfa001c100827f088e11ac201817b016a128c01d856f01fe01ac03380c5201640cc06f8386818b019c02e90170076021c07f81d501be03148f7444782f603fc23580d500d6019c02e8747016a3fac7f08fe30946023426683eb03aa111c7f280e705d21dd43b6853b0a8e1fbc7f784950c2a16bc303444788d602d425e8a1d0ef509fe010849d040212dc25c8448818b1d943b187830eda04f4062844704fd11262358a05040108ee2e2819c8403001c2f8827702f608fc07f867d08d6032c035806700ba11244408201147e075411d84ef094612d4441902f208a3f9c17480e70362481c3b1876c910711ac06584ef096a128c0ea80ff00ce01741f3804311060314060876d0ec647bc7f84883819613bc25a80671fe2032c27784a300d6019c02e827f20710b3e2b685ac847705ec4408a3f01fe182430a859d04760f9c02182cf13921bac87c940a859f075403384a3096a0b3c06084d323a23fba167c06b00ce0174167902904fe3f92167c1d501fe01ac03380e723a23f8c68b8fee847707540358067205e411482f82e901ce151c26992ec840319f42f880071102112413b817b047e03fc06b806b00ce017400f8201202640cc82e904903aa0f9c02180e705d21db43b18741047608dc820902105660aec16794291fd51dd60ea80e725d908f61348652840319f41f584cd04ee17c40038881089205ec11f846b0196019c441877509de27fc25184cb1f1a1c942f285d70bc2010c97f8fdf114e146c20988af147e08f42cc82010a8e22a211ec1d5000e17c42b7823f01fe11ac035806700ba16b445c853b11ba1c6409e88b110ce1e0437887630e8247bc11e8fe28eeb22040bd80670c3618542ce877503aa)) (q (ReplayFast.packedGroup 6 0xd92718ce311bc53a5e5dd83a918b539167228c7f198a15f46504e459c8a43042c18c6e9c8b31d42c08c969c63160c6df4e279a26160467f4e1b9c3638c4a0b96a89c37386c7138e449c3739cc741857b1c35389e2ba85811c4d391672285731d2d5aa673d85771c455a9e2d1922ead4b15e463855d3a66617acae95639ac722ee2b51c6290d361a12b50c6f50de630bab4fcbbd07523172b4ecb4107522c9ab4dc1eb03915a6628195dca8070244a015697843e073c0748180ad2b0bd49dd569389265a22968d26f0995082e09292d1041554f6375953cad231a44326568f87e21272b46c3ad18455a2e1c89264acb3178cb2c56898bd6574c91456878bc604bc2d08538ad0b08941f05683825e595a293c6dd0a4e4a4ab40c18b246959fe938867aaa071a44a81567d8d2210cc326567b848e09a2b3cc3ad074e2fc2b2cc5a32cb159de0fe81c88fff147c3ff8852aceb1a449235673900e205a364c1190d912fd61d38bf4acb304bc29c560facb2583c5504b3384c20974599567185fa1b0a75fc6291d7d5926b248c6aacdf098412e8b3a9037178c40d566d875a2faab35c56f0e31379e6f38aa4acd30ebc5195667a47e1c4ab32c68b22f5598e38586e6974b09645d256618b4214ca11ec68b0479597e1d68c0c93fb27f4ab25625ac4a2f1ab2ed5432ac9587e20995672a87550c419560b89f63a4627c8e9094e729ccb05961e94e70e9c1d78a7295030ebc540565b875a303aaedd5db0e2559661d683af1509595e11081ceac970e9cb25565580b21102b29c3ad14f9591eb238c60aca30d04ade4c15875a3052b27c4172919593612d9240ac970eb45fb564987522f2ab23c3a91781591662f83a9177d590e1d38df6ac831b4c36a8674ac7f2eec1d88a94ac7b005c98b563b87622a2ab1cc3a918b158de1d88a9cac6b207c433466786be199ab19c6250de24902b18c3410df21d2ab17c6f1186d58b62bf8cbeac571954327843728d958a661083ad19ad589e1d38a9c97e70eb45f956258752319ab11c70f029e159ab10c6fd0e6529ce1d68a72ac3f29b41d48a8eac3b1ccc34c8682ac371bc438a5619ac262a52519c3ad15110ff61fe8a32ac2f15d42bf8e92847b00b400c823cac2b03ec199560b8756582ab09c3ad14f158461d383ad17d92a061d68a80ac1f0ec45e34bf5875a2fd2b06c6dd0b95582e1d88bb4847b0ffc1f8823cac13014405b56078afe2acab02c2df2c070144afd5601874e2a6aaffc3ab2bfb0ebc63055fb81de02daafccca1075e2c12afbc3a715c157d61d38ddcabe72a4c1d58c58a9df53bc24e55f1875e2bfaaf7c7090e6d57b612e8a5aabd73acc2b88e9eabd3105c93e55e78e1619d2af2c3f70939578e2ba8b06abc313ec22355df912e227e1d783a1113d225e44b83a51225577638386e6abb721a440a9228abb30e84568509fa13e0ebc9a154cf874a2a42573cae7299d575e2f592baa14342841d383a11a81354e1d08d52abab08a42ab55d3902a51c2ae8c0f50105573e27d80b32b9b15fca318718ab970e7c62755c99896571e1cf8c60ab8b0e846c355c3874e57061d08d4a9aab0e846aa55bf874e56ee1d08d48ab6f31241cf8c5e9b3b0e846ce55b384420f82ad3c18b0395568e1d38e08ab430d041ac44dd89ba036aacfc50d005d56761d38de4ab37084c06d55998d8a1c4aa31c5e510d221c43fe882728c5111e31486f1088d56062919575900620caa77c3ff29dd094612882430c9d403e378900f137955be54f83ab18c9557e0a7856a9c8715fc2c08e42aa171b8436d8562aa0710ac8bd54f183de04340ce54ef87e21932a75c6cf0a41536e2018652a9a703e427a4ae7875e0e9c57354cf954a0eac6354b25875e2c92591c3af164552c643487148d0f1a1c421546990d21c628d0c62d2341519e420946190a21acaa28c627073950e603f805aa86703ec19d51a18dfe19d2571cae3234150a610c83dea84b0e441f154178af2160c70b54118a1e1b9a9fec05904dd4fee1d78adea7f316ac94953dd8c4e4dc29ecc39302fd4f5e00c826ea7ab079c1f053c188ba3f929d7c7510a494e5e2bf8524a70709743645377803e035c15c534f86560b8a97fd2ff07420e9c6a252ff988a0e7c62d52f18c224a0438c52dd889e197a96ac83b10861a2295cc41324fd42de88890b6a50f10ac3295269900621c4959525195460eac6345217886e48561338652a41b079c06d5207875e0e9c56e51ff875e2b1a8fec38b06fd47be003891ea3cf15f42bf8e4ca3cb0bec19d50f3a1fa43ca8e9c3a5151d47460c1848902fd46ce63183ab1539468655083ab18cd467e2be85711b8146461d08d94a2e3314c1d28aa2a2df033c06682b90052066a8aac6fd0e6d38c62be857f0ae238c289bc1e70465449e893912b875e0e84563512798960e9454d511fa226445e1d083af1581444e54a83a51889229e45383af125144461d78acca1fb0e9c1d783a115792b8e1d383af15c543e662683a5153943ce86f90aea1e315fc2b88caea1bf0eac1cf8a8ca1930e4c7d750c18afa15fc63f50b798a20e9455050af951e0e9461f50a198ae0e7c620509f95220e94620400989a200222abc5df28210006175800087f7155c1fd508b81be505a093c043024d077e26981de896f039c25b40b581be02d2841c723224d419e28590828d43) (q (ReplayFast.packedGroup 6 0x994327425184a20ae2bf0c34d25815f7e0f581c6afbb3574bedc3a118e55f6631897beafaf143420057d585725f4e06784eeadaf1c3cb6b536982524da2be8d18b20d20a6c8d757cf992e4cc465857cd85c20b8c19382b8af970e7c5d9574dae9a15d42c08dc0af9345fc85a82c3237d5ede5a18583169950460418180a36f07cc0e35169884e141c29b50b18e165042854c0952f6d426e84d91b721620b0c8b9509ba1360af416290a8a137426c15f9168af8f0e846a357c58192034c199400987d61a0432e8008af870e4cbb2c5ad23ed06660cc9764af830bec15a423d847a127296cc0d925b15efe345864eadd71b8c12296eaaf7b07c496057bb819a13baa20c02928815ee602c864caf6f0fc40175797af2e357c2c08d7eaf2f15fcbcb57b5893618bc1f88652af1f0eb4bc757b381f613babd8ccbb07423682bd7c0ff02795eb619682e2af57014c81557a9865a0b749c683e0af275e4c5e5579b80a2524a713ce270b065e6abd3c40f0959414e82991cb053a4662bd2c14f256a5214bd1c30905215e861c48392af3f1bac4b354f58a8e53d2b97c5d90a26066424e85ce9d230e4c0c24e7dae5e3a4473e54758d1651d2bcec1970b955e6e67c8cff0afe341a8afc70d2f1a1b9a48cc03500ed0ede48c901d076e457abcccc5b07423512bcbc5831ab15e5664b83a11afd5e4e62a82a919ad5e463879410af1b0d2cbc6539580a64e5260ecc01183a15f4606455ba4e615a22a8c55b0aa21b9abc7c3a117bd410e285976c92332464821578d869a00babc5c30b05215e26363851eab835704630502b887a18bc3274919853e0a648154213832e084c0e4488592320e9c4425787872647dabc2d057239e0a748ce5783832a04a410981c6af031c3c287834d0dcd2d6e5ad839f074e2cfa5adcb5b16815dfe6b4977d874231fabbdc1cf039a084c9605779874e2e02bbbcde9074e3912bbac14b03014ad638792b4a90f053c1bf5417a90e16b2718d4171a31381e2bf8ce09bd338c46e78de90afa381a718ce310b0215fc6e2518f8b02356a821d18f076e410abb9c34f267135566aa83a7073e31526aacd5518d55dc6084810b0dcd566e2f1853302f6073a10fc21f2b3550762f2941caedf4b040e347038e065c02bb6c5d90b91232e1d088ca937f0e844df491992220e7c48c576b8b5a060275bcba704fa3adabb4c0a703955d9e10b80db014e155abb2c5130b955d8e1d08dbaaec30e845b84b5b87422d6abafc3a716ad5d7632d874aaeb709f46125759874e377ababc5df0e515d56053832b05bd5d4e288849caea30044010806700da110c246574fae9e16042ba8bfaae9f301c2bd8bf89cef39dc2c085751c5939de710857b1ced5d366df857b1bbd5d2eba585810aea3892ba5ce710af63862ba4c4b30e515d1e3858676ae8b315cba1c62725615d06153848f0d111aee35d8732ae7f0fbc232573d8c4e1a0ab9dc45d0b221232b9cc6f513f9385620b8e14ae6f17ecab952dd8d364b72a30c82d28c15c46313826106825c42b9ac5a929395cce96694ac9c2b104c70a4e11882e104c7085731a8ba1ccab97c4fb09fe39eab96c5e30a655cae2bc8e7499eb4a341f145b78d0633d42db57298e161b9c502c63314095c9e37a964cae4b108c29b564d8c4e5932876d0ed0c7d5c8e27c9650ae3b15e42bf8c0698335c7460c544f8af2513ab90c6f30dea346a9d0c05927415c7e2019686ae3b0eb465d571b8d4e55cc9e686c2ae331f643b050ed906243b2160c2c10d0948fe91f8718979f0eb45e756518dea5942b8bc713247f48fc84846d18df60d0436857158d564a34b39d68501b520d627f96730b691eb641a87ad24494e669cc882aae27117433c4c15982a32c2b88c74b10564242b87c60722a959e6b3c8c60ae1b02bc25c5647acf2591ab65c6fd039a5b2c0e5570b86821bec41d570983160722b83c50106922172b82c5712bd15c0e312885cae030e3c38e47a9825e168c29946858c4e1a12152c7a9054925964b286b8adff18a437c869b2dfb09f433056fb82b605840e456f988525a1ab39d6730a955bde67a8682adeb00b428a56f38a4655d4ab256d398ee0e9c6e3566dac4a59b2952c493094d2fce9528bf318c559b6b368c56ac4b0e9cb694bf597ea5892952c3a925495bc61fc8468addf55d4321565d882e5972b76c30b092d5bae326805904d15ba62d5922ea89f1bcca2756e7889e4862b72c6990bd25882343c6f10d0e26f2b71c817103221ac41f87150d8a1a12b70c3072db95b7e18c9004adbb506c3038738adb71c1439a56d98a1a5772b6bc50d0dcd5b5618a9004ada70ea45db56d187225562b67c5ab2d155b36b57805303995b2e0b6871cad9325fc32656c788621942b62c40f24fd5b0e31696bcacef1a64399477d831659da091c349068e1df409155e7abce4cbe185828e8e8708e43a187b1265d5b063168650ad7f0e2ca3c56bd88ba579ab5dc5e90e6d5ae634595b4ad6f1a2c32a56b189f6124c2be840f2d615ad601d96b383b2213ab58c51f094e1fdc40056af8392073407580b8a3d3053c8f456ad89f648d2b25c017005a10f2b24cdc3081e3752a64c6eb0c5a5322b08d64b2c913a5eb088e96ab5b1bc431495ad2565597eb2f8ca0ad5717943488019015e10dc96856a9875a3022a0bcd330afa341a860c3410dea) (ReplayFast.packedGroup 6 0x247e26683eb08a5236623984a527c5235630581d920c91de601a8778917324f4a15885e910f122c07a861509dd21fe1c58d0c8fcf07f41eb96bb0c1d199613e86648fa71ff43f3465b83ae239a32cc0e500f11526216869322f51516071885f006a3fd2228c98b12b50fb61d383af13ba0884454435d86ba24ba09bc56f0272112202ec05d1109047626a82373045017609b805d0e0e047446885790dba15bc224916d0273178ca2d4137826e234409c811c87730e841d7889c82731bbc942413780ba234408e870702720fb438289bf0dde1c242bc871710d2151c0f185e908a20ee409b88fc87730e841dc45438bc604bcb3044518ffa15e4a55845107422582228c517000e0f34036806b08a2232c13e8a472349114608c806900ce466c0bf827d044222221f6c7090e0a1bbc516896f0682150c38b886910de219c3fe883d0f921144508800712de28b40f185e922a20d941d987390d32199433084d30d960fb4290845324f25eba228c00713ee1144b43916c8a87001c4fb806d00ce15bc224848d08a3001c4fb8403085a17c451543b9934a17ac4d6435d8742269209cc05d023a1c1c37787050e1204e44b7834122a21d4c1b441398e121c142f4805d11a2047437785790bde17ac2f6813912fa28ec1a088d723c2219c3e4836906ba13e409b8a1e86bb0f3417a8805000e15343a583ed08aa1f843e983a1077104e6468811d0af2017437781390e2e219c3e488050a9a0d741a083690cb659421aec6ef0af21c5c43388050a9a0d7422886ef2eb91146035806922150d76384834312c104e646885eb0e121c142f4806d00d601a427c8543220a04e409b92a0827301b4034806b220a1c244b8827d11b104de36986dd004217542e487290966127202ec707125e234402e811d0bd215e4377871710de219c41e87c9026e221c38489090e0a251c377836906c61b341d987390d32198209bc6ef0e0a251c38489090bd2151c09c85790e2e219c3e4886f107a04dc1d98911068f0d141b241378e721a64332405d823a2344383892f0af21bbc036806b110e01748d291ef11ae16844338929100a13e42a4405d91a21c1c08e88870e1224243828947125e15e4377806b00ce1c5c43387c9100a04dc2a5805d206e1cac397903b205a19641ae874a826f1b3c2a2836880bb1bbc08e88d10e0e24bc2bc8705128e1c2448488d5123e1c5c433880508a221fc02e854b026e22e41a3892891731c1c497811d11a215e43828947110e035403585a1235a181ca50840312810d1e2bc886910ce21c43fe882724fa183c01c80e300ee1d5439e83470c561d2a443c70912121c144a3813984fa231208ec11d0dfa256a08ec70711a2035450186fd146a290409c811d0bd2181c395872f110e1c145278709130a0d0451084f90dde01ac034806721ca22e48d886592e161d2c41287fb29560464a57818091731bbc36980d7019601ac008817502f643a408f88b90bb20f840e78729297a0b5c3468336a1d313e487494aaa1cb288427c806b003a004487289e3295604cc874c7fb21d219643a541398e0e280c37e8709130a1c145278a35148228841e6806d00d601a4adc91a5220a16b409c846b148e465a872c06900ce046408f817f044222e2523c06d00ce01ac818817502f643948a3811f0242239e0718209260601da08ec6fd0e0e28d408e806b00d2151c88588878e0a293c38495b9130904763838a030dfa28d452088d10e12261451086ef0e0a293ca38834109f2221c1e6806d00d601a4033805d0ffa52ac08f8121023a22e411088e704fa469c81b91092296114409c885d01c6082431593ca94071bf45238007140601a403385a1030a04bcad44a478e0e001c50188e7220628d4c1f85a100da01ac0338011003e12342168a4704de09748b0854122c560fe473838b130a09f43828a4ea2071684036806900ce004400f848d085a291c137825d220560f62169590928310b42f88940b07715fc98858398d165d42c1bc70700da01a4c1ac50b3069528e2c594a2b06b17fc2b648e38e9e238a8cdc06d00d6465c2a3919ab0671b8c36d8384b0630d0c3a546858d0a095415382dcb05f1a3c19686c2b05b1c3471886e3071160ae34990f70ca560a6216917a948314ec2248a210ae22902c13d4ff05716096338978a896f00ec25b541d816650723d4c5e30f51485e34a9216a8f71a44a3d50df874e437a4f2c0e113c9260606f8980833317640cc57e38d265f8aa50c5d52941348e2ed8d2290db0be443646a5811a1a9284ac03b2129608e32e8875070d60860ea97aeb03f01d40018282b03b0cac19280da8c6718cc938581b8dfa1ccc1869154b0335ffc1f05817905a190ac0ac7050d5a1cd2c09c5df216d5feebfd8c38b023508c39c580f8d165c6c95f580d8d321acac05c0570879602611897feb00f167468b5805affe600e39a873707be0f74c00c30129cd5ffe1e283c301b55ff611883e08f9f16743e757fb874233b2bfcc14f0b2e0612bfbc2e305c20c9415c534f814e4d3abfac08f012a132abf9c091012a173abf8c8db20d1156e0a9855aafdf054c1c25791af1a5e42bf6c14f2c461b94a4240e981d202e2bf5c62f084e1932bf4c01b030d00060708000a05740ac32a466f8cde1b9abf3c22923a938c6386867a9c4f389c71857e58a0a142496057e38c62))))) (q (q (q (ReplayFast.packedGroup 6 0x147492a8fc2824f3d9c1058127212a62660b28fb2a12b115c2b786d30dae15a424188ff1e0a3cf406f80f509de03fc251909488af1bac3768b911cea097464941279ece3df42b786d30dae625c2358fb302ca3cf407f98210f021e243ed92cf0fca49542418fc31f9615a41f3812708ad625e375804b04de090c135872311fe497c16f480b8fba202a105c60931323d9c07a98970ee223fc0418f711de600c40b280df0362082c79558998c1201047b3989711fe3ecc782816501be06c41058f3cb12f11ac2c28fb3101605943bf98211e79625637586ed1cfe2e4c12e8c96ace76074b395363a6c6247ac49c4b501de13c2c48c2290c414b36966863cb11f4f948dd83c3078a4bcac46c23731170ba4141588983b202d2c43d36300f5621625d8442b1071234c40c0ef098250dac3fc47b1f852c5637586e9162a2c72c3ec1e12f5d61ee6529879874e37b27afc6e91ebd2c263758b09194d3d7e65786e90dda39ec08f8b0a80133d7c7b48f551ea600247b0586db0de61b2c3bc56f0dd21bb406d986d30eb112451a4c1d8dd21bb472286eb183a09848f3ce8523ce3acac39c58130e538f671e91e71c3944c639286eb0dda1c8c0098027011e0324898844125a213bac39c5831cfd61c637586ed272561be36986d703da07a42b3586db0d6036a58ac6eb0dda2bfc2bf8b14b0d71b4c36b806900da15a2584c11f16114d965a6811f14c936de24188fe99a71c949b246a999a60e846db441f883e1b0c9938676883f1aa497941278dd21bb428e804307ce107c0938e7b172218943789370b0d31c9436b87d5afe6181a1ddc78706c21f541dd4a118dda2844454811f125d2b663768ddf18ba047c56c4fc98a8214fc7e445b7892616dab7ec6f92df9612634598490d85619e88290290d8561968ce911506c2478ac31c69b0d65618605382e28d0b0c4434253ff8dda4ffac2fd771005d6176a46946aac3b189c2499565273220ac2f488372c394eae00b93aab0b70c241b88496b0b31a4c17158578d26193ac2ac5e1086614c2bc8d791005d25964b28642a32b1c1c3028736868f09f41a349f1a32a27c48125195a32a0a7414d9174a32b459414f9194b0a7017cc294c0b965e0c64605585380c201947ff5851853240e2432c3cf05d62192c27c24128695aee983829f2d756136281984b8e1e053c2b44ff38dda3fcac24d621279a4a6ac23c6f30bd64a12c22c59d0a71082e07f81d5041503a602380e8b0872f845d9825d165551be281946ea73313ec31384170c7a124c9cc5841aace1604b33529180ae14c23cfd27d09f24a423cdc4ff2a5d098e3cf87a10f361ef4131583f8d221952c11c4b5009e524ac0cc1070216172abaec5e30a6d1ede28187b6acc3024c18392f2ab731c940e450818362069c840473f89aa1cfaac7c03907d21294ac7912981ba01e2870c3070571435e8bf91cf05324672869d7ff0e6d433e2f08538a12703e43104eefa1263d040d88eeea12706b40d38ef0a10b42140d681a72125421684281b1225141d68679074a0e3435c8385079a0f2434c0d490e0a19f43740d490cea1af431c0d490d6aa9f11b428e8ae8a97b2ea45aa8261167551b612c825b1999516e025967a94932924483826112bd4efe06f81b1127a4efc10853e9aa9e036a983c0372cc1203601b80768c8b19149a54377852a0a441bb824c8c8b608cc0c94bd101a0f3430481b501be08443ca87630f2e1d640fe975d24aa191282ac027087d19162ed852d0c421bb4adc83e127d212fc29480570c8a1a2c21f802728b51dee019809c8c8b4fa425f805709e203241e0872f0ef600acbb88645087d1dee02b877b26721b9ca36843e8ef7015c04b91b1069e10fc12394ff049a1a4c983909b307e4dec3bd9054b07f40942389186b0475d7429685290271606640681fd0bb65d7429691bb11b95dce1c587c6ab53040c09e54bd836a2034bae812f26874d0c548480d879a18240da80df04221e5c40687592b525d7429692550a2e11ac23d9471200241a4a5e9062a80b12bcb47534b8bb650123bdc03d28e201d49a5877b08e2464aad4c1fd2eba06d406f9255079a182410887970eb2056cad45055807a4dec82a809cab53176c376872907c612fcad4846b28e2415abaed25503fa4f2ab85c1d511cd5aee9a4831cacc30a7c03a55b98e5212fcad4d3db2afb03ec27854bd8a821612a57c47b11b9527e1f584cd08a951c60198076a8cf1bcc638545ba7b613acc0c542b8dea1bcc67d53e3819a13c29e5c7730bb616740c48621030214cc1c581f7254304440aa51e1802a47828f7c3a117cd4786015843ea36300b40159772a35b012c1378269234f1a4c32651a59566299413e8b1686070924181828ea33703cc17e833aa32f0fdc234516d81f6120c041515189ae18328a5c06100c60da28a3c68f05b944262e985f70b9544161858294a2070c4435c50e9829e061a872c0e52afa01e281dc5eb0c1d40de3538674a05b01641384ff5851609a2527c5d92751291e2878568947719c424646858c4e20c441f86850c7d28b6a338682944312d4a4f4a1f8bfe410a501c65d23e127de0f3819a93bb0fa40228744937f1f94007476f80be1dba4bec24d05252306049808f05b62302125c24b08d25bc401683770525251e0f1853f2f5d2076269881c928303d403381f901b5) (ReplayFast.packedGroup 6 0x559220fd337109504de09b8ca086cf21cca92413f8482609209bc4171921049e01280930026023c8419524821b049c0868fb2824f0d9c2b786e90dae61ac5088137146904360938367021a15bc08c813f083e61bc334441f821a04fc1ec83670dda107cbac8367083e043409f83d90dd237d41b3810d027e0f64c3d441f8dd21bb43508c92827f04340bb841f024e1ba47738f3d1f4a00d407f80e5027d19a6392901501ee500c334413f80ee1d543bf987d027e3eec1ad83d5072519a636986d90dd2282c1ec93272f41107e0938367021a15bc36a86d30dd21bb439186d708d6001c70d986f0ad23ecc0bb8ee708e63f0c07c913109ea107c92c465b9d0a09745cc436786ce0434111822f21f9115e1c98fb286cf049c2b786d30dae0d9c2fd856686cf0434111822f18ba0eac54b4127821a05847d9410d8ade046439286eb0dd21bb40938189030201a422b851d021a0d9c33486090c4207dc3a9839300360f343d985610cb63d9c7e1843b09462e749df8f048cb711ac74a865b05ca0bf41808f671dce3f2c7c78fdb01c62b623d9c6eb0dd2329c6578b4904b616045de8c71303a196a3a9c6eb0daa1ba40a78375194e32bc2c08c7130fe17c47188ca88cd3043422b856f0232049c0c086e90cd2053c350d0f1194919a622b810d06ce19a437482550ade0464093818100d20624391839300361d4c35090f08ea701a43918ca50d430534c0e83e10ea60b8a334c6eb0dd219a42bf8ccd16aa096c5e546698dd62d3465e825b17810d9e08684570a3a04642b781270312060437586a106ce19a2350c6eb0dd2053c1c58ca721e232bc5a48c5d194a160463884e5195a0c644b2436788ae14742b78119024e060403481890e4a1ba41c9801b06ce18840fb981d00d21bac376865b1f863df402c93b50881196e1f084e72ffd0d9e2b78119024e06043748189021a115c28e86eb0dda39141b3865b0d42331465e8c330dea281a3a9c0ef2ffd1a862b781190302006c3748189072601a4878814d0d423bbcc0e87b307c11a860d2856f3105196e28e86e90cb62a6c2bf8aa48cb7006c374839302321c9437586ed039e56e4a5d80a7015a530c32d80351dba3b449da844286cf043422b851d0dd21bb4c3f8e44821b115c28e856f0232049c0c081890e4a1bac37486ed023e048442c839300360f341b381cf2b72530c3a9810d0d4252ec05380ad0cb6158458483ef08852c263758f751f823d7476e82d304de07647ce8241267a0a747c2465b80d215bc37586d30dae158c32d8f751eba3b747de934105a609bc0718f9507c23e74120847105ce4e147c28e831f89196e1e686eb0dda110c21d802d08d609bc3d9865a8d431bac334410d8ade0604adc81ef0e4a073c00d86e903120e4c034810d07c260743508cd326b60b9418093951611043612a94c303de1ba41c980690ade1b4c36b83d3021a158c59986a18dd61a842bf987f18392cce391934f29b20b72350cb33174a306a086d4c3021a1a82584cf5d1f0a3f1476e8fbd01c611c456cc29b0e7d1d4ea61810d0e4a188473985f52f790d9e42c8e270ade0464093818100361ba40c4839308ae01a43928ad906ce623c08f8753162a09749b247538dd218242bf8b1504ba29aa1b3c6e9023e0d9c2bf95d886cf047c2b78119030206241b3801b0dd20e4c0348725311e2c6a1b3c56f023206040a683410dd206241c983cd0036048408f8069026a1bac2c086f50ea60d9c1d983e10cb660741354ad990b2389c22b811f0a3a298c7af8b090dea09745034859823215bc09381890302053c1c58859074e2b6242cc1190ade049c0c4838b0302053c22b86e910b237d62bf83a71be9216608c856f024e06241c58181029e115c28e83570e4a073c04b987910b22e762608fc290b31bac374989b173a3a7c7328def0b0238a42728e9d06321ae442c84acb137459c1d38dd2a2cf12b48b386429c4f115c08f856f0232049c0c081890e4a389ca6196fb155d39ce374839307c205340a4801b00d21c9437586210bea607473992c12df61db2b54c2d304d5196e7688f510cb63dcab03c3a119e1389e08c856f0312147408f86e9072606040a48e269d070a7439f4e278ade1c9436986e90dda1b5c5048e271d0656e4350987f0ac53a0eb038aba88af15bc08c81270302062422b8e832d521bb41d08ce0ad531bb40a7989a9d071bb4649814f1859115e2b78119024e06240c08069026a1ba4376835b0726006c22b8c931942053437a871510ce1f2474183e10da64d5c39a4e838dda1ba465086f507660d9c1a28c4488af115c37486ed2b89115e1a0856f0232049c0c08457026a1bd438a88670f920d9c1d9835706b606240c087250da61bb436b83af1d06158ca6196fb15f53a0e374818906b60e4c1f08181003601a40fb8e738dd66074334c26b1ef9115e334856f0232049c0c08069026a062437486ed08ae39cc0a6814f0726006cc4e8e83192e344c37a83410ea60d9c1d983e1303a5aa2739c6ed1ce662767b3860b1fb1115e2b78119024e06040c487250dd61bb40fb856108ae6274a6181552df6407c57d8f51034e3d0ac4ec6ed1926626e1c597588cd319a43768c93074235ea84ac3e1072519a62b78119024e060439286210c1215840938f671dce3f2c01a80e308e201dc33485848417038c03b4127824e)) (q (ReplayFast.packedGroup 6 0x21d64ee86bf0daa1b4c193832d10ea19dc15d8f7d26360904a13803100aa01dc3ab87631e0a2604791487590ea2e547be4875828a277435f8327065a3df498d82cb109621d448a801f0022509a43ad2731f86115c7ed8f8f1f323f2c1ad83e7050f1354143865d10e9245635f81451efa0b2c19683272636212c02f82bb09b612743a281d11f863f6c7828fd11f1e00e425284d1202121b65a783a116d5051637581450f464ff47be47a38dd61bb400b936c8e8b1bac197868f26be4d840479516828b277434782bb0946136c260987b059625dc77941058dd6407c7be802b002a1bac37689150e8a1e8c0a2816d10da3f0c19686e90f460e4c1ad8145020e04143a28f3f065a1ba43d1839306b605140ba8107020a1d147a689dd1e724bdc4064f3f88e620343aa877f0fa33cf49c58f4e8f475bdc0a281051e62041c7a486eb203e3dc43a2801d004600a439286d7064e1e8c0fc8a0b1f62172c7ac80e31e7e3ea49b987d10eaa08dc3bf8f8327160d6c98b4f3f8056005437586ed122b245426d84408fa31d1400e8023064e00a40a281050dd6407c7b881071e921e8c5058f5901c63cc4044803700be03f49b987550efe1cf443e83e91f5612847d647a39e621b4c36c83831f4e0a3c7c1829b046e1e8a0a2c74500de1bac80f80fd0db21ba436b832d2dee07440a2811703ce05fc1c9835b0fa23c3c7958f51006a04ec0718f3ba4ee1d6c799c9dd00ed1f4619380292dee1b6436b8145022e07c4369832d0dd21d1403781e702fe0e4c1c482910cae0d6c0f980fd0d7e27743e88755101a21b60718f668fa307443e8877f0fda04ec79f8f3310da3ceab7bc01d00464d7a9b9c9dd1019030e1ad80c3017e07849dd8fb906e23e2a864c6e921913ed632d810c9d333cac2a08f768cb71ba4376865b1d3215c42bc8ca09d33196c37496f73129196e37586e90cb662542ba8eb304ba2e9a32dc6eb0dd21bb42b885790cb5047636986d70ad21bac7b88fa91f6a3ebc7988fab1f060f9c2a0865d023a32a412e8e988e8b0cbc773832d064e1d127e4c5410a7a3cea79bcf371f8e3c747e4810c8e8b005404186eb003a008c01486d50da61bb435f848326e619d406d829103a205147e186eb203e03f47be86d50da619d402284571fb63cf47e58f8f06b6018409d83e7046e197493b89490e8902860508ec6b0df1ba41c98ed8adef15d466254178da61b6450ec14b071127764ee8fc30daa5bdc36986bf0cea0cb422b846b0dd61bb4197868f143a10ec92a84c109be61e4c3d809326c2052c23586d30db21ba437686d707124f34a0b986eb0f71bac37682e110965952c3cd501172a0b82c37cee71f9611c47ea51318db21ba437686d70b5a505c89893cd28f15bde4ee846b064e1a3c7e198712cce005c02c82b905c1277619682bb2dee017c239846f1faa3f2c22b835b1f6605a40ba817b1e7a3c8c7b380ff10be50b493b8f05059a0b4c7cc8f7d29e6022c11c89dd1fa15e862ac814b24e2009c42b56f788d61b5436986d9065a1a3c77384570d7e625c47f96f70cea0b847e5950108da3f540be8167070953ce25a95e488af1ba422b484b805a006484140a18f021d8c068806d0e4a0c9c34782bb0946132c050884b07ee037c767942f03ce53cabacc24905715bde235832f064e1a3c15d989711fe020c02482e100260064b7b40a381060064938853b0062005402488ff0e4a1b4c36c817d02f2164c1c181cf09de53b42518f171dde5d643b280a31df55d663c197af1e615bde47f86d50da63c1479186bf10ae49cc938814d0cee14ec79e8303021a0d6c7ea942d02f23d9ab54c17d1f65599e02998708d470bcc351400b8016114ab15d17f233a0a6c82b54d7843618827f8d0b329ae3fc23c8c791202d5766b75826aa69b05f44f850eb81de130c27749d1a20227448a6478ba1d63ff414e90e68227044c0cd476787560e7c55f419182061d943b087670f061e2c3cc938b269a0642adcc0f3276b0134041502d888200b4816535b802600949da512d873e0e8448e50c5a25a18b43538705218a19d2896c62d0d4e1c149ad8674a1a311ec3264a1b8d1e5502477c0d30192023c049833b05bd224647783af112123be4778898942b28542ba857f1451285650a8579143540de37086dd206d148627c85750a41422621696c0a0f31a44adc48ef876223ba493c9391132249c4a9849320ed187630e9078a0ef0254047809120ee434489681b121114b5e047809125ad434604a808f012241dc8684891875a2242adcc5e108665fd2a45c42d0f6d4f3e4d8899b092627129dfc08f01264f3a9dac2692d714dde3578732a6cb124cb7b85b2a6b71bac06496650d161b0c23d84ef097a4f6a99bc0c909dd4856a828268a2471bfc9fc50f7811e008c0098091026605b40e550d592720e9c4f050c5804e1a9c97a84e524e1423e34a9246a11b1b7c3718674a10f026c256506fa0de431283ad08d224606b486a4fc1835a423a4f5c95f074e27aa7afd08720e93a763a497cd06653a0e28585d09ce71a44b154e27805a00ac1a74df58d1e4ea2669c5e32a79306e2f0843321ee51ea5d2c2e105c62e769bb936096672a3c1ce8a5a9613599cab24ad9844204bca5d4a11864a552a4b2c69329152166349843924291ece17080ed016d1d4e2ff939a8d431bacb544669882e) (q (ReplayFast.packedGroup 6 0x8e409d8ecc854b1a3c98c82e0818705c479181710dd20cb4023839306e20dd415d821b1e72030c7dc806101fe217c16682d311fe1e047cb8f790f5e022c11c82f1055a01043a083e50d7e136c24e8fd70d023f3210dc32d0dd20e4c1ba86d50da61a3c086853b0d7e084c33a8b9530f223fc2728fb51d31084e927801922d9077e375936a82976094338802d08d1011e00482bb008e3b4c0a58f8b1f0605c40b28f111e5a0434a1685411dea36dc7c3414b82fa3e0a023c04703be01a4196800930de052c3a241df808e05640b28f1703fa011c196815902ce084c0b28009064e077c7d7421380d21c9431081f70e89077e0fe872506220aec7da8f7126360b2c0e78efb1f26037c0d8898100764e3c58a87650f424b241529090808f0aec023821b03be084c0be8f31285a05cc0be8f16842705f477d41df8436011c19682bb03be1b4c36c90c9018605c41c241df8436495435f86d30426019c02386d9064e0cb43a280d106c2115c1c4894103e23cdc7e481df021a037c77541df9f9204347928f1b1e423c2c17b81de86c31b4c36c8171070a115a10dc213008e002436986d9065a0aecc378ecb1dbe3b1c1c281d5285a3b240ba8ee30a8205043c487e50d7e277422c8ee88427002477386d30daa0cbc35f84830cee0476041801924e5030e7808f39285a3c7a023c047001236dc77340478d7e1b4c36a867b13ba1b6416982cd04a6002477388ff24aa011c245811c808f023c08287250daa1b5c1978067008e23fc0b89255005e136c2008745016e084c24f40098186038c7d9832d0dd20e4c10d837306e20d6c1b082cd001204144ee880d0eaa1dfc97186a305364b247cc46a38dda3cb442f938b1e223d140de892c81873ecc19686e90726086c1b880c306b60d841668009006e3d547a9829b25924b8c3aa86a28437030c7b38fb3043605a479e8fb3043605d479180e300120cb43748fb307260d6c01b8f3b10bd086e1b082cd1f320d8403786e9065a3ecc0618009059a0e4c10d878703021bb4082892d037a0d6c15d82390f62038c3c647b19eb63ca409d8f408f1b0d84374832d1f66030c00482cd0726086c3c38fbb001208e41b0806f0dd20cb47d980c303021bb4082892d037a0e4c1ad82bb0f1a3ce47a6813b82764e2a3c6c00904720d8403780c303021bb4082892d037a00dc15d878d1e4e0aac3d887591e651e360eb836100de1ba41968fb3018606043768105125a06f40d2839306b61e3483287970f061f423c6c1d700120cb43748fb307260d6c01b86090cb63cec0a0478786b6056c1ba8f0d1e263c6478880e305e24eea10dc0c3065a1ba47d9839300de04640c0977500d21d12061c32d0dd23ecc1c98361059a023c00481050da61b6419782bb02da0584061821b04461e1c3c6932707111e363768371122a222450547879e263c243c389f71e151e1e11c835b27161e043c387af25960aac70940c39f661ba4196816102f605b41c9835b06c20b34004832f0576030c78f8f131e12196c11c8977034a06ec785938b0f1a1e1c1cd92cb1c273c641b894011e2125de80a913703a207ac78581411e3204ee3c087af0555030e7d986e9065a05840bd839306b60d841668009006e017c19782bb1f6a3e5c79c808b047203fc061813b0f021ebc3a08977202a44dc0f58f4d05563ee24bbc3e50dd61bb405680b308863efc1f383e91f8e57947e64857838224b2351c9dd00f50d864ee868f0012095417081050dda0cbc19382bb0d460d8442b813300223c1406e886128e21d544bb94ed1e9e06a47b3497781ba021c02f86bf1ece3f6c7dd81a905f2075c9b08f4f0ed607cc26b8fd890af06944308f0486c3024c0b7816d02ae0d840f58857034a088c4308f010cb661da42bc6ed02660044aad43618da61b641c183031e623bec7d38f8301ba0d84b4a46a39e461a3c004825505c21c94374832d05763ecc1c9835b0d46073c42b814b1ece3c14a168f3c90af1afc347800904aa0b8404986d50da61bb4197832710ae19d4c3c93611112245614d8f8e90973f6c7e5865d1f1d1a8e19686e90726024c193817b02c21a8c42b8f3d1faa3f2c3f6c54102191a8e0f59319282d030602c84428013245470982cb10961bac376868f001261ec02c84db088500263758e132a2a2454004832713ba1a8c06086bf1e0e135c26a8f03241650ba060c9dd0d46030419680091c262454165884b057625dc43084a3034a127435f89250fda3f4c26b8fce8fdb13442528fc48d47245478282bb01ba25dc48a8f050946245470982cb10961ac424e8fd1094a3e5435f8fc5006601dc3aa87ed0d45384e48a800900be0cbc193832d0d1e0aec1708ef30126021c06e803313ba01dc4308755034a1afc4928f7f1ef6135c9b78f2b03c61dac17c82f71ee63dac0f5806b29b124b60278132828b014c37586ed028924561698f7c80130c9c196800901c603747a8931b1de121d602b8132828b0fc4c42400980be1b543698327065a0aec35886bf13ba051443a8f511eba3da498d82cb00723bc44258f5505e624547b1892d09b6120424e86751ec22e542528008925b00e470984a31259245635f8f6905e63bc47ae89dd0dd21bb4196856f122a384c26f97769c2712747b084a50d02384a48ac6bf1ed21bac37682bb09b61274ba887451ec2074426884a50fc5) (ReplayFast.packedGroup 6 0x3ea62728c7b1f26335c2bd858119563e9e64e92a7216d3e5e1118ae29f2b100cb324f939f0e184c9d44f878d1e3e0e9928bc69eff424c2784f7b823e14927b5c0592059098e14c8237058a038401e826284271c2c2b4411d890603d403382fd22da084c08e836100261c2c505942f1de2159a7b4d40d0b993d9630080a2821f043c1a74f61a8c255927aec5e10a613d6e31696628fa3389c1fc438387060e1418487d09eb30c2414b4be987422fa27aac34510b93d4e429882f2df93d362bc97169e9315e446b4f4584d609bc34793449e834a7c1c94f3f87422dba79dd76319b13cde6b38f33874231f2798c4f90de64ada796c1d526791af635e87289e571b8c1a6834b12fe5642794d7ff232a089a793c42b307d2e360cd81a103e61722405c80b147e2e32792c3f924e12e1e014802d2c9639cc2204b8598ee31b420b8c6e947f2e14405840f170d202e51f8b848b0b134c305853d08a6202c2c24f218e0a1cda78cd39d0e6d235623988d52606082a78bc1010ef13c4e237891e9e23015402881cc923f50c448f4f0d80be0a7417492c69e17032406882328217042cacf4f098d1e3fca783c04f2bf53a3e0758e8b809e02da738c3f908c939862cb93669a1334246e145f98bf2028a6fdc6d324cd37ae6f58dfb201a0a6c8a24dfb853e0a648054deba282402414e913e9a5b00a400a826c9a5707e495f4d27a8ca194268dc3ff0935344641687c12ad218fa679d1b5231a0a6c8364c15882e18f2586c43504fd26b631696c68fff1bd44ef8d270ffe41044d68df693bf1ffc37986f50dde4bd439a8d1b078236241cf8dea8737478c8df839b226922de22e8d3a8fff34ac35388b70ffe277c37a8d271b2e0f041cf8df693bf34ac35686a7116e1ffc65889df2c8528e634a82e293bf1bcc7459195182a28e44689673161a0ebc65849ad874e32c23ffc6ad0dea1ffc4d6897312e25c8467e85fb27ca11742c8856b03ea3a524d6c6ad0ffe26b44ef85fb19e634261cf8d5c99e711742c8955e93bf1ab43ff89ad0de60e7c6c449ad9bf61bd42fd93e519e6558c1e489e113be26b2679d3e512e625c467e8cf3078a3a524d6ce951b851ffe34c86f30dea1b1c3ff85df0bb617744d68d090d6621443fe8e710bf639846968d109ce311ac37986c71ce25d2c43b4e61aac637567838d489a1339846ea8d091bc30f049f249ad8ffe177c1d5937c8fff1ab434c86f50d8e26b46fd8d2327ca37844b989711a2233cc2c083c52a96342420787ff0d6537869f28d230bf611ac3639563079237842c08e8e9e0f0e9456d4e8f9bc2277c4f0954b0d6659243ff4dfb8de636241d08ca2935b1ab4379839f135a4f946c449ad8de6362437a86990d66214c4358ce5135a26c41e492f32cd646ea695c6f30de21bd46958ea91d1e17ecab18dfb073e366a45bc8b71d593c0e04a93789df70254a7249dd93ba42cc84e82bd21553bd60f986069de31b7437283829dd70cb41ee4ee98d1e1a54278488980d6222276cc0fb09e93b5628198549da7163ca3e4ecd8852433a765c42d0a6a1b84ac84ec98d26194a74cc5752bd1384e36987289bbf04a4a5d4db78746312a5f8c6e30db60e025e9c30d29d12c5607680510172491c97e4865836221924eec9dd23720b0c8ba49dd858a0afc8b5497783e25f7a496d4ed05624b042ec8140922b033c14748898482100242fc5790afe377a3d8c4f10f62499a406c4af09e11f461268290891703d424547b189e2177427a47af89a653d23d3c6150c0d19be33686730dcd19ae335866e80f70a7432c40058f4e4b8c3f2875508aa001403d478d8d7e13d23c3c0e5260d1d160f987368d4707d40aa44a186161aba245c48302390bc604582f125f11166969828488034ce4a664361ac7a020a165c68d0d850ad62e284a0855b0ea419142a5860a0aec15a4141814e073a023c0470792050211cce010afe379210dc0a107460ea461f41418ce2441209dc3a117ad04165f68bf10afe2fda061d78d2909028e2ec979c81430e9c1d683a117a5011e8ca814a8013002402380a11d9e028c0b6817b02c23b247718ecb021a150429f8edf1dca01b406140a380123b64050c0470dd20cb405183931eb202840bc90c881430cb437480a30726011c7ac815f1e62028478b8067021a14fc7d880c383da1d12051c0a100ce011c36986d9014605dc0be81651e1a3d8c794821b021a14fc1c48f6503f21d12051c0471eb2019c0af80471eb21b4c36c838303d61d12050c04702e205ac7ac4047865a011c1ad8456808f030c02380090daa1b4c193832d0d7e02840518675052a059c1ba8ed88147156424082132f4261ba050c0c3008e07f40048327020a0284051916d1dcd028e36986d9002e0a3c1c1817d1dcd0286035874503a21204004832f064e0cb415d813b002e0a3c1b880a309020064938853b00620744004832f1d9605fc2c98141009e015c05084ee827745b4c3783711db1041635f80c3008e002436a86d30db20cbc193868f0cea2e54c3c950105220a5400b823502760e0c08284e501063b9a09dc17d02ea3b2c76f98531da23b547648041011603fc42f87810e820f9c1f58edd028a3b82082c06b06e244c42458ed881873ecc02381fd0012041437586e9065a0e4c1ba837101863b2c0c08edb309e3b4415286ed05760b344968ed5037a)))) (q (q (ReplayFast.packedGroup 6 0x472e0f59194a3331da4bc591e8a0ab004c82a517da2fa472c14c9198a56f18a4b7e52b384aa3b22955c39303054aa60f58f18a5074a0c32652a1805600640995247802200740339246a51749ccad85283a8ca099c32a5269afc65b22061c0d32f1a030a923c133030900060d68000a44749ec43a40c38e1e4b94061520f81ba4eda268c4d12601482e28194a6a3730cec16d51b582264a2c0cd51759ad615fc6b75171aa0227c256ac3af15a945b60a495b09fc3142c2ff8fe10e0e507c2b345658a165294a0f8564a28f382c2e45145890a4964ad851418a1617fc7f087070e6e57740f88112a27f55842aa941f294944de36f86d90dca609a567d17107420ebc5675131971a173a875d0eb2253311c1d28a96a1d70ebc1d08ac2a19f0e846bc50c9825604c401750b381f22f4a730c70b1cc1235601c88d4a1570a7cc28509d845e4f2a4dac9b5257d335606c8cd480030774000506d899a5652217c5a1085d319e36a8c668f1b03ec3c64dfb8bba37ea4efc60913bd128633884a086c303cc1b046138c2643aa10dc2bb043540ee2f09724a05b0374a385015865a451a808c0d130d140360199128903b163cc26453d8a7a20727fbc58b29053f1e34797ac9f4f1754a2f4e8f83823a3a0d1c1ef03453e4e34797a89f07090cbea4ef58d1e5f3230dc0610c3539c62ce949899af04bcacd49b5936a5c6a66ac3c32dc1333e135826f048654fa664c0eb286d08fe075823e9983171477a4cb780aa4aaa655c1db2b512c561698b148ef70afc3bd44bb80a60fc425d843e993b07c4a6c4c7b8dba3fda633c6db0dc639c2628c30905291e7e31285750f3d30e620b857f30b92a862c1860d10462094416886b2b324ac24a9c5a128fd0f461e892f08133026498f49518e9e1aca4a6c6252e0a55d460a476b8d1e4ffa2f6c6fb089e189413e8662894f178c95440998bda335c37e949d0b5631ec04c84a70ed611ac276476b8bda335c3748f93154217947e345ed813233042538cd512a632ac2bc86f30e2621c4413860d0bda17bc308886f0e9e0f344a689510d661ae417680e70ed61e4c62883a50411254e7d38953013233042bf901097eb08941f14a4f8d5e0c04ad943478df20d1a4a9d0110132330438c886f10e21d3c413860d0bd2129c66a8707301a1cca4a7c6a72081235e98a88d6894f3e0c25389c1044242da253d0b71f061a3c4a7895317ea32dc2ec87290da6129c2f490d30e664d3cbaa86bb84864382253c0991f061a3c5278cd71e12327425386bb19552fd62538cab17ea026466085eb0c1a129c6558bf51f06209443583c118720884ac592312019129e6338c7b094e3e9a646c5e30f6d319e7c1894f12a660bc2748f28894f404480a84a7199254e4a3444a7a02a253c4a984a710d24accc078cce894f40542538c671919129e3fe87f5081e129c25685252662123c0db8cb7143e2a82633cf830d1e40546338c9d2a7233243759247216d319e37685e118cd405604c8cc10b06404647c8cd6a01b0e4466b500b82d215b2804c6ff234234ecada8fd7861616e23cfc79f24f93f3e99981ab20753ec62bf928498cf3fa47c14bf5813233042bc857719ae5b3c63d4b518a0a150a35dccc10b4b15c494188d6885f04c421785348133169404c8fb119ae5cd457146658df6113c33245a59f621bf466b40999f9e2fd47d88cd70dd2177c3948b51013233547e78c6706321aec2fd8cab0bee32dc27f82230bd21a4c34a8cc9191a169463d84110d7221443fa8815095a16d404b95a69fa74a849e285329f9f3ec4a598cd69f9b52dca3b4fc98b3a04e27d8d0b70d7617a42fb8cb70bf632ac27f86f31f061c5443488150b6a062c7d88c9d0bb617f44a78953263e607411483e10396029cbff4fb19f92323435d85f7196e17ec65584ff0de617a42ba871710d21ff440a92a31d3216d466481af0dd62a842ef8fb90e5208a47d84fc98d7617ec65586f31f921bb43758c9d199215d438b88690ffa4ae426c8c7a9f9317747e3c7290d2a3e0a7e2d4dd0e293ee627d92a30b6a3ed608c97089f631c9c3918bf51f621a4c646964f19913ec69338bf49f53177cc484f97a2060f8a7c9c3a518a11fae2c088788d771aec3f585a919ad1fae3f58c392ac64c7a3f5c6bb0fd61a6437a809919aa15bc7c3d0bb0e251fae35d856f0e664bd4ab886db1956333c959886910de1ff43f485a70b3a31ec64e92232d8a100c2098c8d2d22332235dd8130c421aec1178c668d77604c31083cd1f2d026604c86bb245e335a35dc6bb013315bc04c9573199e137c64684e518f616a42c9859d19ae32ac64e92692d891aee3f580990c42088c35d8ae2978f164c2b546bb8d7602644a789530fd61ca427586d321a51fae04c84e509be323463d9573199e1bc42ed85d3193a32dc2c0840f0ea24cc235dc4e518f61a2c664868d191a104404c9573199e189495888330fd61aec3838cab0af6488a3e7c4172bd21e7eaba863c8b4b169491746a58bb61f3a2a5c59d0c4102662fe8953129e02649af84eb1f0e089c361409992a6253ca2682e509be32347d88c9d09ca31ec2078fa90c2a13ac7c98cd70bd21ac44a68bc70bee17ec1138cb7195613fc99886f310021fec3cf87f71026201422784ad094e16d42a58ccf0132076cc0786a50876483a7d8c6ed1f0e496a7d6c3c70ed1) (q (ReplayFast.packedGroup 6 0x22142ef80d70196004400f86eb0e521a4c348833711e202e415997e7108a277213dc13304f648341c5888486d70e941d7891084f70ebc484420d910a169cabd4133910a01ac0338011003e48342d3895502660f4c10686eb24b61a4c13489f084230c54a4a420d8266221490683d300d6019c008801f04de27c205fc211017e0832099c5a712aa17dc442822f06d60354036806b00d2019c51a827b116a1cd4369925b05ae1a4c16a8557026612344e897d108061914515907d0a8242f251ad359110922d618885a712aa1cac34c80d700da01ac3578d3b0b4e2214abd84d92ea204bcad586f51f8a22d24aac8851f521a9409948b5916a0ebc4aa4a3186225252515c06b00ce28d45188a2b0dea52548558a06a41b169c906524d8b524836442806900ce08bc0c3519b8bce1ca28a6ca4124f943d634698388267221400e8011026655ea512d2a3144942a62ea94889fe301ac0339143202e0a6c8a647918f2206c47f85095a5c61d5403d508d8d264ffa81ac06b00ce0a7c14c9034a0eb1bc483a507f8d36026283ac69b1f8941be0598a389e5302fc03b4eef80d2019c2cb8186944b14845124e9d800e264a605c6f51f89302627c95bc86d717ec1b54bed853e40d2540c2252ed128365409637178525be37986f512dd245637186df0dca19ecb76908c920b0c1489b4901979a0ec4553478f822a5aba3a6c69d0d6519ce2f185388a531bb4bb88529196d0d8613e90c0859718c4120864e851b0f248ca41fb9e525ffca0d411dae3a303c2ba8c0881e315fc5dd407d81ea01f4024808280fb01f492780f50ce619c485493cb03f6057c0bc811d01e20094009808f01a61e3a078c07d01e2493c0fd8179059603d40338361051a53a4bf6436180fa03c492780f50106005c47f93cb03f605e40af8671023a0b2c33985670a1e4ccc181828f05b6036418486c325821c9c1ee874c859705e40af811d01ea19c430c82cb09dd07ee078924f01ea19c4041801303f6059c2b0814d264e1b0c393868d0c4213ba0fdc07d01e2493c07a86710306164c277868d03f60d8436141fb81e2493c03e80f50306164c277868d0106004c47f86712796019c14680db0d860a3400b81fb1d3915962b2906e91f7455c89c81a721e91e3eb60806702be05ac0bc94810f1e024c04a82db13ba241448088f711f6104c9b6478f805e036c28781ed0acd1806048920c8acb41d40d881a720fd07ee1df83de81e307ec14680670aca180407881eb0106004c06d466d8dda386c7ea460183f60a2c03e866d0ce61e3c7d986008f1f07ec2b2837d00fa060c07a92710b2613d22b2d24f0aca19cc336807d03f60a2c0a794850db218040c1859324991db685a81b122a5180602493670192020a2b2c1fb051a01f403380f102f2020c009924f29ca5fb20fdc07d06c207ec1ee807d06c20c241478017010603c41f141fb86c223fc9e58303215201f493889dd05b607ec48a828f0062012418491cf216a43bc8f1856502ce05e42a9911522a647e40f183cf1419159687791eb290247dc28e8c0b17d907ee00b95d080fb05dc0be95d1002e1e3c03e83612712425203ec5652ba2005c3c7807d002a004c47f816502ee05c4033828d24e2142c2ae80db03f606848ea84b909dd17d61d08bd88acb1594ae88017002a19bc1b6834e8acb574403e8015002623fc0be817702e24f2c85496c10e461c940e785650bea0b840d08f231dde1db47be45f591fe0c0c1c588830e464f2c17180092335159639287230ce244c49c385650bea180427a93270d8542a69e5804d08fe0fbc854817102fa49cca3b9270a1530fbc929847f28c20d8402693cb00ce0fbca3886730ce261c493885030b1e51dc095824d005e42a4049808f05b627747a58904a8ef51c4a3e95a50e4e56d421f5471888210f434895b4a8c3013423f808307de11fc026987100ce0324bc6927324e20a2c336943098471c3c2b495b10dca50c2189c3130632308a2cdc59b0bb614e2a2fd22b0a6d50c6b6b97908f5f02243d7542dab6246b29e5d25504824f2c80997a32f161da2a0bd0c90a693d363798f4ca8031b9c9fec5130a2200ba9e5c241009609bc31691aca78b438416f510f8aea15fc5cd4b8180c201948874317975e2cec18b8b80867303dc1eb8338a77718a434d9364a76f1cdc8598620a73b3f7c43a8652a71f131ca1b538b80a209ba56ad5f3074e2b5275ec3a507422a92753c0cd019e17dc3ba87389cf339e475e8ea70ae23a229bec44f1ebd2f9e2b7836b08912a1e5f383a5150d49b693697469093024c42453798a7e32aa9b9c0cf29714dbe3788b08a6db484c8e08681241144060ec81e322014dae03080632215245648a8082a6cf019c024985e8e9b1d345395305875e0eb498253618252071a999c50b0acd4c968fd8a0323394c7e2fb9570a6372b441d18a88a62b1cd4c008736a60f071c0e785d92f794c0e01a80e300e90b9e04582e725f14c061ee980907c54a0e34992832fc625fa97ec6df0dc619da3e9c0b30d2a4b4223ac57324fe1f4c23a52b18c4a4ac297bc7090bee1cda978c3c730294b96c2a86e128f520262bb84ff0bd62022766c5a11d991f362d087cca5a70684a788115005649cc2b652cb83e6067a3ddc2ed22a21ee23cec9e50f761e72769c5031da6163c40e90c907de14c2964c57f2545) (ReplayFast.packedGroup 6 0x124c4f789f513e60f3434c88a52e7a127c20584191086211c414882f0ff252b432f8661046e221427f85011c2e003c0fd87e5019a0cc422984d3095216dc0c78ae925d65c5439891dc910b22149b246898d12395c31384fb082e559400e882b0dde1c243a583451a0d1a2627d8417112a2294b2e801d0d3215d438487070d1238aa44ac4171c9e1894378879f259a30e471683451c8237846814689882e1894378879f259a30e41a28cff25ea33ea2f8ce351c3a39242f88e470d4e22522f8c49309f6393431486f111521a648208d01068a216c41f8689055217c2454c49326ca1a0c2f488432ac620ec1a28d00912b0e8c2f8d82f17fd0f5641985b11066124444a83d509f617c4ab985e9073e372c4ea84930b6620644da883f0d1e54ac5f548a7aa5630022f8c417073e373c6e58dc926de37a4ba685f1114b124c5264895877220ce2488d611ab235746b4841709f6359424988331ac61a9cab988950bd24cc494a85b29067105c3cf8d5b0e0e0072248c49106d51f5e0039803078a6014c0e8bf4892312443eb88332fb5221641d85e9068a558c67c4833892220cc44287890d921f5a442c4910fae21fe1d08098906712441ae87d79aca35846ac8d5d0f13105c24993992dca2932248c36b09221c7a00ec493082e0072248c7892fb610ec248878906ba0e8420b87052c3a026200ed399003a29323c4cd651ac235746b48493082e13ec526965d0d322252248c7d71066105c2488e391caa396472884930f3e4dbc5268e2f1c8617c634c92f48923105c2488e3b0be238da248c4170f1213ec2488e4f1ca64e64b2e857f0bd215bc1d28e3f1f522bc2248c4fb082e563443f91390922068c88c4789910a0e7c6e1839f1b96124c3c448339c6a39247258e471027124c34d862914591f5e6b28d611aba359c6b18493082e1e2634d8a4c8be75b4485044919066200c415881309f6512499885b50a46124429f81e3128e1e243eb85f30c1213b244ec0292de9226eb279468912b3564bcb857525ea356a43fc6252b1a21fc4154885873e372243fc397072a1d2c90086f10df20f0468347e79ac235a466e8d5f0dea30e238fcd590d930e84637464587460e7c5f543ed87da355a2d8c39f1b8514be1ea8d5888a33574224c3a317f90fb61cf8dbc87ab0e7c6df43b9873e371a1b5cd57074231b21b4cd6106bb0e8463b42b3a42248242d8913884f7388c70a8e4c8267001c2fb890d276e035e2fb873281ab0f044f140cb8bee1882036c5d30bee15bc3108fe1209e356c2ba8d5880d717fc2b3405d88463d72008c0f723c9001e442801107220044926805d000e1c7c2d5899280d318a496e4067806e3cb2008c01111962312008c0111d39007e30686b3003b17a4b3b40118266035c00e85d5306e09ec1ae888507161764ad5896f0e2e21a43fe82b30bae1c9c468801108064534453401192de0acc38b8871104e1844453871710d21ff427c94ab0a3e010c38b88670f92004406580b708d622141e6806b00ce007c1d7889b114a0d041d68417115e45ec458827d21820da40eb970b109e3f8a00fc1b311290076099835d110a0e2c02e80d711a2007c00e895b1252242449a857f246221a443887fd104e4b2408c89ed0b2e24bc010c5eb0b49007e03680672946168406a852f091900764c5813301ae1c941ae8885071600741b583a113320ebc2f2889c803b017403680690042007400f85e920662f9c28a83b886d72214099835d071623441b58971142e1bd47d8436b910a035c09984a30bce08841ae838b00ba1c944688021003a007c1b5851504f60ee61a786e70c460e844ce89612e4626921b5c06900ce165c0c08119074226744b0857f23790d76099805d06ba528c44280690b2e3bbc110924686bb035c0998451110a343402e88d100d6019c4b7836b0e2e21c441383d50b420d740fe860f2f0a17a41eb873686bb2214686896f0e2e21a43fe806900ce0d740bf85d9023228941dc43d5910a01ac0348067030e1f9c829436b91a201a4033856f0af2061c1f6892e841b15e4c2340d5910a035403480670302523c1ea897481af035c09985a10dda032c036806b00ce123421484f3041a4f6c4f8435d80d2019c00e801120050ace45483af125d09ee520987481af035c1b5827a81af221411084510266035400e801101ae165cc1b986b25821ca480c81ca81af04cc10682b308920d740ba81cf0d92035c322806b00ce27c206bc885039e0834099805d019601ac03380110172035c1e989f081af221410680d701961cd41f083371e4e1af44758f728d9322140e7820d00ba069423583cd01ae032c03383b30e6a0f8432283372a7a1af47f888eb03ae3c3c768803511cd191644280cb065a02cc279435d910a069423580d701960d743228729076643d41f08337211e13ca106c011003e08341344645910a0f3403580690d9219148b19107229200dcb8546c9910a019c82c902307a640d4825464585360a748c083d322e50d7603580670022007ca138ee31f160a6c7bc42b382660acc468806900ce3bbc0c3817f0ade046422887190c8a21a44b587fd06b9191691888690ffa0d741dcc8fd12510d76a55835c856721fc442413389ca2214099838b241909ee1dc8894841b004400f94272b0d04ce099827b11360acc4bc89851212083412e86c88567))) (q (ReplayFast.packedGroup 6 0x2b416b843f07c20f048d84cd7a142003c2f186ed0e5208840e481cf05ae0f841f183c52f7a5f940158cd69a0f17f41e189549a0704bc2f182230b3a073c9ca86729a0346c421f4cff8dfa2f54b104cfbad4a31d266bc13902f604bc2f185372976335c029843e99f33c644bb873699eb0b7417080ed0675337610b80db01de475265bc1f12d3532762f18fc9025e167411186210b86072263bc5fd116a5ff41134aa9875e2aa2577c3af15dd310635f873895d72bd42ba8aea9847033c2784c0198020ebc1d88bb698032a441d68a748a533ea42fe88c4817703b405d4007800e14a25ffc00728bd212600388488c03001c3004bfd800e308a5fac00730092fae003940097cf001c9fe4bd5800e4eda5e9c00728612e1e0039416970b001c7694af1800e32da55fc0072629293600390c89483001c9414a35800e4c02061c007018528ae0039268944b001c8594a17800e3272508c0071f99282e00398029413001c6934a05800e3caa500c0071df527d60038b868217001c08549f3800e28124f7c0072e5127b6003928e83f7001c0fd49d5800e4bba200c007080127460039356936b001c5e949a5800e623a4cec007142126660039672932f001c8af4993800e51924c5c00721a52616003980e92ff001cc244979800e59824bac00727d125c6003981c92df001cbff496b800e4bca113c007044d087e003821e92c3001caa5495b800e5e324aac0072ecd24d6003971489bb001c26e492f800e39ca494c00712fd248e00394e69223001ca6c4909800e282a47ec0071ce123de003935e91e3001ca214217800e085a475c0072511238e003945c91af001ca1748d1800e4e12465c007279923160039354916b001c94640db800e036a458c0071d2900be003802e915f001c91548a9800e3a02453c68f13692216420883890d716a491747e78bf63dfa3cfc5eb11ad1b063b38ad30c8b0ebc62b400f801e1e7a1aecc79075e2bc2036c5f722125d4c2e6400f86ba1b0400785d91bea01b432283a311ee001c1c8822113c60f1467a4645801e01b41ae86c10bb237d432246c180da16c4360835d0f121f9a360c6c10f3f16c403646c1800e42841ae800f0bb21b0428587070bfe544450f95730146434caf29561044a3f940b48cf48d8301b4297800f06ba428403686c11c3616b42ec843b0d1e1ca47df83a117091b0600385d9121a1e7c39486c109d65ffc98643b9877236f2423c707227e3f823cfc007121a17dc36b86d30bf25cc231ec4170f3d0ee674c8dc086bb0ee41ae800f0bae18f43f3c52f00d91b2631286f72e650ee61dc96d106b917c6003935725f50ee6036884707720d74036800f0d9217dc2ff839f1b7e36f46e2919f0be11b261dc835d00da588434c839f1b7e36f420b8f611b950d76036977d00da3ccc442835d00da003c43590a10d9217a42ff8e1b074231d445383c120821a64a3387e6914f50ac94246c9914e558c1d086c911521bd461448a9874231d438985b10a5e1a54059886928c620b4365863f04aa3b64171486b800e0d7400788850bae17dc48690a109c222a486997ff10a2214c36e86ef0e0e1ce4420886b0b921a64389848f2e7a39da454c00709c21accbff9546910b2214364806c910b221427648a78742391244ac5d30bee3dfa442c00f21420d7403683a1074a31fc00385d3121a17dc442856f0aea623c7d48aea910b226c6364847873e3732362c0070e0a434a1dcc3b900d90d761ae806d8be601b231ec695275117c620b948d1046214430696e50d6501b603685f118820eb45ea8789075e2afa2f8c00f1ac201b48508d691ab2355c2f88d59082e35a42fb85d32ae6358c3cf8a091ab517c66af9797073b105c61c86c50d8e550c31e406d9ad235840078d670be201b41ce8cdd0782558c82085e90bee17fc34c8d5f2f2e356c37987e7a6221c4c0fe886f11c60f821cec5d71ab2265c37a8c410e2a0eb44348bd5105a1a541d78729157e02cc3f38d5f2b9a1b2c1ce8b5c8fcf001c36985f709c2434a036c5f11ab2003c6ab806d2ac617dc276406d9ad235843f38cdd0bee1bd4419856f1f5201b2419d64f28d51fe612e95788f13423c36980090e3f41bc4c1868984861a1615c90e1060a1cd22f8d32d1a81003e00785b7889214be1d183a1176d11265ea83ad1881003e22486e9001e423c29785b18742533a297c6e9211e124655f83af1881112638f90a1001e1244bbe800f214212441d08c73074a0e841d1800f09f6248c5db8a910166423c36984492b9a31d2224c007089112466b480071aba13ec4cb8c41075a0ebc5ea8abf0166423cae686d31abe11261148557019a17f486943ed8d2a02cc17043d58e9e1a1435a418f8aa619e2007c00f2da2063c1f6436b800e51320c7c52f001e5b4c0c785b10f124caa0c7cd5d0f123592007c36b092220cc1ea85f1001e1a9c0c7982f0891063e00392bf07860f14ab985e90d4e41040c78e2113ea388c67c84930c4e0d1437a93f309fe385c0fd928d07462fe434780ef1f8e4b8416f418faae617a435384fb031e395c24985b3103260bc41f88a6831f001c95f83c3078a1a9c8208705003a280468186f518725134720400f800e17c400789f91c3238ec7088e370de21e7c61c8e251c6613ac0fd400f8be21a247118e1f0de2003c1d1982f17f1003e0038e210c4e) (q (ReplayFast.packedGroup 6 0x4e165dd83a318894dbe1d685f4a6db329c1d38deea6cf567464c535fadf22d4464495131965354e4f38d5318d1279e1cf89e6a6af38041d38cbc9a9b39dc6a683a118c54d5627c8f5510d14cee6f785211bc9395e0668e56a65f22dc99796c2a13b04bc92a909ca65b4aaca6181c8a657169c2ef822309b25f9c0e494c303022594074433d85a60cf2980c5911c494836015849c96b31bd45ac4d1d8e0a04ca689d20d260229b2687cd0f1a3a344a687c57f0af2343a98ac49319294c46619857f18594c061d18a8ca5fb0ebc53052f3875e584a96ad2d525b94bbe2bf8575194947961d791e514dd4baec0883e0a1a329541d28b3e9593139c4b786c50bfa605445848a9875e0e8456446758dd61c1431690d10cea245469d88a90cd54b769f2945925e94b56273845d27ca17ec97a8591278615aa94cccc30afe327a68fc6f30dea347a94ad56f075e57da708c45d2fc618b4af388b695bf3844b138adea523162ca40528f885a5ada872c2e921c94a3637286df092e4bf2945cef5038a1b8437186db022e07d60fb81f50e6d4a2634786c2a36f572c632512587420e9c6a74d1d8aea347248ac6d9122942068db8606a0e35644370856c9f8341c48408fc122494a0e8ca8227283549a672a85ff1e3138feb0b8e3ea4c31bd4b174c778e6231da690c6f11a41494e1d683a31899493e27d952ea49b5794a02848ca48f58b464d4d8d9b1a294c1d68a549b1b0ebc1d88b269ae335c46c6879b1b312f365e683a307422ec25e6cbcd075a3092915c1f903ea15aa5f0c3c50786390a5e1cbe1189a0e8c5e140a18142086cbe58bb4a41b0ec4905c3a5176548262d094a0916f1c2c45b51e5875a58ea6e4c3451b9125aebdd896a9a431bcc37a8d20a3bb1a4c8ee51478ba6451a775ceeb05b9477683782e3015a40aa8eacbe3209503ae07582dea37b42f4277519f8d2a501a819d033230133be61d83a119dd4666316967ca3032f241d18c52a14f124c154809b214d413e8d8843c95472a1c82783b11545457e5a083af14b539d62bd85811ce92f861d083ad17c145361ee83df043222d20b7c16f02ea0f7a8a4d7e10711451e37085f7228d44fe2129690a21f03b47454f33aa023cca739ce731a750e063848380a20f25c4bfe438187160e0287ac05100aa073a869c21f039d43263168d3b07de59fa85ec0ef05bd42ae3848d6721561cd2859c6e30c624662855c30b07112f1e0a78bc68ab7143c2ad507da0b20a3473f5059878e1aac3b44e47884e391a829c5ff2841413e1d68a86a0972f141d18c4e97c70eb41d08be2a06b323c04c8493197140ce1d691eea05f1c5c43487fd0f8253ac1ac4889a3d25e044444df58ca219543708df494571a4c51550198b4214c2801c0d9019a0cda79fcf3f16a53cce79982909fe30bf407d83369fc7033c2794b91a21e2e42723c62d0872391a7e6c4f301f253e499d8fb1a9f24a642794f7f915e2934c034e638afe15d47314f73885a5a1a7b2c2912f1659c27b0cc5d073e311a799c2fd05b93cb60a3870f0b2e143c23d85689e5735ec2bc8d7e9df75f1c62e485f90be37b42ba8de295fb578c57e4eef8d1612148bd455b8e1e156a775d60905bd3b5634586eb23353b4e5b583a514d13a7637196eb0c9d3a56c178a251dd53a0e2c78ed49d0318bc9454e7f89c6036a6a0c7090792350273bc39f074e3132739d3cb091939c62e9872884db00b400c826c9cb3005405c4e57842a17640cb93749cab142c7b241878306061c02495d09ca744c408385ce9c9f393c1d083ad16553946821941f1d05393e59f83a3164d39361e483c71c85392e37685050dcd3926717802e9c8f1bb445789969c8713a406d4e41880649f271fd72b1cfd2e465c88579172538e61cf8c448cf30284b4e453380a2071a211c5e10cf214cc2988423149919e62f08507115e293421a85388c6719e431986769c6b0b749c582de9c3b38a42ba8e1c8abb1b842ae86749c67002496c4e2fa52214ca716c7270d8538ae0fc80da81ab0e2c06a49b5845a26d25fec15317f938962fd8bd48267174c0994e23a5e2387a710c38b0b4e1eb270fc5df1c33169c56988b09c2f0a2c7184e158d5a036a6b4c3c11ad138461d583af18c50efe1df80da9beb1c9c29849ef8a1a27ba6e7c1192eb9372e20b89fc95d71f2486045898b12482a508c0b30bca072a3d6c2292a6a28447d445b195d62ba2297c4ff27e512468f08bfe88931eb4817443f8c0e3c62007c4490a5e10fc224800f0ed616c2224c491087e003c3b584489b930aa496a4ad38bfa535a3cfc5790f3d1916569864507562b4a6e1c7070bfe1cda569cad3001e10fc3b5966c95a71d9c5694dbd905a424221fc43f213d35a6384838b1415359e357873497ab2f543994d6583f2181a423c5ff108d358e06792609a4f1ce40f58774957f0f5c55f4b5d87422d7221fd0a1001e10fc0978d269ac354944b74d5d83aa00e44734d578bfa1abc39c4d418bfa1cda693c5e30dda1ca46a085e30dba141428482211a4e07226a0c5e32eba1324b2b443f801e10fc2f186ed0d2e1ca221fc00f025e10fa693d7bd0b861cda686d26b0e6d335ebde9195258110fe850800f0bc61bb43948cd70dba5d7411081c9039e02b416b84bb087e0f84015872f1f4e5ef266bd0a1001e178c376872919ae1414bae8221039e) (ReplayFast.packedGroup 6 0x2b942ba8c151906048ca0f969e95cb1bd4313924113fa011438a88691082514c40a812315c3324c2bd8c6f13a615bc11185df0c4213642f485f719021e6c64a49d3a5de324c2bc8c96939f39d470e49538dea003cc208e388ed712a41dc876b13b246cc37a871510d221043138b092e2e514c02281238dea1c5443487fd10ce0eac56b889302462a5a3b5c76b1a99048e27c840d0a42048c3a5476b89521bd41dc871510d20e9cb8b82551612100c4208627073e0284a0f946a89530ee43b5895321be1c442548d0292a7254c2b786f50e2a21a440a812f0bc614e420189fd139e0e9c9b6935f26ad1dae4e98bf313a61dac1dc871128ee12a609793db0951274e3b585db0b3a1bd41dc8b09080614e409790de8ed702843b583b913a6276465e8ccb0dea275a4ecc3a70771274e4e990de93af0f44a4a49d38dea5c5c12a871510d22c241d384030c4e2104416812f283e5a1c854800f191a5d0ca2695d719091dae05083b90ed6437a4e7c9cf1d26160c71449cf8af6003a4a9c3a70cff0eaca448579152d17be33f83af0bde31a242fc5a723ed1f4e31392cc87730ee4857474d8d82518456f467f94b62b94b7f8ae08bdf2d04b7f8c648953088c2ef81cf015a52ec7e4859d2ad619ca1dcc4a90bbe1bd438a88690ffa0ee425d85ef0cfe5d34a9e874d0bbe088c0e481cf09765d3405094c3012e1fd437a87110d2652ec0a0885f0fa63704bd38dd28fa71ff427c927d0fa6536a42fc77127b11f4e311946310b91d3637a871510de1d3c43487fd0f82046429093af1b8231746f9840f075a56846e98bef04aa519a33fc5df04461c442d3932d0232148477d45efaf3212ee2ef8223025e16744a981c90ce6530c21c969728210ee637a871510d2205441684a9044612ec2f7874d0fa60ee4a5d80a087735d343fe83b90cfd1f4e25485df04461bd438a8869105a205425d85ef0e9a0724a6187110b4e4aaa3a6c6f50e2a21a442087fd105a046499d85210c4e559484884171ba65174a4c45ef89521bd438a8869105a205425d8de50dea1c54434882d21221ff4a348c5a8977177c1118fc9025e167447284f7039e0724339818b080655946fc923509823762254c4bb0952217c05097991df61a4c37a871310d21ff493e84f9080645ec2f784f918ca518c22345ef8d2645ec1a083a1088e353a25dc4a9097617ba33fcde51bde371cb628dd887731ff4416867f24020ee233fcdd12e8636fa2f7c6f510be1c4c4348de31bda380427c86271eaa352a25dc6f5095212ec42f80a10e2621a4420945f016637946f784f92b9912ee254885f1a9a1bd438988690ffa20b48488e9906ae0e846a2871310d21ff441985211ba512a637a84a9244e52c4b43840316a220b440a95650cfd12a62f1812f0dea1c4c43488150bde523c3398403161219fc25d953d086612a4ae044bb8dea1c4c4348815025e17bca47867308062c2433f84bb1c0119feb7c8f731bb238046f795131bf117be2d0812f097617bc33f85e322d210cc85487d32c8d19fe2d085e32a7a13b22f7cdc52626380225dc5e3025e12ec8b4953d095210cc85487d3014112a637a871310e2209c437874f10d21fd40d289cf095227646e989d71bb61d3495d86b30d7218442f7949c8953178c09786f50c2207f40e78097095a12a42018493103642a462f84f71bfa594433f8f86939f273c4e98dcd0c221acc30686b903b24544a4ec69f25b512ee37a871310e2209c2f1812f001e4c4c6f792bb0c2208342f481fd1bf2073c85484bb1f4d4c4e37a871310d220b42f1812f0c4e27f4ba18403103642a427b8507014259443e98c589be34c4c6f8549998ba0eb45f7548d8b12100cab29476a9130eacb004addabfa2b72a31c34128c552162f2953ca9070e9c52a4011a0de00441f6547f87562952857d0fd215d439614e90e4a8fb18a47aa5477874e46caa35cc451066310a646cc752e86321a61cc3af2bd92dceab284030c4e1bd45b98c8d28d64dc46308c591872316aa35cb7710662dd25b9c62716e64dc4ba28c5896e72dd4ba18b729d33317462c8e9918b551a612e835716ee14845bc5467a20641baa32d12518c9518e1a28c3e8f6b1f943da5461ae862b52a10c60501b54fee237905698c74fec631435f89f21bd41af5367a6ce0e9ca108c6ea8bf5c5c3138b0928bb0954201941ea8b3029c06d435f8c52111c227866306be3cd2a26cca72e86320a46cc0dd11b14c0638393009d0318b4740455d8e161572712c7071c490e762bf839c8ef703743bd49f5804a27d2497d13f125d510e0f8819e86730bfc19c50c5a18a2612a18c02b2e5d44fe317913ea077141c81d542f85c64c8699082e084c70ba413152c780be4b1a786c0e51e1924b60f8892c832307740c848d9807e2362789c0391e2528fe2518a3e93eb005c4fa534da69a435a39fc0e52d750bde17b873ea85703e4c3640698dee01a2a10c6272aca4244ba1984108060954640941f87da5d04a0e5417a9c2026257ecafd0afe15e457d521b8c7248040075211874a29ba900d8410d8e587a835d211243611bc835505ba406416c2379200a803015c2214d6b882610446b54dbd9b7a2142954d2a90e6d4ff664f93f3874236129f4c3a3075a314a9edc5a70446177c99653cd92de506a3c7c7270dce5dc43c753b7a66249f4651536fa6de)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2b746318627245a1a5429d87110e2a27f4920886910de100c022882d0ffa21041ea94530d364a5420c8ad70afe610420686c10b2e11749e08393166630e46ea91ed122e2d049648fef04ae046c4df44198b1e140c7ae42078246061c37a8419040d140631389fd28ba424220cc6f50e2a21a442094631a9a189c4fe945f0a322172103d2a7040e3792179c70724d10636050818d030e5214857418d830e137c1798123030e063409186f50e222b746318ad70afe61043a686c085e7048c0c3818d0b1e140c9e485e10a62100c26f86f515ba318c36085831611063637a92a709be063438a886905e638046fc95cf1bc90bce420871128be136c6f4418d9caa286c47b906f04aa1bd438a8869105a42446a64187830e0bcc539418788321a4c0c681870692437a20cc6f5031a1c5443481870246140417984188a0320b4953948c88332b5c56a86f50e2a21a4416866928ed0d263759756831b0bcc0c68123030e164c56b8ad50692318c20c86c10b021c44bc344199c224a5420c86f50e2a21bc41e85ee88331a4c388839330ce23348af434995ae1bd46e542f38246061c2c985df044646ea0c6c1870246162420192a72e72318c349934a830f0634539818d030e048c9538e970afe591a0c6c3490576061c0918ad5031a0eac1d3839f291222642c1857f0ece2b5c1798a9d1fee04ac52042f38dea1c544348841105a224c31c862713fa424443c84190816217a0c6c34915aa061c09186f50e222b742c1857f0d822b5c281842f031a318c7fb842d15f6046409583930e2a21a43e087430926127c8fa418d8692061c56e857f15ae15bc37a871510d20bcc4fe840329420632179c3a123a5063656a840b105a424402282bb1872210440a8a8f122e317c24982f30a02063491a4349830e048c9538349074e0e7c27ecc450afe312a1a4c18702464a9c3888de90dea0d2438a89051c22219c33f857f18c22b9470143498dea08e438a862710d220b4103857f182a375a103cc5b27ba2dda0c3c0a10692061c9188871104e21a43fe87f502460aec38883ab074e522456a874d07261b04308820723ee163c56b840f272e12b428f803b013a13f49de48798b1e1bd4a508403074e27f48d9485f9532124cb8382f286930d240c383a713cd0d2642f8187073e0e9c1a48123246221a43fe871117e61d346218953196221e463a495398925ac4850485f830e048c1d392a71c710d260c383a702464a9c388839310be0d244f089531911278637a88331ced217e3888393254e48c44348841105a1bd49b383498b2e47da0c3c0a10dea1c4c438882710d21ff43fa89e105760d240918ad510be1b0456e8611030e2b5c2078bef0a49061e2c78b7303fa2b543888393030e127ca7891f32266124c0d58ada97df183430884ad03665ad25b9c6931fe5217e42f812295f71754a454ae58c5258c427d8df695c3287caf28fe493c31bd438988690ffa219c1a481230cfe518c48289d909f64cc43a5862928ca3844850840f18b20e846a149d9ab76317a482c6932f3d228e9df88f730c2036a42fc7110e9b165cbc3474398be2784ad08993256519fe95397988693028409186f5069219fc6318ad710662b5233fcd4d0dea1c4c434882d16e50d2615d8123254e1bd456a871315be21a4584882d08061d3490486f51612102cb8b80450e2621a4420862710ce19fc1d783a5122e317c24982f30a020d243a5467f8dea2c242059717008a1c4c43488410c4e228c5478adb07425944249850105e7514cb9e944b05e61d0a1dcc6df21c2241439a435f86be16042bd8c9286bf31c42ba8c6e824727641af8123077219fc572885f07562b5c2ba8a9690bf19fc37586f50e2a21a440a8ae10aea5a7c34997568cff274c42f8cfb1ee619fa42fc5830af632923b5cd590af635ea1e8ce5d0af2396a1afc12307a208041e8876b02461bd41dc871510d221043fe8d0313b2346c1af83ab14e6494456a8bef152e1a4c2e9927d1532100c249917b137a2a7a1afc71106be0e4c42f435f9a361bd438a88690ffa36fc6418afb06bd36fe1d58a972d8a2a4268dc3ab1529340e1e8876b0dea0ee438a88690ffa27646818d1b2d3e589474b96c52c71346e37a871127b6046438a88690ffa5a7c2908e969a07048c1e88c8d8bbe2592634c5df2a790f4605083d10ed6048c37a83b90e2a21a43fe8693074e31a4646927d080645ec1cf8c530dea1c54437874f30c6275c65f4c8d994a275c6564c69992e275c64f4afb9f2a49f23c2cafb1602113c57443d18ed61c4405097c3024627641e883b90e225f8c1c991f71dde1c441c9829328fe233494a43d1824652141e8435f8dea1c54433880510de20f46408c8318da0d7c64543d182460ee44ec876b17e61c441cf839318861bd438a88690ffa323412a83d108061e1463443d18dea1c5443787ab2cca564468d91f5092632c465a8b4b07a24892646c68b2d6e5ed42018c69a3ea4edc98a4bf38bb254f25f7c6eb2b0a29ca3b5c3b902461dac572c4bb21bd1dae4ec83b90ed6279e37a839f13ce275c625476b82461dac2f0953c8ed7048c34589d907721dac1d586f50e2a21a440a8a9b152e2a4c7f9951315311dae6698122895313fcb184123877212a43b583a70246329c2ba8c9882471bd438a8869108220b431389fd2482514c201804504aa) (ReplayFast.packedGroup 6 0x29b272ac3ad1a25394e1d88a9a9c7337d4276488d875a2a8c38c8871104e21bc3a7888d1c71223e5db8583178122361d7888d111e063271ecdf51c730ebc53f4e2999865b545e04df58bb625946fa4c41916a17f46204df59bea176ca9e4b73843a2dca6facaa30b3a38a42168df49c531ac427880fb01de616470ed3051a25383e979963e9c1315bc11780ca98fb330c2c18c7c98db321c2c18c6c9c0730042c18e0314fe0eb454d4e038762380a703cc790b0632fa658ccb10b0631ca701c3af178138066688cb9195a30ec31484ff1eaa314a6ffcdff0b065a9220fc41f241d37fe652857b18e937f60f980da99eb4cc47bd8b4a851354041448cf4859f05a41674df98f663a2c06782b896b3174c2e5465f882e30420a8c70902a10c5e5ac977b00a2197a189c313062d093644e824c9183024c4604df78e6a1cdc2a7866a9183023c4604df38bae4f426f7cd79092636826f6c093011e032406991b89bcb024c3d94b61891a2d82460c9dd13e223026f1c70901b20f246b34dd78046009c28a4ced8d4e33b26d3c61512c235961e3873682a30f240a883889a07580ca9f4bf79676003a5c9c0cd0c0d2da62c7948096c3003c9398790847f286411f818094f329e453b8a7b2d8a29d2189c3131c1e0c4c5fb4a7d94fe29f41068a7a8f7b377470684931bfd1cbe123940885f347140d286dd0e5e1caca1e920524421ef40dc81bd05f2456c85f80df27212d7e6d58d870ae236525accf112d5d061e0c38b5e965b2cb45c9418796b20e8c0c34b5f96c22da45b3839d16bd2e5e3fe8822966b50844c54399902a21041cc96ac9047208c428801e966354d41148ac909ce2ce2597cb6f1b4d0cf6028833c91471a3c4514b2d90e2209c437874f003e2e5a0c3cb35165a2cbc0c38b3087330e649214ced8e0a55c4b5e8d650e69337e6728cdf1a06375c6764ce19b02360c6c28b6f19c136d6a7f86849aef0f0cc0a4b0194c22c04b7f8aac9a7736a46bb8db1073a361269ac4931b69240648083a3242134c6676986319d52fde18a8bf696b31bcc5ac4d15a87634ea685cd351a2a34c41ce8d0a9b6b26f444296fe95ab18a456a834696df54dcb1a96fe8c7b360c6d78d751b6a18f46c84b6b96de2db4c318b6a9bb713e42b8965c9baf124c8074d899bae39a26b9d5eb1d0934e66c4871310d234e427d883310ba18946b94d399b0234e46bd4d899afa36240c38d6c9a7313fcb8146f98df2349437b8d388df31be437d8ea28a5f124c2f5852e9a373a9475d85711d0d04ce0658d1b02652c767598b1d040a38226ecc5711a312e9e5c88ba7173e15c45cc4dd78ae2399a58dc17b02fa1e2a582cb1b160a15c45854dd5862a3f126e9c227116a38b26e8c3c50335355e06c83c51aad336ebbd8cdb2d99373628595dc9b97582c2914dc7893a394a31fc44f0c7d09ee511827a98b7316c73742a985523b026e2d6211aca4a6a42fcc0d1cbe026c5824297852e3d6442f4dc1a41a27da6dfd24504e61cd23a2c19f03e21d126d9c9772329028e30180a29ab3164c7124d1b8dba503c8844d039c0e339a67dcf2b0aea15fc6c54cdb80a6197a60ac4172b023052644c5f901b5318ea05861509661722154cdb30552307a522d55317ce172a32fd77b01720334960463f8c4a197ca54863e946f38f4c3991e68f671ecc16e4a2394463a1420784131cd5288e20884131cbd285650a8a23148a15c451b4c61ae7a3afc3414c5b882e3a22622c4f92cb9236ec1382da87f30fe42b447bda43a1ef48e245658aca3f723c8c8db2fe100068ef913d238a481487d8001217d1e2e3c8878a98733d7c7ee846f210a41ec61c81a9219927be85889ef005d30e686d846f21b9309e0158440983714c4393865297ff4c1c1f04bf385720b7a5f6c68b0c62194a59dd2712fe12ce64b792ea8acb159414d8fc096672cccac54b37a62e53541f04b2b965655fc811829d22e52cae8c98bed22c52ca65948b390c522cda594cb3b16622cac5948b2f1a424d543894bef80ae11025b9c231044d0c8e1748322966721cc74a4b0988de46a257dc3c301b50c8e072829d06464d2403a47bd8d0248823d0c0e505d20c743de87590f42607a572d021204e1a0480d4a4b9496424256ec035006641ea46dc8db208d2b6e5c784931745207e40f87fa80db174c0364ad786021aba56ac3b32a8e5bf20b5c16b23852a7620996ef25712a3e7a986b288eb103c227847493e7264c4ad904893cf58d438a49e19a82174c2fb89d79ed2127403689bf8056066a4a9c70901ad245ea6589f3132d226614f92c690f3160c3089281246512ee95384ba90bf0c2c39a474da0f2306ca3d812b0262264a091c1233055046e08d874d184e0e8466d476799c2339c674839d19bd1d361d3839f18491d0e04795188197174c06546cb82ea056c035c50b0e0e01aa33fc5a1085a17be32986e10a69103636585228237046c994418d8d66184430686b922a20bb40ec92da830f15d4419412384ce2ffa08dc0a10236061c091818d1d06103410086f5074e0e7c6228c53189615fc4eb440d830e046c206948521bd1406049808f05c11036050818d830e046c86f86f5031a3532103c5d71fc1063638a8869108220b4280411b814242bc0c385e512ca061c091818d040e046c2ee85930d2a1bd463189fd08065fd4712411b8dea)) (q (ReplayFast.packedGroup 6 0x28644458b452f4e2d0a445c32d2d72184614987ba86bb01c487981ff09d25adca1b8fc71a25026eb5c87110afe391454d8c87169a32fc27496b704fa50dc7e390a501362f02090c07103fe5f641ae8a9314aa5ae454f86f521e60264090871310d221bc3fe883d09ca4adc5488699081e49fc97a8a9686bb01c437a81ff2fb21a2c87986eb02421c4c43487fd09ca18445a28b43081e0d72308d0f303fe01c4bec81210dea1c4c43487fd10de20f427287f501325ae434586eb111618444398fc70e5213ac92e86131671184695b869925ea18445dc8bb72d8a2ef2445cc8b18f25b143438ca88c231a2c95b869925ea184420186530db60ec61d887348c2349f48438c828b6328644f841218b0215d4272868718e101c62d886f503fe5ae4bec829321e60f34446871310d221c43fa87fd104e0ebc461807114be299452e840f0a4a184430684ad075a0484b594071afb20f3444583ad075e29d453f8a77081e01c2461d7bf09d25adc36d8403286e4cc47e396531ac20d9c39a87371123180c113488d83fe43cc2c0857f0aea2bbc27496b7286e3f1c6b083672506596a445c32d1f8e23fc3ddc3b7165605ec7c945b183fe5ae405d97d9052643cc2d884e50d0e1bd43898869075e1ff434586eb0f760eb453c832d1f8e23fca058b2a8f77297c53196c514b916c687987110b020ebc27285b10d0f4bd4355868705724052343d3e5076313ac6b041ff959e07fc1d887bb075e30ac04c83af111a1bac3498e711862124c45f8687186d1eee55b8a8b1556479437586931ce22ac424988bf0d0e2ad21d8c1ff01760ec44488c2c87630ec40ff83af18660264480857f0e3221bc3a7869330c656d461b43b183fe2adc559857f0e32240443786930e9e618cada8ab483ff0ec41d780bb03fe1bd43dd41ff87620ebc16383b10dea1c5443483af03fe0d0437583ad11162a143498e71162622ce27d885d0c46615a445c3b10dea1c541d7886f107a5bfc1d08acb07620e841d683af0c5a615c53841ff8dea0ec40ff83af01761eee38a886f107a2c0cb0c88bf160107fe1d886f50e2a0ebc1a088670f92452c438882710de1d3c87983cd1166222c3dd81fe91670ec437a8715075e0d0443387c9229621c4413886f0e9e20f487983cd075a22ccb7f88c7118501c61d680711801231e31695b530ae12ac3dd8a7e91672c6445987ba91872c5c4a487ba917f1a4cada43b1813243445b783b1153e56d43498d1287630e941d88c4f2b6a1a4c5d94203978a1a4c1014891875e2ab2446c3b117611eee2bf818c8cff0ebc1d08aa688f332049988c8486c32efc1d88a9886bb39c467a40bb817610b43dd83611bea02ec216928f06ba5b042b794a1102611e42bc867f0e4e1edc5e7467f885a194c33f862f0c6254945264813987630ac61b8099102630c21aec88d017610b4b60928f06ba1eecb078aa316de2f8a1aec42d2d824a3c3dd835c911b02ec21687bb1b190d8605d842d06c21eee3498ec90dc218bc31887ba90f3330c5b78cbe8f7710bc6f287ba909f2d4c04c9863169d0d8605d842d251e24046c683610e4e5b041ae85a10a6213dcb288be30c52583a2f7d63b17610d8605d95b50dd610b432986e10db625f49478d8d06c20c4437a871310de1d3c1ae83ad0bdd1eee2d08b868bdf1ae454343618b422cac8be81710a690d7604c8aa316de412a0ffc1ff169906d61d9951c817702ec34990f31bea06d41b08e392d723f1c196884f0ade17bc1f083b30f761bd438a88670f92430413e83af06ba160c8d245ef99923a3c2f7484fa1e602ec71c901506063f1c47f81b5065a0edc7848361057637d4595858f02f60f844278479075e2abc1068ab0909f0ecc38c88670f925ae4860827d109e0ebc57b484f8e32219c3e483b3218209f418296b921e60f34427835d00e2100c5f682b8909f0ebc8d247bb88f2160c5544479875e2aca038c71910e2209c43787e910d21fd443c860d08f212b40ec8071075e213a1b0c1b521e602ec6fa87bb186630a42c183611f8e40541968f0911fe0c0c6188b2b041a163c61743618d260d8461d47bb9bea06d487980bb0dea1c5443488410f7631b444696b9202a3c2470382a71962026424988be911b1a4c63e8203840652523ddc1b521e602ec3dd8e391f8e40541968f0911fe0c0c59583b70b1e05d40bd8deb1382510c4468a99041a2a5a446c1ab0366432c86347bb9bea06d405d869321e631d43dd96b91f8e40541968cbf11fe0c0c13e8b2b2a7a163c2958ca50ca6113c63395828f771a4c6618361a00a080e18882e305ba23fc18189f0836b06d410182c787422962101c3af036907fe1d78a64836b37d405d82bb21e60f3437597b7169a230c4638a55167a1c6437a8871104e18440ff8203036a2d4c80a8f09169608345a485030e0e36d20dac71910e2209c80287bb1f0d02ee6fa8e03036a02ec1b08df5058e43cc198868b11220ebc7f981fb14f90b1e6fa80bb21e60f3444641b5875a02ee1b080bb1bea36341638bb7178229b45d8887909da5ae45e2902904fa06d485242c7ac7637d41b08d8d1ca61c6443787ab01760c44276868b2d7240a41d88a9f1fe609f454c82a1041a0b1c54b858f21450d866fa8e03180238e472a90f31b1a396c71e871910ce1f24b5c887903fa0ebc1f08a6f15060ecc1b04e5ba416) (q (ReplayFast.packedGroup 6 0x51c1448ded037d051e4098431084201c445f8195145e1a4c4a08ded12b61c241448a5d0c62264c0a38389078e4e3417082dd014e0cea0dfc9651d9218c436d86e30dc21a4c52b8993028e4da41c481bf271a0b8252ed857145d06564a08a2f102601c4bec97bf277e290482c953d114606549454813928228bc8468a2f0d2619544a08a2f2c961a4c409932123b90e0e0a9838294af02b4096943885130a247994a2f917e0282505c6f30de228ba4f9cdb51a2e3c1c16d49a5809e37e2459c58f116525f6281858f170d250645f90f2920317fc83348c78346452245fc071078201c41c588bf0c5a5ae4c2b83dd2a1235a245fd041071622fc1c58ad707b9230e389886f0e9e1ae456748bf8d165efcbec8f6517e110e621c842713e522ce281881d029e49cc7408427183522562f19682911f3964aea488d8452177c9ba488baee24e722b6c9ef005e1b9422f856c90db07b447841b590de1d3c0da903290275eac32a47bb8782359a2fac5ff2ac512ee1e083db845e0e2c1ed4357825e08845ff411d99f60e8c08e421195fa0e9467d42038d6a2b3a0ffc3c10e12282a05dd2a71bfd01c603886eb0176178c10840bb817601c41ab820303fe241467788bf10260e8466f8cea86bb33bc40983a11a61080e1ab807102361bac34597d912ce07fc101901486af01c437585df042356140ffc0bb179904ee1d08d74817701c408d813b01761bd40ff930f0e2a21bc3a786932b6a618c43641ff8d261bac3948f3f1f8e5f640e18f92836b06d41d083ad17c6618c5f241b58132618c825413b8176393a078c1ff013102ee03880bb027606d4078908d1ee60eb4bc785790b064a9c5fd40f1836a01c409d80f10176423437a871310e2209c437874f075a40cc991978f16de0d720dac071097604ee09d80bb01e20d5c09d86932b6a01c409d86930dd602ec10886f50f761c54bab81b50afe21a41a088b30be91eee0788211036a04ec349807101760d0437597572b6a0d5c2bf8eb91d5a578475a41b5827606d446f45f59d562dbc75441b5827602ec07881b506af0e8434995b519c106d609d86932b6a02ec201821100e2046c09d86930dd65ed4bab81b5079a0694bf182930dea1c4c43487fd0a4a4cc437a83410e26219c3e4914b10e2209c437874f06ae46248b2808d04fa063475441b580e2046c09d86930dd602ec10886f50e26219c3e488690ffa03c41a087290f76100c76486e10dc61b6c318862d0d0a5fdc47082dd037e07142fa8325022e06d46b348799b2e4cc46bf47bb8742367c9988d848beb1a4c3188993015a5fda108c211027517be1d08cfa84232414038413b817604ec10883a1075a5e3c5ec857f0bdd0846078903282770844038811b2a4a03c405d83ad0452177c37a813b0ade3ea424f91ef0e2a525443383110f924c8c98683b304e61cc48608299053a2b941e1894082771bd438988690ffa205499185f5027607fc343c3a117b9084605d83ad042203c403880bb206617bc2b78ae1023917be37a932316de1c4c43788710e9e209cbc7835d97c60d26382801e842301c4078811b06ba17dc59840f180e2334c03897d901e231a408d9015120a080e66a82b881e31bac038868b12ce5ae405d80f106820eb41d08be317ba57845ec40f181760eb499140bb80e21bac07885e32b0a03c405d86f500e20d241018f7318fa084444742038dea02ec0788349013240cc5b78203085a5b04b6a8bc484071c4c438882710de1d3c71496d5003e1c141014349897601c2078c099017601c437a80f10d26323448285ef0e2621a443788710e9e209cada88790692327c65c8c5319a213eca3e45efab6a21e42bf8c9f16de326a1a4cb6f003e183465a87070bd632a2078c09901761bd41a4918116de412c382809b0e2a21bc43894950e9e209c18a80f1003d0d2605d809900e2046c37a85df045254d41a485ef0ade38247d489a50bfa0d7c99584e702524b04a4b45ef80e208a42ef871310d21ff440a8687166217a42fb85ef19023ee464246878e2621a440a87fd00e208a42ef835d0bde18465dc83a3188517be23c81ff270911e65df83a318910d7644a91472afa4bec0ba97e7272a19420ffd6ad1f6a4a8a05dc07119a61a2c038811b0dd65f6405d8fc726a63e4a05dc71100e2046c63497d92d722384a9e80bb1c8a13a4b5b892917165e0c6e940bbad7201c4634868b0dd6259c05d96b68243325c6438c75081e5f3a05dc6f50e2621c441388670f9221bc41e88690ffa1fd404c840308f25f3c825860d0bd24a9456a8c48813736dc5e0407181360d7403880bb25fa43cc0ff81211f8e1eec50c832d01365ae405d97d905261a2c3758711076e15bc3948f93045e058470d806b0bcd0d760ff80bb2fb243cc38881211f8e1eec722868706bd026e0ff80bb00e25f6487981211f8e286404d96b921e60d74530409b875e026a1aec32d0c21048605d80711c1d026e0ff80bb00e25f648798b470136383a038c1ff21e601c409085ef0b020d747e38aa90f7713a4a1b96b68bdf048403881ff2d725f6414990f306ba0cb47e38a19075e1eec52b435d824201c48f2412180e207fc09085810afe30a42728c32824301c40ff8b3d2fb243cc2f7809b9f8e2864445407186ba1bd487980bb03fe5ae4bec829300e2048404d871310d21fd46898fc7012e) (ReplayFast.packedGroup 6 0xf0c1e28187033e54144b787d7044a4d3c053840b020e1c8c3938ab905b6236c2978363023205d40b8830309ee095c4f88b9084af095c38c8b2b10d23e34596435d8636061c0cf835d020e17c431ed4e3078a25bc048808f2a462e922f8c31b033e061c1ae950512de041e112934f014e1c9ca9181cf020e5ef21aec31b030e067c2ec835d0656538c4b78091287d0d760cf85d906360f0c0c3950506ba1c14ab8896f269e2a0405387230b86236a1aec19f04ae0c6c3a98c511a420d7428285f10e2a21bc3a78b6b0742213a2f8d0d713e205f409c440b814e22521aec753063601c40cf81872a0a17644b78225014e05041f182db271a05d40b8812d005a11a42218b608637061c12b8071033e56cc188832b064a0d7434c831b0be219a43828f210c7a102c37a87671a161a5ca1083a12d411a5e4b9896d12f600744b44669833e095c0c395b3064a1abc1ae45f18d5e3c8430189990f8e278a18dd5b3064a54d418d89d086bb01c40cf81872b660c9433485f10e6a1c1412b87390bd21bbca0d831106ba18f69ff82d711290d7638a886910de20543a7835d0d2e0e841a08cfb0c7a34e46b8469781321ae470046698e6a1b7439c85d90c065fcc4cc45f1aa6a21b2205cfc51a760e8453a8cca8637387c9f1418784ae01c40cf81870d3217c420583c50636393c34b93ff179a40cc5e186f51baa19a4548469faa121a7680189d08be3061c12b8071033e176434b89670dae1b4c36a840b07861cc42e495e5093a1abc01694d50cf5102e34c95b306222f34605903286c7424c2f8817519b9061e12b8071033e1a5c9ff818708162f0a0c3c071033e095c0c3869706c616c6ad9873520061b4cbab96dc86c70f1418dd5d501de524c44680152f79061e12b8071033e1d4c34b93ff12ce1b4c06b8187034a0f345e1861b2d421c5443788710e9e209c53a8a910746244c4878cfb031a312a12bc19f01aa067c12b868f065a21cc9a795b3078a089cc17425784ae067c1b186990d4e297c18d8d21179a393c38a8aa310de0264825883d256d0c6e35388e103f6033495389350cd21cc47279261063514be2ec90530a162b84af2900a86c7095c038819f06c6297c34e852f075a0e84bc78be5308616c2297d6a10132189c5e686110136393cb268bb3177a2efc1a2852e8d3b4a9c205c40b0cd30eb41d0978f17ae0e745ec440b81322a445e697271c9d0d8e038819f04ae1d4c1b195730bd22f0c2058e4f0c3709741d683a12f1e2f942d8cf4d17b5102e04c8e4f2d42102a1b1c071033e095c52f83631546393a1b1c7531a42026472783630bd2102e308809b2c9a2a845488b51001d0d8e72787531a420c6e04c8bcd20961c54b26886f10ce2ecc41e87c915a9097eb06873284af067c12f95350d4e31dc12b425faa6a2aa45434257aa6a08a42758b38833f067c12b8aa7119235a212bc19f208216c412b825f04ba1a6456786b31b7a42da12fc0710b62067c820825f0d320f0418d912721761c647a4961b246615bc0079129071635a40a7894b1de2436218dc9591ad1097e12b819f20821a641e085b11c3a35046f0825f04ba0e84b1983af159622846bb8ab284bf19a4379912884af067c03888a9128a35a20cfcaad033e19fc558819f04ba1bd451a419f8d4a16c40cf8ab10132189c03886f50e2a27f4920886910de219c5388403159e097c12b882d102a29bc3a787c922261acc35c974308161a7c34e831b0532003c55a83b306ca0d8c36783450c3648d49048c48956b01c470e85b1033e2ac438a886914de02644169743001e21bc3a78acf0d661a64538911313fa100c55a87350e4e1b7480c4ab58e2a21bc3a78acf0d661ae434c83110e6a0b741718705143245c2538ca7114dd29d653a8c8e950725c45414a618afe007a0cfcaad1562067c12e895192a228d638a8869146320b44f9d091216d254637a867e833f16c40cf86990cd21bd4352cc25074a2a2a334c71510de14e64a88ace833f387455a92f52d422ac42d8871510d220b404c89fd08062b3c894819f0e0a19a48898a310dda176c55a83c325ea01c4a828a350b3a38644f98539001e141c2bd8b3a8cd3189c3348a7f18560d14621419f8b622b3c5588099078a314453086a5033e2adc18883d329c641d48a9913503562a7a55bc5db21ae27c40be853894c320b48898a610cd22dbc6154ab5adb623844364ab3a20e036a558c071155f22a487c486d8e7217f44b893588b6338747e385b10782558c82c886d138116c62d88aad954e43422d8c5b11c392aae439982f16e62704554c4eb12dd2a9e1d782c695470974b198be295232f045dc839d17752a1e39c85fd116a4d62542cbb117662f145de8bbb068a189453f4a8384560f82352c5f70d4929fe2ba8c0894fb54d46444a799dc63e8c14f8f7894ef0e9454f4a7599860e7464f4a71873a449a537ca93074a310a536c38b1665298e1c58fb28b630cb480a8fc7060616c2419c4172f1220ca530cc8b082e326a52fc071255a01c49294a5da03a11bc8bc4539a4aa05c429c4a57852a0c241ee4a2f9efa3e3c14d8ee692830c341f049019c4e0ff245fd74f075a0d7a409cfb30e5106d60da871480e301c43168a5c8ed70e843b58575231d0e2648290f2837f4a9c53941958bb224020a3c95b256901c60ca8941145e1a4c40988bf00e2)))) (q (q (ReplayFast.packedGroup 6 0x2ab62f1948f2e5a19cc2848cda95570e9c12e8b7e95530e9c9134aa79d6234bc13e8ba2954715e4aed47678bee1d9a550c3af15752a6ea3984ac952b1a449434a9199e20e8461e4a8b825e6112543c3a719ed2a1606780cd079529fe95395a5286d002e3bf87dd0a8e134c005887c94f3227412344b189625d220f5c1eb03da455253ac0d9019a0cea30bc61713ee2d621fec3fd093929c65c984ee94df00546134a5f819e03341e5970e915f22bc29a4a5d98a2441494d4a5980be01948284a4594ba45da51ad1d10c99030e2188421018624a2091c5e3025e048a496c92d038d24be89f8ddf125d054e37586e10c5e054a497d7e3005e099c49743838d26005c13380b12fed054e387895b070600ba061c153121e030c14846538d2618c4132865290b31b8442c88ae81d703ac7754a07903a116c526490f8e1e243a4dfc6e9211d26962ed859d1efe22bc2138530933b176c5c249998c524d924bdc70d2cca5ae486480591fe90a2e1458be68e9b1d34038443798ce5cfc3264425884a10dc4ad497384f610ec8c2496d812e2ae24b4d2372fc92546606811f1511243e1a697ee89370ff424d48eb8c0e558a31fc2610c7d20ce2b98832915313e42b9961e911f3af462a83af15a121b64368bcb07463152436c3ad17d116c611085b0906713e437b954490274e1c46e84ca8e3f33148788ca08d9753fc3d943d19cc60f42350c14f20820f0495e94871de26094c2546698d2a0b542f8461b8126023c16f44fd9a821c246d344c98122024c047952305c1009e009802708825fd225fd125236d0d26020811a860b15fcae195c709f90be60bd8175297505be82b841f216904769518ca2808306ac1a4804115b206ac11081ab00821bb41a4811d07c217949e8900300ce4ffa08ec1ab00820d249ff83c500cf1794097889503921324bf2827e808306ac1a480410bca1a54709951b01661c7c1958abf039625bc4364041835608840d5834905f20f8c0b783c5078623ac0208d61015212e409486cb258101060d58349060a05bc1e183c50c7209ac17c871107c6179425f872911d60f340d2811d29861c64434882d00820f8c0ba806680833f540be85ad08d6186c20186431ece3cf47918ee700825c2a30dc46b0d41019e1f18171079a19a403344bf83560be41f1816f2a4a0f141e183050692179431c87230c3612e40e5815b025205c40ba92c100d604744198705097e13740078bf70fa21e4230dc4c506910be60b781ab069217941e9881302de06ac1a485e50e4603eca0c416f860a06ac1a485e507c205bc05482f90d1a0cdc6bb8301283620cc5c8861b13a520ce45483ad1066223a454cd210e222ca430d8a849067096c72742f99c261cd418086bf066d05be0d5834907be18e4182826b07c20c442f284b9039604640b790f702525f04436868d20064b0436588330e3221bc3a790330d6a1a6439c87350b8a0be48c5486d9c261cdc39a81f313a1213e46d8af090672e449c189d28cd30f8c0ba8a7880cf3ce47718f7900ce3d8a2d8c12d2e190d5e2f789d2860b06ac1a483570b6237ec18286688b6306aca9a87670bee17f4aea80a91ac2036c9868301098a16c23b3d53504521384362c6c5167119a6a9a84e113150c1611485e50166072c0f99535133a260c986830512c10d5e26f8349835618e408383d5203e0d2437685e327fe4e8c16a83568693041c12a886d069219a41d091750c721d9c37a9241140e189c20b8d828cd34c4437a94168693041c12a923f11520e846ba86690e3221a40838255115220b4a5683a110e2209c437874f0ffa21b4419884f1b020d246bf486d835632740d5863907aa0b6c2b7890f020d0b6e436832505b5243e12a86390e3248fc434882d013234441d081192fce190c1698d6b10da169c00748db805a4f5a454c10704aa223e38c8869105a2236848809890db08a4a9a8fa9261a032c683484f8c720e8469d475390e2209c437874f10d21fd4a2a818c8d433d9c7e18ee71aba3cf234bc88d111e4b02334c1ab0c72041c1ea9515065a2aacad98be10d1e13bc7c1975487ab09ac08341aba1e619a40d585e10dda499c70e41aba16e06ac35083af0dea189c1d0937114b106ae34b8e1d0cd21a5485b86390d421bd43a9912722260e9438a984110d221bc00787fd102a136c56783d50d321a6c62795710bd260ec0d581b329be52ac62485ff22511d4e85b86970d421bd43138669151a2a6c54a8753068a15fc38a921b10d2217427d8a990bae165c7f046978d2e0ebc34b86690bba42dc31386390cfe0e8488b86f506821adc53f984115864c0400746978cd242dc31c86a122261bd4c2086968ea75a845468a8b152a2a5c1a28a7e8d4b0e94624436186c20ebcb2983608d4319fc352469789b2003a336c3b315d519a633483af0cd217c412a83a50cd919be43988a68cdb505c37a8c248cd319a42f8825512a119a654586f50be20954a0b463d934a50ba291c4170a4517c608390f28ab72a649048a9481375e3c04d43b98bb22912127c24f077114be015855a82a30d340a845298dda5a6202ec50700b9102e710932a86d702441b543818192441a1b1d40321a50d76376866e86370f041c042dbaa6a14a212bc6e90cd9067e3508b14830f26fc24e4107833e03540cf81870636041c195863c820f0c6c1ae87310e5a) (ReplayFast.packedGroup 6 0x23c20a1c5e516a60e340a18d7702a60594a128225042a25d20b2c1530bca1a543468b5320064d720a9c5e500861a543918b5315d609ac36e8dbf0dca1b8403341438bca010c34a872316a60e34575826b0dba36fc37286e114ba019e57985b117d5010e57586950e46010c2f297f3019e050c13580671c9d050e0a185f5208207fc0a5837682870a54382849680cf010c07d8043044a02a425c83e302e227c2021c5e52fe6010c37e839117e9010e0a185e501465fcc06d896f302a1d9c346869515d60f340d280c302a617fc0b287692b660bec993822113c6019c0218e7903b645ac8c6828106921aa434d8d1a850338fc15441db8e3e2bf412e8e3e8087010c57e83491785010e8c291832286462c0eb85ad02ea05f42358b31204a010c473416586162b5c4f88bc521ad054e527873882871a54727410387da41bc34a941d269e492c17d80a313a9030e57585e504d602cc34a924b1c26028c4b8868905bd02160ff8312801b02140a1919d06b601fc23590570206003485a8165237d021603f8143028e0214487870f0dd601444c98a2b258609a44ad8247070a15442af939509190036081807f20ae050c45b8147010a46741ad863908d6090c9a080c3216a47ac019900d267e563c3aa8757239e47d497187db05d20a14140800d083a128c33595e51fce280a081c14f028601fcbc28147010a243c3879833070a0dfc5158a05069609a419c805502fd02160a1919d06b601fc29d846b0122024c042808f012a42d482b91bf23ea44d406e82ef02ca5e140a78153222a47ec0ed810309a105969cf900c82a7050c45b94228287051c03f853b08d609040a9865708ba4cbc1ad8a5902ca0244049808f012a42d482b91bf23ea47c489a80dd293e13343f087df24ee050c88a837d23c6077417841658dd6054c316814704824cbc03f97812a0624a4515973b2cca3f340504153828e404ca7e80d30482030c42a8b9502a6193434983dd0141054e0a3901310aa1b8ca3c414782a6051cbdf86312d6e1a2cb5c8f2700fe16547b2962b13e2496424291452846542c7f2941b07a60dcc51e88ca82a7051cbdf96b708625ae479380710b2a23a44c981492289051e79380710b2a21b42ca8f2700e2051c03f97e311be615c3498403086224a431186e30c5a1aa47998153012e059416e87b301da50c4153962b16661a649e6833b07260bfc8f442a7975a2ebc5c78adb0d3611143414165812e0a9c16689f1175a2ebc5c78a9b2d45054e34997e3285d01fe2ca87431e4e01c45d9807f028f024c04780e90d260b82074c08f012654244ee890680ff1d0c79380710b2a01fc0a9847f091205dc0b281712b62193cc2b872701d2051a0a9c7430ca201fc2cb81651771051e0e78aee80ff1d0c2cb807f028e1954327847f22da264a0a3c07f0b2e1d0c0a3865114121b6c0a48a46828f16540a9869300fe2ecc21081470e0e02045fa8b1482a71d0c03f84870ca25b04318815305252ece3a196b72f7e11fc21884892b622f740a4899294a3071c2f34a3d812a0e4c08d91f5147a29442498a0e8e871d0c5d9804b17c2264c243959097c31d0c5eec4830b2e4954ac886e12b62612c00d4743890e1d0a58ac33502360e4c18991ce8e874f2c45b874316292f160bb83e08e87012c9e580250126547c3498743235a5dcc37192b511c12c560408bb300962c545e24bd982360e4c5ebd3250d5106d637881b4979f088470e4bc5a5aa13ca5e0c1c71c392eee011802917f9280e50191fa9767121c5d94a478906291a5dcc4832b612ede90990c3094a487a5d9c597090600a40a4942c976303440f98005005d2eae02193c70fc21f9493b875f1e525eba5d4c61909dd2e4e3ac8ab488c3129405a43f794321d1c07442b587ee4e1c23082b504764ccc0ce42b587ee11849c38115056a159a5c8c94724f214f243ec0ff10f9082e01c820a971740b406e93e08e3f274c38f4b87894613ba5b9c2c5083d2d869b1902c909f54544274b598dfa58849e9873488933c8c394425b862a096c2244b538122023cb6549358e6a028c49a46bba0de1aec4c14b3399e62b5c4f84b31a1c63ff414d90e6965b15cc9574b2b95e62f9a594c4f70b9e39f2590c6eb211d0ed608d8e0d1a7a0ed46dc492f925e0254064953510e6507421584f4925f08844974b19864a0f82206c64110061032576c3af15d92aee55d811f1a311156afa8c90870f17dc2ee86d70da6172c06b873703e20c344b04117ae32027a002c6e10dc6045a001c4d50cba00141c3800d0006621c22a4b1593265a42589ce1b2ec92c2e0d490b493db27b411280da960b09ac7be8afd95fa52f2581d0f504d12bf657e946d2cde2f2a580d00327a90d0e1a1834516792bf65d4946d183d2bbeb348de681771c4405d4aeb8dd659d205dc0bb1c891bfe31686ff2cfe16e4185927123410e361c681fe95cb31c41d08d5a95ab54ec7854ad19a824bc406d4ab981422ade1338265005d2a2657e8b04848b362472f410f848a043a52dd48314b529ae8ed9063053a46a22b2c56517562e24535937d173d15962b28abb15122a945858af516420964227827d22c10ffe24e83f107fe564248ac0eb138119aeac8862f09390dde18583770cd60db448a4ab580ca023426692f895670ba414c8ffa84c708dc131829931152ac602c8053285d)) (q (ReplayFast.packedGroup 6 0x5cc09983870332239497a85d30b92465c98385f70e72061c06b86dd221207c43ba80cb0b4e174c2e486d312a6588425a98932922384c0bb83f705090e1e09985f70e72061c06b86dd221207c43ba819b005605de2e985f70dba172436980cb18c6384cac9937282e704cc06585d302e6137c05486dd0da6318a054c0a90d5e035a0b9c173026605dc1b5806c82ef032c2fb85d30dba17240bb849c86d717dc39b80a901ae07c41b586ae82ef167495041738266032c0b981870bee174c0bb86dd0da61bf438387090b9217e48cb8c631c26501424e85a7070e3a9c142818909e10e1e36e85f9121a238c61186ae850b061c2fb87391d4e1dd417f83091dd209b4142422d9dce06e67e5846f1f8505de05485f70e6e05dc0f8836b26ed05de05485f726ee050e26f806c826724340bb81330372442436e81428267174c2fb81773032061c11692a902661b7430b437f8ba617dc48685a919fd05de0bb822da5ee0e1c4a9417782ee0dfc1168387921a26d21bfc5f70ba6035c36e85c92212137c1118dc0845b05dc48685f70ba61cdc39c86dd0da61aac2e49109042e27dc01593d1093905de1bf81870bee174c0bb91550e6e1ce49f286dd0d321724884848f2986079c1168f03070e046c354986502365fec69f881114590e1e8aa8392870b1aa4bfd8d3f1a4a01a44428c6082ef2434512838506124bd406b86dd2212530c2e985f70b92465cb108187070e05dc08d8bd6870f187c74843858bee061c693437f830e17dc2e9837f0b9a17240f386dd1e310dfe1bf80d70dba442411189f70056080424e437f83121abc2e989650bee606c0c3825f823658420c3c37f030e07fe1148e1c830f0dfc2fb85d303fe0e1412f8739078a35842708186870b07fc2fb85d3070a033427089d6870b0e141bf8d6107c10e161bf86bf0d3d07fe2fb8385261a1cdc39c830101f607fa1c2c0cb06fe24341e28d610786337407d83b686ff0dfc486838707190dfe1c2890d05b6065c1bf83c319ba25c41dbc17525f50e668ac915708de405a1c3c5d3070e499a1c6c5d30bee0e141c685c9093a00ac0cd89f7019a1b121c6c6dd0a26374439b43858bee174c88485cd0a2248f424e437f92e24c321bcd07f19b10ddea3d807086e7128c2f8433986064b1416e43378bee01b40c394d709ca16a419b4187830e503219bc1891fd209ac2f88afd12e50626375868b1ce20622189c02500264852178d56321e509e61a0883283130624345827883131a2c19c836f0db64a4c345833906de0c4c27280190c5a49cca8582f10c42005c2ed85df066e137c1bb80712d6e6204c058181031253c41bc839306e657ba1bccfc707163d942b2437786720c4c17886210bbe099c70e436faf72193a19cc4df09ca1a2c18982f10c42176c2ef84eb066e1bac81583390c9a48bc21e964b04d2488c0c0818906ee0e4c1bc836f26710ce617884e5066e0c4c31085df0bb6137c345902b09d618bc318862d24e619243c88339030209a4360837790e660bc9e189c086733f7c0118b390d810cde272831309be0bc434586eb066e193cb5b86e30db601349fb85db0a950cde272804b09d6020a19ad1351616454a189c6eb0d16496a186c68b0d850bee55d8c3c85e31a2c375925c85df37bc6dc42cda3b646a488e9159240622f483142a98dd63d6a153cafd1ee1017602e8e48850b046c1c98afd076e29145c4423182362b9a10ec231043a0a066bb80da83ff1b7453e41cd8132314c0e68c9f050232e427d81ff0dd64fa45678bc915d61a4c64790352eae330c94c871910d220541cc85b324521a642f4939b19590a060ff903304e71a4c3758967159d07fe6a98ccb06920e2c665834912b207fa0e6cacf039a332c2f18965206507360e692a7195907360e68c8f04e6100c20896871e6d09ce37989fd0131076e13282671349073656786ed211e46020b2d5411ad1054e4e784d91c7d040e37889e70cc1030e07294c5006e4d42057d17b2b6a402402c93ac810f11f48044043865a25944e0822b0432089c716403f8bba177c2f8401180221794265803f0b8a072a01fc5e50022072c0cc85e50996126406180112fea010c0d284a3032e036c17280af066a1c14384846902360e4c0aa8313238e42b4886914f239a47245c0808701be00fc0ea84d325d1030e00885e52fea010c59080b3283a26fc5088499032e17145d280db21ea09bc121824113060c0417f873b288e1c14384846917b100462f280430186054c08180b3283a00442e085c71e2235541dc81cd023609040ab816d18f5054e2f297f50dae4d4c10f84cb0b82606a0a1c0a9042d040e02180a08187010c05185e52fea036c4b386d90186605422b8fb302c242aa061c6e912220f1c17f839313063e6c08d8312815f359478c40a98bee035c18687368087010c0578221015102be92480a30bca5fd4709893509c62bea054c0430bca5fd4061810312ce128c05783e104e6358405480f51dce3c144ee8f7d1f4a0a7c20f40af8bca5fd470980fb00cf0cdc4b793ea80872bac39186950d1a010c36e86e10dca36fc13580af200654249ae8066815f050c34a8aeb00861d9c13586dd1b7e144c28285110a1602bc11083e107c62ffc1e283c307821f1c26e817102ea003c70d8b3a815f1b7404780a9015e2f9c579896f0e6e1cd41f086030616) (q (ReplayFast.packedGroup 6 0x3dcc25c44b38b062b9409a8349023615bc74d8d1f194e1c541d683af10d230443f888150bc604e40978b5104422b6427b8e8d03925a0473243438a12141c55b8342826b15bc259838b09a212e42f181350271134609784b9a24e15e487544b3896604bc87944b389fa02842b784b91d9a12cc0388693085a3b2c132826709a113f65548dfe89a323bc45744b989723d84265c3a1074e351a25cc56f0af21bcc05d83a7240e3814339840313f912ce9ab857926d912c637e843e85e70bcc66b44ad8d1e126619386ab0d85125e2ef8e2489130a3482c80da890f0c6435c4343a5ca01c2057c3c72155021e3818f3f0b465b44345853b0ade021c24385ab02ba02bc32686e10c4612244648b4f168e0d0c4bf840f0d5620845a285eb1cfe028c5a544898d161934311853b010e15bcbaf8497074e122224bc3410d16193431186e1074e233c5bb8b7d12fe103c40486ab16ea2dec0518e7e86872d3c5a3883306862cfa244cb4116ee2d5c27c848924f902be201853b010e15bc0578b4116ee2df45ab8b7f09f249f4314848990061b42057c0af074e2d1a057c40302ba13e493e88010ff620f440283a7167a23245a780990df625fc22786290d3215343339544810f1a2cb328087015d121e2d596d10a763cfc345843702ba55640bd848714b608141d78b40890f45642278ed281870a7c061447f80662e2a23ec015177511de3798aa2841711cc105444581f22ea2219c1091fbd109e31a8e16883b348437c4415839a3362202c70b0ad90ff63828df687f305d458d43f7806e22621f6c5751e610f8e28683f882d705c40b543b9a5964b4a1dbc29d0f410e060668380871b39ccb6043878bbe42745454385871647da142c3910b521eb20aecb5d168502be34582852cca057421380ae86ff00dc84a8ab286f70e8405d436b8d26259430982de866f3adc699428b802a0cb44e089032789065e43d80d7271a27020c2c0bb02430e8403941038c5254c205dc2a3198a57240cb8cc3127e02ec0c28041130a32f205dc197198602ec26d809b2b92065c661832d0d1e13a4c178103138256cc48a821912f1040eae4893f12dd02ee1518cc5197e1bc4ae48103030a010465e9127054633140cb8cc3013654f42f1890501761d44090410385160a8c66281032b910bc6c339038832f065c04c429987660d1a145ccbd0516026a0cbc197030b0614ae44197969a30cc1518cc5053232f45b78cbf01361a4c3588197305246642764197853232f41518cc518662dbc65f862d01361a4c32684032a6e21a43fe95c905e238440cb892f224d0bc6bca8ca513a649f2151d6d12b910a66ae48041198a0a64a5a8ca52f2a22a463a96cf2b910a66ae4804111f23312142d6b9227e1bfa0ccc39f00e5054682c8a4102a2390a081c1030081061e210917a820732fc04d90410d3218943788a6d169a330c7e28103053258ca0c2c0d5224d05ce08486e3164210cc9ce4143a1fe430c8ae9121176e22e2039c2f10152312c0bb80731b4504d61108969039101be142806f1b52312c1d78ac701362c840cb407383322d9a037cb6702e636ac19b97971abe0dac6d286f10e26219c402886f107a1fa43d588690ffa050cbca89b3136e061c6c585ad0a42113c596927f1e6a101420a80ff03c601cc23b8ce7026a046403781850716032a039c44f04fa199415182a10cc60bb426b80730c564b7a0c3c17306d636940c381731b560cdcbcb836b1b4a1bc438988690ffa312c1d78ac7051a41641bd819510f10dee19b97951abe26e42078e7f1add0dae14289b913090a2e59091268287312c0a18b6704aa0a1412c8bdf164201c41458daa866f449c2f182850dd6561404d4187830e312a142c28505e305cc6d5428b874e5b446a542859b4605de0bb80a9989626e46b480a8833302a438881871b4a339ca9b88690ffa0eb45ef81990d261fd414293ff22550a166af97952f2e0ebc5638221125e35bc207852510f212b408c896c83331a4c2a48e1122f65e546c58cfb1c81065e35884ec830f02a40cb81871b51065e6d58ce704fa026c895961b065a219c33695b2830f36ac5978ce682ef312c02080a882e75b44065415d8dfe56d20a1d1ff189504ce2f0896481af0cb48de40cb989602a61d38d4a80db40a452b4011802217dc0c3806d05e2046a036c01106fe061c573401181520044382890d1a3a061c2fb80cb00da13f425a8cf880db0044054931f0d5a17dc790890d00da07c466e40cb802217dc98f86ad121a3c842e985cd03e23374054c0a90ba617dc0088f210e0a061c06b80cb0b99035e00880a90e0a035c36b86e509620ff206bc0110bee3c8438281872212032e0f88f188153004498f86ad0bee3c8468e8705030e24342e98d4115a2258407788b1228e27846ac817502ba04b405485c9270e127401682b90cf61274016837b0142420c1fe40a9851631ea008c011026616a40654011802202a406c86af0ba602a40b988e509be050c0cb836b0da60cda054c011121a238c48680110266174c0658d5902e6061c2fb817701521b74384872d0b924424a6180d682ef1b6c05440d78b4e0e4c2478d590d3205fc07a8f032972203408d9691001e61941c240118bee061c06b86dd0ba6172497a96210266032c2d383871d4e05dc0c494b931262034259801082ef17dc39c80d70dba) (ReplayFast.packedGroup 6 0x52439480a505c254fc12381ab026204ac427834f02b20aa447041aba4be1bb43838503048e163c5b480591a021924294834f021e008c55f8180814b163c8cf8149014a0cac8878a7f16d105263838053009a140c37687270d2638bc6808530814b467c50c808f0b1e1c1c02685030dda03ac77582dd014a091c71a8159029204ac0c041598dda00bc1a789932db102c69a282e280bb2b9c0d58ade80a74f2428186ed254e014c3db929124121c9c095849f00ba186c0ac897d0ca61c9c0588707109d02c638380b082b31c9c22d84dd11b6234c171410b91d223344c3405d80ba11740298589254e4f2402694f9284660bca96823080bb162c029929100ba0564246405d8a06162c383856880a74a9c2c593c900a617c402e968b111d017695390f280a710b4281842f0dda4ecc38092a7009a10b44478349155d0136026808100ba014c085881d08be1c3c28186ed048e545480f840112f9042e40e86ed1a0a49ca029c81d029e0134040805d0e1e140c3768e6108b61cba026c81d00a611ec02640538216163c953814f00ba1c3c28186ed290214c409887270a021ecc1f194ff14990136085881d0b1e053c040805d0a064eac8f0905507de2e14526802f24e61c9c1ae8053009a47a417189090301042e2c7814f0a064f2434a8419277210d4280805d0e1e140c296856907de49cc28186ed061a245a058c0b10c79020602e90490102053c2c78e808103140c2168957010102c600b86ca80bb1b8c02e91a7254e01741a6834b0e1e140c376858f08322da4298884f0e4e18f202ec34d069602c402e808f021501761a5805d133a03240698de12a0a1d249a5405d81620d2c1a6805d02170e34017405d86da09bc1a5834d0216017482a80d301921c3c281814f1cc254143dd833a86db09bc085834d0d2610e447797730d4109be094834b1dea02c4137405d8a06178434a805d20f25454a17410b8dda14ac058858d021614b40e7834b06da1ca41a5953286db50bc34a836c8163042c1a580b100ae01640298ab1084a1c9c2c681cf06d902c6281869501622c3402a942e884b006400985031c5e1c9c558897c82170d2c085899d0696042c21284890216467c9ff8d6328de44dc49180ea8913042c6b444258e4e2e12085d19f084a2b54a93950507ae0f64085447d8e4e09bc28044258dda1dcc2ed872912ca1a3c117834d0e1e140c376884f1bd90e361f7881c86db17c4447430d8056008c0148a4d1e5a49ec537830d06da05d41c6436d8a1e0d34014836c861b0054011802906190e36015801528e214ba1b6c2a92f490c3637584250c922f4a094c36d0e120e34186968f02520fd62ff8e51306904a61b6808102520c3424480fb01de11f428680f9130a0a341fa450d80b24b0ca208439087911f6384985912ca0994342953e87eb5efc1fa88b324f6602cbb78ed4861b04a44c2905908fa0c3226ec62f2fad11f614894fd17d90c3623e91e9029e0e34384830d0e6241c2186c129091203ec186447d8dc656421c6c129130a020492b947524e50db683e812982520e341b643fd811e024c048839b2aaa23d21c6c87307821a2ca90864f0dc65afa1b6caeb21e504a606484ef010302041e08128851318b4676414781320e844e24081810204a6025912d2a1d042e04a809301220e6c9e791f48103012c069904101021abc4399521028d020637588b7071a00341b683fc80971c2423e804b2d6e5b0404083c12082359c185838b290d020623e804b2d6e5b0404080a11d921a4c371828923d1020602583c9078e165426e85508097012c1e0847d0102194c05040818216012c1e083c9078e053c2cb80db0102060410f90f28217143402583c9078e1c2437580550216053c2cb984b00d6116c4ad8af10dce04a426e86472335143638486eb1fee140c1238a068097012c31690b28097143402580550abe0e2cbfc455f84ce0282286c55f08b614342cb984a8abf1bacbc0895b005e09048f4447d8e121bac210843112b611f42af86491111157e2ca842b0abe15422b2c4310842256c375845d0c5a109c4f7455f886210844ad96bf08fb1bac23e978108420f042ca8ab9085615460388d5488fb19240a3438d8e1e1bac22e838d116e540c23e8427001a24a41b880c9257e13ca2a6c21507c1152e120938a8a4b0ebc56244fd8d0a0b7a25cc4b927c9134621d844100a628e2265d75b189d103612e841706b21f0c3e28831081912ce1d08d8e86bf236c060956c86af0b8c0258cce86870ebc1d08aca827304d409c8153045e0e1c1a1857b06ae0e2c3e384b30bb625941af800f0973139c4b744b3870e38721afd34b0cd20f821abc357027204d40a983872a9219a49a54357827204d40a9952511f90d0e09c813502a60e1c8754153826a04e464e90f2827304e41a1857525fd04e609a834302720d5c2ba8c9902a615bc083826b05b657c21abc135068615d42b7834907161eb488f4343826a43ac2ef82230ade18842f483431be204e49b680110996324c1af8ca3273213646414343826a43ac09c856f0f5a0e2c1a48153020e0b6c1354139827243ac09c8575223d04e609a85df12ca22fc09a85df12ca15bc05085df09ce13644b28ad300221a5a09ac357026a15e40c24135826a0d242b784b301763a4c51483ad075e303c5838343027112ce2c18ae50966))))) (q (q (q (ReplayFast.packedGroup 6 0x1dc49da804922fe47ac877806123f200c48f884d306961d943cb806323ee059c0bc91152202454c3b680ff0a8e037c25b898104124bb48e782bb079a0b94199406387ce14742368b910b0a44540af9152806301848fc8083009200c400a93b50ee223fc04f80b5034a018a05ad1eb21de47dc28e90b5016a057c88a89470f021fbc967905d226a079c0ce82b50b5e47d425283e9099e125205ad1eb21de47dc28e90b522a61db40ec860b016a422c23084a306e60aec8fa927524ca42a442f409f81060124877801911fe42d40b38179222a454c938853b0b2660843c08763170e24f2031c08900c247e4041804921de4ed48f5877122fe00c400c801311fe42d4939927100fa14ec8ce8063046e027c8fb816702f24454880915301fe60849d887810ec64b3c49e84090249027e8bf90b50cae467413191cf23f215bc04f915303060764305814d21162e74be4409f843e057c180926c80c3020c02490ef276a47ac3b8917f00320054009801711fe027c030810123e249c42b0855324e6541c4be9115030647dc32b96c100fa03fc10f8223233a4e9c1728e45146e08dc3bb825d2b5d04063b888ff276a020c00a8049013e018487791eb22fe04048fb81792e1a221a080c56f0a3a11b4339815d18de096412e8bf911be0da204fd0ef216a06943b681ad03da066c89a40618112020c02490ef276a47ac3b8917f006200640098017013e47c493885610aa649cc4be911523ee5b0403e806101fe14749d38aff233a2ba43bb8237080e1cf204fc083009243bc9da91eb00620054009801711fe42d41f3835d22a6037c04f913503e6067411d85af23ea133425281170929027e04488ff216a020c00b8013276a47ac02490ef06ba454c06f83e70ee245fc018810106be47dc0b38887222a128c45c809f06b61d840c894f723c653548ce435f8ade1474236926522360dcc57a435d82f211148fb84232a9d0d2e3ef87830a7a47dc0b3887d2229092e18988c080db1c243828c510e121c1c03682fb0e0a1b4c36e9029220a092c1f0873902c205ec117846286871bf459242fb8dfa0bec000888f0e0a1c2447086dd2b66028c4b8427387422d7a000c011000217542ec82110e12004436982fb029200042ec86ef018a09cc1e6870506531c5c893886f0e9e0c3c04c8329074a2a4c44987528653618c627430f8e2e21bc3a783a116d619fc8888b6f06850b460208aae80031b4c17d8149020e01b436e872912ca4e8c16882d5203e236c09c95b307c2371c0bd89f7000109ce37e84150e1201041d082731b610bee0f480c505931c140dac1b523a90a4e4b38e1c84571a6cb1441e98dfa21b207bc5d7212d0316384870511c21b4c06289c107c203dc39c86bd0bb2387207bc60311690316384806d0e0a23841ec822b0432089c06d80f71c5a03120b1c6fd111d031638487050da61b743948fe90b9e564c01680c481ef1c24036822b04321c1447082270e72036c11083d900221b4c36e8cc10b7e3fa45c68029018b0a4c15b830e80db1c1438488e10da61b741ef83dd01ee0b240b1806d06520d742eb83ff124618042e8406d82c60b24382870900da46741ef83dd018a25945e740c580220c440fe86fd0e121c1437785d50bb207a40628d0f1185031619b8d2505f63464a558571018907a618885d90e0a07a413e83430e0a17643848a77099507a62ec85d500221bf479f8ba7200a223a0b1c2c900221c14384806d07be1b4c1a581e90e523fcc2eb86fd0e0a2c4cc32816302be47dc1af836c83d30d2c16480110e0a1c2403683df0dfa1c9cc32816302be07a40aa91f71fa6407c1b6d62b174d0d7619486bd12461ce21a5c7090dfa2a440208c35074233a2164c3df045e0b241ef83dd0bd21ce4382870911c208644e8430d8d522a9c19b85eb06190b2616483de861b34944668b9e85c32a5403842c9a4d647e2151c901093902369f195d4811702646488aa5197631548538bca8113022c186808881170e9c044c2a305c21c54151834b05920224046808b0d8e1bd41b6890b126e4104ab186990bd20d7404c436d85461bd41d0896307420b2415186c706960224046808b135e270c82095630d3217a41aed6e30b750d2e151835d06961bd448583a112c50d7615182e1059217d41a6c1390e310d2e170871505450b861a58869069a0b821a5c86906ba0db41d0834a86db23cc1d6891286bb577c3498815011202349ff890506ba0e844cf9449135d0d76044808d1256512449b434d9082514c1a6434b874623b2151c2a306950d3643f89c286971fcc48d830d873e244a170c9bb0742250a164c98d0742246a151c2a329660b82151c2c905460b841868937074226ba186d68b0b4616ac1c888f9061a0e841a6430d861a205c403893112420d2c495434d861a205c403899f134e26541a5c5eb165a55444a4430d81120234a24922914250a8e521812105450b2616482e192ba0e844e542c98dd20b841648967112d0b8625586e912ce227a160cc59073e310a154c3a1074e350a137c21b00820eb482086990132189c09a871921da21a442082c0826b15bc09a823187161a820d5c54d13d905661de83be8293175c933413195f237741028e6882571f4493940a582363552029d52d014a0134953805302350296953888e80a7163c3838053009a140c376919f1b6a) (ReplayFast.packedGroup 6 0x205483c89a9138a555c4cd88a10f360eac2f49563131d04d6316837704ca0954091810510d21f0409a421d8bc60874a9e862d06ee0994091810510d21f0412a83a110de1d3c11c813590b218b4375870d1c8e04d437342398626440c4e3421d843a1a449ff421d820a21a43e08123001a18b41bb93ff0bc60954316870d0c9604d472594c90a0e1424b3f9309062d04d6372833f2aba14da006c135001a061e1c580a0826b048c08288690c5a0e843fe8549234e100c09c8135135249f44d0413582721a4c31691a70806061c11c8549026a048c08288690742003437587fd132e13dc1c5851f1a8904d61d38123820a21bc3a781232082253c34c86b30399048e09190c50399048e316813506ee0414437874f0436087409190f2843b2ed42438b2682470994a9d8e47024504d68628134837f2cfc2438c3e826b073409a870d033302ec4e9810502a721c4413886f0e9e007a09ac20103120734082886f0e9e04d4b6d86990d6a0c44af785e901320044434881500e2054c87983e1062608720a9cc8d261a3a5cb22924f2c7104d61e090f3191a0282082c34d02a6041402681be820b1c640828153026a02ec2bf92fe826b0e84065d2ff0afe032a082c26f0332054c08287190ade4f942fd92f5029e2f1cb11845d0a1e48f43f38727007e177c47783f31fbe2b444da80fb026909be0a987150de212fa12cc5832f2908e6133921700e1084e2b2917a833302840a9c7190ade08c209ac2590301041608287190e2a1bc409a81532e6e12fa09acde10271041638c81350e32054c0828239033204a438c856f0e2a1bc42c1800f04260e9c92342138d4e4afcab9845d2e2615741be8212847304a438c856f0e2a1bbc281804d06d209bc2c18239001d09be0cc810582521c642b787150dde0414281804d06d259e42c1864504734f2495385f0820b0a3409490590e321c446f4823904de041450d8e4286d31bb412393a1252e14d2025c91d18ba012c62b43658e4e56d21b0c6eb11150d7e93d964b069d0d7643a976a86af1b8cc2b408981120fda0c6c08903190c860448f0c85c30224963411581121dba088c0890e81031e04480c681d3022443140bd81120c82045c0890f71021618d80a0801b540c31686eb0e1a003408a84271c620214bdf95512d8256d44d6908930ae108444180e91252256c4cb97710f1e144c87780bd0936022cbe48950810b18b408a8e3123e20034a81846b0cae4f2c82b80852d1e47d4a4f87e50ebe0444047902d2169044608a91f108d6195ca81800d010a5a3c8fa949f0fc249dc21884210c5a109c37589290222265a042c62d1c62469cac88ff12ab2473c1898084822b003408a95032bca47d4338950308d618b431c8481090611ec39090572d82469cac891eb2f3642d4ac784a52f0a283c34e4115801a540c316870d0cee2e0caf2848108f61c84b6091a72b223fc4bcd88832aaa3d2c610400d801a5b0c1ae400d86ae1a6431682e12a0638c400691f7090a469cac891eb1fe25e6c4419555216a1c64961886f093a1d3c8fa86b3094a300a088c35b01fa044408a911525ce44d2006c00d02710d5e006835686bb2e0c1abc481027247da1a5d40b27465342193d1eb27f647c218cd7c511810b0e20b825d081a1b3436786412aea148a15fd51509910ae6329938c84c717b440f92b8831f4e243539573031e098a15ac6f70c7d0a66695957285175b4405041f183e207cc8aa4289895a39fa131c6fd0d4e18ca12cc8ff06ad04ae8ca812b24550946c13889d0571087e235821f10d65eea10fc46b10d65f4c94f970f2ab21c0c1c883ca841330c465a8b4b068e31220afccb5075e2c4204fc09f02be060e04f81830412003cb7497b08413082468490d501420624144868b043e619cb7486a917460e4c4668d2e84775f8c345825121c20c9c361421fafc61a2c7b28150841308240d696cf18310826b688e3a830704040af8183041227e463989851c6e1bc4228832d02ba586c43387c914da33f41a0827d06ca0eccad98aec8413057c0808183035a049423c41e789d2136c0d68d610bce0f84c1e86db1a1906b634584e912ca21ccc1797e312de0a2c5204183835a060c0208a6d06c1060e0c181ad81aa08840208ba11a5254dc65988670f920eb460b866f13823abc14c8d98833b13642f8419194da09aa0c1c1831965057e65c83a11b3d0406adf95b6813f057c080809e82cf033c4aa4101832204040b383a71a9106460808191074226c46cc8d69008106460c8810102ce01cc1d7819b93560f34562908d164235f46b6857f0ea61c620c8c1011b3a06444b285df074214920c8c9df07423664313937116c9060e1d78b0e813f027c0b38da082f3169c16d4167874204020afc101024b0eb43434101813e31cc65d8b4b0202317c18c81170ffe525208bcc5f2dbe59142bf8579192a014c65141019976040428b89391ad20104659842d1ee61a942ad4101927232ec64a81011ad230c2080c089079a24cc49c835b2a6e0104437887119661d3c41380f5194615d41f6810101761a940c641018232102c3528a9881eb1c1c05a84b9017502d6438882710de1d3c530409fadd25f72031c06305860b147c840639eda0afc7b74061a3be0a748d7403b83b206c4440803b07524cf2024c1b10ec21e4c4fd403181ea022447f90b50106)) (q (ReplayFast.packedGroup 6 0x57635f8122800b54f402186930c26234cb748a410726001451a415183ee0334bf1869330ae1954a17862f15624e3c0e28bb082131f54102400782a2093c0ae815f0d26126437191a70312001c084812900a6181473f835e82bf1a4c371864f021e07dc50288f706d505463719255234d001e37191a702ba1a4c36f849911ae193c0c4810902a2001c2198173120a29c20a8c6e3234e54f40c4817f030214ac2d6838f097a0d7a084d7e30d2612644c2829100860544b748a411c860e4c08481ed02fd057602197e30312008c068834f02520e2430341238d861cd4465873281eb404c1c9811b233a1aa407a81232c0d04d6ae180ba82671c2418c412384fa5de207acc3d04fa2d52078c08f1e163d7a062ceeb21c2005c05b80b0808721cc0c486930dd6010c0a480f11382370c06281ad067d03c609a804390e60cb40c486930246010c02981fb09d203d4a42968501e25d5207ac873008607ec06680530312048c3758fe91cfe179a021c87302ba0cb40c486eb1fd21a4c9ff81e7008604cc07a815f04ca065a0afcfc731020ae20aec15d0312048c3758fe9065a1a4c2f384bd0986194c5f9415d8312048c1968873035621cc0c48123078a390ca4280f103121a4c06b413590e60f0c1e28e430dd63fa47848905029203c407ac32d1a064052078d38d25c2592c5f640d98e22107438a88670f920e8406c820d00ee2d8c94e8ce281b333945b2929d1b3502e605185eb0411028e03b8c4716920d1c617408799a21bac4a58693040239c46458071196a099c38a88690ffa076c64d87eb18f2021c2ba80f500ed021e64d88150ffa32d464592a30232021c54f81b3035e06dc11785a7225e4264a78823e810f08a42ef80f080ef12cc654406181425b4409a8087090a04d4274868b010e10c405184db017208f41b493a5010a036418d82cb031208e47278d6100c204e403b82f1235642948ce91a916c2150488594c302b605847e081c7151101de354833704fa3764692406186ce486483491af240a487485f806105ea00cc06e88b500ee07445c941358472028c0c48e1b0b5a03640ae808706361a2c16582390dd641a4be891f700c251049618059033e0f6421e90bf1be6128c57581a108fe3f7c30e40d981460f34043831b05960da411c868b03121bac23584372da2386c2d680d9272a08840af846b0b5a386c3589069235e42fc09a803306461afc8ef40d986d21a2c051846b086e021c18d82cb04720624375939501b2259c575964b24f65eecbb78845025a40aa06cc46b0b5a4e5470d80d92846057c09ad219235e04d4910415f88d65f4439492c300b222aa06cc5ad1c361b0c355924501b2018483440d9aa4a16b470d930b213651049618059058e10f473f8fdf0b5a386c30e81ef06b9028e043868b1d3a0da411c81890dd61c1c99c952503f6033c06684e924ae39fca7780ef24f6602c1fa80a32335021e18d8369010a08e434581890dd61954326952125861b8436d8313010e057c06c8205051611ac93984e329de0fd48cd42c7858e295206cc0d9019a46548e581fb27ce3d040bf428b81421a2c32a95210c9a1b6c10280cf02be51044c980510dd61b84189831b0596062445a84e91cfe057443d878b2685057e043868b0caa548432694411326014437586e10db60c4c0428db3040a033c05182f31e32235c0e340a392ce0894bb740878d161954a90864d2882264c37086db010e136c271815f040a300405196aa840b036c11386c305fe1cd20afc0870d16195496184db06d211a418d818904721e4414585ac810f0da434586552586193436d84692a4251044c980510dd61b84189831b059608e40c4837706fa11ac3c885ad2f765ecc43d955907220e64bb7820506e6021c535844f0f0a057c58b8b1f2d622bda1bec68b0c9a1b6c11c837703120df404286eb0caa1b8418995212882264c0288ed5071a25dc21f438d8e6e3434840437d8b6e06241bb81230d16195432686db2a4251044c980510dd61b8418984e91c86262c6fe81ed17810dde34586eb0525021e0c486b1010e29921b9c1890d620fe404395fe840b0db41fc8b79040a2e6a1b6ca7b075a2a5a18dc68b24aa193436d86eb0caa1934370945a810b0214ac480a0810b1c2434582cb1d3a021418cc3c91439021604280a120b20c6406d818907820cc473f887b07c10c6616580130192548404183192f7d021643682cb0d16136c03895d901090b2e34582cb06d23d9218cc6e306360c621b4d35b1309001ebf58a4d0c621934003864e869b497cadc8654861b1c1437e86a90e121c1c1c99013264a4674395830d23f10cfe55f86c30d5625aa189c0552cf50a368d18b09207108e634593ff1c3904d632e8ed2824703641e186ab2db901be96194410a2900360068123026a1dac11c8aeb02460e84037899b074e35a46a1406f8246041443483a1047204d400687fd074e01bc146897b130a29b44c7406f820a21a43fe83a1067e21c4413886f0e9e0c4c1d681a50dd60d34b6285b7132201ba1a6c1a50dd62f6c4d1806f8d260634bab806e867f1b1c3798d7b10ee2b92189d2ff208a3e1a146cd851b265b1479b426f8806087211cc12307420ebc87e88a11ad1087688f909f24fe43aa09ac21d1c3a048c1d0821d0472003409a85db0baa01bc1d790eb041a2b1211cc10510d2) (q (ReplayFast.packedGroup 6 0x51040008cd7015204b429940a9802601c404d93ff00421bac134967b048201841f988b70369026e1108001002601c4a2080210dd61c9c18b90f5160604bc53c8cd72926548a037ca7900de5532010ce1d0152004c04d80710042062438280010bbe43d46ab9493019d02a60ff80208137004c10080219c3a1c1c00982c904721c24382800115d62f348ea809b26de02a404c861101920e8c6238021189103265df8bbd092611da054c12507420d041d684fb088e2f92018c521205e0472009c0130062010406483c5042a02a45e18a11211e07cc36987368153004c0648215078a02a41ea89c129f50326018804101922f0a067c1cb1d42073a064c013019e088407b8107057e033439380c8819f088406783e0819b0f0c970975512dd032600982210192000496082bf03962a040668afb07c103de00980010442284475094ba819b0b4c08340c9a03e041a054c0130152032416d9535000218540b3898b002602a416d80c9000208a42ab80ad0166177c369834b020d0326a9a80cd078a1534620817901d61b4c3d840a9802654d41ea80c901520f0c4b040a980260f5406480a90bbe000439a8e13098a5752064d535078a15346209002815308a4087953512c100c606a801385a203240548031002600046f188eb0b2e08c2064c2d114da3872054c0a905a2004c0c8819c815300c416883c120822b5c1ed4031822600c200dc5fb08ba16442b5801b159100c6018919502723c840f687050e6a1a6495f83e10e320c44437874f040500c638287351c3a03dc70a8f211aee000406483810152181a009c01320820b42009c10b00624dfc01880130d2a050c1ec8fb324721e320a1c0130d2a00c4085861b24c603e4a698dfb131504a6b2a84d082270f0416840318062043e18089408063042c01886ae8217004c53682d08027004c0208a0c802735a4009904107821e341c583fc80270f040858025002609c42f884df0251042e6a0904113a212ea018c10b021e00c44a783c1022604a6a8483da822735a4087c041141a042e0188d7705a20f046a0838101b603de012801308fa5414334951a81d725c419580ea81534654541942080630b441e09041129e03dc01884a123f900c638280010e8a003c07b810510e2209cab185e9078260b498c838b23e200c41cd9057015211c430640f7aac600040fb814f0c0d03d66bb870509c22584075c5fd131501ae480926e8003000407580f500d61a540b2406b81ea01ac00085f12a2a35a207ac001008201ac55740eb80d63872067c2bf12e101ae03585ff0272000406a80411a3e17a40089285030902d64b7873480d702d403580012ac6010406786dd0da61bbc383870502721c4c4348aaf10821764bb68fe9091e0e8407a40cf816a01acab1804100021cdc3998699155e554c2ec8041000225bc11280a7028204641d08ce90dea0d0438a886910de1f043a783590d6609547e38db0816b01acab180410002251405a85d724ce1b5c36985cb0e6e1ccc4b7832b298e1aec8b740b5aac601040008c4d186a0d1437a8099128a004405d806b0e222abc0678c990afe1c4c05a8ca70e0e142c8218ae12bca165c16787d6816b21a464c894509f221743148cc7114e1c1405a81cc819f02640359563008200043768f091f4e014c0e6848f0272403c6638705054501ae000956300822f0a000c00100860182000c0010dd60a4c07b80710002004403587271c3a088487a8fe329260d8c0ba8fb08003000407b807100d603ac34980cf0e0a35dc8bd85b91a29033e4b2869301d6033a000c0eb078203540068e1d00861a4c000896481d701ac37585f50b2e370c1e2810b01d6175c57588470c5a4502085c707143e54341fa811307f63732075c7070dd60a8a035c6eb01d617d403585ff1ca2042c0388e0b021e3732085caeb040d033e375813912ce00441e685d700020f046908329159d00062eb86eb12ce000439a8d67019e0c1c1808eeb1c3903ae375812912ce0044085821102865f8c375814900e205441c2812912ce03acb0283d323ed03ae00091f70e6e1f1c301897101d60f820a8c685271a0bea0a1c6eb052604a600883cd0e4e1a44349868b00e204e41c28719288221bc438874f104e38740d282211cae2c0c0aa824126d6026c0c6903281ef1bac07b410b8e9a042c2ea89651c39042e28286eb12ce192c40d40f59b6236b44de8dae81e301840c486eb008603c400386db211e1c74002838f27f25eec78c40f1800e2c84349836f234e1bac38180f10dfa5ba482740f18a4e1ea2052c0430149001e02190f2800b5f8c02181890d26126411d80050252181408d8f41051e0f2caac92bf0d52042c47b80f505b90016862823b0d260014003850111ee0b72003c0052a7a1a4c24c8007011e390c3094007800a062407886072a7a001c02186eb0b7a1b9c38486fd01e903c6349823b05be0cbc00297e31eca1264003804303121bac36d8649040a181c04880231be6549c4828fdf046603c400d8703142a543c89d833502d21872078c1890466008c7ef809501221bacb7885e9284613bc39a846b07960d6c0a196e9142a054483990771f8203c41f5828682a322ec505928511590016bf186931eca08eca9e80070086034430181ed03e607dc099811b02a2001416f815f0db605720afc693008606248d393a5061a) (ReplayFast.packedGroup 6 0x1054b4686fd03121054646834280a30144100801e80a3018400f86fd00a202646108c8d1645014637e801f002201843838e7d0e0a1aa438486ef00a230f465d8c911a6a2d52028c629002201445e88c8d154100c6314834110b620fc01889bc80c3007c00886fd0e0e39f438286a90e121bbc1d68c3d1976026431482011922124c6e48c54807f1bf401f965f007e000474b403f807e000497f403f803e00fc64686fd2bf100fe00f80110dfa1c243828707007e1aa473e8ca11a323a143fc8b98807f1c24010c0010235007e3848021003e046a018c3a70f79008e31286291d81008601086fd0e12008c6508031082a07a401f80a5199900fe37e8b550e121c143548707195e30f431282630f9e31fc26d8c9080631bf438487050d52008c5aa8c3d00622f2c18a803f10a608ac35a403f96aa1aa441796ff013100c637e802316aa1c1435480bb19421c1c6578709187a00843778c55006233340b18905197617acae9860d072a20943e58346806331541a284f90c4a25343648f5519220954447885128cd008e09086fd10da058c011803f0062008448286fd219e1bf438286a90e0e46440308475013d018637e968907420bba028c341107621744218839137a5bfc56d403f8dfa21b40118b2102c500c637e95c48047008c37e89c8804700c401186fd0e0a1aa43fc803f09f2571201fc6fd0e0e4642018c6fd0e122a42011c6fd2ec1008638386fd00421c1c37e85ef0e3d0086139871e80370f441224013849a0a5a000c051003600c4009802112ca007c2ed8c8d0c5a1a4c3828361007e099c13282010dd60004011806113de1adc1d0892680c3004c00d862d0e0a1bac01186e70042259400f803f1aee4b8410080010bb632346eb8060804700840098965003e00fc00d8d7725c20804382803104ca32341a7802300c303ac68140318026007c6f0800c80370084009801f00864b740098021003e006c000804312ca080464685db007e099c03083c100de469c31182551a4204e4389806d10d221bc3fe883d159e447c018851b10ba43ac85b909f06a601a4043406f8dd6100c324843d06be46c4b6c86ef00db04e438988690ffa0872030c0130042007c00d89650bb6323402193e507c20c9409c8d670e321b6c43491a70ffa09ba00dc06100360144009802100861c241e09041001a043c6b340618026008400f86930dd6496c02880130042259400f803f04ca1a4c273867511c22ce200dc01f002600840218de100364b72028c22f003f004c036801f00fe01b4030801300421a4c47f97e3069a13f200fc05100de004c010804300021c6443788710e9e209c1d08073075e007c106819b1b3d007e039806f00c2004c0108043003e364a028c013004202ec02181cd00c201bc02896a102a61c5a037c01300421a4c09c806f2b6a004c010806f00e21a4c280806100861bacc2b86e11b6a1c6c192809b1acd01be0368061002600844b282650d0a01fc47f925f2a7d01b6028802100da01bc1e983d7010215bcbf4809b878a25c2040c01300de0084195804301022b3c57584f2810301b4037871910de1d3c1eb83d31f2d01be036801300422594349806f00e21c6c17184c7057101be037802100260994349861b00da0f140308965008600049c682df12de02ac2f380530272181c38c873310de1a6429c406f8026008403686930c360332036c0610042000439b806d2b660f840fe8d0d00a617a403791270afe447a037d597224d01b60308737002600844b280010e2201bc686860700da0f7c0f98175013614ac040842b00e20cf4528409b8026008403080011a1a0f7c0ba87370c0e07dc329809b00e23b241c1862f1761026e0098021008615bc38c886f0e9e01840008d0d07be05d439b860703e60c4439a86990d26067c0e3820280df0084195832500c21cd439b8051232a508442480910d6e1f1c1cd406d80420c9403087350e6e0144009896500861bac0008d0d0c0e03440fb818100da46c403783650d5d01be37586492ee22ada036c0610026008439a80430d2645ec56b40618026008436d91a70026008402186db0e0a615c0308693033e099402888e100da1c1c4b28001079a100c037846b085610b4494809f0bce04e40d2822126c2068c9b5871910d221bc43887fd0e9e209c9989795031a4ff2037c0130042010c76c80618026008402186db12ca1a4c03082df00de469c26384ec810314ac2d6406f800211ac04f870700de56cc1f081fd224e1e7c875406f800211ac04f801300421c140288707076604e438c886910ce20543e4806f15d642340c280d90132028c05c879b0b4a3202037c70702721c6443888270002014438288670f9221a440a83b308d6027c893806f0132028c7e784ff289e2a7c54683972b5901be02880130042010c38381390e0a2b3c377830e80c3004c01086db30ae000466a92e080a3004c010804300020144009802100c22594000808101aa179a030c0130042010c000806100a3003402840618946041443787ab0782004c01082bb07165afc6b4948707ba0d5c047827527960c4412a82a102dd01466f188ea8043004c0108aeb1c39008670e80d50002004c03894412a420084375806f0dc2264c189806100a208840e3930716025dba037c001002601c401086eb01364ffc054944100dd02a6110801300e2)))) (q (q (ReplayFast.packedGroup 6 0x110c26080b0804b0a74174845900f50026004812700ce1b4c4e886bf0f1a01c40759002801300240338031004a01a477380f32b72020c7e1801908ca3f2c23696a91fa901a600480670daa1b4c33b96411dce03cc041801900f90026051812700ce009437586d50da603ec9388467005a01a427880090d7e19dc17e93172c2a0f5404240698146019c01286e90dda00c4a57809f1faa16b423380fb024e01a407a80868147019c01880250e4a1bac37486ed0e4606e421d84c109463c147e58fb308e23f542d686150c3e18240ba8fd91ece6224224409f88e63f0a04dc039006e3dd2033c12700cd015602a81de812b38fc6b9406f8dd61ba4376871f174e196c12e8e3f1d3d019e07d806680db1c943918ee71ece3c147d9886102ea06c42244067812a01a4033846b0daa1b4c0378fcb14c60aec004897100da086432b867b166e0c0c01682351f3225bc39b86031f7607cc9378f4f1fa20aac3da949e812b01a4043c6d300de002419d82ff27d502161c5805d065625c40ac94288103069c7a74067804a019c09c84811fa9019e03380fb00de0c9401280db03a20f34369896f13161cd47dd81f703e6052c79e8f4f1f1e4cd417a83ba80db1b4c56b80b480cf1ba46aa405d8dd61ba413582a6804b0094093805d064a0cac3698b3480bb009402e86eb0dd209ac0348afd1ee20f4c1ec86eb04d61ba457e8f512006009409387250da6370c03380ed1de6033c3a2931b03523d0a02ec05d004b0094036808100120bfca19402580da0204004872311de01c401298151189020637483930dd61bb41358f7100ff001457e40719c6629d2036c6d900da0bfc17e91e880db50cc0049614804b01b47d983d3232a01b4034806f004a012c4b8406f8dd61ba4582406d804a012c53a845713a23eb446240698dda0012025c093012a034c7cc8fd10d5e3f6c3408146804b1bb401280050095009601280f30da61c8c102802500124b640a68069229a07e4245827680d300940a686d30dae05f42458568804b009402ec331024e07ea025c0090dd61ba4a8a8a491ef90096025802500121bac374826b072661bc8ce8f71053619e2025c0090db200948f482ff256a0e2cb0a40258012009402582fd0522005c01685970dd61bb401884411f863b9c939846f1f95009617e867d01e6009414a833302b24af2025c2fd00120a540c386d921d24fc4a3c40318be600c201fc0d31acd00c6bbf80012141003e07082c50639001e01080070109001601880210002001400792fe800b00fc0118b21020a21a4420801f000a431448287330d32000402884bf00964c7408195be8097000404c81030201003e01f8023164201c413282670d261bac0d2800f0002007c477804b2862264c6a9805d0332053c0ca85ff0809012e01f8023164206940828001001e04d4437874f003e354c0288b5b00ba066408b8487013214ecb58804a80bb0e9c08283a110e2209c437874f026a354c0658989031900fe011800f0002017401f40618b02096201fd2ff1aa60c1401f405d8046000400787891a9a01741bd817680bb353497f839d00a100fe082886f0e9e4bfc6a6889b007e0954a33805185520b0201fc10510d220b444690912639003e00f8031007e276c0108069001e388c02886d91a82177c0088e190b4e3eb41e3830b015e3ebc46396fa80a300c401f802313b60084007810510de1d3c43488150ffa01a403085df211e088c70c93731f5a17a434c86b31f720142007c0310046276c01080690bbe2594007805d00da5d5c6a0801102ce3ba2036c9db0bbe35641118965001e3f5417c817502fa10ec0a08ee71f862b4423784671f9501a62b78497027101860088031004600844ed8d41013e11ac2ef8965007e007c1118d5902ce033c56880b311fe119c21d87910f4e4dcc9bb405d93b6177c23589651f66423c21d85df1ab2088c6a0846b0022059c0678ad108ce23fc1934051a7e6073201fc0310042008c82c8d410312177c45187471436002410b80db21ea029c7a24031800243ca011c0010141007e011801f0e0a00c40308d570dfa1c24010805d045e1364470801109ce22c44b783af16321a5c519402380ba00c437e870900421c143548051003e00443838e7d007e1bbc00780231bf613842338d6100da01a430f861525d501b66928ea51d3e5c4460940698ae65b9a030c01f00c2137c011c70900420144007805d0dfa1c143548023003e00443838e7d007e1bbc13d806900de4b341a08355153a3492034cd3704f23a7a030c4e5003d017637e870900420144383801f007e32bc6668099115231fc02e84e50829017637e8709004202640288ccd0e0a1aa400f8011197630f434d80611bf62f2c12d8b5480631c240108051003e004437e87071cfa1c14354803f0dde1b4c03486b10062333465d809918d60de41d48bcb00ba018609b88a5192100c601095a300421aa4011801100c20d0496684172c2201740188e6c80bb423c02e4069803e1b4c036923b00d101be00880210826372cb7987fb2c625fea036c6fd0e1200840288707003e00fc0368caf199a105404c88a909ca31fa036c01f0e12008437e801100a21c1c73e86ef00d201b47628ec31a7e316c1a087d280db007c36987470dfa1c24010805100b901a637e870904bd01860108a8680a3014437e801f0312) (q (ReplayFast.packedGroup 6 0x11ecc3f8fa51efa011414f80e500f21d5c3ad87db0f32003c8cb84691fa200641f2802b0892147420d84a3094a3c1407780b7292632dc48882dc805700ac7e887250dda1b5c95081a511b23c1442b81bd1ece3d3c2e788d503a63f6483281f927bd003e01f846b0006015c23d80451dce3df40048fa5053e039403c875d0f7e1d5c3b1987f0cae017c01287250daa1b64391853b0096116c086844900e2013c00780651fa23e3c1f482e906fe08dc088835b01fa115c01783cd04a60a9418e40719efa00247d286eb0dd21c8c1718f0501422bf41ea84a313c9003e0048fa501ca0a7c0328f8f05d20dfc1ad8457079a0c7400782bb30463c12032c309052a50ac1b890e880af3b9c01f846b0006002439287231f4a3df42468fcb053e039401b80650a76043448f84491fa2015c0384065807e12340018f7d0cae009400487250da601bc26c87a32f46092c425873117a900fe001803f1dce3df47ea8069010900fe01880250006002439286eb0dda1c8c0328ee700be3e947be829f01ca00dc01f81b91f86202c51f807d004e1e1c32b80091f4a1d543ab92e30ec662344f28f8f1e0a0c2433880ef31263f6c06d8fd105da0744a22407d80123e949fa94c124e6526c2ac8fd9005a3f4488097a3099e0c847c7403f80123e9414f86eb0dda10ec26084a316e63c12012cee7007e00947d980091f4a3eec175817b07c23d9c05083cf05761cfa032c0f90c3e13d201fc0031ef900960018f7d1dce01f47e58037007e01f40328fd508d6195c00486d50da6020c7d28fbb0cf6590414f80e505d600941858079010203e43aa8fd90fba2804a4f8fd0810701f4246806481030794040406580fa000c01880831faa00c400486eb0dda021476b8edb1dbe0bac032846d1dba10ec25784c109463b8476384cd007a038416287e303ae079476792631dc9021601880090dd61bb423984711f7a3e7c21d84c1053e128c5b98efe81073b447bb84711ef101f601f800300f9018601886ed00c2307203ecee71efa3f54034847b30fe11740378f7d006e00247d280e5053e11ac03c875d0f7e1d6c40787990eae1d8c7dd87250e46182426c808300fa112428e85870be20694a0a937b1e2e3d9c78281bb1e9d01f608c807d0c32055c7ec853f1e7901f601b80091f4a0a7c03e8fba81073df401b80091f4a0a7c7dd87250e46043422480831d1e01f61f0807d1ecd020e7be80091f4a1bac376872305c63c1416289e50cbe301a034c7250e4600c404f88dd00d214ec02b810d0891020623884d30229015600480e501ba3be201fc6d30e6e1b4c01f85e90006002402a80451f863b9c7d28f7d1f76039414f82eb010203e493188d70c3213cc23584a300f21d543ab87590fba1f643b187db13ca3c145108fd107d2106c041856f09023f2c55a8f13293e41b40f081dd0dee20d2041c0090e4a1c8c7ea851d089207046b1816d07b902060048fa51dce000c7be829f01ca3eec02a8fc3008a3d9c1f0808101061d743df821b2701020e03c820b08d653047ea408183ae00247d282eb053e03947e581b900f204543ae84d50f7e3f6c7f58fe71f3101f607286eb0dd21bb417581d7079e505410792ff001e0694304857f00fa2c7409885190c76305203ecfb71dfa50549c081a505763fb2022c09b1dba01147684055a4b2000c0048ee71f4a3df47dd8fcb01ca0a7c01b802524c6235c30c846b1fc601e425184c10eae3c143b189e4804b3b9c01b80091f4a0a7c17587250dd61bb43918f6703ae00942668fd1028a0fc42578f052802219422440259dce00247d280e505c1000e033805508d63ecc00487250dd61c8c001848130fe3b9c7d28fd500720094224984f1f1e01ec3aa87570eba1d8c3df80091f4a1bacc278f8f05d20a74072807d079a4fb418e407d8efe4b8c03e80091f4a056c79e86eb309e3e3c0b68f67109a0d6c14e80e50f4a3eec0ea82e900be1bb4040813d195603f47a78fdf037a52fc0d28f050ef63e62040c53b0a7e465c7ec8fd10e6251147ed407d80123e94375984f1f1e0a741748657050608d4a1a40258dd609ac02a800309023f54086853b1f661bac01288db2ad9009600487230c3612047ea810d0a7661fc28e81191dce3e94072846b0cae00943bc81a500fa3cf40c0853f01f23f6449281ed050101f603e8161298602047b3402581fe009479e400380aa11ac7d987250e463b9c24681750892000c0b48f3c801738d4135400380060d6c2a2817b1ecd000e7e580830006404c7c7400380123e9407289190eaa002c7ec877f01fe0a7400194131fb61cc47dd40838daa1b4cb208fd70cf5009601a86eb203e09ac004816101060d6c1ba80851f0a00947ce40838576002437487230726020c1e683e10a760ce40868f8b076e3e8a042c03500120d6c1ba80851f1600947d140858a3a01f2041c0090dd20e4c35183e080fb1bb41c592fe80ab00c41168fb30062002437586d30e463b9c7d2805f013e03947ea826b11b60aec93992710cae14ec2a985591fb23cf40f180550ce23e3c14e807d099e3f44c4982df01624e3439b407d85d203a4045835b079a3d0202ac1e300123e94072805f0e4a1b5436987231fb619dc17684d700aa031c22492772f5d01c637586ed07e212bc22140698dd61bb423d939280cf016400486eb0dda1c8c13588db284e) (ReplayFast.packedGroup 6 0x5a2ca03869514e500e69e487cd00165be426c80392df2223a01dc5b50efa183a01cc185041a43aa01ac00327a100ae00b80190c6d0096001872880370d240008d4c801f000c847400b82025b44007800b13b1003e1cf83a71891002e00097b080134764001c0031f6605c4007800b0012000c392872309063f2c79e87ed0891003ec4c80028017000c92a8fb3000605c401880090e4a1bac37486ed0e463f0c224846d001604347e58a230a7623fc409400b8af60432004cfb3000605f47ea40038016003c00180090e461cc4361400b8006006c00484e9004a002c37592832a2a2302012c02b0006006c01286d50da6002c33d846b001e17a400487250db21ba437686d709d2139426d9011006a001439a80390d522ca434c86ab044e173c46b813303060f8401d83b51332115201dc0351f7500e601a800f0006006c272901109b613a436987351122127a01ac00f0006006c272901109b613a401580090e4a1bac37486ed0e461b5c0fc8e4d15f6244430380050b9e127401683931c6a0172015c02b001e00d400d800309ca3302015c00f006a171436980250dae00ac0d18568806b00d4048801b001e000c00487230d8613a41838dfc806b3b9c01a8003001e07cc01c800b145e002439182dd1c9d00e600487250dd61bb436b805911b609ac80f8f45018202cc89892c0806b003c0f98003003600d4048800909d237f41728fa5001600ec7c74035806a00e40198f1b13d23bf201dc29d01ca000c00d846b0d62439403d875d0f7e0ab2015c5970035002e00180090e461b0c185975900121c8c00582dd1efa1bac37486ed00fd009677380091f4a003c00180090e461b0c398803f004a00ac00180090e46006c361830b08f6120451d84e9008e55da015cf8f01ca3cf43d28fba804b003c2b081f70036000c39286d30e461b5c27484e50211006e00d802b1dce000c26f80248037006c0348ee680571b4c00d856f0dda1ba470d86d7001e00c47738471005601a42b4402b80561bb43748e1b0ac23c740ad8faa80373b9c00486eb0dda006c01d80491f463efc21d966707de128c7809655008a2dcc7bc4049801e1854024403b8036003c001803b09be3f54024c6e90dda154c2d6403b8dda1bac374802f8062009e0028a228037006c012c0310dd61bb421d81b8803700c40dc84a300121bac376801b1f3e130477f8025083e0aec1628f6b1eed00960048f9f053e019c7bb401b8006137c37486ed0dd61c8c39280271faa003c2d685550006002427184af098201543618fa51e7a3f4446884cd1f760bac0f0808900ce3df2007c0030dd61b4c37686d71dce006c018800f004a158c49d843b09be095a012c00f003600c477380030dd61bb401284df087600ba012c00f003600c47738025005f027c7ea4025804a003c7ec801b1dce000c35880090e4a1bac3768723087613041f794af0946009c5f796550252011401780611e023c7c3ce803b05ca50ac7b1402f9ef200ac787400f9fb2006c7d9800300121c9437586e90dda1b5c0bd802f087629bc25784c109be17242d6817502d214ec0e781a1001e3d5c7d08f151e5e064c7a3400f80361bb4375802f1f661b5c36986e9000610ec26f82cf07de59542609393002e0024094817b02ea0adc0078ee715ba16b429d816900aa128c7ec8f6703b2011403a841f0eaa3bb483d877f2f5d011614f8f7c805f006c77380031f8600bc37686eb0062137c23780090e4600943618fcb101600fe14e829f1f1e04fc7be402f80363b9c7d98fd91f8605ec37486ed0b5a05a429d81751ece00fc27780ef03b2038c01c87250e46112479e802f1e0900fe7d981750e4a1c8c2248fd903b2006c37486ed0b5a14ec7d981691dce00fc98187550efe5ebc79e403f9f6605a479e84a300361ba437685ad0a7660843c087830ec624f47828009096a3e947ec81d91dce038c02f829d053e3df437593410a963e047c484cf05cd00bec10877f0091006e7d98ee700363f64242848108d605a40ba87250e463f2c7e18f3d0892134c2a38baa8037000c36b86d30036158c7ea84e5091a019c0378f7c8037000c017987f0da61b5c2b384db09ca1bac37486ed1faa3f6479e8095003614fc20b80051cf500be7ec80031dce3ecc272802f1f6605847b3402fb0fe3f5439286ed0e46182c46a97950176047c0ad844880571ba43768e1b0a760432005c0090dd61c8c120800a804b00247d2400f8012018c77c8ef3057a3bda001c0030012009401f846b001e120424280451f863b9c7d28f7d1f96012c3aa87dd005614ec9e384d309aa3f643988fda805700fc235800f1dce000c242804500123e947be804b0eaa1f7414f80e509023f2c012802b0c2a1cc48088fdb05ee3e3c18488d71c5603bc03682c51e0900ae2408fcb090a3f0c1f3846b1fb2134c22985471e7a05a47d9400f9faa3b9c01f8003001e00ac017404b853e1962017c46b00123e947be848d1f960a7c072803700f21d543ee949f280a3f42015c00f1dce00fc23580250006002423d8fa51efa011414f80e500f21d543ab877f25c61d8cc468f8f005e3e6406184a100563f6c3408fd0805f0c240048723049200bc07782e3056100be0498e2b27ce285c7ec8f3d26f23d3a015c0091f4a4934a7984a313ca3c12007cee7007e11ac012800300121c94391865700ae))) (q (ReplayFast.packedGroup 6 0x2cac405807700aa06944ee8a2680ef071c61c8a5314ce29a452a82b506d9019603680092f75018602b83f480bb1bf4006402780da009a02cc06d00b25ba4017405980121a3c02184ef2f6642f202bc06524e5010e01786fd00c236fc347804322aa16f49d4404380da00bc37e80611b7e1a1415780930486010c5ac8731297e2a143478511093a17342ec86bf0189010e04c896e807b17fc005402f8116010c0434011805e021c0088367053235dc721803c805f19bc008c6a700224a2405040118022448c0178367010900be453808680234afcab988cb0022009e00493368023136c01e809509b600f401a85e501050026004886b0022014c01383ad00b9009e435804300ae01da008c059003e21ac0c480110016128c0038493004e01f403c87330bd216cc40c87f709ca00bc952407990d6004400580070926062400086990d4e5cf403c808c804f21ac00381890002139497a80270d32292a02cc011001621ac0c4800100b21a64353808d000e124cb9e8079908620a4958808880b321ac9a5868f00f24d2c34783b120824d2c347818900b20226272803080b321ac382808d0dde004400580070002189c69192b1105620dca94808900b212a427f98310071016603583a100dd009e00380310c72004497a8d2300161a6402c84df004e2294029826100b9016601897370022002c69187070bf618e4347805700b20ee424f802708760aca04ac00f00ee010e347804300320cb4c1784df09d60312021c095065a010c3478081001e0884ad980d709de03bc9a780b1203e50d4496409981de3f1a04ac4db305e21cc196868f09d225bc4e080c5004a15340e189792a7d000600089fe8123000479d408d80021aa2045c0011aa902260009792810f00044364085800227aa041c00115dd0206000888e80ff00045af407d800239f203dc0011d7901e6000961080ef000457340718002257a037c0011b2901ae0008cae80bb0004602405380023242028c00118a9013e0008c3c809b00046504041800235e201dc0011b7500e60008cf0805b00046c3402980022732011c00116e100860008b54801b01bc24e4007800221fc6dc40058a0a002a000c021020a21bc3a78001000a00341cf83a7037e354a002c029000a334c003400d800a008c0298001004200a40068d5300420414437874f0002354401683a130c63192016d8631a9d00a60008d4d06920414434882d005200b402085f0805b0d240828869105a001402685050a12008c2f1804f005a2234688811900760b64bbd402d84aa00e49948349020a21a4416802d000a5d0cab2971f0061013e9ff80048077013400285030272178c1a4810510e2209c4348815105a141400584f7005a4244321888d0806104468883a7006204642cd80391df638142f5803a809b0d2401480510be20014097804f000a00a402885f1009a0414434882d2eba100cab28aab01310146026810510d220b400282550c86100c40d90f2809f0414434882d0c86100c0029091009a22346888dcf15c501360828869105a0014014810704aa190c201804d2eba223408c8d10809b0414434882d0052041c020c25513e500b60268041020a21a44168029020e0954016404d8052014201cc029020d00b6848813b111900a601c8031009e0d2408288690052013401683a11b224a9c02e8d830826605a016c02d009a2b34027404d809e0ebc1a4810510d221043138023105a424412a95650806507c01c80312ace00a40358ac1009a2b0a035c3a1009d00a60278349020a21a4420882d004600b401486272aca42441d3840304aa507c1d08001157900a60278349020a21a40358349020a21a43fe803900624ae4014804f02320e846c1805d00e242a2016c3af009d00a602783a1009e0d24082886900520464688825d004600140268b6300ee00a408c8349009e041443486271a22002c43386f309fe00b203bc04f06920414434802902320174688402986920414434804f105a00a412e8077009e00a412e800504fe2db4313804f04ba0d24011804d16c613dc0278349020a219c379802d86a21d2a014c02306920414434804f000a28c42f08695016600b481d977b25a200a4201942f04aa605a016c0b30bc220b434a81191a220954a17802d25a2100cab2805c80ef100cab28b6c807300e400240718806605a035cd110742017612e8b6c809f00041a4810510d220b444682551082026401186272aca100ca0f90f28093172400540478896113403b403d8dfa4e24aa8818f257e55cc353830906e2012402e854f009e40da019c5991fca286c144821e8037103c01840198bbe0a141c381790032003c019827b0036041c25d82d5004900ce00c8179070e003c21d82290bbe182415d81a5079a455c05f80250f2e1e543ac8763008e5f9c85c80df013a00f4019918502d64182023c8ff008e0b5c83091850f0e475a00cc17900862c84482808d014e13c200bc0290921005600b8015003200ae015834f007f145401f4003800601aa009c003002501be001890080db000c6f9406980060942033c0030255019600187d080c7000c53c4061800636d202fc0030e5d0176001928c80b3000c91c405780061d1a02ac0032369013e0018f248097000c8d840498006616a023c003274501160018246807f000c3734039807210a4b2c80390b3e) (q (ReplayFast.packedGroup 5 0x24ab1804f27361a640028081009a01c4029800b011a18a454780208017022c002801f0e6e0f0c1e2939b0d3225c4018800b001a0004c2c896525c254fa006c4171149002eab1801300160032004c005009a01c402985e9007a13ec003924f005e4eec40c808d0fee002401a92a4800b006c01b8005002b0e8403540058046005400285430032182400184ec802b008c2f1812f011608840e492d7112a4ffc00c802712ca02b416b95b3196e5f9400a8543002d009e2f1812f044207240c58aad0b4200ca011c07b003500660458087003a006405d401d8742006e043808b0032000c01d80070102006c04686290d36000c01d80d500722a3c011401b800e01040408073005600dc0168d770e0a000c01d8029003a1c144b280090016009c5cb801a803b008c0288001082e0974161801d22ce0464005809706c500ae382800700820204001803b00e60144037803f0002010c016802328a220b442888230d6600ac34c87330a8608842e184a68087376c000403f80de01cc4b2908d001601fcb49401b8036009c998402f892600ba01bd2a72a5a020201ac417000100ce01595d2804b002c0124031811e5162017c01b27de515c952401980320202006c705001a0122015c5770061009e2be8030802b16bc960400b8bb2002a009c50b00150046017809080131a4c1098e108007000c3849701005d000e01796e9001200bc01380550066371435f80110dfa4a4c9fa802b05761c7402186ab00d212c40fa81f103d6074400180f1002a004c00586b1006201640be8175073201143988035007e038c02588db14d600da022c39930a6416c022904d01ce0bac1e780bd008e29ac81f8fff1ff2417c8184045a0b60b34237828d11f6470489c9347223100fe005803501c6012c01f8a6b203e00da01fc515008a4d3401bc057006e01d43ae87bf051a476c174831e806b4134073828d20d640048039063207a1eba015c02f0dfa4a4c38e817d005e1bf438e9293002203c40138043006600fc009800900aa297cb74803108ce05ec0ba802b09de1a3425880d103e24b6409189f10d3201dc261803480af461c2379184809711bc159402b809629bc22089f5005500fe031826d1a5a0d3c31b803e806700bc2ca86fd00221664033803100aa03c402b80330141011646d901f00be01141a74043805e1bf4021929280b3012c2204055ada200ba013c02f0dfa4fe401786fd252600bc37e806d0012009c94d871d09de0e4454240438b4600ba013c02f2d4e1aac34c8065002200bc37e806d00ba0184233803100b2010c07880090876009c06d8a5d04d61c740ba817d02f65ecc077805b13e2) (ReplayFast.packedGroup 2 0x30012001c002800109d900160078004800321ac0004005800a0282004d6e90001001e8798005ada200060408001001e021a000c01b00f6021c0038019001214ec002801d00a601348789693004a1a4c622800080130044043801b002a006c1d080070116)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36769 : (runProg 6 (evenMask 217) (s36769,get4 s36769 0) p36769).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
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
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4257 := (m.poolC true [25, 28] [2] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 35] [2] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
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
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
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
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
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
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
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
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h52 h64 h76 h84 h90 h93 h103 h104 h116 h117 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u94 := (R u30 Z1500 30)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s36769 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3712,(R (R Z6762 u52 52) u116 116),(R u1 Z5 1)⟩,⟨Z768,(R Z4500 u117 117),(R (R Z7774 u52 52) u116 116),Z768⟩,⟨Z1706,Z5256,Z1706,Z1706⟩,⟨Z2440,Z5632,Z2440,Z2440⟩⟩,⟨⟨(R u76 Z185 76),Z3931,Z6919,(R u76 Z185 76)⟩,⟨Z938,Z4931,Z938,Z938⟩,⟨(R u104 Z1849 104),(R Z5363 u90 90),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨Z2735,Z5771,Z2735,Z2735⟩⟩,⟨⟨(R u1 Z392 1),Z4232,(R (R Z7200 u52 52) u116 116),(R u1 Z392 1)⟩,⟨(R u71 Z1165 71),Z5016,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2102 57),Z5448,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z3047 121),Z6086,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u76 Z594 76),Z4358,Z7535,(R u76 Z594 76)⟩,⟨Z1389,(R Z5125 u84 84),Z1389,Z1389⟩,⟨Z2256,(R Z5546 u93 93),Z2256,Z2256⟩,⟨Z3424,Z6402,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3758,Z6800,(R u65 Z27 65)⟩,⟨(R u76 Z796 76),Z4582,(R (R Z7851 u52 52) u116 116),(R u76 Z796 76)⟩,⟨Z1741,(R Z5308 u117 117),Z1741,Z1741⟩,⟨(R Z2503 u128 128),(R Z5668 u117 117),(R Z2503 u128 128),(R Z2503 u128 128)⟩⟩,⟨⟨Z270,(R Z4068 u93 93),Z6964,Z270⟩,⟨(R (R Z992 u28 28) u52 52),(R (R Z4948 u90 90) u117 117),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R (R Z1923 u103 103) u117 117),(R Z5380 u90 90),(R (R Z1923 u103 103) u117 117),(R (R Z1923 u103 103) u117 117)⟩,⟨Z2848,Z5808,Z2848,Z2848⟩⟩,⟨⟨Z460,(R Z4267 u90 90),(R (R Z7292 u52 52) u116 116),Z460⟩,⟨Z1206,Z5049,Z1206,Z1206⟩,⟨(R (R Z2159 u46 46) u58 58),Z5476,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R Z3121 u116 116),Z6158,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R Z650 u93 93),(R Z4384 u93 93),Z7609,(R Z650 u93 93)⟩,⟨(R u62 (R u30 Z1507 30) 62),(R Z5166 u84 84),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R u76 Z2283 76),(R Z5564 u93 93),(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3501,Z6510,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3803,Z6823,(R u1 Z43 1)⟩,⟨(R u65 Z840 65),Z4666,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1762,(R (R Z5328 u90 90) u93 93),Z1762,Z1762⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z5689 u117 117),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4124 u84 84),(R (R Z7034 u52 52) u116 116),(R u7 Z306 7)⟩,⟨(R u30 Z1081 30),(R Z4969 u93 93),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R u104 Z1963 104),(R (R Z5399 u90 90) u117 117),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u104 Z2920 104),(R Z5858 u117 117),(R u104 Z2920 104),(R u104 Z2920 104)⟩⟩,⟨⟨(R Z518 u12 12),(R Z4290 u90 90),Z7400,(R Z518 u12 12)⟩,⟨(R u57 Z1239 57),(R (R Z5075 u84 84) u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2198,(R Z5509 u93 93),Z2198,Z2198⟩,⟨Z3319,Z6234,Z3319,Z3319⟩⟩,⟨⟨Z689,(R Z4403 u93 93),(R (R Z7665 u52 52) u116 116),Z689⟩,⟨(R u127 Z1586 127),(R Z5201 u90 90),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨Z2332,Z5589,Z2332,Z2332⟩,⟨Z3564,Z6618,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3839,(R (R Z6861 u52 52) u116 116),(R u7 (R u1 Z99 1) 7)⟩,⟨Z882,(R Z4911 u84 84),Z882,Z882⟩,⟨(R Z1813 u103 103),(R Z5345 u90 90),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R Z2635 u52 52),Z5717,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4172 u84 84),Z7078,(R u7 Z337 7)⟩,⟨(R Z1127 u94 94),Z4986,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u104 Z2071 104),(R Z5421 u93 93),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u121 Z2961 121),Z6006,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u76 Z578 76),(R Z4314 u93 93),Z7494,(R u76 Z578 76)⟩,⟨Z1358,(R (R Z5105 u84 84) u93 93),Z1358,Z1358⟩,⟨Z2233,(R Z5526 u93 93),Z2233,Z2233⟩,⟨Z3372,Z6326,Z3372,Z3372⟩⟩,⟨⟨(R u7 Z722 7),Z4440,(R Z7737 u28 28),(R u7 Z722 7)⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5229 u93 93),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u126 Z2391 126),Z5609,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3647,Z6716,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3722,Z6779,(R u1 Z15 1)⟩,⟨(R Z779 u12 12),Z4531,(R (R Z7806 u52 52) u116 116),(R Z779 u12 12)⟩,⟨Z1717,Z5270,Z1717,Z1717⟩,⟨Z2454,Z5641,Z2454,Z2454⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4050 u84 84),Z6926,(R u7 (R u1 Z205 1) 7)⟩,⟨Z954,Z4935,Z954,Z954⟩,⟨Z1859,(R Z5367 u90 90),Z1859,Z1859⟩,⟨(R (R Z2744 u54 54) u61 61),Z5786,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4254 u90 90),Z7224,(R u65 Z421 65)⟩,⟨(R u71 Z1172 71),Z5023,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2119 121),Z5456,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u127 (R u121 Z3057 121) 127),Z6102,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R u76 Z598 76),(R Z4369 u93 93),(R (R Z7555 u52 52) u116 116),(R u76 Z598 76)⟩,⟨Z1393,(R Z5136 u84 84),Z1393,Z1393⟩,⟨Z2269,(R Z5551 u93 93),Z2269,Z2269⟩,⟨Z3430,Z6426,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3763,Z6807,(R u65 Z31 65)⟩,⟨Z800,Z4596,Z800,Z800⟩,⟨Z1749,(R Z5315 u90 90),Z1749,Z1749⟩,⟨(R u57 Z2518 57),Z5674,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z288,Z4086,Z6978,Z288⟩,⟨Z1032,Z4954,Z1032,Z1032⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),(R Z5385 u90 90),(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨Z2858,Z5818,Z2858,Z2858⟩⟩,⟨⟨(R u76 Z467 76),(R Z4274 u90 90),Z7299,(R u76 Z467 76)⟩,⟨Z1217,(R Z5058 u84 84),Z1217,Z1217⟩,⟨Z2171,Z5482,Z2171,Z2171⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),Z6174,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨Z654,(R Z4388 u93 93),(R (R Z7616 u52 52) u116 116),Z654⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z5181 u84 84),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R u76 Z2287 76),(R Z5569 u93 93),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3509,(R Z6538 u28 28),Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3809,Z6833,(R u65 Z63 65)⟩,⟨(R u65 Z849 65),Z4688,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1768,(R (R Z5332 u90 90) u93 93),Z1768,Z1768⟩,⟨Z2596,(R Z5694 u117 117),Z2596,Z2596⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4128 u84 84) u90 90),Z7056,(R u71 Z318 71)⟩,⟨(R Z1099 u54 54),(R Z4973 u93 93),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨Z1969,(R (R Z5404 u90 90) u117 117),Z1969,Z1969⟩,⟨(R u57 Z2941 57),Z5958,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u76 Z523 76),(R Z4295 u90 90),Z7419,(R u76 Z523 76)⟩,⟨(R u57 Z1251 57),(R (R Z5079 u84 84) u90 90),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2210,(R Z5513 u93 93),Z2210,Z2210⟩,⟨Z3326,(R Z6254 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R Z701 u94 94),(R Z4414 u93 93),(R Z7690 u28 28),(R Z701 u94 94)⟩,⟨(R u127 Z1598 127),(R Z5205 u90 90),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R Z2342 u125 125),Z5593,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3572,Z6642,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3859,(R (R Z6879 u52 52) u116 116),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z4916 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1817 u103 103),(R Z5349 u90 90),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2651,Z5736,Z2651,Z2651⟩⟩,⟨⟨(R u71 Z361 71),(R Z4184 u84 84),Z7106,(R u71 Z361 71)⟩,⟨(R u7 Z1135 7),Z4992,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u104 Z2075 104),(R Z5425 u93 93),(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6026,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u76 Z582 76),Z4328,Z7508,(R u76 Z582 76)⟩,⟨(R Z1365 u28 28),(R (R Z5109 u84 84) u93 93),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2239,(R Z5530 u93 93),Z2239,Z2239⟩,⟨Z3378,Z6346,Z3378,Z3378⟩⟩,⟨⟨(R u71 Z736 71),Z4460,(R Z7745 u28 28),(R u71 Z736 71)⟩,⟨(R u1 Z1666 1),(R Z5233 u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2401,Z5615,Z2401,Z2401⟩,⟨Z3656,Z6724,Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3732,Z6786,(R u65 Z19 65)⟩,⟨(R Z784 u12 12),Z4554,(R (R Z7815 u52 52) u116 116),(R Z784 u12 12)⟩,⟨Z1724,Z5279,Z1724,Z1724⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),Z5655,(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4056,Z6934,(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z966 u84 84),(R Z4940 u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1873,(R Z5371 u90 90),Z1873,Z1873⟩,⟨(R u126 Z2815 126),Z5794,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4258 u90 90) u93 93),(R Z7250 u28 28),(R u65 Z428 65)⟩,⟨Z1182,Z5031,Z1182,Z1182⟩,⟨(R u121 Z2126 121),Z5465,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3071,Z6118,Z3071,Z3071⟩⟩,⟨⟨Z620,(R Z4373 u93 93),Z7581,Z620⟩,⟨(R u76 Z1439 76),(R Z5148 u84 84),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2273,(R (R Z5555 u93 93) u117 117),Z2273,Z2273⟩,⟨Z3447,Z6450,Z3447,Z3447⟩⟩⟩,⟨⟨⟨Z35,Z3780,Z6811,Z35⟩,⟨Z804,Z4610,Z804,Z804⟩,⟨Z1754,(R Z5319 u90 90),Z1754,Z1754⟩,⟨(R u121 Z2542 121),Z5678,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z292,Z4102,Z6988,Z292⟩,⟨(R Z1070 u93 93),Z4958,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u104 Z1952 104),(R Z5390 u90 90),(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨Z2878,Z5830,Z2878,Z2878⟩⟩,⟨⟨(R u76 Z481 76),(R Z4279 u90 90),(R Z7353 u28 28),(R u76 Z481 76)⟩,⟨Z1228,(R Z5064 u84 84),Z1228,Z1228⟩,⟨Z2183,(R Z5490 u117 117),Z2183,Z2183⟩,⟨(R u127 Z3257 127),(R Z6194 u28 28),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z663,(R Z4392 u93 93),Z7629,Z663⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z5193 u90 90),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2310,(R Z5574 u93 93),Z2310,Z2310⟩,⟨Z3521,(R Z6558 u28 28),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3827,(R Z6841 u28 28),(R u65 Z67 65)⟩,⟨(R u65 Z856 65),(R Z4716 u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1779,(R (R (R Z5336 u90 90) u93 93) u117 117),Z1779,Z1779⟩,⟨(R Z2610 u116 116),Z5699,(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4142 u84 84),Z7062,(R u71 Z324 71)⟩,⟨Z1109,(R Z4977 u93 93),Z1109,Z1109⟩,⟨(R u7 Z1993 7),(R Z5409 u90 90),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z5974,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z531,(R (R Z4299 u90 90) u117 117),(R (R Z7442 u52 52) u116 116),Z531⟩,⟨(R u30 Z1293 30),(R (R (R Z5084 u84 84) u90 90) u117 117),(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨Z2219,(R (R Z5517 u93 93) u117 117),Z2219,Z2219⟩,⟨Z3337,Z6294,Z3337,Z3337⟩⟩,⟨⟨Z705,Z4422,Z7705,Z705⟩,⟨(R u30 Z1620 30),Z5220,(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨(R Z2347 u125 125),Z5598,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3606,(R (R Z6666 u52 52) u116 116),Z3606,Z3606⟩⟩⟩,⟨⟨⟨Z157,Z3863,Z6888,Z157⟩,⟨(R Z915 u90 90),(R Z4923 u93 93),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1827,(R Z5354 u90 90),Z1827,Z1827⟩,⟨Z2658,Z5753,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z365 71),Z4194,Z7145,(R u71 Z365 71)⟩,⟨(R u7 Z1143 7),Z4997,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u104 (R Z2079 u103 103) 104),(R Z5429 u93 93),(R u104 (R Z2079 u103 103) 104),(R u104 (R Z2079 u103 103) 104)⟩,⟨(R u57 Z3020 57),Z6042,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u76 Z586 76),Z4338,Z7515,(R u76 Z586 76)⟩,⟨Z1372,(R (R Z5113 u84 84) u93 93),Z1372,Z1372⟩,⟨Z2243,(R Z5536 u93 93),Z2243,Z2243⟩,⟨Z3386,(R Z6362 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u71 Z745 71),Z4474,(R (R (R Z7752 u28 28) u52 52) u116 116),(R u71 Z745 71)⟩,⟨(R u65 Z1692 65),Z5240,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2423,(R Z5621 u117 117),Z2423,Z2423⟩,⟨Z3668,(R (R Z6729 u52 52) u116 116),Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3738,Z6793,(R u65 Z23 65)⟩,⟨(R u76 Z790 76),Z4562,(R (R Z7828 u52 52) u116 116),(R u76 Z790 76)⟩,⟨Z1731,Z5290,Z1731,Z1731⟩,⟨(R u104 Z2489 104),Z5664,(R u104 Z2489 104),(R u104 Z2489 104)⟩⟩,⟨⟨Z263,(R Z4060 u90 90),Z6942,Z263⟩,⟨Z971,(R Z4944 u90 90),Z971,Z971⟩,⟨Z1902,(R Z5376 u90 90),Z1902,Z1902⟩,⟨Z2825,Z5802,Z2825,Z2825⟩⟩,⟨⟨Z440,(R Z4262 u90 90),(R (R Z7270 u52 52) u116 116),Z440⟩,⟨Z1200,(R Z5038 u117 117),Z1200,Z1200⟩,⟨Z2138,Z5471,Z2138,Z2138⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z6134,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z632,(R Z4378 u93 93),(R Z7593 u28 28),Z632⟩,⟨(R u30 Z1455 30),(R Z5155 u84 84),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R u76 Z2278 76),(R Z5560 u93 93),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3472,(R (R Z6486 u52 52) u116 116),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3786,(R (R Z6816 u52 52) u116 116),(R u1 Z39 1)⟩,⟨(R u1 Z817 1),Z4624,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1758,(R (R Z5323 u90 90) u117 117),Z1758,Z1758⟩,⟨Z2560,Z5684,Z2560,Z2560⟩⟩,⟨⟨Z296,Z4114,(R (R Z7014 u52 52) u116 116),Z296⟩,⟨(R (R Z1075 u93 93) u117 117),Z4963,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z1956,(R Z5394 u90 90),Z1956,Z1956⟩,⟨(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64),(R Z5847 u117 117),(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64),(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z512,(R Z4284 u90 90),(R (R Z7375 u52 52) u116 116),Z512⟩,⟨Z1232,(R (R Z5069 u84 84) u117 117),Z1232,Z1232⟩,⟨Z2188,Z5501,Z2188,Z2188⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),Z6218,(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨Z679,(R Z4396 u93 93),(R (R Z7641 u52 52) u116 116),Z679⟩,⟨(R Z1577 u63 63),(R Z5197 u90 90),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R Z5582 u93 93) u117 117),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3545,Z6586,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3831,Z6852,(R u65 Z71 65)⟩,⟨Z875,(R (R Z4907 u84 84) u93 93),Z875,Z875⟩,⟨Z1790,(R Z5341 u90 90),Z1790,Z1790⟩,⟨Z2625,Z5705,Z2625,Z2625⟩⟩,⟨⟨(R u71 Z330 71),(R Z4158 u84 84),Z7070,(R u71 Z330 71)⟩,⟨Z1121,Z4982,Z1121,Z1121⟩,⟨(R u104 Z2067 104),(R Z5415 u90 90),(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u121 Z2953 121),(R Z5990 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u76 Z574 76),(R Z4304 u90 90),(R (R Z7472 u52 52) u116 116),(R u76 Z574 76)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5093 u84 84),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2224,(R Z5522 u93 93),Z2224,Z2224⟩,⟨Z3353,(R Z6310 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u7 Z714 7),Z4427,Z7714,(R u7 Z714 7)⟩,⟨Z1649,(R Z5225 u93 93),Z1649,Z1649⟩,⟨(R u126 Z2384 126),Z5602,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3620,(R (R Z6702 u52 52) u116 116),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z164,Z3875,Z6897,Z164⟩,⟨Z919,Z4927,Z919,Z919⟩,⟨(R (R Z1844 u40 40) u52 52),(R Z5358 u90 90),(R (R Z1844 u40 40) u52 52),(R (R Z1844 u40 40) u52 52)⟩,⟨(R Z2662 u116 116),Z5758,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z4211,(R (R Z7156 u52 52) u116 116),(R u104 (R u71 Z369 71) 104)⟩,⟨(R u7 Z1149 7),Z5010,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2086 57),Z5444,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3033 57),Z6058,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u76 Z590 76),Z4346,(R Z7524 u28 28),(R u76 Z590 76)⟩,⟨Z1377,(R Z5118 u84 84),Z1377,Z1377⟩,⟨Z2248,(R Z5540 u93 93),Z2248,Z2248⟩,⟨Z3413,Z6386,Z3413,Z3413⟩⟩,⟨⟨(R u71 Z751 71),Z4484,(R (R (R Z7766 u28 28) u52 52) u116 116),(R u71 Z751 71)⟩,⟨(R u65 Z1700 65),Z5248,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2431,Z5626,Z2431,Z2431⟩,⟨Z3677,Z6741,Z3677,Z3677⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3713,Z6764,(R u1 Z6 1)⟩,⟨Z773,Z4506,(R (R Z7780 u52 52) u116 116),Z773⟩,⟨Z1712,Z5265,Z1712,Z1712⟩,⟨(R u127 Z2443 127),Z5633,(R u127 Z2443 127),(R u127 Z2443 127)⟩⟩,⟨⟨(R Z190 u84 84),Z3935,Z6920,(R Z190 u84 84)⟩,⟨Z940,Z4932,Z940,Z940⟩,⟨(R u104 Z1851 104),(R Z5364 u90 90),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R (R Z2740 u54 54) u61 61),Z5772,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4239 u117 117),(R (R Z7213 u52 52) u116 116),(R u1 Z398 1)⟩,⟨(R u71 Z1167 71),(R Z5017 u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2112 121),(R Z5450 u117 117),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z3048 121),Z6090,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u76 Z595 76),Z4360,(R (R Z7537 u52 52) u116 116),(R u76 Z595 76)⟩,⟨Z1390,(R Z5127 u84 84),Z1390,Z1390⟩,⟨Z2259,(R (R Z5547 u93 93) u117 117),Z2259,Z2259⟩,⟨Z3425,(R Z6410 u28 28),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3759,Z6802,(R u65 Z28 65)⟩,⟨(R u76 Z797 76),Z4584,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1743,Z5310,Z1743,Z1743⟩,⟨Z2507,Z5670,Z2507,Z2507⟩⟩,⟨⟨Z272,Z4069,Z6967,Z272⟩,⟨(R (R Z994 u28 28) u52 52),(R Z4949 u90 90),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z1924,(R Z5382 u90 90),Z1924,Z1924⟩,⟨(R Z2849 u63 63),Z5809,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R Z461 u12 12),(R Z4268 u90 90),Z7293,(R Z461 u12 12)⟩,⟨Z1207,(R Z5052 u117 117),Z1207,Z1207⟩,⟨(R (R Z2161 u46 46) u58 58),Z5478,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u126 Z3204 126),(R (R Z6162 u52 52) u116 116),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R Z651 u93 93),(R Z4385 u93 93),(R (R Z7610 u52 52) u116 116),(R Z651 u93 93)⟩,⟨(R u62 (R u30 Z1509 30) 62),(R Z5170 u84 84),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R u76 Z2284 76),(R Z5566 u93 93),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3503,Z6518,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3805,(R Z6829 u28 28),(R u1 Z44 1)⟩,⟨(R u65 Z843 65),Z4667,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1763,(R (R Z5329 u90 90) u93 93),Z1763,Z1763⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z5690,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4125 u84 84) u90 90),(R (R Z7036 u52 52) u116 116),(R u7 Z314 7)⟩,⟨Z1082,(R Z4970 u93 93),Z1082,Z1082⟩,⟨(R u104 Z1965 104),(R Z5400 u90 90),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R (R Z2926 u116 116) u128 128),Z5860,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨Z519,(R Z4291 u90 90),(R (R Z7409 u52 52) u116 116),Z519⟩,⟨(R u57 Z1242 57),(R (R Z5076 u84 84) u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2200,(R Z5510 u93 93),Z2200,Z2200⟩,⟨Z3321,Z6238,Z3321,Z3321⟩⟩,⟨⟨Z693,(R (R Z4407 u93 93) u117 117),Z7674,Z693⟩,⟨(R u127 Z1588 127),(R Z5202 u90 90),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨Z2334,Z5590,Z2334,Z2334⟩,⟨Z3568,(R (R Z6622 u52 52) u116 116),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3840,(R (R Z6867 u52 52) u116 116),(R u7 (R u1 Z100 1) 7)⟩,⟨Z885,(R Z4912 u84 84),Z885,Z885⟩,⟨(R Z1814 u103 103),(R Z5346 u90 90),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R Z2637 u52 52),Z5718,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4176 u84 84) u117 117),(R (R Z7093 u52 52) u116 116),(R u7 Z339 7)⟩,⟨(R Z1128 u94 94),(R Z4987 u117 117),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u104 Z2072 104),(R Z5422 u93 93),(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R u121 Z2962 121),Z6014,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u76 Z579 76),(R Z4315 u93 93),Z7497,(R u76 Z579 76)⟩,⟨(R Z1362 u28 28),(R (R Z5106 u84 84) u93 93),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2236,(R Z5527 u93 93),Z2236,Z2236⟩,⟨Z3373,Z6334,Z3373,Z3373⟩⟩,⟨⟨(R u7 Z723 7),Z4444,(R (R (R Z7739 u28 28) u52 52) u116 116),(R u7 Z723 7)⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z5230 u93 93),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u126 Z2393 126),Z5610,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3649,Z6718,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3725,Z6780,(R u1 Z16 1)⟩,⟨(R Z780 u12 12),(R Z4539 u117 117),Z7812,(R Z780 u12 12)⟩,⟨Z1718,Z5274,Z1718,Z1718⟩,⟨Z2461,(R Z5647 u117 117),Z2461,Z2461⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4051 u84 84),Z6928,(R u7 (R u1 Z206 1) 7)⟩,⟨Z958,(R Z4937 u90 90),Z958,Z958⟩,⟨(R u104 Z1862 104),(R Z5368 u90 90),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u126 Z2809 126),Z5789,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4255 u90 90),(R (R Z7225 u52 52) u116 116),(R u65 Z422 65)⟩,⟨(R u71 Z1174 71),Z5027,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2121 121),(R Z5460 u117 117),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z3058 121),Z6106,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z599,(R Z4370 u93 93),(R (R Z7562 u52 52) u116 116),Z599⟩,⟨(R u76 Z1426 76),(R Z5138 u84 84),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2270,(R Z5552 u93 93),Z2270,Z2270⟩,⟨Z3441,Z6434,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3775,(R Z6808 u28 28),(R u65 Z32 65)⟩,⟨(R u76 Z801 76),Z4598,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1750,(R Z5316 u90 90),Z1750,Z1750⟩,⟨(R u57 Z2522 57),Z5675,(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨Z289,Z4094,(R (R Z6980 u52 52) u116 116),Z289⟩,⟨Z1044,Z4955,Z1044,Z1044⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R Z5386 u90 90) u117 117),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u127 Z2860 127),(R Z5819 u117 117),(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨(R u76 Z470 76),(R Z4275 u90 90),Z7300,(R u76 Z470 76)⟩,⟨Z1222,(R (R Z5059 u84 84) u93 93),Z1222,Z1222⟩,⟨Z2173,Z5483,Z2173,Z2173⟩,⟨(R u127 Z3254 127),Z6178,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u30 Z655 30),(R Z4389 u93 93),(R (R Z7621 u52 52) u116 116),(R u30 Z655 30)⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z5185 u84 84),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R u76 Z2288 76),(R Z5570 u93 93),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3512,(R Z6542 u28 28),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3818,Z6835,(R u65 Z64 65)⟩,⟨(R u65 Z851 65),(R Z4696 u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1770,(R (R Z5333 u90 90) u93 93),Z1770,Z1770⟩,⟨Z2605,Z5695,Z2605,Z2605⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4134 u84 84) u93 93),Z7057,(R u71 Z319 71)⟩,⟨Z1103,(R Z4974 u93 93),Z1103,Z1103⟩,⟨Z1975,(R Z5405 u90 90),Z1975,Z1975⟩,⟨(R u57 Z2945 57),Z5962,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u76 Z525 76),(R Z4296 u90 90),Z7420,(R u76 Z525 76)⟩,⟨(R u121 Z1276 121),(R (R Z5080 u84 84) u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2212,(R Z5514 u93 93),Z2212,Z2212⟩,⟨Z3327,Z6266,Z3327,Z3327⟩⟩,⟨⟨(R Z702 u94 94),(R Z4415 u93 93),(R Z7693 u28 28),(R Z702 u94 94)⟩,⟨(R Z1600 u93 93),(R Z5206 u90 90),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R Z2344 u125 125),(R Z5594 u117 117),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3575,(R (R Z6646 u52 52) u116 116),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3860,(R (R Z6881 u52 52) u116 116),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z4919 u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1818,(R Z5350 u90 90),Z1818,Z1818⟩,⟨Z2652,Z5741,Z2652,Z2652⟩⟩,⟨⟨(R u71 Z362 71),(R Z4190 u90 90),(R (R Z7126 u52 52) u116 116),(R u71 Z362 71)⟩,⟨(R u7 Z1137 7),Z4993,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u104 Z2076 104),(R Z5426 u93 93),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6030,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u76 Z583 76),Z4330,(R (R Z7510 u52 52) u116 116),(R u76 Z583 76)⟩,⟨(R Z1366 u28 28),(R (R Z5110 u84 84) u93 93),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2240,(R Z5532 u93 93),Z2240,Z2240⟩,⟨Z3382,Z6350,Z3382,Z3382⟩⟩,⟨⟨(R u71 Z739 71),Z4464,(R (R (R Z7746 u28 28) u52 52) u116 116),(R u71 Z739 71)⟩,⟨(R u1 Z1672 1),Z5235,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2402,Z5617,Z2402,Z2402⟩,⟨Z3658,Z6725,Z3658,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3733,Z6787,(R u65 Z20 65)⟩,⟨(R u76 Z785 76),Z4555,(R (R Z7817 u52 52) u116 116),(R u76 Z785 76)⟩,⟨Z1726,Z5283,Z1726,Z1726⟩,⟨(R u104 Z2482 104),(R Z5659 u117 117),(R u104 Z2482 104),(R u104 Z2482 104)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4057 u90 90),Z6938,(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z967 u84 84),(R Z4941 u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1879,(R Z5373 u90 90),Z1879,Z1879⟩,⟨(R u126 Z2816 126),Z5796,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4259 u90 90) u93 93),(R Z7253 u28 28),(R u65 Z430 65)⟩,⟨Z1193,(R Z5032 u117 117),Z1193,Z1193⟩,⟨(R u121 Z2128 121),Z5466,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z6122,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z621,(R Z4374 u93 93),Z7584,Z621⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5150 u84 84),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u76 Z2275 76),(R Z5556 u93 93),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3469,(R Z6454 u28 28),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3782,Z6812,(R u1 Z36 1)⟩,⟨Z808,Z4612,Z808,Z808⟩,⟨Z1755,(R Z5320 u90 90),Z1755,Z1755⟩,⟨(R u121 Z2547 121),Z5680,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z293,(R Z4107 u117 117),(R (R Z6990 u52 52) u116 116),Z293⟩,⟨(R Z1072 u117 117),Z4959,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u104 Z1953 104),(R Z5391 u90 90),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64),Z5841,(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64),(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R Z491 u90 90),(R Z4281 u90 90),(R Z7358 u28 28),(R Z491 u90 90)⟩,⟨(R Z1229 u84 84),(R Z5066 u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2185,Z5492,Z2185,Z2185⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),Z6198,(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u30 Z664 30),(R Z4393 u93 93),(R (R Z7630 u52 52) u116 116),(R u30 Z664 30)⟩,⟨Z1553,(R (R Z5194 u90 90) u93 93),Z1553,Z1553⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5575 u93 93),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3524,(R (R (R Z6562 u28 28) u52 52) u116 116),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3828,(R Z6844 u28 28),(R u65 Z68 65)⟩,⟨Z859,(R Z4904 u84 84),Z859,Z859⟩,⟨Z1787,(R (R Z5337 u90 90) u93 93),Z1787,Z1787⟩,⟨Z2611,Z5700,Z2611,Z2611⟩⟩,⟨⟨(R u71 Z325 71),(R Z4147 u84 84),Z7064,(R u71 Z325 71)⟩,⟨Z1114,Z4979,Z1114,Z1114⟩,⟨(R u7 Z1995 7),(R Z5410 u90 90),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2949 121),Z5978,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z535,(R (R Z4300 u90 90) u117 117),(R (R (R Z7451 u28 28) u52 52) u116 116),Z535⟩,⟨(R u30 Z1294 30),(R (R Z5085 u84 84) u90 90),(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨Z2220,(R Z5518 u93 93),Z2220,Z2220⟩,⟨Z3339,Z6298,Z3339,Z3339⟩⟩,⟨⟨(R u7 Z707 7),Z4423,Z7706,(R u7 Z707 7)⟩,⟨Z1637,(R Z5222 u93 93),Z1637,Z1637⟩,⟨(R u126 Z2377 126),Z5599,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3610,Z6670,Z3610,Z3610⟩⟩⟩,⟨⟨⟨Z160,Z3864,Z6889,Z160⟩,⟨(R (R Z916 u84 84) u90 90),Z4924,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1833,(R Z5355 u90 90),Z1833,Z1833⟩,⟨Z2659,Z5754,Z2659,Z2659⟩⟩,⟨⟨(R u71 Z366 71),(R Z4199 u93 93),Z7148,(R u71 Z366 71)⟩,⟨(R u7 Z1145 7),Z4999,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u104 (R Z2080 u103 103) 104),Z5435,(R u104 (R Z2080 u103 103) 104),(R u104 (R Z2080 u103 103) 104)⟩,⟨(R u57 Z3021 57),Z6046,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u76 Z587 76),Z4340,Z7518,(R u76 Z587 76)⟩,⟨Z1373,(R Z5115 u84 84),Z1373,Z1373⟩,⟨Z2244,(R Z5537 u93 93),Z2244,Z2244⟩,⟨Z3388,Z6366,Z3388,Z3388⟩⟩,⟨⟨(R u71 Z746 71),Z4475,(R Z7755 u28 28),(R u71 Z746 71)⟩,⟨(R u65 Z1694 65),Z5241,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2426 u63 63),Z5622,(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3671,Z6732,Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3739,Z6794,(R u65 Z24 65)⟩,⟨(R u76 Z791 76),Z4564,(R (R Z7830 u52 52) u116 116),(R u76 Z791 76)⟩,⟨Z1734,Z5292,Z1734,Z1734⟩,⟨(R u104 Z2491 104),Z5665,(R u104 Z2491 104),(R u104 Z2491 104)⟩⟩,⟨⟨Z267,Z4062,Z6955,Z267⟩,⟨Z973,(R Z4945 u90 90),Z973,Z973⟩,⟨(R Z1919 u103 103),(R Z5377 u90 90),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨Z2826,(R Z5803 u117 117),Z2826,Z2826⟩⟩,⟨⟨Z447,(R Z4263 u90 90),Z7274,Z447⟩,⟨Z1201,Z5040,Z1201,Z1201⟩,⟨Z2145,Z5473,Z2145,Z2145⟩,⟨(R (R Z3118 u116 116) u128 128),Z6138,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R Z646 u93 93),(R Z4380 u93 93),(R Z7594 u28 28),(R Z646 u93 93)⟩,⟨Z1461,(R Z5158 u84 84),Z1461,Z1461⟩,⟨Z2279,(R Z5561 u93 93),Z2279,Z2279⟩,⟨Z3489,(R Z6494 u28 28),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3787,Z6817,(R u1 Z40 1)⟩,⟨(R u1 Z823 1),Z4630,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1759,(R Z5324 u90 90),Z1759,Z1759⟩,⟨Z2570,Z5685,Z2570,Z2570⟩⟩,⟨⟨Z297,Z4116,Z7018,Z297⟩,⟨Z1076,Z4964,Z1076,Z1076⟩,⟨Z1957,(R Z5395 u90 90),Z1957,Z1957⟩,⟨(R u104 Z2907 104),(R Z5848 u117 117),(R u104 Z2907 104),(R u104 Z2907 104)⟩⟩,⟨⟨(R Z514 u12 12),(R Z4286 u90 90),Z7384,(R Z514 u12 12)⟩,⟨(R Z1233 u84 84),(R Z5071 u84 84),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2189,(R Z5503 u117 117),Z2189,Z2189⟩,⟨(R u127 (R Z3263 u125 125) 127),Z6222,(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨Z680,(R Z4399 u93 93),(R Z7643 u28 28),Z680⟩,⟨(R Z1578 u63 63),(R Z5198 u90 90),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R Z2321 u61 61),(R Z5584 u93 93),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3546,(R (R Z6594 u52 52) u116 116),Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z87,Z3833,(R (R Z6854 u52 52) u116 116),Z87⟩,⟨Z877,(R Z4908 u84 84),Z877,Z877⟩,⟨Z1793,(R Z5342 u90 90),Z1793,Z1793⟩,⟨Z2629,Z5708,Z2629,Z2629⟩⟩,⟨⟨(R (R u71 Z333 71) u103 103),(R Z4162 u84 84),Z7074,(R (R u71 Z333 71) u103 103)⟩,⟨(R Z1123 u94 94),Z4983,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u104 Z2068 104),(R Z5418 u93 93),(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨(R u121 Z2955 121),Z5994,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u76 Z575 76),(R Z4306 u90 90),(R (R Z7484 u52 52) u116 116),(R u76 Z575 76)⟩,⟨Z1341,(R (R Z5102 u84 84) u93 93),Z1341,Z1341⟩,⟨Z2225,(R Z5523 u93 93),Z2225,Z2225⟩,⟨Z3355,Z6314,Z3355,Z3355⟩⟩,⟨⟨(R u7 Z716 7),Z4432,(R (R Z7716 u52 52) u116 116),(R u7 Z716 7)⟩,⟨(R Z1653 u94 94),(R Z5226 u93 93),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u126 Z2386 126),Z5605,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3633,(R (R Z6710 u52 52) u116 116),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3881,(R (R Z6899 u52 52) u116 116),(R Z165 u12 12)⟩,⟨Z922,Z4928,Z922,Z922⟩,⟨(R u104 Z1845 104),(R (R Z5359 u90 90) u117 117),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R Z2663 u116 116),Z5759,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z4216,(R (R Z7168 u52 52) u116 116),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u71 Z1158 71),Z5012,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2089 57),Z5445,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3034 57),(R Z6062 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u76 Z591 76),Z4348,(R Z7525 u28 28),(R u76 Z591 76)⟩,⟨Z1378,(R Z5119 u84 84),Z1378,Z1378⟩,⟨Z2250,(R Z5542 u93 93),Z2250,Z2250⟩,⟨Z3415,Z6390,Z3415,Z3415⟩⟩,⟨⟨Z754,Z4486,(R (R (R Z7768 u28 28) u52 52) u116 116),Z754⟩,⟨(R u65 Z1701 65),Z5249,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u127 Z2433 127),Z5627,(R u127 Z2433 127),(R u127 Z2433 127)⟩,⟨Z3707,Z6744,Z3707,Z3707⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3716,Z6775,(R u1 Z7 1)⟩,⟨Z774,Z4514,(R (R Z7792 u52 52) u116 116),Z774⟩,⟨Z1714,Z5266,Z1714,Z1714⟩,⟨(R u127 Z2446 127),(R Z5634 u117 117),(R u127 Z2446 127),(R u127 Z2446 127)⟩⟩,⟨⟨Z194,Z3939,Z6924,Z194⟩,⟨Z942,(R Z4933 u117 117),Z942,Z942⟩,⟨(R u104 Z1855 104),(R Z5365 u90 90),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R (R Z2741 u54 54) u61 61),Z5777,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4240 u117 117),Z7220,(R u65 Z415 65)⟩,⟨(R u71 Z1169 71),Z5019,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2115 121),Z5451,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u127 (R u121 Z3055 121) 127),(R (R Z6094 u52 52) u116 116),(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R u76 Z596 76),Z4362,(R (R Z7544 u52 52) u116 116),(R u76 Z596 76)⟩,⟨Z1391,(R Z5128 u84 84),Z1391,Z1391⟩,⟨(R Z2264 u12 12),(R Z5548 u93 93),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3427,Z6418,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3760,(R (R Z6804 u52 52) u116 116),(R u65 Z29 65)⟩,⟨Z798,Z4590,Z798,Z798⟩,⟨Z1744,(R (R Z5313 u90 90) u93 93),Z1744,Z1744⟩,⟨(R u57 Z2509 57),Z5672,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z285,Z4078,(R (R Z6969 u52 52) u116 116),Z285⟩,⟨(R (R Z996 u28 28) u52 52),(R Z4950 u90 90),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z1931,(R Z5383 u90 90),Z1931,Z1931⟩,⟨(R Z2850 u63 63),(R Z5812 u117 117),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4271 u90 90),Z7294,(R Z462 u12 12)⟩,⟨Z1210,Z5054,Z1210,Z1210⟩,⟨(R (R Z2162 u46 46) u58 58),Z5479,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u126 Z3205 126),Z6166,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z652,(R Z4386 u93 93),Z7614,Z652⟩,⟨(R u62 (R u30 Z1510 30) 62),(R Z5172 u84 84),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨Z2285,(R Z5567 u93 93),Z2285,Z2285⟩,⟨Z3505,(R (R Z6526 u52 52) u116 116),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3806,Z6831,(R u1 Z45 1)⟩,⟨(R u65 Z845 65),Z4668,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1764,(R (R Z5330 u90 90) u93 93),Z1764,Z1764⟩,⟨Z2592,Z5691,Z2592,Z2592⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4126 u84 84) u90 90),Z7054,(R u7 Z316 7)⟩,⟨Z1088,(R Z4971 u93 93),Z1088,Z1088⟩,⟨(R u104 Z1966 104),(R Z5401 u90 90),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u57 Z2939 57),(R Z5869 u117 117),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u76 Z520 76),(R Z4292 u90 90),Z7412,(R u76 Z520 76)⟩,⟨(R u57 Z1248 57),(R (R Z5077 u84 84) u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2204,(R Z5511 u93 93),Z2204,Z2204⟩,⟨Z3323,Z6242,Z3323,Z3323⟩⟩,⟨⟨Z696,(R (R Z4408 u93 93) u117 117),(R (R Z7683 u52 52) u116 116),Z696⟩,⟨(R u127 Z1589 127),(R Z5203 u90 90),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨Z2336,Z5591,Z2336,Z2336⟩,⟨Z3569,Z6626,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3854,Z6870,(R u7 (R u1 Z101 1) 7)⟩,⟨Z897,(R Z4914 u84 84),Z897,Z897⟩,⟨Z1815,(R Z5347 u90 90),Z1815,Z1815⟩,⟨(R Z2638 u52 52),Z5719,(R Z2638 u52 52),(R Z2638 u52 52)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4180 u84 84),Z7100,(R u7 Z340 7)⟩,⟨Z1129,Z4988,Z1129,Z1129⟩,⟨(R u104 Z2073 104),(R Z5423 u93 93),(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u121 Z2963 121),Z6018,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u76 Z580 76),(R Z4316 u93 93),(R (R Z7499 u52 52) u116 116),(R u76 Z580 76)⟩,⟨(R Z1363 u28 28),(R (R Z5107 u84 84) u93 93),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2237,(R (R Z5528 u93 93) u117 117),Z2237,Z2237⟩,⟨Z3375,Z6338,Z3375,Z3375⟩⟩,⟨⟨(R u7 Z725 7),Z4450,(R Z7741 u28 28),(R u7 Z725 7)⟩,⟨Z1659,(R (R Z5231 u93 93) u117 117),Z1659,Z1659⟩,⟨(R u126 Z2394 126),Z5611,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3651,Z6720,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3727,Z6782,(R u1 Z17 1)⟩,⟨(R Z781 u12 12),Z4542,(R (R Z7813 u52 52) u116 116),(R Z781 u12 12)⟩,⟨Z1720,Z5275,Z1720,Z1720⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),(R Z5648 u117 117),(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4053,Z6932,(R u7 (R u1 Z207 1) 7)⟩,⟨Z961,(R (R Z4938 u90 90) u93 93),Z961,Z961⟩,⟨(R Z1868 u116 116),(R (R Z5369 u90 90) u117 117),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u126 Z2812 126),Z5790,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4256 u90 90),(R Z7238 u28 28),(R u65 Z424 65)⟩,⟨(R u71 Z1175 71),Z5029,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2123 121),Z5461,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z3059 121),Z6110,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z606,(R Z4371 u93 93),(R (R Z7566 u52 52) u116 116),Z606⟩,⟨Z1427,(R Z5142 u84 84),Z1427,Z1427⟩,⟨Z2271,(R Z5553 u93 93),Z2271,Z2271⟩,⟨Z3445,Z6438,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3776,Z6809,(R u65 Z33 65)⟩,⟨(R u76 Z802 76),Z4602,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1752,(R Z5317 u90 90),Z1752,Z1752⟩,⟨(R u121 Z2535 121),(R Z5676 u117 117),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z290,Z4096,(R Z6982 u28 28),Z290⟩,⟨Z1046,Z4956,Z1046,Z1046⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),(R Z5387 u90 90),(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨(R u127 Z2869 127),Z5820,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u76 Z477 76),(R Z4276 u90 90),Z7301,(R u76 Z477 76)⟩,⟨Z1223,(R Z5062 u84 84),Z1223,Z1223⟩,⟨Z2177,Z5485,Z2177,Z2177⟩,⟨(R u127 Z3255 127),Z6182,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z657,(R Z4390 u93 93),Z7627,Z657⟩,⟨(R u62 (R u30 Z1518 30) 62),(R (R Z5188 u84 84) u117 117),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2289,(R Z5572 u93 93),Z2289,Z2289⟩,⟨Z3515,(R Z6546 u28 28),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3823,(R (R Z6837 u52 52) u116 116),(R u65 Z65 65)⟩,⟨(R u65 Z853 65),Z4700,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1771,(R (R Z5334 u90 90) u93 93),Z1771,Z1771⟩,⟨(R Z2607 u116 116),Z5696,(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4136 u84 84) u93 93),Z7060,(R u71 Z320 71)⟩,⟨Z1105,(R (R Z4975 u93 93) u117 117),Z1105,Z1105⟩,⟨(R u7 Z1990 7),(R Z5406 u90 90),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2946 57),Z5966,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u76 Z526 76),(R (R Z4297 u90 90) u117 117),(R (R Z7421 u52 52) u116 116),(R u76 Z526 76)⟩,⟨(R u121 Z1277 121),(R (R Z5081 u84 84) u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2213,(R Z5515 u93 93),Z2213,Z2213⟩,⟨Z3328,Z6278,Z3328,Z3328⟩⟩,⟨⟨(R Z703 u94 94),(R Z4416 u93 93),(R Z7694 u28 28),(R Z703 u94 94)⟩,⟨Z1606,(R Z5208 u93 93),Z1606,Z1606⟩,⟨(R Z2345 u125 125),Z5595,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3579,Z6658,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3861,(R (R Z6883 u52 52) u116 116),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z913 u84 84),(R Z4921 u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1820,(R Z5352 u90 90),Z1820,Z1820⟩,⟨Z2655,(R Z5748 u117 117),Z2655,Z2655⟩⟩,⟨⟨(R u71 Z363 71),(R Z4191 u90 90),(R Z7133 u28 28),(R u71 Z363 71)⟩,⟨(R u7 Z1139 7),Z4994,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u104 (R Z2077 u103 103) 104),(R (R Z5427 u93 93) u117 117),(R u104 (R Z2077 u103 103) 104),(R u104 (R Z2077 u103 103) 104)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6034,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u76 Z584 76),Z4332,(R Z7512 u28 28),(R u76 Z584 76)⟩,⟨Z1369,(R (R (R Z5111 u84 84) u93 93) u117 117),Z1369,Z1369⟩,⟨Z2241,(R Z5534 u93 93),Z2241,Z2241⟩,⟨Z3384,Z6354,Z3384,Z3384⟩⟩,⟨⟨(R u71 Z740 71),Z4470,(R Z7750 u28 28),(R u71 Z740 71)⟩,⟨(R u1 Z1675 1),Z5237,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2406,Z5618,Z2406,Z2406⟩,⟨Z3661,Z6727,Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3735,Z6790,(R u65 Z21 65)⟩,⟨Z787,Z4556,Z7819,Z787⟩,⟨Z1727,Z5285,Z1727,Z1727⟩,⟨(R u104 Z2485 104),Z5661,(R u104 Z2485 104),(R u104 Z2485 104)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4058 u90 90),Z6939,(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z968 u84 84),(R Z4942 u90 90),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1893,(R Z5374 u90 90),Z1893,Z1893⟩,⟨(R u126 Z2818 126),Z5799,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4260 u90 90) u93 93),(R (R (R Z7255 u28 28) u52 52) u116 116),(R u65 Z431 65)⟩,⟨Z1195,Z5036,Z1195,Z1195⟩,⟨Z2131,(R Z5469 u117 117),Z2131,Z2131⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z6126,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z626,(R Z4375 u93 93),(R (R Z7586 u52 52) u116 116),Z626⟩,⟨(R u30 Z1450 30),(R Z5151 u84 84),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2276,(R Z5557 u93 93),Z2276,Z2276⟩,⟨Z3470,Z6462,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3783,Z6814,(R u1 Z37 1)⟩,⟨Z811,Z4614,Z811,Z811⟩,⟨Z1756,(R Z5321 u90 90),Z1756,Z1756⟩,⟨(R u121 Z2548 121),Z5681,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z294,Z4110,(R (R (R Z6999 u28 28) u52 52) u116 116),Z294⟩,⟨(R (R Z1073 u93 93) u117 117),Z4961,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u104 Z1954 104),(R Z5392 u90 90),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z5844,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z493,(R Z4282 u90 90),(R (R (R Z7360 u28 28) u52 52) u116 116),Z493⟩,⟨(R Z1230 u84 84),(R Z5067 u84 84),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2186,(R Z5495 u117 117),Z2186,Z2186⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),Z6202,(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u30 Z666 30),(R Z4394 u93 93),(R (R Z7632 u52 52) u116 116),(R u30 Z666 30)⟩,⟨Z1554,(R Z5195 u90 90),Z1554,Z1554⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R Z5577 u93 93) u117 117),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3525,(R Z6566 u28 28),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3829,(R Z6845 u28 28),(R u65 Z69 65)⟩,⟨Z864,(R (R Z4905 u84 84) u90 90),Z864,Z864⟩,⟨Z1788,(R (R Z5338 u90 90) u93 93),Z1788,Z1788⟩,⟨(R Z2612 u116 116),(R Z5702 u117 117),(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4150 u84 84),Z7068,(R u71 Z327 71)⟩,⟨Z1115,Z4980,Z1115,Z1115⟩,⟨(R u7 Z1996 7),(R (R Z5412 u90 90) u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2951 121),Z5982,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z545,(R Z4302 u90 90),(R (R Z7459 u52 52) u116 116),Z545⟩,⟨Z1296,(R (R Z5086 u84 84) u90 90),Z1296,Z1296⟩,⟨Z2222,(R Z5519 u93 93),Z2222,Z2222⟩,⟨Z3351,Z6302,Z3351,Z3351⟩⟩,⟨⟨(R u7 Z710 7),Z4424,Z7708,(R u7 Z710 7)⟩,⟨Z1638,(R Z5223 u93 93),Z1638,Z1638⟩,⟨(R u126 Z2380 126),Z5600,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3611,(R (R Z6694 u52 52) u116 116),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3866,Z6894,(R Z162 u12 12)⟩,⟨Z917,Z4925,Z917,Z917⟩,⟨(R (R Z1839 u40 40) u52 52),(R Z5356 u90 90),(R (R Z1839 u40 40) u52 52),(R (R Z1839 u40 40) u52 52)⟩,⟨(R Z2660 u116 116),Z5755,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R Z4200 u93 93),(R (R Z7150 u52 52) u116 116),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u7 Z1146 7),Z5000,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u104 (R Z2081 u103 103) 104),Z5440,(R u104 (R Z2081 u103 103) 104),(R u104 (R Z2081 u103 103) 104)⟩,⟨(R u57 Z3022 57),Z6050,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u76 Z588 76),Z4342,(R (R Z7520 u52 52) u116 116),(R u76 Z588 76)⟩,⟨Z1375,(R Z5116 u84 84),Z1375,Z1375⟩,⟨Z2245,(R (R Z5538 u93 93) u117 117),Z2245,Z2245⟩,⟨Z3390,Z6370,Z3390,Z3390⟩⟩,⟨⟨(R u71 Z748 71),Z4476,(R (R (R Z7757 u28 28) u52 52) u116 116),(R u71 Z748 71)⟩,⟨(R u65 Z1695 65),(R Z5243 u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2428,Z5623,Z2428,Z2428⟩,⟨Z3672,Z6733,Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3756,(R Z6796 u28 28),(R u65 Z25 65)⟩,⟨Z794,Z4566,(R (R Z7838 u52 52) u116 116),Z794⟩,⟨Z1735,Z5296,Z1735,Z1735⟩,⟨(R u104 Z2495 104),Z5666,(R u104 Z2495 104),(R u104 Z2495 104)⟩⟩,⟨⟨Z268,(R Z4066 u93 93),(R (R Z6957 u52 52) u116 116),Z268⟩,⟨Z976,(R Z4946 u90 90),Z976,Z976⟩,⟨(R (R Z1920 u103 103) u117 117),(R (R Z5378 u90 90) u117 117),(R (R Z1920 u103 103) u117 117),(R (R Z1920 u103 103) u117 117)⟩,⟨Z2828,Z5804,Z2828,Z2828⟩⟩,⟨⟨Z450,(R Z4264 u90 90),(R (R Z7276 u52 52) u116 116),Z450⟩,⟨Z1203,Z5045,Z1203,Z1203⟩,⟨Z2151,Z5474,Z2151,Z2151⟩,⟨(R (R Z3119 u116 116) u128 128),Z6142,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨Z647,(R Z4382 u93 93),(R (R (R Z7595 u28 28) u52 52) u116 116),Z647⟩,⟨(R Z1473 u61 61),(R Z5159 u84 84),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u76 Z2281 76),(R (R Z5562 u93 93) u117 117),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3498,Z6502,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3789,Z6818,(R u1 Z41 1)⟩,⟨(R u1 Z825 1),Z4644,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1760,(R Z5325 u90 90),Z1760,Z1760⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z5687,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩⟩,⟨⟨Z298,(R Z4122 u84 84),(R (R Z7020 u52 52) u116 116),Z298⟩,⟨Z1077,(R Z4966 u93 93),Z1077,Z1077⟩,⟨(R u104 Z1961 104),(R Z5397 u90 90),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨Z2908,Z5850,Z2908,Z2908⟩⟩,⟨⟨(R Z515 u12 12),(R Z4287 u90 90),(R (R Z7393 u52 52) u116 116),(R Z515 u12 12)⟩,⟨(R Z1234 u84 84),(R (R Z5073 u84 84) u90 90),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2194,(R Z5504 u117 117),Z2194,Z2194⟩,⟨Z3317,(R (R Z6226 u52 52) u116 116),Z3317,Z3317⟩⟩,⟨⟨Z683,(R Z4400 u93 93),(R Z7648 u28 28),Z683⟩,⟨Z1584,(R Z5199 u90 90),Z1584,Z1584⟩,⟨Z2322,Z5587,Z2322,Z2322⟩,⟨Z3547,Z6602,Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z88,Z3835,Z6857,Z88⟩,⟨Z879,(R Z4909 u84 84),Z879,Z879⟩,⟨Z1799,(R Z5343 u90 90),Z1799,Z1799⟩,⟨Z2632,Z5710,Z2632,Z2632⟩⟩,⟨⟨(R u7 Z335 7),(R Z4166 u84 84),Z7075,(R u7 Z335 7)⟩,⟨(R Z1124 u94 94),Z4984,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u104 Z2069 104),(R Z5419 u93 93),(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨(R u121 Z2956 121),Z5998,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u76 Z576 76),(R Z4307 u90 90),(R (R Z7488 u52 52) u116 116),(R u76 Z576 76)⟩,⟨Z1353,(R (R Z5103 u84 84) u93 93),Z1353,Z1353⟩,⟨Z2226,(R Z5524 u93 93),Z2226,Z2226⟩,⟨Z3357,Z6318,Z3357,Z3357⟩⟩,⟨⟨(R u7 Z719 7),Z4434,Z7720,(R u7 Z719 7)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5227 u93 93),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u126 Z2388 126),Z5606,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3642,Z6713,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3899,(R (R Z6915 u52 52) u116 116),(R u76 Z178 76)⟩,⟨Z926,Z4929,Z926,Z926⟩,⟨Z1846,(R Z5360 u90 90),Z1846,Z1846⟩,⟨(R Z2664 u116 116),Z5766,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨Z387,Z4230,(R (R Z7170 u52 52) u116 116),Z387⟩,⟨(R u71 Z1161 71),Z5014,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2093 57),Z5446,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u127 (R u121 Z3045 121) 127),Z6070,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R u76 Z592 76),Z4350,(R Z7527 u28 28),(R u76 Z592 76)⟩,⟨Z1384,(R Z5122 u84 84),Z1384,Z1384⟩,⟨Z2253,(R Z5543 u93 93),Z2253,Z2253⟩,⟨Z3417,(R (R Z6394 u52 52) u116 116),Z3417,Z3417⟩⟩,⟨⟨Z758,Z4490,Z7769,Z758⟩,⟨(R u65 Z1703 65),Z5250,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u127 Z2437 127),Z5629,(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3708,(R (R Z6746 u52 52) u116 116),Z3708,Z3708⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3719,(R (R Z6777 u52 52) u116 116),(R u1 Z13 1)⟩,⟨Z778,Z4530,(R (R Z7801 u52 52) u116 116),Z778⟩,⟨Z1715,Z5268,Z1715,Z1715⟩,⟨(R Z2449 u103 103),Z5636,(R Z2449 u103 103),(R Z2449 u103 103)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3967,Z6925,(R u7 (R u1 Z195 1) 7)⟩,⟨Z943,Z4934,Z943,Z943⟩,⟨(R u104 Z1857 104),(R Z5366 u90 90),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z5784 u117 117),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z418 65),Z4248,Z7223,(R u65 Z418 65)⟩,⟨(R u71 Z1171 71),Z5022,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2117 121),Z5452,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u127 (R u121 Z3056 121) 127),Z6098,(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨(R u76 Z597 76),Z4364,(R (R Z7550 u52 52) u116 116),(R u76 Z597 76)⟩,⟨Z1392,(R Z5132 u84 84),Z1392,Z1392⟩,⟨(R Z2268 u12 12),(R Z5549 u93 93),(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z3428,Z6422,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3762,Z6805,(R u65 Z30 65)⟩,⟨Z799,Z4594,Z799,Z799⟩,⟨Z1746,(R Z5314 u90 90),Z1746,Z1746⟩,⟨(R u57 Z2512 57),Z5673,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨Z287,Z4082,Z6976,Z287⟩,⟨Z1023,(R Z4952 u93 93),Z1023,Z1023⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),(R Z5384 u90 90),(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨(R u127 Z2856 127),Z5814,(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨(R Z464 u12 12),(R Z4272 u90 90),Z7295,(R Z464 u12 12)⟩,⟨Z1212,(R (R Z5057 u84 84) u90 90),Z1212,Z1212⟩,⟨Z2164,Z5481,Z2164,Z2164⟩,⟨(R u126 Z3207 126),Z6170,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z653,(R Z4387 u93 93),Z7615,Z653⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z5176 u84 84),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R u76 Z2286 76),(R (R Z5568 u93 93) u117 117),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3506,(R Z6534 u28 28),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3808,Z6832,(R u65 Z62 65)⟩,⟨(R u65 Z847 65),Z4686,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1767,(R (R Z5331 u90 90) u93 93),Z1767,Z1767⟩,⟨Z2593,Z5693,Z2593,Z2593⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4127 u84 84) u90 90),Z7055,(R u7 Z317 7)⟩,⟨(R u30 Z1093 30),(R Z4972 u93 93),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨Z1968,(R Z5403 u90 90),Z1968,Z1968⟩,⟨(R u57 Z2940 57),Z5954,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u76 Z522 76),(R Z4294 u90 90),Z7416,(R u76 Z522 76)⟩,⟨(R u57 Z1250 57),(R (R Z5078 u84 84) u90 90),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2207,(R Z5512 u93 93),Z2207,Z2207⟩,⟨Z3324,Z6250,Z3324,Z3324⟩⟩,⟨⟨(R Z699 u94 94),(R Z4412 u93 93),(R Z7689 u28 28),(R Z699 u94 94)⟩,⟨(R u127 Z1597 127),(R (R Z5204 u90 90) u117 117),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨Z2339,Z5592,Z2339,Z2339⟩,⟨Z3570,Z6638,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3858,Z6878,(R u71 (R u65 Z115 65) 71)⟩,⟨Z909,(R Z4915 u84 84),Z909,Z909⟩,⟨(R Z1816 u103 103),(R (R Z5348 u90 90) u117 117),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨Z2639,Z5723,Z2639,Z2639⟩⟩,⟨⟨(R u7 Z342 7),(R Z4182 u84 84),(R (R Z7105 u52 52) u116 116),(R u7 Z342 7)⟩,⟨(R u7 Z1132 7),Z4989,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u104 Z2074 104),(R Z5424 u93 93),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R (R u121 Z2964 121) u125 125),(R (R Z6022 u52 52) u116 116),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u76 Z581 76),Z4322,(R Z7502 u28 28),(R u76 Z581 76)⟩,⟨(R Z1364 u28 28),(R (R Z5108 u84 84) u93 93),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2238,(R Z5529 u93 93),Z2238,Z2238⟩,⟨Z3376,(R (R Z6342 u52 52) u116 116),Z3376,Z3376⟩⟩,⟨⟨(R u71 Z733 71),Z4458,(R Z7744 u28 28),(R u71 Z733 71)⟩,⟨(R u1 Z1663 1),(R Z5232 u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2396,Z5614,Z2396,Z2396⟩,⟨Z3653,Z6723,Z3653,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3729,Z6785,(R u1 Z18 1)⟩,⟨(R Z783 u12 12),Z4548,Z7814,(R Z783 u12 12)⟩,⟨Z1723,Z5278,Z1723,Z1723⟩,⟨(R (R Z2477 u46 46) u64 64),Z5650,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4055,Z6933,(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z964 u84 84),(R Z4939 u90 90),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1871,(R Z5370 u90 90),Z1871,Z1871⟩,⟨(R u126 Z2813 126),Z5791,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4257 u90 90) u93 93),Z7241,(R u65 Z427 65)⟩,⟨Z1177,Z5030,Z1177,Z1177⟩,⟨(R u121 Z2125 121),Z5464,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z3060 121),Z6114,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z609,(R Z4372 u93 93),(R Z7578 u28 28),Z609⟩,⟨(R u76 Z1430 76),(R Z5146 u84 84),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u76 Z2272 76),(R Z5554 u93 93),(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3446,(R (R Z6442 u52 52) u116 116),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3778,Z6810,(R u65 Z34 65)⟩,⟨(R u76 Z803 76),Z4604,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1753,(R Z5318 u90 90),Z1753,Z1753⟩,⟨(R u121 Z2541 121),Z5677,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z291,Z4098,Z6984,Z291⟩,⟨Z1050,Z4957,Z1050,Z1050⟩,⟨(R u104 Z1951 104),(R Z5388 u90 90),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R (R Z2874 u103 103) u117 117),Z5823,(R (R Z2874 u103 103) u117 117),(R (R Z2874 u103 103) u117 117)⟩⟩,⟨⟨(R u76 Z479 76),(R Z4278 u90 90),Z7303,(R u76 Z479 76)⟩,⟨Z1224,(R Z5063 u84 84),Z1224,Z1224⟩,⟨Z2180,Z5486,Z2180,Z2180⟩,⟨(R u127 Z3256 127),Z6190,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u30 Z658 30),(R Z4391 u93 93),(R (R Z7628 u52 52) u116 116),(R u30 Z658 30)⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z5190 u84 84),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨Z2295,(R (R Z5573 u93 93) u117 117),Z2295,Z2295⟩,⟨Z3519,(R Z6554 u28 28),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3824,(R Z6840 u28 28),(R u65 Z66 65)⟩,⟨(R u65 Z854 65),Z4702,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1773,(R (R Z5335 u90 90) u93 93),Z1773,Z1773⟩,⟨(R Z2608 u116 116),(R Z5698 u117 117),(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4140 u84 84),Z7061,(R u71 Z321 71)⟩,⟨Z1108,(R Z4976 u93 93),Z1108,Z1108⟩,⟨(R u7 Z1992 7),(R (R Z5408 u90 90) u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2947 57),Z5970,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u76 Z529 76),(R (R Z4298 u90 90) u117 117),(R Z7434 u28 28),(R u76 Z529 76)⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R Z5083 u84 84) u90 90),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2216,(R Z5516 u93 93),Z2216,Z2216⟩,⟨Z3335,(R (R Z6286 u52 52) u116 116),Z3335,Z3335⟩⟩,⟨⟨(R Z704 u94 94),Z4421,(R (R (R Z7695 u28 28) u52 52) u116 116),(R Z704 u94 94)⟩,⟨Z1614,Z5213,Z1614,Z1614⟩,⟨(R Z2346 u125 125),Z5596,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3591,Z6662,Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z141,Z3862,Z6887,Z141⟩,⟨(R (R Z914 u84 84) u90 90),Z4922,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1822,(R Z5353 u90 90),Z1822,Z1822⟩,⟨Z2657,Z5750,Z2657,Z2657⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z4192 u90 90),(R (R (R Z7135 u28 28) u52 52) u116 116),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u7 Z1141 7),Z4995,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u104 (R Z2078 u103 103) 104),(R Z5428 u93 93),(R u104 (R Z2078 u103 103) 104),(R u104 (R Z2078 u103 103) 104)⟩,⟨Z3018,Z6038,Z3018,Z3018⟩⟩,⟨⟨(R u76 Z585 76),Z4334,Z7514,(R u76 Z585 76)⟩,⟨Z1370,(R (R Z5112 u84 84) u93 93),Z1370,Z1370⟩,⟨Z2242,(R Z5535 u93 93),Z2242,Z2242⟩,⟨Z3385,Z6358,Z3385,Z3385⟩⟩,⟨⟨(R u71 Z742 71),Z4473,(R Z7751 u28 28),(R u71 Z742 71)⟩,⟨(R u65 Z1689 65),Z5238,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2408,Z5619,Z2408,Z2408⟩,⟨Z3663,Z6728,Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3737,(R (R Z6791 u52 52) u116 116),(R u65 Z22 65)⟩,⟨Z788,Z4558,(R (R Z7821 u52 52) u116 116),Z788⟩,⟨Z1729,Z5286,Z1729,Z1729⟩,⟨Z2487,Z5663,Z2487,Z2487⟩⟩,⟨⟨Z247,(R Z4059 u90 90),Z6940,Z247⟩,⟨Z969,(R Z4943 u90 90),Z969,Z969⟩,⟨Z1894,(R Z5375 u90 90),Z1894,Z1894⟩,⟨(R Z2821 u117 117),Z5800,(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨Z436,(R Z4261 u90 90),Z7265,Z436⟩,⟨Z1197,Z5037,Z1197,Z1197⟩,⟨Z2136,Z5470,Z2136,Z2136⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6130 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z629,(R Z4376 u93 93),(R Z7590 u28 28),Z629⟩,⟨(R u30 Z1453 30),(R Z5154 u84 84),(R u30 Z1453 30),(R u30 Z1453 30)⟩,⟨(R u76 Z2277 76),(R Z5559 u93 93),(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨Z3471,Z6478,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3784,Z6815,(R u1 Z38 1)⟩,⟨(R u1 Z814 1),Z4616,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1757,(R Z5322 u90 90),Z1757,Z1757⟩,⟨(R Z2556 u117 117),Z5682,(R Z2556 u117 117),(R Z2556 u117 117)⟩⟩,⟨⟨Z295,Z4112,Z7009,Z295⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z4962 u117 117),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z1955,(R (R Z5393 u90 90) u117 117),Z1955,Z1955⟩,⟨(R (R (R Z2901 u40 40) u52 52) u54 54),Z5845,(R (R (R Z2901 u40 40) u52 52) u54 54),(R (R (R Z2901 u40 40) u52 52) u54 54)⟩⟩,⟨⟨Z509,(R Z4283 u90 90),Z7370,Z509⟩,⟨(R Z1231 u84 84),(R Z5068 u84 84),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2187,Z5497,Z2187,Z2187⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),Z6206,(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u30 Z669 30),(R Z4395 u93 93),Z7639,(R u30 Z669 30)⟩,⟨Z1558,(R Z5196 u90 90),Z1558,Z1558⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5579 u93 93),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3534,Z6570,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3830,(R (R (R Z6846 u28 28) u52 52) u116 116),(R u65 Z70 65)⟩,⟨Z868,(R Z4906 u84 84),Z868,Z868⟩,⟨Z1789,(R Z5340 u90 90),Z1789,Z1789⟩,⟨Z2613,(R Z5703 u117 117),Z2613,Z2613⟩⟩,⟨⟨(R u71 Z328 71),(R Z4154 u84 84),Z7069,(R u71 Z328 71)⟩,⟨Z1118,Z4981,Z1118,Z1118⟩,⟨(R u7 Z1997 7),(R (R Z5413 u90 90) u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2952 121),Z5986,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u76 Z573 76),(R Z4303 u90 90),(R (R Z7466 u52 52) u116 116),(R u76 Z573 76)⟩,⟨(R u30 Z1305 30),(R Z5089 u84 84),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2223,(R Z5521 u93 93),Z2223,Z2223⟩,⟨Z3352,Z6306,Z3352,Z3352⟩⟩,⟨⟨(R u7 Z713 7),Z4425,(R (R Z7710 u52 52) u116 116),(R u7 Z713 7)⟩,⟨Z1640,(R Z5224 u93 93),Z1640,Z1640⟩,⟨(R u126 Z2382 126),Z5601,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3613,Z6698,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3868,Z6895,(R Z163 u12 12)⟩,⟨Z918,Z4926,Z918,Z918⟩,⟨(R (R Z1843 u40 40) u52 52),(R Z5357 u90 90),(R (R Z1843 u40 40) u52 52),(R (R Z1843 u40 40) u52 52)⟩,⟨(R Z2661 u116 116),(R Z5757 u117 117),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u71 Z368 71),Z4208,Z7154,(R u71 Z368 71)⟩,⟨(R u7 Z1148 7),Z5007,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2083,Z5441,Z2083,Z2083⟩,⟨(R u57 Z3032 57),Z6054,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u76 Z589 76),Z4344,(R Z7523 u28 28),(R u76 Z589 76)⟩,⟨Z1376,(R Z5117 u84 84),Z1376,Z1376⟩,⟨Z2247,(R Z5539 u93 93),Z2247,Z2247⟩,⟨Z3412,Z6374,Z3412,Z3412⟩⟩,⟨⟨(R u71 Z749 71),Z4478,(R (R (R Z7764 u28 28) u52 52) u116 116),(R u71 Z749 71)⟩,⟨(R u65 Z1698 65),Z5245,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u127 Z2430 127),Z5625,(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3675,Z6740,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3757,Z6799,(R u65 Z26 65)⟩,⟨(R u76 Z795 76),Z4570,(R (R Z7842 u52 52) u116 116),(R u76 Z795 76)⟩,⟨Z1736,Z5301,Z1736,Z1736⟩,⟨(R u104 Z2498 104),Z5667,(R u104 Z2498 104),(R u104 Z2498 104)⟩⟩,⟨⟨Z269,(R Z4067 u93 93),Z6963,Z269⟩,⟨Z982,(R Z4947 u90 90),Z982,Z982⟩,⟨(R (R Z1921 u103 103) u117 117),(R Z5379 u90 90),(R (R Z1921 u103 103) u117 117),(R (R Z1921 u103 103) u117 117)⟩,⟨Z2829,Z5805,Z2829,Z2829⟩⟩,⟨⟨Z459,(R Z4266 u90 90),(R (R Z7288 u52 52) u116 116),Z459⟩,⟨Z1205,(R Z5047 u117 117),Z1205,Z1205⟩,⟨(R (R Z2157 u46 46) u58 58),Z5475,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R Z3120 u128 128),Z6154,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R Z649 u93 93),(R Z4383 u93 93),Z7608,(R Z649 u93 93)⟩,⟨(R u62 (R u30 Z1504 30) 62),(R Z5163 u84 84),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨Z2282,(R Z5563 u93 93),Z2282,Z2282⟩,⟨Z3500,Z6506,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3801,Z6822,(R u1 Z42 1)⟩,⟨(R u1 Z827 1),Z4654,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1761,(R (R Z5327 u90 90) u93 93),Z1761,Z1761⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z5688,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4123 u84 84),(R (R Z7032 u52 52) u116 116),(R u7 Z304 7)⟩,⟨Z1079,(R Z4967 u93 93),Z1079,Z1079⟩,⟨(R u104 Z1962 104),(R Z5398 u90 90),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u104 Z2914 104),Z5855,(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨(R Z517 u12 12),(R Z4288 u90 90),Z7398,(R Z517 u12 12)⟩,⟨Z1235,(R (R (R Z5074 u84 84) u90 90) u93 93),Z1235,Z1235⟩,⟨Z2196,Z5506,Z2196,Z2196⟩,⟨Z3318,Z6230,Z3318,Z3318⟩⟩,⟨⟨Z687,(R Z4402 u93 93),(R (R (R Z7650 u28 28) u52 52) u116 116),Z687⟩,⟨Z1585,(R Z5200 u90 90),Z1585,Z1585⟩,⟨Z2325,Z5588,Z2325,Z2325⟩,⟨Z3550,Z6614,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3837,Z6860,(R u7 (R u1 Z89 1) 7)⟩,⟨Z880,(R Z4910 u84 84),Z880,Z880⟩,⟨Z1805,(R Z5344 u90 90),Z1805,Z1805⟩,⟨(R Z2634 u52 52),Z5715,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4170 u84 84),Z7076,(R u7 Z336 7)⟩,⟨(R Z1126 u94 94),Z4985,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u104 Z2070 104),(R Z5420 u93 93),(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R u121 Z2957 121),Z6002,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u76 Z577 76),(R Z4308 u90 90),(R Z7491 u28 28),(R u76 Z577 76)⟩,⟨Z1355,(R (R Z5104 u84 84) u93 93),Z1355,Z1355⟩,⟨Z2230,(R Z5525 u93 93),Z2230,Z2230⟩,⟨Z3359,Z6322,Z3359,Z3359⟩⟩,⟨⟨(R u7 Z720 7),Z4438,(R (R Z7728 u52 52) u116 116),(R u7 Z720 7)⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z5228 u93 93),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R u126 Z2390 126),Z5608,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3645,Z6715,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z3911 u90 90),Z6918,(R u76 Z182 76)⟩,⟨Z928,Z4930,Z928,Z928⟩,⟨Z1848,(R Z5361 u90 90),Z1848,Z1848⟩,⟨Z2731,Z5768,Z2731,Z2731⟩⟩,⟨⟨(R u1 Z389 1),Z4231,(R (R Z7172 u52 52) u116 116),(R u1 Z389 1)⟩,⟨(R u71 Z1163 71),Z5015,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2095 57),Z5447,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3046 121),Z6074,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u76 Z593 76),(R Z4356 u117 117),(R (R (R Z7529 u28 28) u52 52) u116 116),(R u76 Z593 76)⟩,⟨Z1388,(R (R Z5123 u84 84) u117 117),Z1388,Z1388⟩,⟨Z2254,(R Z5544 u93 93),Z2254,Z2254⟩,⟨Z3422,Z6398,Z3422,Z3422⟩⟩,⟨⟨Z762,Z4494,Z7772,Z762⟩,⟨(R u65 Z1704 65),Z5252,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u127 Z2439 127),Z5630,(R u127 Z2439 127),(R u127 Z2439 127)⟩,⟨Z3710,Z6757,Z3710,Z3710⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36769 ok36769)
