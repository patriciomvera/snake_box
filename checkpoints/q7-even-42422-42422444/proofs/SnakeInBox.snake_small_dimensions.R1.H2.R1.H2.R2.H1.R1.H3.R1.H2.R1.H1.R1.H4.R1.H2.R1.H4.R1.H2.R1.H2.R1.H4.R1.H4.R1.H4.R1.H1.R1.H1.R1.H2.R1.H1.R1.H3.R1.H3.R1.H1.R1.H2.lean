import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s36823 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3162443) (lf 7231871355800711905300) (lf 90117)) (node (lf 58827831877675) (lf 1116978477548388380) (lf 58827831877675) (lf 58827831877675)) (node (lf 120410282221763) (lf 8486511180285328752694) (lf 120410282221763) (lf 120410282221763)) (node (lf 132506789404873) (lf 136354877866086) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1138699) (lf 3539321) (lf 122058139484196) (lf 1138699)) (node (lf 91882494649641645491191824) (lf 918828887084204072) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 102762974708232082422267924) (lf 1080992560946430010) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1080995317913796782) (lf 1130512368188047382) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 14295408787) (lf 12214919222) (lf 7305793463174249873470) (lf 14295408787)) (node (lf 4362575901) (lf 16643981352) (lf 4362575901) (lf 4362575901)) (node (lf 52233044189259) (lf 112163608428616) (lf 52233044189259) (lf 52233044189259)) (node (lf 1153058410315186392) (lf 138001998348358) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 10537312397) (lf 1035951068658057312) (lf 10537312397) (lf 10537312397)) (node (lf 125908377182403) (lf 8634103141776224976940) (lf 125908377182403) (lf 125908377182403)) (node (lf 15101321433) (lf 8486466160781729382484) (lf 15101321433) (lf 15101321433)) (node (lf 3227925) (lf 7969786148149640167432) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1597573) (lf 3277145) (lf 7969885233938512265236) (lf 1597573)) (node (lf 59926672416811) (lf 7896107269240841109532) (lf 59926672416811) (lf 59926672416811)) (node (lf 13758980293) (lf 1035933474257109050) (lf 13758980293) (lf 13758980293)) (node (lf 61030076801099) (lf 1130494775062216712) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 81000834017453136398098442) (lf 954848891969896476) (lf 999900283486847014) (lf 81000834017453136398098442)) (node (lf 12282388627) (lf 119852807700520) (lf 12282388627) (lf 12282388627)) (node (lf 48934106488855) (lf 8265060184905422045248) (lf 48934106488855) (lf 48934106488855)) (node (lf 132507057856689) (lf 1130525562596212762) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 14429642899) (lf 963875882702389312) (lf 8191327255104513048646) (lf 14429642899)) (node (lf 864796144030826654) (lf 1026915279751823404) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 9224371956933029675162) (lf 8412724213885960978504) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 761917) (lf 138004280148036) (lf 761917) (lf 761917))) (node (node (lf 12819095707) (lf 16107266160) (lf 12819095707) (lf 12819095707)) (node (lf 8412670172896167501956) (lf 1008906378532044854) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 15504023779) (lf 125358553464916) (lf 15504023779) (lf 15504023779)) (node (lf 3162407) (lf 8191246156226359771144) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4630585349) (lf 3375461) (lf 972878684648833046) (lf 4630585349)) (node (lf 129753983303820) (lf 7896161312436369653788) (lf 129753983303820) (lf 129753983303820)) (node (lf 7449731143) (lf 1026932871938015290) (lf 7449731143) (lf 7449731143)) (node (lf 7315742821) (lf 1130488178260787212) (lf 7315742821) (lf 7315742821))) (node (node (lf 647215) (lf 126450682626059) (lf 7969885246033140170794) (lf 647215)) (node (lf 11437512784544503578646) (lf 13422362664) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 9076798001593970114710) (lf 8265105220901695832128) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023651) (lf 101166210834470) (lf 2023651) (lf 2023651))) (node (node (lf 1515657) (lf 1026932874555457612) (lf 1515657) (lf 1515657)) (node (lf 1153027620231119024) (lf 9150449846254446313516) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 14832853205) (lf 8634031101774372962380) (lf 14832853205) (lf 14832853205)) (node (lf 3187075) (lf 828739306377019400) (lf 3187075) (lf 3187075))) (node (node (lf 2885984291) (lf 7527046286976412385308) (lf 2885984291) (lf 2885984291)) (node (lf 1035945575462789254) (lf 8265042165009354391606) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 128108474425541) (lf 9150611998930776129622) (lf 128108474425541) (lf 128108474425541)) (node (lf 3309873) (lf 7453151215494289850380) (lf 3309873) (lf 3309873)))) (node (node (node (lf 188423) (lf 3408241) (lf 999900282681540634) (lf 188423)) (node (lf 16040468655) (lf 8412697168098940895260) (lf 16040468655) (lf 16040468655)) (node (lf 102157552558725185994768402) (lf 1026938369496236090) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 15906676941) (lf 1130534357749841932) (lf 15906676941) (lf 15906676941))) (node (node (lf 5570256915) (lf 1080958477897957420) (lf 1071961177267748926) (lf 5570256915)) (node (lf 136902151184567) (lf 14362001448) (lf 136902151184567) (lf 136902151184567)) (node (lf 14564384981) (lf 8855464081656258527296) (lf 14564384981) (lf 14564384981)) (node (lf 8121147447) (lf 1130522265135022122) (lf 8121147447) (lf 8121147447))) (node (node (lf 120407194820755) (lf 981902375571374166) (lf 120407194820755) (lf 120407194820755)) (node (lf 8338874188302428700867) (lf 8043735273822407524396) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 12913148743045081579550) (lf 8855446073854818779212) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3227913) (lf 7231799291609604079624) (lf 3227913) (lf 3227913))) (node (node (lf 88858040197222780681601030) (lf 8043600157037493141532) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 128106595147913) (lf 8486457137089800208438) (lf 128106595147913) (lf 128106595147913)) (node (lf 135805726957799) (lf 9150612004428334268512) (lf 135805726957799) (lf 135805726957799)) (node (lf 3473729) (lf 7453250294686092181516) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 286727) (lf 3342667) (lf 828759098391920660) (lf 286727)) (node (lf 90068884532267569981440010) (lf 7822284264148849655836) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 981896882577490058) (lf 8855464076158700388406) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 136904835899593) (lf 136355548954736) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 614411) (lf 3391869) (lf 972885277557686308) (lf 614411)) (node (lf 132504104607917) (lf 1035922479140667432) (lf 132504104607917) (lf 132504104607917)) (node (lf 121510599237829) (lf 16643981370) (lf 121510599237829) (lf 121510599237829)) (node (lf 1974385) (lf 1130534358420930582) (lf 1974385) (lf 1974385))) (node (node (lf 14295408773) (lf 116557292929082) (lf 1044943977952362558) (lf 14295408773)) (node (lf 35738356244527) (lf 7822239236948668891180) (lf 35738356244527) (lf 35738356244527)) (node (lf 52232909905995) (lf 8412670170690432434248) (lf 52232909905995) (lf 52232909905995)) (node (lf 1153058409375531192) (lf 16846225592) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 1302559) (lf 15033524320) (lf 1302559) (lf 1302559)) (node (lf 125908377215173) (lf 126455380754476) (lf 125908377215173) (lf 125908377215173)) (node (lf 17248821471) (lf 8265123246295321624660) (lf 17248821471) (lf 17248821471)) (node (lf 3211543) (lf 891813890416492552) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1597575) (lf 3490139) (lf 8191327227616722354196) (lf 1597575)) (node (lf 26941055082509) (lf 8855337961075482624028) (lf 26941055082509) (lf 26941055082509)) (node (lf 112713566560397) (lf 12885426234) (lf 112713566560397) (lf 112713566560397)) (node (lf 109412288176133265261609034) (lf 1130507969201946632) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 112711552835717) (lf 1035913685262712860) (lf 7305793449980110340134) (lf 112711552835717)) (node (lf 12349489300) (lf 918839882200645672) (lf 12349489300) (lf 12349489300)) (node (lf 103367511405016791359471638) (lf 8855355995265201438784) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 16175145137) (lf 138000118136868) (lf 16175145137) (lf 16175145137))) (node (node (lf 7896026205551422750854) (lf 12886007872) (lf 1044957173836922968) (lf 7896026205551422750854)) (node (lf 1441187619047702576) (lf 1116987273641410604) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1810525) (lf 9150611991234194735176) (lf 1810525) (lf 1810525)) (node (lf 2056413) (lf 138004280164422) (lf 2056413) (lf 2056413))) (node (node (lf 14966841503) (lf 819740897712603164) (lf 14966841503) (lf 14966841503)) (node (lf 98530627489893313900199942) (lf 7379562420672666271798) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15772475619) (lf 128657088397396) (lf 15772475619) (lf 15772475619)) (node (lf 3309863) (lf 1044953869933281288) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2483200005) (lf 3506533) (lf 7969849206241004863510) (lf 2483200005)) (node (lf 3288719399) (lf 8486457122796149047324) (lf 3288719399) (lf 3288719399)) (node (lf 16175079629) (lf 13690830906) (lf 16175079629) (lf 16175079629)) (node (lf 7584194637) (lf 1130494775330652172) (lf 7584194637) (lf 7584194637))) (node (node (lf 1302663) (lf 1105960) (lf 972878686393663536) (lf 1302663)) (node (lf 101717107859607) (lf 1080976068271767592) (lf 101717107859607) (lf 101717107859607)) (node (lf 66526426882133) (lf 117660629778496) (lf 66526426882133) (lf 66526426882133)) (node (lf 2056403) (lf 1130512369261789222) (lf 2056403) (lf 2056403))) (node (node (lf 972878684649324680) (lf 13691347020) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 5570601027) (lf 8412616112101741101100) (lf 5570601027) (lf 5570601027)) (node (lf 15101305037) (lf 8043744298613848326220) (lf 15101305037) (lf 15101305037)) (node (lf 3260675) (lf 6124985639985762959368) (lf 3260675) (lf 3260675))) (node (node (lf 11476983971) (lf 8412490002516081475612) (lf 11476983971) (lf 11476983971)) (node (lf 40136939708425) (lf 109963377180726) (lf 40136939708425) (lf 40136939708425)) (node (lf 129757741859012) (lf 136353804124246) (lf 129757741859012) (lf 129757741859012)) (node (lf 3391803) (lf 8781316788803793485836) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1237127) (lf 3539313) (lf 891803990382395428) (lf 1237127)) (node (lf 12819226791) (lf 8486511165991677591580) (lf 12819226791) (lf 12819226791)) (node (lf 14295916691) (lf 1008926169741606970) (lf 14295916691) (lf 14295916691)) (node (lf 62129856929895) (lf 1130500273425743892) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 14161207443) (lf 100064886734902) (lf 127556503666756) (lf 14161207443)) (node (lf 2039993) (lf 14630469672) (lf 2039993) (lf 2039993)) (node (lf 14564384969) (lf 8855491103254022799424) (lf 14564384969) (lf 14564384969)) (node (lf 16712130791) (lf 138001058758704) (lf 16712130791) (lf 16712130791))) (node (node (lf 981870491076804746) (lf 1035945568885194763) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 55530505183301) (lf 8855392013067104190508) (lf 55530505183301) (lf 55530505183301)) (node (lf 123160269373654) (lf 8855464088253328293964) (lf 123160269373654) (lf 123160269373654)) (node (lf 3178765) (lf 8191029983444245594120) (lf 3178765) (lf 3178765))) (node (node (lf 127005875298467) (lf 100066027552796) (lf 127005875298467) (lf 127005875298467)) (node (lf 128106595131529) (lf 8043744286519220420662) (lf 128106595131529) (lf 128106595131529)) (node (lf 128108608413863) (lf 9150639026026098540640) (lf 128108608413863) (lf 128108608413863)) (node (lf 3178821) (lf 7969786150348663422988) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 286739) (lf 3490125) (lf 891813891221798932) (lf 286739)) (node (lf 8633859947400709554314) (lf 8412580074508629049372) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1053962173196812426) (lf 131953610063926) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1117020816129425608) (lf 138001460928574) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1663115) (lf 3506557) (lf 828759099599880230) (lf 1663115)) (node (lf 131954281685164) (lf 11543085096) (lf 131954281685164) (lf 131954281685164)) (node (lf 990910679573217476) (lf 8265042170506912530496) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 202317723697200) (lf 1130496975293464602) (lf 202317723697200) (lf 202317723697200))) (node (node (lf 14295474325) (lf 128652189450298) (lf 8191246189211708604484) (lf 14295474325)) (node (lf 96111964126363120197550110) (lf 100067101294636) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 104576584825608357357961290) (lf 8412679177889687191624) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1007675) (lf 1130514569895690302) (lf 1007675) (lf 1007675))) (node (node (lf 4228112407) (lf 1053968765970890854) (lf 4228112407) (lf 4228112407)) (node (lf 117111747289221) (lf 9150666019036560490540) (lf 117111747289221) (lf 117111747289221)) (node (lf 17248821465) (lf 8486511196778003169364) (lf 17248821465) (lf 17248821465)) (node (lf 3326231) (lf 127555697967112) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1335443) (lf 3318163) (lf 891795194289356822) (lf 1335443)) (node (lf 90673421238059478307651596) (lf 7896125283639350624284) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14832738445) (lf 1008916274136809530) (lf 14832738445) (lf 14832738445)) (node (lf 129207851638955) (lf 1130522262853320712) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 918828891447050372) (lf 100064886702120) (lf 1044953871946547238) (lf 918828891447050372)) (node (lf 34638307680295) (lf 1008911876090232872) (lf 34638307680295) (lf 34638307680295)) (node (lf 118211661586583) (lf 8265096213702441074752) (lf 118211661586583) (lf 118211661586583)) (node (lf 974947) (lf 104461859536932) (lf 974947) (lf 974947))) (node (node (lf 1515671) (lf 1026930675532202056) (lf 1515671) (lf 1515671)) (node (lf 106115691389105) (lf 7822284272944942678060) (lf 106115691389105) (lf 106115691389105)) (node (lf 6241869853) (lf 9150666034429723279432) (lf 6241869853) (lf 6241869853)) (node (lf 140754267504860) (lf 138004280197194) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 1843359) (lf 954848888546983964) (lf 1843359) (lf 1843359)) (node (lf 98531217821735768159698950) (lf 8265006136212335362102) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15772442787) (lf 8634058128869695373398) (lf 15772442787) (lf 15772442787)) (node (lf 3195179) (lf 666609713080860684) (lf 3195179) (lf 3195179)))) (node (node (node (lf 10000343173) (lf 3391851) (lf 7969885235038023893014) (lf 10000343173)) (node (lf 4228243499) (lf 116558702215196) (lf 4228243499) (lf 4228243499)) (node (lf 16107798728) (lf 1026937269984591930) (lf 16107798728) (lf 16107798728)) (node (lf 7315497005) (lf 792710508485935116) (lf 7315497005) (lf 7315497005))) (node (node (lf 1140957193) (lf 918828891312324652) (lf 7969876242132420296752) (lf 1140957193)) (node (lf 9076653869361651925142) (lf 1008922871206674472) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332287332425) (lf 119859653066816) (lf 53332287332425) (lf 53332287332425)) (node (lf 1728691) (lf 138004279902246) (lf 1728691) (lf 1728691))) (node (node (lf 50031738740763) (lf 1008922874092453972) (lf 50031738740763) (lf 50031738740763)) (node (lf 13356277955) (lf 7896125292435443646508) (lf 13356277955) (lf 13356277955)) (node (lf 14832738461) (lf 117661435084876) (lf 14832738461) (lf 14832738461)) (node (lf 3326211) (lf 7305577260705321746440) (lf 3326211) (lf 3326211))) (node (node (lf 15235113123) (lf 9150359765465805717532) (lf 15235113123) (lf 15235113123)) (node (lf 13490512069) (lf 8265060179407863906358) (lf 13490512069) (lf 13490512069)) (node (lf 65428391780423) (lf 125358956118106) (lf 65428391780423) (lf 65428391780423)) (node (lf 3522875) (lf 7969687071156861091852) (lf 3522875) (lf 3522875)))) (node (node (node (lf 40134926016521) (lf 3506547) (lf 101166881308708) (lf 40134926016521)) (node (lf 1450033) (lf 8634103132980131954716) (lf 1450033) (lf 1450033)) (node (lf 14698569923) (lf 1053965465221333050) (lf 14698569923) (lf 14698569923)) (node (lf 110620845065368920025317422) (lf 1130488178931875862) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1220629) (lf 954863185889493046) (lf 999907981276201030) (lf 1220629)) (node (lf 34638576050203) (lf 1035953265466703912) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101272277) (lf 136352327729216) (lf 15101272277) (lf 15101272277)) (node (lf 16577781943) (lf 1130514568956166192) (lf 16577781943) (lf 16577781943))) (node (node (lf 33537051025421) (lf 14362402902) (lf 33537051025421) (lf 33537051025421)) (node (lf 97926681079912863791333380) (lf 8265123224305089069100) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 122610177982622) (lf 8855491109851092566092) (lf 122610177982622) (lf 122610177982622)) (node (lf 3162383) (lf 7969687068957837836296) (lf 3162383) (lf 3162383))) (node (node (lf 1035927981531652230) (lf 954848888547131420) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 50032947060803) (lf 8855401025763917086774) (lf 50032947060803) (lf 50032947060803)) (node (lf 8781695141208057757862) (lf 126459138850916) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3342661) (lf 7305766414088694906892) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1106053) (lf 3473749) (lf 7453367392674450538516) (lf 1106053)) (node (lf 1417261) (lf 9150449837458353291292) (lf 1417261) (lf 1417261)) (node (lf 12249124504285601153092) (lf 954868679756480570) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 61030211084363) (lf 1130480481410842632) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 42334217805837) (lf 819740903148535836) (lf 882806693175001126) (lf 42334217805837)) (node (lf 1499315) (lf 1116992771199516712) (lf 1499315) (lf 1499315)) (node (lf 990910679573102740) (lf 109964048269376) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 17248952559) (lf 1130511268944838682) (lf 17248952559) (lf 17248952559))) (node (node (lf 10256777031044682629126) (lf 918839886428602432) (lf 8781623064364780814404) (lf 10256777031044682629126)) (node (lf 864796144030826654) (lf 954857684640153644) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 122610245066955) (lf 8634058121173113978952) (lf 122610245066955) (lf 122610245066955)) (node (lf 1007709) (lf 1130534361105285182) (lf 1007709) (lf 1007709))) (node (node (lf 1302679) (lf 1080992562758418538) (lf 1302679) (lf 1302679)) (node (lf 7822338331541218279556) (lf 900819985864540214) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1859683) (lf 123159530176596) (lf 1859683) (lf 1859683)) (node (lf 3293467) (lf 7969876220142187741192) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1089541) (lf 3440993) (lf 828759098526138390) (lf 1089541)) (node (lf 130304007577741) (lf 8633995046589074866204) (lf 130304007577741) (lf 130304007577741)) (node (lf 5302214727) (lf 13422362682) (lf 5302214727) (lf 5302214727)) (node (lf 9224435015574619766954) (lf 666609718516678668) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 385041) (lf 116557292929064) (lf 909828291207708714) (lf 385041)) (node (lf 65425170161703) (lf 12885426216) (lf 65425170161703) (lf 65425170161703)) (node (lf 8191327264458147414166) (lf 8855392024062220468288) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 811091) (lf 138004682096676) (lf 811091) (lf 811091))) (node (node (lf 1220745) (lf 13422878792) (lf 1220745) (lf 1220745)) (node (lf 12953526449) (lf 8412580083304722071596) (lf 12953526449) (lf 12953526449)) (node (lf 6241820749) (lf 8043735291414593568844) (lf 6241820749) (lf 6241820749)) (node (lf 17248952545) (lf 138004280361054) (lf 17248952545) (lf 17248952545))) (node (node (lf 1843393) (lf 6715389547731715719196) (lf 1843393) (lf 1843393)) (node (lf 127008023044291) (lf 7527172402059630149686) (lf 127008023044291) (lf 127008023044291)) (node (lf 13134604257418382426148) (lf 8634085150467459645526) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3326251) (lf 828743704692031500) (lf 3326251) (lf 3326251)))) (node (node (node (lf 13221666949) (lf 3285391) (lf 828753601236353050) (lf 13221666949)) (node (lf 7449600047) (lf 8486466129995403804700) (lf 7449600047) (lf 7449600047)) (node (lf 5839167571) (lf 1117009263874179130) (lf 5839167571) (lf 5839167571)) (node (lf 15906726061) (lf 1130507969470382092) (lf 15906726061) (lf 15906726061))) (node (node (lf 1543675923) (lf 1008900883859898412) (lf 1044953872617635888) (lf 1543675923)) (node (lf 12953526455) (lf 1117009263874179112) (lf 12953526455) (lf 12953526455)) (node (lf 12691792317210438565960) (lf 8855446067257749012544) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 958549) (lf 1130507971483648042) (lf 958549) (lf 958549))) (node (node (lf 85232590957989897477251082) (lf 1080980467862077524) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 13624729795) (lf 8855355984270085161004) (lf 13624729795) (lf 13624729795)) (node (lf 53332690034767) (lf 119860458373196) (lf 53332690034767) (lf 53332690034767)) (node (lf 3547567) (lf 8781316786604770230280) (lf 3547567) (lf 3547567))) (node (node (lf 55528088969221) (lf 7379517370382741323804) (lf 55528088969221) (lf 55528088969221)) (node (lf 14564270279) (lf 112162400469046) (lf 14564270279) (lf 14564270279)) (node (lf 13208400242012121219110) (lf 131956025983066) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3350935) (lf 828753600296828940) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9740205152082650513412) (lf 3424633) (lf 104465953177636) (lf 9740205152082650513412)) (node (lf 35737416572945) (lf 136349911810076) (lf 35737416572945) (lf 35737416572945)) (node (lf 51133264076869) (lf 1080989262411497530) (lf 51133264076869) (lf 51133264076869)) (node (lf 132507192090855) (lf 1130500273559961622) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1220755) (lf 1026920779927552054) (lf 999917876880851032) (lf 1220755)) (node (lf 4362575931) (lf 1080992560946429992) (lf 4362575931) (lf 4362575931)) (node (lf 16711950553) (lf 8265060189303468556360) (lf 16711950553) (lf 16711950553)) (node (lf 206716307161204) (lf 1130534360165761072) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 10478164998020038557708) (lf 1053962168901124186) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 117111478853827) (lf 8486511174787770613804) (lf 117111478853827) (lf 117111478853827)) (node (lf 193520556818524) (lf 131955086458956) (lf 193520556818524) (lf 193520556818524)) (node (lf 3293455) (lf 828753600028393480) (lf 3293455) (lf 3293455))) (node (node (lf 26940786663433) (lf 1026906483658801180) (lf 26940786663433) (lf 26940786663433)) (node (lf 99739700883462732043010058) (lf 8412697182392592056374) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 132506789404901) (lf 9150666049822886068324) (lf 132506789404901) (lf 132506789404901)) (node (lf 3260743) (lf 828744804740546580) (lf 3260743) (lf 3260743)))))) (node (node (node (node (node (lf 155653) (lf 3195211) (lf 7305658332095684329492) (lf 155653)) (node (lf 58827831861283) (lf 10469457948) (lf 58827831861283) (lf 58827831861283)) (node (lf 129206375243971) (lf 8855446061760190873654) (lf 129206375243971) (lf 129206375243971)) (node (lf 136904835915977) (lf 9150666053121420951658) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 106507) (lf 3187075) (lf 15570763812) (lf 106507)) (node (lf 91882494649641645491159056) (lf 954857684640038952) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 102762974726246480931749908) (lf 1117021358502264890) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 131957436268718) (lf 1130514567211335702) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 1286293) (lf 12214255627) (lf 7969876249829001691198) (lf 1286293)) (node (lf 4094009373) (lf 819749694074175532) (lf 4094009373) (lf 4094009373)) (node (lf 52233044189211) (lf 7896161336625625464904) (lf 52233044189211) (lf 52233044189211)) (node (lf 1153058410315186360) (lf 138002266783818) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 14832345229) (lf 1053965467436007520) (lf 14832345229) (lf 14832345229)) (node (lf 117111747322053) (lf 8855464070661142249516) (lf 117111747322053) (lf 117111747322053)) (node (lf 15101321433) (lf 8855401042256591503444) (lf 15101321433) (lf 15101321433)) (node (lf 3277077) (lf 8191147077034557440008) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1138823) (lf 3359067) (lf 8191246162823429537812) (lf 1138823)) (node (lf 24741897609229) (lf 8043681221830785957916) (lf 24741897609229) (lf 24741897609229)) (node (lf 14832738507) (lf 1053947873035026490) (lf 14832738507) (lf 14832738507)) (node (lf 61030076801067) (lf 1130496974085505032) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 81000834017453136196747268) (lf 954848892238331932) (lf 127555698212902) (lf 81000834017453136196747268)) (node (lf 12416606357) (lf 123151745237032) (lf 12416606357) (lf 12416606357)) (node (lf 52232641470487) (lf 8412634137495366893632) (lf 52232641470487) (lf 52232641470487)) (node (lf 16175177905) (lf 138004279803930) (lf 16175177905) (lf 16175177905))) (node (node (lf 14429708439) (lf 981890281211904064) (lf 1044953874094030918) (lf 14429708439)) (node (lf 105015575691422) (lf 1035922479140782124) (lf 105015575691422) (lf 105015575691422)) (node (lf 9224371956933029609626) (lf 9150593976835685220424) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 14020074998952721350716) (lf 1130534361507938372) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 14966579355) (lf 16644104312) (lf 14966579355) (lf 14966579355)) (node (lf 1630279) (lf 1026920777309962294) (lf 1630279) (lf 1630279)) (node (lf 15772459235) (lf 126458065109076) (lf 15772459235) (lf 15772459235)) (node (lf 3211559) (lf 1044943974328483848) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1409392645) (lf 3391845) (lf 999900282413105174) (lf 1409392645)) (node (lf 129754184654988) (lf 8043735265026314502172) (lf 129754184654988) (lf 129754184654988)) (node (lf 7449862223) (lf 1035940071326974010) (lf 7449862223) (lf 7449862223)) (node (lf 7315742797) (lf 76974068629516) (lf 7315742797) (lf 7315742797))) (node (node (lf 81605370723245044590002182) (lf 128651921014824) (lf 855785096081817648) (lf 81605370723245044590002182)) (node (lf 11437512780695877238806) (lf 954875276826345512) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1777753) (lf 8412679173491640680512) (lf 1777753) (lf 1777753)) (node (lf 2023635) (lf 138001058676774) (lf 2023635) (lf 2023635))) (node (node (lf 1777801) (lf 1053954472319729740) (lf 1777801) (lf 1777801)) (node (lf 1597507) (lf 105564659515436) (lf 1597507) (lf 1597507)) (node (lf 14832853197) (lf 8855392030659290234956) (lf 14832853197) (lf 14832853197)) (node (lf 3195139) (lf 7305541231908302716936) (lf 3195139) (lf 3195139))) (node (node (lf 3422855203) (lf 7822194192156302082076) (lf 3422855203) (lf 3422855203)) (node (lf 1035945575395639430) (lf 8412616117599299239990) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1062977070778040516) (lf 125358687682646) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3359031) (lf 7969660049559096819724) (lf 3359031) (lf 3359031)))) (node (node (node (lf 319495) (lf 3441009) (lf 7305766421785276301338) (lf 319495)) (node (lf 11745452199) (lf 8634058096983858167836) (lf 11745452199) (lf 11745452199)) (node (lf 14430150867) (lf 1053959967663112250) (lf 14430150867) (lf 14430150867)) (node (lf 15906676909) (lf 1130485979774369812) (lf 15906676909) (lf 15906676909))) (node (node (lf 10134659219) (lf 1116987274916986924) (lf 891820490707484740) (lf 10134659219)) (node (lf 16711622839) (lf 1008926169741606952) (lf 16711622839) (lf 16711622839)) (node (lf 136904298930391) (lf 125357211287616) (lf 136904298930391) (lf 136904298930391)) (node (lf 7986798679) (lf 1130525563669954602) (lf 7986798679) (lf 7986798679))) (node (node (lf 711654513434574986) (lf 1008923973335646294) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 1613893) (lf 8265096202707324796972) (lf 1613893) (lf 1613893)) (node (lf 123710025195735) (lf 9150593979034708475980) (lf 123710025195735) (lf 123710025195735)) (node (lf 3260681) (lf 7305586267904576503816) (lf 3260681) (lf 3260681))) (node (node (lf 88859811084653856798556166) (lf 8264961085922410414108) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14564270277) (lf 8855392018564662329398) (lf 14564270277) (lf 14564270277)) (node (lf 131407277777095) (lf 125359358771296) (lf 131407277777095) (lf 131407277777095)) (node (lf 3506497) (lf 7969759128750899150860) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 155659) (lf 3391821) (lf 7231916391796985692180) (lf 155659)) (node (lf 129204361732267) (lf 7896071240443822080028) (lf 129204361732267) (lf 129204361732267)) (node (lf 1053954476615417994) (lf 125356540198966) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 136905372803273) (lf 137998105485324) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1155211) (lf 3416479) (lf 972886377069330468) (lf 1155211)) (node (lf 105564995961004) (lf 1053936877918584872) (lf 105564995961004) (lf 105564995961004)) (node (lf 121510599237781) (lf 7527172407557188288576) (lf 121510599237781) (lf 121510599237781)) (node (lf 62129856946225) (lf 137999044345882) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1745045) (lf 116557561364538) (lf 8191327250706466537534) (lf 1745045)) (node (lf 35738356244511) (lf 8264961094718503436332) (lf 35738356244511) (lf 35738356244511)) (node (lf 52232909905947) (lf 9150539933640156676168) (lf 52232909905947) (lf 52232909905947)) (node (lf 2056315) (lf 138004682702958) (lf 2056315) (lf 2056315))) (node (node (lf 2080595991) (lf 1035953267681312868) (lf 2080595991) (lf 2080595991)) (node (lf 117111478853765) (lf 8855491092258906521644) (lf 117111478853765) (lf 117111478853765)) (node (lf 15101305049) (lf 8634058127770183745620) (lf 15101305049) (lf 15101305049)) (node (lf 3227927) (lf 909828288926007304) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1204363) (lf 3211615) (lf 1044953870738587668) (lf 1204363)) (node (lf 59926672416805) (lf 9150485866255372320796) (lf 59926672416805) (lf 59926672416805)) (node (lf 14832738501) (lf 918844280247222330) (lf 14832738501) (lf 14832738501)) (node (lf 109412288176133265261609002) (lf 1130511267736879112) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 112711552966797) (lf 1053928084040663068) (lf 7969876236634862157862) (lf 112711552966797)) (node (lf 1458324) (lf 954868679756480552) (lf 1458324) (lf 1458324)) (node (lf 122610110881991) (lf 112163071557696) (lf 122610110881991) (lf 122610110881991)) (node (lf 17248952497) (lf 96765278027812) (lf 17248952497) (lf 17248952497))) (node (node (lf 1237141) (lf 963880280480464968) (lf 1071984269159415896) (lf 1237141)) (node (lf 1441187619047702576) (lf 11543199788) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 6510321755) (lf 125357748158536) (lf 6510321755) (lf 6510321755)) (node (lf 2105581) (lf 1130534361642156102) (lf 2105581) (lf 2105581))) (node (node (lf 1302685) (lf 85765799608348) (lf 1302685) (lf 1302685)) (node (lf 98531217785703672605851654) (lf 7527136373262611120182) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15504007363) (lf 9150666041026793046100) (lf 15504007363) (lf 15504007363)) (node (lf 3326247) (lf 1044957168468213768) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4630683653) (lf 3539301) (lf 8191210135125922136086) (lf 4630683653)) (node (lf 4228259887) (lf 8634031075386093895708) (lf 4228259887) (lf 4228259887)) (node (lf 16175079625) (lf 963886874261880890) (lf 16175079625) (lf 16175079625)) (node (lf 7584194605) (lf 765688910319009804) (lf 7584194605) (lf 7584194605))) (node (node (lf 1433735) (lf 327691) (lf 999900284157935664) (lf 1433735)) (node (lf 105015642742935) (lf 13690830888) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332287348809) (lf 8265123235300205346880) (lf 53332287348809) (lf 53332287348809)) (node (lf 2056371) (lf 1130514568285077542) (lf 2056371) (lf 2056371))) (node (node (lf 1269787) (lf 963886877550231636) (lf 1269787) (lf 1269787)) (node (lf 5033746499) (lf 8633977040986658373676) (lf 5033746499) (lf 5033746499)) (node (lf 15101304989) (lf 8265105227498765598796) (lf 15101304989) (lf 15101304989)) (node (lf 3285391) (lf 6493920521460625080328) (lf 3285391) (lf 3285391))) (node (node (lf 12013854883) (lf 8486276978811053899804) (lf 12013854883) (lf 12013854883)) (node (lf 48933166964745) (lf 7822338321638029361206) (lf 48933166964745) (lf 48933166964745)) (node (lf 129757943210180) (lf 8634085152666482901082) (lf 129757943210180) (lf 129757943210180)) (node (lf 3440955) (lf 7305586270103599759372) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1368199) (lf 3359091) (lf 972868784883023908) (lf 1368199)) (node (lf 16040452263) (lf 8634085118581622439964) (lf 16040452263) (lf 16040452263)) (node (lf 14698602707) (lf 1053962166686400570) (lf 14698602707) (lf 14698602707)) (node (lf 62129856929871) (lf 1130507970007253012) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 12013756563) (lf 900819990360948790) (lf 1071964475802632260) (lf 12013756563)) (node (lf 16711688377) (lf 1080987063388209192) (lf 16711688377) (lf 16711688377)) (node (lf 16711885015) (lf 128655746220096) (lf 16711885015) (lf 16711885015)) (node (lf 16712130775) (lf 1130507971886301232) (lf 16712130775) (lf 16712130775))) (node (node (lf 981871590588432522) (lf 1053959969877868630) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 55531042054213) (lf 116559775957036) (lf 55531042054213) (lf 55531042054213)) (node (lf 1008928926708973726) (lf 9150611993433217990732) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3195149) (lf 1044917586049024008) (lf 3195149) (lf 3195149))) (node (node (lf 819750800901554310) (lf 864776894657544220) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 15638143177) (lf 8265105215404137693238) (lf 15638143177) (lf 15638143177)) (node (lf 131407143297191) (lf 128657893703776) (lf 131407143297191) (lf 131407143297191)) (node (lf 3195205) (lf 891813890684928012) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 548883) (lf 3539277) (lf 972878684514615316) (lf 548883)) (node (lf 1053937981860438154) (lf 8486367050803601473564) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1679437) (lf 136351656640566) (lf 1679437) (lf 1679437)) (node (lf 1117024664621465800) (lf 138002266234954) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 1155085) (lf 3539325) (lf 7305703377987562766374) (lf 1155085)) (node (lf 1466419) (lf 864791188308672552) (lf 1466419) (lf 1466419)) (node (lf 990910679573217428) (lf 8412616123096857378880) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 141303419363561) (lf 1130500273828397082) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 14295408773) (lf 136348770959418) (lf 1044943978355015748) (lf 14295408773)) (node (lf 11732417495893935505438) (lf 864785690750566444) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 104576584825608357357961242) (lf 9150548940839411433544) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2056427) (lf 1130522266477199422) (lf 2056427) (lf 2056427))) (node (node (lf 6375596055) (lf 1117019160485757030) (lf 6375596055) (lf 6375596055)) (node (lf 125907840311429) (lf 131952938975276) (lf 125907840311429) (lf 125907840311429)) (node (lf 1843417) (lf 8634085149367948017748) (lf 1843417) (lf 1843417)) (node (lf 3162395) (lf 1071957875511640072) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1597587) (lf 3342687) (lf 828753600967917590) (lf 1597587)) (node (lf 90673421238057828838834188) (lf 8043699236229295472668) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 15906480269) (lf 1026930672914726970) (lf 15906480269) (lf 15906480269)) (node (lf 9224444023324234498250) (lf 1130525561388253192) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 918828892453707914) (lf 109960223064104) (lf 7010555475006696325162) (lf 918828892453707914)) (node (lf 34638307680279) (lf 1026926274868150312) (lf 34638307680279) (lf 34638307680279)) (node (lf 122609976533143) (lf 8412670166292385923136) (lf 122609976533143) (lf 122609976533143)) (node (lf 974931) (lf 138001460477988) (lf 974931) (lf 974931))) (node (node (lf 1777815) (lf 1035937874518523976) (lf 1777815) (lf 1777815)) (node (lf 12953575609) (lf 7896071249239915102252) (lf 12953575609) (lf 12953575609)) (node (lf 6510321749) (lf 131954818023496) (lf 6510321749) (lf 6510321749)) (node (lf 17249018097) (lf 1130534361910591562) (lf 17249018097) (lf 17249018097))) (node (node (lf 1581213) (lf 963856087935942684) (lf 1581213) (lf 1581213)) (node (lf 118210990497987) (lf 8412580088802280210486) (lf 118210990497987) (lf 118210990497987)) (node (lf 1876069) (lf 119861129461846) (lf 1876069) (lf 1876069)) (node (lf 3244331) (lf 6124985642184786214924) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13221568645) (lf 3441003) (lf 1044943975268007958) (lf 13221568645)) (node (lf 7449468971) (lf 8043744272225569259548) (lf 7449468971) (lf 7449468971)) (node (lf 16107962572) (lf 1035944469373550650) (lf 16107962572) (lf 16107962572)) (node (lf 16175177963) (lf 1130500272888872972) (lf 16175177963) (lf 16175177963))) (node (node (lf 3288473613) (lf 954857688062918700) (lf 7969885249331675054128) (lf 3288473613)) (node (lf 9076626847213796245654) (lf 1026937269984591912) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 66526963769429) (lf 8412724209487914467392) (lf 66526963769429) (lf 66526963769429)) (node (lf 1126035161941164210) (lf 1130534359494672422) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 50031738707987) (lf 1026937272601968724) (lf 50031738707987) (lf 50031738707987)) (node (lf 13624713411) (lf 8265060173910305767468) (lf 13624713411) (lf 13624713411)) (node (lf 8265136760400524181660) (lf 8265123241897275113548) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3449251) (lf 7969660047360073564168) (lf 3449251) (lf 3449251))) (node (node (lf 1017911383730471075) (lf 94568469331996) (lf 1017911383730471075) (lf 1017911383730471075)) (node (lf 119310502125765) (lf 8412634131997808754742) (lf 119310502125765) (lf 119310502125765)) (node (lf 65428391780391) (lf 8634112174264247173210) (lf 65428391780391) (lf 65428391780391)) (node (lf 3244351) (lf 855760899175383052) (lf 3244351) (lf 3244351)))) (node (node (node (lf 9740061023700435124228) (lf 3252619) (lf 855780690384781348) (lf 9740061023700435124228)) (node (lf 35737416605737) (lf 125354795368476) (lf 35737416605737) (lf 35737416605737)) (node (lf 14698569875) (lf 1117015860944044090) (lf 14698569875) (lf 14698569875)) (node (lf 13503521126143666798638) (lf 137998775910422) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 1243008891726479364) (lf 963870384875814966) (lf 127556637884486) (lf 1243008891726479364)) (node (lf 94905178124558541550665770) (lf 1053967664244621352) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 14564368585) (lf 7822338331533634011208) (lf 14564368585) (lf 14564368585)) (node (lf 16577650871) (lf 1130522265537675312) (lf 16577650871) (lf 16577650871))) (node (node (lf 33537050976269) (lf 14362435670) (lf 33537050976269) (lf 33537050976269)) (node (lf 97926681115941660810297348) (lf 8634058105779951190060) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1843297) (lf 9150639015030982262860) (lf 1843297) (lf 1843297)) (node (lf 3211535) (lf 101164196855816) (lf 3211535) (lf 3211535))) (node (node (lf 8486322024707295297670) (lf 963856087936090140) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 58829979623499) (lf 9150548930943806783542) (lf 58829979623499) (lf 58829979623499)) (node (lf 9076843046387410583718) (lf 8855491123045232099428) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3162439) (lf 7969885229540465754124) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1138821) (lf 3490133) (lf 7969876226739257507860) (lf 1138821)) (node (lf 26941055131685) (lf 105563585773596) (lf 26941055131685) (lf 26941055131685)) (node (lf 12249124504285601153036) (lf 963875879145439290) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 61030211084331) (lf 1130484879457419272) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 80999653353768227677749252) (lf 85770967138332) (lf 891813892429758502) (lf 80999653353768227677749252)) (node (lf 1466531) (lf 12214255656) (lf 1466531) (lf 1466531)) (node (lf 1761367) (lf 7822338327135587500096) (lf 1761367) (lf 1761367)) (node (lf 141303419363505) (lf 1130512368456482842) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 10256777044238822162438) (lf 954868683179196480) (lf 1044957172494745668) (lf 10256777044238822162438)) (node (lf 105565935550638) (lf 963864884029112364) (lf 105565935550638) (lf 105565935550638)) (node (lf 122610245066907) (lf 8855419050058031251528) (lf 122610245066907) (lf 122610245066907)) (node (lf 1007677) (lf 1130514570298343492) (lf 1007677) (lf 1007677))) (node (node (lf 1564831) (lf 1117021359777448042) (lf 1564831) (lf 1564831)) (node (lf 8412634141899923931268) (lf 918834384642457654) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6913040483) (lf 8634103163766457532500) (lf 6913040483) (lf 6913040483)) (node (lf 3391773) (lf 8191237149027105013768) (lf 3391773) (lf 3391773)))) (node (node (node (lf 872488965) (lf 3473761) (lf 7305703369191469744150) (lf 872488965)) (node (lf 96768634470540) (lf 8855355975473992138780) (lf 96768634470540) (lf 96768634470540)) (node (lf 6375989323) (lf 954875276826345530) (lf 6375989323) (lf 6375989323)) (node (lf 9224444022773874507946) (lf 666609718919331852) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 647185) (lf 117656804573224) (lf 972878685991010346) (lf 647185)) (node (lf 65425170161687) (lf 918844280247222312) (lf 65425170161687) (lf 65425170161687)) (node (lf 9076798002144061571222) (lf 9150539929242110165056) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 679987) (lf 1130496976098770982) (lf 679987) (lf 679987))) (node (node (lf 1515669) (lf 954875280517398604) (lf 1515669) (lf 1515669)) (node (lf 141300197695665) (lf 8486367059599694495788) (lf 141300197695665) (lf 141300197695665)) (node (lf 6241820701) (lf 8265096220299510841420) (lf 6241820701) (lf 6241820701)) (node (lf 17248952513) (lf 1130534363252768862) (lf 17248952513) (lf 17248952513))) (node (node (lf 123158188507292) (lf 774704901707366428) (lf 123158188507292) (lf 123158188507292)) (node (lf 963880284776317062) (lf 7822320307239519846454) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 13134604253569890156580) (lf 8855446079352376918102) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3457325) (lf 7010429357724455305228) (lf 3457325) (lf 3457325)))) (node (node (node (lf 882786900221427845) (lf 3309935) (lf 828755800259641370) (lf 882786900221427845)) (node (lf 11879702699) (lf 8855401011470265925660) (lf 11879702699) (lf 11879702699)) (node (lf 6107603027) (lf 14227767354) (lf 6107603027) (lf 6107603027)) (node (lf 16175177957) (lf 1130512367516958732) (lf 16175177957) (lf 16175177957))) (node (node (lf 1812111379) (lf 1026915282100977708) (lf 891817192172601406) (lf 1812111379)) (node (lf 1515703) (lf 14227767336) (lf 1515703) (lf 1515703)) (node (lf 12691900403601495457864) (lf 9150593972437638709312) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 2023543) (lf 1130511270018580522) (lf 2023543) (lf 2023543))) (node (node (lf 85232590957989897410068490) (lf 1117009264881107028) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 14161600707) (lf 9150503889449974857772) (lf 14161600707) (lf 14161600707)) (node (lf 53332690034719) (lf 8412724216084984234060) (lf 53332690034719) (lf 53332690034719)) (node (lf 3383707) (lf 5682272789415183171592) (lf 3383707) (lf 3383707))) (node (node (lf 30239724216359) (lf 7527091322972686172188) (lf 30239724216359) (lf 30239724216359)) (node (lf 15638012103) (lf 7896161326730020814902) (lf 15638012103) (lf 15638012103)) (node (lf 13208400238163494748198) (lf 136354072559706) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3375425) (lf 7010510422517748121612) (lf 3375425) (lf 3375425)))) (node (node (node (lf 9740205152083120300038) (lf 3449251) (lf 107764488110116) (lf 9740205152083120300038)) (node (lf 62126769446953) (lf 94561892663336) (lf 62126769446953) (lf 62126769446953)) (node (lf 48933972254741) (lf 15301640250) (lf 48933972254741) (lf 48933972254741)) (node (lf 132507192090799) (lf 138001058545686) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 14295408787) (lf 1053942377691824182) (lf 127557845844056) (lf 14295408787)) (node (lf 4094124077) (lf 15704342568) (lf 4094124077) (lf 4094124077)) (node (lf 16711885001) (lf 8412634141893413404744) (lf 16711885001) (lf 16711885001)) (node (lf 1693419988264583256) (lf 104465953628222) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 10537361557) (lf 14630838362) (lf 10537361557) (lf 10537361557)) (node (lf 125907571876035) (lf 8634085127377715462188) (lf 125907571876035) (lf 125907571876035)) (node (lf 193520556818520) (lf 136353133035596) (lf 193520556818520) (lf 193520556818520)) (node (lf 3326223) (lf 7305658325498614562824) (lf 3326223) (lf 3326223))) (node (node (lf 26940786647049) (lf 1035913683047759900) (lf 26940786647049) (lf 26940786647049)) (node (lf 99740291179273090748661770) (lf 8486484158687564480566) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 136904835916005) (lf 131956697071716) (lf 136904835916005) (lf 136904835916005)) (node (lf 3293511) (lf 7231799298206673846292) (lf 3293511) (lf 3293511)))))) (node (node (node (node (node (lf 286725) (lf 3244363) (lf 1044926382947483668) (lf 286725)) (node (lf 90067113590792198824411146) (lf 7379562406379015110684) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 129207314784459) (lf 9150593966940080570422) (lf 129207314784459) (lf 129207314784459)) (node (lf 136905372803301) (lf 131957099724906) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 221195) (lf 3219847) (lf 130854232637476) (lf 221195)) (node (lf 106114751783085) (lf 963864884028997672) (lf 106114751783085) (lf 106114751783085)) (node (lf 102762974726248130400518164) (lf 15704342586) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 131957436235950) (lf 1130525562327777302) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 14295474325) (lf 12214951990) (lf 7969885257028256448574) (lf 14295474325)) (node (lf 1564735) (lf 7084369473998944649260) (lf 1564735) (lf 1564735)) (node (lf 51133398278171) (lf 8043735289215570313288) (lf 51133398278171) (lf 51133398278171)) (node (lf 1153058410315055288) (lf 138003608961118) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 121506572181645) (lf 1117015861950873696) (lf 121506572181645) (lf 121506572181645)) (node (lf 125907840344261) (lf 9150611975841031946284) (lf 125907840344261) (lf 125907840344261)) (node (lf 17248821471) (lf 9150548947436481200212) (lf 17248821471) (lf 17248821471)) (node (lf 3293461) (lf 855785093397463048) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1204359) (lf 3391835) (lf 1044943975133790228) (lf 1204359)) (node (lf 59926403964965) (lf 8265042150715703230492) (lf 59926403964965) (lf 59926403964965)) (node (lf 15906480331) (lf 1080969471201902650) (lf 15906480331) (lf 15906480331)) (node (lf 61030076604459) (lf 1130500272620437512) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 95118293049477) (lf 963856091224653852) (lf 1071957877524906022) (lf 95118293049477)) (node (lf 1507506) (lf 128649974464552) (lf 1507506) (lf 1507506)) (node (lf 52232641372183) (lf 8486421113790339317824) (lf 52232641372183) (lf 52232641372183)) (node (lf 17248952553) (lf 1130534358689366042) (lf 17248952553) (lf 17248952553))) (node (node (lf 14429905047) (lf 1026926277485690944) (lf 1044957172628963398) (lf 14429905047)) (node (lf 1581121) (lf 1053936877918699564) (lf 1581121) (lf 1581121)) (node (lf 9224362949183415074970) (lf 123158724870216) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 2105595) (lf 1130514570432561222) (lf 2105595) (lf 2105595))) (node (node (lf 12819095703) (lf 16644137080) (lf 12819095703) (lf 12819095703)) (node (lf 56630151028807) (lf 1053942375476838454) (lf 56630151028807) (lf 56630151028807)) (node (lf 15369789635) (lf 8855491114249139077204) (lf 15369789635) (lf 15369789635)) (node (lf 3227943) (lf 7969903241739952013320) (lf 3227943) (lf 3227943)))) (node (node (node (lf 2483134469) (lf 3424613) (lf 127555698081814) (lf 2483134469)) (node (lf 1433647) (lf 8265096193911231774748) (lf 1433647) (lf 1433647)) (node (lf 15101173961) (lf 1053954470104891450) (lf 15101173961) (lf 15101173961)) (node (lf 7315742765) (lf 137998104821772) (lf 7315742765) (lf 7315742765))) (node (node (lf 1302667) (lf 128652189450280) (lf 882806693846089776) (lf 1302667)) (node (lf 105015777091751) (lf 1008918473160097832) (lf 105015777091751) (lf 105015777091751)) (node (lf 53332287348821) (lf 8486466149786613104704) (lf 53332287348821) (lf 53332287348821)) (node (lf 2023603) (lf 1130507971215212582) (lf 2023603) (lf 2023603))) (node (node (lf 1777849) (lf 1117004866834595916) (lf 1777849) (lf 1777849)) (node (lf 4765294659) (lf 7527172396562072010796) (lf 4765294659) (lf 4765294659)) (node (lf 14832853149) (lf 9150539935839179931724) (lf 14832853149) (lf 14832853149)) (node (lf 3227907) (lf 7969624018563054534664) (lf 3227907) (lf 3227907))) (node (node (lf 2886000675) (lf 7895981168451274506268) (lf 2886000675) (lf 2886000675)) (node (lf 1646665) (lf 8855337975369133785142) (lf 1646665) (lf 1646665)) (node (lf 129757943210210) (lf 126458199326806) (lf 129757943210210) (lf 129757943210210)) (node (lf 3522871) (lf 8191020978444014092300) (lf 3522871) (lf 3522871)))) (node (node (node (lf 581639) (lf 3457393) (lf 8191210137324945391642) (lf 581639)) (node (lf 12819226795) (lf 119857237147676) (lf 12819226795) (lf 12819226795)) (node (lf 14698586323) (lf 1080981565829988410) (lf 14698586323) (lf 14698586323)) (node (lf 15906480301) (lf 1130494775867523092) (lf 15906480301) (lf 15906480301))) (node (node (lf 10403094675) (lf 11543863340) (lf 972885284000301124) (lf 10403094675)) (node (lf 1581241) (lf 1035947767908483112) (lf 1581241) (lf 1581241)) (node (lf 15101272279) (lf 8634112159970596012096) (lf 15101272279) (lf 15101272279)) (node (lf 7986798647) (lf 138004279935018) (lf 7986798647) (lf 7986798647))) (node (node (lf 8043492070650799079562) (lf 1026938372113596502) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 55530505150531) (lf 8412670155297269645356) (lf 55530505150531) (lf 55530505150531)) (node (lf 123710025195679) (lf 123158993305676) (lf 123710025195679) (lf 123710025195679)) (node (lf 3293449) (lf 7453160220494521352200) (lf 3293449) (lf 3293449))) (node (node (lf 88859811120685952419553286) (lf 8412535038512355262492) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 15638012101) (lf 9150539923744552026166) (lf 15638012101) (lf 15638012101)) (node (lf 131407277777063) (lf 126458870415456) (lf 131407277777063) (lf 131407277777063)) (node (lf 3522881) (lf 828759097855049740) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 286731) (lf 3440973) (lf 7305703368091958116372) (lf 286731)) (node (lf 129204227498147) (lf 8043645193033766928412) (lf 129204227498147) (lf 129204227498147)) (node (lf 1053962173263995018) (lf 126456051843126) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 1117024664621465828) (lf 137999045009434) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 1269899) (lf 3441021) (lf 828755801064947750) (lf 1269899)) (node (lf 131953275027628) (lf 1080958476085461032) (lf 131953275027628) (lf 131953275027628)) (node (lf 119311307415701) (lf 7822320312737077985344) (lf 119311307415701) (lf 119311307415701)) (node (lf 202317723713644) (lf 1130494776270176282) (lf 202317723713644) (lf 202317723713644))) (node (node (lf 10537312389) (lf 117656804573242) (lf 1044953873557159998) (lf 10537312389)) (node (lf 34638576148527) (lf 8855256905078282829868) (lf 34638576148527) (lf 34638576148527)) (node (lf 52232909840411) (lf 116561655005256) (lf 52232909840411) (lf 52232909840411)) (node (lf 1007723) (lf 1130511271360757822) (lf 1007723) (lf 1007723))) (node (node (lf 4228112411) (lf 1117018061242564708) (lf 4228112411) (lf 4228112411)) (node (lf 125907571875973) (lf 9150638997438796218412) (lf 125907571875973) (lf 125907571875973)) (node (lf 15101305049) (lf 119860995244116) (lf 15101305049) (lf 15101305049)) (node (lf 3277079) (lf 972878683709308936) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1335435) (lf 3244383) (lf 1044957169273520148) (lf 1335435)) (node (lf 33538393350157) (lf 109961632350236) (lf 33538393350157) (lf 33538393350157)) (node (lf 15906480325) (lf 954873077803057210) (lf 15906480325) (lf 15906480325)) (node (lf 109412288167125515646877738) (lf 1130512367248523272) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 774704907278172292) (lf 10470088732) (lf 7969885243834116915238) (lf 774704907278172292)) (node (lf 1507476) (lf 963875879145439272) (lf 1507476) (lf 1507476)) (node (lf 122610110881943) (lf 7896161332227578953792) (lf 122610110881943) (lf 122610110881943)) (node (lf 9445818464107210014896) (lf 138000520839204) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 12416376981) (lf 1008916276754251848) (lf 12416376981) (lf 12416376981)) (node (lf 175926223028284) (lf 7379562415175108132908) (lf 175926223028284) (lf 175926223028284)) (node (lf 6241869909) (lf 126457259802696) (lf 6241869909) (lf 6241869909)) (node (lf 2105565) (lf 1130522267282505802) (lf 2105565) (lf 2105565))) (node (node (lf 15100797085) (lf 864776894657396764) (lf 15100797085) (lf 15100797085)) (node (lf 98531217821732469624815622) (lf 7822284278442500816950) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15504007331) (lf 131955623329876) (lf 15504007331) (lf 15504007331)) (node (lf 3522857) (lf 5534689831825006821388) (lf 3522857) (lf 3522857)))) (node (node (node (lf 4630814725) (lf 3359079) (lf 7305793441184017317910) (lf 4630814725)) (node (lf 7449485359) (lf 8855392004271011168284) (lf 7449485359) (lf 7449485359)) (node (lf 131956429390024) (lf 981901273039798330) (lf 131956429390024) (lf 131956429390024)) (node (lf 7315693645) (lf 1130496974353940492) (lf 7315693645) (lf 7315693645))) (node (node (lf 1433759) (lf 864785695783780396) (lf 127555698294832) (lf 1433759)) (node (lf 7010591510958326464662) (lf 963886874261880872) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 66526963769431) (lf 8412697187890150195264) (lf 66526963769431) (lf 66526963769431)) (node (lf 1859795) (lf 1130522264866586662) (lf 1859795) (lf 1859795))) (node (node (lf 50029725442067) (lf 981901276328181844) (lf 50029725442067) (lf 50029725442067)) (node (lf 5570650179) (lf 109962706092076) (lf 5570650179) (lf 5570650179)) (node (lf 14832804045) (lf 8412679180088710447180) (lf 14832804045) (lf 14832804045)) (node (lf 3293443) (lf 828743704423596040) (lf 3293443) (lf 3293443))) (node (node (lf 15235080355) (lf 8633850931400998748188) (lf 15235080355) (lf 15235080355)) (node (lf 48933166948361) (lf 7896125297933001785398) (lf 48933166948361) (lf 48933166948361)) (node (lf 1892455) (lf 123159932829786) (lf 1892455) (lf 1892455)) (node (lf 3473723) (lf 6272586616372495335436) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1630343) (lf 3391859) (lf 855777391849848868) (lf 1630343)) (node (lf 16040583343) (lf 8855446047466539712540) (lf 16040583343) (lf 16040583343)) (node (lf 14430134467) (lf 14630469690) (lf 14430134467) (lf 14430134467)) (node (lf 61030076833871) (lf 1130514567077117972) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 14161240211) (lf 918834388870463542) (lf 909835988728627270) (lf 14161240211)) (node (lf 34638710399003) (lf 1117015860944044072) (lf 34638710399003) (lf 34638710399003)) (node (lf 123709622493385) (lf 9150666030031676768320) (lf 123709622493385) (lf 123709622493385)) (node (lf 16712130743) (lf 1130511270421233712) (lf 16712130743) (lf 16712130743))) (node (node (lf 1286173) (lf 1080981567373705302) (lf 1286173) (lf 1286173)) (node (lf 55531042086981) (lf 8265105209906579554348) (lf 55531042086981) (lf 55531042086981)) (node (lf 123160269373598) (lf 125358016593996) (lf 123160269373598) (lf 123160269373598)) (node (lf 3244301) (lf 828747002958528520) (lf 3244301) (lf 3244301))) (node (node (lf 1035923583015338118) (lf 900805692213379100) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 15638012041) (lf 8412679167994082541622) (lf 15638012041) (lf 15638012041)) (node (lf 9076870068535266394310) (lf 131956428636256) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3227973) (lf 972878683977744396) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 548899) (lf 3342675) (lf 127555698065428) (lf 548899)) (node (lf 1053936882281627786) (lf 8633941003393546321948) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 42336231399437) (lf 900825483422728250) (lf 42336231399437) (lf 42336231399437)) (node (lf 1117024664621449416) (lf 138003608412254) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 24740152582149) (lf 3383707) (lf 7969786164642314584102) (lf 24740152582149)) (node (lf 3959873587) (lf 954863182198259752) (lf 3959873587) (lf 3959873587)) (node (lf 972894631594852500) (lf 8486403099391829803072) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 16175194345) (lf 138001058578458) (lf 16175194345) (lf 16175194345))) (node (node (lf 1237015) (lf 1105978) (lf 8191327254005001420868) (lf 1237015)) (node (lf 11732417495893667069982) (lf 900814488306401324) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 104576584816600607743361050) (lf 117661166649416) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 2056411) (lf 1130525565012131902) (lf 2056411) (lf 2056411))) (node (node (lf 6375858207) (lf 15436144742) (lf 6375858207) (lf 6375858207)) (node (lf 125908377182341) (lf 136350985551916) (lf 125908377182341) (lf 125908377182341)) (node (lf 17248821465) (lf 8855446078252865290324) (lf 17248821465) (lf 17248821465)) (node (lf 3195163) (lf 7969849198544423469064) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1597603) (lf 3375457) (lf 7305658333195195957270) (lf 1597603)) (node (lf 90673421238059478307602444) (lf 8265060165114212745244) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 121509793800333) (lf 1080973869248479290) (lf 121509793800333) (lf 121509793800333)) (node (lf 9224444023324234498218) (lf 138004279656456) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 7527046286980775231620) (lf 109960491499560) (lf 7969786166841337839658) (lf 7527046286980775231620)) (node (lf 30239992635415) (lf 1035933474257109032) (lf 30239992635415) (lf 30239992635415)) (node (lf 135804116066455) (lf 8486457142587358347328) (lf 135804116066455) (lf 135804116066455)) (node (lf 1007715) (lf 138002265882660) (lf 1007715) (lf 1007715))) (node (node (lf 12416376969) (lf 1053952273296474184) (lf 12416376969) (lf 12416376969)) (node (lf 12953575601) (lf 8043645201829859950636) (lf 12953575601) (lf 12953575601)) (node (lf 6510321741) (lf 136352864600136) (lf 6510321741) (lf 6510321741)) (node (lf 17249018081) (lf 1130525566756962392) (lf 17249018081) (lf 17249018081))) (node (node (lf 1843357) (lf 1008892084880736284) (lf 1843357) (lf 1843357)) (node (lf 127007083520195) (lf 8486367065097252634678) (lf 127007083520195) (lf 127007083520195)) (node (lf 59930162520133) (lf 8412724221582542372950) (lf 59930162520133) (lf 59930162520133)) (node (lf 3260715) (lf 6272559594774731063308) (lf 3260715) (lf 3260715)))) (node (node (node (lf 10000375941) (lf 3457387) (lf 1044953870872805398) (lf 10000375941)) (node (lf 4228243495) (lf 8265105201110486532124) (lf 4228243495) (lf 4228243495)) (node (lf 16107962568) (lf 1053958868151468090) (lf 16107962568) (lf 16107962568)) (node (lf 15906726117) (lf 101164466003980) (lf 15906726117) (lf 15906726117))) (node (node (lf 3288473609) (lf 954857688331354156) (lf 8191246178216592326704) (lf 3288473609)) (node (lf 9076653869361651826838) (lf 1053958868151468072) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 66526426865737) (lf 8486511185782886891584) (lf 66526426865737) (lf 66526426865737)) (node (lf 991349) (lf 1130500274902138922) (lf 991349) (lf 991349))) (node (node (lf 85231410240267290920763402) (lf 1035944471588290644) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 14161584323) (lf 8412634126500250615852) (lf 14161584323) (lf 14161584323)) (node (lf 1826911) (lf 8412697194487219961932) (lf 1826911) (lf 1826911)) (node (lf 3482023) (lf 8191020976244990836744) (lf 3482023) (lf 3482023))) (node (node (lf 55528088969251) (lf 819740897981153308) (lf 55528088969251) (lf 55528088969251)) (node (lf 128106595147973) (lf 8486421108292781178934) (lf 128106595147973) (lf 128106595147973)) (node (lf 61029808136231) (lf 126458467762266) (lf 61029808136231) (lf 61029808136231)) (node (lf 3277119) (lf 882782497342259212) (lf 3277119) (lf 3277119)))) (node (node (node (lf 9740205138888510980100) (lf 3375481) (lf 891809487940616228) (lf 9740205138888510980100)) (node (lf 62125695672361) (lf 128653330300956) (lf 62125695672361) (lf 62125695672361)) (node (lf 1744981) (lf 15033172026) (lf 1744981) (lf 1744981)) (node (lf 13503521126143398363182) (lf 1130494776001740822) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 10182981046450943836164) (lf 963870385144250422) (lf 1071965575314260038) (lf 10182981046450943836164)) (node (lf 94905178124558541550665754) (lf 15301640232) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16711885013) (lf 7896125307828606435400) (lf 16711885013) (lf 16711885013)) (node (lf 2039929) (lf 1130525564072607792) (lf 2039929) (lf 2039929))) (node (node (lf 10478164998020038606868) (lf 1026940571136852058) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 97926681115943859833552900) (lf 119858310889516) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1585320401457348696) (lf 128656551526476) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3244303) (lf 891787497707962376) (lf 3244303) (lf 3244303))) (node (node (lf 26940786663461) (lf 981870486714007580) (lf 26940786663461) (lf 26940786663461)) (node (lf 58829979639883) (lf 117659958689846) (lf 58829979639883) (lf 58829979639883)) (node (lf 9076870068535266164902) (lf 9150639028225121796196) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3211591) (lf 1044943974596919308) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1204357) (lf 3359063) (lf 1044942875622146068) (lf 1204357)) (node (lf 33538393350187) (lf 7527172387765978988572) (lf 33538393350187) (lf 33538393350187)) (node (lf 100344827939107644646129676) (lf 1008911876090232890) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 59930565173291) (lf 1130485978969063432) (lf 59930565173291) (lf 59930565173291))) (node (node (lf 81000833945388945089052676) (lf 864776899690758172) (lf 909828290939273254) (lf 81000833945388945089052676)) (node (lf 1466515) (lf 105557411708968) (lf 1466515) (lf 1466515)) (node (lf 52232775721031) (lf 7896125303430559924288) (lf 52232775721031) (lf 52232775721031)) (node (lf 16175194289) (lf 1130514567479771162) (lf 16175194289) (lf 16175194289))) (node (node (lf 10256777044239291965446) (lf 954868683447631936) (lf 7969903275824812474438) (lf 10256777044239291965446)) (node (lf 105565935550622) (lf 981879282807029804) (lf 105565935550622) (lf 105565935550622)) (node (lf 122610245001371) (lf 9150566955237920948296) (lf 122610245001371) (lf 122610245001371)) (node (lf 893021) (lf 1130522266879852612) (lf 893021) (lf 893021))) (node (node (lf 1826975) (lf 15704612970) (lf 1826975) (lf 1826975)) (node (lf 8412670170696942895236) (lf 954863182198292534) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7181475939) (lf 8855464092651374805076) (lf 7181475939) (lf 7181475939)) (node (lf 3490077) (lf 7453376393276635529224) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1409359877) (lf 3490145) (lf 882806692101259286) (lf 1409359877)) (node (lf 129754184655018) (lf 9150503880653881835548) (lf 129754184655018) (lf 129754184655018)) (node (lf 7449731147) (lf 963882476215304250) (lf 7449731147) (lf 7449731147)) (node (lf 1941613) (lf 1130484879725854732) (lf 1941613) (lf 1941613))) (node (node (lf 385055) (lf 119855827861544) (lf 127555698245674) (lf 385055)) (node (lf 65424633159703) (lf 954873077803057192) (lf 65424633159703) (lf 65424633159703)) (node (lf 9076770979996205891734) (lf 116561118134336) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 111830139851395718072385586) (lf 1130500274633703462) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1777813) (lf 963882479503720524) (lf 1777813) (lf 1777813)) (node (lf 17248559289) (lf 8633941012189639344172) (lf 17248559289) (lf 17248559289)) (node (lf 6241755165) (lf 8412670172889455689804) (lf 6241755165) (lf 6241755165)) (node (lf 17248821441) (lf 138004683096174) (lf 17248821441) (lf 17248821441))) (node (node (lf 1335331) (lf 7084324429206577840156) (lf 1335331) (lf 1335331)) (node (lf 1035937878814244998) (lf 7896107283534492270646) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 107598678076771388835266596) (lf 9150593984532266614870) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3522861) (lf 7231790286609372577804) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1105927) (lf 3342703) (lf 7969759136447480545306) (lf 1105927)) (node (lf 11879702695) (lf 117658213859356) (lf 11879702695) (lf 11879702695)) (node (lf 5704933395) (lf 981902372551442490) (lf 5704933395) (lf 5704933395)) (node (lf 16175177933) (lf 1130514566540247052) (lf 16175177933) (lf 16175177933))) (node (node (lf 5570207763) (lf 1026915282369413164) (lf 972881985465417790) (lf 5570207763)) (node (lf 16711622839) (lf 1008923970718318632) (lf 16711622839) (lf 16711622839)) (node (lf 123709622509781) (lf 123158187999296) (lf 123709622509781) (lf 123709622509781)) (node (lf 8121147495) (lf 1130512369530224682) (lf 8121147495) (lf 8121147495))) (node (node (lf 120407194837147) (lf 14228185172) (lf 120407194837147) (lf 120407194837147)) (node (lf 15235342531) (lf 112161729380396) (lf 15235342531) (lf 15235342531)) (node (lf 105784551419033653416149022) (lf 8486511192379956658252) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3178761) (lf 6124994647185017716744) (lf 3178761) (lf 3178761))) (node (node (lf 56628540153895) (lf 7822239228152575868956) (lf 56628540153895) (lf 56628540153895)) (node (lf 13490512009) (lf 8265096208204882935862) (lf 13490512009) (lf 13490512009)) (node (lf 128108608643271) (lf 8634103170363527299168) (lf 128108608643271) (lf 128108608643271)) (node (lf 3408193) (lf 828755799320117260) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13490004101) (lf 3473785) (lf 108863999754276) (lf 13490004101)) (node (lf 91880723694654925561987088) (lf 864785690750451752) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 102762974726248130400632900) (lf 1053968763756265530) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 131407411994799) (lf 1130507970141470742) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 10537312403) (lf 1116992772206690358) (lf 1071978769453793374) (lf 10537312403)) (node (lf 4094124061) (lf 1117024657037197352) (lf 4094124061) (lf 4094124061)) (node (lf 9150593986187843240136) (lf 8633995070778330677320) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 206716307144792) (lf 104465953677374) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 10537361549) (lf 14630871130) (lf 10537361549) (lf 10537361549)) (node (lf 117111747289283) (lf 8855446056262632734764) (lf 117111747289283) (lf 117111747289283)) (node (lf 193520556802136) (lf 8265105231896812109908) (lf 193520556802136) (lf 193520556802136)) (node (lf 3178773) (lf 7969741112153366380552) (lf 3178773) (lf 3178773))) (node (node (lf 1333091880732508196) (lf 1053928081825677340) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 99740291233317385855918090) (lf 119858981978166) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 128108608659657) (lf 136354743648356) (lf 128108608659657) (lf 128108608659657)) (node (lf 3342663) (lf 7231817312605183361044) (lf 3342663) (lf 3342663)))))) (node (node (node (node (node (lf 548869) (lf 3293515) (lf 7231889370199221420052) (lf 548869)) (node (lf 90068884478223274941366282) (lf 7527136358968959959068) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 129207314768067) (lf 123157516910646) (lf 129207314768067) (lf 129207314768067)) (node (lf 132506789388489) (lf 136355146301546) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 352267) (lf 3375485) (lf 882809985133166628) (lf 352267)) (node (lf 132503030849709) (lf 1008900880973791272) (lf 132503030849709) (lf 132503030849709)) (node (lf 117112149942421) (lf 16107044922) (lf 117112149942421) (lf 117112149942421)) (node (lf 131407344877742) (lf 138004279771158) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1220741) (lf 105562444922938) (lf 8191246185913173721150) (lf 1220741)) (node (lf 35738356244535) (lf 7527091331768779194412) (lf 35738356244535) (lf 35738356244535)) (node (lf 51133398212635) (lf 8265096218100487585864) (lf 51133398212635) (lf 51133398212635)) (node (lf 1121531562716496056) (lf 15570763899) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 990878240020267148) (lf 15033491552) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 112713432342661) (lf 125355869110316) (lf 112713432342661) (lf 112713432342661)) (node (lf 1843423) (lf 117661971955796) (lf 1843423) (lf 1843423)) (node (lf 3162391) (lf 882806691161735176) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1335431) (lf 3440987) (lf 1044946174157078548) (lf 1335431)) (node (lf 59926403964941) (lf 8412616103305648078876) (lf 59926403964941) (lf 59926403964941)) (node (lf 13758980237) (lf 1116998268757737530) (lf 13758980237) (lf 13758980237)) (node (lf 58830516477995) (lf 138001058430984) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 112710479093893) (lf 1008892087766876188) (lf 7969849215037097885734) (lf 112710479093893)) (node (lf 12349489300) (lf 475176) (lf 12349489300) (lf 12349489300)) (node (lf 65427317907479) (lf 8633995066380284166208) (lf 65427317907479) (lf 65427317907479)) (node (lf 141303419314353) (lf 137999849668644) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 118209782145171) (lf 1053947875249963072) (lf 1044953874362466378) (lf 118209782145171)) (node (lf 35738356260913) (lf 1080958476085575724) (lf 35738356260913) (lf 35738356260913)) (node (lf 9224371956382669815962) (lf 8855464086054305038408) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2056429) (lf 1130525565549002822) (lf 2056429) (lf 2056429))) (node (node (lf 14966579351) (lf 774704900767809564) (lf 14966579351) (lf 14966579351)) (node (lf 56630687899719) (lf 12214288438) (lf 56630687899719) (lf 56630687899719)) (node (lf 15369789603) (lf 9150639019429028773972) (lf 15369789603) (lf 15369789603)) (node (lf 3260711) (lf 8191327221019652587528) (lf 3260711) (lf 3260711)))) (node (node (node (lf 4630618117) (lf 3457381) (lf 7305766419586253045782) (lf 4630618117)) (node (lf 3288719403) (lf 8412670146501176623132) (lf 3288719403) (lf 3288719403)) (node (lf 16174915785) (lf 1080976068271767610) (lf 16174915785) (lf 16174915785)) (node (lf 7584194661) (lf 747674512212148236) (lf 7584194661) (lf 7584194661))) (node (node (lf 1433739) (lf 136348502523944) (lf 891813893100847152) (lf 1433739)) (node (lf 105015777091735) (lf 1026932871938015272) (lf 105015777091735) (lf 105015777091735)) (node (lf 48934106603593) (lf 8855401031261475225664) (lf 48934106603593) (lf 48934106603593)) (node (lf 2056419) (lf 1130511269750145062) (lf 2056419) (lf 2056419))) (node (node (lf 14564139145) (lf 13691314252) (lf 14564139145) (lf 14564139145)) (node (lf 5033730115) (lf 8265042159511796252716) (lf 5033730115) (lf 5033730115)) (node (lf 15101305045) (lf 116561923440716) (lf 15101305045) (lf 15101305045)) (node (lf 3252619) (lf 5534689829625983565832) (lf 3252619) (lf 3252619))) (node (node (lf 6644097059) (lf 8264916049926136627228) (lf 6644097059) (lf 6644097059)) (node (lf 48933166964805) (lf 9150485880549023481910) (lf 48933166964805) (lf 48933166964805)) (node (lf 127558718603460) (lf 128657222615126) (lf 127558718603460) (lf 127558718603460)) (node (lf 3359035) (lf 1044916486805815308) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1122439) (lf 3482023) (lf 101166210138148) (lf 1122439)) (node (lf 16040452267) (lf 8412724189696705167388) (lf 16040452267) (lf 16040452267)) (node (lf 14295916739) (lf 14362001466) (lf 14295916739) (lf 14295916739)) (node (lf 1957999) (lf 1130496974890811412) (lf 1957999) (lf 1957999))) (node (node (lf 10403111059) (lf 100059450884103) (lf 999906881764573252) (lf 10403111059)) (node (lf 16711688377) (lf 1053962166686400552) (lf 16711688377) (lf 16711688377)) (node (lf 136903762043081) (lf 126456722931776) (lf 136903762043081) (lf 136903762043081)) (node (lf 7986667575) (lf 1130534359763107882) (lf 7986667575) (lf 7986667575))) (node (node (lf 981871590655615114) (lf 1035945571099918422) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 46734412161093) (lf 8634031084182186917932) (lf 46734412161093) (lf 46734412161093)) (node (lf 122610245099679) (lf 8634103159368411021388) (lf 122610245099679) (lf 122610245099679)) (node (lf 3326217) (lf 7969669054559328321544) (lf 3326217) (lf 3326217))) (node (node (lf 88859811120685952352403462) (lf 8855256896282189807644) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13490495625) (lf 116560447045686) (lf 13490495625) (lf 13490495625)) (node (lf 135805324288199) (lf 8855491120846208843872) (lf 135805324288199) (lf 135805324288199)) (node (lf 3547567) (lf 7010555458514021908492) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 548875) (lf 3457357) (lf 882806691967041556) (lf 548875)) (node (lf 783720904639398026) (lf 8265006121918684200988) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 8634058123378647646346) (lf 128655075131446) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1080992019110461640) (lf 138000118751274) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 1400971) (lf 3473789) (lf 7010528451209908797478) (lf 1400971)) (node (lf 131954281685166) (lf 1116987273641295912) (lf 131954281685166) (lf 131954281685166)) (node (lf 121510330671253) (lf 7896107289032050409536) (lf 121510330671253) (lf 121510330671253)) (node (lf 1657386792662171696) (lf 765696606900404250) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 117108525670533) (lf 119856096297018) (lf 7969885260326791331908) (lf 117108525670533)) (node (lf 34638576148511) (lf 9150404810258172526636) (lf 34638576148511) (lf 34638576148511)) (node (lf 50033349713947) (lf 8265105225299742343240) (lf 50033349713947) (lf 50033349713947)) (node (lf 1007707) (lf 1130512370872401982) (lf 1007707) (lf 1007707))) (node (node (lf 6375596059) (lf 15301959780) (lf 6375596059) (lf 6375596059)) (node (lf 125908377247941) (lf 128654404042796) (lf 125908377247941) (lf 125908377247941)) (node (lf 1843421) (lf 8412724220483030745172) (lf 1843421) (lf 1843421)) (node (lf 3293463) (lf 999900281473581064) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1597579) (lf 3277151) (lf 1071984264596013076) (lf 1597579)) (node (lf 90673421238059478307651620) (lf 7822338307344378200092) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 13758931085) (lf 981894675969933370) (lf 13758931085) (lf 13758931085)) (node (lf 131407411765419) (lf 1130514566271811592) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 918820095354028164) (lf 10470121500) (lf 1044943976341749798) (lf 918820095354028164)) (node (lf 1499191) (lf 981890277923356712) (lf 1499191) (lf 1499191)) (node (lf 119311441649815) (lf 8043735284817523802176) (lf 119311441649815) (lf 119311441649815)) (node (lf 1007735) (lf 16845832228) (lf 1007735) (lf 1007735))) (node (node (lf 1237129) (lf 1008916277022687304) (lf 1237129) (lf 1237129)) (node (lf 175926223011888) (lf 7527136367765052981292) (lf 175926223011888) (lf 175926223011888)) (node (lf 6241869901) (lf 128656283091016) (lf 6241869901) (lf 6241869901)) (node (lf 1941725) (lf 1130525565817438282) (lf 1941725) (lf 1941725))) (node (node (lf 1581215) (lf 918820090991149084) (lf 1581215) (lf 1581215)) (node (lf 98531217821735768226848774) (lf 7896071254737473241142) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15772442819) (lf 136353669906516) (lf 15772442819) (lf 15772442819)) (node (lf 3162411) (lf 5682263784414951669772) (lf 3162411) (lf 3162411)))) (node (node (node (lf 9463472261) (lf 3457383) (lf 7969876227838769135638) (lf 9463472261)) (node (lf 3154468903) (lf 9150539909450900865052) (lf 3154468903) (lf 3154468903)) (node (lf 15034056904) (lf 1008922871206674490) (lf 15034056904) (lf 15034056904)) (node (lf 7315693613) (lf 792710508083281932) (lf 7315693613) (lf 7315693613))) (node (node (lf 95668115947654) (lf 900814492802809900) (lf 7305793455477668479024) (lf 95668115947654)) (node (lf 9076653869361651925158) (lf 981901273039798312) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 66526426882121) (lf 8634058116775067467840) (lf 66526426882121) (lf 66526426882121)) (node (lf 1859763) (lf 1130525563401519142) (lf 1859763) (lf 1859763))) (node (node (lf 50031738724379) (lf 1008922873824018516) (lf 50031738724379) (lf 50031738724379)) (node (lf 6644392003) (lf 7822338316140471222316) (lf 6644392003) (lf 6644392003)) (node (lf 14832803997) (lf 8855401037858544992332) (lf 14832803997) (lf 14832803997)) (node (lf 3318163) (lf 7231790284410349322248) (lf 3318163) (lf 3318163))) (node (node (lf 12013887651) (lf 8855211860285916020764) (lf 12013887651) (lf 12013887651)) (node (lf 12101460469257547055112) (lf 8043699250522946633782) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 61029808365607) (lf 8634103167064992415834) (lf 61029808365607) (lf 61029808365607)) (node (lf 3506491) (lf 828747003226963980) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1122313) (lf 3473779) (lf 972870983906312228) (lf 1122313)) (node (lf 8781505959783715651750) (lf 123155772080156) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14430134419) (lf 1026943867054456890) (lf 14430134419) (lf 14430134419)) (node (lf 61030076833839) (lf 1130534358286712852) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 7748434236364146507923) (lf 954863185621057590) (lf 972886383511928902) (lf 7748434236364146507923)) (node (lf 34638576115739) (lf 15033172008) (lf 34638576115739) (lf 34638576115739)) (node (lf 136904298930389) (lf 131954281152576) (lf 136904298930389) (lf 136904298930389)) (node (lf 16577781975) (lf 1130512369932877872) (lf 16577781975) (lf 16577781975))) (node (node (lf 15944730714125) (lf 1117010364392734806) (lf 15944730714125) (lf 15944730714125)) (node (lf 97926090784102505085681668) (lf 117659287601196) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 123160269340830) (lf 126457528238156) (lf 123160269340830) (lf 123160269340830)) (node (lf 3260685) (lf 7305604282303086018568) (lf 3260685) (lf 3260685))) (node (node (lf 1035927981061849222) (lf 918820090991296540) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1663051) (lf 8486466144289054965814) (lf 1663051) (lf 1663051)) (node (lf 9076870068535266394278) (lf 136354475212896) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3260741) (lf 127555697999884) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391829) (lf 7305766418486741418004) (lf 77978150488493595035746308)) (node (lf 1053937981793255562) (lf 8855301932278463594524) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 59928551661581) (lf 918839882200645690) (lf 59928551661581) (lf 59928551661581)) (node (lf 1925227) (lf 630578722877046792) (lf 1925227) (lf 1925227))) (node (node (lf 24740957921293) (lf 774704907143184412) (lf 855785095410728998) (lf 24740957921293)) (node (lf 3691405331) (lf 1008906378532012072) (lf 3691405331) (lf 3691405331)) (node (lf 990909030104334484) (lf 9150485886046581620800) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 132507192074417) (lf 1130507970409906202) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10256632915856606773254) (lf 1138746) (lf 1044953873959813188) (lf 10256632915856606773254)) (node (lf 11732412989545260630046) (lf 918828887084318764) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 121510733373595) (lf 8412697192288196706376) (lf 121510733373595) (lf 121510733373595)) (node (lf 1007725) (lf 138004280098878) (lf 1007725) (lf 1007725))) (node (node (lf 1302683) (lf 15435874315) (lf 1302683) (lf 1302683)) (node (lf 8412670172896167502018) (lf 864791188308705334) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 2105569) (lf 9150593983432754987092) (lf 2105569) (lf 2105569)) (node (lf 3244315) (lf 7305793433487435923464) (lf 3244315) (lf 3244315)))) (node (node (node (lf 7158066364012550996100) (lf 3408225) (lf 828755799991205910) (lf 7158066364012550996100)) (node (lf 97318390292621) (lf 8412634117704157593628) (lf 97318390292621) (lf 97318390292621)) (node (lf 8707854107422429315212) (lf 1117002666804314170) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9224444023324234301610) (lf 1130534357481406472) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 253969) (lf 112159246352424) (lf 882806693443436586) (lf 253969)) (node (lf 34638307581975) (lf 1116998268757737512) (lf 34638307581975) (lf 34638307581975)) (node (lf 9076798002144061571270) (lf 8634031095177303195712) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1007699) (lf 138003608223780) (lf 1007699) (lf 1007699))) (node (node (lf 14564139159) (lf 1117002667811340360) (lf 14564139159) (lf 14564139159)) (node (lf 17248559295) (lf 8265006130714777223212) (lf 17248559295) (lf 17248559295)) (node (lf 6510321693) (lf 7896161338824648720460) (lf 6510321693) (lf 6510321693)) (node (lf 17249018049) (lf 1130534362850115672) (lf 17249018049) (lf 17249018049))) (node (node (lf 15101075613) (lf 10469310492) (lf 15101075613) (lf 15101075613)) (node (lf 127008023060679) (lf 105565330604086) (lf 127008023060679) (lf 127008023060679)) (node (lf 13134604257418382426180) (lf 8486511197877514797142) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3309867) (lf 6493920523659648335884) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13221601413) (lf 3162479) (lf 972862187813240858) (lf 13221601413)) (node (lf 7449468967) (lf 8412679153700431380508) (lf 7449468967) (lf 7449468967)) (node (lf 1728595) (lf 1080980466318344250) (lf 1728595) (lf 1728595)) (node (lf 15906726093) (lf 138001058463756) (lf 15906726093) (lf 15906726093))) (node (node (lf 1204243) (lf 963864887317676076) (lf 1044943977012838448) (lf 1204243)) (node (lf 9076653868811560468630) (lf 1080980466318344232) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526963769417) (lf 8634085138372831739968) (lf 66526963769417) (lf 66526963769417)) (node (lf 958565) (lf 138001058709546) (lf 958565) (lf 958565))) (node (node (lf 85232590831888008332066826) (lf 1053958870366240852) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 15235326147) (lf 8633995055385167888428) (lf 15235326147) (lf 15235326147)) (node (lf 53332690034775) (lf 8634058123372137234508) (lf 53332690034775) (lf 53332690034775)) (node (lf 3514795) (lf 1044916486537379848) (lf 3514795) (lf 3514795))) (node (node (lf 55528357437477) (lf 7084369465202851627036) (lf 55528357437477) (lf 55528357437477)) (node (lf 110514274869385) (lf 8855355989767643299894) (lf 110514274869385) (lf 110514274869385)) (node (lf 13208400242012121219142) (lf 128657491050586) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3309887) (lf 972854491231846412) (lf 3309887) (lf 3309887)))) (node (node (node (lf 79791760605864921497911300) (lf 3408249) (lf 972874282441244708) (lf 79791760605864921497911300)) (node (lf 62126769446957) (lf 131951865233436) (lf 62126769446957) (lf 62126769446957)) (node (lf 51132995625029) (lf 1053967664244621370) (lf 51132995625029) (lf 51132995625029)) (node (lf 13503516619794991923246) (lf 1130496975025029142) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1243039678052057092) (lf 981884783653765174) (lf 127556906319946) (lf 1243039678052057092)) (node (lf 94905178115550791936065562) (lf 15435874344) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 15101272265) (lf 8043699260418551283784) (lf 15101272265) (lf 15101272265)) (node (lf 1693419988264583256) (lf 138004279984176) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 10478164998020038606860) (lf 1035947770391609434) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 112713432342723) (lf 8412724198492798189612) (lf 112713432342723) (lf 112713432342723)) (node (lf 1585320401457348696) (lf 9150666036628746534988) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3260687) (lf 972852292208590856) (lf 3260687) (lf 3260687))) (node (node (lf 22542605918217) (lf 1008892084880883740) (lf 22542605918217) (lf 22542605918217)) (node (lf 58829979607107) (lf 8265123229802647207990) (lf 58829979607107) (lf 58829979607107)) (node (lf 9076870067985174806694) (lf 128658162139236) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3227975) (lf 1044953870201716748) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1335429) (lf 3178841) (lf 8781532965983954173972) (lf 1335429)) (node (lf 26941055131661) (lf 7822320292945868685340) (lf 26941055131661) (lf 26941055131661)) (node (lf 12249124504285601103884) (lf 1026926274868150330) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 59930564976683) (lf 1130488177992351752) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 81000834017446539126980612) (lf 954848888546885639) (lf 972878685722574886) (lf 81000834017446539126980612)) (node (lf 12282388643) (lf 116553870164008) (lf 12282388643) (lf 12282388643)) (node (lf 52232775720983) (lf 8043699256020504772672) (lf 52232775720983) (lf 52232775720983)) (node (lf 16175177961) (lf 1130522264061280282) (lf 16175177961) (lf 16175177961))) (node (node (lf 84023517546408279781031942) (lf 963875882433953856) (lf 1044946177512521798) (lf 84023517546408279781031942)) (node (lf 105565935485086) (lf 1008900880973905964) (lf 105565935485086) (lf 105565935485086)) (node (lf 9224371956933029675210) (lf 119860189937736) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 892989) (lf 1130525565414785092) (lf 892989) (lf 892989))) (node (node (lf 10671579287) (lf 16107233392) (lf 10671579287) (lf 10671579287)) (node (lf 8412670172895966150788) (lf 981884780365168694) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7181492323) (lf 9150611997831264501844) (lf 7181492323) (lf 7181492323)) (node (lf 3522845) (lf 7969885227341442498568) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2483101701) (lf 3514795) (lf 891813891356016662) (lf 2483101701)) (node (lf 1062946280693907596) (lf 112160655638556) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 6375989319) (lf 1008918473160097850) (lf 6375989319) (lf 6375989319)) (node (lf 7584194667) (lf 1130485979237498892) (lf 7584194667) (lf 7584194667))) (node (node (lf 647199) (lf 123154362794024) (lf 8191210146121038413866) (lf 647199)) (node (lf 11437512784544503578662) (lf 1026930672914726952) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 9076798002144061472918) (lf 8043744292016778559552) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2056439) (lf 101166210785318) (lf 2056439) (lf 2056439))) (node (node (lf 14564139157) (lf 1008918476045942860) (lf 14564139157) (lf 14564139157)) (node (lf 17248559281) (lf 8855301941074556616748) (lf 17248559281) (lf 17248559281)) (node (lf 15101305051) (lf 8486457149184428113996) (lf 15101305051) (lf 15101305051)) (node (lf 1157561459784024256) (lf 5460866824533992112136) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 2617548835) (lf 7379472334386467536924) (lf 2617548835) (lf 2617548835)) (node (lf 8486466154191170060422) (lf 8043681236124437119030) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13134604257418382180388) (lf 123159664394326) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3178801) (lf 7305577262904345001996) (lf 3178801) (lf 3178801)))) (node (node (node (lf 73735) (lf 3375473) (lf 972878684917268506) (lf 73735)) (node (lf 12819243183) (lf 8265123215508996046876) (lf 12819243183) (lf 12819243183)) (node (lf 6107619411) (lf 1008923970718318650) (lf 6107619411) (lf 6107619411)) (node (lf 16175177901) (lf 1130525561656688652) (lf 16175177901) (lf 16175177901))) (node (node (lf 1812127763) (lf 1053936880133685292) (lf 127556101013566) (lf 1812127763)) (node (lf 12953526455) (lf 1117010363385823272) (lf 12953526455) (lf 12953526455)) (node (lf 119311441764553) (lf 8634103152771341254720) (lf 119311441764553) (lf 119311441764553)) (node (lf 8121147479) (lf 1130514568553513002) (lf 8121147479) (lf 8121147479))) (node (node (lf 120407060603027) (lf 14228217940) (lf 120407060603027) (lf 120407060603027)) (node (lf 14161633475) (lf 7896161321232462676012) (lf 14161633475) (lf 14161633475)) (node (lf 12913153249393756454942) (lf 8634085144969901506636) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3211529) (lf 828744803935240200) (lf 3211529) (lf 3211529))) (node (node (lf 56628540137507) (lf 7896026204447548293148) (lf 56628540137507) (lf 56628540137507)) (node (lf 128107668906183) (lf 8412670160794827784246) (lf 128107668906183) (lf 128107668906183)) (node (lf 128108608643239) (lf 8855464099248444571744) (lf 128108608643239) (lf 128108608643239)) (node (lf 3440961) (lf 7231889365801174908940) (lf 3440961) (lf 3440961)))) (node (node (node (lf 109960357789828) (lf 3506553) (lf 118759604551716) (lf 109960357789828)) (node (lf 91882494582086001678942224) (lf 900814488306286632) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 102762974726248130400632852) (lf 15435874362) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 131957436268774) (lf 1130511268676403222) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 117108525670547) (lf 12214255623) (lf 130857454469230) (lf 117108525670547)) (node (lf 4362575917) (lf 16107044904) (lf 4362575917) (lf 4362575917)) (node (lf 1794139) (lf 8855355999663247949896) (lf 1794139) (lf 1794139)) (node (lf 136904835801273) (lf 138001461477438) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 86322065875085) (lf 1026943869671735392) (lf 86322065875085) (lf 86322065875085)) (node (lf 125907840311491) (lf 123156845821996) (lf 125907840311491) (lf 125907840311491)) (node (lf 15101321437) (lf 8412679184486756958292) (lf 15101321437) (lf 15101321437)) (node (lf 3195157) (lf 828759097586614280) (lf 3195157) (lf 3195157))) (node (node (lf 1400875) (lf 1080949679992553500) (lf 1400875) (lf 1400875)) (node (lf 99740291233317385788735498) (lf 8412724203990356328502) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 136905372803303) (lf 131956831289446) (lf 136905372803303) (lf 136905372803303)) (node (lf 3457353) (lf 828753600833699860) (lf 3457353) (lf 3457353)))))))
set_option maxRecDepth 524288 in
private def p36823 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3914726529d8b0212f294dc7150e263b7c8cf8edca4371c4c0e2921b24462bea94cc08f04ca1c4c1098217043206f490d52978e2a1c4c2068e5b082600ec04e528f838a17540f3528990e61e9293fc0d501a6386293bc229043e3aa23b0c8730ec1493638a87131c5e467c71651e980c607e493b4747a3d2488492692890e2a39d43a38193251d49363898081010a021c7468ebb034249323a3d2211cea49fc03091f92522093406187750e8e1e2c199831b055e045a94ac21b1d4d4a4638a9290a5273b2c8cf8ec8a523110c947d1651d9d4a360da856ca51701840619231023d4a2606a81411c4149fe06b80df24fd4a1e38a849b094a15c47675285912a1f1a941c5d51e514a0606a80d323e6386293fd2031d19396e38a87130122467c20684271cb549f63898ceaa4f7127c6d84e458436391293cc713181d49de01e8072a4eb1b2c35f819b240a0b4c19152739d9617547925271910a1daa8eed1dd04fd49be8f98e48a4db0abc8f151f58e2a1c4c7468e9d0baa467c74d51538d7a1c8c8a9886a908316e435e91f5108149ae0438063038a494410387a324d322143d8522fa45e1e92933c06324a1466e7658e2f24a203548cd52658ee2220c3b4522b81a608a413f474f887a110479247418f421ea43a0874f0eba1fec91552638e8e49863ba80c2a4bf030c3b887750e821d1c3ae87f7245748ac03b525d81860eac3ba925b90e61fda92cc7a910621fea92bc06300ca3b2292ac1bd042d494e8f48f04a4a307140f151f381161c5438991f2a49f0d2c25283b0a48f1c54923524da39e0994925c031042d49261328216a48f12cc2b852458e2a1c4c21e844124873bc48cf8eeea48318941a5850d07fd478604691e0a47f467c793523d8e2a110c8b28ee2a477035c06f92031d2148e674d919f1d3948de0398003022d0a0614080c2a46b0244067474b8e96030a919c8730f1548c63c5922f90e61dd23a5c74b0eed0a063bc82810f831d3c3e0522d8316063c742522b800e0eaa004c24d0e2a1c4c13e91df0f7e002403080650e8239dc74087af233e081c3128e82a45302140438e90a44f220c3c351db80e6030c8ed875ca44b129408f52218d96488416282a4a4470804553522184d2066c191521f87a20e6a90ec5cd07614856157832524291d2e3a5878d022d486e12480630186477c3ba83250e8e0c6c3d282af03c147f68fe87a0a433062c08b521782fa482290ac27d23320782909c8830f4148464428794a41f1c9c121520d91061fca905c19b04be0cd418f52098e2a481e0468166a3ab1b2c35f806900d60b4c8ea520583360ccc18f52038342473a900c78d10b21e9a8ffc11700e61e1c8fec8830eb947ee442877ea3f347e41728f0aa3f30c6c16d8f0aa3ef104c1fc51f5912a21aa8f5c713011e47aa8f9c427081947c60488410a3df1d3c3d44851911621428f6c7a901861d3c3bc51e18e2a47828f5c265042547a616391e786660c6a8f2c7470f0203ca8f1c1c503c14786073816aa3bf09f48eec0c30f7e476e4418770a3b31c54389843f0876475e795919f1e65475606480cb0645474e16e870290cb1a3c3aac75510c9474639386c700a617228b4c06d22d1459e0299166a39f1c5418ec08d02d50c6e18e80cd0635473626b91a88f8b0e0c2a684908eb31d643e241cd8396073436947578eae21fa3edc7db0659472e09282d2a3931b7437b4175829e05d28d8d1b10f8d1d4e43c87530fbe0caa8e3c299054d46de3918579236e22228e2c2dd0e09470e376873705c21c128d7c733235d4706390832ca37f049425e475b8eb61f6a8dec463236546ee3ed87c3912a1f0a8dcc2e9054d46de4458836a36b118c27091b38a9e041424948298a861cc23e7c829107e1f3a411c895104546c644a8874a35f17fc38051ad8c161c0240ec895103946ae3639158a3531bdc8d3c575234b21e443d8838a3471b64263845908f946861ac8408a33f02441ac8410a33b1cd4384519b84fe46663d088830f7d465e03683bd0dde0eea8cac7f9232721643c645e7877a17742f386d2a3231b5c2df918f8e46211443d888ca31b01b41dd518b8d821b3425d5189833a15aa8c3c7370e1146163748706a30703240dd518180ce0fb403f517f8cca1cc28bec58708a945ee1479179819a06ea8bbc713190945d6033807e87d3019c1f4807ea2e70ce4147516d84c21a12204c091081112fe35f84bb22d912e625f86c3097145c62cb858f0e6116162c2857f0e6145be717850d1c6545b63898c62a2bf02441a9915ea2d701b41e8916986a20ef28b3c06707ce01fa8b2c19d22c7161c2b6516180ce0f741de515f884210228aec3dd0775456e391832b1112222c3ee51598aa21cc28abc51122ab1c8c4119153912a221a8a8c1c9041d453e36a86f90b72453643b88439116210a8a5c22f0f771c8c3dd8867111d452633291478a921cc28a2c70f0a5e0fcc28a51438a56144a8a0c73505c636ee27c87049b07360c6ca84c91b75360e26684d31b0544fe36a84d70df91bee36a86e10df544f665c82ff16d144ee1808303167d44e650b82ff139d44de2338469006d44d632582770d2144ce3888295060e0be417951318a561c3c2ab845f0a2144be89784cd099e3242897cc8f09ae3302896d12d177a135c5f5512d899a133c5e041fd83ba07f237bc6d50ded) (ReplayFast.packedGroup 6 0x17c38a871304ae110c93e9315259a078c3d488310ef21fec061874d01a23c4472c850d260e333c98ec6251db14b3638a87130baa3c3c557d19f1e221434557527d84ae017c06a80c30ee21dd444188730f7e1e9414181e30cd249f2708c1971d2e021495b8189019a031402f871306724c5406a824912063c6422191df0432084c76c821b1d65240e12480cd0e261a1c34185cd0d12078c8cc8282857b04540cb80cd1206067415e92751d2d0af648183250502045406682bd03f249d41a7d31d1dd50af6066811512064d041408713269e4d2c15e824904ae4cec98a4329877a0f1403b42bda6963bfc15e82b5256e037c02f834f03c61ea441887fb0e9a3c4421d850d06511d3606287150e26467c2088f0f0686129421f83b0869f033406487130b9a1a1c78c85d51e2e3c3c1ed92cd07810d36088849686533844042818900be1c2c3bc874d0f32030c0ab80d502da0c049a28329002e1f741a6834f10db222c43686bca6974adc0c4805f26a24d2c0f05351819a1c4c124825726763baa9a7c115019a49d29a5c7a910621e3c97b5341a4ea3c52481c3250502045436586bf060a0adc16b8903033a2a6c06681f91dea4c6c79c531f833a3a82481d2b1056e4c7c12a934b032e240c24f85571d3e164c60349039206155408a81970312017c38a86bf0e261b245fa84bb0982467c74e843b269e030c9458775002221cc3d2934103c14d3e3898715233e065c06680d501a23a4c72093070b260f6495284550d3a3a929a5d31f174e053c0d589e8850304540cb80cd018a1c5436586bf0e261b247469275033a0b5c7628ecf05023a9c2868ecb233e104476484c1006a129410b8ebb05e2319a753c715263e0c1c6364281833a3b3c94980cd022a49d476281971d1a02140c480c500be1c543898ea71da61a0c344934b1d76085c109803504321044765850d269a0a2475e80d504960a029a6c71519a14d2e066811524ea3b140cb8e8d05e230a4066811524ea3b1412887131d4e3b4c3418689033a3b3c949934b1d7a0ce4761534b832e3a34042818900be035494a82809d4f033408a92751d8a065c7468ea71d760bc40d78c28a66b467c2608c669d4f067476780cd022a49d476282592526065c74680850312031402f87150e26085c1098035043210447538ecb0a1a334476183391d7a035499a5349a5523b429a3c05f03ee00fc0395345818a00e401d80411cb24d1478652b7819a031438981bd038a4ada9a2c42f015d4d0e2e68686a683065c0fb8e8aa67f47cc76f533d84a2091c775533ba58e3c6299cc0cd0e2610e421e8f271e764cde2f58686a66b07ec8ef52ab8bc63b42732c03b007a39249558e64a5271c543899292a6670964773521da5fa3aa20f9c0cd0192031438a87131e22467c2088f0f006a0d0c252921d03e54cc62528c66a65f033406480c500be1c54389919f08223a0401a834306a607cc73f85cd265b0f241d5532b8b9a07b2994c189019a19d418a8689264f0c941475325819a1c4c2f28686a64707dc75651ff80be48dc41887a903c2004400291fea46f017c3b2878f246d4c8622191d8a45f48bc0f2531da63a3c5a98fc71517f94c76066931b8d520a3a98cd3071c7d4c5e38a8713087610fc741919f1d014c5677582b71cf14c4e12f92aea62348cc3cb530fa562308a3dbc8310f6d4c3675282f11dcd1fb643987eca617096c75d53098d2e45ca3fec7d90ff94c1e0458713046e084a982c6970d05499693280c2a6071dcc06153018efe03ca97fced505e23baa97ec08f25b94bee3ef832ea5f31d843b652f781be045a97ac2f104094bce295845f0aae144a978c5571bc54bbe0d0825f063d4bb60cb91cf004a478404686cb0d7e482c16b92eb84ba033a974c08704094b9e17f8273065d059e970808d0f8e1c54365819702ce05ec16d82a6a5cb1c9c389824304824b8e12d8216a5bb1c4c96e47c991161f22970c7c705b63a5296fd20b1d251f7e43c87dea5bb07241318216a5b70f2474c52d98f6e005c418874ca5af09740f552d58df24b4e391887711162222968d23302311f1e3e392cf8d960aaa966c6bf0d9204c40a284baa5931afc36492b5898204cc25b47c78e2a1f1c04680e502f605a23e3c7c725624ad41728e94a58f1a7434147578eae206a95dc1fb1d151f1e3e39176a54f1b2c95347478e8e3af293cc2e50549209644588248f8f1f1c3898ceb05ca1b2c95d8efe8f8f1c2c19282f90636384477f9279052a0bd43e3889510ea4b1c17492c8a59709ec19552c98e26381a963c6e10df11f6e3e388950fb521e643d8878a58b1de406152c39d2e478473e52c181e20a9a95fd1e11d29205e4458816a57b040c15352bb854e480c74a52b988223c4295bc2171db14ac619292b122ed4ad638992b118454956031871323c6078492a8e90a5670cc474a52b18e2649e41838cea8eb70cac3ad87c6a55b023438992aca55f068419152ad842a084c01880cd239d47860cf91e0a557023438a80e502fe05a2954c71304da1a54341477f8efe22143af52a3a5462a42953d203054d4a9674886251d394a8e91092771d8607d4757516fa2de387a91dc71522c948960308ee31dba48ec0c99224a52710fc21d9292858f06941638322a54307ec753520381ca480a94fc7130d0d1ebe44187aea4ef0b6c8f34e45a4ee)) (q (ReplayFast.packedGroup 6 0x62402f91ed01861dcc44287b105e24c9c102821926ad4c9e9828e7f26a60bc40cb828125fa48a4986818900be47b4061877710b21f541d18009019a03240de92fd23da1b1c35f81ed03d617b415786a9264e0c429abd3051cfe4d4c178819705024bf4914930d0312017c8f680c30eee21643ea83a30012033406486c70d7e0a349ab86a90bd94d5e0f8828b055e0c9418853558d92155435f83a309821c546368c670a1a1294741535385024bf40cb935182ce4a9475253378c4a0ffa99ac2ed22a54cce0c48199033a39dc77184a50a1a15828f6c251266539fe9869305032e0a0497e92290312033406480c500be1c5438983ef081a10442108e7f1dce3b6c12c932b018539fe01a930d032e0a0497e922903120334064805f04a2030c8f6932b1d320bc40cc855507461afc36484c1266239fa995c77510e61fdc1a1803500be0f2499583aaa3db065c14092fd24524c340c4805f04a2030c3ba88730fee0334064819d265647b2997ce9900820f2403a5325855e07aa986d305088210fc0ce8f3aa60b4c1400452e18e264b1a96dc49b2577037c08c525f88223b7a0f9c19d03363c52004c281001207cc9108eea83e70a0497e80091daa065c74982f1019a1c5438981f31dde467c77891d91df248763128c84a3b31c4c99b4e8784a20bc4009801502b60fdc10441f3832e0024749828125fa3b5417881f2999f00d40f541f387461afc3648199033a39e426093311de900260cb828125fa48a40c480cd018a017c38a871300121a1c99285cd0bd607cc1258199033a333c061877510e61fdc7948f391d0e493c2528f3107620d0c2084ccf9e5210fc79c44a780be497a0f9c00905024c940cd8f168013065c14092fd2452017c38a871324424cb40f984a705024bf4910932d199e002421e93348013065c14092fd24524884996818900be030c3bb88590faa129c189877111061d740cc8ccf0012487401f81fb00e500260cb828125fa48a40c482f102ce080495d8008999f065c14092fd2452062402f8ee7033a3cec8ec80c30ee2220c3df8eb903f6086c13e44a785024bf4910932d032e48a40c480c500be1c543898ccf094e3a949868199033a3a2479d80df23b2030c3b98775110a21cc3ca87f702b61434799919f08223cac1a18353094a0ea41e48f22894f017c0cb828124424bf49968ccf064e48a40c480c50e2a1c4c97084a70c361894311933501861dd443987f7265e4c7c74e8199233e10447388e9b06860d4c25292db075147b6062805f0e2a1c4c797919f08223c9c1a1835323d94cd638a871308864d42997c2f10e2a31b40cb828125fa48a40c4805f0d7e1c2c38986c901861dcc3ba8777110a21cc42c87950fee1f5418b82af26a606640ce932f01be055429882bb0a16117c99a8f2ea65f0a049978e8285770aec1599152a6a7031438a86c70e4e1c4c36b8e1318f61034208923d86fe1722253d22903121c5435f870b0e261b247488e0f247a06640ce80c31cee3b8c3b987750eee037c442887310b21e543c5882f09463b7c94d919f094a130408f830718cd128e06f850d0c4218640ad81570abe15841778537094e128c8a952e1a452062438a871325c24ac41579353247a06640ce8e771dc6037c94584a51bae143494d535385e245da9a8c441033a48fa9a7d19f1e5d333e97e92290e2a1c4c0f9c19d1d2e3c6476c8f15033239f406f8ccf03124b34061877510e61fdc38a87131e2207cc8cf82af1e1e1294945534b8c4a4ae29a2c27504ee2ae23a7c74f1e5610e479941a79e2a069c73e53418ee2030a99dd1f31e214cb699e824b1db14c669148e91038a1d3291cc7150e2610ec21f9238a62f3bdc2f18eeea60b1c4c06692c6a59b1c54389843b087e3c448cf8f0ea4fb49f412b82591d8949f676982551e3149568f98e60a47f48fc79751eda65a3c7a757c50d1de10ca63ae83289d5b0f0422a86a90bdd38462ea932c869f0ae41589152857b1894635428183320674140819703120334062805f0e2639c473a8e85010a0af498b834f1cee085c01a8e7303ee384474482571d5a1d3406a80d1263239e2756c0c90d7e1b242e685d51d023a1c1e183bd07be12ea708c281032e39c40ce8e850e26033473a8e7303ee4c5c15e80850312017c34386830b9a3aa43a682491c211d368f681e2869f0a040ce8e85262e39d415e81971ce202140c480cd00be1c4c127874d1d121a1c34185cd069e078c3d488310ef2030c754c0d51c231a7473c434f83f239e41a78e868e9b0a0473a819d1d0a4c5c0cb8e710e2a1c4c3a68e83199f1434557c6251bad1d3615e81971ce20214062805f0e2a1c4c8cf84111d020d0c1a985d51cfe01041e483ab0fea22143a1801701b6398c09d8e7a869f03343899304857b03340628713037a071410b8e7685031b2c35f811505020af41a78305056e0b5c3a68ccf056e095406680c500be1c4c5d382f1155e07840de81bf042e3aa2557c189155d333e12a8197031203340629255155f1e9443987d30629240e1788ba68e9b07dc0fc82b71d5a3abc19c8bb6869f0a049a7874d03f23bfc7758339069d1d360cb934f1d2e0a0495b8115019a06749a082bd00be4d2c77f8e110e9a3c64557931501aa240a557c713019a1a0c34387150d8e1afc34b8aaf0be51d360cb8e97010a4adc08a8189019a) (q (ReplayFast.packedGroup 6 0x1034210841101aa0d0c7638f171e43173434a867e8fa738fc133826b04c20914063850d031e008c04287150e2649ec8cf840d23e61084208834325c24cc43e98695088e30e479483c91e411f4e02f87130cfe17347638ec91dde07e43e94ec780be10fc9318ec6a66303540688e529d8f017c3fb87a507560f247638eed038a07e40f152e18a1a063c042805f1cfe3b5494d8ebb1db6034401d843f03f24b8293dc26704d60984122805f1dbe3bc476581f924f61f4e0e287130cfe17340f187a510e6321c3d987d3040a09dc18952e1879202e605c80c2a5b30f2425352d183f21d3279ac7150e263cd2958d20b1de149ee34a8f30a4bf1c4c0478e0f842e009c25fc08f019d008e25f8023019609b47078f148047008c78a92051e09008e38982f11c1e3b8c0138023042d12fe0a78151010a017c25f8e3f048a098413682671d523b649668eeb01a200ec10f9265013538fe00487150e2638fc79ac091082200a40674e3f8e261a0c34a850d1e6112fe28687150e260bc425f8027004600a4065821724bd383e00482f119063b8a6d8c26d019d12fe00482f1097e4c34641c08f04ce033a416c08f0e26099c10b80350e2a104225fc2f10a1a053c0a880850012017c38a8713074610fc1408edf1cfe024420680d10076033c209809d048a4992140c6c70d7e1c4c04792dd04ce069634186870d2a17ca05cc7750ec201da004c713019a065c00480d501a202e47498e4123e64b1c9a940b98012034406a8281019a1c54389819b033a02e472d81a5097e20b46418f151e5e3cec17882bc9907069438a8c8318d9333e24d8118990720b406682810012035405c84bf034a034472d819d0336066438a86bf0e261b241788e7d1e323c443128c83097649ec7894c8383360a0400480d5017220b41788f0f25fa4bfc1ec859308aa1aa478b482d850202e40d2819d03324bf406487151dba39dc771882d1b66127c77083d926720f02416c28100124bf40ce8ee3033239dc06f81a50176062402f849b0ac24b4441644bf8e261a0c8ec869d1ddd069600480d10172396c0ce819b03320a0497e86bf0d924d5c9868e3f05e2069479784bf09763cb424f8c66897f02e400480d501a2396c0d28f251de20f642c984550d523cc20d2c0b9033a0334140800901aa03440d2935f25fa4c340cd935705e2066436586bf0e261b2428686251e4e333c79a84bf035e06c46118c712562133416882e31905333e004819d01aa3bd41ec859308aa1aa479c41a58e26333c34140b9833a066c0cc800901a20a0497e87151c1e02e40d293051b61490679d84a51d1136c636486bf0746130438a87131e2a39f478c8e59094a47cc9208db0834b1b2435f83a309821c549ad40b98d92067435f8199074613040cd800901a20a0497e8e7f1c7e3aa417892d90172069296cd3311d5f47cc72f41a5a6aa3cba05cc28125fa0024068819d1cfe066c75482f1033238fc06f8e0f0172065c914834b0a1a3cec31281a51d6d3aa678a8e590a1a4cea71fd36123e638fa73fcee31c9a143499f4e0f8d92067435f8199074613040cd800901aa0a0497e80cd0e2a1c4c3418ea91c1e1a7497f8ef5094a3172707c00901aa1c4c0668683033a0344667c69d1ca63bd48f98eae89471a7476a41a580be00fc0e092d9041100261408197019a1c5438981a500123a6c8cf91d926a500260d28009032e0a0497e92290312033402f8ccf0332066c0ce935d25c2030c3b98777110a21643ca87b1100620bc9b691d90946055c9b48e7e89471c4c38a936d233e128c707936701be056c1788aaf1e21383e744936b1e31128e38a870b0e26383c76c929b1cee3b8c77380df02b6375c17e84a2a6db3a0476e8f0f26d7037c178815aa6d3055c0ac80df05e239f2003c00700e94d9e73e8e8326cb3a1c99b53638e2a4c161788c6c8ef71dec0614ccf834a00240cb828125fa48a40c480cd0192031402f87150e2606640cd819d26ae4d7498692e105e2030c3b98777110a21643ca87d5260a333c8cf935f26c24d8c06f8154a6c70bc43858531243a3cbc709850b22ee0c4c18b861b0c460c0415d521d85e21c4c90e53619d0a1434741535f9e7614348eb4ccfa5fa4c3417887150e263c9c2868f25062e10441578ccea6bb4d7412882531e1e476478c535da5fa3b6476e91d923d90eee1e2849b0775069e8f681a6a67317a477252e1819a1c5438992e126423c9c99c934ea3af1c5438991d6a6af1c543898f0f1e2a467c2868f10a61b4a6c2868ee2834b065c14092fd2452062402f9305261a06947528e9126ae094c06152418c4a3c4273fc0df1ced06960d28e7f260a0e8c14092fd0e2a1afc38986c9033606740f98ed91e324d7473e84c1094a3c44312850d1b61069e76c82531e31069673f930d260a065c14092fd2452062402f8115034a069c76c8f1904a6030c3b9888510064d749208f10a6bb065c14092fd24524c340c4805f1cfe4c1478c8ed904a6030c06680c9018a1c54389841126560d4c786535b9cee3b8c2528db2a6b31c5463682f11cee3b8c2528560a6af4c349828281032e033406480c50e2a1c4c9a9841126560d4c74c533388261032993c05f023139fe0cb828125fa48a4986818900be4c148f680c30eee21644178e7f26a64c9c9998edea64f4c1473f9353032e0a0497e9229261a) (ReplayFast.packedGroup 6 0x714104414d81423b3c0118f3b087a02140c6805f04b2030c3bb88590faa141c2878e150e16053477a81f902a61a2c0e38317062645dc15c82b1064e18848a941c78d1602140c6825905de0bb40e385d30b9e454a0a9c08f04b2030c3ba88730f4a1dc444187bf1c2a1c2c389828323ba0c9c10c8215037a1d340f08eb70ba6173c158822b22a505360478773110a1d0c3b888830ed20284042805f0e26096c9838213042e397c10c81bd00760d3c04d83f1029a005a050c02302a602840ef85031c2203449108ea89c230284011815303be140c15d825301224c840c7808500be1c5438980c30ee2220c3b48e1124423bac1638ea89c23054c0ef850b8012097479a4503831e02141788e1104ba140c04887150e2638442088353068600d412e825103fe467c990805f0e4e030c28587750eee1de4439885910621fdc3ea885b062e0c4c8f9823f1656394c33a8e4504ee3bba729c2af00d617340f74e4580be19d41d5827707923bb2708c06b0122382e00480ce8a174c84128805f01861dc444187691df2024438a871324aa0b1e10f9333069d077e050815300460b1c0ef850b01a23aa412f85028a17008c0a980a1058e077c15d80910e2a1c4c2088353068609148cf9321031e021402f80c30eea21cc3fb8e0b04be142c76385d50e8d382e01182bb00be4d5c7628e111e19077e38a8713048a1afc8cf86c70bee07fc990818f010a017c18282f104de077c06180d11cb6495463f85d524dd077e12286bf0d8e17dc0c787130eee21643ea81df062e31fc6428669190e2a9c0ee86a91da1077e3bb88590faa1afc36385f703be3b4a3a3c7471d85142e7878ec91d6a3bba163c15300123cd20efcc7f062e077455340a18142077c97e92211db1077e01180a10576054c0489321031e021438a871303be0b1c122826504b610449ab8ec51dd60d4c2ea80d503f24b6478642c783be054c38a87130122186a15dd1f91e31077e05087130e2a054c8cf80232642063c042805f1dce3aec76c82570576188c93181de8577008c7738ebb04ae028476c815301221c54389825f08220d4c97041df8f16002419182af244a39dc1638ed68143054c04880232642063c042805f0e2a1c4c0ef8245081a1044209835301424bf412e8edb1daa010406a8e7f0186024c3b888830ed2391404f40a182a6024438a871303be104401a82450576096c10a80a10a0747cc99840a18432008c35f87130e2a054c8cf86c70bee02442088353081a140c2859321031e021402f86c901861dc4441875d1c2647cc0508c8518fe19a4643844918ea155c95a8c668143021402f80c30ee2220c3b4871301221c5420684130e16053c17782ed01424a5c7248e0b1ca617540fc81c69c27017c7698f2b1df23c8c0fc8041079201da15dc0231dce0aec0688e7e83bf054c04880232642063c042805f0e2a1c4c31181df00d64bf498691ed0186457c76d932b0821188e04880090e2603447078e7e83bf008c182927d0e261c540a980912642063c042805f01861dc4441876903be0aec30dc217006a10421a7c03b013d0aee0119321010a063c182927d00be030c3b888830ed21afc389871502a6467c36385f701224c3475d85d518fe053c73f803b266602720efc091010a1c543898ee70426085c10c8035081e3ae42098427007e027c73041538a1a008c990818f010a0d3c0a98edf03be3c44134825f2562486a0efc50d02a63b7c1a7824500463ccc70985030a164c840c7808500be1c2c38982f1190a186c31181df04ba3bc406a80c30eee21643ea831706260c9c78182bb02624d820efc50d02a63b7c1788ecb03be0c1436586bf174e38fe16b8131059d054e1a78245018e008c2869321031e021402f826525ba096c7888ecb1de20354061877710b21f540a9831703bf0adc79c415380464c84042818f069e091402f850d04b63bc406a80c30ee622143a1877111061d7406392dd1d9607e479982651e22032c70985030a161c2c0a982ef05da071c2e6927322d63cc478d83db00820f041de807709360d0c1e680171e5a077c257928b26c1071e06187791062216c3ba88730f4a1d340f28675038e0ae43459152869f008c2868f330a06142c990818f010a002402f927b1dbe094c97b8f1106460abc95880c30ee61dd43bb888510e621643d8878b0f4a1f5471f834ea563035495852f79dbe0bc448b8915019d49ee011850d1e664c840c78085065203540688ef1260e397290dcecb1de23ad60fc921a869f094c0048ecb069e3c44191831f055e49ea1a7cecb038a094c709818f010a1c2c178820504120c4c18b864505fe188c1a7432980be1c4c04792dd042e3b2c0138035037a095c75a80c303ee00fc3b8874d110617341949272a4f7017c8f181f91e060cc47784f39a6c21f4e0988f0280470214004805f0e2a1c4c01187d31e7202448cf882d08223c9c77183531e3e01041e491f31cbe034479a824504c209ac77a8ecf043e07140fc820500ee1d843d94f398fa6008c0428f2f24f60914130826b04da099c77a8ecf1e2a3b8c06a81c503f2063479c83f522ed3ce602f87130e9a173479c867ea4f71f4c38986831e731a5479c519983f20a0c8cc91e29e530cc47824e3f85964bdc9b047d3810a1c54389818f0a1a38fc063824504c209ac13682670fa63b649ab8f111dd6)))) (q (q (ReplayFast.packedGroup 6 0x4760038023010a017c775818d244a3be412c80c30ee61dd43bb8779110a21cc42c88310f2a1ec4401878b105e216c9168eef2486047497e93651da904760368eeb1df209640c680230e4a1c9c75e811d1dea157e2b0849b0abe15cc92a86890d5a19d41ed85cd0781495638a87131bae1b1c35f8dd908aa19a41ed85ef1ba948b60039225004648c497e922ca44b001c01180090e2a4892921c7150e26490a3a3c1f90e8d047600487150ae212cc24d811ca4a7002418b5225862e4892918c3a30d7e1b1c2fb87151d7a3c6477c522f810a017c061877510e61e943b988850f2a1dc444187bf0eba008c3898ebb1db207e478f80770b9a000c002867f02b607843448307050548b638a9225a5fe31b290dcef5094a39e28ffd3631dd5001e003825d00d6008c00491d4a3af0aec79a91d7019d475638a91d4a3af0ca47884f278936017c76e84b3257639da15ec7150e263c9c7718f3b233e0bc415e8f2ea3ab25f40674f0186964cda770c71518d93ab625281189d0f06340c78f1492ef008c9b14007800e097c004831f0662475401187150e2625dc79a8153019e3b2c8fc808f12f2189475d4977800e008c0a991f904be002418f833123aa1c5438989771e02467c78180cf011e25e43128ed692ef001c12f8009063e0cc48ea80230e2a1b1c35f83a30b9e47e42fb85d512ee033a557d22f0185056612791e2800f001c01180090e2a1c4c0a982bb02b23c3c036919f1e220ca4067825b155d0ca638a8713011e4c744bc415985763c74762400780460024003923b02b108ae15b8bfc82b31c54389815326423cec220843d269e3ca2003d23b0046002438a800718da25ec4be80cf05e24c2a003c18d010a017c0a9927d01861ddc42c882f0ee62214401877111061d74011871523fe0e8c0ac93050e261c548cf83a300da063404280090456001c94d825b065108ae25f8ee2800f01b40c681530046002438a86c70d7e15844be855f093615cc067825b000e0f1475640078ae6008c04287150d7e1c9468f800707f2104c1ec84531dc246b42668dda82b30634042805f01861dcc44288030f621e5401187150456475c17881c51d0e0fe44878159040a104c04c816d043202cc73051ff8046002438a86c70d7e17dc7948f1923fd3b362b08dd5093a0e9c7668d1f07d63b428ffc0230e2a4c141154f1d8e2a1b1c35f83a31e3947663fa9177910a200a79cc09108193ca638a8c6d12f60bc476e84bf84b612fa78fc05f01861dc4441875d00ee00143a64aaf955e3b62724cec51e320aea109cebb0426392278ec5f71e3317546ea4eed9cb2084c76c4ec7831a008c04280130696056c17881de9d73030c91881189d6f0e8c75b41a58d8e1afc389824503493ade36386bf0e260692757c25f1e69140e22083a30e2a00242b8849b0ada017c281834306963aa493985d3075d3aa638a871323e139fe8ea80ce8a07110438a80090ae2126c2b6805f07520ec41e585d50a05396e0fc8af69ca701ac9754e459dce084c73045cf8d8e1afc38985ce9c2b09ac79a4e1187960f2478e4e0f84d647623eac2b7174d1a2e13080ce8c47017c2e6874d03f24c5a0a6c18d010a05322e9c3cb0b023cb2003c05f000d173e13086830d0e1a5c2f94315864a0c52285c00900be1c5476492471cea4b6c2b8411d80be4c5408e8e788a07160476644a384b6383a177c49b0ae1008e91d802284571dc4441875d1dce023c96e8ed3268e3ae20e3c18d010a017c38982ef25fa09ac8ec86831dba071c11587f710e61dd4061824b09450bbe004818d02a60c9c17781c7248e0c5c75d8ed51cee129e0fc83f1856e47fa0e3c1c705023b720e3c3a30872071a193c24b04aa3af2177c00902a60634042805f0e26030c3ba88730fee1e9411583271dba0bbc1339342864f1c542b8849b031a021492383171d76053473b431784ce497a177c05f0e263b2476e8eef011e099c10b81f9037a078a115c715001215c424d856d00be1c4c0ef834b07620ea42e683cb0d0e099c2c08ee083bf0e8c0e3c2811dbd054e3898261258d053606f80a1856e4a2a011c7150e26008c050814d233e3c9c0a982ef038e3c540ef92532459077e79d822b04a61104042805f038a077c2ea83170e99071e1778085031a071a177c0d11d5d071e79d82530e261c548cf8f270882024402f80c30ee2220c3b481c71dea47cc1638e5e838f1c4c38a919f05de3cec793844104a6017c061877111061d743ba88730fee142c79d8f270882017c76785d5000e0eaa0a9c02301423cec3898715029a467c79384410122021477192dd1d9e095c2ea8327038e3c540c68152864f0284771814d01aa188c12d8ef482a7024496e8ecf05de1c4c38a919f1e4e054c253831783f23bd2177c7130e2a467c79383c922be3c7a0a9c00904b63cd20a6c02301423cec797814d01aa034477a8e5f24163c54109815285db175463e421384b64c1a0a6c02301423cec797814d1e2a071c7718625042608ae9108ece8427028438981df1dea07e457d41df8012097c794831e838f002402f8713011e4b7413291eb1d9e085c191831f0432095c0de82af064a3adc0fb81e10f42220c3df827d24163bd20a6c02301423cec0a692fd02a74874771414d8046028479d843d010a063402f825901861dcc44287b11d9e0534771862505e2) (ReplayFast.packedGroup 6 0x130412d850b010e371431292731e5e2b9c7414dc58e2a0234004816b01ae478400380231d12490476982b7251621a606888689a331afc36383a30bee001c0048ea51d1a31742ea808f04b6265406741a58e2a069262ec00726a130be043928a963b001c0b380091d4a3cd49524ae7894a3712285c6bf0d8e0e8c2fb87b10a152b9602f8e89121e3b4a550c1911d123a0c4bbc6251ced243e15b81168a07140c7414869a42e39823d8cee70baa3aea285cebb1cee140e15b8c0c83bf095475d41a5811a05ac01280ce823b0ea4060d20d0eb901c600380090e2a1c4c74b8ed9011a492c0b540238322065474291e11d41001e00487150e26008c00380d501820694998808b23e64ac40ef91f915ca3bbc9168ed50c4a2b9c038811d1a31077e13692051cfd069690580c1800e035401181a523fe008c06081df0012140c12e806b23ad140e0d28023000e034406087150e26077c72c82bb23e63c44312832915ce069406082bb0046001c0688e5923e63c4431287150e2601c468c83db1e2d0ca676282bb0e2a1b1c35f87130bee3c3c2ea8dd2842721a43f387e5065d077e4bb81a4838f04c416b41a58046001c06a80c10e2a06949988ed501164b749188eef15d2001c06a80230e2a01c408e8d1e834b0024011800701a23bb40d2806b04ba47520d2c00701a2084c0608e450012008c38a8f1d1e5201b44be80cf04b62ba400380230e2a01c468f83db1dc9030600380d50046002438a8153034a3bac17880c11dde2a8400380d500461c540388c2f023b0f6c77b40c182a6001c06a8009034a3bac17883a3000e035491d80230e2a3ba4964813124363172003c023000e04740e380c123f248842858503252103060e3811d000e0024389826d063e0c8c3418325055e1a240ef92a91e6a0ca4060923b0502157c9498ece8abf017c8cc42819de210ec77a41df84da002418b8f351dbe10ec0ef41c780461c540e39305023a0a0499088028503071c08e8009050201ac707826b1e6a157c78784391e210a0691281c7023a02fc060800900be1c543d8890f259a3b1478a8f0f03f215c4259849b1cfa037c99387870f1a220c42c875d0f4e01cc92880410b9a0a02487c71522ca243c38a8023038e0bc49128ecf03f22a82487c11d244a4a4c0fc81c705e2008c38a8aa08f6348940e3811d087e1ec4401d23b1e291ec608e843f0872001c01182f1247607fc38a87271e5e47cc11f8e5f043e2c723cacea72699071e08e8715038e4c843bc8441087a459438a8713247d1de638a8747a2ca3cea285d2451df1071e08e8009062e3b64285929b07de10ec0e38ee28a1710fc0efd23b1dc5069618b8ed4823b001c011811d034a077c91087470e2a2ba20efc1a5001209b419192a903be0ca61628f0883bf06949a4811d03be091c00481a5058f09b419182af063e0c9402f871303f2478c3d088830f7e0a0c15ec6890d05077e00481a5255248b477241a5823a001c011808500be1c5438981df034a4bf499680c30ee622143ca87b11006142c15e82c726c60aec787919f1e220ca4312933707fa004c00a841302ae081c0b68219043e02cc72c42c7857a142c0ef808500be047400381a525fa4cb40618773110a200c3b888830ed2008c38a87130ef20aec7808f11012247cc1638e588ef325dc15ec50b03be021402f811d000e069497e932d01861ddc42c882f0eea21cc3c58ed91dae1de476e82bd1dca01ac1ed85e907810af6011849b1e4e158415e4779834a4bf476c81df010a017c08e8007265a030c3bb8859105e008c38a916502624d62285c1a50e2609ac28587790d0e179478b477984d601ac2afc02300121c54178890f019d142e13592fd0e261a1c2f28ee4850345ac78641a58502077c042805f034a49f406187791062216c3bb8859105e1dd4439878b000e008c39287271c263b4c764850b00da157c7674e13823a008c281c71503f22ba2140c1df010a017c0d2927d01861dd443987a5023a0a0428182f11d8a0aec0fc85d524a1140e0118ee085031afc0d286c7074617dc01187151c92008c0d286bf0d8e0e8c2fb81df010a017c93e80c30eee2164417877510e61fdc38a82811da6140c7668ece8503008c0d286bf0d8e0e8c2fb81df010a017c93e80c30eea21cc3d2877111061efc08e871303f20a040478e130d12477414182191d4e085415781bd03c1384e35f86c7074617dc01187151e32008c00383a3010a017c0618773110a200c3b888830eba1c54709915f1e663cf41a583e524a90a0638a8f191dcd06960ef8007010a1c4c0d28281267a25dc76281c50c4619fc34a8f168503002414083171db10a060ef81a5023a008c042805f0d961afc12580c30ee2220c3df925325363aec91781f9078a0a0434482831c7e3a9a140c08500be030c3b988851006001c01187130cfe188c228801523ed077e91d8e86834b0694003933d023a008c042805f01861dcc44287950f62077c76282f102b6004494a820483bf1dd443987a50ee2220c3df805f0e2607e48f19251055e173433f86890d2a0a0c7538f16834b0e8c08e8023010a017c38a8281034a3b640c680c3245e1dcc1e283c9110a3b9476d879510061a548af8ec703be49561fc841308a10476003811d24ee3ba2916c26524bd2b969108ebd1df21c5436386bf074617542fb932315c9)) (q (ReplayFast.packedGroup 6 0x874038800700121c5493e850924120794946802283cb01c410e831724fa142472291e103ca393492141e5843a49f403883170a12174c0f2843b087a1de20f2d2ad01121c54046800902d6035c72291e100be030c3b88775110621cc3ae878b15ca187c0f28e65254201ca0f2c08900be030c3ba88730f4a1dc444187bf0432001c0b381f904fe19a43a681e5037e0adc739461f80be39e44878ebc8ba71c54046800902d6039406b8033004a48240b691e1132e374c4344509800e00247528e931d3a3a6c7468089087a14240c88023248e39c2284c0d500be030c3b888830eba035400393471d150c5e10e8071000e059c18b92fd18ba47847228aa118ba1c54046800902d603948f683a30e9e017c284861f1dbe39b4043803d01861dc4441875d00ea174c2b6461f8e2a0234004816b01ae47848f6800702ce017c044850b01861dd4439878b199e15c2284cc5d0e2a0234004816b01ae47841d1874f000e059c02f85090112030c3ba88730f16142c30f86252482046230fc05f1d5a3b8a285c9771d11142602f8edf1d063cbc04384a51d7114067788ed50c4a3be218bc3a3043a01c418b91e11c9201c410e83170e2a002435f91e107461b2468c821d24fa01c418b808d23c2391438a800902d6035c1d1874f00be187c061877510e61e2c720821d00e249f418b91e10c3e1c54046800902d6035c36586bf05ae39141d1874f0a02142495682190a15187e36486bf0746130436385f701123ccc7418f2f24e612944b4450b83f20e8c35f86c70bee017c6e291df0baa31fc1838aae8a133bc498a8e79243602249454501862e478472283a30e9e017c71f850b10d23bc404381c524e64b4218bc3a30d7e1b1c2fb80071d4a3a342ea80071cb63a4a10ec00700121fcc10e806b04d6383c74d8281811a033a10ec0070e2a08748b28022843b48ec03887f3043a02348f080090e2a05ac012803305023b249558508850301c43f9821d011a47840048e450e2a05ac0128e0b04ce035c0198327050207e4280861f0a120c5c1f88e828c3f0fc474045098d7e1b241de83c307b212ea18bc1c5010e017c2e6862324a210ec3d48e8510620adc91b428180e23bc477793151cf20a04044928b062e126c1e144a7894e3a02280c3f11ced0c5e76a8281038a188a10ec327000e002438a8e931d3a3a6c74680d503f208742b884b31ce20ac60c883f0843b001c00483171d2207140b3861f0c4e022474981f901aa383402f87150e161c4c0118ea124721d3406186230eea19fc43986890f4a47748f1821d04021b941588c6d0a1214048a947f380121c543f9808d02d6009472c8e5f84d6033a72cc3a30fe6478472480711c8a0c9c75b82671c7e3bc4726cecb094e3a0a724c00700121c5435f86c91a32008a722c009242e4cc271fc34b087202241938715011a00240b580d723c2017c06187710ee61dd4441888510e61d743a1878b0f4a384c71f8e419cea4a1c08c4e3f8e2a0234004816b01ca035c8f0805f038a005c01e8e691cc607e415b91e29c271c54046800902d6039476a8e6723d23aea68cc5711a3215b23f9c0070e263a743f9826b0d0e2c762f28ea28fe70d2c21c8071000e3a4c06a80090e2a3a340fc8b1d0ada1fcc2c08e9e8fe71c5400485710936017c1e583a90fe6220c3ae807a963b001c74681f91d6e099c74881c50872022412580d500be1c4c011874d08bb3c8475142b9a67a4cb476a4071800e059c00487150e26054c15c8e97057602340b5803326960ae4038825b1db10ae60a9800905724bf412e81a516390ae600380090e2a1c4c15c845d0122467c573c4111d3600cc0b5445d8572054c93e800702ce002402f87150d961afc22e808d23c248240b581a505ae05b4012803301ae039412d8ae70ae2126c6e98e130c4a3b2c7928e831cda071425582b7007a3cb408d87870f1a220c42c877d0f4e03d40f3847b0b9a3c6c1de83d51e61384e8f08edf1cee06444cb4dd38e2a00242b8805f1d1239bc7738ed31e56064415b803d038a12ac5728f370f0e1e3444188590efa1e9c07a81e708f6173479183bd07aa3cf2573c25b0e2a0234004816b01ae4784003816700be008c434899725363b2c74181c5056e2e9c08b82010f1a2c4442c82870f4e304433481e6932f1c54046800902d6035c8f0800702ce017c044843d0c4a3aec73b82b7022e1e3442c87770186034490b8e4c90d3001c0118715011a00240b580d723c2017c7738f3b15ca021c990878d10b21ddc43480c288bb001c0048e9b18ba01b425f440d8cd22bfa15cc15324fa001c004805f0e2a1c4c4cb857109362b9c1f78091081a1044209803500660d0c1a991cf1d323a9474691f500820f2422083b10fe61fd43fd8883110a20c43f487430f520dc41b792e3000e059c320859d1c1a017c38592291d220714928928f002e07dc15c82b108ba2102573c7150012265c2b8849b0ada0e8c0a9927d0d7e1b2457391e11a33139425e4ae787461d3c003805f1d4a3a3474e85d506960ec474587fb037e07dc41887a903c5265e35f81530d8e0e8c2fb927d000e002402f87150e26008c57383ef01221044019834306a6473c74c8ea523ea0f2422083ab132e1fdc4398775018603448f98e4095cf1afc0a986c7074617dc93e800702ce002436586c90e9e34648f081a505ae) (q (ReplayFast.packedGroup 6 0x5c3a188850fea493c0f9414d8b9e0ca4286819d1e29047635f80710b9e1b1c2fb86cb023a3b2c79992730332081208ec071033a1b2c35f821d05ae01c42e786c70bee032408e816703be05340d78794843b0664038420585ae140a03fc027003e0f8403f41df8d7e1b1c2fb8ed10d921afc260871503be2fec5f4928324823caa0efc50d1e764a0c606407180e21c4c04784a2823b1afc36385f7000e1c547108e371c5a45bc78c40bda4ca027a038c6c70d7e1c4c03880bd26a206340c58e871e223b1476c82bb1cfa491c31285f71e1e0ca42ea815118f902f608e8e970322008c05e8e70823b06340c58e871cfa02f692385ce80e348a400380bd02a64d4408e8071012b38a40a08efe80e31b2c35f82d705e201c476587d51d0501c636586bf05ae01c404a81df056e487474441e5a6c605362869361056e3b3a04ac2f10e2a1c4c47388e9173e2e941fa850d0a1618941fb80df1da63cec0e285710936053408f878d0f16216443987490f6a1e5c00b820502aa00e404a821902da02b473041dfa43a3b4a08ec15326a21b2c35f80bd05ae1c5476c8ebb1cee0adc08e83a322ca069638a930d17f9047636386bf1dba17dc3d88c0c817b02f40a99351025e04720b3c6a907da183c8e8807e823b001c38a86c70d7e1c4c7108e291c5e38dc178862518d645bc92385f705da38b205ec007025e388a038c07104a2093c762407183be3b62004cf030a1a3c12003c071000e00241348323058a4a9c03884a7000f002438a871303ca02441dd81e5012201c400387150e2602f474882650c3502f608e80071d263a340fc87130e2a07948cf83ef00e2059c36386bf017a47e42fb91f524462a248f9920e817b069405b80bd00e2002416341e580e2002438a871303ca02340b5803124920794004811d00e2001c0b3821d23f2140490b920f25461044312821f1cb9104638a808d001205ac06b920902da01c4901811d034a02dc7338e13007a4c0215ec8590f05087603891e104da49d20f2c11d034a02dc05e8071000e002402f87131d1a3a4c0fc81e5011e47ac132821704320c7c19181bd2429079600381a5016e02f403880090e263174748826d063e0c8c19282af057a157a0d2c1e5082208740d2800903ca01c4208845d04391046038800908223abc722421d83ca024400487150e260eec0f2811d0e261c548cf8071000e017c36386bf1d1a3a6c74981f9049208748fc85f70882175498c88c12531079603881e5001209a403582810a110696004807104d20692284c07103ca129e004845d84d20c8c16280071d29079603886cb0d7e079420891e11c8a4bbc989833105a5104606a8071000e4b7a0f2c07103ca091420891e124e910460388009048a0c7c0038e8d04924acc74941e580e2002438a871303ca02340b580312492104408e8071000e059c02f806f08ba47e42808441087a4a44336866b253607e455382012335117638a81e5011a00240b580251b6201c2208c1e500e21044132845d010e022476f445d800e059c08e807103ca1044132826d0a0247e402f80c30ee2220c3ae8e130c4a3ad47654411a3c249d403841e5823a001c7498e9d1d1a079421d923b1d4107960fc80071d3a0224038800900be030c94c877518ba3a44439826d0f4a49b4191411d80e2001c00486cb0d7e097c18f832306624afc1694071800e002438a8713023a3a5c046816b00664ae4003811d25863a5c38a808d001205ac06b8025006201c472281670112079476292fd1db20ae431282bb04d6104418b819322ca3c5218bc05f062e030a208c4391c1e3c3a18bc05f0eea21cc3c59325022d0796003811d258607940c9880283cb01c408e8eeb000e4b0c74b8715011a00240b580e51cd639148f4875d11061e1c3b882490112035c02f80c3023210ec24d85711e290476038800700121c540f2811d25fa0ae470a831722c6008a18bc7130e2a467c048800700122b9c38987150122002418b83bb000e002402f87151d2639c49148ea501aa1104061877510e61fdc754834306a63a641e483a9093612942b88ea0862f001c02f91e11d2648a475280d50882030c3b888830eba3aa41a9932e823b1c4c38a81e5233e01c4003800900be0c5c05b80bf004615c47548e4909360d0c1a991e1095a3a647498e9b1d1a384402081f9023a01da18bc071064e1c4c38a81e5233e0fbc003831724863a6c76480d523c2129a18bc07103ca1c4c38a809100120c5c1ddc16b0066104218bc327043a0fbc003805f1d4a3a4c74691f5088203540fc8ea906a63a641e48f1f0e8200340f1421d8e261c548cf80070012017c4168ea900660d4c8e78e991d263a6c7468e9100820f2406a81f900ee1d7444187a108ba49420f2c00702ce08740f292fd18ba4784550821d03ca4bf462e8715011a00240b580e501ae00cc0388e4523c247b418b805f0a123c947418e6d1dbe00f404383bb01864c848b28f2e877701ac02f87710eea220c439875d0f160eea284c21d03ca4bf462e8715011a00240b580e501ae00cc0388e4523c247b418b805f01121424061843b087a1d1a284c00702ce4bf4285806b00be1dc43ba888310e61d743c585090c4a3b74733803d077701d41dd81188a131dd4439878b0ee2220c3ae806b00be39bc795803d00ea04641e2849b1e7a17a41df41e5862e) (ReplayFast.packedGroup 6 0x19494747f780da033a1a7c083069d1fce127926a80ef017c03b407380be01ca03cc05f00f101d602f807480f7017c03d462d8e1a18b2315c70d0c5518a638686288a231c3c28845bb8dae16ea2dec6d70b790556042815483c3018c0f0409f8106027a051c0830145081e043820682af02140ab415b810a056a1d6c06507590eae03283aa8137020c04d43fb81120fea1d4c06507510ec603283b0875f01941d741e780c6079a0f1c06303c5047e030811e8233018408c411b80c2046a08bc061022d0fe604483f887fb02241fe409d81060272240c6d90901121636c848489071b64241447f8db211fa104c08704110ffe04483fe8df31b5437c42f38e220bca28ac70f0a29144e38785128fe31c3c8a142f78e220bda17ac71105e91bf636a86fc88fb1b6423e47eba27644e22dfc6d70b7d16de36b85b68b731b5c2dc47e790f621123b8c88b0ee11f96445880a8f37222c3cd474390e61d0a3c0c8730f011f6644193408faf220c42b47d5910620023e9c7e70fc91f463f387d08f7b1f9c3de47ad8fce1eb23cfc7e70f3d1f1e41f883c8f7f20fc40d47b5907e20423cec83f0f391ec643388548f53219c42747a590ce203a3d0c8670ffd1e5643388468e8f22543a34793912a2132230c7d908c11e363ec885c8f171f6441947878fb21fc23c1c83110b51de642c882e8eef21644104729910a1ca23bac8850fd51c8e44987228ee72244391477191121c8a3b5c8870e451d4644787228e9f223439146bd90e21af23a4c86f0d791d1e43586bc88c3205423040178ea2005a3a2c749002d1d0e3a280168e531d0c00b431185e20634128831082b3018c0ac466d81be018490c463b80d64b5a31cc70f25e518de39991ac8c6b01b48ae40b5811602d2058c08b016107ae03581ea88170244205440f8122103a319c7130c6907be03581ee83db01ac0f641f180d607c210bc08f042d083e047820e8423023c1084627811e454210ac08f0429148638a85208c471c4c31c45238e2a148a292c7150a49147e38a851e877b01b41de412980d204a2057c08b015d02b604580ac8167022c059461f8e2618da30dc7130c75174e389863282cb02340b24163811a058a0b4c08d02d1149e38a8526877f01b41df43c180da0f022e7c3ef00fd1656003924c8b1b1ba48d7455f86b24632285c0071c6d14260038e328a07001c7184501800e38ba253c0071c59128e0038e2a88bb001c7124411800e388a1fbc0071c410fd60038e1c87c3001c70d43c3800e38621ddc0071c3d0ca60038e28864f001c71a42ed8cc21cc216bc5af006d0b3e06a91e8858f10cc8b842bb8cca08f2115c6eb0e01087639e9148840b05b407941f38b2611520f2c58d03bf1654398416b80da0f0a0b3c19d0ae1054e2b6856f08d6149208ec8310fad030e396834080ff482c00440718fb22022011c8830f2500260f28f030012079477f4009801247840f2819702961b2c35f82d10f8e008c97e8715011a05ac012803103d609ac0b340238012052c36586bf23c2079416887c70e4a054c1a0879507ea077c38a808d032e05ac06b9209242e022439487270d9201c403f8327023a10dc8b2814307ce008c38284bb036a39ec08b878d10b21ddc06181f301a6395a0f9cef51de6127c8968bf283cb054c0048007028238bc71481df8112065c904817b02da485c8f080070e2a389470e927f1c32386c12580610322010c0ef809b0ed622143b980c30876459471941df800e086410f92ad1c45054e0a9806b0012023438a819702d600c497692d682a700240468715032e05ac01881530e264b8a0a9c00923c21b2c35f82d7032e48240bd814b0f8e1b2c0a982a6823b04743ca407f80fe39ea0d2c0071c4d054e0a080071c5e388c31281531c6d059e76b86251e1504761f98bd880ff0adc761407180c2018c73a400980e24bf4004935104d62c7494f400980123bfc0b38009834a01fc0a0812f0d961afc16887952476002203fc1a500fe04720d2c07125fa1c548b281e480ff1b2c35f8153034a07cc097814105a23c2c0ef807f1e05077e038815325fa06940f9872703be090404581af1ca5077e12e81df051507ce0038e2f243a38da0efc33900d61b2c35f812f05a206bc96b802d1ca5071e0cc80ce834b01c400392fd1c46050476b4095876e12f2038c0711d2a001c0a08e1e80e301c404a4167800e0504714414d84ce1a1a038c71522ca01c203fc71305e20692038c071000e077a038c16700e2001c03f814d1c6501fe36586bf0a1a01fc0e3879483cb001c711916f26c5059e39280710682050416c813102cd077e71781411e0505360a08f04823b1c940a0834080ff1b2c35f8725059e0d043ca4071800e1b2c35f86c900e201fc74b8e1f1d1a4c7c2aa819902860b5c7388e9f09760adc24f8bf480ff01fc04ac007012901fe08e8071019a031400386cb0d7e1c4c0a68e2f1d96077c16b8e83056e240c76f821700fe3cc20efc7d3029b01c40ce814c834b1894987414d8d961afc10e82d702a604741d18071019a03143638713029a085c01a816700fe17bc8b04167800e1c547108e1d22de08aa0a6c16705e207940a641679d7639dc15b81a4829b1c543898ba5173e18949af411d810a01c492b85cf0e9e04747888ec505763c3c95b834b0baa066473e80df029a18947768eb3008a))))) (q (q (q (ReplayFast.packedGroup 6 0x1bec43b87710c7a1914470873b0bf21cc44c88f3b03ba4162458c53709a60bec36a871121a21dc443b86fb11614346048808f111e191446250cf8122023407888df854e15dc36885550a4d2376048808f0c9a190c46e888f11bd42ee045808f0cc60902839c08b011e0a24793505f811602342a78111030d3f9e377809489bb151c26e8e789e7b19d43c192c4928702644a14f3b8a520bec38886d511f622ac37085410a7e150c78589430ca2395a79bc22304363f9a79ac0c501220234788856f0a453cce7e9821f20e53cc636a92d49e5f16742dc4f1b818e03140488323001122ae78d88aa9e3b024404786450c9e3c72796c45b08fd3cae048808d0a8211942924f29915e3a3e0a7897c90cf1c44047808d05ee3a3c4334f278cbe08fa432c8650ea13c963a887950b6d3c8e11f8f21818e0a3a160c2c10eb21be2778c71105f63bc278ec943111e250278dc14f12f1266636782aa91c323844cc864b11bd238631f864511c13c6632487729e2f04ac09882ac9e130c1478447598eb2220278ac14f10ce0bd247cc091011e191432788f911f53c46048808d1e1f11ac2924f0d807601d497c834e91f3223c47c4f0b92ae134c4c14f09811e023482f90bb05e24372782c75708fd3c0e37587049e031d543a84ef990861dc435a85b89def1bac27587370e093bd613181c903d92b4e02b80b0957b2b4c561836915793bce09284630922333c25e4ef18c8a08043b5928505e5073e0e781d10da53bbe043824725890ffe21c834b076247641ff4eed8b0615ba667c351199d3bae21e834b0baa0ec2774c0df1d713b9e044843b0fb13b9608382ac9dc7185c1084ee18d52114276fd14d0df13b7617f832c9da301a47684edb8b3a16f276cc6d50df60bfc969485385fe09dc8ad462b90a618aa76bc68f1dab1d5443e4ed38c36195c2044ed180da12e2767c50d07f13b363e38772955f034401d89970b0e113c0b68aae909f012c42746738c4a19ca765c08f04ca033a764d19f23423b1e32b86329d8b09a40f54ebd8a8a061a3bfc3cd08f601d43bf80f49d73018475c4ebb8b561bc4369419f848e070410d820681cf067c07381288633068413283189d6f14cc75ace650ae93ace4f8830118313abe2cd85b89d5b1164262847e9083166c4204ea785d24af2752c5470e613a8e23585209d4303940b14e9f88ca124274ec6530e613a6e1ac83bc87431ccc3984397872e00841d04e998ea21d543484e9780ae10a41a9839885530aa474ac6cf0b913a4e3df87729d231cd43984e8d8a8211942494e11880a3842726c6411c993a2e40b88430b6e1ae423e4e8988ca125a742c6070b853a0e17282ac9d030e2473fc463092939f61c484989cf71d443d8862c9cf3118c2494e77871e172273ac7390e6139ce2d185d29ce3150c202851e9cdf1e743b94e6d906e15d2735c5a7006d39a63df887f0ded399e39d87309ccb20dc41c881710f211fc35986f69cc7043c24b4e618b4e169401b4e5d89a615f272dc287019d38fe2968e3e9cb31f7c19641ad835a033a409c111055508ce40987bd0465395e96986f69c9b02240438e4490a721e44294e49860205da413c82710f21bda722c59d0c59390639e87309c7f116c28a4e3784ca4aba3fdc0630ff6496c8f79261001a078a71ac089087a1f62719c5430a491d262ec87a90e9138c602b80ae9c5f0eac06080769c5b06740674e2ba44e1da2714c5a90ba5389e0698415008e02f2712ce2321a60f348674e2387920f2c8684e21809e02ba70fc19f01ce058a70ec665086d386e2d486829c3303ac0b14e15a30e46740dd43e980a60fa2709c191056e045a708c46b0a7e158c28f4e0f81ca065c0bd8162911f195444742d587d60b5216bc5b105ad383604581869c170d741ad86d29ba747f40f1483d8862060c05746ab83061aac19fc33f0e611aae0c1873122e21aac14880ab08a508e611c883c9b8b097c0cd80ce86770cec3984db185320a9268cc6a922e5333e1ea83bc98fb01d462ed2f901392fee3538730974b195c3114b1da3760caa573c5a30b852b9613086970519071e03481c6955f104c04e46a38d561a8c3984aa1889e11443519170951345c422749978b0e06ea4bbc25f06624c6a4b4c2f104a2008c3d78155002208220aac2f1031a0552487c15523ca1e5a481c28f0cbe0902448c25f112123a632e915891cf06a46d848c18b52188a44ac4df08c61f12449c345075122460d480ce81c7038c094488f8b46188a446d1fb01e9222e32986229113008c0ab488788261144227869f22e103ce42b80f2910b036c0794883807601ca43dc1192402079a439c11923261d12163c86b058d21c6217886f8b26113a435c6a50d3e1cc2434c185086202ba433d2850ed5217601a839a90b747ec10248598232215e913877c90ab129408f484f88f603d2426c1192622055a423c7830ce521160e2921303c220fe1578318907b10cc05848338c8e206a18fc26d063d20c632b8730905f463c2de482d885e02c2410c3510739206e39187d3065920562a481ba86af0d5c1aa86d290231dcc3e38574901f1d8403942d58dfe184a163c455058e1142166c2cd0d8a0b52405d25907550c5e03583169013110c99440bd810602f23a6c0630e99179e03685e68e8301943a04803810e4bd2400c0891e01158622185608fff) (ReplayFast.packedGroup 6 0x1bb416e82d29e57247c13d896c9e5301b403580671ef641a40fd90929e3b3c7426284d112553c7649684c712c53c6e0fa81f71f013bde064806d00d215bc77b856c9e1301b40348463097915e63048578926701b403480671f4e3da42508fa08c6f0ba449980671e123e3c4998f0900d201b425c806b21f243c482190a10796128449586370dd21bb4785c96711e6077445d4637a1f201b487880692086128425c80cb0e0a1c1c31b873712da247c98d88bb04f6432a784c0c900da01a42b7856d0dd63bde23584bc9de31c5422788291c37115432e844e926713ec2758e1b0dfe0324035856f2142386c49980c90ade1bfc036809721e2175487e49339c361bfc06484fb09ea13ac2b78029003211542ff8605126625544c5839d06d6439a70dc2e91c360324275856f09f63bdc7784e1b819601b403586e90e0617cc2fa87331c353bde49c8995074e25c2778c06d21e13ba621587309d1f15143984e4b80d6019c7bc909103f6419a6e9c1f903ee41c24cec66313233a5415242d380d601a414c82d2931f16842f9498380da019c7c481f9218d22ce26784cd1166112c45f46318c5e18c42f6497f84921fea4bcc2490e991d063a081e292eb0d141e383a892e7295c2668a6692d7095c0f147ed8fda20124b2c42912bf0d4c204495781b605bc0ab451b8a360c724a9c1cd03d5201e1fd86710f06201a4a8c50d02b525360c580df023d250e12781e69283064408f493f9cb21bf249dc06b03da00b4067493590ee210c2db49058c9a2412498c36b125f16742db491785b6471a482c3690b6d23ee0cd8eca91f30dac74548f7880a10da433c5a110cd23d620c88f18f6a2122476c5a3041618ca475c7510f4a107a080c29d02020aaa472c6690b3e18a211fc665015608fa46fc37b071a00da46ec4f11d19236602b80b49183024404788c091ab43ac7c983c921e923467bc90990792426a467d08d213a189485248638fce218a455c7370e05229e138869091470d8c24a48979ba601da061d03921220adc86140818daa135c29b8e568037245c00d808111ca06dc45782e50e7a225c0a784f90e0a030c45182011339228e047808d20b5225e17288968187031c048808f0d821ba406148978e7a25f429f8091011a14943618dba90cf17f42e1401b8036020604089a48d7b1af42e2481183ae16fa00dc01b05ca3bdc4b9401b8366006a293c6e90e05006e24d82e5018a023400d856b0a4e3ca483045279312155c4be40978d2a115200dc49b05ca3cac47580970e6e1c0c382801b0a4e113a00dc3eb0122022c017801b0af20e7421b869f08a915e63028454812f0b9439b849b11d61c142618f2b120a1b9c14a8711011600bc00d808f0e5e14a42a185270732025c49788d9114e254449f836701321b6422c85791fbe08044c145278e6e13ec38240978a8614a41728737093623ac38284c31e561c4404b889711aa234417e86d908b223743b987bf08fa0d9c27d88ce812f150c294872f05ca1cdc24d88eb0e0a130c79587110122022c04782fb012e204429386cd0da2188c43388a312ae02641008fdc90cf1b6474988669023150c04b82fb0a523cac388893b0db21dcc3df88ab1d59149e04680910a4e15542a1809705f614a417287370e0a3cac388808b011e237c451809910221b5c72589530402223c4ab48118986204246fc543012e14a417287370e0a130c36c87730f7e3ab407888de91d70314048808d0d8615bc29348df8a52150c04b87730f8e024404688de91c315542ba48ab8e220bec29486d90a86025c3b987c7219d219e9608eac89c7138c7814081810206e44c447c58d720ab407884828d7b1b3c15245798122023c447862312fe16641b686bd061f1efc23e42278cb61cc2040c081044d0c361f99130844f06cc45740978ca23c72040c8e505f61b543888537044e020447c88f10e461dac795879f104623dc0a7863911ea118c04b808b011e02342708fd120ba088c82b40978a6e130c26b88eb0f8a23b404c81768103089c4af8f2b1d1e3cac4be8f1705ca239411380970a6e0bec36a87110102193c3b588230c7225cc79585731e2e031c0628091011e118c2b684e10976462c37780c38c46186c3298684812f1b5429b82fb0e220204327876b10461c8c3e882950dc205b42b980971e56030c4bc88ab0c720bd44b584e11e12135c47d40c385f6193c14a82011d1e219a04bc2fb0e22193c39187bd0ed6024404689570402167477888670e8e0c140a78457129a38cc292893b01860264138823081031b8429b857305f61b54388809101160204047808d11c21dcc3b887c710ee1bdc26184d7099a025c47d888f12a624c44b28f2b08c625d43e2814f128202647e74097852a14dc1008ef120b640dc7ee90b9061e0c3404b8ee9087615e247dc4c302da022c0468f0b12d624d4795846311561f144a18fce91c30244045808f0c7a19443228f1d131e223c4ab854d071e10da113c53711ca0bec36a871105ca3c6c269822711c21b8437b88770ee2193c4c748e189a614dc36a88f911631dc443b86fc844f0244047888f09a614dc0b682fb0daa1c44045808d1162264447d86fb10ee1dc431e864511c21cec3988f3b20b6089c7e748fb8122023c44788fb040242f2868c5a10b89264648280c7005a07ac048808f111e0bec36a8711011a)) (q (ReplayFast.packedGroup 6 0x19c4b381a51f123e341e38f911f0e409c8b883c520d13466768897092cf04ec28081530aaa3b441e2806d00d601a403383e11e963d447a68f471e923d4c25283c71eae3d3c8138d191156259c79588ba92cf019c0358f4900da3d44014801908921a541cd8f590bf2259a455c3c508aa258c34484d712de0b8c4554d199c8241a2280c3c5019601b403385011e5a34647a88f53078e3d5c7a786a92636409c72084549a333cb428083c5019634641e483cb2056406c778931b204e390268cc0cb00da404468c902492cf17544b34f2d8a020f14036806702763cb47c48f8d078e1a8c7c3891f08a93cb628083c500da392c35484551e5a43bc1e6891f21c53cb61e283c90796439448fd02722e117d688983cd22450bb61e483cb222d054e1e285f502a60bb448f8f2d07920f2c7cd902e92b3032c88b86a912b211427cdcf9b0afe4452817c91f1e5a054c176902ea08707143a6502f8b2e0f2c1e48007078a1cc48138587222940b61279266a0531cc4813c42d20ae1142779c6f31de5408e003886a9e5b247c0a985f505da161c7964959a2fe0a3248dc91b04ee2562806c4cf098e256a7d5c27103f23ca2796c597000e0f140369121079a4444892900f1e593e6e0148019091e3e0e2a4839892f30064058896d8cbe1cc2499c1f512f1247e0a985f505da161c49948d792da247c13b88d692670f14065806d00ce3e9c7d08ed112660f1c7d58f9b201e4034395873d0e724c6c48f845112da3e0c21782770486235a807c029003210ac2478398a01b019c0368fa11f4e0f1c7cd8fab0a120f14796c86b0e6210b422842ed82a617d403382ed0b023cb2802c047043e02f2796c13f1f1d173e065828e8a03019c0148ea90b9e14022c8c52d1e590bb60a985f505da0f2403685810b210bb60a9858105d93d560148019073a19841cc4591827e43c2176c3c50b161644278800705da446c87386ff10d61cc475bc4510cc21852176c007005200641ce82ed0731054e0a98986930321dc40b84848beb01b42fa90230b0e054c2fa900f00ce01b47a8806b20060f1422a86a91ffa40322fac06707c2054c1e2806b1d6e0f241e58f5520564074802902d0b0211542278e1b082610842159027208626042ea85f5205d3d5675b83c9078a3d5403383e11de13ff60fc88be9eab3adc1e585870b2640a275bc0671eae054c0338f551d6e161c7a683c500ce01ac7a4806d00d2025c7ac85d5028a260437785f70d9a12f275bc0671eaa01a47a38f4d02a605147a984a10b0e258a0a9c0670ae6054c7fe8eb71e9a05147a950718ff2496c8c992610016046275bc5731d6d3ff62b98637019201b403484c309ae1344265895b12de12e42b68eb71d193f7e2ce86410b713ade0a986371d6e019c09d813d1f1925562a6886a9153185430985a10b91188606586a10c2a198c146415382a6188409f88a9078a25541e58ffd0dfa21fc3e385750a523f7c834c86b08a9407e2cd85b69ffb0f1422a8955079622a431b8ffca00f025c88c4ffd80d6231c784cf0903ee07ec35490949e1341ac0fc86a920ed2556310863712aa3ade26b84d10216256a4aac8a9078a3f7c31b806d00d642b422a86a9200e434a454c62102a618dc454813f1316255426b84d1099625bc4ad86ef1e11262e1e283c90796445c894844f08261084821912692ab032403691210ade1bbc77b48a98c42054c45483c50c6e03240368025224a113c4aa84d709a20f344ad9113090e0414210856d02c638ca4aac06d027e448a454c62102a60f241e588a9027e445a454c3cb0c6e0f140a98621027e113c2158e1b08aa01ac8588fdf115217542fa912a9153264c75b86fd12aa21fc08287c71152201e29b85748c430f1431b806b1ffa407c1e483cb200a40b480e8455089e386c210842b0d12104c81384390696410c834902f04ae175440389930c32188475b86fd12aa21dc1c788430b6e262a834cfdf0be9410e1a58439019217342b7856d093613fc82183b0a03f3ff4807c06d204917d634c87308be317d436085f09ffb0f147ef86371ffa1154227900f0986135c26884cb12b625bc80cc54d1cf1403e035806d20061aa4806900783f2231c37e887f0f8e15d4294886a9ffb0f147ef83c91de3113c22a86a90d4a025c03590612002407c80580d503f23bc421190189de301ac80085d504ae11040348ffb089e104c22a86891c36032c064805d004a009c044834b100e185c3129007042208648ee87311de2062c2a881651ff9108e211886a82a70f147ef806d02a6404422a844f0792403c80a9061885621aa0a9c13d078a3f7c0368e4b02a643bc1e48455089e386c8728ee98d4a3ba20a9c06d078a3f7c06483cb079a43c4871844f084210ac70781529c9743ec1e590f292ff43a41e490f28edb374c725476992fe003c1d8476180da01ac84d89830d5243ca0edc86b21e5045e041803b013a1db43b4876124661f6403981db022d40de2a19036a0bb10142e9505b893615ba82bc0290032197432d839aa08747641fc434d8a9e0d3281cc34b07f140de064802522b205927efc0c900ce1c542b685089fbb1974329840a9f27095c1248f930d2e3dfa717c015000a38ba7e8c65b0b853c2e020807506e21dd43af48118c9e2042455c96d0bfe3c2a170c6ed05c222aa7e7c6630e613dee22c847c9e77) (q (ReplayFast.packedGroup 6 0x3d4001869d00da019c25380f1078a032c01381451c4a0ac42c7858709323b44352858b0d3e114433086650cae084424688d7117e236c469836b098e443a45fc06d1236131c7a58ff2891b0b9c24646a58562163c0368067094e390435242b18d3a0f1470d86a5066601b40358069028a389406a88bf079a413485482b1220122fe06a806d00d601a482890ad220a0ac60fc824905611a960368067094e0f1445f844f08aa20543528730917f01b403384a722e11a7645f83c501961a7419d891f878a01b481385f4917f01b403384a7078a2a8419c881500da019c25383c522e21a8c22a48158192154440a48a1885e17d242cc54f073114062b7851e867b21ac352903685d73eac0368f2903ee41d207ac06d00ce000c7c4850101e9054e04381c50e5103d6036806701ea05147cf40f580ce01b41e280c90052006426180f508ea134423d84d51f2e0e640a9833d0a9206ec1758984867b3d54033806d094e1cc419e91830b121cd4768896e82a70f1407a847500520064036806708f63e5c1cc8f5509aa13442a884c300ce01b4253873102a6155476881b51e39054e03680671f4216240a940f580ce01b407880c9004a1e0442c8f4301ea3dbc434c17d02c903d6033806d00d23d8c078878110b23d0c26180d9094e00640c581190f12484407a80af015a199443484311142252c4b08499029e25947ce89510e623e842c4918891431994036806909721cc419e8589230521a64529019114103d6033806d00d23d8c06c818b02321e248fd816d01ea01247ba485980ce01b40348f6301b221a47b7818b10b21bfa434c0c9004a0c723c0c4c300da01a4746894b097215542b186370ed3253c26b895a8dff010c0b780f48d431e043cb4621805200642a38f828a031404033806d00d23d8c2c385931f42127c7cf45018936019c03680691ec63e2425383c50a023e7c22784550c421bfc4aa84fc8c43019c0368fa28b9f1b3424b4501893e076e26584cf02a718dc4c240038a0205142e783c508aa000c0ed815300da01ac034806700ba00640d28f4d1f123de47af8f87087e3e440c984a5068a025c35488d51efe17541d887fd0c423d04434886a8d3b1a848b9462181060924069877a8b9f164c280458b8e5610cc4bc84508af31a5434240038a020514001850100da04f4808448d8d3e3ada1f0c229013d0cee2c98e1a80070f240a9843f03b614041e2806d00d6019c02e848d0326129419d897f2132164c22a80970d52235486285d501aa07e43b480028677054c1e2850103b60f241f0848d00d604fc800901d0af21bfc2a484e506763cb48054579800e3bc480e448d80d240f409f8ffa87c30f140a9850103b60f241f0848d027e15e2246c0691ff6129424645798af20f841e481db02a60f140358069207a42642288f2d0d5243122bcc501078a1394227448d887e001c035806900ba3fec8008ef108a21a940c9858b0d5225e48058fbd0106000a1f0c3c903b61404036897f027e407219dc06707c2188419d41db83b60514280433b86762fec2e74489840244ca1cec7570df9077e2ab897083b70f14280806d00ce06942449027073a077c0ed845483bf019c0d281de873b019c280839d027a3d321cec153087e0f140148019091a0e6421784210912019c0d2850100d601a402e839d21ee41148518fef0112064c25280d1123e11542bc8003219915e603590a300d2411401480190732108487b805d0d3a43fc12b90711dd50e761e28029003212341ce848900ce06941b185010986247c22a85790d521db445c88c7117e1bf42998980923f409c0ef448d80ce0f14280815300da01ac034848d1e9a40447fc8fff202a164c22a86a909c23cb48044489878a14040148019091210ac1cc4501878a00a400c8501123e24f44b3842b0732151c227496780da019c4a28f89079a438a4a2c3cb078e3e1a49ec91f0a020f14036806720263e34877900f0792439248fc501123e151c4ae81530aaa3b442808529123e14fc2a48547078a00a400c839912ce0ba416d893d00d6019c22c847f0f7e21fc4c18945118e0d9c7cc90ab03ee42224c1c6df0ded24f64a5896112de23cc49e845b0df60d9c3ab847c92cf0ba4806894b09aa25ba48fc50102a6155476883c5089e10ac2a685510276259c48f82eb2305259e03680671ea640841e4901a923f0f1478e900d129514062808153078a01a44b3800713063d1c7a483c907963d3c48f904e9e9f054c7a484a50aaa34627a4c1530aaa3b44036806b00d23d248568f4f20693d260a9850112ce260c7a38007078a01b40348f4920a20f3448f904c9e93054c28085551da201b47a490d31e9f127c4b84f4b843e43027a4c96703f2054c4c185551da23cac036813b20413d1e1e28f4720461152001c0d503f209243ec8eb90eba000c0394f478aaa3b447a3806b00d23d2486c90b11e5a41527a4c5551da23d1c1e2844f08aa1a24036806b00d201748699051215a17d406a819303f20924210842f223a3fcc044843b23ba08a48454f4780da0f2c7a48f47027640927a4c3cb00da01ac034849f099640ec7fe90349e8f01b403588ab0276400a4c1c96700da14040a985551da201ac034898321de410484f90c91e5b12940fc88ba930701b40a985551da201ac03483cb207e426c4c18f2b893e22ea4b3c3c500da) (ReplayFast.packedGroup 6 0x34ba310c36d06d62aea28dc0ed0a3517d60df825503c1163e4e089c906da270a2c5c1a31d4105d629881748af716b401b456b86a24632246c5e3077910c6399842385d21c0a19dc6570b5e100c2e941db8e7225b207ac25d03d9025e32685b680bb1b742cd89350df1006600c894f099a252a00cc4d30992258a003c5d512d5000e0348067078a000c07a8097000e0fd402e801907960f248279055204e076c22a8ee9089d076e02e800701ea000c04b83c500320f2c03483c9209e409c03383f522e10066034806707ea03c41e2806b1ece3d741e38f611ed622f48138f65003218840ed8ed11ed2127419d8e9112dd0cee03480671ece032401284d50f02258428681b502ca3d6a0edc06900ce0fd42c24019803222ac24e81da8663153424b42ed82fa02ba175c1190f1247ec07b42df8a5a116c23e402990ee14b422d8028859f06fc499428b8ea61bf208bcecd0af9028e2c084ff0ad5027e1988320800f001c02ec145012d00a640b847c800f017401485871da2163c2cb80a301ea0f241e58007078a01ac855911512b23cb4711405d8052163c2cb83c50146001c814402981ea025c014805d0aaa1294768828a80bb03d401480a3012e18dc1e283cb0792001c035844f1c36115402e886b0e6242c44c5869913261754895405d80d62054215833305be42ac88182b711f900a64c383c5089e104c07a80a30796000c00380d901e201ac02e86fd10fe1f1c01482ed216222f404f91271fee10e4068857b0afa064c29b811680530f1422a86890006028c07a83c9079601ac35480291c4642ac80382cf049211042ea875d0fae19d2014c0f501460f2c37e887f0f8e0f142278455000603c421582eb1cf200a4252857a85d701ac78488b901e714cc2be40298006028c07a803d079603644b186fd10fe1f1c2bd857d050614cc29b888d0f1100661e280c900da01a40148019097203cc1cc8e8d0ad9028e00180a301ea128404b80f105d6161c68c42eb878a113c079896309ae0a2e174896e81e701b403484b92032155431b876909a213544c240a3812e0b941e2800301ea0bac227841300ce036406580c9037620540b6833b1e8a010c079849b08461e2493880a3013a0864069828b1f01108e033806b1efa032c0648e13023620fc7ca40f380ce03d4064800305d606ec1e2844f102a0cec7a2816d01e615bc7d340f38006010c06c80f501e60a0a19ec32f0afa1f1c3f1433b80ce140c1e282c71f510bae06c80c900ce009400c85730b0e3b447d38193087e12941418791036a1e2c452855d09fe05947b8816f0a1a3d147d28153884e02ba04bc067012e03d40a989451f1a0f142c9844f01ea019c0a980971f220f144a28f8d0b2611540d2833b1e82108c175433b88620b1a175c0f500ce025c7c584390112000c0a98f8700960d144a28f8d1f2201a47af80d900d63de40d283c500ba123419d859308aa3e4c354833d1efe3db4069818b2605054e0338097034a0f14175842b02a611544358f90891b020c03580671ef2017439481bf1ee5054e00180f100d2019c0a942eb800603c41e2806900ce113c0a9c5930291027e813842f089e114439c86210e61025e1e2806d012e034404f897f1c9621c47f7409f812e03540688067034a0f1404f848d1fc9027e04b80d101ea0f241e583c50d52114422a809f085e164c872409f8b263fb204bc09701ea0f24035809f21324d1c83d409f800600f404b807300ce06941e2809f0eda409c06586a92636114422a842b1c81027e04b806b21464d1c841409781ea000c01e83c5019601b4035806900ba009c3ae875f0faa49c404b897f1c96428c822859301b2113c2098421085e43dc7f7843906960fec04f81530c2e086410890bc812f025c1e28067034a0bac2c9844f20c21152175c067000603c4158c06902910a0e0c984a50231025e07a83c9079643942c980f5079201ac84c87650f821d743eb9213078a032c0368067004e115404b86890d52235486284410baa09340fc827f24ce19c410c8ee3216d03d600183c500da01ac03384a701ea0ac484d82eb0b1625fc2c9844f08aa025c34487610d5243d4863824d01aa0b3c3b287c105060c9440a886a8b1701b415890f305d6000c15880f5007a0f14034806d207e019c25380c900ba164c246844f08aa025c7f584210d121d8435490f5010603448768073218e093421e875d0ebe1d943ec92710f82064c14190f1064a2aba175c00300d20ac403380f102910ac607a800301e20f1403680690052006434e82b1028a162c869903b21ae1a9422783990b0e137486a82eb1e55162e0a283c50562000c07a806d00ce129c2c5848d00da019c25383c51142247c544458b8b16036406a80f1078a0324036806b00ba22cc7fa88bd215e447c12482cf0eba1d7c91392711c2644241998aaf0bea449245ec029003222ee210915f116f3a341cc48b38d3a0f14078806d0052006481386a5089e11441cc839b09ba1a543028e8d0b82457c17585d3117622dc46388bd118622cc1f9911c8d4b409c0368067094e10ac8b890688beb064c773458b81aa00f40368067094e0f140358069206a07e403990530ebe1d9493887c1091a3f2c2fa84130b16027a2fac06900da01ac81a824908a21a2413f858b845240c2246c019107a0b1a158c0f500da0ac40a285f48563)))) (q (q (ReplayFast.packedGroup 6 0x9ec5964ed59daa1a4281fc103055540f617292bca077111c39f50378cb6171281ac2750d1d40c640b847f01e20aaa817c6fb180d40ae8fd87f490cb09dc4325029821a0aaa813c057030d409646f85c2a0470b8c383502184f61a3a42fc2770d1d171e1c685c68f271e4c42f501d8a72358280dc27704ea2ac280ac70d1c0d404e1b391a2a02321f43d485d8a01f16848044e858cb63a12759ceb3201b09ac0f5500b83821d0c3d992e8a0130edc7594d9d8dbe36726c4c65b0b95354e6a98d88a00f116c1f984d106ce11f420c87a51031400e32d8eb6a0034004328864316cd40066a08645169d1fc622d87f09ffb116c8a24d899b1214d42958d389b1334ec2978d889f331c347cc4ffb9ff6190c3228b529ff7357c3288b7a914b1efc452462b8c561be26dec6e10dba2f826c2cd9909ae34326becc0509a22f1a1cec39d0901343e6878cb09a4709cc1954d0f89ae3232681cbdd09aa2f024b0cd0f12c2340c6c24d0f9afa343c6914d7d9afa365c2678d069a1f132426a8d0e9a47348c2638dbc9b0b36142658d0a9ff31b8436e8c0c9feb04442a78ff3892e3fbe36882aa9fdb19843668e769fd7125c7f2c6cd0b9138360468e0c9f971b8436f8bae9f570fcc7224fa98a6a14ac5e7421184b608427d3c6df0dc22faa7d2c38f1f470d4c2054fa19f42190c3228b5c9f432e3c3288d749b17362c322863f172539162ab8e4522612d5e5ab86430c8a18fc5ac4b8d971a191431f8b90961b191431f8b0c9f3f153c08284f309313e7632d83a090cf19844334f9b97ee14bc5e84515829614527ccc70f1bad3e5e27d91849f2b1dc43ee832e971b380c3258b8c9b1738143258b8e9ae314cc2958d8a96af2d5c6b8865117153e4e29b853514712d5e324864b16ad37ce6f9864b0c8e2e026f9cdf30c9e2e2a7c5c05501593e2629a852b1aad3e1e327805c9f07117c2884f818de216b43694a0d941a14ac5074e578daa395a7bac3631dbd3dc68a686f69edf150423284911d1a0d4c02c839a9edb196c2d085f90b853dae37786d29673190459c4f6989e6124a7b2cf650a6a14dc51b4f679ece328429e8a0e9ecf14d429b8a069ecb356c29e8a669ec73d8c6b2853d14dd3d8e29a8537147d3d86139915a9ebf36342978d469ebb190c3208d3c96c32d842958b629eb73d6c295853114893d6e6c4853714853b7e3208edf125d3d6632787709eaf24bc187c30f10913d4629d8f509eab169c2e44f538a5a14cc6e54f518a5a14cc52f4f4f8a5a14e46ac4f4d86da3a2a7a5c1d7229d354e29685390a66354a7a4c52d0a663732384c7330c161c227a3c4d317fd2ce63228b389e8b182c27d87089d9b3b3442445d7874e133c2eb4f438a66278a2ebc6f710fa1ea42eb4f418b361b748a74e6b8b9617141c98e6a845713ac11541258de6049425d4f37812605e2478c41d11e216f2799c6dd0df13cb626484d31b693c763208f1c9e57026420e4f299e52193c3268b569e532e043288d669e3b19143218b549e13115c2414ef381321dcc3da841c9de317242e2860707313bb67768ef1145e14d45224ef18a6e14f469d4eed8a7214cc29d8a349dd3326c29e8a089dcf09c411e4ee38c82328a76dc1f506553b4e32186411ab53b463218641146d3b363df84849d6f16842fc85c49b8337842628dc09d671bbc2f64eaf86b2102a756cbfd0df6376a52ac4c914a939ee8c785b89ce71bbc2fb4e6d812244dc248849306a603fc01b4e5d8a9a0e447314e4b860e265a49cc003127124de0018936927b1b7c49e4e45904a39b2709c4d31c261bf2720c271065d38be97d86f69c4b19047224e238dc21be270dc1ab019d384e43f87c71cb937d637784b69a271c342cf86dd10da344a6efd1551c7d02f602180bc83a307442e24867870a219a6cec4c91cad34663e3857c9a2721dc37c4d03899a135c6814abb88de1b4a557ce8b10ed1f7e3ef86f8906b208c41a4027804e032c10b4aa18afa469437e4a8986d6468a519c3850b91265e72c86fa93170e4c2e449818c7e37e24bfc4d109a634a24bcc25b051d25ae43b86f6929f1b5c4a7496387d6258a4b3c1c904c6085a4b1c3d90be1258626884d3098a344a4acc1970375255631f86411bbd254631f86411b39253e38686410b3a39ea4a2ce030c8e37d24a1c2670d0524f62668e5692673cdc799476989c23bca37fc6410ed112a636f84a882eb0bf40ba43e181b61bfa022c04507c124c60c78950923f190449848f78a8623da48dc19d1dd9200e1288802900310e44004561832a15823ffc2530ffd23b6130930891cb196447648db8c7e239246bc5331d5923560ce8996869f03441a741a18e2a05a40198713240e47c40d0800891a71954739451b8346146a271c73509c5231e08189169187013c8ba462784c6189a45fc5d50e81209e36f8827226122f627484b89173075c3278eae916709740f848ab8c8e16da452c87f239122862d186550b892236769863290e31a4476a86fc875b0d141d6483f84ce18bc34047419c5e1d020d4c1a90ad920560e289428f173acc17c82fd14111e0617c82fd14151db652e82fd18cd1d4e29687528ed30db476d47618ec21da432486471acd1da63b08df30c9a35c23b0c63f0c8619046b444a98992116425447538a7614e451946a58a8e124a34ec6e30dbe380231bcd2d0cd2) (q (ReplayFast.packedGroup 6 0x65c18e515da2ba33c27f5d09703ee3e125fdc65b0e26168c5fd4ebb8cb609044968ebb0b8a07442d1892a9d77196c120808f048617043538ef125ca1cc249bc5a71de124b632d82410486172414385a70b46085a495c24104860a1c10b486b85323aea014c86b098600a432d91ad022239e424986c91cea3fac49b8003125a133449551ad8cb646b473a86cb207d46b66c2886a845f080411750eda1da132426a8c8ea34b158c751518788ba461c1e151a3874e37228c2c21b0655454e388870d19094536387871118d93fae32d8029022238347f590cf872a433a880c38108ce125a85ac6510c8a31127f4c6790c65365e3288645194d2aee3778aba9ac745348804d459ac6365c29a8d449ac714cc29c8d629de3196c778486b90d6196c8a985c490d700a47f486cb10d53fa67f48103054e0504281886a9d5b3ab46cc85391ac941be04891849fd3051495e4fe38a662b6a7ebcfd7216a3fa411190769faf3f5c10d82291fc53f5e7eb821f20dd46762998535193544062e285cb0d9e40a41cc50f58be2439c2af4eb782be440234dc25b04c218ca014c54f20f6196c75b90f50052153c2a58d848053152c2a885451f32153c29480291f421a6c36a88b123370bfc8ccc2f91655462e4af88d2a30f47ac951821f082146161a98036a0f70b946be4c31a0f630c426a8c4ea0f7134c83d50f58aa2151432d85a321ea4614469469b9b5e1a6c6f751858cb6168c8948ef1803e00d4778517381b204620c2c289048501fe03f873b030a196c2a78111259e1cc20c2c07f22e60614741517f83ba2b0234dce071a6a35ec34d8ddaa2e7196c39d88c30e621b1c0d285c91d2e0ccc004516f8c4a081a754cea900113e961af84089a07168c7d24bc19a06135c5e04d2385fe348a8b1cf8d219207e484f516182060522343c26d0d0d20b64168b94a2bb32241838c12a2ab1b5445851278b461722014d127005101fe03f91538d9e40fa03fc65b00fe17220aec15d0a412f065dd8bc109a62f1a8a8c651159545362d285c4a2870bec17f8c28a2771bc40a686d280ff400c03f5139860e3212895c03d00e943fe1a891029ee72a6c55383071571374e87f8f731ba6419a83dc4d718593d2683d8f48905b381c1008c8880ff01fc41651298c4619ec107511d8b8a1b3c2d285a70556446e07e8036a2070a6c14e8036829b0a7c0a6482d80ae20b2689c6d51a2543fe894911a9f4b43fc319414d854200da03fc14d00fe3e9474b4bfb97f617121aac5350af901fe32d8355047a440c2a7807f0d45440e32d8355047a015c05583990b4a1aa42e24355829a009c02b808b06aa433e1c0810511d5401e3218ca091d70404155829b006d23966b283f31b990d560a6805701560d8c32d8399006a0d5410b8265001239d405581ff0126239488185551b0a231c4758cf11956337467586fd0a6a190c43b87e5083d23ae6c288eb1bd636646f28d6518ea37bc38686430a721b7417c8e5691d73ab48d390cf1c0e40546d78c891af6190c36c82f911d53ab629985351a8d23966c28029118e354c6c2911d10ee433c7568e071a6a36bc6bd8def0d37190c803414d80ae02ac0a688d311ca1a6a894c1fb03ea3de288bc30705f2265a34dce970116259449c869a90b30444156469b88ca153c067815d033a14820a6c65b222e053411e86970d36171436385a510b21cc2891c6070b89077e4c381df12f543367c890cd03f2428a890c54f226e00dc07f8492a22f19642d191170b8939d62a58e74a23f061c0d5831c9b0b448488f8d84a22f196488b86972246090a893cc9919560d9c65e51258de6472a891c7130cb2445c34981830e6135f608182ac9a1f35f45f24c919922325c65d84d119b5324668784d509a63242890cd351b5e13446f7511f89aa134c692511d8f92205c88e82df17ce44cc62d511d97fa44cc636402999e2339c65e8cd10052472288dd0911ba63dfa88ccbe718b644cc65e5117a1fe445c1058659051e090a88bc6590b46171487f820b0d0a17f40558450a22b152c74851138a9e05142495111833a15ba887c5511c39440e2a2851ea1ff168c32c85c50cb208f434b90fea20311cc29050ff847a43f6130828ea1f3192479850f78156090287ac40906a617227afcf4f1ebd43c612d828ca1db32342678caca1d70dac83450e78dde17ba872c59d1209438e3708c108c5b07fc31650d58d861242316c3ef0c59434e1a883be8c53167431450cf9ff21bda865c6f10bdd32fe22d8459197d43160eb8b00a0af415c11a448181e21202860c54f092542f62698da0a173338c17f8b86a16f19145c350ad899a35fa49ec6d5127916ae2978d5e8af71bbc36985ab0af542a637090a8a1570df424b50a98b3a19047a54acf8a662b3a5afc4cd09a62d7a849c3630931422632090889d9b137c73c46ff86da3b3437f4f2f83ae3cbc37e508b8c9e19045b350898dee3cbe8a68f2e8f5b0db41b58cf883fb212c3d681fc9e933d246cc507b8a6614ac6c644e789ce1c1a6f9cdf30c7e19143208b82a0eb14cc5b050718cba0e82834c70d231e24ba82bc7bd10951f863f086908427084c348505584ee44d4829c7e10655218e4318690971709ec5c550518b3e1b9433485d983ba1762827c3831f3d3ca61f984189e3b3c74794504d84d6254a3f0c7550fc121c613d8870a08b) (ReplayFast.packedGroup 6 0x3ec27d1c4211f454c3e2108fbca61b14748cf4897832a06347e2851d1f5d0006000800d112d4c2e2c3856e87e30fc47d6530983f63ec2983c1f71f614c162ea834508820ec2980c3d509194bfe327864d16b94bee66984d319654be62698b76a5ef134c58452f599ce31fc1838c0ca5e7302c671830718f54bbe5a192ed96220c1c59552eb8df6302a972c59b0bb54b8e65e8cdd09a633c2970cb9516fe134c5b54123824605220aec54502b93c360688f0c8ce7094c339433d860214dc19e52198dd2420e33c92189f23420c85181f71f214b7e459923b1fd14b765f38c5b060e32f28e9cc6717ea0c1c66449ed99320c0417c89ec9fc31c4461c4fcd8dda474a7b5c2ff060226fa75ec05322e924b62e28396919b118c7b5489d913a2332493c1031c19222e048808f1115248e045808d1d79246622c84c908fd2446330892c920f1bec8d89132913b227449389231232241c10080910116023c04680991fc23f341f9814f12213a9639c8ea4925b15341c7892ca5b7151c2768e7ca5b313b435252d789c2042c80c4e9391ae1b6474952d58e2a14fc39852d18cb22302967c66522b117b636286cf0bd92636323863f131a4aec4cd48538c96214a793c08b011e3c9a16ec29905ba0a927cac53705fa1c447ca4e6b8cc239aa966c6c505494b2633085c28743197c1d045cf8a9a0e3c2e78e76a58f1c34321853d0ee14b0e36f8f70a5834b044fb853313e14b0629b853b189d4afe01984711c66490c28f4f89996214dc5044f719ee224ba626c5370a66291a4fac9f50a6214b44f849f593ea14ec6264dcb94ca14dc6e64a0d941a14dc2988cca8b573e242d58dcaa577023c048888ea57302bc12052b78e1a18fc72b52b5860614dc3b852b386da24ba1a7d2f9069d41ce839801aa56303640c98118a31314748c452af81b2046a40fd20d103d4ab606091fe88c3109c228401788c2005a955c57308a54aa62178e30a54f06448b950698b363c926f0c64120d135ce3708d72803300644b7497f9b3e25fc6f052a589aa4a92690cd2112fe3422952c4d71b1d47f602591fc9ce7439c73983b70c294a8e32c92a18b5218ca2ecc6e50bb14a7e91788b30d5918ae2cf86690c554a6e17c830722660cac773c1ff1dcd4a6618392978e220be48ad52958956157a4a9c26912a5162e719858b0a3d08be17d822e9d173a2c4b552938cce1a3242ec01f10b94a4602a80b4a51f1c4472b528d85360a92943c66321a14a0e33185c4a4ff15341c7849090c7218c2df51c983ba47228dfc46524611bce23186f3237d485e36f855723511fb62a7921686e30d1c1fd87ed06e149f602780b0a4f73aa41a98008a4ef247c26a8f70a4eb01642484fe98b523fa2939c6610b9549be2a78496a4db19e471448bf888222fa935c267042d499e37281dd23ad499689983070eb5498e2a68498a4bf1b6429d8770a4a300fc928468384da1a0a92cc1f90009026e01d809aa4af037c08c525581be055a929c1cf041d49460fd8072a49f06841dd524d89421362925c3d10ad5492601d8074a48f1b8436f8bbc81d303a40945241803a4902922c29505e9490e0d18162a48300cc1cd523f8b4217ec2e2523b8392098c0f5523984ba0a3a3a6c35902d5005600780150e9947de32a91f68587018403182c2a46f197c11e5231880a38ca917c26b03e148b608582ac8eaf1d5c4c144e78dd6139a914d103006e03e41535225821613cc24a5223857e0b0c0c88118a43b1c542a283a0a4371b4436284ba90570444746455d8aba055c908882aa43316a42f75217a26e124290ac4070a3d0b6616c91c6a4170bf43b848b185b236c2414c71510511f3e36a853d060222c2289c7cf0a250a060cb828082ff05fc0b240b980be02e20e6c1cd03dd48260c9849f22e5481621f8974a407023c13180cea3ff10e41a583a898fb0f3420a8c7c8eff00f43bf4855832621528fec345078e11ec1b749438c5e250a8fcc427015e008420451f78b4618ca8fac0d500ed47ce29a8770a3db1bcc4b841bfa1c2175486d4007888206fc00351eb87de174a8f4c5350ae918e60a786389ed3153c0828f68a3cb13cc74651c9852a0afa8c7d18f012d469e26b91a72391478e29984d32351478629d8e56a3bf0a4c3a351dd88b23c1678286f6a3af0a5418382bea3ab197c39d82890d59443e37882d2930b126c00c895b098a26127f4c6531fd13d6e055910e8c5319043144f519ea23d6a8e8c665131524be320892e9cef198473b404581a6011247bc65711ed3b861ed8ee0a34b14fc8d24eb78a8a3ada8a0c66323953a7e2a08e9e908b1bb48a0480984b220223a5c0610e95202e1278844800f17544058006800b1e9c3b18073000a078a7acc6d71eb13be636b8ef8a35f14bc3a74ed59daa1be28c5c27b22b5404e29c90129de3042c7014ebb80b20e6272cc129053a0a9a701c4f10d4935ce72c86f89ac709847164d0f9a1e380c3248d729a1f18fc3218d7697f703343414bc18c66189c2fb492d8116024421b45c1860e0caa03fc6c30d8a03ba014cbc11a1d009e03f8029004e196c121855117f60a1c12086a9235d009e03f865b0052090c12090bb125a17045fd8ebb004e433a2e0c07f005224b432d82430a8a153c6b186970b823bc48c5892a927b14d449e440f881e00228e5c5a70b8946be0e88216a35b))) (q (ReplayFast.packedGroup 6 0x3ed41358fc9010e079c12e8fb7075e4c8c7d6806104d23eec0c8877b00e2005406b817905de3ae200ac07f1f5e00147df84ff0a3a20047e04011801a3f14007c025005638b2006c0151f660034134894c801b3eec0028fbf01ae4c8c7d6800d10aa1e443fe9233002a3ecc0c984a500c2079c008928b04a2003a008c3af1f6e09744a6400d802a3ecc0088fb7075e0abc9918fad032600147df84a5006207bc00681ea802b00547db80051f7e027c7e485d5129a00147df93231f5a035c12d825f1f6a3eec15b881510a9027e00a809f1f6d00569918fad032600147df84a503ce035c1d780151f923ae401880a2802b0ebc9918fad032600147df84a503ce175498880148147021c0448fb51f82099c33640158ff600541d8407f80fe028c7e4809f804a00ac0bc868a80ff3edc4a683af01463f2404f8fb32646052c03f8fad031600147df81e701ae05e413682671f763ed415b82f103c2046c0ad843f09fe3f142b8856d08de4a72051c09f1f664c8c7d6818b010a00147df844101ea25340028fbf013e3ecc2ea93231f5a062c06b817904b6097c7da8fbb038a4cac17882b704ae126c25087ff1f8a3f0c3d192110146056a07ace3b1f6d027e018809f03c60ebc07a8fb683c7027c0f180310f2e046a0f1c0051f7e009401581790882397c7e4409f8062027c13482c503d5027e991814b00fe00c47e3809f075e3edc31d825d26360a8419c82d0813f17347dd8fc70bbe179404f80051f7e3f24220811ba6463eb4042818b01ae079c3a5409f800a3efc7e4844126463eb40c5808500c2079c06b803302f20abc0088fb7075e48ec981877b1f6a48443fe82f102b613fc44691f11f820d2c49883b105de3f12002c1411e7e22442e6811b055e4c8c7d681e7006600940158e3d04aa3ecc15b8fbb1f72001405b818b1f5e0ccc07580ed063237147da8fb7038a07e40f192130eba01ec1e285e71f8d00169918fad023609547d98fb9056e3eec0a08f3f062a22442e682af03ce05e42f58005013e3eda002d3231f5a050479f8315112217340f380d700660ebc0fc80052326046424d918d078a000478f45eb84be09947db8fb5075e07e4821425584aa224218ac31512ee3eea18ac3151e7e224408d82af26463eb401982b71f6617ac91d894092ef0c5479f8891006600940158179019e3b2c1368941a65218d218ac3151122046c9918fad1f8e17a47d982b703f23eec4bb8fb6862b250405d80bf112217349918fad03ce035c019807b078a463424d81192326001418a49418066035c05f93231f5a1d74913811909364c7a3ccd3231f5a009401581790f3122460198aa28f3322447dd8e53056e3eca08dc01d263a046c8ba8f3e82371e647db83af00664c741de85cd231a079c08d919324b20c5208dd3231f5a035c24d811a8f334c8c7d680d700661e6412e825f04b63ecc7dd8fb5263a46341de849b0b9a250440ad20110291e6601581790fed004612e803100211e5e15781ee83c31e6408e87b70f2e4a240e282b7100607841398310859f0ebc1674e3b875e17541674e399e3e02e42e680411f8e333c7de49779f7225dc7e34aa3a63a0ef24a6c025005605e406748099c52196410741e7929a091401881eb129a20247e4825903cd20264a68245006220224a6c0251f6605e4990487b87b64632306c60d1f8d095e12b84a50baa25322fac1f923e90c5e129916e862b3ecc12ac5e91f8d08968f7881482f30c5c0bc819b1f75062602091da82f3496c0bc8fb3056e08940bc8fb3056e09547e38189019a1e3c08e91ef0bea07e47db8315263517d60bc8fb3056e17d47d847e385f2499210bc1cf042d1e7e2d4862f0bdd1e0e3ae807a8cdb18bc10b43af81aa0c5e0a08f3e8593035492842258332065c98a8fac82f305e4164831682f305040bc41e7858a3eea0bccfad1e7e066c7dd819d1f8a065c7d780cd02f207b40f5887b0b9a0abc7e4866d088609643c781e7023a1e0c06a83ae82f3066c7dd81971f5e3bbc06680c9018a38e471d81c91f623ed417881b11c3606bc55189ab153a14dc18081790f3e1e7439187e3044a29ec720823aa30300fc7d84eefa4c203340f5801f23023bba930c2db1f713bbe0668f3f1f8e3ec40fd8fb71dde4c6a92dc1991f593bbe79f8fb903f60ce47db487b819a202699381ec8ceb0eb47de43af90123eda0f9c3eb03e50c5e066931703d5003e0078fb50762173477a41e781be02140c480cd062d004615781ea801b17341318fb504ba3edc1358fc900c2091477782510f06496c33a86770d1218947e38fc10bd23efc1d783b1078a0d1498784508017064403082b70016498494592890022079a005c00b001a21ea996c087059f0b3c7d8532b848a097412f8fb31f76071415b894d83ce48044a653299f921104221843d1f7e3f147e083b9076e12ac7e193290b523fa4446856308a94ca625583b71d5e467c80c856308aa16346c24a7f8476086c0fd8a7ea64f17947e353258382093c0fb81e2a30346047e342cb855e0b2c3368fac8b030f2c2c08fc284a3021c1289260a64704c47dc53218492093c7db84bf1f694c7e8c6931d87b63f1a98cd2511f614c5e0e582aa8f730ce47dc42c985923ee2339c625033e1ee43c68672858b0b147dc53158cda3eba989c3d71d79410e0439042828305047dc531183ea) (q (ReplayFast.packedGroup 6 0xebc0008fc10112050479f805f002200b47df81f90b9a45ac0c48fbc805f0044003800d059e3eca015cfbb02f206440ca8fad1f8a12cc985400b805a4c747df4001805a3efc017800d02f200b47df806d246a001c138802b04de3eec0088fb30492050479f81f9075e00142e6800b078a0edc1ed8001013e04a471c86f1112e1e7c8cf400b801a05e40168fbf00da48d40038271005609bc7dd8359012200447d98249075e001471e855f232e126c0058fad0962073c01b803900563eec0168fbf0abe004400383af001a3ecc124849b00163eb42598fc5032a050479f81f900be232c8ed402b805a3efc1ac801100da050479f8007001a3ecc0fc83af02f23b2c7da8fc707b621ec74d85cd00fe40b49968fbd242601043ae85f5079a3f0c25792951f5a064c7e24011805a3efc008802b1f9210f47e0802fa63a3a6a015c179005a3efc03680111f9210f47e08007001a3ecc12483af02823cfc0fc9323013e3eec7659329263a157a008c02b1f8a001c0068fb304920ebc0a08f3f03f24c8c04f8fbb005a3efc036801111cd00ae221802a805b00b40a08f3f000e00347d981f9049200bc1d78741079601c47e1402f8baa00aa016c439087e3f047e281411e7e00b41e283c90b024c3c227402d800e00347d9824902823cfc0fc83af117e00ae0018fc8801b00341348fbb04c63ed41358fc9048a001c1d781411e7e00ac1e28fb1010e017c01f81fb0436070403b875d0eca1ebc3e0819f25d200b413e830b0cd61f62015cfc7001a098c7da826b1f92001c0158fbf0bd20ef474d835d1f82186c3128fb504e200ba015c00d04c63ed404382691f7609ac7e48245000e0ebc0a08f3f00be1104051802b1f823e8c8af8617112e4b147d887b7033d00ae00682631f6a09ac7e486250882001c0a08f3f00563ec4339807b0d120302051c1411e7e3ef41e4800d04c63ed4003827114fe3ec203fc15b1fd23e8a017c02b1f6208ec10d8a8a805705049848f3e801b01ac00381411e7e05e491a8fc1001a3efc984802a801b01ac0bc80cf005e3f1c2f4800c805701ac00381411e7e05e41f7802b1f8a480c0678fb500063f24312807f01460f1403d8fb08147050479f84550b0222d203fc0031f8e1a7c30f88c48057001c0a08f3f00560f2c0018fc31f92047c12683af02823cfc02f8e350eba4c62015c4390112001c1d781411e7e3f1c0018fc9049a00ac8c080b88057050479f81951f7600ac3c1402d848e028a003cfb702f23f1c003802d1f661ee403684bf1f6a071435483db00063f2403f828f0522097c10c8fbb01ae1e8c3d392690ef20c5c4018fc11f5e157c24d8e9b1f9217749518ec9261a13fc2b08fc481af050479f93251f6100b612e802c800f1ee47e386a9000e48e47d940079f8e1aa47df81411e7e035c7e0815b1f7a0f247df8fc70d52035c7e0815b1f7a0d140018fc90236001a0adc3e502b31084228411b82824c1c79f40d79f7e000c7e484411f8e1aa403f834b01820eac3fa9269051e0a4412d82191f6a071418b4007800e3ec2060c1411e7e0f141e584550b263f0a03fc0c11f6617347e380d702363f242ea8fbf263a3a6c3548ee122d60a4403f8e1c823f064c0998fac82371a5c87e40d79f8e1aa40608fb30b9a3f1c06b8ae51f9217547df8ccf263a183c74d8ee100fe198421b40d781823ecc14280d681eb103457d40d78b9a3f1c0bc80031f9217547df87f707b600bc1de40c18b9a3f1c12e8ef511661aa498d828d0482198c307860d07d6470a051c21b04fd027e7d6819107e101ee01f824d075e22fc03b8fb30eba01ac3d78179049a067c45f8fb524063eca001c09f1f6e3f1c7dc817902823cfc00181f91f6609ac2f2893a800702847e183af0d2a000c03d8fb50eba1ebc0608fb304d6028a050c69503e501ee0a08f3f00f60f341e58fbd01423efa060c179242605640988fad056e3eec13683331015000e0a08f3f0d2a05e404782671906071c03680031f5a3efc0a28fc3094201ec06091ff1f8220fc31785cd1f4619d2051c17900d6179490186811f6a3ec430b819e81430d44980409f9f8e23b47dc407f88a2152422a4071828a3ee2015c17904d201c47da802b1f7e00b62f481ed005a1fda038c2690cce0fbc0e48ef51012259a015c7af0c4a00ac0cf8fb0805710f43ea8625100213fc3eb8fb70056173433b402ba44e00140bc88b3063a0b2c7d74015863a3eba008c02f01223f047e384391f7e178c006c3db077900160028fbf00fe3ebc006843f08723f147e0800f8a3a4592006c00d1f8a003c01580111f6600147df93231f5a079c00a809f00e23f242ea800b1f76097c1328fb71f6a4c4481687ab0ffa3bac9828fc122be3ef204fc02b00223ecc0068fc5000a3efc9918fad01ae02dc1d78fb70f32098412d811f1f923ed43c785d5044901c601580111f664c8c7d681e701ae09b41338fbb1f6a064415b8c2e802b00ac0088fb3001a3f1403f8faf26463eb40f380d70a3a3f04044801500e23f241368fbb03220282038c01500fe3ebc0068fc50a3a3f0427f802b00223ecc0028fbf26463eb40f385d500160ffc7dd862504ca3ed200ac02b001a3f149918fad01ae02dc1d78fb70f32098412d811f1f923ed43c49177002900ae0028fbf26463eb42508fc30936003448d8fc4802300440068fc504c6) (ReplayFast.packedGroup 6 0x118c03f84e10de603ec1a88490917f134c2c846738c9a19ca45ac5fd21a122ce6d286431a85225e48a890112ba22b44bd83070a2522461838d72911b294426a8a2c910f19243238d6c9107190c62341278416187a077c6cf0d9a049c077485f8cfa38a242ad1412049144e29d814f08b6144c9224815902a286a426c0d1110520fe29b881a90773824580827b19e120d61839244904f294429b8d98902b0c1c4f4480f9f1214ec2998a0e901b36b42998dec901730ec2698c3e9013350431f8d42900738143208dfa90031b1425e42178d8a1b2c368821682d305a429246e78dc22fd2084c6e7182503ee07d8109006d1ffe325885e8bd719342f541178a9e045a04ac6ef01291fee20092be845f191411747f78a6e39223ecc43920711f5e1ec886e8c3713cc30d411382263fba3ddc66510511ee632d91228f6f17fc90c47af8a9a42aa3d5d20f230d1e9e06892488f470a2491b46f389c21bca3cfc49d24091e6626f8e80830b197c0c24797830209523c6c65515cd1e0e329926c8d071c4c35f86c70cfe17cc38a919f0d0600223bdc6d91b391de632991288e97197c495474185fe415239bc6411ead175e36f85d68dff193447846a1820a444a34fc5390dfd1a5e2a78e6c8d1715cc83a429f853e3e02340c9570d420f8210fc18b24ad026e10f809a832b065479e42578d821b3c363825685cf1cdc173467b86a2487a33bc53506da134c7454675821601fa339c6d50e9e395c3f386b1120919c62798e7c8cdb2abc37e466b89ea4712318c6e7074e166c0ee85da8c5f1dac9429244891b1b948e443df87be1232312ce570dee1ad449a462188ca3da230dc10907161252306c6490d1903a6149886c81c703a407184928beb3b5c37c45eb8a723d322f3c59b0bb1179614a8f148bbf0c048c545dd86021d3a2e3c1dd215d16e63018f9681731cec05c458b9bb2053c53b45838c82193c59e42358606026429e87bb0469160636b86d91a1115c62d18027070a3a122b2c6230ba6099c34245618c0a40da25fc73307e10b9e17384b1854a1b14382448b829e4912237d1bb057d10f632a912688371c4414a886c881b11ac73843ff80221b3491843fd85c60fc62758f02879313344c1402b898a00aa1d7cd351a4a133468a43ab85321b4a1c1c465080a162c24b43398c8243aa199c5e5245d0c761c2927286330c644de82f913750c6617f82fb13d50c5e1818301166d0c5618182fd16510b4603690fe82d3058c0b481a30a3d0b3e16782d1158d0bbe705918c85a32af41678367157d0b3e3108abc85971c4490542c58c0e228205dc7f50ebe0ea405d807485430c1c64c428d87b6113a13ec0db0efd09be21d8ece84d31d3c35a85b684c719343218df684c3398401f425f85fa39bc0ba425580aa02ba08bc11704aa13d42708dc884ab045c2a6825509ea35ea12bce0b077d095612a81170a82151c29484c304ae13d47d58dda84af13d46f74255822e13d47034117822e15046eb85471bd614a426184e1242e371a08bc255022e151c2a0854d11ca3e6412b85291ab2130c27092171aa1095e2a085290986190c1f984e11b661b7c72b82fd18d9094614982aa822f151c2a0854d04aa045c12886431f3214a426182571a4a137c6df86df1cae151c17e8c7484af150412a8117098613cc68f84e1104e3452128c4f31a01045e2a08f990916153408b894712920944320807b1ad909462a6848b0a52130c1288e5705fa3122128c4c30dc22f648aa830105b232aa08bc5411f32122c29484c304ae045c1288dd10a8225ec4be807a84af190c12b42518c86094212bc5471312261c294825708320da403d8de284af1b5440687a510f21d441808cdd05b240ba08bc5411f3214a426186430daa095c20d81170d66097637b825b9a3221fa08bc643022e05c42be88352289095e3d2883b0af9095653a85470a9a28fc2a08a6507e629bc29484c31c8a138452e425186d2167447a890480f71cbc03d82499d2a0aaa123d1031d521b4a04ac4e9012908963118965048105762b2815c8437195c82e4209806a083c10a8267067507ce2698e5683db415c2dc41e78e220bf472b41e38cba1ce48a341e18ca649b47f491a10c61073e3898e9c839319ec06741c78c124b34383419f8dce13248ee4191a2060aaa0c4c36d012d05fe1c8833082f31ad48a741518b4217f42e341418dc22ff4094c2db1b61047e14c82db2249046e1db898e81fb414c34740e58a76288a06fc4271e71035e0488e2c8183378c3238dec81730a241a040a38cbe1994228409f88c649fa03fc4e11cf101ee1c08395091e23aa03bc29d01fa0aaa038c3030ca23bca020c38324c500fe33185c88073037c426402f8c024752016c4c9005711641b6853908f9005617f8f58802310145d2400d82260aaa005c0e502fd001e32b8e28800b160c8c44003899a134c6564001800600b47df81411e7e001c0068fb303f20ebc00285cd22d63ef40208001101e2012000c00b005a3efc00285cd077a0d0c0008fc11f9205e4036802f00563b2c7da86251f8e004471e888707f500160008fc11f9200b47df817900da002c017802b1d963ed4312800d1f66071400880070492050479f81f9000a40b43d187ab24d245dc3c682090ce21a24228841307fa13fc0a88014805f00047e08089005e001c0068fb30492)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x235e00c88e6819f00640674037803200da464c019226d22f6326864719fd22ae7b58a0506062cb2452c52d0a7233da44cc55f0bed225e2ce8f7108ee106a187c72106da17ac35886b3061e22aa04bc53906da19dc35886b3061e025a2f5c5eb12d511be0ee846e90a70fbc3c1451581563d6c0c383ef0a2920e62d48bc081cb14b407248379fc2345c6498b49178614b41838852845f08bc7ef4831883616d416f48018cca43da39bc6e11e6115de17c887711021f243e982f505e60cac0a781ff04e208fc51343359172075c139822f845e212a16cc4590e6d0b5e17d82f9165902d6324864d1a4d015605a88d900aa125a169c8d908790ac60858496850f00644359215006d097600c82d68463138474640fd84f603f2113c36d191907a62a1883083bf195c414416383fe08c2064c70f22ad030e00c810d2235025600c80ab11360a1c2a88281030d01b60f490ca8033006449c80c309f60b9a035c6af0d6e3c12034c6630d79006600c88c880cf1b4440040258a7e089a00cc93916da261c06182e5112e0064261802505b20b4c88780f1134647b44ae8995114a235a012c0191346130c012852916da261c44c890080332db406182e5112e019c00c806d00d222f40618ef70d8a49e2033c0c305ca00942948b6d130e019c16986db04ba268a033c0c305ca0ac40788897004a14a45b6898700ce256c035896f11ae205c41b857c80d7030c172889700ce256c47e82b101e201a4012852916da261c03688bd0aaa15dc41b881708fe115c04a899303ba3852033c0c305ca0ac40788069112e00942948b6d130e01b403388bd0aaa15dc41c88790df63994477406795fa030c036806b00d2019c8b190ef213e410419a90dd23520adc25288f2804b346444b80c305ca26145b68e0b199e032403580250ade0a940b186d10a42077c85081f7210126167058b6d130a333c0648067004a04f40a282a702c61b442b7852103be3e3a4c2cb6d1c16006403380c305ca3e3200cc9850031382e03680691c1622f270ac06b213d382e5b68555130e13a477b86db1346478c4ae4de18cb218ca6cec65d1ccd29fe53f82aa9a330b940614ccf8366030a5b6c1b9018529fe36886a4933f150474445058e72089a00bc505002d260e17f8307230a44ca4b8c6590e610c1636e89708187030c16d830492e318fc33485f4860b0c1449c494b8e1e46ba3efca7f20950c1618287de92533fbc701490989e622b68d986d110250c16182810305561b447b4895c913702ac3328242860b0c1448087df13461b840da89870a66134c12e47df9202242444d88ad12521b8418087df065d226e44d88c9125209ec4cf490d816e01d2484c3051345226e22591829133096c37d46778c9a19da3abc4c90eae0f2629d8b6c860b0ba406142cd8c9a166c8c741bb85f220d2061c2cd1252030c18288990376460c4c3894b079222043e988c711de378448441bb860a24e406484e90562040c0dd48999272032427982b1020a06ea182c2cd12ba24e427b830481870b3449c80c312b6225e279830582160ac2166c0c3134624344c3892908ea24e4035806909ee0ac40788103059a0c1426489831a32410484f8877056e205c6678898860b24e427b82b1020601a40368305112e22f44b84897925225c42aa8563112d0c16081892906020be444d42cd80d224e4486898709ee0ac4078892900d60b34169830523da3466264898310ee220440b87d323822462486c90d0ae6231c8c1490d89a624a449c8d191b3a2bf447986f711021f4c4868de185f2371e183832c9b3b134c299806d00d213a445e82b10aaa03c475a4d198a66134c12d8982999f14ec48c40c39e76030a065cccf20f9030e49c80cb1a32182c1478929019201ac0348321133e2404464827b0185346649c80c900d2019c27d91611c29333e2ea9084995f166c8084c2f8a620b2a5c2c21b0d9a39c21b8c3711c7d2db62648f7a83f707ec7be4b5f94fe412246ec10b11b92c7602c902695fb1b7c37088f28be70bec17e89d08bdb1b3c36286cb0da217cc82685ec8563019c15842658ba6188c1339252842f099410b4afb82163a0a4bbcb03060627523c9c59b12ed19ae376866a8d1f41443c9868e95cf153c24c468d8cd21a32572d1cb03dd1d6618391c90eb23cca56ecb5f16da13245b14ac780a245d255fc96121f508be3de822e957b488400445198a323e9255bc27319dd2abe139827b17212a8e36b86d91b3d1b9e36f86e694ff29fc252849f220929fe88384a1221528f6032844124b926ee22f8cae86e711ec025837290d711cc238803686bf0d7c435498f945e28f451887530ef5262626484d315b925ee57e8a8f04ee2ada4bbc7950f421ea42dd83cf03ee176a21ac4351c6118ae36e862a849f1c4464441c5838a093c10349678cb216c4106863292cb18242734957893e087a40ac815140525362ab8d1491c32384738494788d612ea4a0c303163124ee3ec91d923fd172e33186070b96450446f41ed85fe193c13981d703d924d624e849f208d24c636286cf0bdd24ae4958d6b0ca22e12495c64f0c9a2d6a0e9c20d03a52456202800691eb3fb493f48f189e60102237c46f065923b636b8647059523961838b1d24cd232e36b8de0918b068c903425f8e22097a3edc3070fb620d234dc69b051d1e361c2878c8de7) (ReplayFast.packedGroup 6 0x2c12729ce530a6e14f45e84e659cca294429c8a3e9ccb14ec29e8d469cc73ba429d8539140d38b67168bdd0a6e2772730c53b0a7228da72fc30105fe274a0cac44303292ce608591e48b07160c59c8cde9cb7041c4804e5393b614d44f14d179f2629aa67ec4f31d3d2d968458b650c8a366a626cc4d179614f44ee4c4d8a7614e44ed49af9a2e14ec4d7411b8dde046a474cc4d11d2363a5f7c6df0dc22fba672cce50c8a2cea5a5c5470ce92d1667e8b450c862d2a67ec6450ca233f2516ca2d0a7a34022c5c58b190d392e29e8531179d3926530852f146d39162988d549c832d5429a8b769c7b31bc29a8c40984b309417c82ff164d309659f82fb18490c8e5fd83228d6f1adc23e4e3b8a7614cc4da4e3986060c0453e4e358a7614cc5374e338a7e05a2716c53b1e85058643581611c6538a617e82fb134d387626784d51afd386e6718df7170e31ec70ac201120d2dc64838ce296c31c443868b248d171a2c5b0852d16e122ce1bf92c89013202432488b29c171c443868c229b6f13246db4d959c16365429a8d429c1714cc80e4dc58e1a381268bcac30a7a26c24d7c539135d2bae331824295af169468b4acd95d614cc56b498993122b326c0d1511521358e64d8651166134f626984c91a9534c61c48f9e9a531c4462d4d27989613346274003800633042648cb09a373fec269900094ab29545224d178b4e03ea04fc4e1013d342617f83011391308659d82fb1841341626684d31b0124e61bc893899ff19348f94a238c9e1d3a18cc31914462c4e17e83031625325e29e8d3c992714cc29c8ac4990714bc5214497a5b2125424b84df0a8215a261ac30113e530ce38a84650da52f1e464899497870c049634bc186c63dea5b6d0ad1b1d2b3656684cd15a12c5617f8b1e95fb15bc0d18524945334442648d0894470c0418c4a1fa58e252c52149d9a4ea124a4cbc52b190505362a786d1029a0e2c73142358ca208d2474cc4d0a76299a452c30124bd11b6236857a912f2f045b68a22906f0d8c7fa483586da3b7a1d7cd35016b2f2405a83af0b0230e457d8a2d1a561b8439d86d51a1a14ec0dc8d850dee079c43b863d0c9a205c68088291a3e20c622d88308b6b16d420d473d8ac6251a1d7c581016a0a8441a8bc913da1b547f08c391a5628b464c88370e7a34941d7883f08c6193432087db1a0234bc0a5814f2462347a41bca2d0dc23f842248d010c9a14f47984835979220dc2c089ed187234345168c991b0a132468a8897106a1f2c43c88a4912f052c0a791a51a3d20de2c089ed05422f2439ec997193116062c08afb016a160439e8bc90dc23f8461c8d2b1a1a361469285330dee21dc41b8b4d05121cec04b8d01259e02ac907483785f63d6239ec1b70b01179620385d28b032f242c08c39193206d488b91b5075d16065e480b5187234ac6868c9905f216046c28e4a8b03152c39c82f91fc2073c69786410e6e14b429c8d1f1a0207a638a88e8816b34d405a8afb05422f240f48d73193115de39f9158873748ec87a423f873602ac58a41e9816a30e417c8afb193102d669a81e90aee02d42c08c391b0a06e411f45819fc234ac5e48d331a1a28b4370864723c107a60d981e9187215dc05a823f9792343464c8d850992229468a8877234a1f2457e41e9987202d42bb8581047e34ac69986470e2a3f845e48d0d0dc217ac37b8e571a0221dc2998d250e7a07a444b8d2e847f30e42bb82a11a5634cc5e48d0d19321b8414a86fb0bd621dc4408d010f921f4c179832b03fe09c413b823f169915de41b8577186e0be40d98c968aef02d461c82f90aee32640db8d848aef0bec17c8d2b1a66343464c8b4d061e34043dd873d08a902d669a85e5016a15dc0dc8d848aef2f2437085810aee34aa2f2c5e5106f30e417e8a2c8bcb41ec05a45779fc234cc6868d1f0dee191c29692d28a2b154428a40b59a0a0a844f685e501ca27b415085811fc2229443b80b50f921dc42bb8647106e30d468d848b145103960728cff143d20de5e28b9913b222f44764577854216046848d27192630cc5e18d17106e0a542bb45e58b023f846858d291a622f1c61b8d1d1456039432385e49a330b2c43b4d059a0a06d46c24d0585420c6c30a910d028a437a452c6f90dc22f2205ac87910ee16047f080b50ee22294682894b19e528865108a1e99ff14ec2988d04982b19f406742a199f62ea467d82a1182933ee61c83071791226644c8e2899ef1b5c79241fd83fa22e2667c5371e61320e2669216978314c429e8cf696db14bc50e4b498216245a58ec10b238d22f64ec8531177d02d605a88bd19f52c562a78e8d092611a488f439b8a9e3a34249849908d2119c8d68b1d07352bf60a5883485af0b5c60a82ff1629288651584c91441268e36f8f3083db02640f640198032320a435c01910d51bce00c86f281f7006407d45cb8032172a42ac01910a9064600c819084c3006413040d78032035a2bdc0190af501ee00c807a848f006412341c9803207224cac0192275264e00c8e608fdb00643f6428180320a024c3c0192451261600c8d6292df006470d495d803244724adc01920dd24e600c91209203006488148fd8032433a475c01911d5053600c814c91f70064735469780321a5a46fc01911bd23ce00c88fa91df00646e248e78032396a0d6c0190359)) (q (ReplayFast.packedGroup 6 0x7ca7d2c97910013aa62fe8ea8967f1bdc43b8843125e0d8c2ce864110a23e943168b3e9f57364460b4fa5997217ac65449118e1a1b544d68ab1122229f27cbc38112013b9e2cf81dd16330e9c2ed45ad8c0e009a1a4c5ad004d0b0e32f873106364bcc77f404d83f2430a00bc6e11ee21bec43b86d50e1a1674436834910ea190400b85eb08ee0b0c39b40178df621dc4288e4d0dc23dc4844804d0b3a19043868c190e6e005c64981d716312cbe77381d7166217ac5974f938a6e4552773caab0bd62aa2453c8a711350c1677383049f1f350429a8d929f1b191431f8b3e8bbb18fc2ee4f898c8a190c5974e959d2a2dfa7c0cf31256e191459f4c8b8c7e190c6544c17a1723cc2161c2f905fe2c5a101cb2f05f6305a070c5eb24ee322a00bc6fb10ea1f0c43b87c90dc21b5414a81bb120e080c20d82c301c2005a73bc6411ced0ad622c86e105693df622b839c9d6b1bec43b88170dc21c3495b87371ef63ad27add0bb0cc61714367895c9e9b190c5eb4ed98e1a31343b88b078c8a190c5834e778b3a3dc4725c3630c592c6e76c915505f22c6a63ec5350e6d278618082ff138512a67a68e28856b167c68983a70bb60ad4254495da05225724edce4b13b6252c4f049d586020be44ea49b986020bfc4dc4ad79666282c66089118c8a4ad2080ce77122204022e7d0b51649040656b85ce801b0404130803f0d9e003247dc0d118f905fe368817e816b1bd405a409789a6025a3acc6dd0eb1042636f81088137034404d41798d5e05e2315c63f0c5522ce45988fa91fb23f47fa4d898bfa403a2d6c6071b11046e2fe811a80db16b403647fb8a861fea459c5a511652a8e36a8aa28f5f119c3d74e138a66384a134c6d704d12a863908aa080e314f403841f38a6607ca63ec04718f915760c7855c82f31c5c0bc43838a860e0a7abc4cf2585340e32c8d0297d742ec03d4261a176098252acbcd0a6a2faa316c8010c5a3d6a4f8ca5509a61334520494193e20bf44a049f193e20bec4e14c35986a0c0c17d89fc9ea70bf44dc4c35964a0bf44e647818f0230d460d4c19941e2cc417d8c18941f0bfc17c8b1893af275c1818b04862f0c5c5074f4d96660c0c5054f438b3a3d0a60eca0f05fa307260dc781183523f682f88fc9e8711648ef903098473cfc59e82fb18453cfe17f82f916490b6679e82d91f9617ac2c7cb310606282216cc5b30e420bfc18089c50b1e0b644e14f3d9e7a281c1818b2e9e7b0bfc18089c0942b3cf459e830314293cf617f830113993cb64f785eb0f15359e62a82f9196d27be4f78c1705fa281a525c2f9189123e637b887710861c8438f8f7111f2439479682f9193528ee17c8c7a945f0c0417c89fc93df0c0417c89ee8e3728bc1808c9a861f1c6c1878edf149a0db451d430f94720c0465e830f195528e651f85eb14a11c6e38d8a390602329c2f58cbc947328e42f58a4a99bf197c7524a3b99520c0451d471b8e3e1c6c6b38a710f9e337a1dcc6ef0d9e0ee44804f3b9f32354c8aa4f379cae1cdc8964f2d86d60da461d44778daa167476f84770e8d361e6c38d15099234321dcc3b90bed3c4638a8f1108d615ea78fcd930a6e292a6c3c4cf09aa361a78aca030a6231b277bcdeb0a6636a277acda10a66378a6e5cdcb0a5614c45374ef3a3620bda5fcca110a6e334a4f2c9e50a622fe2777ca110a6233325ffcbdf0a662ffa6b8cf531ae13bae4dc853716153ba65e9853517fd05fe14d80fb02fe24026b8cd711b253b5e6d4925f14e938a6656925f1415345e3e48e4924be280a4ddc9bb1959298e68b8a630a5e28e268bc5310a7a355a60fcf931a2e14f46af4bed8dce3cc2593c6d50e9e3cc43f386b10dbe1b842db8bec94f738a44d5830314f529365268301197114561b1851493f32c9c4fc830316412c9e17d82fd139127fe76b89f90602307a4e7cb2713fe0bec4e74b2785fa0c0c5934ee199460c0451b4a6d94da0c0466c4a6794ce0c046694ed785f20bf45084c978a9e325a767c9f90a6e31ba766cd6d0a7a29ca765c5391a79324e6498ad10a6a2b0a730c11b201a403a724cda918b632f42448b6a9c5f1bdc717887704e21e6c79b8242883b17b41da890082e305c420e4e459c9214f47224bdd9d9639845ee4ecb89a613345ed4d61829605da69cc80909a6379c3218d609807300c2698be2931f1d4c4c7853d0a6234e2641cc83149614e451c4c838a7614f46a0498f8e321c843a98c83131d3b265ff853713c93ad63218d4e9d671b7c3708bec94b333141808a589d530edc8a085a11d66046a6c4c3891b113a8e08582aa92c717c44b185ef24964352730c4c917d536de3268d409843172c74280f905552c8e61082ff05f22c8a6c8ccd30a6632ca4fdce6113f534166828db71b212db67968b6c97df1b745f74e858d9e0a6c14e88df1d09325e0888ecc93f7325c52349cb93f6272c17e8b2293f70c0c17d89fa9d4338e44d682ff134d3a7e74e89cb05fe284a74ec30106062cea5f0cc0109a62f8274ac48918e9386e70d8c0a9d170c0c5954e8988d63a8c28f8e1f1d5e12e2740cea1054d39f617d8c1c9cf30e2c1bc89009cdf39bc5e8853917b939be29a8533179539b666e8533197939ae60384d317cd399e15282ad021a2402061c0c305552e5e8a1919916852c0e5cb82ff05f22c0a5cbcb9705f6) (q (ReplayFast.packedGroup 6 0x2c82186c003021622ac18688f1062e252c1c890b70006042c455830d11e20c5c4a58391137b1c3439b8ecf0e1a1b5470a830716ee20fc4e44391821623c418b894b0dc21be422a810b0f5e153444087d325e60cac1388f27072126ee0a581bb18f50e461c88ff2861b22ac0858003061a1b84386894b1eca3cc44d6c6431ad9252e38686e10c823dc439b83630a523fca186c30102161b8437c8877104a0c5c59c84f31232295c51b8a67061a298248cc6d511450c5e18086e1062e29ca11fd05f02161ebc0bf92bd11e2051411f48ab8006445c2a7810b0dc23fcc1b18edf18f5227637a8a41099e288242ac70d1cca1cda2e5cd3b099a34da1c4c4c31d1a1fac1c485ca8fd71b8437c887910ee1c3436a8643258e252c39b853514bd172e2e584d7099e352a2e5ccf5099a33e22d0c6430f9d13de69f8cf31a6e13dc2cf8b188b1f14e45a944f79a7e077456144a98a6a30ea240ce1d14510e3e1c78db509ae34421c7c4cf1a5509466ad84cd1a9905c671e8e151c81044e1b1899e80071b847da800302e20944089870d0df221dc1c78f8d143632f4589925e871f0e3c87686e10df2198c24084a90b4217241b18cbd0a761d5c6638781256d12a643e87a915ae2272240c663217643b437086f910ea207443e87a910ee205c5058a091f8e281480984590b42281c2e491d106fe0d8c2408190871f1b8437c887d0f5221dc40b870d09ee0e3c2e58f8d09521fac43385fd1cc602cc798858f099224640b98ff68fd73e34386885524be1fac71c90511d39172e33188b510aa14ec2e5889d998e3ebc55646a5a1762674152837b071a24021c7ca0b1412285c4d68fc5099217f494389bd052209d486c411389e223742a3810b001a1a94880849902260e3c44e88ea90ab32e465a90511555094637089bb000605c422590ed0dee21dc7da82511eda0d8c65e8cc9102e0f2450d42518dc243b437b88770e1a286c12888551666191425448558dc21bdc43a881d10fa1ea43868bf90a76215472b88ab056a3a7a42ac64519ca0ad459642518dc243b437b8877102e076c42a8ad7195a331429d847f1a2603c41284ad790fa1ea443b88170dc22fe429d83c9142324641b180f11333266401f49bb82e2196c00184f10d93042c35286c91d4924962ce870d10da0a4c152417199c61b840b88925016a49dc65e49258dc2167432086f910ee05c47da870d0daa26ec155829310da249460d8e2893773324370800302e203c47da84450df221dc40b8e63123232f2492c4591979215665f89ba82e3000c7da84f10216151c249849911ba1b841b1846708ae042c36a86f91dbe21dc4928a111dde33340b88391872206420b8c8250fca328c771864307e605c48a24003800644bc7da870d0dc21b5437b887710fa21d43d4881d10aa2fac4078bc115ae0c6479886451f1a26f45988b2d0eae0ad41b18f6d19c92f065e08cc899170d8c1304bc190aa3ed43708003225e2fac407870d0dea323c5e08f31256e322c50b8cb90eae0d8c4544bc1901e44bc37b8877102e330c15586cf0f162f0401f4cc3901e44bc37b8877102e03c448c878a991f21543318fb50dc2000c89786f710ee2fac4078875103a21f43d4881720063f1c5fc8757123209261b180f104912fe66468cb51dce2aaa5f5c10b17f22fac38689111e6d2fe65068f67071e267a5f5c00d02023e22488c319001b2fac85d800d055644041ca890090ab1b84001912f10aa1bdc43b88431222323c661891f195924467da885500061b848978ce3101e3eea42ac6e100063ed4338c10b122244bc3388854922328344cf83631dbe2fe242ac70d1f923cda338c10b13fe0c5e37b887710863b7c1b18ff30a9a27b487289ee80073fb47da870d0dc21b5437c887710fa1ea433880031fca0c5c6638ad70cc62ab445a8fae862f203c37086f910fe1f1c43e87a910ee205c38685cb1f02205c40785cb0fd60c5c48890511d3e219c1aa8f3c8b9742ec2e582ab0d9e0a7442a45cb81e2041c07c89190b953f9640786e10e1a30847f283191e613f962238f88984342ec61046719fda125608584f307130e2433884950e5e3f927f6cfb519921b847dc8003101e1be443f87c71fda15f46694fed901e1b847ddc6f910ea21dc38686d51f753f263208ce29f731be443b88250daa042c2798b3911e23ee4451c25111453f1e5028a0b14120ad45094ee38e1a1dc49638ee29f8b26b450b90511425228e2ce870d108621b4497845711453ed60da8fb49f7b0dfc4804cb39f7a32ca454c661115249ca7dacfb519b93f0e37b8fc190fe1f1c0794e7d9cfa2cda7dac6e11f6a000c37b887f0f8e03cc65e4fbfa17601dc15586cf10ab0a6c46f803e8b97198c48e89930b96215465c8aab0bfa414465a4fbd993643946464fbb9e8632f27dac8fd1f6925ae4b58f9f06c618844218825125e413c6988fb99946334c661830d19993ed67da8ce29f6f0e3c7fa4fb58dc220dc76f4fb39196302a529ca5312960404518431d8c0e0c727d8c6430e6d3ebe8288cc483b71c5429f81da9f5b3eb45b34a8b9516260e4c18aa49717170489c8af99a462e2c19545c195162be455282770b813eb6691830718a936de6db8d9a9e5f191479749a9952e3e4c4d44e61888e009a0e5c9010549046e2fe811b1cc2072c81f4a9d95622aac53e8a9d05f6) (ReplayFast.packedGroup 6 0xc34331880910aa0c04526889d136222d48288a4889ef1b8437c887d0f520d9418688770dea1b546109003036a13dc26484d514422f0c67a44f78dc21be443e87a910ee1b5444e8bc309ed0d9618686630dea258461088b51b0626248288d04861b042c00641d9802e130c37080030df221dc42181d90ec20c341b286c910aa0c0430e82538992094c51846c9821629fa1b2c1b506190c3e6d084c91b850c3600b84c30dc2000c37c8877061e14a4186886d04a10c3600b830f1d961c840ec84c30dc2000c37c88810fa6040c1868edf06c62b9c4c48d83137a349a0ecc219002e130c00186f50cbe1e040ed81b50d92076438e898e83b31b8437c88770f921c340ec82f903761cdc32086431da2053c6aa41d98dc21be443b870d0daa076426489f306024b1c45286411a99094e9598a5683b31b8437c887710a221d438686d51eba3cc4180871b113e290452389b11486167476f914f03b2117c1f9836504a61d1a3c0c01709861b8418785290f023d94436ceed1dbe042c8494781802e0c3c76584c30dc2000c37c88810fa621dc3e48103061a3b7c1b18ae72536349a187c01709861b8400186f910ee1c3418782510c823cc418089f10a031b5408588a284a31b544b98301258e0942187c01709861b8400186f910ee210c3868103061a19042ce8edf1e620d8c17c8ae71a4e0624405430d871e24245b64017861e1c7439080170a020c3437080030df221dc38685dd0a76274c70a8d168bbb1b8437c88770f923922187c0170a02000c386831914221cda161d00113c23cc20b8d277088a02d200bc501061a1b8400186f911021f4c43b87c902e2198c94d801705860c3c29d8a02861f1b8437c88770f92198c44087d30f010b0e37086f910ee1f2433188810fa64a6c40b887918b61c3436a81ab18ca17744f940178dc2000c37c88770f9205c433188810fa64a6c2808017061a21f43d488170d120b0c4e441718a020c3437080030df221dc36a8171061e21b429d8a5d08b229cc2ce841b140521b6332881d8dc21be444087d310ee1f243c0d29b18b50c3e280830d1cc90b0e294873903b625b44fa831b060e0c3c77f41718a02005c186800302e20b0c40e87810c8218fc6fd47818dc21be443a88770e1a1b5479888a514ba3d0c4ff42c38a921ce40f1878125e60c6c161830f9e26051c19441718a02005c18686e100061be443b88750e1a05c43b08f3106020c3c4ff870d0daa3d0c2f58a30861f000c370870d0ec23cc4280830d061e21c20b8c6e10df221dc3e4870d03b61e044ff87370c863b440b88d55029e06ea14bc6411ad9094e14b82528a0306d400b41718c82190c6204017861a000c00b81710a0221b418c8a29222e4b02514c6e10e1a3cc4508c645222e2caa436c6610dc21be444087d310fa1ea443b88170f924a6c960886d256e27264e481ab18cd272662b8c4b1842400c6168a9f1dce314a280c50113921c8438e88e9142238ec29d85332152271a508c70d141e3e4c56890a916c5283e4d890a913852726370870d1392342485b8f3093931b8437c887510ee1c3436a8641002a1cdc18089e11e862712280c6650a021b8437c88810fa621dc3e4893da5364b02280c6e10df221dc386878113fe3cc449e8501222e3182280c45918f61b8436a8500927b445c62847818dc21be443a88770e1a1b5432087370f163d0c3c048718e1a254452383010e6d207638689510e6e18761808a5082e3005c2a881031c1a05c415ac661207e1b3c14e829b0b920dfc1c9803682e30ad4001830d002e05c470d8003061a005c0b886e10df221d443b87c90e1a40fc14984771c910ad6001830d002e05c4370870d056a3cc43208e1a856b1b8437c887510ee1c3436a871f183242e47a18b1a82e3040c37086f910ee214473b80ab222e05c457580951f4905c66288e1318dd005e18680030e1a1b8400b81711dda0ad418c861d1e610ad677686e10df222043e98875103a21f43d48877102e1f243868663253621b479892b70c8630f461d8c471842400c61582b5188521b63c58781035728447bd4171861a000c386817103561874314cead0e6d187637086f910ee1b54322864320022d4458b84590a03241c30e841a835705c48cd800282e3040c00b830d0dc2000c37c88810fa621dc3e486f51f7e198c155929b0d9e17241b1802702e206ac16cc71d0c52324a0d5c70d0dc23cc475a880882e31be443b88170e422a846278f7b18bd005e18680030e1a1b840d58f1d002e3bb44e482d91e61005e78e870d0dc2005c0b88c16802f040c37086f910ee1c3436a859d05560a4c00b886d08b2283c39b8c9321522d3c49e8b62835706ac18680030a023bb43868871135a1cda438c30114e5140618681ab1dda1b84001870d0c823cc41808a3883570c340018a290356445c3868e3d1f6231020d5c1030dc21be443b88510e1a19047988f3b192606ac49182ab0a0218a64388d9484a739343148e2504a6402a514c00305f20c343708c7b05f22a8450bcc4f0bd630fa280c6d10a8a197c28088e7047914060ff8e2507de1402186c30d1253042c49449c99e3a342479848ab89e222b2186c30d020222aa4dec307259524468808ff3072a23aa455c6e10df20c3447e83910216003443f87c70e1a3d8c2becf310afa3fea1c8c10b12210c5e4de8645222e)))) (q (q (ReplayFast.packedGroup 6 0x8b408d81d916a508b65b18489189d031e37086f910ee1f2426980c7169e0766244880a80fb005c0208003236a016c370807c80b730642698e7d05f22c5200bc04100061c3400b805b03b23bb439b86410c7e190c69c822d1ab634ec61084d519f108b632184d709a633cc6108f5c83b3130c085830d0cea08c473f85290fd60d8c4658d6c80b7005c02080030dc2016c18086f910ee21f442187a903b208b45228a3509aa4acc5128a67136a30847548a6d20a229a2116c4d30f150766261810b061a39fc1b18edf13fd016e37a86e100b6324437c887710fa210c3d481d909a632849598ab125f630847548a6d20a233520ecc6e10f16016e261810b1cfe0d8c1868edf19c5005e00180410dc246d408181d90df221dc44087c90fa6016c00b86631f7e4a6c61840178dc21be444087d310ea1f0c43b88430e1a08b47698737192608ec00b811b1ab508ee6c78c4f1fbe0c1c76d91d6845b134c11d405b83b2040c00191b500820be402d8fbf1861016e0ec82f90dc21be443b8843000608b402d8c3f256631ba02dc6f910ee210c8da8d8f1a76439402d8d06845b076417c8003236a0104618804109a6076417c86e1000646d46d0805ba36a3b7c1b1890b00b507660208003236a040c37a8c911f7e4bec37081d909a620d465041d9800646d4370891d1dbe0d8c02d40c78e1a190c63e407d8e1a1be4063887709a6401c0ec404180061c34370807d00820c641168eed1f42395a116c6fb10fe1f1c38686e10cea14a42be404180fa0104001870d236a094c314804100fa000c8da8253045a1c34321811b0e6e14d45b18e15189d094e17c82ff15422c7a116c645222e2c5a03ec0410df622043e988770f921c34370807d045a198c186929b1dda094c72b86430df621dc3e4866311021f4c16bd29b1891094e1808aa113ed08b603e80030e1a1b8411682531dda395c32089ac84a7042c4a582310fd635b2116c07d0006010437d88770dc20c041168f2d13fd08b6390871f0fca138408582311cfe24641b18ee11e52298203ec00300821bec44087d310ee205c3e486e10dea46d4081807d0cc609447df82ab2536354c367803f06c6009c1168f3b256e220a116c22d05be2a84634422d9542313a03ec003236a0104386807d045a1d8416c8736845b01f400191b500821c34370865f045a094c6a982971cad094e0208003236a01f432f822d0476040c37089231ada1c343208f7103e60d8c02d87ac84771c347ae8628845b1bec44087d310ee1f2438686e10c86046c39b85351b1e4a6c50b407d80060104370807d1475080e22d859105be3ff41f985110096036c0c7890e82371c3432185390e6d010638686e104763e240208f670632395a020c23b1f12000c38686e1236a1bdc43b80411cae076464d853519610106370823b0e1a000c8da8f8900822a7437b887d0f5221dc3f286f50e4230641018253184a4144591811b05ae3f0c1b38b37083e08b476a4253804e196c274811b0c0e2c8c0ee8ae5216108ee11d8f670e1a1b841298e570587190c655425384761b8437b887f0f8e27bc1aa8c1c8477000c02086e10dea46d408182ab0d9e1bdc01f887710fe0d8c3e38251102e08ec16f8c9f06aa332a128c10305561b2c7df86630a8a1cc4013873e847732c41aa8c9a83b31b543b881f30a723282063c70d1962326c32185351e610106001870d0dc2031c2c1804119a6328c29a80e1a172395a020c6e101c23d9c18c804081c31b848da8b2f2111031e37080c71ece0104063800319c61b8437b88771e5a138428040c780061c3437091b5018e03846c88ca30c86395a070c0c70c82000c8da81030e1a1b8437b8e571ee221dc29483631086383402d80e11965031e370800300fa338a02dc4e9020635f481f805b0da21b140ec819080fb1bdc43b88430e3e46d408186f50b3a16dc1b18d7d207e1b4436288f90b0213a40ec805b0322023c04580c7120608ea02dc0a500fa016a0ecc3b3026212f2020c70d0daa1bdc72b88771dc63b4200bc70d0c823b7c23c8f308007000c00b81d9008209442228d8684a3010408584c314fd010626186e10df222043e9887d0f5201041b288f515ba4b9c4c4404180822db427b86e100822db42ce86411dbe0d8c37c88810fa621dc42887c90e1a1994316929b13e22294693404189861b84085804124c63dd41c741d9802e000c0ec825104a606d416183890c8a190c80084c916a10e26001801703b2094c0da82510586215418082ff13c213244e242c38986042c74692db07120b0c3228643168a133c5a8438986020bfc7b584cf13890b0e37086f910f221dc38686d50e6e225c2678a53258e14c46a4425383b2005c37080030df221dc3e4870d04a62b7468d82ff09121cdc7658d2684a7094400b84c3021622b41c8838884a3076400b86e100061be443b870d0daa3c741288929036a094c4f082c313f6283c4d792c721522d3a129c8430e1a2294129425184a22db427bcadd21522622128c4c30dc21be443b86d5021613dc451825089ef130c45641d9802e1b8400186f910ee1c3436a81d909ee187426486c906024b1c452863f1a9d1b2600b861d09aa132400181d90dc21be443e87a906ca06d427b830d0cc61bd452d8a21136618fc45a905114b2215230ec003002e076437086f910fa1ea41b281b509ee) (q (ReplayFast.packedGroup 6 0x3efc94d80271901025603e86630dc2005c37c88810fa621dc3e48003012a4a6c638409580fa198c02091b50006005c37086f910ee22043e988170f921bd429a809509a6094494d820318d501f60018d75008246d400180170dc21be443b884310f2027c6ee8d930c9a0db429c807c813f000c04f864d1bed027e29a8041236a000c370809f09a6025204fc5350082000c370809f236a1b8462a8d67251d01060018017008204b40b88d5f0a6604fa0b8c0410a7204b437086f910ee205c00181711b7208ee26481aa82e314e400b8003027f134c33186e10df222043e98877102e1f240d5929b18c504b60018d750dc21be443b88170082000c0968db9005a3772096c6e1013f19dc6fb4041800601041868da880831b8400180411b2635046db8535012b31546b387111e6101f66ee826905f231c2020c54f020a005c0018d7504c63fcc1b180410a6a37aa020c6e10df221dc42188791bee09a417c8c84802f33ac001c6e10e1a000c00b80410df221dc43e875500fa04b404f813f0bba025431f88a5226a274a04ac0030082025403e812d002e027c09f85dd0dc21be443b870d14ee362c452413f802e08ec096c04100fa02546f9812d027e005c37086f902e2005c0018041025a4b5c14b413f8006005c020809500fa04b496b8df30dc21be443b870d027e2294123873703e623a44e390a91c75091e020807d025a397a09fc9e104920b62096c1b50006010437086f910ee025403e91b51be61f2438685dd233607cc74a407d812a1b8402086f911021f4c43b88170f92005c00186f50cca01f404f8365045a42ec078810701f24a6c4c988b304c20d8c1bf838512020a94309813f025a1bbc1b3873d0636316c4fa8f09048d0d9e9608c3104621e2c95b8c5686cb01f400b82c3820608b215ac59105be03c428a407d802e000c04a804100fa0b0c37086f90cca4b5c1b2829702e321dc0b882b4852f1b8437c88810fa61e2c14b43658dc21be444087d310ee1f24386893d05b20c5c39b86410c7e255463c84d3222d0c5e18082f914050b66386878b12a21cda161c63f10050ad638688a514e501f600b86e100fa010204ac041002e000c04a809f056a0b0c18c844905b24bb46b942d98dc21be443b87c90e1a191424492c10e6d0b0e00b80950dea398215ac003002e025404f865d0dc2010437c88810fa621dc40b87c90dea398415a8c21045a4a6c2248c31258208c215ac09f0cba207214bd2dd0659046e047808b04810256020801700061c3437080950236112418c92d704923cc4320864516ca4be418b424991224b0208dc0950236005c2248041012a1b8437c88770f921c3412482b5217207cc14b42b58dc21bd493b8447075d0a5e637848916ed092600191b5012a177208dc641216d025600b84490006005c02080950cba1b8437c88810fa621dc3e492d7127a092408d871f0c824bcc6b9411b8dc21be443b87c911021f4c32e92d7127a1c3439b89ff24ee046a124c70d0f163cc43208da0812b1b8403ec6f910ee1f242a880ab00fa040c4dd818680fb190403e4041802e000c96b8041012a09247c683190e1a1b847988253997a14ec50d42498dc2000c00b92d700820254224880f06321c3479886451685025604a801704771544072c1031c1a0ad204ac0410006005c96b80950632160c38686e10df23cc443a8ce3197a14ec23b829513d502560da80410b06000c00b92d70e1a1b8404a8a9d21522d0a04ac5831f550106001801725ae1b8437a8041012a42ec11680f1020e03e4459899304c20d8c1bf8901070a08ec22485490c260c6c37c86ef1e2221dc123881708ae32f41ce848309aa039211dc6e10dea203c64886f710ee205c1188cbc845b1994155822d0d9e48f2118c0f1020e03e46458484845b42ec15581910d9e4742101c59104920b7a074ce191d0102560018017012a338c37092d702e232f204ac003002e4b5c04a8cbd19c61b8437a804125ae203c39f87bb19a2116c97180e8812b000c00b8041012903a636a86f701d221da04ac09519c61b8437c88770daa49dc38692d7101e190408d877081d3167438680e92061046e22389ec812b4b5c65e40418aa2040c70682b50206025437081b5236a086408d82030c7e010403ec6f910ee214403e420399b233842698b3e82371be443e875519722544453407d8b3a392c76f40419c26334a00bc01700062d2c02084e5036a031c18c8f5f0e1a3e8439b40418dc2010437c88770f92000c03e866311021f4c94d801709ca06d40638b4b10f21b54116820302363122101c2031a8d08b61808a028407190c50f407d8dc2010437c88771086000c00b870d1696080c3b0807d045a1cdc180878b13fe4acc51f422d96963992101c041002e1c340ed81b5045a1d4c101873702360a5a101c7530dc21be443b884306020be422582031dc2247c50e4203904a205c42192b3144e298426a8202845b000c00b81b503b62d2c3868f5d0f163d7c39b42278896009a020c017036a010473182270e1a0b0c39b422780fa076650d82fd1851031e29f85631d1101f60da801680b70da41134041802e2d2c001401780061c34020801700b60c6403e8d1b1dda1cda03ec07d09ae3fec39b85290ce901f608586750a521cdc78e87991689016e00b804100061b848da805b00fa1be443b87c9018e) (ReplayFast.packedGroup 6 0x34001810101ca38b2014c00d00060104001800d002e00a40798bff020a14cc5858f2f152d04165848f2f152903ce001800d002e00a438e87210e1a03cc7648eeb1e5e26a2079c10b05b100a601480419cd64b5c08588f1225900a629486fd005221dc085823f10863b2449783631fe500a637e887710a2210c38e8e2d17fe1674725892e804b08b485d899d054a041c7de4017801a000c38686f5002e04040208b0301e600a44338be10dba3cc4322802481e7000c006801700822c0c080870d0dfa455443f86450f8e2c240798b0a80830404330870d0dea08b4078810301f2041c13081f306c60e1401486fd22aa21dc31f8817090a2eb44ee8be31c5e400c6de40178226005c001870d020a05c43208040820b005c001870d0209044e00b800d00061c3496b810b11e244b4082d1550c82302a00bc0031606005c1348e13175a0be45ce4017801a4b5c11f8112801b000c00b800d1cde23f4729400d801a04140018e6a820b000c00b800d020a1c3437a91550dfa18f431f8643160e21dc5eb8bcb102e08c4155893704061b3c3a58bcf007e09447184105801a005c00186f5020a2f740148349048e198c6108ea918062f84182862a86932c0c0818fbe820b1bf4001810504d32ec417c8ba0820b000c08281f284c72eb418089dc820b21dc40b800d002e000c37a8b030cc6041417c8b9d040609445cf4105800621fc3e3835517550036006801700061c34082810b061a2c1c8aa84c31d1a2fb43cc8e7f06c6098c5dc84d717a1098e38686d504c6278c5858bf707e601c2131c70d0daa190c3b987b509ae3ca45df41058e1a1bd469891b5225a455431f864306922f5a006c017000600341868246801b000c082800d1605005e00180171cde394c8da810514aa1b7c1318e8d133e130c1b18f711dd1098e7d48f9a804b4bdc58540178e1a000c012801722aa39ac00180170e1a00948aa84c302162fb473f83631f65091e4dc89d6802f005c00181f393aa2eda089c00313aa3f2c7dc8670802f005c0018103004a1c348aa8e6b22aa130c8da8ae706c62c9a00bc003002e0be40898b9d17422e8c04b8b9a82e33d1c5ef41138206153c7f98363236a000c3738edf1815005e5d58017176501067359154804b19043218bd2802f2ec404b8bad236a2ebc7e584cd12d63dc41b48ba88007000c0898017004a091c37086f910ee040438c871d0e423b5a012c01703e6000c0da8c8311ba298a00bc0410006005c0128171142a2e3c6c586e10df221f43aa88790daa1d3c89a8dc4804b009422481f2804b1b8437c88790082000c36a8247142a00945ab874f0e223212012c0411f4207cc39c80410006091c50a86e10df221e408986d50e9e1c2c0128f98848f06d40f9c1130006091c0f98c1f02023c7c299853b14d507ce0208003048e285408986e103e6005c37c887711021f243e9810104d21cdc1318c7116f60c1c1b2913284c71b8437c88810fa60d9c13184d325ce445c55243679b8e2c92131cb6725ce2b520f9c0410006091c50a86e103e6098a134c6e10df222043e9871116c24b9c55242638082000c1238a150dc22cf46cb8262848f000c37a811300821b846118171048e1be443e88810eaa1f4c1348e610b822be41838b25226a3202134c8fd04d1091e66b85330a6a32dc7db8ca682e301040018c2302261bd437081710df222043e982471cc22e2a123c6e103e71be444087d322a61cdc6e385ce82e301040018c2302261bd43708b3d1c163cc46cb864b1cc233a2089c04100061b8436a80170df221dc44087c90fa6044c0f98a1502e229c45c0824718ee0c1c89982cb06cb088419542478a7614c46cd88dd1b9d05c6020800303e6044c37080170df222043e988770f92210c0b883650a520e241c783670a76091a1c7c10b09e212641b185bf1022260a1b2c003008207cc50a86e10df221dc39b83651df10e264e6853b0a622d9c46e8b7283e706d4089c6e1002e1be444087d30082000c08981f317024b9c57941f3942a1b8437c88810fa60e240f98dc713fa14dc63843898c9e224459241f3942a1b8437c88810fa621dc3e48ef91e622d840eb8a8a82e3193c5c741138dc2005c37c88810fa60104001811318ee0e245c041138082000c00b8f3f0dc21be444087d3022605c438e871903e60d9c2998c7107130c1c76e43678dc21be444087d31f5a2b520f9cb7b03e62d9a0b8c0030082005c79f86e106ce1c5c0b843678df221dc77c8f3106cb1c445b081d71549044e081811305b3154470687af02fe204a0b8c6e10df221dc00a8b8e82273cfc37086f910ee210c78e811302e23cc4134cf8f0a7214cc6af41718d6a1c440b88c4482273c7479f810310b2044c2d584650d41044e37086f90e6e09a40898f98852f1be4134c87710f2210c13442639c163cc2124c1791e61091e0018a748117023c0458f22808301040018017145e44e46b941ab902e20c20c4c4d5040505c662a818918ed04fe3888736825b132404fce69035501f642188170b6e1ae4241404180061b8400b86f910ee1f2408180410aa202ac03e8186812b134c0794041836a010203ec14b03763212020c0030dc21be443b88170dea01048da807d012a357c6a084d3236a350433182510406355a04ac07d0006005c37086f910ee040c44087d30f921bd404a86490cc6))) (q (ReplayFast.packedGroup 6 0x10762fe928682a305442fe841c8ce3075c1b24637a51a07ba316cdc11b3d18ae0ff89068c530c1c2ef42cd86da0b32312ce79244901ae7768bef1d0603c40354563a5760e5421e406b8daa01ac2b189f11a321be2035c6f710fa1d5403589cf13961a3461a406b9e621c44386806b18a9187e32a81ef0392472a2f2c5e5151a194456445c7874e171a30ec8c91c0517d613a85f48be7150c6ce438187022d6c3248b908bcb192c3248a808913122488f45918b22286417e8c26869325143208980814f0aac32b85510da21b14367829d069209940538405223d17768d18d348b9f1984367898b120117066bd853d14f116fe36b882e8b5f083495c45ab8e2220fa2d0cc73060e30122c8c30105f228022c1c6330c3e16bc20443818ca2192c6bb40fb870203ea236d2ff08d916060f9808f04ba179401b457d8d620d922bdc59903f5139671a8826802f005c29d84e48a2314447c1845b1afd0ffe0dd83ff2265158e69384c909a6317a244c0570911154e29c8c4e8a2b19e42d4900887ff07fc0a583fe88db35b43288b8687130e242368b408a271b5c834446d871211b2280c2f90ee21c8c3ee87d1253513de6148295176d13d637c88771e623d643238b9289cb14b45324499902a4b748e9875722b9120e40a853119a23c541838bfc87e7120c1f94395872a3e5a249c6af0c490e4e1c98fbc891302c488f448385f60bfc61343f396520be45a040e58da203921b3c7151d1d0c161b383f31bf108262d78209060911e663a8cdd060e301a23bcd21254a25fa236c30113a1107e3878bfc87e7191c3268d76873b1cdc605439ba2ba135496e402b9bde37246bd802b1b5d07ee32b8ba503f6174a1c8c8e30402244a1c7c4f509261cb4382438986060bfc50c43678c92191c6b54349920208241a443658dae39ea1b0c6530ef2174a1a4c6cf060a240218acdc91bde36bc2628314868336b42698dec86734bc46e84323880e38ca18ace071af636bc34f8dfc860b100c5d242eb8ade148216cc71118f50a26144864b0c92191c5aa428985122e0c3288d68851319343278b5884db37bc6ed85571b9109a632d85c8813f06e404f42678be60c54500409f85ca0ab404f82e5089e115409e812b0e76197441482a522ca486a131c12b0979098615586cf2505097e38985a9157611b401b425181b20baa123c7130b522332117c07b1221085e248872f0b91027e83d8afb013d083e33c878307363fa20edc6791071072691d833323ed05c62898d1e813f0b9404f81710e76073c32988b124f23a0c367829b020e41cc4c381b9035e07242e9833b080e154a0b8c2e51d0600a40ed80290c2a0b940b841fb84ce083a0f9c6330c3e024412e418983123c6c7bb81f920ed062684a81fb20d5027e1728189042e027c17282a503e61b1421881da83e70b9415386c5086206bc0dc84fd03e5085e172818905ca027c39d802911620a9415686d10d961b140788107045e06e41a0896109fa254c10b91630f4602b47eb8a8f150a269c5438a830dbe14dc8ee41f3a38e07ca111d0671fb2088c846423d8cbe0a24479823c845f1aa404f4227958e0ab20f9ce590291076e0dc813d157d062609c82ac82e30a9414d82ad1b62041c0dc844d115200941bf801b130d04b6136832282271b6412f403b9a3e25346924001807a00ec00041058c6e34ca072c6cf06c1031e0eb822e813f06e422a40418dae0ce2014c2e705ca04f4156401794a214c46c6400d99420db46584003801a000c607400d8006005c006810501e5003600180c70082005c014870d020a027c00680e5048e2c3408940e58e1a1bd485d822d004a03c407c8107054607cc18d88b304c2044c309836324f618fc2bd8be301ca3df2006c00d088a027a072cbe309aa2f1204fc09f0006031c0728105002e1c340f98112813f000c06380e5020a0104014870d0daa027c1238f3121c63fe45db8b111b12199c432409f8006031c0728105008200a43868ea91ff2027a089d15517ce13545e440c7801a005c01480030dea089c06384491899031e37a800d0052010411384e5002e000c36a81130892091c76c80c710ee1c3436a86f91ff205045888bd913d23db41f9836300e1044e001800d0dea00a4113865b002e30840ed90031ff2112438686f9013e21dc321881717962f3c0c48bb88083041400b800301e6041400b8029001a1c340018041048e044c5868bec8227000c0068029002e0414020844b0892091c3868b0702261dec5d789df179a2ef426a87ce80831c340b88041045a1b9c07c810703e61be41308f3110ee0d8c31f881713ce2f8c1e48bf08083198c38680e504a2010409689df179a0c043e78f3109aa2fbc45a9246825b1b7c09640419f960102128cbdb04c6268a0b8c44920062fbc610870d02261be443b8817013e190c11d8bcc813f07cc79840418082027c5d741138e1a2eb45ed8bcb13ba2eec26785a0820b06d400640e58c7e3d32014c003001a00a407281b501e72f9c29d89e881cb14a438e87210daa13c446e8b4b021612641b188ab13ca24bc3f389db11e222f47ab8be90a62277a020cbad09922eba014c017000600a40208c0b001a000c36a8be7067211145e4404180060104006402981ca00a45f340e5976e0be45d34041836a07ca014cfb318160db45ec40179252003601480170a52) (q (ReplayFast.packedGroup 6 0xb9435240f99cca316c6a38a511b5a1c4417e90f880d301c409480031142168c03485fd039242ec37a813701f21d1c22841718546089c18d8071061a198c37e8877042e205c73287eb04624b7207cc71301f2016494190bb03a61d4c4ad83570bc2234a09bc071061a4a0c03485fd122e04dc001822d0556198c85d817100ae1a6c575419187360a820b8c6f51cca361c4468d8509860a7436880030daa064416883231bea45342aa822109aa0a845e489ed02e230e2110cd47197a2b6c6d692dd0c92177a09bc071055a245c9418003039208b415580690bfa0c3433190bb026e015c57589790481085e44087d310ee1f2454d8aa725362ae209bc6f51cca1bf443f87c710fa1d5443b88170f920a7414d86c505261b441b192b905a2256c0ff85f72232199c16f8f7b08fa1acc06e8e33042e08842aa8137096d08861108ded23d235e2110c60d1a0247346b242178932319c3b682f281bb22043e988770f922ff4636929b19a101a603892830cc642ec37a84c10c2601a41c6837b05b6064495c8753041a000a038c6f501ba231c0818d7d05ca01c4155800301861b4436586c5087a195405381db04ca07b42a2895e83db1cc40da873e83b71ee401340c38d9e16942d380c281bb04a406e419f8e724b520b1ccbd25ce2daa06ec0710dea00ac33080dd013e0e1417289908277135416f40dd8dea01c40158101000610f41c281db01ba2edc5888be71792135437e88810fa64b9a06ec6f500e200ac0808003087a0e140ed8363027608242e785a30e26185c37086f910ee21f443a8881102e1ea43e187d302c6067c06e84d5169a326467d8d22833f20540cf40dd8202058c24d853b08fa121422b86b90d76037436986ef09821a240f682bf03ba339c6918b8883db4bd415081dd0bb2176c9118259074a211c3c74163a5ba058a0edc31915722a444db8a9b154e2b6c560853b0dc21c4418384d51cae0a2c110890682771b9c37c88771102205c3e986f50932361c09d81631016067e4e98d231435058e5b58d23197904ee57089b70eae2b6a038d2bb0036000a015c02b00e2058c08b846d0276067c0ed81c4822f045c7458a0283b72bec73241c5838a1c4479886b10dc20d940eb8b10838b2e9c59586e103ae09220cfc46d13f23b3409fcc7b027e302a09dca7b08da04ea0b1c163033e14a433a8e64833f0c640cf871108da3cc435886e117b22edc4f48c0b03da2c420cfc46d063231ec6148ba71406312459581ed0dc21ad4798416388da0c6409dc9b715962a6c553853d027d01ee480927880e300ac24d807b00e2027c93c8e8309d21b44362829b0ea60ecc131411785f60bf44e940719cca1b5418c800305a610f445083630392045c388813b033e2f645db89e91622026413980710ca20fbc391888f0f7a058a0cfc7110006185c37082950df23cc443b887511021f243e187d303b60b0417982f5057e087c3c49269038a348c0cf41dba5de0c1c0cfc651195504ee54d8d810e6d045e18c8aa7174e280c6248b2b0ca2026439b8e431c8e07dc1f48e1680f700ac085807b0ce9041e32981da80d714fc290402b80d6093c133813b053a0a6c36786d114f235ec5ca85c10132045c6fe87a30dae067c6d7836d042e3a0c0dc80f12522041c01583151faa256c3df83611e32382210bc31b22ba3f4c46c9086833f37f436b8d7b172a194453c824f04ce2bec085915d19e2380c41f8dee822f01ac6bd8b950ca217046e4826702760a6c36781171b5e1b640cf824f1d0606e40788e931bdd067e53c8d7b172a02643288b010b82304c127831b22ba33c42ef8e090cb6400c2e481ef1c0223640ee8fda822f04ec36786d10ac60e5410b8117056101ae2f28e8301e20f240358e65033e1c443e8846d17d9179603583c908da399418d83190dce1dec3cc8f30879301ac09d86d115f6042c18c8e0307920ebc373846d1ec61be479888770d6a1c444218c7b120a31221e4c6d10c4901ae09d829d05361f6c1e4809f02a2237c742843d16ae06e403543c982761f6c373829d05361b3c36286cb0da20c6418d800305a610f4450865506c6237c0e4826507de200c80188990522250c37c849910ee220440b87d31cca361c3c585e50e161d2c3a783c912662dba401c3ef06c60c643738e651b0e1bdc43b88751102205c3e187d30f16361c24c8d810e96200c405c3c91013319c664911717e9200e6b18da318b6499c5f347eb9fd641e23edc56315f6000a0cfcc5b174e067c63347d192821a7c0cf876c8f9f19e47f48783247646842f847b5936e14c457447a39bfa43145ca47998e223ac45538c7b03ae2caa3bdd2f323a64b7424c877b06da1c44624478b8dee21dc3f28f310e22280c5958f2b18911e061f288a08e9f42cc83681f5211d04ee155813b0549089610682248d1b1a344bd44c18cc21d3c2e24137826e1302270c4e11cfd1de6180883e8ec316a444c474b8ec2348c3a54761938627044e29013137d1a365578ced155e1a323a9c0f9020e00da3a7ca330c2517d632585f48e9728145048a0b2026281a3a3c8670b9e0dfc454473d853640fa38dc5350a662d3a385c70b1a8619445b4470b8c9619245a746a18d422aca364c2f90fb51a865548ab1012e2aaa034c6a50c2601a2160c6e1052a0b0234fc97705f63d4a346c275168119de17c83011355) (ReplayFast.packedGroup 6 0x166c03d831b000600ac20286570bae0e9c33391090ba6205423c85370475007e03d8003005610143c18ff90df221dc421801f02d203e675088b91d3d007e14e807b000600ac202878308923fe437c887d0f522d345488b7f171201ec001802b003e1c742f3866701f2469a0b4c4050f06112437c88810fa621dc421864f0102007c056d2e715ed007e202854300ba0d8c47b80ad003e00741b086cd02d102063278ab903ae22e40bc8c951426020466a429d80f6000c01584050f063fe437c887710860a5c14ccb111ff21be444087d325ce2a6a14bcbb5160a22e45494127880a150c79a846b1e1e39c40d186570d32049c067428ba3a6319c2458a5c84b3166c2eb41178e72077a07cc555170903162d48657047e10143fd885f0022083401b80c5019d01ee015809f00f61acc37086e7112a03cc5f384451cd61bf443b8817035611fa03dcafb0056096437c887700f6045c320870d05161c8440b86d701f20b94741892501e20a5c1658c6d08b6316a14bca51117e299208bc5431e6a1fec060d2791cb63a0a03dcafb0df221dc12c809f005601ec53a8ef7088e38144768c8480f700ac08b825901821c7c39086f910ee01ec40b86d701f20a641658c6d052e316a14cc81714a2299414bc8bf035703c474140c18df221fc3e3887704b2045c015829701820a2c8a6807b813e150c79a823f0ff601ea060c7c9013e00ac36b85b30e3a191c0608dad0682304414c8dd90356321a14cc9a10cca08fc202823b190e188c14a81ff041a0bdc435814b24610a5e04f84470055045e12c8117039b1ac435786e11622301c4f4869f1536193c29b8670822f2bec08b8259039a099c14587110e3207160e28aa685173cc471a8a51199e3662133c7170e3a13d20e6c259005607347a88266850f075c09f42678df221dc37a86d7229a3cc47ac8b6b25c22c4459581ab16e909962a68465080a0e0c0b48363006215ec2db42638c9e3cc212cc02b088a027a11fc0a9070e23da11dc6cd11c1076618b81d8805f19e4017413b86d604ea09fc70f15d100ae094802b007e096409f807d04761b546718a73047e378a12cc07d007e00ac4ff413f825200ac01f813f13f62374722413f807e00ac11d813e849308ec094802b007e09641248b4b1ec9096601f802b13f6092603e803f005627fc09f423b825200fc03e802b04761c7c121d2f31ae6302a11fd2f30b5631ea11dc07d007e338c015c129005508862d48994842f19341b68202805700ac18b802b00fa0762015c221042e2f6437086f910ee22043e487d312922f6403e80030dea00ac11d8c488443085c03e8caa842f088429e821700fa000c37a89e90dc21be443b88810f921f4c457802b140608ee32c929a84431934101836306da0da411087370e223f8462d8cfd229908865f38ba70e223cc4373810b09c1085e03e82170a7a286a10bc64d042e1b8403e8f310e2230a210bc07d176d080e36a82970d621abc79241e789ae19340f341ed829e3bca0f3c67306d2124a0edc30d047d031600e80c4839b1c542f941c98c0214520cad0e712c5058612c8194818b03140b0418983920a1a0c2c64d0c8e35e203ed07b15f601f207cca6f059631d203ec185031206e47b188b1007e3a0c07880f900fa2f646b28d79147e312437084d3110e079a03ec64d039a0db4735807d10ee388a0c4c1b91ec622c401f8c0b14e637ec6f18da10dc2221c26981e718f506160c481850f2e3a0a07cc0f90dc22f9a0e9c1790afa3cc20c4c8b10311073604b85eb0dc2301a0e4c08d0122148a0c8c1d7059d062600d86f51d06040c01541718c1a106433391ea80e3205c0384137826e133426b8d14826f04dc692415d8a9e0074087911e826f133c6df41358a6a3a6208ac711154d03ee1a7884c81bb474c15083a725e9030e83c909703ea430a03bc4050ac901c635b877080d314f4795403f80e204dc03488c700e242ec03480c3007e1bd40ed807711fa198c81f873d0d96237c06e86f51b0a152c0f640dd8dea01a403890bb0186076c81f8f5b00ee00fc39e88df0c26000c68181ff0da223f433186fd10ee1f2440b9119040603741b3873f02ba03ec4bc8aea81f7029460a858080d301c485d8069200603ec36886c50d9e0a64742803f072a45a408a83930269045637a809f0322130c1188d8709aa12f45e48c39022a0b0209ac0fb053201c485d80691d0a027c36590030da21b140e6817100e203ec365806921763a143679283007e0e5414c809f000606247e78529026a0ab20c4c6630d261a9c4698e97048504d60348071217603ec742809f20060a647fc86f710ee205c33186cf007e45a41ca86cb0da21b140e682310392085c11d8145101212f425b8567026a239c0c441c980d2400c07d82991ff21bdc43b881700e242ec367803f072a3a1404f86630462080c06e40fb80e201a41558221054a074c03880690556088480182c501f604a40e4823109aa2f246968ac118721d6464c423198b632f46d18adb0eb22f9a110c09f030a0c7412a41c9854a07240e9c2db0005072603882a5055610f437e88770f92205c07d822106fe0b6c45085a3055642ec0e481d30ea5088602c86631cca4ae4094823103fe446207dc43d00b2198c85d81010b5e03ea034c071217601a401f86cf0b4a169c3a982aa80d301c40348137813e))))) (q (q (q (ReplayFast.packedGroup 6 0x17fc21841698b42336a0a6c6d1237100060008074821f196c8b385c881ff0bfc7b040f3876a17b2040c465021e03cc01b808107a603fc24b406d80da231c083413b8a9e3a348608ae708d21222083c07b000501b60ca813b00da1bc42d4888b020e053461981e0820f041c2d486f10e260eaa083c6f10b52222c33c846508c6083c083406d8b52222c33c87831fd2194c10d840300da083c31381690c020b320b4ce5d02d1083e2d4871312ce083a036c783080616a433c821b11161c4c123806d041f04fc5e341958b520b2c7f486790a9e083c91d8194859716cc05682ca859b1b0c2318760859716a43c186791fd248ec30082cb028a2162165c54f1ede46842fb86c313b2124442e869683c318040f086f10f9d0b1619c8dc285832f942998c0482ff11640bf42bf883a027a158c385004d0ab60eb8a9885471bac383429f926a1f7a14ec20b04810a6684d843f21410a5e1c8899a851717ec38142878cc63d52112c2250ed109e60ff914a84cf168c10d42658c963c0481a425784ae434c2e142638c02041a12dc6d719fd094e6d385331bd1092e576853315b1091e3788fe90c4e420a11dc23b15a214b4571423b8a562b3a118c80112f2226a112c463053e1bca087c10f071649ba110c6d70a720b320efccbb0a66336a093c12703bd07b62af856b086d07666bd836d1b5d073638d858f16c507160a78c368377177470041899bde14d46bd417f8dae21020bccd3d0b9505de7f18aee82eb2dfc2998b6a820f1e0c2af810682d31c4c11041638cb23e7c3108f6907161b3411288c882bb1c4c4b8413f814a057209dc71306be1e0a09bc36b06d2326a08bc539196103ce49c87ec815b005407980ad0aa201ec00187130d46226a07cc5a9041d03ce00a807b0006154438989270206029a056c0ad017b06d400a40ad80f6000c32b8713002a1bd42bb40818a8a3adc0c4407ba0f6005203bc65d0e7646aa00fc64f0ce1005600a86f500f600ac040801f0e7e1eec0e68076810301ec0ec80150dae453404080ad0dc21be443b88810f921f4c05e864701e61dc205ecc870b1606ea056c07b03b2453404080150dae304454d89e917fa191c13d85311d31020600a807b176e1b84056401f80f6000c00f85a9002a00ac10d80111c22199c0ff86e70df221dc43e87c90eaa02f407c83ff154e020464340f98f9207646778a1b185213dc47682f704a6052c8df40bd98222edc54d80818c8e408203bc07b002a1be443e875510ee1f24421802b0006007c2d4801103fe086c33381d904ce099488c807701020ffc501853b038902066778ab90bea2d0a03bcc11176e1ffc588401f80ee01ec00a8ff90df221d43e18877000600ac0ec8081003e45346e580ad1e62191c05e401f80f61bd400a80770e7e00ac3dd801e80ef00ac03d80151ff21be444087d310ea1f0c43b800303b2020403b914d015a02f43238f3101e71ed424192ca817b2bfc6ff9267190d02b66778a1b19a2191c2988f3080ef195c38980770d9a1614738408190861b5c6088c0d13d22e9c323901f11da30bc1b180f307062ff200fc07b03b200547fc86f910ee210c001802b0102099c00f80ad229a13d44488f14815b1be443b87c90cae01dc1ff859916563d2c553401f981a2c4445c8a9a802b00ac03d80030cae1c4c20985b3003e005410c81e3015a230433c87831fd20cec1f781ff088e02d40ec80f9022e135c37e8877017a1f2440b8825120e31b409d913118b60a2c0bf8246822f1bd46038c75120e04dc96b8d8481f3076450d8cd119ba30a427b81ed227d02b603d81d91ff21be443b807b00061c4c015801503c6007c0568117027e21d43e1807b01f222043e9832d10fe1f1c43b87c900f600ac1838c6d132e0a2c44a809525b903e607c8de4827f22043e98877104a205c3cd8219180e2ff447f89e9065a0cbc4cb824b17ea22545d392dd1cd6053c18587f11c7e0b7c3fb85591c4d045e015807b0dae339c50d8cd119ba166c5db88251ff230a431c841b1992116c44a8230815b007c03d80030e2600ac00a81e31b963fe437c88810fa621f43d48877102e086420985b3016a02b405e811725ea0cb208bc02b00f6000c43a87c30e26078c07c84d704b503e623c8aef091a31d205ecdcb11021f4c43f87c710ee1e6c6038bfd153623fc4f48ba709ae05d40a78807127e0cbc0bb85590ab60c2413c80bc815b339c55c8bb719a218c409d8cc925ae08c200ac02b088e0052040cce7157222e45a14015803e01ec001802b01023fa422480ad063207fc0e68dcb0df221dc3e480f922662cac3278015050e3be207cc41f1eb22c42056c07b063201ec5068cd11686073438782628103007c7fc86f910ee210c40b887d0f52045c04088810fa603e409f80ad171104fe6e5881700f600ac09f8b4d16ea2a4409d863102d2058a09fc843002a22e409f40f99ff21be443b8843102e21f43d4829901033fe403d802b052e05e407c808082f32cd45968b3b14fa04ec3188b3102d34b5c5b74117889200aa00fc02b088e01ec001802b080a1e0c00f81170f76049c2d980b51ff21be443e87a910ee1f2403d8003005605a40bc83ff18ce31fc3188aa682f305a42d980b51ff21be443e87a900f6339c03d8ab90c6233220b4c02b0ff60efc2d980b50dea18447fc86f910fe1f1c8968bf5181a) (ReplayFast.packedGroup 6 0x2e005806f1c1e41640c0909f12ae464c3b1813d0072002c76187a71fb2165c7c5914904a9009600580250a7e016484d8139011d016600580250a92123c397805906a20e7c75d83d50d7904e609e8039004a10d47ec8181213e002c0e8849d0afe4282012c181213e00e4005802521364aa47ec81fd213a04e47bc81d10477127403741fd804a426c0c0909f22ce3de41e591671ef20d4c2108fa300724aa47ec8025213601643d387630eee07f423a8ebb0f020e7a0fec181213e002c2b9924d02ed00960c0800b24960f442718025090e08ec224927f03f908ee1e8805900163b0c33d850508a106062c9800a807300e40c0417ba2ce3de204dd08d0136424201cc039213205b4005817b20b205dc0c585870b26428484f89570f12484492a84ff0a1a023e8af909c808f42941269090807300e4068813c8073002c01c8593213d00e60bb8039093e42842c3800a8073002c023816d04761fe43b7808f013a426c2098415213a468427f817b20b2062c01c423ba326087c0bd9058811f1e7c037c587214101163d380d118b9002e081800b008a109c12a4045811e01147bc83ed214501167ec823b2132023c1e290a307b6426c1a2804501a201bc8338dd30d52114c2098f0d03ae3c2a022c08f21460f147ec87a70eca1f043af927120ce088c22984130089088e34486a90d2a4244852824d2455011678680450432088c8789090801704ac84e808f078a40cc85183eb07b60fb484f909b1ef2128412581a723fe3f643fc82552326104c10f893b20b213fc0cb800a80f33de47c88078849708ec84c816d11f606060c08fd88477023c08cc3e52145004e90692270752004c08c413d82723de2047c13d011d08a6209844e83fb1854851408f8216023c6c2909e811f023c0fe9110811f428404781fd9e061ccc22a411f958e3de2047d09f011e426409c812b1ef240cc1e6849f1a29023e02c808f213607f4114909f0476428424e811e847707f488842298216113c21581fd09fa3b0c838845483fb04f424d808f2136427c0fe8f79089e10bc2108fd903a242720fec05922e9047e68a83cb03f9023e0858025804a0164114402580b20d441cc8821011e4aec1de908d231a428c2fd809f004a047c001829684530d440e54201903e136a0fed1751ef103ee8338f7921461aa48488dd3045203ea0e8c3cb034d07161e584a1034f4ab43d34177825640ca0b4c4ad206505868e5900c822f07440d3811702d208040fe81c50fc609cc0b0823b159905860e282af02c205dc001824a84773ab432e8117034e07140b482010fc609cc272921d047505a60fe81c5055e05840bb80031d5a13946b8816904a6197490e41fd834e07143448117043205dc157816100060c6c0e88277060e1f8c10082530522077e17490c283a3058473641779d5a195c0e28161022e086427281771e9210140d38e6d1dea0ffc13385a3111e1f3433381fb0eaa07443ff880d0c0a15c20bbcf49038a3ab40b08117080a07f43c181a71cda077c1ff87cb0fce22e40bb41fd834e20340e28ead02c2045c3908e6d04ee07be183875b07fd07363998526838b07340e241df9bca14cc6d141a798ea14cc62d417584ea075c0fe41699b4a14cc6f34117822e058683d84e4822f07340b4811702c235143908e6f1122069a0b4c1ef02d214cc0b081cd17ca077c27281750e424574138826a83df07bc0ba416982c205d414f81cd015a139439081df058209ac0b48271852a200444d81ff04e21d6c179429f89ca0b0c77a426b98b214cc63941ef8252139416180ad1de905860b08174839b231c272415f82be11cc918416182c2073475641e98fc24b2a0e6c23109c907165f38533180d045e8ce81171941069e0d38553187d069e29984a882c31ccc0b084e50a520e843658ea682c3139434581e9039904b63748700821f3724082c29f16bd033628e8408810f1b746578f3280c713fc2b44009804200d48ba8105001207141fb80630d121c5438983ef0b2a037c19383c30d521a54041845d0f56142c94083290baa05848b2850880131a2438a871325fa07bc762863b03d610442e6832900121174066826b010e0fbc79c92810a16165422480650ada05842844105804245d40d28105004245d43898033006a043c0d3867f0d0604b42f18009094e256c25183c70142140a0d3c02122ea043c08281a7038b051c00441a78e2a1b1c35f8713004200cc01a83ef233e256c2ca85f709460f1c19382d50a05043e01091750e2a1c4c019803525fa18ec76281eb0822117415c832900120334135928107de256c8e78f390a16165425183bb082601942208461031a40141e14105804245d438a8343006600d40878327020a4bf40f783330c763b140f585e90822069c2e6850b08ba2af406684a7010e4a048e78a3d077645947434105834a1c4c019803507ee0414096926b17f60ca420891cf07760bc40988b99056e0fd2082c1a50d8e1afc389850b020a17dc1ac91e70011043e167802122ea043c1d783270bfe2f240109175006a07bc1fb917f1a59051e04f831a821f1c540a38d1d004e28ac0e2810e828f1afc39286050e020c9c0a38702859f1c4c04f8002821f1b1c087924e854713ac151414d821605341c742cd8e6a36ea165c64b20690a2e17484e2848f0ba458e421b8dd20a2a107c6e9032b)) (q (ReplayFast.packedGroup 6 0xfa485140598b0e113a029c001213a01640e2909e808f40cc2098001213a426c21c800b1ffe3b0c954817d20b2062c023909122ce3de401e80d500a6427c02cc3e310dd014e1e584a100ea004c3ae4047a552015c11c86aa808b011422784511cea02ba022c433014602c201cc5ff09f900963548695008d00764618fd8801f2bf42b440058bfe0732000c00f00023f64213808e8003003c0a180050936024c041800f00163ffc7bc80d1004a05bc82c800106b212ac2578281214240cc12280d903263ae422190a507be428a000cf790936007484c800f00163ffc84d88d100021d749069227112602fc14c917302d100967bc80d1000a002c7ff801d2132012c0078593004a234402284e904510096002800b1ffe007484c804b001e1f5c2558413214202747158176800b00740078143000a0f142af88d0800b002c007801d1ffe001482c816f02863de484c804b008a104c09c40058106003c0058fff026640cc06c80052142064c14082450072426c14c84a5004a3ae201cc00f07de157c073807280470a0c25287910ffa224a00ec159001f002c0078fd90072013c02c801d213210a41eb81fc803b017c0b6805906b2007482c80532142063c0058fff01b6003c7ec909f109e1df4011815709fe109c204405f801e3f6401c804f02a501660078fd90072013c0a980532142427c84d800b1ffe007482c80db001e3f640b6805902d6426201cc0532142007482c800f1fb2427c1f78ec31ef200e406a9091084e047c84d83cb00be05b40c1806b0d464aaa02fc49d00163ffc954802b213211ec100879e80a7003c7ec842700163ffc00e905901b6003c7ec909f00a6426402f80b3016249f40b680211ef2213c13e84090efa02dc27f888880bf002c7ff80532132012c00e905901b602140078fd90432021c010804f08163de4833861700be035c122820b211a070410387b30e860d1408f909a810f014c84c800b1ffe007482c80db001e3f6484f80af02da213c3be80230306021c79c84ff02ae02dc0c5877f04a640ca043c6590c2e05b428c90590122002c0ae80d7033a1624105908d12d2425c46b83370c6607cc2c182eb01de0c6a029c00f02d63f6200ec00f1fb20fbc7618427003a42840298517010e05b471080af01663de401c802101aa102c8488659067e45c44ac408780a6145c0058e8d1d86003c7ec8427213e3ffc04380af01664aa401090990056102c23d8a4f0cb23a441d08452810f003c0be8fd880a7003c7ec817d23f10076213851d0346033406f8021016219642c2856c801f427c048800b1ffe00747bc80d1001e426c1e587a700a641640b7827d013601bc84c4053803a3de484f800f21360f2c3d387630eee1d7c3ba875d241a0fbc12a90a100163ffc28e915f02ce426424d847b068a25d41d684db06e61104043400f87de007412a90a11ef2427c029800f20b1014e1ac80d100163ffc0b7827d031a04f484c401da13e002c7ff805306b24c4c84c847b07ba18d408c812f093640cc00e905907c2215c10f401da35a0d648cb8e9b0abe0244018801d01da03ac25d825f2619014e00580532136427c0979033078e426c1a2800b1ffe11ec0218ebf1d820364250812502e625d405f825082e711ec02187f50ff21dd48fd877706de213c26c8535082e05cc8db4125a41246543cf411980163ffc84f8ec30232108484c847b084a0d648cb8e9b0abe11ac1098947024a099e8b8845484ab3de40688038824b002c7ff909f213211ec80c84490b1a3db423b8125015a342c1e68253825e3de2109c4ff00163ffc259851d206641640c5868082330d648d0811908a1047e08f815b87b6428a08fc42723420d642308119889e3f740cf40e78fae109c7ec802581a20092039c3d907ba00e684e909f00163ffc7bc803d007201cc22783c500ea1d749068119213e42643cf909b051a428a039c00b1ffe00f4209842708423f6484c83cd00ea01143ae816d02de489c82c9209023d00e684f800b1ffe3de401e803908261114213842124c611247ec9099079a11ec0228d331e1a05cc32581b9191a09dc10940398ae6155484f809100163ffc7bc803d04a601cc3ae8763241a489c3bb92092066056c84c83cd08f61e7c26c909b09363abc8d083590e9a16a409480e7007206c460a415b80160d4c8af8fa31d1a056c225824d1fba24b42d1839682b7056c85142539ef20954129815b1f2109562b9909f00163ffc01e9099079a11ec03a875d0ec648343bb879f09b2426c24d835910f6428a129cf91049b3de483386890d52112434a90911ba6429406a824d05921d943e0922b04fe3f6410c8ad28497221482c41fd86a622dc8d0418d8122002c7ff80430f4e011420991a1019a13fc04d9058830304bc819417780163ffc24d84af256240ca0b5c4291c6202441a98e6682b30f8c210886e827b0f1474d855f001610840ac844f200613741cb409b80163ffc0b780db0eba1d7c01192710136055a09cc00b1ffe41640b78f7901a2426413e909f011f023c437409b80163ffc0b7818d212e23cc477809a823f387c819408f87d6428a029d09906a6014c1f388ba80df13fc8af406b80163ffc06d843f093a157427f915f213201663cf902b109d00e68d2806b02d621ec36185ee804b050c7bc400b82ee009484c8181213e002c1e283cd023d) (q (ReplayFast.packedGroup 6 0x19642d8820d01ad036633a837908c6186c397848f023623aa06bc4090c4503562cd801e81a70d2468782c3171903460848dc880af015c40c40cd82162bec48b80028197231c83d8002817f2d2400a40bb958234cc13a9044816f406c54340b1829e1b22057c6d5026a1abc76a400b8c7e002a051c64706d2218a050c4ef1055027626a866c813713b453f409386660582048c659053901a63288068811f1c4431440718db201c2046c52d02250226324813480131c4c38a8009081d021e17484b0810b231c05640838636077a03cc6490eaa1e943ca890506d216640b8401d902e209400e40758bf203e2039c29121ad01ae9498914804b18dc01240658c0e1e32030c2e91af9017e39985ff0ca619e43db92df0d590166174814c80af0dac3c940538b3a16fa028c9090055013e458807a809317ec09640478c0a16b2022c0450ac2181439c86c10845011632d8045028605140d281e4808b196c801844b008e0ef48b58044808f00fc2c380470372012409882db09720c6c0874049807e112c69a80470cb601248ba8ebd00a20aa2024c1b900920136094831a8093437486d83cb1f09011e01f81b902524572022c35d0b91010e2d285c8807b00fc69a403b809a3e1201cc1f7019500ce36b877319ee1efc3e2402583ba0002011c6ed2045008632380210252302a010c647055e008497980230c8e338c37086f711021f4c323871f25962bd2011c647061d008632380210dc21c746d08dc308b206ac7824021890211145b6401d88b60ad200cc6370001004e1748000801719a413d868e800300040ad8012800300647bc801300024274044800b1ffe007484c80210936008c850843b00660f34851909f095e164c819845501b2064c01286a91d720354848403380464284010800b1ffe00647bc803d002600cc0bb91930ec644ac06a85932122115435480788067008400e90990032004c0058fff213e39fc23d8149096a00cc209844f08260b340da82491a1500ce010800b003a3ffc84c909f08f600640a481210246000484e8023214210ec1a38f79007a0dbc3f487870faa1d9c1fc826f0f4e13fc82c88691fb1008e01080190026002c25984ab029100860118021214206749854023802646341ad83c1003a426400c8f7900160f34851909f0b261f5c22a833100710086009918d0042002c7ff80191ef200f476180230f4e3f6441e82c700f1008e000909d0876008c009918d0066007484c83470eba1f541fc826f09fe41640cb8165036a00ea011c013231a008400e9099000242747618413082a01147ec401da146006400e844f049a114200ecec3003a3f64209842d04ce006407d401d885e015c02240198286459c0c0909f2132004c1ee90a320ce00740058fff01b2018423d8001213a0d1c0258089004600643a24023800242741a3841500163ffc23d804b00460dd406c81d501ee1df43c292270f824824111917d2141008e0058fff01b211ec02587ef00330af407b4013802604bc009909b1ef200641e58133213d00660058fff007a008c0b680190002427484d834b034e02ec7ec91fb02fa092a011c0190026000484e909b0696002c7ff812f1ef204cc01e909f03a20f2c7ec91ff01764aa43fc877521321ddc8fe847b082600ac26d40198026066484d849b0032427c24e90a10ade426c00c823b213d00660998013a13640cc01180130942050c84f4013804640cc84d80132142002c7ff8143213e049402f90988027426c000909d069610e48198013009e0ec4023878922ee0fec2cf86170fb213fc3c7811d24e248442e6819d00920064846804311aa1a1c84b8053118a4162029c3250cce000484e8ebf1d82143c18886e505661d22021c19d003242340058fff01b205b4021905902aa014c84b81b70351010e0b6800b1ffe02340be89851fb2424402180d30139014e0ce8019211a002c7ff80d902aa0c7c84b4049a136000484e834b087240cc009804f0762011c3c4917707f6167c3ec878f023a47ec0058fff01b2019404490a5119e19bc2e8861920ce012439481c300a641640c585070a1e016410288d480b323cc1928ebf1d82425c99a831280a7000484e800b1ffe03640ce91770fb213fc02988d500163ffc024885a80a706cc90340478002427484d903300260d2c21c800b1ffe03640328089255e0a0c10f92a7055e428482c909720ce012402383fb100a1d0c0e08e372119011e04688d70002011a027c00b1ffe0364000909d069610e43fa87f922ee464c1fd92af0506087c95382af2142416484b808d11ae011e71b88ce804740cc84d8001213a002c7ff8f79007a011c011804f23fd008e023802300163ffc7bc803d002640cc06c8001213a426c1a5843900ca02241e283cb213e428c05090a500a642840c9828310e61e243c881bd22ee1ff41fd83b10c2e233c3378eb901aa03448488fd9046e0842029cec300b241848be4047a066426c24d84a50942428448d909e8047002c7ff8f7920660364000909d213610e401190988027002c7ff903301b2000484e909b0872104c0239099082a3f640098f790047234401190a1033a161c82d804b1126013e3fc87fd23261d9c48691728027002c7ff80d90002427421c804f1c420bb40a1816d20b2427c0c583c70942213c009877c808f40cc209909b008e3f64029817a80bf) (ReplayFast.packedGroup 6 0x2e0058023078a183c016801317f900b66e882e119a200b41238d8c8047002c6e88dd515d2008c399801317fa21141fe866b022e36cc6c686e3074e015c544401395d237540ee82af011d002e6ea8ae9078a002c6ec87330cb618147e6822b253e2ff46d982570b8d002e5748dd500b2373427c884505ce2ff466881dd0016375c30f801280b315cc3448049878a1152011c0231bb6135426b84cf1b1a37345a58db28047130c1738cd1004637440168d8d00830ba491640238046363426884c71b9a0a2c6d9402395d2130c1738cd100462ff402c8db30996373439a8045036a01246ec8a651baa09ec18088e518d9008e261897d108a1bb417180231b9a1c1426884cb0e4a1cb46c682251b6500b6574801700c2010200bc085002e376c0538d590c9a0db4016809d00ba36cc68f8dd50392375c0a08ede8083005c5328301010a036c6ed805f1f32375c1078dd5044201046ac84471a3d017e00b82dd17fa017c6ea81dd011f0ba400c4085802e11d408b84491ebd005e23a808f1bb602b400b80851ebd02b60478ddb015a029c6ac40ad9bb2023c6ed864706da02dc101408fa29a3764574864708ea023c6eb80ad14ca005c180925f0082218468f90210cd20ba42dc8dd4815b3764574808f1bae09ec056832518da031c1188b74811f02b423a87130cae023c5329115022e02bc05bc2f918d902be6ec8ae904f6191c36b8e98811f3764574827b0c8e1b5c29d8c6d011e2ff44228f951b9902b66ec8ae904f63d3c32386d705ba2ff494c8c6c814b00946ea409b85ca006204bc4ff01ae025c136810b0135025e0a784ff01ae2bec0858b4922ba0c6c04d856920c900ce17e803281230bec13240878e6a13e404340598dd6016203dc21500f30a6c155406da59a1c0a02dc6610e2615c42bb400d8b661bd40578079075e003426b80910df9003603d810700da003400a80ad01b2417c04b834d00f219341b1805d0cb23e9c63a86f910ee22043e487d300b6335494d8c0080b71bd403d810700da003400a854f00b60572036c0790c9a028c03d8015001a02bc0528b3716162d1c37083690df2017443e8b790eaa01b45be869104f602da052c0790146005400680af014a46d437340a5969a135c37c809190fe1f1c1aa4079814602b45ae80af0b661bd41d78015020e003482f8079014a02444b74079802a02bc006807b015a16cc06c810720be025c1a6807909ae2174920865912b609742e986230cce07fc06f82591956039c621890717a9039e00680150a9e041c0ae807b0dea016a06fcc9d187a241c5e6409788d211942338035027e00da03cc00d015a03647d386f910fa1ea46a58bd100f218c4562407980f60054083800d015a1bd42a7815d1aba016e036873e801b02b40068d65015a00346cc80af0f5a045c2d9864d013a02d2006c05b012e02bc0568d0100b60dac26986fd10ee003444087d3022e19b43e4863d015a028c5ae82d717b1016e00680af015a028c02d8cf3179601e461d8759158501e626b80ad17961bec44087d310ea1f0c43b87c90dc2041c30b8d3f00f2350c0768c3a80f33fa43158c3a80b7016c05785b30169016e006811701ce079a006c117015e02b4083807b01461bd4648800d01be326c5988bad191a193402d86590dc2017437b8cb510ee21f43f280790832214c65c40df815a01ec04b8caa801b02bc03d86f51922045c0568ca1001a3664326866c815f03ac05780df015a01ec655807b005a32f2057c0ad020e02bc00a40df80f6037c07580ad020e00540518b33193a24840b18cc1012e32b2075c01501d602b408380af81de02bc00a40efa0be058a076c2f92266475c4de87f2805b1b7c01684c91cd103ae06f80e7022e02b436a86e70df221dc40b80eb02f203b4388915517b2351c6a88f7b08b216d2076c0ad189103ae32682031e620db469440e7815a0be40778a4a81bf037c07380eb01da301c04b8be681db03b417c80ef98b6025c63a40ed8dc2045c32680ed1a523cc2076c117042d03ae64b801481cf00548da80df00f603b466e40df80f602b46558015192e037c05680e71a8e35bc2698fc11e65039e05680a316ba041c0e480ad030a039c37a807b020e072439f8117020e196400a80ad06ce453439b8bd881cf02b452540df815a3592051c0a3014f04a405640a3814e02fc05180a70c9e086406f836301ce21dc42185b710221ad4565825b00fa2e5a073c6fd0df2130c8de88c70dcd037e7fa80a68147037c053864f1aca37940368ded15de075c13a80a31a4a325c6df86df1da9037e05388371f0d02be08884f30275029e0278219172e013c05382190252005408380ad01ce02bc06f86791fd248ec81f86c504c624c2053c129022e193c10c85b3002a041c38980ef0ca603ac07b80e70cf23fa4460903f24760ee408680a7040606440e940f780f61bd417f8c91022e193c10c85b3015a0ebc09b866d183103be03d80df015a02bc17f8cdd00f632ac076c097197902be08b864f03a6075c9a28aef015e2b2a075c1070392039e03d81170c9e02b407381d300f602b40738ff9022e193c0eb81151e61039e32785b305fe039c7a081d70d41039e66a8cb5012e329206fc07b022e193c10c8aff03ae02b40e982ff227a336404b8ca881b704a400a40d98216137422780d788c603649124035806a)))) (q (q (ReplayFast.packedGroup 6 0x10c0368779005d02e6172823d0171009646e800a8007000c01240fb800637f2055c0030155017e001805e80bb000c02e40978006025a068c00301a1034e00180d281f3000c70040f7800606ea077c003055903b600181d881d7000c0c440e780061772070c0030b21037e001838881b7000c1c040cd80060c12065c00307e50316001824e817f000c34640bd800620ea05bc003125502b6001915c814f000c4c6409d800620b204dc0032029025600189a48127000c5f9408180062f9203ec003160101b60018cf080d7000c7044051800635ea025c003191101260018dc88087000c6f7403f8006304a01bc0031b5d00d60018b0e805f000c53c402b80062b7a010c00315b100760018daa802b000c703401180062e52006c66106fe010a003c4650015000e01f80bd001a001c6f88f3310ea1f0c63d8003118e302c0ee848d00320b949794003825200fc00380bd001a302c6f8809b0005001e003802b036a00fc0088007012a003409480a7002a0724144807d00560b64484811721720e7200ac007007e003409480a700a200fc006800702521bd403681171d66029c04a802b002a3fa433c8601247624c481f4015800e01f4008803f001a0a2416c80e0800f004401f800d0252029c04a80bd0dea028c00a80ad00da4bac43b887d104a1d5400e80070cce1e0c05b401d822e0fbc202800b058a144200ac03f001a04a40538445002200fc0068129014e028c00a800d0091005604a865700221bbc01f800d0252029c1db88390cce072405e92eb10fa1d5405b4011807e003409480a7078a02543898011002a028c10e8117004231ec6058de31b42388c269887710fe1f1c2ba8825102e134c2098617001a1554206800b0ab2007416f88bf14e6012c0a78370804300fc00680950252029c008801501461c4c10e86f500da4bac43f87c70042045c2ba8de2804300fc00680950252029c008802f002a028c389821d0dea01b4975887d0eaa0b146fd802100d5005603e8011802a004404a803f001a04a405381e1006a020401b800d1d6608642e686170df222043e988750f8621dc3e4800d1bf631ec67180ed181502062d4923b03d619f46f04037807e003409492f3012a16a437a8e730cce024a00ac129007e003404a80a70e261bd400a92cf088a40ea008c09525a200fc0068129014e16a40408011047e00dc0624081807e04a400692f3012a02043338679012702f40068dfb18f6338c44382f901f9020601f800d025202549688659014e16a405e89671bc2174c0ff820b2476101c05f86db0dde02742f880930896032c001808116da2dc463d40cb801a302a049c129007e003404980950b5219646f0820b25a21bd4065409d801a4bcc05386f50c021be444087d3013a032e1b381ad0e7d02fe04a85a90252378491d803f001a029c2f783db0bed02760068003013a27fc9658c08816f2e1c1658dfa812b00fc09480cb016e03340068de31b42134c37e800d012a378a05ec00d007e2bd204ac87f0f8e0252030c3bf0abe1e0a01bc061041a057c01b40ad888a02b200ec52b09a6007205dc51f00150036094800c816f06e400ac0150125009615780251c0101e608580790c3902ae055855119e2040c46381871826052c3648c8880bf33c45808a79060202ec3dd8405191202dc39f805f0f063724700869d0252304c8ae829508dd02de6448cf1060219940cf883b03de02da05dca79001633c4644814f0d9202de0948c12816b09ec0f440ad825202b2057c543001502b601f800d014f027c6718a3b013e090a049c0031815021632a8093010902961b5803c8147042c47840a18166393a04ec01519c5000e157801519c60abc00a800315ea1d6463d40038dc20abc00a86f911021f4c00189ff25e60caa001c6e1055e005437c88770f92000c57a8df104f637ec7f481ff226631ea04dc1dd0135021691d92a080db2db431640618a8a1994055840106ee10da01ec06d007a018439a82e909f21c143748d2c80c304a404f8c99013a00f43748195010a018469586d715822f24699827b0c8e4a6461c4061813a018491f803c810b021408b409d80da34b2041c6d70c9e03fa036c5cd02522b045e481dd0252023c01e4061958201b401e87270e5e0e84699809f00c209ec64c406180da198c04f8129054200f4393872f074234cc69586d70cca18f40418d0118720be494b80610a5e14e4516800b01423432041c09f193101b6036809f19322d343298d2f1582020c6958c39007a0cd41078d2c810b010401e406d813e01b2041c09f0e5e1c9c01e8f9d00db0a4405d8129013e00f4150808280c33f8468081351a4900f601e8d35025202d202bc04f00ad017e708812680bb2c040eb8dfc80b3051472a4057a28209842e285a50ea5008e1748022809f1aa402786050c0e009c9548aea809f09a42d2828721761d4c4cc4049a17a378c0518b7e805b3b940e540238e661814036401784361cac91f40138e663d12005c0131bb60b745748bfd0026376c0058d1f05d216e40524013807e3744009804f19a1004e01f8dd10dea002c68f80171b1a242405f400b8026374400583c5013e334400b8d8d00462d245fe4023802637440058ddb055e003605e800c8027002c01f8dda8017002c3748195002613e4024401380161ba400982e90599004e005858d0091) (q (ReplayFast.packedGroup 6 0x34036400b8036002c008800d01f61b5c05f8291005e0144098813e8017006c05b800d01be009407d800300a200bc008813101320084029801f01f2166c37f85bf0b7a0fbc38788490226001c0054021805e004402880990262003403680fb0dae0d8c010823504e601f2010c0030e1e044c003805500b21242005c79d1ac2002a00fc0990f063fa41f781ff046601a200dc01b003a007c008800d00da1d04035401f8036004400d8027002a008407d859d001a037c012801f00f9009e00680df0006028c01280fb00de009c008803301f2047c45c802a806703ec32786d7000601bc3c1844907de046409280c908be0122013c7e70042003406f802501f61b5c51180108043000c051806f0e1e026c09d80f68037012c00e801b0006028c30a8129007e00bc00680e1018a03ec36b8135004a003407e8103029e011a00ec00d01fd006e1d1801b01f2000c09485ed1d45006e00180a300de039a007c54d00de001c08c800f0232001c05d400d95f6000e00680370db201f401080110036009c001400d806601f401b86d9000600840088275012a007404f800d006a219c2fe815100a20b9481e81b91e0e00bc0218303011100d6019803f00fa036400e400d806600fc03e80210022000c07d800d02ea03e2006c021026203ec01b86d900fa000c008827500360034062804b05f6031c00a85a904f2008409880fb0cce006c0068ec701da4642019c8b10039009e06280910095006e00d8024804301f400e88b1003a009c15f80fb004200dc02880ed0a7200dc00e800d05ca41ec062804b006600ba013c1210039008606b801b001a012c0178037018a0bf40138021009e007404a81af015e046401a4027803a012c00d802f05fa031404a81af004a027c00683ef088a010c3b58823004e02bc01ac2e5005a03a408a4027812a00dc00e804b013e0034046863901e20124172802d07660a9c1bb80e4804300bc00e81af004a005400e804b05fa031404a8003001a1d443d888db01f20afc07d894f03fe0aec14280ce803741ec00e400380d6008403e801d013e02e4458801b054a3a1407d8293018a009c068800300b60302001c00d01f2000c0408093006a03bc0bf405b8c0203ca013c01d013e13a405c88b100363a0c93c80c1076604ac033402185ca0076013806b006e0074017802100d9013e0a7813280430c0400680c5114a1f7409480ad259601f200ec8c7009601b402780ad004e0be400680570db2007405a802080af0be4388881a809f06d408b4027809604a402b8027009e2a8c00680ad00b60094070803f025a00ba02dc027009e2a8c0da806d022e003405680c505f2206a02bc057006d013e32f804e80af1b640138047022e031432f800d025204dc036404782121ce4087896c804f01b401380cb00ae152402287391546004403e805d04e600dc062800d039e011c04e914a80af004402b809b00da032c08b800d006e01f436c87710fba4b9a02bc11700da009c065800d002200dc03e86d904e6015c3c18fe9023207fc387914b2006017202bc07d0022045c0368027019603e402b80fb018a035202bc0370022045c32e800d00ca015c6c287dd00e20d8c8934057a5ce01f2023c52d022e04240f14027804e01f4008802f00a200dc36c806d04e60034062804b1f2a010c022805d0469009e03e8051002200dc29c802701f601b406281390105009e04a865b004e011c742895c801b015c006865100210036006805080af00340538051006201aa027c09500ad00c6326864301f6005402788a0801b021401880b9001a03ec32080150156017a018c00d01f6193c008400d810a016c006863d088e027c094809500ae01d4018806d005e00fc058804a80eb025431e805700fe0052018c5a30061016e161805b025e0ac402380771fa1016e053807500b6034c2238106801b18f400680150c8a021404a805700210216053806a80eb0114035400d814e01ac022806509fa2584006820900c204a404f8075015a0214091831b01f2429c88281dd023e024a006d2bb0c7a0032053c64900a218f4053864701f618fc00a8143001b04f40064031821a00c20a1c689025d0036116800d0ea504f62d18287041a04f20a0c70d1ca20b4c00a413f9d5608d209dc1190f05048601f80d985ca000a06bc6d9006d01fe322801080a7005404d805280df010406b809f00fe46d496b810b004a038406c84e106c601ba03fc0d725ae2d2c226406f808204ec07d88cb002a01fc27081130e1e01bc2898120827b0904214862281b304ec02080d9016d04ee0858041012a08ba06bc49508c6137c06b8f171fcd035e02080d70262010407d80f90b36028c06b80b708c62bec09d8363244904ee2de884b0fa601f400892e700d904e646380ac826f140401f41358c82017c00a41338a5a377a098c05d0021045608a800a825f0044325806a825b053c08140bb822602ea093c051005e026400841258086155c0244031823202bc0fd800b017600c49214123804601f2090c78301f100f61e7803c823f0e9c01e411d899600f208dc4d10079002e292800a82331014005411588e2002a089c5410015043e29f800a821b11ac00541098e2a002a042c0850c3d041e011802682071c4431740ff825202b2012c10301fe00bc2988024820700bc29d803681ff010c29b802e81fb) (ReplayFast.packedGroup 5 0xe200ac003001211e402092dd1ee6004400780150236002c31b80030002458c0fc84eb01ba0f0486340158006008c35286090b720a4431b90cc801f000c02092dd0022002423c800712ca182427d800f23a5002e008800b133a1a9415290bb07260052005c0030022008c7b9829125de002c7bf401580060044011800908990046001801525ea001400880198012115200ac0030022173400a860f0e660fc4001801125e63dcc004804123a61b8c23c811d0b9a03742cd811725ba029422c847d10321e543d087a90b7600f40fb92e4802b000c979801100820a8c96e80dd014a43cc86990e88023000c9798f7300120044301860b25ea00548e9806f022e00640ee86d7174e2edc608801b0e220be43238e9880372edc13d8c10802b000c004847900824b7426284fb0022180c3058f731afa41fc04781f522f64322008c00309ce474c0048479008213ec96e800f898a43ea006c0f515ed002e13a8ab68013021c0014007844e0ba4001c003000e0c34003800d000601bc24a801b00120114008806d009201f4017804304e6047419e40098006001c080800901b6003414880bf0036037c0128051002201ac017809901423a62004c00d052202fc00d8007024e0502003c00b0012112c00780070041003e001890900130024005c007003a012c075801f000e03ec36b80510c9a015a004c00b000e000c2a3800d02520c6c004806f003a13c477881b10d861b44071804905de0412005c007001e1ce40018547001a04a418d800912da006c037801d00160054233851b231a418c08580b3202e3fc40b7802e802b3bc4001400f800e000c4558020800f000c0378027000e049403180a300160034094810b0f5e007418d918d220d001e07d86d7000e00340628027001e0054320801d01f9003e001800f004f00c422480270cca003400180a30a9a01bc015808b03da02a403c4031801a0132015c00b003a185488440278006042c3d780a300de4634224800b001a02fc30a8072800f009c0018031005600cc0038e5d069a0df482f811111d500ce00e800300de0494031800d022204a403d831b013a42fa015c031000600ac007403183b6000a015c00300de0494031802b01460074005800d0412018402691068057195c389800d0aed009e45580028017002c00dc00310b20514456400b8096006c028802f0066002c0158003004e011c66f81a1012d009e006800301f61b5c00580c5005600c401380fc8067006c005802b001a031407d86d70062000c00e81290636002466f80fc8057006c010c01f001a0384066802500060084013cb490159008600680c501f61b5c05e915a803f))) (q (ReplayFast.packedGroup 3 0xc0028018800300540f88001028e002c003809f001a437c98d803b15ed003600a800b0b9a07c40008017028e00341e0801b037d003600b8147000e00542e681f10002002c00e90e1037e3a6c86f801f0c1e234c3f5800c803f12fc001401d8006173425f86848037002c2e6857921bd005e00185cd002e13ec00180150e121a1200bc01b003a000c17383db002a002c00b90de803b13ec001401b800600542e681f10002002c0df84fb00060b9c00bc19b064100566be8009001e45e2008c31b001f00a4001400b800600a409480030022005c001800f001600440118f7325ea0054790829122da00b44ce808f06a2) (q (ReplayFast.packedGroup 1 0x5400580091df63bf400281f1000e010400784fb1afa045c0e38013051e030a009caff156a19dc4198af0800f000c0098000800b000c2dc80018002) (ReplayFast.packedGroup 0 0x182e91b6200440018001001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36823 : (runProg 6 (evenMask 217) (s36823,get4 s36823 0) p36823).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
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
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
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
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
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
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [60] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6051 := (m.poolC false [5, 18] [60] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 20] [57] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6367 := (m.poolC false [17, 30] [60] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6535 := (m.poolC false [27, 30] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h52 h63 h64 h76 h80 h82 h84 h90 h93 h94 h103 h104 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u104 (R u80 (R u71 Z369 71) 80) 104)
  have u12 := (R u76 Z546 76)
  have u16 := (R u80 Z758 80)
  have u26 := (R u90 Z1288 90)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have good : Claims4 f s36823 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3661,Z7099,(R u1 Z4 1)⟩,⟨Z1032,(R Z4977 u93 93),Z1032,Z1032⟩,⟨Z1902,Z5489,Z1902,Z1902⟩,⟨Z2698,(R (R Z5868 u63 63) u127 127),Z2698,Z2698⟩⟩,⟨⟨Z194,Z3864,(R (R Z7528 u28 28) u82 82),Z194⟩,⟨Z1206,(R Z5062 u84 84),Z1206,Z1206⟩,⟨Z2160,(R Z5581 u93 93),Z2160,Z2160⟩,⟨(R Z2874 u103 103),Z6208,(R Z2874 u103 103),(R Z2874 u103 103)⟩⟩,⟨⟨(R u90 Z476 90),(R (R Z4366 u63 63) u127 127),Z7769,(R u90 Z476 90)⟩,⟨(R u62 Z1516 62),(R (R (R Z5192 u63 63) u84 84) u127 127),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2297,(R (R Z5662 u63 63) u127 127),Z2297,Z2297⟩,⟨(R Z3118 u122 122),(R Z6544 u28 28),(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R u80 Z689 80),Z4654,(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1746,Z5299,Z1746,Z1746⟩,⟨(R u104 Z2485 104),Z5756,(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3415,Z6835,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3729,Z7154,(R u65 Z23 65)⟩,⟨Z1080,Z4993,Z1080,Z1080⟩,⟨(R u104 Z1951 104),(R Z5516 u93 93),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z2731,Z5980,Z2731,Z2731⟩⟩,⟨⟨Z271,Z4082,(R Z7594 u28 28),Z271⟩,⟨(R u121 Z1277 121),(R (R Z5107 u84 84) u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2198,Z5601,Z2198,Z2198⟩,⟨Z2917,Z6284,Z2917,Z2917⟩⟩,⟨⟨(R u76 Z523 76),Z4436,Z7827,(R u76 Z523 76)⟩,⟨(R Z1604 u127 127),(R Z5229 u93 93),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2344,Z5687,Z2344,Z2344⟩,⟨(R u62 Z3193 62),(R Z6624 u52 52),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4728 u63 63) u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1764,(R Z5424 u93 93),Z1764,Z1764⟩,⟨(R u121 Z2535 121),(R (R Z5778 u63 63) u127 127),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3498,Z6866,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3775,(R Z7253 u28 28),(R u1 Z39 1)⟩,⟨(R (R Z1127 u82 82) u94 94),Z5012,(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨(R u7 Z1996 7),(R Z5536 u93 93),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 Z2777 62),Z6040,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4171 u84 84),Z7669,(R u7 Z316 7)⟩,⟨(R Z1364 u28 28),(R (R (R Z5137 u63 63) u84 84) u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2241,Z5618,Z2241,Z2241⟩,⟨(R u121 Z2955 121),(R Z6411 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u80 (R u76 Z589 76) 80),Z4532,(R u80 (R u76 Z589 76) 80),(R u80 (R u76 Z589 76) 80)⟩,⟨(R Z1654 u94 94),Z5245,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u126 Z2380 126),Z5713,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3318,(R Z6721 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u1 Z817 1),Z4926,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1816 u103 103),Z5447,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨Z2589,Z5805,Z2589,Z2589⟩,⟨Z3550,Z6895,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3827,(R Z7359 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1165 71),Z5030,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2105,(R Z5553 u93 93),Z2105,Z2105⟩,⟨(R u126 Z2815 126),Z6100,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u1 Z405 1),Z4244,(R Z7740 u28 28),(R u1 Z405 1)⟩,⟨Z1427,(R (R (R Z5164 u63 63) u84 84) u127 127),Z1427,Z1427⟩,⟨(R u76 Z2272 76),Z5640,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R u57 Z3022 57),Z6480,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z638,Z4590,Z638,Z638⟩,⟨Z1706,Z5269,Z1706,Z1706⟩,⟨(R Z2427 u63 63),Z5735,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3353,Z6756,Z3353,Z3353⟩⟩,⟨⟨Z938,Z4958,Z938,Z938⟩,⟨Z1854,Z5468,Z1854,Z1854⟩,⟨Z2644,Z5841,Z2644,Z2644⟩,⟨Z3617,Z6976,Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3670,(R Z7118 u28 28),(R u1 Z10 1)⟩,⟨Z1049,Z4981,Z1049,Z1049⟩,⟨(R Z1919 u103 103),Z5496,(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨Z2706,(R (R Z5872 u63 63) u127 127),Z2706,Z2706⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3874,(R Z7542 u82 82),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1223,(R Z5068 u84 84),Z1223,Z1223⟩,⟨Z2173,(R (R (R Z5586 u63 63) u93 93) u127 127),Z2173,Z2173⟩,⟨Z2878,Z6232,Z2878,Z2878⟩⟩,⟨⟨(R u76 Z481 76),(R Z4382 u93 93),(R Z7780 u52 52),(R u76 Z481 76)⟩,⟨Z1555,Z5212,Z1555,Z1555⟩,⟨Z2306,Z5666,Z2306,Z2306⟩,⟨(R Z3123 u122 122),(R (R Z6564 u28 28) u52 52),(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨Z705,(R (R Z4672 u63 63) u127 127),Z705,Z705⟩,⟨Z1752,(R (R Z5306 u63 63) u127 127),Z1752,Z1752⟩,⟨(R u80 Z2490 80),Z5761,(R u80 Z2490 80),(R u80 Z2490 80)⟩,⟨Z3424,(R Z6841 u28 28),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3739,Z7167,(R u65 Z27 65)⟩,⟨Z1088,Z4999,Z1088,Z1088⟩,⟨Z1957,(R (R (R Z5520 u63 63) u93 93) u127 127),Z1957,Z1957⟩,⟨Z2740,Z5996,Z2740,Z2740⟩⟩,⟨⟨Z292,Z4102,Z7605,Z292⟩,⟨(R (R u90 (R Z1338 u82 82) 90) u122 122),(R Z5116 u84 84),(R (R u90 (R Z1338 u82 82) 90) u122 122),(R (R u90 (R Z1338 u82 82) 90) u122 122)⟩,⟨Z2213,Z5605,Z2213,Z2213⟩,⟨(R u104 Z2923 104),(R Z6356 u82 82),(R u104 Z2923 104),(R u104 Z2923 104)⟩⟩,⟨⟨Z545,(R (R Z4466 u63 63) u127 127),(R Z7849 u52 52),Z545⟩,⟨(R (R Z1627 u16 16) u28 28),(R Z5233 u93 93),(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,⟨Z2348,Z5696,Z2348,Z2348⟩,⟨(R u126 Z3198 126),(R Z6648 u52 52),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u71 Z751 71),(R Z4906 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1787,Z5431,Z1787,Z1787⟩,⟨(R u121 Z2544 121),(R (R Z5785 u63 63) u127 127),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3505,(R Z6879 u52 52),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3782,Z7261,(R u1 Z43 1)⟩,⟨(R u7 Z1135 7),Z5016,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u104 Z2070 104),(R (R (R Z5541 u63 63) u93 93) u127 127),(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R u62 Z2786 62),Z6052,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u71 Z327 71),(R (R (R Z4186 u63 63) u84 84) u127 127),(R Z7693 u28 28),(R u71 Z327 71)⟩,⟨Z1375,(R Z5145 u84 84),Z1375,Z1375⟩,⟨Z2245,(R (R Z5624 u63 63) u127 127),Z2245,Z2245⟩,⟨(R u121 Z2959 121),Z6424,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u76 Z596 76),(R (R Z4552 u63 63) u127 127),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u1 Z1668 1),Z5252,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u126 Z2388 126),Z5717,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3323,Z6735,Z3323,Z3323⟩⟩,⟨⟨(R u65 Z849 65),Z4931,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1822,(R (R Z5453 u63 63) u127 127),Z1822,Z1822⟩,⟨(R (R Z2611 u82 82) u122 122),(R (R Z5816 u63 63) u127 127),(R (R Z2611 u82 82) u122 122),(R (R Z2611 u82 82) u122 122)⟩,⟨Z3591,Z6900,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3832,(R Z7494 u82 82),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1172 71),Z5037,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2119 121),(R Z5559 u93 93),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2826,Z6128,Z2826,Z2826⟩⟩,⟨⟨(R u65 Z428 65),(R Z4316 u93 93),(R (R Z7746 u28 28) u52 52),(R u65 Z428 65)⟩,⟨(R u90 (R u76 Z1436 76) 90),(R (R (R Z5171 u63 63) u84 84) u127 127),(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨(R u76 Z2277 76),Z5647,(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨(R u121 Z3046 121),(R Z6496 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z650 u93 93),Z4603,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1724,Z5274,Z1724,Z1724⟩,⟨(R (R Z2448 u103 103) u127 127),Z5740,(R (R Z2448 u103 103) u127 127),(R (R Z2448 u103 103) u127 127)⟩,⟨Z3372,Z6761,Z3372,Z3372⟩⟩,⟨⟨Z958,(R (R Z4965 u63 63) u127 127),Z958,Z958⟩,⟨Z1860,Z5473,Z1860,Z1860⟩,⟨Z2649,Z5848,Z2649,Z2649⟩,⟨Z3632,Z6988,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3677,(R Z7130 u28 28),(R u1 Z15 1)⟩,⟨Z1072,Z4985,Z1072,Z1072⟩,⟨(R Z1923 u103 103),(R (R Z5507 u63 63) u127 127),(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨(R Z2716 u84 84),Z5918,(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3878,(R Z7578 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1234 u72 72) u84 84),(R (R (R Z5072 u63 63) u84 84) u127 127),(R (R Z1234 u72 72) u84 84),(R (R Z1234 u72 72) u84 84)⟩,⟨(R Z2183 u122 122),Z5591,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R (R (R Z2904 u40 40) u52 52) u64 64),Z6248,(R (R (R Z2904 u40 40) u52 52) u64 64),(R (R (R Z2904 u40 40) u52 52) u64 64)⟩⟩,⟨⟨(R u90 Z485 90),(R Z4408 u93 93),Z7800,(R u90 Z485 90)⟩,⟨Z1574,(R (R Z5221 u63 63) u127 127),Z1574,Z1574⟩,⟨Z2316,Z5674,Z2316,Z2316⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6580,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u7 Z722 7),Z4696,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1756,Z5310,Z1756,Z1756⟩,⟨(R u104 Z2497 104),Z5769,(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨Z3430,(R (R Z6846 u28 28) u52 52),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3756,(R Z7208 u82 82),(R u65 Z31 65)⟩,⟨Z1100,Z5003,Z1100,Z1100⟩,⟨(R u104 Z1965 104),(R Z5525 u93 93),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨Z2764,Z6016,Z2764,Z2764⟩⟩,⟨⟨(R Z296 u72 72),(R Z4132 u84 84),(R Z7628 u52 52),(R Z296 u72 72)⟩,⟨Z1352,(R Z5120 u84 84),Z1352,Z1352⟩,⟨Z2230,Z5610,Z2230,Z2230⟩,⟨(R u57 Z2939 57),(R Z6367 u82 82),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u80 (R u76 Z578 76) 80),Z4492,(R u80 (R u76 Z578 76) 80),(R u80 (R u76 Z578 76) 80)⟩,⟨Z1637,Z5237,Z1637,Z1637⟩,⟨(R u62 Z2358 62),Z5705,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),(R Z6668 u52 52),(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨(R u80 (R u76 Z791 76) 80),(R Z4911 u84 84),(R u80 (R u76 Z791 76) 80),(R u80 (R u76 Z791 76) 80)⟩,⟨Z1791,Z5436,Z1791,Z1791⟩,⟨(R u121 Z2551 121),Z5792,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3519,(R Z6887 u82 82),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3803,Z7274,(R u65 Z63 65)⟩,⟨(R u7 Z1143 7),(R (R Z5020 u63 63) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u104 (R (R Z2079 u72 72) u103 103) 104),(R Z5545 u93 93),(R u104 (R (R Z2079 u72 72) u103 103) 104),(R u104 (R (R Z2079 u72 72) u103 103) 104)⟩,⟨(R u62 Z2792 62),Z6059,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 Z335 7),Z4212,Z7708,(R u7 Z335 7)⟩,⟨Z1390,(R Z5150 u84 84),Z1390,Z1390⟩,⟨Z2253,(R (R Z5631 u63 63) u127 127),Z2253,Z2253⟩,⟨(R u121 Z2963 121),(R Z6444 u52 52),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z615,Z4564,Z615,Z615⟩,⟨(R u65 Z1689 65),Z5259,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u126 Z2394 126),(R (R Z5724 u63 63) u127 127),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3327,Z6741,Z3327,Z3327⟩⟩,⟨⟨(R u65 Z856 65),Z4935,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u104 Z1845 104),Z5457,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2630,(R (R Z5827 u63 63) u127 127),Z2630,Z2630⟩,⟨Z3596,Z6928,Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z160,Z3840,(R (R Z7512 u28 28) u82 82),Z160⟩,⟨Z1182,Z5043,Z1182,Z1182⟩,⟨(R u121 Z2126 121),(R Z5568 u93 93),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2848,Z6172,Z2848,Z2848⟩⟩,⟨⟨Z440,Z4332,(R Z7751 u28 28),Z440⟩,⟨Z1461,(R Z5178 u84 84),Z1461,Z1461⟩,⟨(R u76 Z2281 76),(R (R Z5652 u63 63) u127 127),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R u121 Z3059 121),Z6512,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z660,(R (R Z4618 u63 63) u127 127),Z660,Z660⟩,⟨Z1735,Z5285,Z1735,Z1735⟩,⟨(R (R Z2453 u103 103) u127 127),Z5747,(R (R Z2453 u103 103) u127 127),(R (R Z2453 u103 103) u127 127)⟩,⟨Z3382,Z6775,Z3382,Z3382⟩⟩,⟨⟨(R Z968 u84 84),(R Z4969 u93 93),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1876,Z5478,Z1876,Z1876⟩,⟨Z2662,(R (R Z5856 u63 63) u127 127),Z2662,Z2662⟩,⟨Z3641,Z7002,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3712,Z7146,(R u65 Z19 65)⟩,⟨Z1076,Z4989,Z1076,Z1076⟩,⟨(R Z1945 u40 40),(R Z5511 u93 93),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2722,Z5956,Z2722,Z2722⟩⟩,⟨⟨Z267,Z4062,(R Z7589 u28 28),Z267⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z5100 u84 84),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R Z2188 u122 122),(R (R Z5597 u63 63) u127 127),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u104 Z2912 104),Z6264,(R u104 Z2912 104),(R u104 Z2912 104)⟩⟩,⟨⟨(R Z515 u12 12),Z4428,Z7814,(R Z515 u12 12)⟩,⟨(R Z1600 u93 93),(R Z5225 u93 93),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2332,Z5683,Z2332,Z2332⟩,⟨(R u62 Z3182 62),Z6600,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z4712,(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1760,(R Z5419 u93 93),Z1760,Z1760⟩,⟨Z2507,(R (R Z5773 u63 63) u127 127),Z2507,Z2507⟩,⟨Z3447,Z6859,Z3447,Z3447⟩⟩⟩,⟨⟨⟨Z35,Z3760,(R Z7238 u28 28),Z35⟩,⟨Z1118,Z5008,Z1118,Z1118⟩,⟨(R u7 Z1990 7),(R (R (R Z5531 u63 63) u93 93) u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2770,Z6029,Z2770,Z2770⟩⟩,⟨⟨(R u7 Z305 7),(R Z4150 u84 84),(R Z7646 u28 28),(R u7 Z305 7)⟩,⟨Z1359,(R (R (R Z5126 u63 63) u84 84) u127 127),Z1359,Z1359⟩,⟨Z2237,Z5614,Z2237,Z2237⟩,⟨(R u57 Z2945 57),(R Z6400 u82 82),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u80 (R u76 Z583 76) 80),(R (R Z4510 u63 63) u127 127),(R u80 (R u76 Z583 76) 80),(R u80 (R u76 Z583 76) 80)⟩,⟨(R u80 Z1649 80),Z5241,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u62 Z2365 62),Z5709,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨(R u126 Z3304 126),(R Z6704 u52 52),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u80 (R u76 Z803 76) 80),Z4922,(R u80 (R u76 Z803 76) 80),(R u80 (R u76 Z803 76) 80)⟩,⟨Z1805,Z5443,Z1805,Z1805⟩,⟨(R Z2582 u52 52),Z5798,(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3525,(R Z6891 u28 28),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3823,(R Z7322 u28 28),(R u65 Z70 65)⟩,⟨(R u7 Z1149 7),Z5024,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2086 57),(R Z5549 u93 93),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z2807 126),Z6068,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u1 Z389 1),Z4228,(R Z7728 u52 52),(R u1 Z389 1)⟩,⟨(R u90 Z1421 90),(R Z5155 u84 84),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R Z2264 u12 12),Z5635,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6460,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z623,Z4578,Z623,Z623⟩,⟨(R u65 Z1698 65),Z5265,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2403,(R (R Z5731 u63 63) u127 127),Z2403,Z2403⟩,⟨Z3339,Z6747,Z3339,Z3339⟩⟩,⟨⟨Z880,Z4954,Z880,Z880⟩,⟨(R u104 Z1849 104),(R (R Z5463 u63 63) u127 127),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R Z2635 u52 52),(R (R Z5836 u63 63) u127 127),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3613,(R Z6961 u28 28),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3860,(R (R Z7522 u28 28) u82 82),(R Z165 u12 12)⟩,⟨Z1199,(R (R Z5056 u63 63) u127 127),Z1199,Z1199⟩,⟨Z2147,(R Z5574 u93 93),Z2147,Z2147⟩,⟨Z2852,Z6192,Z2852,Z2852⟩⟩,⟨⟨(R u90 (R u76 Z469 76) 90),Z4348,(R Z7763 u28 28),(R u90 (R u76 Z469 76) 90)⟩,⟨(R u62 Z1504 62),(R Z5187 u84 84),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u76 Z2287 76),Z5656,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z6532,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R Z678 u16 16),Z4636,(R Z678 u16 16),(R Z678 u16 16)⟩,⟨Z1740,Z5293,Z1740,Z1740⟩,⟨(R (R (R Z2478 u16 16) u40 40) u64 64),(R (R Z5751 u63 63) u127 127),(R (R (R Z2478 u16 16) u40 40) u64 64),(R (R (R Z2478 u16 16) u40 40) u64 64)⟩,⟨Z3388,(R Z6808 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z976,(R Z4973 u93 93),Z976,Z976⟩,⟨Z1893,Z5482,Z1893,Z1893⟩,⟨Z2693,Z5860,Z2693,Z2693⟩,⟨Z3647,(R Z7043 u28 28),Z3647,Z3647⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3663,Z7100,(R u1 Z5 1)⟩,⟨Z1041,(R (R (R Z4978 u63 63) u93 93) u127 127),Z1041,Z1041⟩,⟨Z1903,Z5491,Z1903,Z1903⟩,⟨Z2700,Z5869,Z2700,Z2700⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3866,(R (R (R Z7529 u28 28) u52 52) u82 82),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1207,(R Z5063 u84 84),Z1207,Z1207⟩,⟨Z2161,(R Z5582 u93 93),Z2161,Z2161⟩,⟨(R (R Z2875 u103 103) u127 127),Z6212,(R (R Z2875 u103 103) u127 127),(R (R Z2875 u103 103) u127 127)⟩⟩,⟨⟨(R u90 (R u76 Z478 76) 90),(R (R Z4367 u63 63) u127 127),Z7772,(R u90 (R u76 Z478 76) 90)⟩,⟨(R u62 Z1520 62),(R Z5208 u93 93),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2299,Z5663,Z2299,Z2299⟩,⟨(R Z3119 u122 122),(R Z6548 u28 28),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u80 Z693 80),Z4660,(R u80 Z693 80),(R u80 Z693 80)⟩,⟨Z1749,Z5300,Z1749,Z1749⟩,⟨(R u80 Z2487 80),Z5758,(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3417,Z6836,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3733,Z7155,(R u65 Z24 65)⟩,⟨Z1082,Z4994,Z1082,Z1082⟩,⟨(R u104 Z1952 104),(R Z5517 u93 93),(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨Z2732,Z5984,Z2732,Z2732⟩⟩,⟨⟨Z272,Z4084,(R (R Z7595 u28 28) u52 52),Z272⟩,⟨(R u90 Z1317 90),(R (R Z5108 u84 84) u93 93),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2202,Z5602,Z2202,Z2202⟩,⟨(R u104 Z2920 104),(R Z6288 u52 52),(R u104 Z2920 104),(R u104 Z2920 104)⟩⟩,⟨⟨(R u76 Z526 76),Z4440,(R Z7828 u52 52),(R u76 Z526 76)⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5230 u93 93),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2345,Z5691,Z2345,Z2345⟩,⟨(R (R u62 Z3194 62) u64 64),Z6628,(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4730 u63 63) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1765,(R Z5425 u93 93),Z1765,Z1765⟩,⟨(R u121 Z2538 121),(R (R Z5782 u63 63) u127 127),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3500,(R Z6867 u52 52),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3776,(R Z7254 u28 28),(R u1 Z40 1)⟩,⟨(R (R Z1128 u82 82) u94 94),Z5013,(R (R Z1128 u82 82) u94 94),(R (R Z1128 u82 82) u94 94)⟩,⟨(R u7 Z1997 7),(R Z5537 u93 93),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u62 Z2780 62),(R Z6047 u82 82),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4174 u84 84),(R Z7688 u28 28),(R u7 Z317 7)⟩,⟨(R Z1365 u28 28),(R Z5138 u84 84),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2242,Z5619,Z2242,Z2242⟩,⟨(R u121 Z2956 121),(R Z6412 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u80 (R u76 Z590 76) 80),Z4540,(R u80 (R u76 Z590 76) 80),(R u80 (R u76 Z590 76) 80)⟩,⟨Z1659,(R (R Z5246 u63 63) u127 127),Z1659,Z1659⟩,⟨(R u126 Z2382 126),Z5714,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3319,Z6724,Z3319,Z3319⟩⟩,⟨⟨(R u1 Z819 1),Z4927,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R Z1817 u103 103),Z5448,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R Z2607 u122 122),(R (R Z5806 u63 63) u127 127),(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3572,Z6897,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3828,Z7363,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1167 71),Z5032,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2112 121),(R Z5555 u93 93),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u126 Z2816 126),Z6104,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u65 Z415 65),Z4248,(R Z7741 u28 28),(R u65 Z415 65)⟩,⟨(R u76 Z1430 76),(R Z5165 u84 84),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2274,(R (R Z5642 u63 63) u127 127),Z2274,Z2274⟩,⟨(R u57 Z3032 57),Z6484,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z646 u93 93),Z4594,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1712,Z5270,Z1712,Z1712⟩,⟨Z2428,Z5736,Z2428,Z2428⟩,⟨Z3355,Z6757,Z3355,Z3355⟩⟩,⟨⟨Z940,Z4959,Z940,Z940⟩,⟨(R u104 Z1855 104),Z5470,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨Z2645,(R (R Z5842 u63 63) u127 127),Z2645,Z2645⟩,⟨Z3618,Z6978,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3672,Z7120,(R u1 Z12 1)⟩,⟨Z1053,Z4982,Z1053,Z1053⟩,⟨(R Z1920 u103 103),(R (R Z5498 u63 63) u127 127),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2709,Z5878,Z2709,Z2709⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3875,(R Z7548 u82 82),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1229 u72 72) u84 84),(R Z5069 u84 84),(R (R Z1229 u72 72) u84 84),(R (R Z1229 u72 72) u84 84)⟩,⟨Z2175,Z5587,Z2175,Z2175⟩,⟨Z2882,(R Z6240 u82 82),Z2882,Z2882⟩⟩,⟨⟨(R u90 (R u76 Z482 76) 90),(R Z4384 u93 93),Z7791,(R u90 (R u76 Z482 76) 90)⟩,⟨Z1556,Z5215,Z1556,Z1556⟩,⟨Z2308,Z5670,Z2308,Z2308⟩,⟨Z3124,(R Z6568 u28 28),Z3124,Z3124⟩⟩,⟨⟨(R u7 Z716 7),Z4674,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1753,Z5307,Z1753,Z1753⟩,⟨(R u104 Z2491 104),Z5764,(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3425,(R Z6842 u28 28),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3752,(R Z7168 u52 52),(R u65 Z28 65)⟩,⟨Z1089,Z5000,Z1089,Z1089⟩,⟨(R u104 Z1961 104),(R Z5521 u93 93),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨Z2741,Z6000,Z2741,Z2741⟩⟩,⟨⟨Z293,Z4108,Z7608,Z293⟩,⟨(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122),(R Z5117 u84 84),(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122)⟩,⟨Z2220,(R (R Z5607 u63 63) u127 127),Z2220,Z2220⟩,⟨(R u104 Z2924 104),(R Z6359 u82 82),(R u104 Z2924 104),(R u104 Z2924 104)⟩⟩,⟨⟨(R u80 (R u76 Z573 76) 80),Z4478,(R Z7851 u52 52),(R u80 (R u76 Z573 76) 80)⟩,⟨(R (R Z1628 u28 28) u64 64),(R (R (R Z5234 u63 63) u93 93) u127 127),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u62 Z2351 62),(R (R Z5697 u63 63) u127 127),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨(R u126 Z3201 126),Z6652,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u80 (R u76 Z785 76) 80),(R (R Z4907 u84 84) u93 93),(R u80 (R u76 Z785 76) 80),(R u80 (R u76 Z785 76) 80)⟩,⟨Z1788,Z5432,Z1788,Z1788⟩,⟨(R u121 Z2547 121),Z5786,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3506,(R Z6881 u52 52),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3783,Z7262,(R u1 Z44 1)⟩,⟨(R u7 Z1137 7),Z5017,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u104 Z2073 104),(R Z5542 u93 93),(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u62 Z2787 62),Z6053,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u71 Z328 71),(R (R (R Z4187 u63 63) u84 84) u127 127),(R Z7694 u28 28),(R u71 Z328 71)⟩,⟨Z1384,(R (R (R Z5147 u63 63) u84 84) u127 127),Z1384,Z1384⟩,⟨Z2247,Z5625,Z2247,Z2247⟩,⟨(R u121 Z2960 121),Z6428,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z599,Z4554,Z599,Z599⟩,⟨(R u1 Z1672 1),Z5254,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u126 Z2390 126),Z5718,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3324,Z6737,Z3324,Z3324⟩⟩,⟨⟨(R u65 Z851 65),Z4932,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1827,Z5454,Z1827,Z1827⟩,⟨(R (R Z2612 u82 82) u122 122),Z5819,(R (R Z2612 u82 82) u122 122),(R (R Z2612 u82 82) u122 122)⟩,⟨Z3593,Z6910,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3833,(R Z7497 u82 82),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1174 71),Z5038,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2121 121),(R Z5562 u93 93),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2828,Z6136,Z2828,Z2828⟩⟩,⟨⟨(R u65 Z430 65),Z4324,(R Z7747 u28 28),(R u65 Z430 65)⟩,⟨(R u76 Z1439 76),(R Z5175 u84 84),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u76 Z2278 76),(R (R Z5649 u63 63) u127 127),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u121 Z3047 121),Z6500,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R Z651 u93 93),Z4608,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1726,(R (R Z5276 u63 63) u127 127),Z1726,Z1726⟩,⟨(R Z2449 u103 103),Z5741,(R Z2449 u103 103),(R Z2449 u103 103)⟩,⟨Z3373,(R Z6762 u52 52),Z3373,Z3373⟩⟩,⟨⟨(R Z964 u84 84),(R Z4966 u93 93),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u104 Z1861 104),Z5474,(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨Z2658,(R (R Z5849 u63 63) u127 127),Z2658,Z2658⟩,⟨Z3633,(R Z6994 u28 28),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3679,(R Z7133 u28 28),(R u1 Z16 1)⟩,⟨(R Z1073 u93 93),Z4986,(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨Z1924,(R (R Z5508 u63 63) u127 127),Z1924,Z1924⟩,⟨(R Z2717 u84 84),Z5930,(R Z2717 u84 84),(R Z2717 u84 84)⟩⟩,⟨⟨Z247,Z3879,Z7581,Z247⟩,⟨Z1235,(R Z5089 u84 84),Z1235,Z1235⟩,⟨(R Z2185 u122 122),Z5592,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨Z2909,Z6252,Z2909,Z2909⟩⟩,⟨⟨(R u90 Z486 90),(R Z4416 u93 93),(R Z7801 u52 52),(R u90 Z486 90)⟩,⟨(R Z1577 u63 63),(R Z5222 u93 93),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2318,Z5678,Z2318,Z2318⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6588,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u7 Z723 7),Z4702,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1757,(R (R Z5311 u63 63) u127 127),Z1757,Z1757⟩,⟨(R u104 (R u80 Z2498 80) 104),Z5770,(R u104 (R u80 Z2498 80) 104),(R u104 (R u80 Z2498 80) 104)⟩,⟨Z3441,(R Z6847 u28 28),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3757,(R Z7217 u28 28),(R u65 Z32 65)⟩,⟨Z1101,Z5004,Z1101,Z1101⟩,⟨(R u104 Z1966 104),(R Z5526 u93 93),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨Z2766,Z6020,Z2766,Z2766⟩⟩,⟨⟨(R Z297 u72 72),(R Z4142 u84 84),Z7634,(R Z297 u72 72)⟩,⟨Z1353,(R Z5121 u84 84),Z1353,Z1353⟩,⟨Z2233,Z5611,Z2233,Z2233⟩,⟨(R u57 Z2940 57),(R Z6368 u82 82),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u80 (R u76 Z579 76) 80),Z4494,(R u80 (R u76 Z579 76) 80),(R u80 (R u76 Z579 76) 80)⟩,⟨(R u80 Z1638 80),Z5238,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u62 Z2360 62),(R (R Z5706 u63 63) u127 127),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨(R u126 Z3301 126),Z6672,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u80 (R u76 Z796 76) 80),(R Z4912 u84 84),(R u80 (R u76 Z796 76) 80),(R u80 (R u76 Z796 76) 80)⟩,⟨Z1793,Z5437,Z1793,Z1793⟩,⟨Z2560,(R (R Z5795 u63 63) u127 127),Z2560,Z2560⟩,⟨Z3521,Z6888,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3805,(R Z7276 u52 52),(R u65 Z65 65)⟩,⟨(R u7 Z1145 7),Z5021,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u104 (R (R Z2080 u72 72) u103 103) 104),(R Z5546 u93 93),(R u104 (R (R Z2080 u72 72) u103 103) 104),(R u104 (R (R Z2080 u72 72) u103 103) 104)⟩,⟨(R u126 Z2800 126),Z6060,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u7 Z337 7),Z4214,Z7714,(R u7 Z337 7)⟩,⟨Z1391,(R Z5151 u84 84),Z1391,Z1391⟩,⟨Z2254,Z5632,Z2254,Z2254⟩,⟨(R (R u121 Z2964 121) u122 122),Z6448,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨Z618,Z4568,Z618,Z618⟩,⟨(R u65 Z1692 65),Z5261,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2396,Z5725,Z2396,Z2396⟩,⟨Z3333,Z6744,Z3333,Z3333⟩⟩,⟨⟨(R Z859 u82 82),(R (R Z4936 u63 63) u127 127),(R Z859 u82 82),(R Z859 u82 82)⟩,⟨Z1846,Z5458,Z1846,Z1846⟩,⟨Z2631,Z5828,Z2631,Z2631⟩,⟨Z3609,(R Z6950 u82 82),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3854,(R Z7513 u82 82),(R Z162 u12 12)⟩,⟨Z1193,(R (R Z5046 u63 63) u127 127),Z1193,Z1193⟩,⟨(R u121 Z2128 121),(R Z5570 u93 93),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z2849 u63 63),(R Z6180 u82 82),(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),Z4334,(R (R Z7752 u28 28) u52 52),(R (R Z461 u12 12) u26 26)⟩,⟨Z1469,(R Z5179 u84 84),Z1469,Z1469⟩,⟨(R u76 Z2283 76),Z5653,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨(R u121 Z3060 121),Z6520,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z669,(R (R Z4620 u63 63) u127 127),Z669,Z669⟩,⟨Z1736,Z5288,Z1736,Z1736⟩,⟨Z2454,Z5748,Z2454,Z2454⟩,⟨Z3384,(R (R Z6796 u28 28) u82 82),Z3384,Z3384⟩⟩,⟨⟨Z969,(R Z4970 u93 93),Z969,Z969⟩,⟨Z1879,Z5479,Z1879,Z1879⟩,⟨Z2663,Z5857,Z2663,Z2663⟩,⟨Z3642,Z7018,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3713,Z7148,(R u65 Z20 65)⟩,⟨Z1077,(R (R Z4990 u63 63) u127 127),Z1077,Z1077⟩,⟨(R Z1948 u40 40),(R Z5512 u93 93),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2723,Z5960,Z2723,Z2723⟩⟩,⟨⟨Z268,(R Z4066 u93 93),(R Z7590 u28 28),Z268⟩,⟨(R u121 (R u90 Z1270 90) 121),(R (R (R Z5101 u63 63) u84 84) u127 127),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2189,Z5598,Z2189,Z2189⟩,⟨Z2913,Z6268,Z2913,Z2913⟩⟩,⟨⟨(R Z517 u12 12),Z4430,(R Z7815 u52 52),(R Z517 u12 12)⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z5226 u93 93),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨Z2334,Z5684,Z2334,Z2334⟩,⟨(R u62 Z3183 62),Z6608,(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),Z4716,(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1761,(R Z5420 u93 93),Z1761,Z1761⟩,⟨(R u57 Z2509 57),Z5775,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3452,Z6860,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3761,Z7241,(R u1 Z36 1)⟩,⟨(R (R Z1123 u82 82) u94 94),Z5009,(R (R Z1123 u82 82) u94 94),(R (R Z1123 u82 82) u94 94)⟩,⟨(R u7 Z1992 7),(R Z5532 u93 93),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2771,Z6031,Z2771,Z2771⟩⟩,⟨⟨(R u7 Z306 7),(R Z4154 u84 84),(R Z7648 u28 28),(R u7 Z306 7)⟩,⟨Z1360,(R Z5127 u84 84),Z1360,Z1360⟩,⟨Z2238,Z5615,Z2238,Z2238⟩,⟨(R u57 Z2947 57),Z6404,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u80 (R u76 Z584 76) 80),Z4516,(R u80 (R u76 Z584 76) 80),(R u80 (R u76 Z584 76) 80)⟩,⟨Z1650,Z5242,Z1650,Z1650⟩,⟨(R u62 Z2367 62),Z5710,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨(R u126 Z3305 126),Z6708,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u80 (R Z808 u72 72) 80),(R Z4923 u93 93),(R u80 (R Z808 u72 72) 80),(R u80 (R Z808 u72 72) 80)⟩,⟨(R Z1813 u103 103),Z5444,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R Z2584 u52 52),Z5799,(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3531,Z6892,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3824,(R Z7333 u28 28),(R Z87 u82 82)⟩,⟨(R u71 Z1158 71),Z5026,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2089 57),(R (R (R Z5550 u63 63) u93 93) u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z2809 126),Z6076,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u1 Z392 1),Z4230,(R Z7734 u28 28),(R u1 Z392 1)⟩,⟨(R u90 (R u76 Z1423 76) 90),(R (R (R Z5156 u63 63) u84 84) u127 127),(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨(R Z2266 u12 12),Z5636,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3018,Z6464,Z3018,Z3018⟩⟩,⟨⟨Z625,Z4582,Z625,Z625⟩,⟨(R u65 Z1700 65),Z5266,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2405,Z5732,Z2405,Z2405⟩,⟨Z3341,Z6748,Z3341,Z3341⟩⟩,⟨⟨Z922,Z4955,Z922,Z922⟩,⟨(R u104 Z1850 104),Z5464,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R Z2637 u52 52),(R (R Z5837 u63 63) u127 127),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3614,Z6962,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3861,(R (R Z7523 u28 28) u82 82),(R Z166 u12 12)⟩,⟨Z1200,(R (R Z5059 u84 84) u93 93),Z1200,Z1200⟩,⟨Z2151,(R (R (R Z5576 u63 63) u93 93) u127 127),Z2151,Z2151⟩,⟨Z2855,(R Z6196 u28 28),Z2855,Z2855⟩⟩,⟨⟨(R u76 Z470 76),Z4356,(R (R Z7764 u28 28) u52 52),(R u76 Z470 76)⟩,⟨(R u62 Z1509 62),(R (R (R Z5189 u63 63) u84 84) u127 127),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u76 Z2288 76),Z5657,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z6533 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u80 Z679 80),(R (R Z4646 u63 63) u127 127),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z1741,Z5294,Z1741,Z1741⟩,⟨(R (R (R Z2479 u16 16) u40 40) u64 64),(R (R Z5752 u63 63) u127 127),(R (R (R Z2479 u16 16) u40 40) u64 64),(R (R (R Z2479 u16 16) u40 40) u64 64)⟩,⟨Z3390,Z6811,Z3390,Z3390⟩⟩,⟨⟨Z982,(R Z4974 u93 93),Z982,Z982⟩,⟨Z1894,Z5483,Z1894,Z1894⟩,⟨Z2694,(R (R Z5861 u63 63) u127 127),Z2694,Z2694⟩,⟨Z3649,Z7045,Z3649,Z3649⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3665,(R Z7105 u52 52),(R u1 Z6 1)⟩,⟨Z1044,Z4979,Z1044,Z1044⟩,⟨Z1905,Z5492,Z1905,Z1905⟩,⟨Z2703,(R (R Z5870 u63 63) u127 127),Z2703,Z2703⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3868,(R (R Z7530 u28 28) u82 82),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1210,(R Z5064 u84 84),Z1210,Z1210⟩,⟨Z2162,(R (R (R Z5583 u63 63) u93 93) u127 127),Z2162,Z2162⟩,⟨(R (R Z2876 u103 103) u127 127),Z6224,(R (R Z2876 u103 103) u127 127),(R (R Z2876 u103 103) u127 127)⟩⟩,⟨⟨(R u76 Z479 76),(R (R Z4368 u63 63) u127 127),Z7778,(R u76 Z479 76)⟩,⟨Z1553,Z5209,Z1553,Z1553⟩,⟨Z2302,Z5664,Z2302,Z2302⟩,⟨(R Z3120 u122 122),(R Z6560 u28 28),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨Z696,Z4666,Z696,Z696⟩,⟨Z1750,Z5301,Z1750,Z1750⟩,⟨(R u104 Z2488 104),Z5759,(R u104 Z2488 104),(R u104 Z2488 104)⟩,⟨Z3418,(R Z6839 u28 28),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3735,(R Z7156 u52 52),(R u65 Z25 65)⟩,⟨Z1083,Z4995,Z1083,Z1083⟩,⟨(R u104 Z1953 104),(R Z5518 u93 93),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨Z2735,Z5988,Z2735,Z2735⟩⟩,⟨⟨Z290,Z4086,(R Z7596 u28 28),Z290⟩,⟨(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),(R (R Z5111 u84 84) u93 93),(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122)⟩,⟨Z2207,Z5603,Z2207,Z2207⟩,⟨(R u104 Z2921 104),Z6292,(R u104 Z2921 104),(R u104 Z2921 104)⟩⟩,⟨⟨(R u76 Z529 76),Z4448,(R Z7830 u52 52),(R u76 Z529 76)⟩,⟨Z1606,(R Z5231 u93 93),Z1606,Z1606⟩,⟨Z2346,(R (R Z5692 u63 63) u127 127),Z2346,Z2346⟩,⟨(R u126 Z3195 126),Z6632,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4732 u63 63) u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1771,(R Z5427 u93 93),Z1771,Z1771⟩,⟨(R u121 Z2541 121),Z5783,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3501,Z6870,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3778,(R (R Z7255 u28 28) u52 52),(R u1 Z41 1)⟩,⟨Z1129,Z5014,Z1129,Z1129⟩,⟨(R u104 Z2067 104),(R Z5538 u93 93),(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u62 Z2781 62),(R Z6048 u82 82),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4176 u84 84),(R Z7689 u28 28),(R u71 Z324 71)⟩,⟨Z1372,(R Z5141 u84 84),Z1372,Z1372⟩,⟨Z2243,Z5620,Z2243,Z2243⟩,⟨(R u121 Z2957 121),Z6416,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u80 (R u76 Z591 76) 80),Z4546,(R u80 (R u76 Z591 76) 80),(R u80 (R u76 Z591 76) 80)⟩,⟨(R u1 Z1663 1),Z5247,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 Z2384 126),Z5715,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3321,Z6727,Z3321,Z3321⟩⟩,⟨⟨(R u1 Z823 1),Z4928,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1818,Z5451,Z1818,Z1818⟩,⟨(R (R Z2608 u82 82) u122 122),(R (R Z5810 u63 63) u127 127),(R (R Z2608 u82 82) u122 122),(R (R Z2608 u82 82) u122 122)⟩,⟨Z3579,Z6898,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3829,Z7367,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1169 71),(R (R Z5035 u63 63) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2115 121),(R Z5556 u93 93),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z2818 126),Z6120,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4252 u63 63) u127 127),(R Z7744 u28 28),(R u65 Z418 65)⟩,⟨(R u90 (R u76 Z1432 76) 90),(R Z5167 u84 84),(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨(R u76 Z2275 76),Z5643,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u57 Z3033 57),(R Z6488 u52 52),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z647,Z4600,Z647,Z647⟩,⟨Z1718,Z5271,Z1718,Z1718⟩,⟨Z2431,(R (R Z5737 u63 63) u127 127),Z2431,Z2431⟩,⟨Z3357,Z6758,Z3357,Z3357⟩⟩,⟨⟨Z942,Z4960,Z942,Z942⟩,⟨(R u104 Z1856 104),Z5471,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨Z2646,(R (R Z5846 u63 63) u127 127),Z2646,Z2646⟩,⟨Z3619,(R Z6982 u28 28),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3674,Z7121,(R u1 Z13 1)⟩,⟨Z1056,Z4983,Z1056,Z1056⟩,⟨(R Z1921 u103 103),(R (R Z5502 u63 63) u127 127),(R Z1921 u103 103),(R Z1921 u103 103)⟩,⟨(R Z2714 u84 84),Z5890,(R Z2714 u84 84),(R Z2714 u84 84)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3876,(R Z7568 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1231 u72 72) u84 84),(R Z5070 u84 84),(R (R Z1231 u72 72) u84 84),(R (R Z1231 u72 72) u84 84)⟩,⟨Z2177,Z5588,Z2177,Z2177⟩,⟨(R (R (R Z2899 u40 40) u52 52) u64 64),Z6244,(R (R (R Z2899 u40 40) u52 52) u64 64),(R (R (R Z2899 u40 40) u52 52) u64 64)⟩⟩,⟨⟨(R u90 Z483 90),(R Z4386 u93 93),(R Z7792 u52 52),(R u90 Z483 90)⟩,⟨Z1564,Z5219,Z1564,Z1564⟩,⟨Z2310,(R (R Z5671 u63 63) u127 127),Z2310,Z2310⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6572,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u7 Z719 7),Z4688,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1754,Z5308,Z1754,Z1754⟩,⟨(R u80 Z2493 80),(R (R Z5767 u63 63) u127 127),(R u80 Z2493 80),(R u80 Z2493 80)⟩,⟨Z3427,(R Z6844 u28 28),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3753,(R Z7170 u52 52),(R u65 Z29 65)⟩,⟨Z1090,(R (R Z5001 u63 63) u127 127),Z1090,Z1090⟩,⟨(R u104 Z1962 104),(R Z5522 u93 93),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨Z2744,Z6004,Z2744,Z2744⟩⟩,⟨⟨(R Z294 u72 72),(R (R Z4118 u63 63) u127 127),Z7614,(R Z294 u72 72)⟩,⟨(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122),(R Z5118 u84 84),(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122)⟩,⟨Z2222,Z5608,Z2222,Z2222⟩,⟨Z2926,(R Z6360 u82 82),Z2926,Z2926⟩⟩,⟨⟨(R u76 Z575 76),Z4486,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z5235,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u62 Z2354 62),(R (R Z5701 u63 63) u127 127),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨(R u126 Z3202 126),Z6660,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u80 Z788 80),(R Z4908 u84 84),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨Z1789,Z5433,Z1789,Z1789⟩,⟨(R u121 Z2548 121),(R (R Z5787 u63 63) u127 127),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3515,Z6884,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3784,Z7265,(R u1 Z45 1)⟩,⟨(R u7 Z1139 7),Z5018,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u104 (R Z2077 u103 103) 104),(R Z5543 u93 93),(R u104 (R Z2077 u103 103) 104),(R u104 (R Z2077 u103 103) 104)⟩,⟨(R u62 Z2789 62),Z6056,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u71 Z330 71),Z4204,(R (R Z7695 u28 28) u52 52),(R u71 Z330 71)⟩,⟨Z1388,(R Z5148 u84 84),Z1388,Z1388⟩,⟨Z2248,Z5626,Z2248,Z2248⟩,⟨(R u121 Z2961 121),Z6436,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z606,Z4560,Z606,Z606⟩,⟨(R u1 Z1677 1),(R (R Z5257 u63 63) u127 127),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u126 Z2391 126),Z5719,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3325,(R Z6738 u28 28),Z3325,Z3325⟩⟩,⟨⟨(R u65 Z853 65),Z4933,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1833,Z5455,Z1833,Z1833⟩,⟨Z2613,(R (R Z5822 u63 63) u127 127),Z2613,Z2613⟩,⟨Z3594,Z6920,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3835,(R Z7503 u82 82),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1175 71),Z5039,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2123 121),(R (R (R Z5565 u63 63) u93 93) u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2837,Z6148,Z2837,Z2837⟩⟩,⟨⟨(R u65 Z431 65),Z4328,(R Z7748 u28 28),(R u65 Z431 65)⟩,⟨Z1450,(R Z5176 u84 84),Z1450,Z1450⟩,⟨Z2279,Z5650,Z2279,Z2279⟩,⟨(R u121 Z3048 121),Z6504,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z652,Z4610,Z652,Z652⟩,⟨Z1729,Z5278,Z1729,Z1729⟩,⟨(R (R Z2451 u103 103) u127 127),(R (R Z5742 u63 63) u127 127),(R (R Z2451 u103 103) u127 127),(R (R Z2451 u103 103) u127 127)⟩,⟨Z3375,(R Z6769 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R Z966 u84 84),(R Z4967 u93 93),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u104 Z1863 104),Z5475,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨Z2660,(R (R Z5851 u63 63) u127 127),Z2660,Z2660⟩,⟨Z3635,(R Z6997 u28 28),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3706,(R (R Z7135 u28 28) u52 52),(R u1 Z17 1)⟩,⟨(R Z1074 u93 93),Z4987,(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨Z1931,(R Z5509 u93 93),Z1931,Z1931⟩,⟨(R Z2718 u84 84),Z5942,(R Z2718 u84 84),(R Z2718 u84 84)⟩⟩,⟨⟨Z259,Z3881,Z7584,Z259⟩,⟨(R u57 Z1248 57),(R Z5092 u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2186 u122 122),Z5593,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u104 Z2910 104),(R Z6256 u28 28),(R u104 Z2910 104),(R u104 Z2910 104)⟩⟩,⟨⟨Z493,(R (R (R Z4418 u63 63) u93 93) u127 127),Z7812,Z493⟩,⟨(R Z1578 u63 63),(R Z5223 u93 93),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2320,(R (R Z5679 u63 63) u127 127),Z2320,Z2320⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6592,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4706 u63 63) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1758,(R (R Z5312 u63 63) u127 127),Z1758,Z1758⟩,⟨(R u80 Z2499 80),Z5771,(R u80 Z2499 80),(R u80 Z2499 80)⟩,⟨Z3443,Z6852,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3758,Z7220,(R u65 Z33 65)⟩,⟨Z1102,Z5005,Z1102,Z1102⟩,⟨Z1968,(R Z5529 u93 93),Z1968,Z1968⟩,⟨Z2767,(R Z6024 u52 52),Z2767,Z2767⟩⟩,⟨⟨Z298,(R Z4144 u84 84),Z7639,Z298⟩,⟨Z1355,(R Z5122 u84 84),Z1355,Z1355⟩,⟨Z2235,Z5612,Z2235,Z2235⟩,⟨(R u57 Z2942 57),(R Z6380 u82 82),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u76 Z580 76),Z4500,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u80 Z1640 80),Z5239,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u62 Z2362 62),(R (R Z5707 u63 63) u127 127),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨(R u126 Z3302 126),Z6692,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u80 (R u76 Z797 76) 80),(R Z4914 u84 84),(R u80 (R u76 Z797 76) 80),(R u80 (R u76 Z797 76) 80)⟩,⟨Z1794,Z5438,Z1794,Z1794⟩,⟨Z2566,Z5796,Z2566,Z2566⟩,⟨Z3522,Z6889,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3806,(R Z7288 u52 52),(R u65 Z66 65)⟩,⟨(R u7 Z1146 7),Z5022,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u104 (R (R Z2081 u72 72) u103 103) 104),(R Z5547 u93 93),(R u104 (R (R Z2081 u72 72) u103 103) 104),(R u104 (R (R Z2081 u72 72) u103 103) 104)⟩,⟨(R u126 Z2803 126),(R Z6063 u28 28),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u7 Z340 7),Z4216,Z7715,(R u7 Z340 7)⟩,⟨Z1392,(R Z5153 u84 84),Z1392,Z1392⟩,⟨Z2256,Z5633,Z2256,Z2256⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6452,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z620,Z4570,Z620,Z620⟩,⟨(R u65 Z1694 65),Z5262,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2401,Z5726,Z2401,Z2401⟩,⟨Z3335,Z6745,Z3335,Z3335⟩⟩,⟨⟨Z868,(R Z4952 u93 93),Z868,Z868⟩,⟨Z1847,Z5459,Z1847,Z1847⟩,⟨Z2632,(R (R Z5831 u63 63) u127 127),Z2632,Z2632⟩,⟨Z3610,(R Z6951 u82 82),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3858,(R Z7515 u82 82),(R Z163 u12 12)⟩,⟨Z1195,(R (R Z5053 u63 63) u127 127),Z1195,Z1195⟩,⟨Z2136,(R (R (R Z5571 u63 63) u93 93) u127 127),Z2136,Z2136⟩,⟨(R Z2850 u63 63),Z6184,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R Z462 u12 12),Z4336,(R Z7753 u28 28),(R Z462 u12 12)⟩,⟨Z1470,(R (R (R Z5182 u63 63) u84 84) u127 127),Z1470,Z1470⟩,⟨(R u76 Z2284 76),Z5654,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3071,Z6524,Z3071,Z3071⟩⟩,⟨⟨(R Z675 u16 16),Z4628,(R Z675 u16 16),(R Z675 u16 16)⟩,⟨Z1737,(R (R Z5291 u63 63) u127 127),Z1737,Z1737⟩,⟨(R (R Z2475 u40 40) u64 64),(R (R Z5749 u63 63) u127 127),(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,⟨Z3385,(R Z6799 u82 82),Z3385,Z3385⟩⟩,⟨⟨Z971,(R Z4971 u93 93),Z971,Z971⟩,⟨Z1885,(R (R Z5480 u63 63) u127 127),Z1885,Z1885⟩,⟨Z2664,Z5858,Z2664,Z2664⟩,⟨Z3644,(R Z7020 u52 52),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3716,(R Z7150 u52 52),(R u65 Z21 65)⟩,⟨Z1078,Z4991,Z1078,Z1078⟩,⟨Z1949,(R Z5514 u93 93),Z1949,Z1949⟩,⟨Z2726,Z5964,Z2726,Z2726⟩⟩,⟨⟨Z269,Z4072,(R Z7591 u28 28),Z269⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R Z5102 u84 84) u93 93),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2194,Z5599,Z2194,Z2194⟩,⟨(R u104 Z2914 104),Z6272,(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨(R Z518 u12 12),Z4432,Z7819,(R Z518 u12 12)⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z5227 u93 93),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨Z2336,Z5685,Z2336,Z2336⟩,⟨(R u62 Z3191 62),Z6616,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R (R Z4720 u63 63) u127 127),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1762,(R Z5421 u93 93),Z1762,Z1762⟩,⟨(R u57 Z2512 57),Z5776,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3456,Z6863,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3762,(R Z7249 u28 28),(R u1 Z37 1)⟩,⟨(R (R Z1124 u82 82) u94 94),Z5010,(R (R Z1124 u82 82) u94 94),(R (R Z1124 u82 82) u94 94)⟩,⟨(R u7 Z1993 7),(R Z5533 u93 93),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2772,Z6032,Z2772,Z2772⟩⟩,⟨⟨(R u7 Z314 7),(R Z4158 u84 84),(R (R Z7650 u28 28) u52 52),(R u7 Z314 7)⟩,⟨Z1361,(R Z5128 u84 84),Z1361,Z1361⟩,⟨Z2239,(R (R Z5616 u63 63) u127 127),Z2239,Z2239⟩,⟨(R u57 Z2948 57),Z6408,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u80 (R u76 Z585 76) 80),Z4518,(R u80 (R u76 Z585 76) 80),(R u80 (R u76 Z585 76) 80)⟩,⟨(R u80 Z1651 80),Z5243,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u62 Z2368 62),Z5711,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨(R u126 Z3306 126),(R Z6712 u52 52),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z811,Z4924,Z811,Z811⟩,⟨(R Z1814 u103 103),Z5445,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2585,Z5800,Z2585,Z2585⟩,⟨Z3534,Z6893,Z3534,Z3534⟩⟩⟩,⟨⟨⟨Z88,Z3825,Z7339,Z88⟩,⟨(R u71 Z1161 71),(R (R Z5028 u63 63) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2093 57),(R Z5551 u93 93),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u126 Z2812 126),Z6080,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u1 Z396 1),Z4232,(R Z7737 u28 28),(R u1 Z396 1)⟩,⟨(R u90 Z1424 90),(R Z5158 u84 84),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2269,(R (R Z5637 u63 63) u127 127),Z2269,Z2269⟩,⟨(R u57 Z3020 57),Z6468,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z629,(R (R Z4586 u63 63) u127 127),Z629,Z629⟩,⟨(R u65 Z1701 65),(R (R Z5267 u63 63) u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2423,Z5733,Z2423,Z2423⟩,⟨Z3351,Z6751,Z3351,Z3351⟩⟩,⟨⟨Z926,Z4956,Z926,Z926⟩,⟨(R u104 Z1851 104),Z5466,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2642,Z5839,Z2642,Z2642⟩,⟨Z3615,(R Z6972 u28 28),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3862,(R (R Z7524 u28 28) u82 82),(R u76 Z182 76)⟩,⟨Z1203,(R Z5060 u84 84),Z1203,Z1203⟩,⟨Z2157,(R Z5577 u93 93),Z2157,Z2157⟩,⟨Z2864,Z6200,Z2864,Z2864⟩⟩,⟨⟨(R u90 Z472 90),Z4362,(R Z7767 u28 28),(R u90 Z472 90)⟩,⟨(R u62 Z1510 62),(R Z5190 u84 84),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2289,Z5659,Z2289,Z2289⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R Z6535 u28 28),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u80 Z680 80),(R (R Z4648 u63 63) u127 127),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1743,Z5295,Z1743,Z1743⟩,⟨(R (R (R Z2480 u16 16) u40 40) u64 64),Z5754,(R (R (R Z2480 u16 16) u40 40) u64 64),(R (R (R Z2480 u16 16) u40 40) u64 64)⟩,⟨Z3412,Z6814,Z3412,Z3412⟩⟩,⟨⟨(R (R Z992 u28 28) u52 52),(R Z4975 u93 93),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1895,(R (R Z5487 u63 63) u127 127),Z1895,Z1895⟩,⟨Z2695,(R (R Z5862 u63 63) u127 127),Z2695,Z2695⟩,⟨Z3651,Z7060,Z3651,Z3651⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3668,Z7110,(R u1 Z7 1)⟩,⟨Z1046,Z4980,Z1046,Z1046⟩,⟨Z1914,(R (R Z5493 u63 63) u127 127),Z1914,Z1914⟩,⟨Z2704,(R (R Z5871 u63 63) u127 127),Z2704,Z2704⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3873,(R Z7531 u82 82),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1212,(R Z5066 u84 84),Z1212,Z1212⟩,⟨Z2171,(R (R (R Z5585 u63 63) u93 93) u127 127),Z2171,Z2171⟩,⟨(R (R Z2877 u103 103) u127 127),(R Z6228 u52 52),(R (R Z2877 u103 103) u127 127),(R (R Z2877 u103 103) u127 127)⟩⟩,⟨⟨(R u90 (R u76 Z480 76) 90),(R Z4372 u93 93),Z7779,(R u90 (R u76 Z480 76) 90)⟩,⟨Z1554,Z5211,Z1554,Z1554⟩,⟨Z2304,Z5665,Z2304,Z2304⟩,⟨(R Z3121 u122 122),(R (R Z6563 u28 28) u52 52),(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z4670 u63 63) u127 127),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1751,(R (R Z5302 u63 63) u127 127),Z1751,Z1751⟩,⟨(R u104 (R u80 Z2489 80) 104),(R (R Z5760 u63 63) u127 127),(R u104 (R u80 Z2489 80) 104),(R u104 (R u80 Z2489 80) 104)⟩,⟨Z3422,(R Z6840 u28 28),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3737,(R Z7161 u52 52),(R u65 Z26 65)⟩,⟨Z1086,Z4996,Z1086,Z1086⟩,⟨(R u104 Z1954 104),(R Z5519 u93 93),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z2738,(R Z5992 u28 28),Z2738,Z2738⟩⟩,⟨⟨Z291,Z4096,Z7601,Z291⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R (R Z5114 u63 63) u84 84) u93 93) u127 127),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2208,Z5604,Z2208,Z2208⟩,⟨Z2922,(R Z6352 u82 82),Z2922,Z2922⟩⟩,⟨⟨Z535,Z4456,(R Z7838 u52 52),Z535⟩,⟨Z1608,(R Z5232 u93 93),Z1608,Z1608⟩,⟨Z2347,Z5695,Z2347,Z2347⟩,⟨(R u126 Z3197 126),Z6644,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u71 Z749 71),(R Z4904 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1773,(R (R (R Z5430 u63 63) u93 93) u127 127),Z1773,Z1773⟩,⟨(R u121 Z2542 121),Z5784,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3503,Z6878,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3780,Z7258,(R u1 Z42 1)⟩,⟨(R u7 Z1132 7),Z5015,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u104 Z2068 104),(R Z5539 u93 93),(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨(R u62 Z2783 62),Z6051,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4182 u84 84),(R Z7690 u28 28),(R u71 Z325 71)⟩,⟨Z1373,(R Z5142 u84 84),Z1373,Z1373⟩,⟨Z2244,Z5622,Z2244,Z2244⟩,⟨(R u121 Z2958 121),Z6420,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u76 Z592 76),(R (R Z4550 u63 63) u127 127),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u1 Z1666 1),Z5251,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u126 Z2386 126),(R (R Z5716 u63 63) u127 127),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3322,Z6731,Z3322,Z3322⟩⟩,⟨⟨(R u1 Z827 1),Z4930,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1820,Z5452,Z1820,Z1820⟩,⟨(R (R Z2610 u82 82) u122 122),(R (R Z5813 u63 63) u127 127),(R (R Z2610 u82 82) u122 122),(R (R Z2610 u82 82) u122 122)⟩,⟨Z3589,(R Z6899 u52 52),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3830,(R (R Z7491 u28 28) u82 82),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1171 71),Z5036,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2117 121),(R (R (R Z5558 u63 63) u93 93) u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2825,Z6124,Z2825,Z2825⟩⟩,⟨⟨(R u65 Z424 65),(R Z4313 u93 93),(R Z7745 u28 28),(R u65 Z424 65)⟩,⟨(R u90 Z1433 90),(R Z5168 u84 84),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2276,(R (R Z5646 u63 63) u127 127),Z2276,Z2276⟩,⟨(R u57 Z3034 57),Z6492,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z649 u93 93),Z4602,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1723,Z5273,Z1723,Z1723⟩,⟨Z2440,Z5739,Z2440,Z2440⟩,⟨Z3359,Z6760,Z3359,Z3359⟩⟩,⟨⟨Z943,Z4963,Z943,Z943⟩,⟨(R u104 Z1857 104),(R (R Z5472 u63 63) u127 127),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2647,Z5847,Z2647,Z2647⟩,⟨Z3620,Z6983,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3675,(R Z7129 u28 28),(R u1 Z14 1)⟩,⟨(R Z1070 u93 93),Z4984,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z1922,(R (R Z5505 u63 63) u127 127),Z1922,Z1922⟩,⟨(R Z2715 u84 84),Z5906,(R Z2715 u84 84),(R Z2715 u84 84)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3877,Z7569,(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1233 u72 72) u84 84),(R Z5071 u84 84),(R (R Z1233 u72 72) u84 84),(R (R Z1233 u72 72) u84 84)⟩,⟨Z2180,Z5589,Z2180,Z2180⟩,⟨(R (R Z2900 u52 52) u64 64),Z6245,(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩⟩,⟨⟨Z484,(R Z4392 u93 93),Z7799,Z484⟩,⟨Z1565,Z5220,Z1565,Z1565⟩,⟨Z2313,Z5673,Z2313,Z2313⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6576,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4692 u63 63) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1755,(R (R Z5309 u63 63) u127 127),Z1755,Z1755⟩,⟨(R u104 (R u80 Z2495 80) 104),Z5768,(R u104 (R u80 Z2495 80) 104),(R u104 (R u80 Z2495 80) 104)⟩,⟨Z3428,(R Z6845 u28 28),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3754,(R Z7172 u52 52),(R u65 Z30 65)⟩,⟨Z1098,Z5002,Z1098,Z1098⟩,⟨(R u104 Z1963 104),(R Z5524 u93 93),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z2761,Z6008,Z2761,Z2761⟩⟩,⟨⟨(R Z295 u72 72),(R (R Z4120 u63 63) u127 127),(R Z7616 u52 52),(R Z295 u72 72)⟩,⟨Z1341,(R Z5119 u84 84),Z1341,Z1341⟩,⟨Z2224,Z5609,Z2224,Z2224⟩,⟨(R u57 Z2938 57),(R (R Z6364 u28 28) u82 82),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u80 (R u76 Z577 76) 80),Z4488,(R u80 (R u76 Z577 76) 80),(R u80 (R u76 Z577 76) 80)⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),Z5236,(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨(R u62 Z2356 62),(R (R Z5704 u63 63) u127 127),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨(R u126 Z3207 126),Z6664,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u80 (R u76 Z790 76) 80),(R Z4910 u84 84),(R u80 (R u76 Z790 76) 80),(R u80 (R u76 Z790 76) 80)⟩,⟨Z1790,Z5434,Z1790,Z1790⟩,⟨(R u121 Z2550 121),(R (R Z5788 u63 63) u127 127),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3517,Z6885,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3789,Z7268,(R u65 Z62 65)⟩,⟨(R u7 Z1141 7),Z5019,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u104 (R (R Z2078 u72 72) u103 103) 104),(R Z5544 u93 93),(R u104 (R (R Z2078 u72 72) u103 103) 104),(R u104 (R (R Z2078 u72 72) u103 103) 104)⟩,⟨(R u62 Z2790 62),Z6057,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R (R (R u71 Z333 71) u72 72) u103 103),Z4208,Z7705,(R (R (R u71 Z333 71) u72 72) u103 103)⟩,⟨Z1389,(R Z5149 u84 84),Z1389,Z1389⟩,⟨Z2250,Z5628,Z2250,Z2250⟩,⟨(R u121 Z2962 121),Z6440,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z609,Z4562,Z609,Z609⟩,⟨(R u1 Z1678 1),Z5258,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u126 Z2393 126),Z5722,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3326,Z6740,Z3326,Z3326⟩⟩,⟨⟨(R u65 Z854 65),Z4934,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1842 u52 52),Z5456,(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨Z2626,Z5824,Z2626,Z2626⟩,⟨Z3595,(R Z6922 u28 28),Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z141,Z3839,(R Z7508 u82 82),Z141⟩,⟨Z1177,(R (R Z5041 u63 63) u127 127),Z1177,Z1177⟩,⟨(R u121 Z2125 121),(R Z5566 u93 93),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2838,Z6168,Z2838,Z2838⟩⟩,⟨⟨Z436,Z4330,(R Z7750 u28 28),Z436⟩,⟨Z1459,(R (R (R Z5177 u63 63) u84 84) u127 127),Z1459,Z1459⟩,⟨Z2280,(R (R Z5651 u63 63) u127 127),Z2280,Z2280⟩,⟨(R u121 Z3058 121),Z6508,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z657,Z4614,Z657,Z657⟩,⟨Z1734,(R (R Z5284 u63 63) u127 127),Z1734,Z1734⟩,⟨(R (R Z2452 u103 103) u127 127),(R (R Z5746 u63 63) u127 127),(R (R Z2452 u103 103) u127 127),(R (R Z2452 u103 103) u127 127)⟩,⟨Z3376,Z6772,Z3376,Z3376⟩⟩,⟨⟨(R Z967 u84 84),(R Z4968 u93 93),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1871,Z5476,Z1871,Z1871⟩,⟨Z2661,(R (R Z5852 u63 63) u127 127),Z2661,Z2661⟩,⟨Z3637,(R (R Z6999 u28 28) u52 52),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3708,Z7138,(R u1 Z18 1)⟩,⟨(R Z1075 u93 93),Z4988,(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨Z1943,(R Z5510 u93 93),Z1943,Z1943⟩,⟨Z2719,Z5955,Z2719,Z2719⟩⟩,⟨⟨Z261,Z4056,(R Z7588 u28 28),Z261⟩,⟨(R u57 Z1251 57),(R Z5095 u84 84),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R Z2187 u122 122),Z5596,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z2911,Z6260,Z2911,Z2911⟩⟩,⟨⟨(R Z514 u12 12),(R (R (R Z4420 u63 63) u93 93) u127 127),(R Z7813 u52 52),(R Z514 u12 12)⟩,⟨(R Z1579 u63 63),(R Z5224 u93 93),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2330,Z5681,Z2330,Z2330⟩,⟨(R u62 Z3181 62),(R Z6596 u52 52),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R (R Z4707 u63 63) u127 127),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1759,(R Z5418 u93 93),Z1759,Z1759⟩,⟨(R u104 (R u80 Z2500 80) 104),Z5772,(R u104 (R u80 Z2500 80) 104),(R u104 (R u80 Z2500 80) 104)⟩,⟨Z3445,Z6856,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3759,(R Z7228 u28 28),(R u65 Z34 65)⟩,⟨Z1105,Z5006,Z1105,Z1105⟩,⟨Z1975,(R Z5530 u93 93),Z1975,Z1975⟩,⟨Z2769,Z6028,Z2769,Z2769⟩⟩,⟨⟨(R u7 Z304 7),(R Z4146 u84 84),(R Z7644 u28 28),(R u7 Z304 7)⟩,⟨Z1358,(R Z5125 u84 84),Z1358,Z1358⟩,⟨Z2236,Z5613,Z2236,Z2236⟩,⟨(R u57 Z2943 57),(R Z6392 u82 82),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u76 Z582 76),Z4506,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u80 Z1642 80),Z5240,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u62 Z2364 62),Z5708,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨(R u126 Z3303 126),Z6700,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u80 Z800 80),(R (R (R Z4920 u63 63) u84 84) u127 127),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1799,(R (R Z5442 u63 63) u127 127),Z1799,Z1799⟩,⟨(R Z2581 u52 52),Z5797,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3524,Z6890,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3818,(R Z7316 u82 82),(R u65 Z68 65)⟩,⟨(R u7 Z1148 7),Z5023,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2083,(R Z5548 u93 93),Z2083,Z2083⟩,⟨(R u126 Z2806 126),(R Z6064 u28 28),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z387,Z4218,(R Z7716 u52 52),Z387⟩,⟨Z1393,(R Z5154 u84 84),Z1393,Z1393⟩,⟨Z2259,Z5634,Z2259,Z2259⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6456 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z621,Z4576,Z621,Z621⟩,⟨(R u65 Z1695 65),Z5264,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2402,Z5728,Z2402,Z2402⟩,⟨Z3337,(R Z6746 u52 52),Z3337,Z3337⟩⟩,⟨⟨Z877,Z4953,Z877,Z877⟩,⟨Z1848,Z5461,Z1848,Z1848⟩,⟨(R Z2634 u52 52),(R (R Z5834 u63 63) u127 127),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3611,(R Z6955 u82 82),Z3611,Z3611⟩⟩⟩,⟨⟨⟨Z164,Z3859,(R Z7518 u82 82),Z164⟩,⟨Z1197,(R (R Z5055 u63 63) u127 127),Z1197,Z1197⟩,⟨Z2141,(R Z5573 u93 93),Z2141,Z2141⟩,⟨(R Z2851 u63 63),Z6188,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R (R Z464 u12 12) u26 26),Z4340,(R (R Z7757 u28 28) u52 52),(R (R Z464 u12 12) u26 26)⟩,⟨Z1472,(R (R (R Z5186 u63 63) u84 84) u127 127),Z1472,Z1472⟩,⟨(R u76 Z2286 76),Z5655,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R (R Z3092 u52 52) u64 64),(R Z6528 u52 52),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R Z676 u16 16),Z4632,(R Z676 u16 16),(R Z676 u16 16)⟩,⟨Z1739,Z5292,Z1739,Z1739⟩,⟨(R (R Z2477 u16 16) u64 64),Z5750,(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,⟨Z3386,(R Z6802 u82 82),Z3386,Z3386⟩⟩,⟨⟨Z973,(R Z4972 u93 93),Z973,Z973⟩,⟨Z1888,Z5481,Z1888,Z1888⟩,⟨Z2665,(R (R Z5859 u63 63) u127 127),Z2665,Z2665⟩,⟨Z3645,(R Z7032 u52 52),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3725,Z7151,(R u65 Z22 65)⟩,⟨Z1079,Z4992,Z1079,Z1079⟩,⟨(R Z1950 u40 40),(R Z5515 u93 93),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2729,Z5968,Z2729,Z2729⟩⟩,⟨⟨Z270,Z4081,(R Z7593 u28 28),Z270⟩,⟨(R u121 Z1276 121),(R (R Z5105 u84 84) u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2196,Z5600,Z2196,Z2196⟩,⟨(R u104 Z2916 104),Z6280,(R u104 Z2916 104),(R u104 Z2916 104)⟩⟩,⟨⟨Z519,Z4434,(R Z7821 u52 52),Z519⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z5228 u93 93),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2342,(R (R Z5686 u63 63) u127 127),Z2342,Z2342⟩,⟨(R u62 Z3192 62),Z6620,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4726 u63 63) u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1763,(R Z5423 u93 93),Z1763,Z1763⟩,⟨(R u57 Z2518 57),Z5777,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3458,Z6865,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3763,(R Z7250 u28 28),(R u1 Z38 1)⟩,⟨(R Z1126 u94 94),(R (R Z5011 u63 63) u127 127),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u7 Z1995 7),(R Z5535 u93 93),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 Z2774 62),Z6036,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4162 u84 84),Z7657,(R u7 Z315 7)⟩,⟨(R Z1363 u28 28),(R Z5132 u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2240,Z5617,Z2240,Z2240⟩,⟨(R u121 Z2954 121),(R Z6409 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u76 Z588 76),Z4528,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u80 Z1652 80),Z5244,(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u126 Z2377 126),Z5712,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨(R Z3315 u127 127),Z6713,(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R u1 Z814 1),Z4925,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1815,Z5446,Z1815,Z1815⟩,⟨(R Z2586 u52 52),(R (R Z5801 u63 63) u127 127),(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3545,Z6894,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3826,(R Z7358 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1163 71),Z5029,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2095 57),(R Z5552 u93 93),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z2813 126),Z6092,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u1 Z398 1),Z4240,(R (R Z7739 u28 28) u52 52),(R u1 Z398 1)⟩,⟨(R u76 Z1426 76),(R Z5163 u84 84),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2270,Z5639,Z2270,Z2270⟩,⟨(R u57 Z3021 57),Z6472,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z632,(R (R Z4588 u63 63) u127 127),Z632,Z632⟩,⟨(R u65 Z1703 65),Z5268,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2425 u63 63),Z5734,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3352,(R Z6754 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z932,Z4957,Z932,Z932⟩,⟨Z1852,Z5467,Z1852,Z1852⟩,⟨Z2643,Z5840,Z2643,Z2643⟩,⟨Z3616,Z6974,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),Z3863,(R (R Z7527 u28 28) u82 82),(R (R Z190 u72 72) u84 84)⟩,⟨Z1205,(R Z5061 u84 84),Z1205,Z1205⟩,⟨Z2159,(R (R (R Z5580 u63 63) u93 93) u127 127),Z2159,Z2159⟩,⟨(R (R Z2872 u103 103) u127 127),Z6204,(R (R Z2872 u103 103) u127 127),(R (R Z2872 u103 103) u127 127)⟩⟩,⟨⟨Z473,(R (R Z4365 u63 63) u127 127),(R (R Z7768 u28 28) u52 52),Z473⟩,⟨(R u62 Z1515 62),(R (R (R Z5191 u63 63) u84 84) u127 127),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2295,Z5660,Z2295,Z2295⟩,⟨Z3117,(R Z6536 u28 28),Z3117,Z3117⟩⟩,⟨⟨Z683,Z4652,Z683,Z683⟩,⟨Z1744,(R (R Z5297 u63 63) u127 127),Z1744,Z1744⟩,⟨(R u104 Z2482 104),Z5755,(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3413,(R Z6829 u28 28),Z3413,Z3413⟩⟩,⟨⟨Z1023,(R Z4976 u93 93),Z1023,Z1023⟩,⟨Z1897,Z5488,Z1897,Z1897⟩,⟨Z2697,(R (R Z5867 u63 63) u127 127),Z2697,Z2697⟩,⟨Z3656,(R Z7097 u28 28),Z3656,Z3656⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36823 ok36823)
