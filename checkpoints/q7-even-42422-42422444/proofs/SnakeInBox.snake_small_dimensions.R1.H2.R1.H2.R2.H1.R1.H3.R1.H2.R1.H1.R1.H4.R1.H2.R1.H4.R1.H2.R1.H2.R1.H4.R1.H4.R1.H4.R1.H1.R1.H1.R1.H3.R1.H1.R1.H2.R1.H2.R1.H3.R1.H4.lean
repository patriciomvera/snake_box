import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s23557 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8265060162915189489688) (lf 57349) (lf 57349)) (node (lf 135252682399922) (lf 136347495432250) (lf 135252682399922) (lf 135252682399922)) (node (lf 6913024067) (lf 8781541968785162420236) (lf 6913024067) (lf 6913024067)) (lf 3408201)) (node (node (lf 5436088337) (lf 125351037042732) (lf 5436088337) (lf 5436088337)) (node (lf 954875284410613892) (lf 1144037459110920256) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 69826438291535) (lf 111061412429856) (lf 69826438291535) (lf 69826438291535)) (lf 3482023)) (node (node (lf 14698111123) (lf 116553870278708) (lf 14698111123) (lf 14698111123)) (node (lf 7449747535) (lf 9150666036628746534988) (lf 7449747535) (lf 7449747535)) (lf 7986798647) (lf 131948911951883)) (node (node (lf 1400875) (lf 1008906378532044854) (lf 1400875) (lf 1400875)) (node (lf 52232641372183) (lf 9150666047623862812768) (lf 52232641372183) (lf 52232641372183)) (lf 3195163) (lf 1117018061242564708))) (node (node (node (lf 1089541) (lf 8486484142194890063896) (lf 1089541) (lf 1089541)) (node (lf 69823350956063) (lf 139646433148986) (lf 69823350956063) (lf 69823350956063)) (node (lf 1603345245796859940) (lf 720658406301761558) (lf 1603345245796859940) (lf 1603345245796859940)) (lf 3342673)) (node (node (lf 14161191059) (lf 1026937269984591916) (lf 14161191059) (lf 14161191059)) (node (lf 44535120453701) (lf 1035940071326974024) (lf 44535120453701) (lf 44535120453701)) (node (lf 140203773485231) (lf 13288128550) (lf 140203773485231) (lf 140203773485231)) (lf 3219847)) (node (node (lf 4228112411) (lf 1144026463994478644) (lf 4228112411) (lf 4228112411)) (node (lf 16040845519) (lf 9150611997831264501844) (lf 16040845519) (lf 16040845519)) (lf 69826438225983) (lf 125351036928011)) (node (node (lf 26941055082509) (lf 1116992771199664182) (lf 26941055082509) (lf 26941055082509)) (node (lf 50033349713947) (lf 9150666053121420951658) (lf 50033349713947) (lf 50033349713947)) (lf 3195179) (lf 1143997876691894296))) (node (node (node (lf 10201727108) (lf 9372062965723380514840) (lf 10201727108) (lf 10201727108)) (node (lf 1597507) (lf 1144050653250650170) (lf 1597507) (lf 1597507)) (node (lf 16712081639) (lf 720660605325017114) (lf 16712081639) (lf 16712081639)) (lf 3162463)) (node (node (lf 14295441557) (lf 1144034160575987756) (lf 14295441557) (lf 14295441557)) (node (lf 129206509478091) (lf 1026940568519524424) (lf 129206509478091) (lf 129206509478091)) (node (lf 16175186128) (lf 13288128560) (lf 16175186128) (lf 16175186128)) (lf 83566776221707)) (node (node (lf 35736342749209) (lf 136347495612468) (lf 35736342749209) (lf 35736342749209)) (node (lf 132506252353741) (lf 1144034160575987798) (lf 132506252353741) (lf 132506252353741)) (lf 3227907) (lf 136347495432199)) (node (node (lf 12819226795) (lf 1116992771199778870) (lf 12819226795) (lf 12819226795)) (node (lf 69825498701911) (lf 8781325796003048243212) (lf 69825498701911) (lf 69825498701911)) (lf 3424565) (lf 8264961083723387158552))) (node (node (node (lf 81605370723245044590002182) (lf 4832313388) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 55530236715075) (lf 1035944469373550656) (lf 55530236715075) (lf 55530236715075)) (node (lf 131407411962027) (lf 111061009776666) (lf 131407411962027) (lf 131407411962027)) (lf 3359079)) (node (node (lf 100066162573463) (lf 1144014369366392884) (lf 100066162573463) (lf 100066162573463)) (node (lf 1495239061920104516) (lf 1080992560946430024) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 1859763) (lf 122059079008326) (lf 1859763) (lf 1859763)) (lf 136348770959404)) (node (node (lf 2885984291) (lf 1053967664244621364) (lf 2885984291) (lf 2885984291)) (node (lf 14295916739) (lf 9371954915616207143002) (lf 14295916739) (lf 14295916739)) (lf 3162383) (lf 131948912230411)) (node (node (lf 3959873587) (lf 8634112154473037873206) (lf 3959873587) (lf 3959873587)) (node (lf 9371954918371161129118) (lf 9395634188) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3350935) (lf 83567716073496)))) (node (node (node (node (lf 548883) (lf 9150503878454858579992) (lf 548883) (lf 548883)) (node (lf 1414164371814629418) (lf 125351037042746) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 15772459235) (lf 9932406804) (lf 15772459235) (lf 15772459235)) (lf 3162443)) (node (node (lf 14026940557) (lf 136347495497772) (lf 14026940557) (lf 14026940557)) (node (lf 47833655337027) (lf 1117018059967332416) (lf 47833655337027) (lf 47833655337027)) (node (lf 110621361574202983892762670) (lf 11408850980) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 3424627)) (node (node (lf 1319067) (lf 125351037042740) (lf 1319067) (lf 1319067)) (node (lf 6375989319) (lf 1080980466318360660) (lf 6375989319) (lf 6375989319)) (lf 16712130743) (lf 1053942377691824182)) (node (node (lf 58827831877675) (lf 918834384642506806) (lf 58827831877675) (lf 58827831877675)) (node (lf 12618104419007622332438) (lf 8855473108646722584676) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3178785) (lf 1117024658312331376))) (node (node (node (lf 2483200005) (lf 8412724187497681911832) (lf 2483200005) (lf 2483200005)) (node (lf 140200551833775) (lf 1144034160575987770) (lf 140200551833775) (lf 140200551833775)) (node (lf 61029808365607) (lf 82466593603606) (lf 61029808365607) (lf 61029808365607)) (lf 3473749)) (node (node (lf 12013756563) (lf 1144030862041055276) (lf 12013756563) (lf 12013756563)) (node (lf 180325276262468) (lf 1008922871206674504) (lf 180325276262468) (lf 180325276262468)) (node (lf 9372026984762366017710) (lf 15972810790) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 3441021)) (node (node (lf 6375858207) (lf 1026937269984591924) (lf 6375858207) (lf 6375858207)) (node (lf 62127843434569) (lf 9150621005030519259220) (lf 62127843434569) (lf 62127843434569)) (lf 1720444884026638398) (lf 136347495383047)) (node (node (lf 1351106279510409228) (lf 9371864823832450269238) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 122610245066955) (lf 936831193717538838) (lf 122610245066955) (lf 122610245066955)) (lf 3375405) (lf 83568655499288))) (node (node (node (lf 614411) (lf 119852807651372) (lf 614411) (lf 614411)) (node (lf 13356277955) (lf 119852807815232) (lf 13356277955) (lf 13356277955)) (node (lf 1974501) (lf 10335059994) (lf 1974501) (lf 1974501)) (lf 3318163)) (node (node (lf 30238247673875) (lf 1035953265466703916) (lf 30238247673875) (lf 30238247673875)) (node (lf 129207314800843) (lf 1144034160575987784) (lf 129207314800843) (lf 129207314800843)) (node (lf 958515) (lf 107764890763326) (lf 958515) (lf 958515)) (lf 3490021387)) (node (node (lf 53330676293649) (lf 1035947767908483124) (lf 53330676293649) (lf 53330676293649)) (node (lf 1080987069898670284) (lf 1144037459110920278) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 3350935) (lf 5771952139)) (node (node (lf 62126769446959) (lf 8634058111277509328950) (lf 62126769446959) (lf 62126769446959)) (node (lf 105784551419033653416149022) (lf 7305604284502109274124) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3408183) (lf 9150404799263056248856))) (node (node (node (lf 1695889) (lf 136347495383084) (lf 1695889) (lf 1695889)) (node (lf 55531042054213) (lf 125351037157440) (lf 55531042054213) (lf 55531042054213)) (node (lf 130857656139946) (lf 8781505947684724785178) (lf 130857656139946) (lf 130857656139946)) (lf 3359083)) (node (node (lf 153933775577108) (lf 125351036928052) (lf 153933775577108) (lf 153933775577108)) (node (lf 114912724082829) (lf 1144050653250650184) (lf 114912724082829) (lf 114912724082829)) (node (lf 958565) (lf 130855843250256) (lf 958565) (lf 958565)) (lf 4832264203)) (node (node (lf 12013887651) (lf 1080990361923141684) (lf 12013887651) (lf 12013887651)) (node (lf 981901281160872082) (lf 9371972930014716657754) (lf 981901281160872082) (lf 981901281160872082)) (lf 3293455) (lf 1008926172627337306)) (node (node (lf 100067571941522) (lf 8855491097756464660534) (lf 100067571941522) (lf 100067571941522)) (node (lf 53332689952801) (lf 107761535320076) (lf 53332689952801) (lf 53332689952801)) (lf 3473729) (lf 1080947480969347096)))) (node (node (node (node (lf 1335429) (lf 8855392002071987912728) (lf 1335429) (lf 1335429)) (node (lf 1564735) (lf 139646433034298) (lf 1564735) (lf 1564735)) (node (lf 15504007331) (lf 107762072190996) (lf 15504007331) (lf 15504007331)) (lf 3391821)) (node (node (lf 1543675923) (lf 1008918473160097836) (lf 1543675923) (lf 1543675923)) (node (lf 56630687899719) (lf 1144040757645852736) (lf 56630687899719) (lf 56630687899719)) (node (lf 132507192090799) (lf 13153894436) (lf 132507192090799) (lf 132507192090799)) (lf 3252619)) (node (node (lf 1220749) (lf 136347495497780) (lf 1220749) (lf 1220749)) (node (lf 14027448519) (lf 8855419056655101018196) (lf 14027448519) (lf 14027448519)) (lf 2039929) (lf 1144014369366392843)) (node (node (lf 129204361715875) (lf 1008906378532094006) (lf 129204361715875) (lf 129204361715875)) (node (lf 16711852185) (lf 9150639028225121796196) (lf 16711852185) (lf 16711852185)) (lf 3326241) (lf 954846689523761176))) (node (node (node (lf 1613957) (lf 8486529178191163850776) (lf 1613957) (lf 1613957)) (node (lf 139650796011678) (lf 1144037459110920250) (lf 139650796011678) (lf 139650796011678)) (node (lf 13208400238163494748198) (lf 93468555034646) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3408215)) (node (node (lf 46732801122323) (lf 131948912230444) (lf 46732801122323) (lf 46732801122323)) (node (lf 50032947060803) (lf 1080980466318344264) (lf 50032947060803) (lf 50032947060803)) (node (lf 9372022478413690945710) (lf 11408900138) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 3359103)) (node (node (lf 14966595743) (lf 1117009263874179124) (lf 14966595743) (lf 14966595743)) (node (lf 62128917192777) (lf 9371999948313946046548) (lf 62128917192777) (lf 62128917192777)) (lf 140203773386943) (lf 4832362503)) (node (node (lf 4228259887) (lf 8855392018564662329398) (lf 4228259887) (lf 4228259887)) (node (lf 122060489244874) (lf 936842188833816618) (lf 122060489244874) (lf 122060489244874)) (lf 3522861) (lf 1035911484024455192))) (node (node (node (lf 1663115) (lf 100059450884140) (lf 1663115) (lf 1663115)) (node (lf 13624729795) (lf 128649974579264) (lf 13624729795) (lf 13624729795)) (node (lf 1925227) (lf 936833390257422362) (lf 1925227) (lf 1925227)) (lf 3490145)) (node (node (lf 47832447000599) (lf 1117021358502264876) (lf 47832447000599) (lf 47832447000599)) (node (lf 8634058124478226456714) (lf 1117015860944044104) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 811091) (lf 130854635290686) (lf 811091) (lf 811091)) (lf 4832198667)) (node (node (lf 87046201075363972919787536) (lf 1144034160575987764) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1080987069898670224) (lf 1144039658134208598) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 3547567) (lf 1117004865827602439)) (node (node (lf 62126769446929) (lf 8412724203990356328502) (lf 62126769446929) (lf 62126769446929)) (node (lf 123710025195679) (lf 87970325725196) (lf 123710025195679) (lf 123710025195679)) (lf 3359035) (lf 954846689523875864))) (node (node (node (lf 1695903) (lf 5771886636) (lf 1695903) (lf 1695903)) (node (lf 117111747289283) (lf 1026940568519524416) (lf 117111747289283) (lf 117111747289283)) (node (lf 1957999) (lf 10737713184) (lf 1957999) (lf 1957999)) (lf 3539307)) (node (node (lf 10805780629) (lf 116553870213172) (lf 10805780629) (lf 10805780629)) (node (lf 936861435992506508) (lf 9150566957436944203852) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 8523817079) (lf 8781650085962545086532) (lf 8523817079) (lf 8523817079)) (lf 5771788299)) (node (node (lf 29140078338053) (lf 1144042956669141044) (lf 29140078338053) (lf 29140078338053)) (node (lf 1531287650685304852) (lf 9372063002007264231514) (lf 1531287650685304852) (lf 1531287650685304852)) (lf 3227925) (lf 1144034161448697946)) (node (node (lf 11363716796102272647188) (lf 9372026953419035902006) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 15101321425) (lf 130851279847436) (lf 15101321425) (lf 15101321425)) (lf 3178821) (lf 954846689523990552)))) (node (node (node (node (lf 1335443) (lf 1026904284635775000) (lf 1335443) (lf 1335443)) (node (lf 69823350956091) (lf 1117009263874179130) (lf 69823350956091) (lf 69823350956091)) (node (lf 1876069) (lf 5903651740395191353366) (lf 1876069) (lf 1876069)) (lf 3211601)) (node (node (lf 5570224147) (lf 1117004865827602476) (lf 5570224147) (lf 5570224147)) (node (lf 13826056386) (lf 954875276826345544) (lf 13826056386) (lf 13826056386)) (node (lf 140203773485287) (lf 11408850982) (lf 140203773485287) (lf 140203773485287)) (lf 3449251)) (node (node (lf 2214846487) (lf 1035940071326974004) (lf 2214846487) (lf 2214846487)) (node (lf 14966972619) (lf 8855446078252865290324) (lf 14966972619) (lf 14966972619)) (lf 25233924212) (lf 116553870163979)) (node (node (lf 128654337392778) (lf 1116992771199598646) (lf 128654337392778) (lf 128654337392778)) (node (lf 16644735128) (lf 9372063007504822370404) (lf 16644735128) (lf 16644735128)) (lf 3227943) (lf 1026904284635430936))) (node (node (node (lf 319495) (lf 8855473066865280729112) (lf 319495) (lf 319495)) (node (lf 175926223028272) (lf 1144040757645852730) (lf 175926223028272) (lf 175926223028272)) (node (lf 16577781959) (lf 108861718052886) (lf 16577781959) (lf 16577781959)) (lf 3359067)) (node (node (lf 10182836929063844724740) (lf 1026940568519524396) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 99740291179273090748661770) (lf 126450683002952) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 202317723713584) (lf 122057199960106) (lf 202317723713584) (lf 202317723713584)) (lf 3473791)) (node (node (lf 12819095703) (lf 125351037157428) (lf 12819095703) (lf 12819095703)) (node (lf 101553901350691461298487312) (lf 1008926169741606998) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 140203706269886) (lf 119852807749643)) (node (node (lf 7449468971) (lf 1026920777310191670) (lf 7449468971) (lf 7449468971)) (node (lf 999919527894007962) (lf 6272568601973985820684) (lf 999919527894007962) (lf 999919527894007962)) (lf 3260721) (lf 1143997876691959832))) (node (node (node (lf 81000834017446539126980612) (lf 1053942375476805676) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 15235375299) (lf 1117004865827602496) (lf 15235375299) (lf 15235375299)) (node (lf 1630363545429098538) (lf 8191120065332397817882) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3424613)) (node (node (lf 100615985504407) (lf 1008906378532012084) (lf 100615985504407) (lf 100615985504407)) (node (lf 44535388921925) (lf 1117018059967332424) (lf 44535388921925) (lf 44535388921925)) (node (lf 2023651) (lf 122058944790596) (lf 2023651) (lf 2023651)) (lf 5771722763)) (node (node (lf 15100813457) (lf 1080987063388209204) (lf 15100813457) (lf 15100813457)) (node (lf 6107603027) (lf 1144050653250650198) (lf 6107603027) (lf 6107603027)) (lf 3244301) (lf 1026937272601968724)) (node (node (lf 1466419) (lf 8486529194683838267446) (lf 1466419) (lf 1466419)) (node (lf 140202699612319) (lf 855760899175399436) (lf 140202699612319) (lf 140202699612319)) (lf 3522875) (lf 1035911484024504344))) (node (node (node (lf 2214731789) (lf 116553870278700) (lf 2214731789) (lf 2214731789)) (node (lf 117111747289221) (lf 1144034160575987776) (lf 117111747289221) (lf 117111747289221)) (node (lf 69826572574823) (lf 882793492458635296) (lf 69826572574823) (lf 69826572574823)) (lf 3375473)) (node (node (lf 50031738740763) (lf 128649974513716) (lf 50031738740763) (lf 50031738740763)) (node (lf 1695823) (lf 8855464088253328293964) (lf 1695823) (lf 1695823)) (lf 8523800679) (lf 126450682724363)) (node (node (lf 10773348923200854310916) (lf 100060390441014) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14295802005) (lf 9371972933313251541088) (lf 14295802005) (lf 14295802005)) (lf 3277079) (lf 1053965465221333003)) (node (node (lf 11437512784544503578662) (lf 116553870213178) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1859683) (lf 8781505939988143390732) (lf 1859683) (lf 1859683)) (lf 3162439) (lf 1116976278525247512))))) (node (node (node (node (node (lf 155653) (lf 8412634115505134338072) (lf 155653) (lf 155653)) (node (lf 135252212596886) (lf 116553870278714) (lf 135252212596886) (lf 135252212596886)) (node (lf 6913024035) (lf 8191291194421656813580) (lf 6913024035) (lf 6913024035)) (lf 3424585)) (node (node (lf 5436219409) (lf 126450682888236) (lf 5436219409) (lf 5436219409)) (node (lf 1026932878448541828) (lf 1035953265466703936) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 69826438291503) (lf 114359947362336) (lf 69826438291503) (lf 69826438291503)) (lf 3539313)) (node (node (lf 981871590588432522) (lf 5771952180) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 5302214727) (lf 9372062994310682837068) (lf 5302214727) (lf 5302214727)) (lf 7986667575) (lf 136347495333899)) (node (node (lf 25841543503907) (lf 1026920777309962294) (lf 25841543503907) (lf 25841543503907)) (node (lf 65426780905495) (lf 9372026976508780085344) (lf 65426780905495) (lf 65426780905495)) (lf 3277083) (lf 1144039658134208523))) (node (node (node (lf 1409392645) (lf 8855419023669752184856) (lf 1409392645) (lf 1409392645)) (node (lf 34638576148527) (lf 1008926169741606970) (lf 34638576148527) (lf 34638576148527)) (node (lf 15369789637) (lf 87970996813846) (lf 15369789637) (lf 15369789637)) (lf 3375445)) (node (node (lf 10403111059) (lf 1035944469373550636) (lf 10403111059) (lf 10403111059)) (node (lf 1477224663142154308) (lf 1080976068271767624) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 140203773452495) (lf 13556596774) (lf 140203773452495) (lf 140203773452495)) (lf 3375485)) (node (node (lf 6375596059) (lf 116554004594740) (lf 6375596059) (lf 6375596059)) (node (lf 1712209) (lf 9371972926716181774420) (lf 1712209) (lf 1712209)) (lf 1720444884563640414) (lf 126450682773515)) (node (node (lf 1351106279510458404) (lf 1144014369366540342) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1558297154224275530) (lf 9372063010803357253738) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3244331) (lf 83567715975192))) (node (node (node (lf 106507) (lf 4832264236) (lf 106507) (lf 106507)) (node (lf 4765294659) (lf 112155286896704) (lf 4765294659) (lf 4765294659)) (node (lf 1974503) (lf 6272613645666841002010) (lf 1974503) (lf 1974503)) (lf 3211615)) (node (node (lf 14295408773) (lf 1080987063388209196) (lf 14295408773) (lf 14295408773)) (node (lf 120410282221763) (lf 1053962166686400584) (lf 120410282221763) (lf 120410282221763)) (node (lf 974965) (lf 13959299120) (lf 974965) (lf 974965)) (lf 83567178874891)) (node (node (lf 53330676293663) (lf 139646433148980) (lf 53330676293663) (lf 53330676293663)) (node (lf 123709085556881) (lf 1026943867054456918) (lf 123709085556881) (lf 123709085556881)) (lf 3260675) (lf 136348770959424)) (node (node (lf 16040452267) (lf 1144014369366655030) (lf 16040452267) (lf 16040452267)) (node (lf 69825364451415) (lf 693631310979350540) (lf 69825364451415) (lf 69825364451415)) (lf 3473717) (lf 8412535036313332006936))) (node (node (node (lf 1187979) (lf 116553870164012) (lf 1187979) (lf 1187979)) (node (lf 55531042021443) (lf 1117009263874179136) (lf 55531042021443) (lf 55531042021443)) (node (lf 131407411765419) (lf 114359544709146) (lf 131407411765419) (lf 131407411765419)) (lf 3408231)) (node (node (lf 100066162565266) (lf 4832313396) (lf 100066162565266) (lf 100066162565266)) (node (lf 1495239061920104460) (lf 1117021358502264904) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 1728691) (lf 130855172161606) (lf 1728691) (lf 1728691)) (lf 139646432804875)) (node (node (lf 6644080675) (lf 1117018059967332404) (lf 6644080675) (lf 6644080675)) (node (lf 14295916691) (lf 8486529214475047567450) (lf 14295916691) (lf 14295916691)) (lf 3211535) (lf 136347495612423)) (node (node (lf 3691405347) (lf 8855473083357955145782) (lf 3691405347) (lf 3691405347)) (node (lf 1144037465621381278) (lf 936825693676109836) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 3375425) (lf 1008889885857677336)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9371864807339775852568) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1414164371814629402) (lf 126450682888250) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 15369789635) (lf 9932423188) (lf 15369789635) (lf 15369789635)) (lf 3195211)) (node (node (lf 1319057) (lf 139646433034284) (lf 1319057) (lf 1319057)) (node (lf 56629748359235) (lf 1144039658134208576) (lf 56629748359235) (lf 56629748359235)) (node (lf 132507192090855) (lf 882798990016725028) (lf 132507192090855) (lf 132507192090855)) (lf 3473779)) (node (node (lf 10403094669) (lf 126450682888244) (lf 10403094669) (lf 10403094669)) (node (lf 7449731143) (lf 1117009263874195540) (lf 7449731143) (lf 7449731143)) (lf 17114783975) (lf 1116992771199516679)) (node (node (lf 58827831861283) (lf 954863182198341686) (lf 58827831861283) (lf 58827831861283)) (node (lf 12618104422856248573974) (lf 9150621013826612281444) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3211553) (lf 1144046255204073483))) (node (node (node (lf 4630683653) (lf 8486511163792654336024) (lf 4630683653) (lf 4630683653)) (node (lf 140200551833759) (lf 1026943867054456890) (lf 140200551833759) (lf 140200551833759)) (node (lf 61029808136231) (lf 10066624534) (lf 61029808136231) (lf 61029808136231)) (lf 3490133)) (node (node (lf 14161240211) (lf 119852807929900) (lf 14161240211) (lf 14161240211)) (node (lf 1663051) (lf 1026937269984591944) (lf 1663051) (lf 1663051)) (node (lf 8855513644349823500462) (lf 891820483057057830) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3473789)) (node (node (lf 10805829787) (lf 1035944469373550644) (lf 10805829787) (lf 10805829787)) (node (lf 53331750395977) (lf 9371981933915436531796) (lf 53331750395977) (lf 53331750395977)) (lf 140204310388959) (lf 136347495383051)) (node (node (lf 1433647) (lf 954863182332723254) (lf 1433647) (lf 1433647)) (node (lf 122610245066907) (lf 765696606900404250) (lf 122610245066907) (lf 122610245066907)) (lf 3391789) (lf 981868287690702872))) (node (node (node (lf 1155211) (lf 123151745187884) (lf 1155211) (lf 1155211)) (node (lf 13624713411) (lf 123151745351744) (lf 13624713411) (lf 13624713411)) (node (lf 2040037) (lf 84665616875546) (lf 2040037) (lf 2040037)) (lf 3375457)) (node (node (lf 47830433718291) (lf 1117018059967332396) (lf 47830433718291) (lf 47830433718291)) (node (lf 129207314768067) (lf 1026943867054456904) (lf 129207314768067) (lf 129207314768067)) (node (lf 974947) (lf 108864402407486) (lf 974947) (lf 974947)) (lf 3892674571)) (node (node (lf 10625612834976808763408) (lf 1053962166686400564) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 1008921229322190992) (lf 1035953265466703958) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3416479) (lf 136348770959432)) (node (node (lf 35737416605713) (lf 8855419040162426601526) (lf 35737416605713) (lf 35737416605713)) (node (lf 105785658228184424664121374) (lf 8191048000041778364428) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3424567) (lf 9371765728147973521432))) (node (node (node (lf 1433739) (lf 139646432919596) (lf 1433739) (lf 1433739)) (node (lf 55531042086981) (lf 136347495612480) (lf 55531042086981) (lf 55531042086981)) (node (lf 130857655943338) (lf 8191246166121964421146) (lf 130857655943338) (lf 130857655943338)) (lf 3391851)) (node (node (lf 10268893333) (lf 128649974464564) (lf 10268893333) (lf 10268893333)) (node (lf 112713566560397) (lf 8486457149184428113996) (lf 112713566560397) (lf 112713566560397)) (node (lf 958549) (lf 130856782774366) (lf 958549) (lf 958549)) (lf 112155286732811)) (node (node (lf 15235113123) (lf 1117019159478976564) (lf 15235113123) (lf 15235113123)) (node (lf 1744981) (lf 9371981937213971415130) (lf 1744981) (lf 1744981)) (lf 3326223) (lf 1080983766665396314)) (node (node (lf 29140480991253) (lf 9150639002936354357302) (lf 29140480991253) (lf 29140480991253)) (node (lf 193520556818512) (lf 108861046964236) (lf 193520556818512) (lf 193520556818512)) (lf 3506497) (lf 1116976278525181976)))) (node (node (node (node (lf 1597573) (lf 9150539907251877609496) (lf 1597573) (lf 1597573)) (node (lf 35738356244535) (lf 1117004865827602490) (lf 35738356244535) (lf 35738356244535)) (node (lf 15772442819) (lf 108861583835156) (lf 15772442819) (lf 15772442819)) (lf 3457357)) (node (node (lf 1812111379) (lf 1026932871938015276) (lf 1812111379) (lf 1812111379)) (node (lf 56630687948871) (lf 1117021358502264896) (lf 56630687948871) (lf 56630687948871)) (node (lf 140203907735783) (lf 13288128548) (lf 140203907735783) (lf 140203907735783)) (lf 3375481)) (node (node (lf 87971266199692) (lf 139646433034292) (lf 87971266199692) (lf 87971266199692)) (node (lf 14966989007) (lf 9150566961834990714964) (lf 14966989007) (lf 14966989007)) (lf 206716307161204) (lf 4295442443)) (node (node (lf 95668988559498) (lf 1026920777310011446) (lf 95668988559498) (lf 95668988559498)) (node (lf 16711950489) (lf 9371999957110039068772) (lf 16711950489) (lf 16711950489)) (lf 3227941) (lf 83568655433752))) (node (node (node (lf 13221601413) (lf 8855464059666025971736) (lf 13221601413) (lf 13221601413)) (node (lf 139650795946142) (lf 1117018059967332410) (lf 139650795946142) (lf 139650795946142)) (node (lf 16040911075) (lf 10066722838) (lf 16040911075) (lf 16040911075)) (lf 3424599)) (node (node (lf 29138736029701) (lf 136347495612460) (lf 29138736029701) (lf 29138736029701)) (node (lf 58829979623499) (lf 1117009263874179144) (lf 58829979623499) (lf 58829979623499)) (node (lf 1974385) (lf 108863060230186) (lf 1974385) (lf 1974385)) (lf 3383707)) (node (node (lf 10671579287) (lf 1144030862041055284) (lf 10671579287) (lf 10671579287)) (node (lf 62127843385361) (lf 9150666041026793046100) (lf 62127843385361) (lf 62127843385361)) (lf 140204243271902) (lf 4832362507)) (node (node (lf 7449485359) (lf 9150539923744552026166) (lf 7449485359) (lf 7449485359)) (node (lf 122060489244826) (lf 936857581996605510) (lf 122060489244826) (lf 122060489244826)) (lf 3178801) (lf 1053925882802372632))) (node (node (node (lf 1155085) (lf 100059853537324) (lf 1155085) (lf 1155085)) (node (lf 14161600707) (lf 131948912115776) (lf 14161600707) (lf 14161600707)) (node (lf 61030076801099) (lf 999883785980133402) (lf 61030076801099) (lf 61030076801099)) (lf 3514795)) (node (node (lf 47832447049751) (lf 1117024657037197356) (lf 47832447049751) (lf 47832447049751)) (node (lf 8634058123378647646346) (lf 1035953265466703944) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 811059) (lf 108864805060676) (lf 811059) (lf 811059)) (lf 112155286667275)) (node (node (lf 15100813471) (lf 1026943867054456884) (lf 15100813471) (lf 15100813471)) (node (lf 1080987069898653840) (lf 1117019159478976598) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 3383707) (lf 1008922871206674439)) (node (node (lf 11215908654132681342992) (lf 8486511180285328752694) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 140202833862863) (lf 7231844329804901122060) (lf 140202833862863) (lf 140202833862863)) (lf 3391803) (lf 83568655548440))) (node (node (node (lf 1695919) (lf 136347495432236) (lf 1695919) (lf 1695919)) (node (lf 125907840311491) (lf 1035947767908483136) (lf 125907840311491) (lf 125907840311491)) (node (lf 62129856929895) (lf 10737729568) (lf 62129856929895) (lf 62129856929895)) (lf 3285391)) (node (node (lf 1253525) (lf 5771886644) (lf 1253525) (lf 1253525)) (node (lf 114362968260748) (lf 8855446073854818779212) (lf 114362968260748) (lf 114362968260748)) (node (lf 8121147495) (lf 8191291226307494019142) (lf 8121147495) (lf 8121147495)) (lf 119852807651339)) (node (node (lf 55528894341157) (lf 1117024657037197364) (lf 55528894341157) (lf 55528894341157)) (node (lf 12544308434414017740820) (lf 8486529217773582450784) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3162391) (lf 1026943867054456839)) (node (node (lf 1387172460461588500) (lf 9372062982216054931510) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 15101321377) (lf 7305766414088694906892) (lf 15101321377) (lf 15101321377)) (lf 3195205) (lf 1008889885857742872)))) (node (node (node (node (lf 1597587) (lf 1080947480969527320) (lf 1597587) (lf 1597587)) (node (lf 35738356211759) (lf 1144030862041055290) (lf 35738356211759) (lf 35738356211759)) (node (lf 1603345245797105732) (lf 693636808537489430) (lf 1603345245797105732) (lf 1603345245797105732)) (lf 3244369)) (node (node (lf 10134659219) (lf 116554004594732) (lf 10134659219) (lf 10134659219)) (node (lf 15436669122) (lf 112155958018120) (lf 15436669122) (lf 15436669122)) (node (lf 131407411994831) (lf 393254) (lf 131407411994831) (lf 131407411994831)) (lf 3473785)) (node (node (lf 4228128799) (lf 1053954470104891444) (lf 4228128799) (lf 4228128799)) (node (lf 16040714443) (lf 9150593983432754987092) (lf 16040714443) (lf 16040714443)) (lf 2040055) (lf 5771837451)) (node (node (lf 26941055131685) (lf 1026920777310076982) (lf 26941055131685) (lf 26941055131685)) (node (lf 16644833432) (lf 9150639029324633423974) (lf 16644833432) (lf 16644833432)) (lf 3260711) (lf 1035911484024389656))) (node (node (node (lf 581639) (lf 9371981900930087698456) (lf 581639) (lf 581639)) (node (lf 175926223028256) (lf 1117021358502264890) (lf 175926223028256) (lf 175926223028256)) (node (lf 1108016365720846534) (lf 114359276273686) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3391835)) (node (node (lf 10182981044251920580612) (lf 1035947767908483116) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 99740291233317385788735498) (lf 131948912230472) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1657386792661942320) (lf 130853293113386) (lf 1657386792661942320) (lf 1657386792661942320)) (lf 3506559)) (node (node (lf 14966579351) (lf 126450683002932) (lf 14966579351) (lf 14966579351)) (node (lf 101553901350691461298454544) (lf 1026940568519524438) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 1148553160883421374) (lf 119856096297024)) (node (node (lf 4228243495) (lf 1035927976699150390) (lf 4228243495) (lf 4228243495)) (node (lf 1826911) (lf 675616913140924428) (lf 1826911) (lf 1826911)) (lf 3309873) (lf 819738698957897752))) (node (node (node (lf 13758505101) (lf 1116992771199516716) (lf 13758505101) (lf 13758505101)) (node (lf 8338874188302428700867) (lf 1144026463994478656) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1630363545428901930) (lf 8781415875692177211418) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3457381)) (node (node (lf 819742003801809042) (lf 1035927976698888244) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 44535388921869) (lf 1144039658134208584) (lf 44535388921869) (lf 44535388921869)) (node (lf 2023635) (lf 130855037943876) (lf 2023635) (lf 2023635)) (lf 119852807585803)) (node (node (lf 123705863905425) (lf 1117015860944044084) (lf 123705863905425) (lf 123705863905425)) (node (lf 6107619411) (lf 8486511200076538052698) (lf 6107619411) (lf 6107619411)) (lf 3260685) (lf 1117009263874179079)) (node (node (lf 3691421747) (lf 8855464076158700388406) (lf 3691421747) (lf 3691421747)) (node (lf 1144037465621479630) (lf 882782497342275596) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3162431) (lf 1080947480969297944))) (node (node (node (lf 3288473613) (lf 5771952172) (lf 3288473613) (lf 3288473613)) (node (lf 125907840311429) (lf 1026943867054456896) (lf 125907840311429) (lf 125907840311429)) (node (lf 62129856897103) (lf 104464342564896) (lf 62129856897103) (lf 62129856897103)) (lf 3408241)) (node (node (lf 10404224882845061103626) (lf 136347495432244) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 5436465227) (lf 9150611993433217990732) (lf 5436465227) (lf 5436465227)) (lf 8523800663) (lf 128649974415367)) (node (node (lf 56628540137507) (lf 918834384642457654) (lf 56628540137507) (lf 56628540137507)) (node (lf 117112082825364) (lf 8855473106447699329120) (lf 117112082825364) (lf 117112082825364)) (lf 3293463) (lf 1080987063388209163)) (node (node (lf 11437512784544503578646) (lf 5771886650) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6913040483) (lf 7305793435686459179020) (lf 6913040483) (lf 6913040483)) (lf 3211591) (lf 1143997876692123672))))) (node (node (node (node (node (lf 286725) (lf 8486421091800106762264) (lf 286725) (lf 286725)) (node (lf 135252682399894) (lf 5771952186) (lf 135252682399894) (lf 135252682399894)) (node (lf 7181459491) (lf 8781650055176219508748) (lf 7181459491) (lf 7181459491)) (lf 3457353)) (node (node (lf 1187981) (lf 128649974579244) (lf 1187981) (lf 1187981)) (node (lf 1026937276495052932) (lf 1053967664244621376) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 110621361578709332567638062) (lf 130852622024736) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 3359091)) (node (node (lf 10805797013) (lf 119852807815220) (lf 10805797013) (lf 10805797013)) (node (lf 6375989323) (lf 1008922871206690900) (lf 6375989323) (lf 6375989323)) (lf 17114800375) (lf 136348770959412)) (node (node (lf 32438747504683) (lf 1116992771199549494) (lf 32438747504683) (lf 32438747504683)) (node (lf 12618104422856248672326) (lf 9372063005305799114848) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3293467) (lf 1144042956669141003))) (node (node (node (lf 2483134469) (lf 9150566928849641881624) (lf 2483134469) (lf 2483134469)) (node (lf 69823216705591) (lf 1080983764853276730) (lf 69823216705591) (lf 69823216705591)) (node (lf 15369781444) (lf 7010483406417541988374) (lf 15369781444) (lf 15369781444)) (lf 3391829)) (node (node (lf 12013723795) (lf 1080980466318344236) (lf 12013723795) (lf 12013723795)) (node (lf 180324806475844) (lf 1117004865827602504) (lf 180324806475844) (lf 180324806475844)) (node (lf 140203773452463) (lf 13959299110) (lf 140203773452463) (lf 140203773452463)) (lf 3391869)) (node (node (lf 4228112407) (lf 981901273039798324) (lf 4228112407) (lf 4228112407)) (node (lf 44535523156041) (lf 8634112170965712289876) (lf 44535523156041) (lf 44535523156041)) (lf 1720444884563640382) (lf 128649974464523)) (node (node (lf 1351106279510458380) (lf 8633995060882726027318) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1558297154224275482) (lf 9372063014101892137072) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3260715) (lf 918817891967991832))) (node (node (node (lf 221195) (lf 112155286732844) (lf 221195) (lf 221195)) (node (lf 5033730115) (lf 116553870278720) (lf 5033730115) (lf 5033730115)) (node (lf 2040039) (lf 87971265249306) (lf 2040039) (lf 2040039)) (lf 3244383)) (node (node (lf 954846693886673028) (lf 1117015860944044076) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 129206375243971) (lf 1080983764853276744) (lf 129206375243971) (lf 129206375243971)) (node (lf 958563) (lf 15972810800) (lf 958563) (lf 958563)) (lf 1026904284635267083)) (node (node (lf 35736342700049) (lf 1008926169741606964) (lf 35736342700049) (lf 35736342700049)) (node (lf 132505178579089) (lf 1080987063388209238) (lf 132505178579089) (lf 132505178579089)) (lf 3293443) (lf 139646432968715)) (node (node (lf 16040583343) (lf 8265123229802647207990) (lf 16040583343) (lf 16040583343)) (node (lf 69825364418639) (lf 6272586616372495335436) (lf 69825364418639) (lf 69825364418639)) (lf 3522869) (lf 8486322012608304431128))) (node (node (node (lf 1302673) (lf 119852807700524) (lf 1302673) (lf 1302673)) (node (lf 46734412161093) (lf 1144030862041055296) (lf 46734412161093) (lf 46734412161093)) (node (lf 129207851638955) (lf 122056126218266) (lf 129207851638955) (lf 129207851638955)) (lf 3424615)) (node (node (lf 1253401) (lf 119852807700532) (lf 1253401) (lf 1253401)) (node (lf 1495239061920055308) (lf 1117024657037197384) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 135255098540210) (lf 114362765934666) (lf 135255098540210) (lf 135255098540210)) (lf 3892740107)) (node (node (lf 2886000675) (lf 1144039658134208564) (lf 2886000675) (lf 2886000675)) (node (lf 14698569923) (lf 8855464095949909688410) (lf 14698569923) (lf 14698569923)) (lf 3244303) (lf 136347495612427)) (node (node (lf 12282388643) (lf 9150620988537844842550) (lf 12282388643) (lf 12282388643)) (node (lf 1144036915530023070) (lf 999876089398820876) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3408193) (lf 1026904284635594776)))) (node (node (node (node (lf 1138821) (lf 8412670144302153367576) (lf 1138821) (lf 1138821)) (node (lf 1414164371814563866) (lf 131948912115770) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 15369789603) (lf 9932505108) (lf 15369789603) (lf 15369789603)) (lf 3244363)) (node (node (lf 1712273) (lf 954875276826345516) (lf 1712273) (lf 1712273)) (node (lf 47834058006599) (lf 1080990361923141696) (lf 47834058006599) (lf 47834058006599)) (node (lf 140203907735787) (lf 393252) (lf 140203907735787) (lf 140203907735787)) (lf 3506547)) (node (node (lf 1269901) (lf 128649974579252) (lf 1269901) (lf 1269901)) (node (lf 7449862223) (lf 1144030862041071700) (lf 7449862223) (lf 7449862223)) (lf 17114783927) (lf 1116992771199516683)) (node (node (lf 90067113590792198824411146) (lf 100061330014262) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 16711950549) (lf 9371981942711529554020) (lf 16711950549) (lf 16711950549)) (lf 3244321) (lf 83567715909656))) (node (node (node (lf 1155205) (lf 8855446045267516456984) (lf 1155205) (lf 1155205)) (node (lf 105015575691422) (lf 1035951066443415610) (lf 105015575691422) (lf 105015575691422)) (node (lf 13208400242012121219142) (lf 10066640918) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3539285)) (node (node (lf 1220629) (lf 123151745466412) (lf 1220629) (lf 1220629)) (node (lf 50033081294923) (lf 1035944469373550664) (lf 50033081294923) (lf 50033081294923)) (node (lf 9372026984762365821102) (lf 999906875724562470) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 3506557)) (node (node (lf 10805829783) (lf 1053958868151468084) (lf 10805829783) (lf 10805829783)) (node (lf 62127843418185) (lf 8855491114249139077204) (lf 62127843418185) (lf 62127843418185)) (lf 140204310388927) (lf 136348770959418)) (node (node (lf 3288719403) (lf 8486457137089800208438) (lf 3288719403) (lf 3288719403)) (node (lf 122610245001371) (lf 958502) (lf 122610245001371) (lf 122610245001371)) (lf 3440941) (lf 1008889885857579032))) (node (node (node (lf 1269899) (lf 128649974415404) (lf 1269899) (lf 1269899)) (node (lf 14161584323) (lf 125351037042752) (lf 14161584323) (lf 14161584323)) (node (lf 2040049) (lf 10335076378) (lf 2040049) (lf 2040049)) (lf 3408225)) (node (node (lf 30238650343447) (lf 1053968763756265516) (lf 30238650343447) (lf 30238650343447)) (node (lf 8043708269824413548682) (lf 1035951066443415624) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 974931) (lf 114361960628286) (lf 974931) (lf 974931)) (lf 4295327755)) (node (node (lf 10625756950164884619280) (lf 1080983764853276724) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 1080978823360118928) (lf 1080989262411497558) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 3449251) (lf 1008918476045942860)) (node (node (lf 62126769446957) (lf 9150566945342316298294) (lf 62126769446957) (lf 62126769446957)) (node (lf 105785658223678075989245982) (lf 8781343810401557757964) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3506487) (lf 83567179153432))) (node (node (node (lf 1695883) (lf 4832362540) (lf 1695883) (lf 1695883)) (node (lf 97926090784102505085681668) (lf 139646433148992) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 129207784521898) (lf 8191291202118238208026) (lf 129207784521898) (lf 129207784521898)) (lf 3441003)) (node (node (lf 10805780631) (lf 136347495383092) (lf 10805780631) (lf 10805780631)) (node (lf 114912724033677) (lf 9150539935839179931724) (lf 114912724033677) (lf 114912724033677)) (node (lf 958517) (lf 8191246189211708604484) (lf 958517) (lf 958517)) (lf 116553870114827)) (node (node (lf 29140078338083) (lf 1080992560946430004) (lf 29140078338083) (lf 29140078338083)) (node (lf 46734814781461) (lf 9150639022727563657306) (lf 46734814781461) (lf 46734814781461)) (lf 3178773) (lf 1117012563684425818)) (node (node (lf 1387172460461703204) (lf 9371999931821271629878) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 193520556818464) (lf 111060070252556) (lf 193520556818464) (lf 193520556818464)) (lf 3522881) (lf 1143997876692058136)))) (node (node (node (node (lf 1204363) (lf 981868287690981400) (lf 1204363) (lf 1204363)) (node (lf 35738356244527) (lf 1144026463994478650) (lf 35738356244527) (lf 35738356244527)) (node (lf 15772442787) (lf 114359142055956) (lf 15772442787) (lf 15772442787)) (lf 3490125)) (node (node (lf 5570207763) (lf 1035940071326973996) (lf 5570207763) (lf 5570207763)) (node (lf 98530627489893313900199942) (lf 1117024657037197376) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 140203907735759) (lf 13959299108) (lf 140203907735759) (lf 140203907735759)) (lf 3408249)) (node (node (lf 1302559) (lf 1008918473160097844) (lf 1302559) (lf 1302559)) (node (lf 16040730831) (lf 9371927890719907987540) (lf 16040730831) (lf 16040730831)) (lf 206716307161204) (lf 4832313355)) (node (node (lf 1053937981793255562) (lf 1035927976698970166) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 16644833492) (lf 9150666049822886068324) (lf 16644833492) (lf 16644833492)) (lf 3309861) (lf 981868287690637336))) (node (node (node (lf 13221666949) (lf 9150611964845915668504) (lf 13221666949) (lf 13221666949)) (node (lf 1144019320927797406) (lf 1144039658134208570) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 16577847527) (lf 104463671476246) (lf 16577847527) (lf 16577847527)) (lf 3490135)) (node (node (lf 46732801155093) (lf 139646433148972) (lf 46732801155093) (lf 46732801155093)) (node (lf 58829979639883) (lf 123151745466440) (lf 58829979639883) (lf 58829979639883)) (node (lf 62129856716849) (lf 111062083518506) (lf 62129856716849) (lf 62129856716849)) (lf 3408255)) (node (node (lf 12819095707) (lf 119852807929908) (lf 12819095707) (lf 12819095707)) (node (lf 101553310987325458780586000) (lf 9372026969911710318676) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 140204243271870) (lf 112155286831115)) (node (node (lf 3154468903) (lf 9371900852629469298742) (lf 3154468903) (lf 3154468903)) (node (lf 122060489179290) (lf 81373255860236) (lf 122060489179290) (lf 122060489179290)) (lf 3211569) (lf 1080947480969248792))) (node (node (node (lf 9887652990688889487364) (lf 918834384642424876) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 15235342531) (lf 136347495497792) (lf 15235342531) (lf 15235342531)) (node (lf 61030076604459) (lf 93468823470106) (lf 61030076604459) (lf 61030076604459)) (lf 3375461)) (node (node (lf 84022336846697872777953286) (lf 1144050653250650156) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 8634058124478159274122) (lf 1053967664244621384) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 679987) (lf 111063828348996) (lf 679987) (lf 679987)) (lf 116553870049291)) (node (node (lf 123705863954585) (lf 1035951066443415604) (lf 123705863954585) (lf 123705863954585)) (node (lf 1728595) (lf 1117021358502264918) (lf 1728595) (lf 1728595)) (lf 3178765) (lf 1008922871206674443)) (node (node (lf 11216124826914795126800) (lf 9150593966940080570422) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 140202833862815) (lf 9395535884) (lf 140202833862815) (lf 140202833862815)) (lf 3440955) (lf 1008889885857628184))) (node (node (node (lf 927837191354318986) (lf 139646432968748) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 125908377182403) (lf 1080983764853276736) (lf 125908377182403) (lf 125908377182403)) (node (lf 69826572574827) (lf 93469226123296) (lf 69826572574827) (lf 69826572574827)) (lf 3309935)) (node (node (lf 1319065) (lf 125351036977204) (lf 1319065) (lf 1319065)) (node (lf 112713499443340) (lf 9150593979034708475980) (lf 112713499443340) (lf 112713499443340)) (node (lf 8121147479) (lf 8191291228506517274698) (lf 8121147479) (lf 8121147479)) (lf 123154631229492)) (node (node (lf 55528894275589) (lf 1144046255204073524) (lf 55528894275589) (lf 55528894275589)) (node (lf 1531287650685190164) (lf 8855464099248444571744) (lf 1531287650685190164) (lf 1531287650685190164)) (lf 3211543) (lf 1026943867054456843)) (node (node (lf 1499191) (lf 4832362554) (lf 1499191) (lf 1499191)) (node (lf 15101206689) (lf 7674701295563557027852) (lf 15101206689) (lf 15101206689)) (lf 3227973) (lf 1026904284635660312)))) (node (node (node (node (lf 1597603) (lf 1143997876692238360) (lf 1597603) (lf 1597603)) (node (lf 35738356211743) (lf 123151745466426) (lf 35738356211743) (lf 35738356211743)) (node (lf 1603345245797105700) (lf 84672461881366) (lf 1603345245797105700) (lf 1603345245797105700)) (lf 3260753)) (node (node (lf 10403094675) (lf 981901273039798316) (lf 10403094675) (lf 10403094675)) (node (lf 15436726471) (lf 1008918473160097864) (lf 15436726471) (lf 15436726471)) (node (lf 131407411994799) (lf 12751192102) (lf 131407411994799) (lf 131407411994799)) (lf 3539321)) (node (node (lf 6375612447) (lf 1080976068271767604) (lf 6375612447) (lf 6375612447)) (node (lf 14966972615) (lf 8486529211176512684116) (lf 14966972615) (lf 14966972615)) (lf 3113076) (lf 119852807700491)) (node (node (lf 26941055131661) (lf 1035927976699035702) (lf 26941055131661) (lf 26941055131661)) (node (lf 1794139) (lf 9150666050922397696102) (lf 1794139) (lf 1794139)) (lf 3309863) (lf 1080947480969183256))) (node (node (node (lf 1253509) (lf 9150638986443679940632) (lf 1253509) (lf 1253509)) (node (lf 1441187619047604256) (lf 1117024657037197370) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 16711999717) (lf 122055857782806) (lf 16711999717) (lf 16711999717)) (lf 3440987)) (node (node (lf 10268876947) (lf 1080983764853276716) (lf 10268876947) (lf 10268876947)) (node (lf 113813212455107) (lf 136347495612488) (lf 113813212455107) (lf 113813212455107)) (node (lf 202317723467824) (lf 12751192112) (lf 202317723467824) (lf 202317723467824)) (lf 3539327)) (node (node (lf 14966841503) (lf 128649974693940) (lf 14966841503) (lf 14966841503)) (node (lf 123709085573325) (lf 1080983764853276758) (lf 123709085573325) (lf 123709085573325)) (lf 3162371) (lf 123151745286155)) (node (node (lf 7449468967) (lf 1053942375477067830) (lf 7449468967) (lf 7449468967)) (node (lf 53332690034775) (lf 82472767504396) (lf 53332690034775) (lf 53332690034775)) (lf 3375413) (lf 819738699360550936))) (node (node (node (lf 13758472325) (lf 1144014369366392876) (lf 13758472325) (lf 13758472325)) (node (lf 1613893) (lf 1008922871206674496) (lf 1613893) (lf 1613893)) (node (lf 1630361895557480490) (lf 10335158298) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3506533)) (node (node (lf 86871620378770) (lf 1053942375476805684) (lf 86871620378770) (lf 86871620378770)) (node (lf 42336231399437) (lf 1117019159478976584) (lf 42336231399437) (lf 42336231399437)) (node (lf 2023603) (lf 111063962566726) (lf 2023603) (lf 2023603)) (lf 123151745122315)) (node (node (lf 1008894837821472912) (lf 1144037459110920244) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 5839151171) (lf 8855446081551400173658) (lf 5839151171) (lf 5839151171)) (lf 3293453) (lf 119852807929867)) (node (node (lf 3959857203) (lf 9150611981338590085174) (lf 3959857203) (lf 3959857203)) (node (lf 1008928926708908190) (lf 999876089398738956) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3244351) (lf 1116976278525132824))) (node (node (node (lf 5435957261) (lf 119852807815212) (lf 5435957261) (lf 5435957261)) (node (lf 125908377182341) (lf 1035951066443415616) (lf 125908377182341) (lf 125908377182341)) (node (lf 62129856897071) (lf 107762877497376) (lf 62129856897071) (lf 62129856897071)) (lf 3441009)) (node (node (lf 10404368998033136959498) (lf 139646432968756) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 5436465223) (lf 9371972922318135263308) (lf 5436465223) (lf 5436465223)) (lf 8523800631) (lf 128649974415371)) (node (node (lf 10846928735012479320070) (lf 954863182198292534) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 52232641470487) (lf 9371981940512506298464) (lf 52232641470487) (lf 52232641470487)) (lf 3408153) (lf 1144037459110920199)) (node (node (lf 105015642841239) (lf 123151745286202) (lf 105015642841239) (lf 105015642841239)) (node (lf 7181475939) (lf 8781532961585907662860) (lf 7181475939) (lf 7181475939)) (lf 3227975) (lf 7822338305145354944536))))) (node (node (node (node (node (lf 286739) (lf 8855355973274968883224) (lf 286739) (lf 286739)) (node (lf 34638576050203) (lf 123151745351738) (lf 34638576050203) (lf 34638576050203)) (node (lf 15504023779) (lf 81367081975828) (lf 15504023779) (lf 15504023779)) (lf 3490121)) (node (node (lf 10805715085) (lf 131948912115756) (lf 10805715085) (lf 10805715085)) (node (lf 1026937276964839556) (lf 1080989262411497536) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 110621361578709332299202606) (lf 311332) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 3391859)) (node (node (lf 10805797005) (lf 123151745351732) (lf 10805797005) (lf 10805797005)) (node (lf 7449731147) (lf 1026937269984608340) (lf 7449731147) (lf 7449731147)) (lf 16712130791) (lf 139646432870411)) (node (node (lf 32438613270563) (lf 100060390490166) (lf 32438613270563) (lf 32438613270563)) (node (lf 12618104422856248672278) (lf 8634112179761805312100) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3326235) (lf 1117024657037197319))) (node (node (node (lf 4630618117) (lf 9371927857734559154200) (lf 4630618117) (lf 4630618117)) (node (lf 96114251522628260181950494) (lf 1117012562409111610) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1892455) (lf 765694402843934742) (lf 1892455) (lf 1892455)) (lf 3424597)) (node (node (lf 14161207443) (lf 1117009263874179116) (lf 14161207443) (lf 14161207443)) (node (lf 180325276262470) (lf 116554004594760) (lf 180325276262470) (lf 180325276262470)) (node (lf 9372026984762366017742) (lf 14898937894) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 3416479)) (node (node (lf 6375596055) (lf 1008922871206674484) (lf 6375596055) (lf 6375596055)) (node (lf 53331750412361) (lf 8855473099850629562452) (lf 53331750412361) (lf 53331750412361)) (lf 1720444884563509310) (lf 131948912001035)) (node (node (lf 1351104630041640972) (lf 9150503894947532996662) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1558295504352788506) (lf 10067288086) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3309867) (lf 954846689523826712))) (node (node (node (lf 352267) (lf 116553870114860) (lf 352267) (lf 352267)) (node (lf 5033746499) (lf 5771952192) (lf 5033746499) (lf 5033746499)) (node (lf 16712081637) (lf 7010483408616565243930) (lf 16712081637) (lf 16712081637)) (lf 3277151)) (node (node (lf 1237015) (lf 1144037459110920236) (lf 1237015) (lf 1237015)) (node (lf 129207314784459) (lf 1117012562409111624) (lf 129207314784459) (lf 129207314784459)) (node (lf 958547) (lf 891820483057057840) (lf 958547) (lf 958547)) (lf 1080947480969019403)) (node (node (lf 53330676293657) (lf 1026940568519524404) (lf 53330676293657) (lf 53330676293657)) (node (lf 132506252353681) (lf 1117015860944044118) (lf 132506252353681) (lf 132506252353681)) (lf 3318163) (lf 5771952135)) (node (node (lf 35737416622125) (lf 8486484158687564480566) (lf 35737416622125) (lf 35737416622125)) (node (lf 69825364418591) (lf 84671790792716) (lf 69825364418591) (lf 69825364418591)) (lf 3359031) (lf 8855256894083166552088))) (node (node (node (lf 1433745) (lf 123151745237036) (lf 1433745) (lf 1433745)) (node (lf 55530505183301) (lf 119852807929920) (lf 55530505183301) (lf 55530505183301)) (node (lf 130857656139978) (lf 7305766421785276301338) (lf 130857656139978) (lf 130857656139978)) (lf 3457383)) (node (node (lf 18143619768341) (lf 123151745237044) (lf 18143619768341) (lf 18143619768341)) (node (lf 114912724082885) (lf 1144046255204073544) (lf 114912724082885) (lf 114912724082885)) (node (lf 991349) (lf 122059750096976) (lf 991349) (lf 991349)) (lf 4295393291)) (node (node (lf 6644129827) (lf 1053968763756265524) (lf 6644129827) (lf 6644129827)) (node (lf 14698569875) (lf 9150612001129799385178) (lf 14698569875) (lf 14698569875)) (lf 3260687) (lf 139646433148939)) (node (node (lf 12282388627) (lf 9371981917422762115126) (lf 12282388627) (lf 12282388627)) (node (lf 1843297) (lf 104463000387596) (lf 1843297) (lf 1843297)) (lf 3440961) (lf 1035911484024553496)))) (node (node (node (node (lf 1204357) (lf 8486457120597125791768) (lf 1204357) (lf 1204357)) (node (lf 1414162721943142426) (lf 136347495497786) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15772475619) (lf 104463537258516) (lf 15772475619) (lf 15772475619)) (lf 3342667)) (node (node (lf 14027071633) (lf 112155958018092) (lf 14027071633) (lf 14027071633)) (node (lf 56630151028807) (lf 1117019159478976576) (lf 56630151028807) (lf 56630151028807)) (node (lf 132507192090831) (lf 12751192100) (lf 132507192090831) (lf 132507192090831)) (lf 3539315)) (node (node (lf 1319053) (lf 131948912115764) (lf 1319053) (lf 1319053)) (node (lf 14027448523) (lf 8486484175180238897236) (lf 14027448523) (lf 14027448523)) (lf 16577781943) (lf 1116992772475125814)) (node (node (lf 90068884478223274941366282) (lf 981884780365217846) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15101239449) (lf 8855491123045232099428) (lf 15101239449) (lf 15101239449)) (lf 3277089) (lf 918817891967926296))) (node (node (node (lf 1220741) (lf 9371954879332323426328) (lf 1220741) (lf 1220741)) (node (lf 139650796011694) (lf 1117015860944044090) (lf 139650796011694) (lf 139650796011694)) (node (lf 13208400242012121219110) (lf 765694403246637078) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3359063)) (node (node (lf 29138736029715) (lf 126450683002924) (lf 29138736029715) (lf 29138736029715)) (node (lf 58829174317131) (lf 1053958868151468104) (lf 58829174317131) (lf 58829174317131)) (node (lf 9372026984762097385646) (lf 999913472794427430) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 3539325)) (node (node (lf 12819112095) (lf 1080980466318344244) (lf 12819112095) (lf 12819112095)) (node (lf 62128917192781) (lf 9150639019429028773972) (lf 62128917192781) (lf 62128917192781)) (lf 140204310257855) (lf 139646432919563)) (node (node (lf 3288719399) (lf 8634031089679745056822) (lf 3288719399) (lf 3288719399)) (node (lf 120410684874907) (lf 909820591069544490) (lf 120410684874907) (lf 120410684874907)) (lf 3457325) (lf 1026904284635496472))) (node (node (node (lf 1400971) (lf 136347495333932) (lf 1400971) (lf 1400971)) (node (lf 15235326147) (lf 126450682888256) (lf 15235326147) (lf 15235326147)) (node (lf 136355549855972) (lf 855768595756793882) (lf 136355549855972) (lf 136355549855972)) (lf 3440993)) (node (node (lf 47830836387863) (lf 1117019159478976556) (lf 47830836387863) (lf 47830836387863)) (node (lf 8634004080183119200394) (lf 1080987063388209224) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 974899) (lf 122058542137406) (lf 974899) (lf 974899)) (lf 4832198663)) (node (node (lf 10625756967207516225552) (lf 1117012562409111604) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 8855446076609906966672) (lf 1117018059967332438) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 3482023) (lf 1080976070084001868)) (node (node (lf 62125695672337) (lf 9371927874227233570870) (lf 62125695672337) (lf 62125695672337)) (node (lf 140202833862875) (lf 720652909414711308) (lf 140202833862875) (lf 140202833862875)) (lf 3522871) (lf 83567716024344))) (node (node (node (lf 1433759) (lf 116553870213164) (lf 1433759) (lf 1433759)) (node (lf 97926681079912863791333380) (lf 1008926169741606976) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1071985919098699946) (lf 8781650062872800903194) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 3457387)) (node (node (lf 1253527) (lf 4832362548) (lf 1253527) (lf 1253527)) (node (lf 114362968260804) (lf 1117004865827684428) (lf 114362968260804) (lf 114362968260804)) (node (lf 2023543) (lf 8781541999571487998020) (lf 2023543) (lf 2023543)) (lf 116557561364532)) (node (node (lf 55528894275619) (lf 1117021358502264884) (lf 55528894275619) (lf 55528894275619)) (node (lf 1531287650685304900) (lf 9150666044325327929434) (lf 1531287650685304900) (lf 1531287650685304900)) (lf 3195157) (lf 1144034160575987723)) (node (node (lf 1387172460461703188) (lf 9150666024534118629430) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 193520556703776) (lf 114358605185036) (lf 193520556703776) (lf 193520556703776)) (lf 3547567) (lf 918817891968155672)))) (node (node (node (node (lf 1597579) (lf 1008889885857857560) (lf 1597579) (lf 1597579)) (node (lf 35738356244511) (lf 1008922871206674490) (lf 35738356244511) (lf 35738356244511)) (node (lf 8634112179769926238370) (lf 130851816718356) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3178833)) (node (node (lf 1812127763) (lf 1080976068271767596) (lf 1812127763) (lf 1812127763)) (node (lf 98531217785703672605851654) (lf 1144050653250650176) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 140203907735727) (lf 15972810788) (lf 140203907735727) (lf 140203907735727)) (lf 3424633)) (node (node (lf 2214846491) (lf 1026932871938015284) (lf 2214846491) (lf 2214846491)) (node (lf 13893198023) (lf 8412724220483030745172) (lf 13893198023) (lf 13893198023)) (lf 206716307161204) (lf 112155286781963)) (node (node (lf 128654538793098) (lf 1053942375476887606) (lf 128654538793098) (lf 128654538793098)) (node (lf 15034122392) (lf 9372026978707803340900) (lf 15034122392) (lf 15034122392)) (lf 3211559) (lf 1008889885857513496))) (node (node (node (lf 188423) (lf 9371972893730832941080) (lf 188423) (lf 188423)) (node (lf 35738356162593) (lf 1117019159478976570) (lf 35738356162593) (lf 35738356162593)) (node (lf 16040911047) (lf 107762206408726) (lf 16040911047) (lf 16040911047)) (lf 3539287)) (node (node (lf 46732801122309) (lf 1008926169741606956) (lf 46732801122309) (lf 46732801122309)) (node (lf 99739700883462732043010058) (lf 125351037157448) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 202317723713616) (lf 114360618450986) (lf 202317723713616) (lf 202317723713616)) (lf 3441023)) (node (node (lf 14966579355) (lf 123151745466420) (lf 14966579355) (lf 14966579355)) (node (lf 101553901283135817486237712) (lf 9372062998708729348180) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 140204243140798) (lf 5771886603)) (node (node (lf 4228243499) (lf 1008906378532274230) (lf 4228243499) (lf 4228243499)) (node (lf 120410617757850) (lf 675616912335618060) (lf 120410617757850) (lf 120410617757850)) (lf 3244337) (lf 1116976278525083672))) (node (node (node (lf 9887797105876965343236) (lf 954863182198259756) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 14161633475) (lf 139646433034304) (lf 14161633475) (lf 14161633475)) (node (lf 1630363545429098570) (lf 7674611231267590848538) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3391845)) (node (node (lf 84023517438318590189256710) (lf 100059853537332) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1679437) (lf 1080989262411497544) (lf 1679437) (lf 1679437)) (node (lf 13651122103079349665842) (lf 114362363281476) (lf 13651122103079349665842) (lf 13651122103079349665842)) (lf 116557561364524)) (node (node (lf 15100813465) (lf 1053965465221333044) (lf 15100813465) (lf 15100813465)) (node (lf 5839167571) (lf 1117024657037197398) (lf 5839167571) (lf 5839167571)) (lf 3195149) (lf 1026937269984591883)) (node (node (lf 11216124835161333678096) (lf 9371954895824997842998) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 140202699612367) (lf 9395552268) (lf 140202699612367) (lf 140202699612367)) (lf 3473723) (lf 1026904284635545624))) (node (node (node (lf 1187857) (lf 112155286896684) (lf 1187857) (lf 1187857)) (node (lf 125908377247941) (lf 1117012562409111616) (lf 125908377247941) (lf 125908377247941)) (node (lf 62129856929839) (lf 10737811488) (lf 62129856929839) (lf 62129856929839)) (lf 3342703)) (node (node (lf 1269787) (lf 126450682822708) (lf 1269787) (lf 1269787)) (node (lf 114362968211596) (lf 8486529206778466173004) (lf 114362968211596) (lf 114362968211596)) (lf 8121147447) (lf 125351036878859)) (node (node (lf 10773132750418740527108) (lf 1144050653250650164) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 14295916741) (lf 9150612004428334268512) (lf 14295916741) (lf 14295916741)) (lf 3227927) (lf 1035951066443415559)) (node (node (lf 34638307581975) (lf 112155286831162) (lf 34638307581975) (lf 34638307581975)) (node (lf 123709957996704) (lf 8191210129628363997196) (lf 123709957996704) (lf 123709957996704)) (lf 3342661) (lf 1080947480969412632)))) (node (node (node (node (lf 873787397950750852) (lf 8265123213309972791320) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 69823350956087) (lf 136347495612474) (lf 69823350956087) (lf 69823350956087)) (node (lf 13134604253569890156580) (lf 7010456384819777716246) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3293521)) (node (node (lf 12013707411) (lf 1008922871206674476) (lf 12013707411) (lf 12013707411)) (node (lf 126457663250626) (lf 1026932871938015304) (lf 126457663250626) (lf 126457663250626)) (node (lf 140203773485263) (lf 13153894438) (lf 140203773485263) (lf 140203773485263)) (lf 3187075)) (node (node (lf 2080595991) (lf 1117004865827602484) (lf 2080595991) (lf 2080595991)) (node (lf 16040714439) (lf 8855464092651374805076) (lf 16040714439) (lf 16040714439)) (lf 2089087) (lf 123154631229498)) (node (node (lf 24741897609229) (lf 1053942375476953142) (lf 24741897609229) (lf 24741897609229)) (node (lf 52232909840411) (lf 9372063008604333998182) (lf 52232909840411) (lf 52232909840411)) (lf 3162411) (lf 1116976278525018136))) (node (node (node (lf 1253521) (lf 9150666008041444212760) (lf 1253521) (lf 1253521)) (node (lf 175926222913568) (lf 1144046255204073530) (lf 175926222913568) (lf 175926222913568)) (node (lf 1892581) (lf 130851950936086) (lf 1892581) (lf 1892581)) (lf 3473755)) (node (node (lf 14295408787) (lf 1117012562409111596) (lf 14295408787) (lf 14295408787)) (node (lf 120410416455883) (lf 139646433149000) (lf 120410416455883) (lf 120410416455883)) (node (lf 16175194321) (lf 13153894448) (lf 16175194321) (lf 16175194321)) (lf 83565836697611)) (node (node (lf 1318945) (lf 131948912230452) (lf 1318945) (lf 1318945)) (node (lf 132505178595533) (lf 1117012562409111638) (lf 132505178595533) (lf 132505178595533)) (lf 3195139) (lf 131948912050187)) (node (node (lf 7449600047) (lf 1080963973643943990) (lf 7449600047) (lf 7449600047)) (node (lf 69825498701915) (lf 7010438364923710062604) (lf 69825498701915) (lf 69825498701915)) (lf 3391797) (lf 819738700836945944))) (node (node (node (lf 918813498284261508) (lf 4295442476) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 46734143692867) (lf 1026937269984591936) (lf 46734143692867) (lf 46734143692867)) (node (lf 131407411962059) (lf 999883785980215322) (lf 131407411962059) (lf 131407411962059)) (lf 3539301)) (node (node (lf 100065759912082) (lf 1116992771199516724) (lf 100065759912082) (lf 100065759912082)) (node (lf 44535388872717) (lf 1144040757645852744) (lf 44535388872717) (lf 44535388872717)) (node (lf 1859795) (lf 114362497499206) (lf 1859795) (lf 1859795)) (lf 136347495268359)) (node (node (lf 2617548835) (lf 1035953265466703924) (lf 2617548835) (lf 2617548835)) (node (lf 14698586323) (lf 9150593986731289870426) (lf 14698586323) (lf 14698586323)) (lf 3326221) (lf 123151745466379)) (node (node (lf 3557187619) (lf 9371972910223507357750) (lf 3557187619) (lf 3557187619)) (node (lf 1144037465621479582) (lf 93467883945996) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 3326271) (lf 1143997876692008984))) (node (node (node (lf 3288604689) (lf 123151745351724) (lf 3288604689) (lf 3288604689)) (node (lf 1026937276964839618) (lf 1117015860944044096) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 69826438324327) (lf 108862389141536) (lf 69826438324327) (lf 69826438324327)) (lf 3457393)) (node (node (lf 14698143899) (lf 112155286896692) (lf 14698143899) (lf 14698143899)) (node (lf 6376005711) (lf 9150639015030982262860) (lf 6376005711) (lf 6376005711)) (lf 7986798679) (lf 128652189450292)) (node (node (lf 10847144907794593103878) (lf 100061329965110) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 47834326425623) (lf 9150639026026098540640) (lf 47834326425623) (lf 47834326425623)) (lf 3162395) (lf 1144037459110920203)) (node (node (lf 104465887019158) (lf 125351036977210) (lf 104465887019158) (lf 104465887019158)) (node (lf 7181492323) (lf 8191246158425383026700) (lf 7181492323) (lf 7181492323)) (lf 3375433) (lf 918817892639277080))))))
set_option maxRecDepth 524288 in
private def p23557 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16c62f785b08ca3194c32846358ca618d2315c6530c55185632986148c0f194c303466f8d0219ba333c6810ccd184e34086128c0b1a04302465b8d02196a2a2c6b30a8919a635986688cc31acc33045e18bc219da310c5e10c4117de2f085f68c93192433a45958c921652323c6730c8d163e339858e8a7f1a8429f45f38d4217ca28ec6af0a391a3e356851c8d1b1aac28e44d78d1e135a345c68d09ad1a1634584d68a8b1a1426b400b8a8a002a2a1c543001515062a0800a8a7f14fc005453d8a7a002a701c0391c0536a604b80371b51384e08b8e129bb713b46ed4d4f809e353a692c08d1a490b3602882cc80bf012c02f42cf80a20b3a169c05105a5064e0278192832b013c0ca4197809e065a0ccc04f033134ee1288d3a9c2f00c46984e158a023452709c045012603ea708c413003d383e2e185af8d0216ba706c12d01c1378e04783508bbb0fcc09883e28b4b123429c45838b4a160a2ccc2270b321a442ee460f8bc2183a2bfc69f0afd05960d7807b02ca06746f14e0b862a0bca6efc04300f6068401280548b3b002c6ef859c9c13024407380d49a47077468a4d13809e344a2b3c0311a4505fe01c817e80c3159c0304e079b720162702c4b5066d0aee12382ba9c0706d40b2460b8d42182a168c05105a136be0308daf01ad0b5602882d49c03140c68a4dff885234526fec617066d166e2cd80608ad715ac0304dfb8a42089a15dc455057537e6109814a9a530fa469445618ac201826cbcd9702fd1a1e353868709ad378e02a8de30b39075e11b81d69bef0fa419d4da3801601846d1853e8b4f19242d34df5813637c26f9c07306a137c609d80dc8beb1a442fa4db99b7201822b1c56300c1369610380611b4a03ea694c061067634a42b0418d840e06326f7c35b077a0e926f6c047031937ae10c82389bd31ad42e9c6a70ba5169633985a49bcf18842f0855e9bcb169c6f1c6490ab9378634b85e68a9315243104ddf8c92151228ac5150d4b147434a86a70d49372e2768dca8c771a9c31d46978d321a5a2b4c56900c1377631a86530d75189635386249bb707740f74d77847217466bb85d09bb30d042604dd783ba07b627681ec9bab13ec1e085269ba7139c27885149ba3145c4de4dcb83ba372a2d0c18f00c2368c2d0459f8d3e167a6d6c04700c236b40b24dcf8d2216626e6c5b303ad372e0f686b10415372635985d09b8f023c1fa815c81e300bc07845578d42155a6c8cd9103a9345626b851d1a2a1a126e2cd7d0a4d362e2738d8a9b8710746cfc4d71b3e19526e0cd3f083936fe35085a09b5b36b42cc4dbd822e36ee03080571b73158434f85549b6f01ec0d081d48a9301842a4856a8acb159403045fd8d2217f200ac075002a03726dac0970b7536ce02a81d30b6b155c35085b49b63014418780748b7716ec03045778d2215da6d7c5771b5b1a442b245bb8ace351406a45478a8e16ea2b9c69f0ae536ae33985829b53047c06a45818d4216026d3c31907c917e634f85f89b4b16046d1c6a10ac536762c4814c8b3736742b445798af219cc2cd4da18b1615be350856e9b3f1acc3424d95809e365269cc0511a7136760be8d9b8a8e16726ccc3fd08ae35ee6bd86688cd71a9c3354d978b3a01842a385689b2b07040cb4103809a040a0b2c16502f9040e05181029b27074c6c8c0610b661a7c2b0467f8972153e2a7867e8aa713c42a985249b1f35f42924d8d86460bba118c04d020508be118806f045d35ae03882328b9f124c29a45518aa2173a358cd6b0ba11a4e6bc83ea8aa71ac42a986930a25362e6be8d5a9b13016c17b4d8780b6097417b4d8589e6144a6adc4f10a4d346e6ad85d08b7f1a9c2df454d8d2e15342f382388d531aa468d4d8389d60d5c1b84d8189fe0a441c24d7f827a08cc03983e29afb1ac46bdc5530d471a8c28e4d798a9619326bbc5530bc535d627e85269ae7051c11d4d718bc6171e35985c68c4f189c2a68d6f8d5214722e0c5c1047615342f34d6d8d6235ae35985bc9ad307bc69ec51d1a7a17026b3c23b1acb17942a5c54b0d4a14726b1c0d103f51a2634484d69ac31a643134d5f8a0a14d26aec6230c731acc31c4d5b8d661a4a6acc54d0b9607ea6abc3850c4618be359862e9aab1a642e04d538032006c20b4d518a0603441c34d4f8382064a0a2c1d1028a08fa6a6c27705dd352e16382ee86a7148c25b86b10d6619e21a4c34900d20d4a6a4c4fd043e07e26a3c4eb06ae0dba690c2511a41176e34f85da81e3022c07880409a8b19cc2bc4d4380da007a6a0c4e9084234fe28e86591a7b1a643544d3b862e0a6269cc31905a934de19080749a6b02841b44d3385f60ce2698c08b1a5f03d402046418d3e1902696c31306a134ae2fc8d298d3e185a693c5050a16113a690c051062e0b321efc051049634821edc3df00e20f6a692c31106a1348e04680409a430b9c18782cc9a3f0c4414c4d1d8a3a08e435286a70bc9346e273851c9a330acc68bc3a30a3a18e468ac6b30d45344e0e181969a230acc22d4d0f89ce145420e86950caf1a9c32b4d0d8346342e28e85af0d021aaa684c2b3074d341e35986b08a2f139c27a85169a0b139c27b85169a070d841b1801e9a03073425e4cff83c2084c1044cfd877a33ee1ad83a299f307340d1451389ce144a57ac32d06622bd267bc2910545) (q (ReplayFast.packedGroup 6 0x152094c129037e37ea6f2c1ad1bc9096612c84e49eef09f42124f759d020fda31fcd110cde18fa7b9ce6305e53dc633485bc9edf03dc1054f6d8a1614ca75fc2691d7e0dcc26884d5083e39940f74ebf8c5218b432d85c51d7d3dae1348f6987fa106a7b3c26708353ace1348eb29ecb13441b6841e9ec70b1c17a4f6187f6106c17086150cb93d7e346861305c93d761df83a28d331a643324f5b88e60ffc22b4f598686016c1794f2f89da3cba7abcc99194611546544f558c2219f27a9c3fd083a3ad675a865e9ea3014402582f29e9f14041ff8d148b9f142c2e74f4d842214d27a5c1a117bd3d2619684b69e8f0fec2748d149e8b091c6d14f43897e0d427a0c32f0d253cfe6bc83ec98932f1c0cf8c489e7b341c2924f3b84d6106a79cc68b1e6f18ac1b74f3588e21492799cef30d293cc620e8e658cb6170a324c1db03dd121e18384870c9215a26e6ce651b990ac66aa8dd6855b0ab41588da29e5f34f46eb4f2d80a2012c1a082f29e57014402683cf07693ca615984569e4f0acc1d14f1f80a2013478f4d638a06358a792c3fd03120acc22e4f2383de3c862e2862c9e3f0d7c1db43a587760e9278ec43309c93c6e3468f198a9e12da78bc189041e116478ac66f0bad3c4e33f868c9e231a34787c65b08353c3633784589e1735ec22c4f098d1a153c25d4f0780a2013c7264f0587fa1072781c5d30b9135666ac86b69e0307746b44eff8426359a77ec6590d6d3bee2a7868c9d1f3a3c6b746278c4e0dba77cc48d09813bde019805e9deb132c26883849de713b42a54ef183121a8c6e4820882d305a40b584e49ddf00e40af853c9ddb13e42924eeb825e01d2774c13100e93b9e18f829c9dcb0ff420f4ee389ce1a946824ee1839a347276fc54f0d353b761cf82b69bcb067402a8de51bd93b6e6d5855b00ad3b6602781c100e902a605482309b5f00dc6d7418f835a05840cd818e9d8b04cc05180e2862f0c5c7624ed7826a07041164ed59aaa179a769cd070a453b461fd841c9d9f198432a4dc387f6370a766c6510d753b2e23a85249d9313b43514ec7843214742ec820c869f02241a74ec584a20a7a761c4eb0d193b0631383749d7f07c4269841e850f13b4346427f84fe004c1434ebd839a0cc475dc68d0a9e12f275cc08900bd3ade0ed8eb58b8a07b2759c6250cae106c268836e9d630d5c312836e9d5f0d7c1bd4ead84320832755c043008e39fa754c6a30cd2116a753c1db043e07ea752c68d0cde1172751c27708493a862ea8d551bb53a7e2788e9d89ce145274dc47508b53a6620484669d2f0b1c1d84e958c4a0f04749c64d07d53a4602280491cce0d6431e8e8f9ac20dc2746c0c306f51036206840b003d3a2e19183ea9d130d7c1d84e8789b60ec2742c497092a01d4740834707ed3a0e24b80749d0305640a980749cff07340d24e7d8b5e175a391c25d05dd1be63918e7d09da1be273ec045008e1a8c6e4820f03ba1be273dc4ed0d4607746e4820e9cf313d428a4e7783ba083a73ac4e90d4539ce02480471cd139c62738e6f89de1452736c6970a2539ae189834700e939a61fe845c9ccf0d641d34e6580920c1c2b040878096021c03a46858cce1a12731c2d105aa092c17b4e61804600dc03c80550ce615cc2aa4e5f881e119a71dc0551c7605322cdc045007206ec090859a825b04b40ae4e5d825e057272dc13901b9384620a8e109cb30e741ee4e578a1a14ca12ac25504a613926d2c047036e36922bcc1f70122380c2bc80d49cab12542994e5386b20e8a728c2ff0ac1393e24f85329b3b15cc6ce4e4d891a11aa725c3fb083d3926039834a9c8f04f41164e45827a34da2d1c161031e168c0bc4e4384860a52720c48f00e938fe06e801b053138f60a680571c77155c2c54e39849e0a12718c3211c6134de0e28d369c6f0c7414e4e35881211b2075c5710ab1026e04d80eb01b938ce124831d053138c62988e1a9c5f07741044e2d86223882715c2df00ad38a60f685bf0bca08e2713c311069538960f0820b1c4737243514e2184920a6270fc01d050538762b08d9c9bfb15846fe4e1b838a12ba6fbcdf70459386669e81ec9c1304e40704e078a8a16f26fbc1c50a6536f612182969b6701cc1164d979a7e107a359ce030af236a2357c6350d151ab62a884d68d570224176805e83f307e42a585c8849f093c12684e48b47164c2d146a78ca20faa350c1af0d2301ec01281a10d211a7e047834a8d3318543474205813603720ffc1ff09ba0812348c0431b65059602181648d13010c70346818072365a33bc0791b790636023818c8ceb0bfc6fb41d78362075a15dc049057519ce08c8e08883f13a420f40fb808a03ea0bec03902f901660218058831f011c0c740fd808a03f214bc03b052d015602180548573012415c429580760a5206bc03701ad035601b80d4856f012415b40578086015a332c32f05c107c627681f083df13b40f741f389da07ca1bac4eb06e90dce275837286e313ac1b8451989ce14621b7c4eb06dd10862748420883713a420d441d89d2107232cc6990d11194e34c86648c671a6431946038d32180a2e5c6990b95184634c86588c131a9c30845ab8d4e16aa2a0c6910a81164e34885928ae31a442b845618d3e158229ec69f0a7917be34f86088bdb17bc2f645d98bde17622e2c5ef0b89) (ReplayFast.packedGroup 6 0x8446af50ada15a33f26c6c2ab1b1939b6736867d096d1c8e15587229e2707347894f09839a3c2287ec1471e7d3a5674a8d46a1f70eec10890029aa30d6c1de8d50a1f3099431350f789f22ae287ac473216d41ee05a907aa1e7198433c41cb8396071c03050f1816a35a2877c06907c514a62a586b50a5143b618c82cea1d709946a350e986460eec1f550e788e214ca872c3bb0a6d438e0a3823ea1c303dc08950df84ca422a86ec011003a0a02806c05d2019436e1ab8626a1b303740ff4e939bde0ef474950d786320c6c83b50d587fe11cc22c50d386320f8a868d0d112a20ef44a150d187820efc49a50cf83b635a2866c2b32181432e17a808906a143260e68238a18f01cc1ee4da1817636840a64d098d4618e468450c584ee430e12582cea1830ef47498cfc9b6b00dc6da46a78d1e0f0435350bf9afa148a1a9c3c109f60d4a7c2cf850a4939ce1e18e72a17b11d478d50bb80a60692812d0250b5942e623884b8a16f073425c50b5865e3aea859cf931eaa3402858c63d0c663542769c6a309f211e41e08ed2a15f0e14856c6330c7938a60e681731c5142ae2678eb4a1530efc6e24f9f92de139c7cf4d6989da35a2833c4e920cd429e10f8dd4a14b0dec060839aa147143c208c41109c92d1e1e183bf168d428602e827905ed426e6aa861103e2426c20f509f852242760688c38a1370974056837a9e633cc40f9509980fe3e8275bc4ed1d6d425e10f8d1ca12b3554836509386b6226a2a6c54d0a253dae1ad8b0a9e6f09a47b58f370cb92cfe1ab8b3ea12313ac2a5508f82e635021b8c0b506e142361358626a1170d6431350898c223b42843c3c10a45421633690838ca610b2840c1db0a021512687c5130d2a16fc0f684d31a1d41fe73281f2a05f0d5c81786488c4f13ac313507d89d61a3c3158f7aa0f73c8c7bd507986820fda83bc5050a6541d6798906ca0e705cc0ed8f52a0e313b40b99058a0df05cc836c1db03d9096612b8258a0d703dc1d9506982e607ca833c3fd1e213ade75b851ca0cb05cc1358d40a0c70c346c85061861e0b3a82fc50d0a6d41761358d46a0b7087c6e2505987fa370282bc4fb0786371282ac33119053e7e7cf8970a0a701c411a505184f23a32827c4e709d2258a826c0190036065403982d4a06b01bc0389034a097070409a82329d2718ec74950498036004c0625047803208c2822c6690cf1410e27e821f0a49410619184b6a07f143429d503d8d6238ba780c4ed1e01346e10c8dd31a3638ba81dc62b0cb940e6285843aa06f11c47f45035832a007416a50339ada1492818c4d506e140be7908370a05b0974212502b87f63f4a814c3fb1e21409e33d84b6965b13e423c8522964b2cb423c8b24a04b35540f94f5d88ea11fc5934e6786b23d726aec3591cce35741b75023810637f2810cd650479407e037815c9cef39dc3588dd6a03b11cc595501b852210b280cc6590cda117280bc219146540561348d46a0270a6421d501189ce13ac4984eed88f23bb2807c12b00e9403613d82f6a017174c67f50098432372a803c4f30a29401669e81f2a007141429b50019bd21492752c4e907fa3a927ffc1c3095900160d880049c7701e471d4da5824236920b2c03902c93f0603f8fc09f9f01e47e74fad89f23eb27b0c2671ec115e609285789a6f012c69b4fb781263eda7d9c0251f6538ae03e8e2a9ffb008c02a4675810219d20ebc07f03ad0aee18182ba9fb70bec7ed4fd7826e3f5a7bcc0a31ef13fee10f8d748ce700dc3394007826e001a7fcc2d1059e0d7c125837a9fef01140238e769feb0c840e180749fe70cbc1f54eab9a163aaa7f8c173034d3fbe27a8e9c9fdb342c0d24feb8c221072739c4fb0a451bf673986fc9fd308440c64fe789c6080a7f2c31b0386118c25543e1864204f429883e09fc713fc27a84fb173d001e05580069a6f021469b4fe181de169a7efc15f037605f27eec35f07653f6e12282d9056d0a7e21b829e9fb302ac1d782309caf08cc72b822c9faf0c641d683e08953104c1628466894f129c03984a89fab00c40204fd383b634526f2c42b1bc93f461ac836e9f9f008c71e4fcd8b2e05f27e5c54d0a3135e66bc83ee9f93046403f8dae9f8f0da42724595847e0fbc32885ea82f316540bc4fc5824e0e0406b4fc39bc214627e0c1a100a93efe09380d49f7b073411f4fbb86d60a027dcc02300f2015a7dbc023017503ae011807901d53ed626f837a9f67068402c45498a920ce27d8c15f02f93ebe0c48cfe9f5b11e42164fab82e607cc7d4ce6508413e9e2c7814c8cef011433b4c41823231027d2c4d5099e0e127d1c2c708cd3e860af86809f3f13c428a4f9d848e0ada7cdc3b71f3304341794f9789ce3e5635285189e673ccc28c4f9382e61082075c05701d602ea7c8c6570c613e3e1fd841a9f1b0d5c6c040cd89f63712064c0cd0192368a714c1db1c513e2e75a8ed09f1313e41a9c47906a53e1e29386a70d753e1611c8f838bda1af27c0ceb31d253dfe27f86af1b013df61f5862f0c953dee05a8d828d0306bc3404d719ae208ea7bcc1331bf703bc06e4de5837a05fa2d3c02d010a01022c2c5f50c190a7e18f829e896301a4033853109610eae12582cc831b143429a4007875608c2002c207033a001407d8003000e3792002c5851b56169c2ad818d000a))) (q (ReplayFast.packedGroup 6 0x33442158ccaa09f0aac2334ffd88c60b3a7efc5d31fa707741054fd188e210b27e0c35707093ece073823a9e47328476fc381194d39e627084d9040515160ee85448b3b057c2ce8fde9ba3008c7e049a581ce269269bc13d1a6d278603d8fb2939301e47fe49bd89da413a4d7c4ed1fa5032601b80c8855b012415644878092121a2ddc0370b75269608c91bc933f13ac7604709937a1c248f348599ef60774791470993c20e344d788591ba20fdc1e789c9133e1c241ea83d300ea27a486f89a493d3016c15e49e1932e26f41e789c906b60eec42c838d133e26bc7e8863113c121664cf89bd1dbe478433e863310b2265c1dd83cf13920d6c4f0cd8113c1265e2828533038a400a42cce79134a0d044f48edf0e120cf41ea899720060844191912510b1478676f85051cf226941a089e906460fc48f04edf9cf226941a0832313d627a44de85170d36153c4cb8d0110b139e676f84bf1cf1479601780409dbf39e44de91e505ae0c8c1a680671dbe12aa78cd0eb1e3218a276fc9e908e23b7c22289ea9dbf12dc76f85169cf339e41f8907693c311144f051e98bc212228f3cfef13d5479619183d3062a14cc83b8f6d133e26f427789eb13c20a44289869b0c0a0a9a8f1c50b094a14d28f0c53308e212da7e8cdd10c4a18ec1fb83bb079e27247e883a304ba099415582ef1349476e1ea83f69ba337444f591db07e614dc4cb8211027e0e344d784eb1acd37468ed83f30a6e08444cb813f0476179c34b8dd0a3bf07348a38f929cf327ac2738e79137908f60e6823ca3bb139c8034e83892a3a0a8edc4ef0a0a3a744f551d9879e0fda8ebc06700d212b28eac06f00e212b27c2c2191f09474e025805105e917060ee82190b813f8e042805e800b01ec00244f189e23f8a3ddc2190f752cfe59f862686c70d7c1b18230a3a3019c80f51cf806a03128dbd1b7152d47360978112a06708648198dd6a397124426041a38312068a7b8cf7108b147260cd82389e9704fc8704cb1833638ba644ccb11e963222823d0470325471e6648cd90a42336a2efc0510bbd214610f821910a1471610c820aa2f304048bc51c3831208228e0c13301b9323e65e8be70342323a715c0271c55036e09980a301b546fe09a82308bbf092c00f4485890a17842ef51bd8122035a8ddd1a1109d46e612b82cca32b080c72d82008b8317040f651738a4e35d48ca515f80ca457a808c4ed20213f8e7f19172a33f467c46a4ea789fa3a9a8dbca41042627ca8dac21904752cfe7b58b3ea3673dac59f8b12a36303fc1d951af831246028d6c50f23334674272518ba31646624bcc21912f146ae51783c1143d46a60ee8ef0a34f080c8d2c0a709c9468e033806504654686476818912dd467e5d18189148146760f2919c8d5700cc355519d83ce007a8cdc313069546665008225133137a610c85271bd208328cbc35b07863602800c219200208324bfc219043e25fa8cac4f913c9464e3d583c30f51464610c8208a267084c3ef481fa266207c1e18816a31f209c8c6c3bd1039262e4fc82251315462e10f82191309462607f83b6a30f14248c140a1813e0284272516389e2458a8c2c06900e20572055c0ab09c9460e0f38200a303375c10c903ca2ff07740ed8980a2fb0864776517b865a3aea8bcc36707653cc61b282ce9cc705cc7984d3986463c2215ec2f31cc60af469c517783b605cc7d4cfa903d945d625a8548a2e713e45a9423580ce019411a5171919e05cc4b5516f84920a6a8b6c3fd08ad45ae0ab915ca2b709ac8ad4e0187fa380280dc473203545a66f38338a2cf234c0b98972a04f195c813512fa25e06a28b2c1cd1f09458e27d84fd138145867c18524a2bf01a41f24d7d843e35f4776515d87760fda703c4e91c0d456e1348aa4a2b33a14299509386b2424a6e0c4e902e637027b5c3591ed541662399058867b0d0c19e80749c3313a470c50aba15610728abc3bb0a713fae138837a9dcb134c7f54eb59d6a3b928aac4e902e644e46b750e78776439a8a9c3bb1e7d44e63088d5503e607b405684d322720dea703c17303b6381a8a8c5ab0bc9453e6cf8ed0a29b0bec6d1514b9bce0cd2898d13119f145262f78554a0b313a42a586a320b219ec33484b90336409279ec083096a06cc6c84f2189d23e521b9cf2106e51a2e28181db0d1519e679e86788c8f018432383c89d7f02d475f51478cbe195c2f6867b047243fc25c4e078a06381c8365145a28635ba84ac1732129450e0ed85030cb14506303865c9af30cbc6bc5031816a35bc6b48d61206144fe1088ee0a27b152c89dc5e51f7944e612e841ea26f1ad489ac4e90a9544ce1df83c1102940961fe8458834f05cc81281a6a2633c14897c5b10cbd44b627691209ea705cc7a9512b89da05cc894cd6f1aaa1844893c1ed09a610722cac1470b2944960e68d012247441c11c5121839a3b8488fc54b042219ec88ed0b91abd3e061988f80a2370cc475990269e1b1a341fe8f0ca233357c1909002a22f0f5c15f83b4a22b004400c80c4a2270c641ee51118636096416a510f803a0da270cc1731c31443631786a2a1630ef41f64def86b60ef48588deea21713a482c5109a0761082791c0b51e450b8619682e0a1a7434c1db51078a9e17a2882c471077641da880c1cd2201440e2858534a2033c2468e90ff88e2) (q (ReplayFast.packedGroup 6 0x25bc4868997255a25b437f8323065a0fdc48d8f750d3b435c34dc10f05e50a9e49e82a706460fdc27a813f255a25b4289869d0bda23e47de884c854f0a9c46e850d0a6611c449e84f50d350a9e153847109ee1a6e9568e6d12d90a9e7b6893d12ce361434d8605121a0a4415347cd862a1f3295ac4e907f634fc7b352b3871a3e7a958d03b08354abe10c9020a55b11344b792ab9fde24f2954c22903194a9e1fd842ca54b0f3c83b4e65883a39940f852a399762fc40ce8cc497372e6c5ce847f17412e6e23a847917354a865cf8ba508e62e8a94fc5970aae377a94ec3ff08fe10ba685cd0b035148c628682012462080a922c4e909d62aaa8fcc3fb165a47e47d6502788ea409c7b44f5588da119c0e184ae8cf319e425b4c2f88f23d52613c379185d168602385a08d3f0fd434f4bb9806a49125dbcc27176e2ee20f8c1dd03e141fe83f8ed0a173153c85c50fb89d6408487d8f3ea537084429d412d804e09b40968056a25313b4894512782e6195c2df9126a5330fe42658f3508d14a5e77584df240540c62769030a52b08646ea436386c6044a949c11902994a46298813d038a08ca26bc3fb09fe135a7d4c1dd1f514a3e28583d3094614ca617c03520920a12613c053176e309c0d08c2ea51b014c0ce8c8884ab095414c4c8b83420674645528b8a1614da6fbcdf70a6d295e109822514ad4a2618782cc9dbb0c1476e4f4580923d12943c18921a94a1622c8f15041126364bf898ca317462c4f95241a48224da1e8c3d123614a0e00e81930332070c2545281858e393276dc02700f23b6c07e527f81e62992897d12f083949f61ed813d0b9d49ee19784b69c83123429a4d6da0da35b4821449189223902891c27906f5441e89184b8847b073411e910709713ba602883191dd1444e09b9112a4f304dc1184f5587f63d52707ce0f03d949de23984b6a4eb0fe4751527388e247b2938c57101753bae163846c9777007c6818fea8f9b071477547bb8f762eec10f82250f99473609a91cca4df0ba475c801320c139460408e50a4db0b0472f42eb85d63bda935c4371dcd39560d68e54a4d30b9c1a64dbd85fa0a846de526788121092932c249053d498e18983f107b94986298915ea4bf07dc0be525d8a6613642334d29823a34a292dc0130081390e1508e42a4b305a40ca41398272038a92bc2fb048a0ae2908c1c5053e0c7c00b8074a04712d481151a5814a4692694c2ff1a5146de25a81d4a267046c0d88560a02f10dc18b4f1d84a2347a72ac19b03a930a6077856684af0c6412b4a3585ce48424ffcea11fa5260e21a8f1c90eb01d47418e5506261302435d0171511217e4ef8a8b042628d242ec85d132608944ff485d843e08644c1485190a2214c42f822510e92146428885d042621aa5ddc7bb22661fb23ddc7bb0f9527f68c591b69323264411289fc976f2edc0cf819b17752ede5db819d185148064018917816a245a87bc3d31ca937e616c9200866f379c19b4da984960a1214ac00905291eee3dd87bc94db086410f898094cb02348f24979843e25e250dc9b51436084c5324a219442270c1098a6c8aff13ec87b40fb812e15642aa855b0aee15fc2c78da91bf203ea92ac011003a0a12794c3ff1e5146be0b991ae874b0d6c1d252538bda37aa928c1e104263bc21f7c32f07dd493e0e68758a3a709dc8e9524d877a1a4a603c19f033a301a6ccc4e91b31492e0c487589e8b0c0c7a2524989da3472923c4ed1dc149161bc82849f6b09dc7da8ea28823142c2085243809e014471a5161843245848da5241927e0cc4481523f89a607b26cfcd9f083548f60b98f8a82ff06bc0bf523b8f6e05cc41a518f843e356240fc81f231e20ba91cc1dd041f06241075237881e11a291ac40f093211a2919c2131a3944c60c49130a46308ac06e425784ae0ea416a522f87520f72916c201040604e48d380dca45713a469f4f4d88e23d32687c1731a1d387e0088e1ea453126483b414f87d2053a348c23703621a426d0c091023236822c2c245057216141374fe3805a3f8a6abcd4706ae355a913c22503c20822793c35b1e4d12b619084aca44b13ac27687a6a4470d04177448b8916397a2b5c11b010215aa910c4a709560c8429b521f838606526bbc31105391d6667f82131aed1bbe3c086e102e61c1236bc6ef0dae05cc3ac44ad838a12b22dcc58f0b7148762c080fc81af025c06b521b82d2064a90cc3190755485e0b48d4e983f046c60f521583761582909c06500e20d32908c30f2185470600791c0a41f078410540e1827603825e2c047008a2f12906c5810b15470600d828283d3007400d81e9049d364e02381ad0336364a2fbc02500ad04b62fb855e818b022c09640a381464702017c02f0189482e045815ca413038406f8065240f003c0205205896e3f6c8b6435d8aee15041ae91bca4070b1c1db50ab879e0eca687cd0f099642aa900c2fb066d47fe0c0846a9dfb3bf429351fd86320b328fdc32d04ce3d5625b8f5508351a16342842ca3f3199c35c51f785960ec2841d0830d6d3c360b88dd6869f0ba41a74d7589d23c326acc4fd1ab235d2702c0831c0947d61818247052947ce049811701f947c60cb819302d6119a8f7c08d07e2466a8f6c40908d13f7e7ef85e4a3d7123423451e78c4a1802872c21121c9478610a8238a1bf) (ReplayFast.packedGroup 6 0x4adc8ff8e2e9bcf084c770499d9bce3c12430ca090d1a196c4718861088a05cc4ce4e1583c208242ea92bb0cb126767688a0a8a2f145c4ce4d058b5e196c67c841d03020fe4234499d95663a7427a8aa68a2f49144ce851725c22b8c70a910a8e471c8c8b6451795b2152c34a8517156d2b767cb8ad895a749148dc499d933a2b1e7cb8ac6933b0d649228ad323722674286851d0bb23b8c9708add081e483c24c84690556060468b83bb0a7608446828208a5c349147ca50079fde2ae2771d1b906b2401c6828f4709fe2af270ac91102e62222682c1dd122126761ac8e150a96147434a85d9133a3b8c6828a549dc733fc0c08ee3246a2b724cec99d241e12641558d1707763db270ac35907f64b840f08e14a5c347744d051b99f2a283a569cac125c22b4c90782ab06b246e468b52e1a3ba2b626f3cde70cbd393e0e091f11c9e485a969ce4d25a647aa96fc445155941062858f6d251e14dc23881c520823dd28dcc3bb25a1443e00c910e9c9f136c8dc83a91c9d441678991051a2d4b762279039881e126481c4e6582e602d473252db893e41da237c40f093211ba8adcab322b62b628fbc36723ee007a22fc3cf09be13641d8845f25ad4b6670884e4a5af0f3c29952d5a16e44d433d426d84da3ef2969c41323f949ce0c09272a5a312647b652cf839a08e4136c5e90a9e42da0bbc26f04da3b446c180b102ed46968d280dca0370ffc80d52cd848609b2915d22b1da10a9e13483fb054d4b2e2558532a59313b46b751c98426472467f4eb99d72044a963c4730f654b1623890b6a5870fec4d74f0f87f63c3a960c3fb0522106c7678faca57f3e8c26f8e96a57b13a481452bb8a062af295bcad51de2220287fc46708da070c90d4139838204e2868d0ff0471403e0708e0920053ff6026900e928b434495b89449feb3fd45f7808317c13fd603d807d1985379e2d881a299eb0c04186830719e92f560cd8bd49b6b09240348298988f01146da43a987520c648dc405985f60b6c19a8de700b1310661a823718650d9e1b38365003d30964f78a95042628f21f2c53507c9308618084b50675307e0328067079e395c29c4c1b9836045c08f8c209837310460d4c199832047c08c8125188d306660c81170242309260ccc1f18312bde18d8ffc95d7013c7fa4aa195422bac1348af6a57301940388350a56f25741e18936a1d3352c8748e96a56705cc79740bd817a044a958c413059611ba957c3b309be11a2811c3012045301e6038bb4a5430a6466f4b9b97364a82956c4e90a394aae6a391e70545192e32583ea9ecf0fec7b3529d858e397a8f1c22923c549a61ad83bd1efd497e27f8f46a4b311c47d14db7865e12f22dac9e10b6a36da508c9791421495e155920f8932397a872c54b07db19342f281471ae643941f64fdf9fbe08ea6b2cd652369469e0978df6a2e713b469e5143830248da889c213241d43c60ee90f098f7303c63d80e7186944360dd81b71931217e0af929f2025217642e885ea1d708647e9413989ba138c92c40a5814a04e2851c35b07860e12843d1630a0627ca4b6c07100e601b48ce822c8f9b045c4b6408f811e1f32810c4f92539404e0dd925e9fcf13ec84345f780f217da702c3011c09001609080049f3b0c0c7ce4e4385b2495a298c2fd1c8512b607991e481db14c425640c581da03121a7c30f069d13c628f84f0978b010c5e241038266040a79cc4eb1e713e7e27690209ab7356c8b94f8783ce469a79ec3011e793e0e2758d3c9e33141c8094eb389da450a736c1e52145378669d8e2d05e525c627384ed129d25be1d6911292db01e40a640d7823e035a4b3c30f24d1258609a8ed892af136c7f3438787f60e1a49ed1b51bc2374a486c1c908fa12e23d9c93d014e1eca47cc3c11f0d21362748eba814f2434053844b12c213a44ab88f90a9619ec226896d06623404426494b842623aa496d0d70955246e2a583310c9a3c6c87383ea91bb11e478d47b39fde25ba1c3d2b11a8d059e07b83b6814f24f448692ab12de059c1dd80a71cda246c4b883cf12960d6c78c89670896258427483fb07261ecc1c38f7f11ba07641014387921a259c27f835b255625bc0b383bb01a20e1c1c686311d6624b278cd2ab088a25ba48dd2ab12de111448692ab12de059c1dd92ad123625b2736c90d255625bc0b383bb255a25b4282850712e2246e4b3829123f2112c4b048eb83c2358a063c4fb043237ac7c18526814f4aac4b7816702761bfc05280a7018d1bfe1c980dc818f4aac4b7838d125a24f406384cb09de13fc2728967080e24344b08269054f4ac480a40c7a55625bc1c6892d127a0d5c27580c702ce0eec886838682cf059c1538f9e8df7086482b42a7871a24b415390910cf50a9e956896d054e059c4b884b708f211144b3469d88f219e2302c15707ed0a9e153892d02ce4aca153c84d255a25b419183f711f207340b38971027e13ac95788ea82cf4ab44b686fb0dfe0a9c4b78393071a400c4cb9077121a1ecc496821108e224f427583571cda181478c891b067a045411588dd11f223ac28180d103c207ec2e485cd0b96174c34386350bce33fc0b38389028a08e40d6828d039a1682302ce6d054e25bc49e838d125a24341fb92b7251e1a744b3891b21d60994314860519ed4ade153896f132e1bfc7ba4e6d854e)))) (q (q (ReplayFast.packedGroup 6 0x3c42053c0a7089a2a6a0b3c2ab02cd2a8e0c4901895372a6c56c8911120b24145074a9f9e5e283a54dc0a709ce152c34a8d850886401a54cc1892049294672085331c9e4b4a525c499081e483c2858f049493097495e4a45a44214d2501d0371e2526760c48e689337283c52a8213134124b6272911106ee0bba480c539025e395a47fc1dd1ea523ae47588ff05b60b645f448ff99aa0b7c5f648eb97de339416e8cd6910f06b464c487fa37e08c443ec3d50a6d21ee5618ae490c30ef47a04365a11235ba053c0a710c20e441b245eb82e63ea21b2c5eb220a21ec2f5886106ca1fdc56784e90a0a43921b2c8610bd621ec43e888703ba14141b284e91e5e43940b9878c86cb21fc0b98f8b06c9238e0c4847321aa411485b488790f617ac27489070f46051c89e8842910b41dc4cb892d1d1121f627485050f9e4394503487b90f621822f5c8610fea2934484887b1596051c2768a09156e454c0a380a7200608446b98fdf0bd603dc3288fdd21622b0243dc38d014d21e610981471ae223aa398c2c7241d1b465078a5515ca26846f388888d6337dc8e685368b4b09ac3f745939dc222220f5c3cf21563cc41da40a7814e11340f5451786ae13fc1fd8f3887df1ac483741eb949207aa131c48d058e4a047d191f109b208f60e08e40841712342d2853309b6136428683b31dae47aa0f8ce8725ad062e2868537045645620bbc48d079e4b5c22f85a509b614348f58ed72155029e0538aab041607ac28b92451562291443c81cd02ee2abc4808173133905de43c82c7241e2a9c556890107f607740b98177083a0d5432b8f9b0cf6041e1918d00814f442c43e820b03d6145c922823d220a491428b81eb10fa082c083823d073a029c55a887b039a43ec0a1887b039a0b5c351851d0d1a37242d885c50cb63c4c2388d5f0422240c0b98fd31f2606a40f880931db505de1fd84ff229d029e083887d248a07ac1058517047a0d5c747862700560974131817708e2357c108847120ee0eec28e85b10a9619340c581cd22020c8c6a582f700a606940d4818902e6029a0c5c87f07d612d468e417784ba4914347862b0d1a196c35186690a9619ec16b839d1e363c4c19186d10d9e352c44284451aea4814441818b0c1a164c2fa81770a8108f65268881039a440428e868f064616c43158ab71102351c12e8d4b05ee2b5402981890349041e10581eb10fa145c11e810710fa145c282820b079e14dc10881eb110e243c0ee81731ea6372c57080f706eb0b1c1da41078a2e07ac43e820b047a14141e7853704220e4c9528471248a0dd408392cf10f50dd63f0886d06ea23bc1fd8e6486eb21b44778a4f03ba48a452883fd03124a12083c3cf132e4a941ab84711e560f3c2a58f1b0c4e19ec191825d2082041c8ec423d8a0a0f3c29b821107264a9423889971e562b5c5268ab70fea220411e90b7027e19f48ec85cb067a23ac115899a86cb1114566420ba48a238c1058ab1154635bc6b0905d1575082e28b924504160eec1e7854b0c9a0d9454c8ff315510d9692288e31ade35841b28a4320ba291a1b2c87d11c6145c10583cf077649146b78d610a9619ec326836515362a7479f88ff042208dc88e4365a0ba3fcc55a420b91c621f40f58517248a41dc23883650a9619ec1058a9924f62aa2105d2450a2e07ac43e88e306ca1a8c6e48d6f1ac218442a5867b0c9a400c108820b14861cc4525826b1b6e3fcc1f7862706ea1a6403f811d09aa3d941828d930411082e28b81eb10fa238c9229003042223fc54d86a31b92400c108826b0c4e0d5426a906b041523fe7708d6f1ac2417443b4365872623fc55386a31b920d940ee890086cb400c1088a03041603dc85583b506ca435c167922924be2ab247fd00304221a8c6e48a030c4e09ac47f8a9a94070d5426a8f6f215523fe6b78d6106ae417474787ef016a23fa471c87d0a2e49145558ad7153e152c32688e307760f3c7f98aca91c72a7c56b854b0cf641dc23888e324f62b2a471c393156e1fd483e890890fb07ac28b924515ba238c9708ae51566295443e8ad10a9635bc28e864d1ac216c450183bb157a0fac6a3832304ba0bdc6a5805315c622240c48e7e94071a8c6e48ac514062682569c4711e25280e28685330a6e11c410889111c5e3f4c0c080f7252e0ed45018ae2958b1a8c6e481e1222633fc07b818107664a5c55e83551c022b8a43ec3cf15661d2c43e8a551342084c4448ad315c62b141ab8abc95a70f3c163845f1d2e0ed477584db1dae14da562c3fd03123852561ce9d09ea2aea15fc4712535041e6a584ab057e445c08382f094070aac6cc48e3a48a238c7ca8ab291c72b749228f95248a2a946b78d6120ba2af243ec50d0a6e08a4115833d10f907ae5048ad3140649146b786111ac2238c2228a0514160d5c6c18ed109fe07ac7a3451790c2113428b486190c2292656e8f21122224169598888832b065490f81c10a6921f6302839890c3283c7908a088a2f145c4308a03155624040ee887902e63e2c96f48618a2e49144308ee315822b14524890510fa05cc789868d20e211c46828ac29dc73b8c885cad7110e44ac4874f059a7610ea771c3591dc63c14882c86d225623ba782d12106b2210c0ee844511063d1c27f887a9dc729344408909220a3c4c0ee86a3055611c46e48d5f0422) (q (ReplayFast.packedGroup 6 0x378417a4ae586620d4a3f9c7f317023b8c5724e979d2e3e8c7759203156a04dc57550518a1a2642466d0671a8240a43d98173119935661af8d589b8713a46e14d0385822b024f4c34713d127ee0cd8208895311c4953449190fa143484042c584560cfa138cd03003e4b6413884a9058a3b9c4fd40d9845603620f2c01903ca465211ec4db09be08f20a9c15302b2124280ec0310509124608782f300a21242536ca6d08cd3d961af82c720a2480c74b81011c223e8c29590fe88df11d47658f6508de1ad2774d0e700813196774901c987b30f46328c1c987b047c0918c3ca1cf02346c4507d858e03fc1da449d869e11b4820846703220c5424e84ae847b08f48f549ed87f6360a391c4710e451c2638489ec9ccb11c472f4aa990fa143483e8533031a0f4c55444998a1a12644c44d21873a34826e0c1812321200e1fd8e648ffb0fec6e047f59006203413287f4882b1ff420a434d811a0d32496caaf1259367e2748d9e813300dc04c4d29810234a2623c11f188d23e627d88f89db7045c76d50e58cd6116286ac5d31c5d413e0d9917480b301f402c436784fa09d48ce83669e933d241708471209d434e1ab85448a77119c1d4853a9ad701cc6b5440d89be10341bd50c7a30637c40ff50b182763f72570c3d515c20fda851cb2716120a445584de582be4a7c6f250918556424243bc88f052221da848c4711d3142268f68e99032601cc1d5508784562aa2840c3f1067a08a429b446b88d641f6250849f00e941ae7788f4d1e151abe28186af1aa12d4e5a989c109fe27925a9c5010a062d4a726c48d1c9a119c26c823c8d5b1ab44a5505d80ce0d42829c4eb08f23c4a822c4731e153c1e2468f07067e130211ecf8b047a3d1281bc99709552ca6031804096172c2c59482911565262e4c5915a9b2f13a46cb5023878642fa435c86b17313d162468f451c812cc65988b90a03b0c6c29942cb8596007a566cacd049638d2805c21310d1401e80585c89f8f234483388ca9f17344c6ca8534948b08b45224f6f825e14da209c46908d6104c1664f6d809245327aec3d923613d1672385328fdf20043f74f05849e3f1a77dc2cd2432401a1b3c37709c90b2e1b382ca9d9f0f7496542018a1a08a41004e898cc21a8a536c3211ea9294623c90b688df0c8c391443b8a1612642078f6d22060f5421d822d1a7607042374991891a29424c6c98d14da264256ccad903f936a62758f129a8742442f24aa789d235f24fbcefb21e926262078aa6903f3c4c42d4491892213023f8c0311b520bca2d2ce89103d10563f885a50fe901ae20a806a844b2624112821f13ed26264bd821913112cc65198189119501ae708806b009e3dba4fec22f13f92cbe0399052883b0fec2168ecf083917768c285dc964b2cbc7828a1894432cc47ae8b2493f7138c7a249d788264a0c7c5498d94622a0410989d688c3019c03484ae80d7129c708846100d6350a4bfca21131a08944bf89fa96632cd480e8b3085970b2c12d4a1b89d209a4814498ba04640dc590497d9436262c10c821f12f941062368f8108cd40de132826915f5408e133826915d91fce57a87f293fb27f45cd8cd0a0373e5c4fe484d839a2132803c49f0a713fae23c8d8e9f37458c6e24c65824e31927cad2b11c6247da6a1c4131ede350c2574f8b858a11b252dc47314b5356686983b295a3099c134888c954b012c028806300da3562416c01b05091fce5728aa5065e2b423f7c7f70fde0cbc3f948019f1620b419688009f2734ec7738e989f170cac1988806886f34ec21b8e989f03070c0c94f6f88d211ac0288e10806b00d41424439990e2f5c0cf8c9884ab10e412a4f6588ea19e20bfc15f253e05fa7a2c4e104b53cfe71b8ee720ed3cc60c48f0a9e23112c0534f058312229a771c32b16013b56134910920293ac688d90e71f013a3e13484d189d61a34313865b09a2106a743c291255539a628692d68e47195c33587231ed139961ad8d8281a7087406981fa9ca30f3c7b64da7875a04dc6d34e4f815a3ed2206c0c3017e1032448c3311121385644d829111453806238821122ad33567958cd48a8b13b42a24c218106308256dc4f5210d0d8627d90a2829f02040a741fd814e2b6a052c1fd01490d761b08fea813302641ae4de789d235ba2cec0390b39368601d8f449b3306cc81140fb824203ea26bc4e909ad364e03f91329b0b04747284d8389da42020a7c11d029d35ce27f901a857f0eec15f47fd84d2099c3fe4d71862a0d326acc35105e134160e68dea841f469c29b41e183c2083a66ac3cf15fb4a3c7b684a51ee9296e23a8b8c89ef13cc27b4a1594b6084c50a49bb87763dd20adc15b00e913de27a84f713752b860aa839890ff21fc07f83cf1bed2b661328afc95ab01bc8634acda3da38d424f82cc955b08a424b818c880f09d4203827d1559036606c81fe868b09f4206433f868a0cfc03a4acb9aa6028243ec50d045621f2562c47103192b0e00e8192958347c42354ab580ca43ba557c35f09c92ab668191ac95573ac435a4aa9845201d21f1c3e3026e0eda52bcfcf0351284609e8074927f3fbc49f49f59bae3b546f549a381ce36821b9c35906e6376a4c3c0d10786356224ec49b093a01d24bcc979130e25e452b89f492f32844109897913452a9e7828e5e82d305a40cc4a9b89d2) (ReplayFast.packedGroup 6 0x155434485ef1b2606b415c8c9d193211447ff84ab027214b421f8983049e1892467c419014d230e1418bb905ae3ee460548918a0a41dc7238534910b0b1c7d18a6d1eaa0ed418a8f988563068c15885ac82bb0b0c0ae43e59db22bac1f2487f87fe411243dc2c11c163a6242ccf970fed20b67cb8a9313d6084c51d47f78fee28da40fc2ab0d311fde4b587f7171645c479747f788921fdc5cf88cf12d613b45478b9d1dc2152c10882130cf62794962818c8fef25ac40f87f71bad207e5478219103e38bc6e48ec8903f207c0cd88ce903f2a3c10c92488fef45cc4b547c989e2363a185c3ad23f9072e0118093008a00ec18581b300c2158c6d5855701fa015c1ce82d70599060e2ad8305009201e44e48061029605b40c181cb1a191d261898a108e8f03cc391c379239d1c3e2748fe88d0323dc3d8814712a918961bb8284890b0e741ed4129837e0c340948521090915fe27a81b886e30dc443d4553a07a376a1b8c1b91e222b9c2a98371159e375435a844b226a2b5a1b8c3711419154e5068f1115ce086452941ef8b7e18940f7437183720dc41c68ab086e3243c1c988590fed06e60dc890283df07bc26a83708a9b06247b88dda83731a0455c81b923ba2af20dcc1b908962ada0dcc681157210640538abf0afe2814523854d03722aea2a6c21909da3faa0dcc7470e921a0455c8419014e2afc2bf8a05148e06e42268abc8373086449e8d1b1a1e154c6c5854d00fe04740dc847920c51a062228abd087e029c55f8dd30d2a3bcc481462989d213b44844573a51e21f48f180748a27003459444398a26374c21c449d95d2295410c8a0e887313cc56f442181223efa067c42b06161a02035c1af1f61017602e89ef04c6237c42d806b13aa26140ee82c700ba27bc24589e5089227741fd89f309f217e489a8f471b2e19341aa825d21d101ae163805d13de122c4f2922313822d4c42d825d019e237c4d9898506ae11244ee857307f6151432a405d8e461f2402e825d13ba13a4163920f2052279202ec7c913ba0b1c387885b0bf2261446f81dd00ba483c7b289e516a627044d983571b8501762598421058e27547b1805b00ba352c38789f3087218a48c4806b081e1272210c7c913ba0b1c42d85f91a960c8c06789c11366268413484210cba195c303867b19ee12dc73289e48e471c8c4cc47c99332237c2768ecd08e2207a314c35f136627041e08fe70c521aec12e86511d16352a269c4d31b824a62391c98511be13b44f9918b0e460eec7cd472391be13b42a586a30d6a37248758e2f01ee06041d9916309be1494765847108d227aa386c35721f11a0e02982e28c2b494c34145f982e6237a2cbc3410e4613022b9c1731c95115e25b8d8d08ad15262a5868f0cf618547a4443988e211d423c89eb253a27920e3c4ed2009036e0b981dd1d69033e06d838f038e1f241f382f72142216c46f825d04ee033c7d589dc838f159c1a089ef06860c8c06d8a6500820dec007899909b60fd4089887f10b6462c89240db81b60e3c3e440db81ca169a067c0e5019e016c02040cf91be2754056885b019e044c4c283f505ee097413b85eb13b9033e4cc80e501b6042406780e700820c9462040cf93aa270407282d70e1a1c2c61180cf134201046f08077068631fc63b8c83051a07340e38548864b019c032822c8597020c6fe82d71fc50a562b985f907020c2414a8fc4858704bc098900285774614230901f095d09c612c90608457003c416422984b20b320f2d1851bc505960338e48823f0a7414d806924b5030e00781e71c7102fe0d7910a803f007c222839a803f230c15d839b0a1a079405381f5089a384479f8e97072e309c1158229018602fc102801f1cf2096c86b807500ee169c532827105860e741658195110a05944b7889108722edc6448e031892165c08f809724390b0e0fa91bf07ba30f46a78bc502ca224421c8c890072380c0da8dcf0aca0c9c192832915e505960fa8ca51986335c5f78cb7004e0592138c01f04e20b0c76742bb918614340f280a703ea0e6c1cb844d1c223cfc74b822b04520dec2d3920b1d1a00c42b3811300d2028c6a78e7904063e1c8ce80a91776177c7ca839d0956446c3f7889108722edc9518c891c06301c2cb80e70c1631fc15d8c80a23707d46528cc3182a32545f78cb70052059288bc0a302253a5e28690c72005230e1cd8e11072e0e6c746806523463a5a44bce371dce14ca448c89106560cb446148919122225a888c315095d442e94f8fb0a21348ec3cf510599420c246535103982a30441508c129d1b01047ea8e8c919b13a4466510189da46a287dc3bb210140de81b907686cf143421183669bbb38dc18b829b04a60ec2596cddd165943be18b8d7722de0bba873c25d24cd43661ff8f0a9d9b10247d143eb87d63b345964345868a1032858c36306f50cfe19f82f684f709cc13d919c972711e45c94fe989d613b44944d539b9211c47f48e2e81bb46946a980dca10313c42934e97a30e4362035ce972406040403544a984d212a2811c1732261384628484df09c648b26acc0a321623562165ceaf018602fc70882ca9e6f13ec8114ed389d23b4a79ac6b51e692aae1ab8f368c532aac7f344a9852213fc6a38d570c520eec33384a90a653bae1e091f89dc70d5c27f8f389dab05cc76a4de19a76))) (q (ReplayFast.packedGroup 6 0xa64651801300920bec16c8d31008231cc0778081185a00dc9498e1d23b6162c2c8860b0c42390c19c845108ee12cc8ea8ca884ab095407a8399088a047a12acc731a76095414fcc2d04b303bc00d4255993e329465182d905f6012404083e700b2302c0018001006e04647e78bd700964a4c70e858b0b2206ac305862100ea390c19c831f08ee32a2128c0ef1c7d072e65481b3193503b618e896f026e328c07683dc829f146c21180a080b3000425640038006329402c8c7301ca0fd4096c39b07ea11340f24003800601640878c728007000c64f80e500023f52042c07d066e015a001cbd700fa039400082df00060a846508041190e004c64d81a113c20a7c2ae8ca90a8e06cc8db400397ae000c0098c8705be009c03e80e5193627842ac855f0bea18847028ca9053e328417e92cd066a0dac1f3839680070394001405981ca000402c8c2d01ce4794605406185be04b202cc0e50037000490385a7190e2f5c64d86911cb63272001c041000323dc0308ca7011631cc0468ca507d20bfc00d807700020cd430c855700ae00946434001811a329416f8c9f00020234652806905ae0b6c1d58ca280030e741f0808517ae02346528061194e0bfc001801b00ee0fa408e8001193a0294616814f193e072c1e486450aee269402c8c0a83970184653806907023884650414f85be452c715400180c2329c0468ca5010a2f5c000814f046e326a000c061194e04740468ca507d2010c17f801b00ee16242c886410c420f2c33a83350a3e148425982db1952475c6518463221a00042b0803b194103b61ce8fda80c3018464f808b18e6006c0468ca5010a326c5eb82df1c5636242af86211c0a32a49488c9d046e290a030c003011631cc076801b011a329403b808519362f5c0218e33194200ec17e80591816008c03080550aaa09542b08c9d03664a4465440ed8236046464e80a51859027e65180491b25018600184dd09c6019c0ce921b1931016604f8746800701641288ca1010a2f5c0308c9f011a329416f8c9b0036000c6548e050c32155c29640038076023465282fd05be03b464e800324c103b60458c731936010c6c985550a59000e013808d194a0b7c12182fd0076006c1ce80ed189a0eb46518fdb0c1a17d400188cf04dd03b6013808d194a0b7c0458c73193619dc0d89291193901860458c73193602145eb8043011a32941288ca105fa00ec02c807700d200c407682d705b6328c125921906160a041ce8c4d06f2045c60591f3039636ac65480610b3e221a076cc9b010a2f5c0468ca504a2328400d8c8713c2157c3108e0501da32a2001c08b18e6023465282fd003601dc55a915f07ce0e7419a86190b02182c2ab82591f3a3ee40018ca318160eb40798df5189a306c07e425980ee015a12ac2370e66364a128c05900d2095471b405980b202346528ca707d20f8202ccca700b232840428bd707c20964021803b011a329417f801b00ee01a408e82511b0a158c30b8dbf066a0b5c16d82df1946327c1678c9a84a309640468ca505fe006c64d81ad1932094430d86190bfa182c2ab89031946091c16d91f51dba0adc1c08c4d073a040c6164903811a3294296859f85ae0b7c57b824b193d094600d808d194a01dc19a833b05ae0b6c2598251194509666548259193510d61ce83aa84b3010c01d808d194a006c0d984b51a520f82128caf71fca10d412c405991ee329c4818059194609442af86210b3e326a128cca7120601646518251193606cc0d68ca919322bdc16b852c80b3023465282ff00b218642ab808d194a02145eb8e2b1b6a327a02cc01b011a329403b833505b2327c64d81b300b1240e00088f7810a2f5a2cfc01b011a329461090171951000600083e1811631ca02cd26519510006021808d194a329c17f801b07c236140008c9b1a76328c02c81a1190d0f8600d808d194a01dc0348617066a0b7c2cf401b87c249ac1f080691952006c2cfce21193d12c66ce89a48037006c653808d194a0c0403b80850116326c5eb8c73096a0b7c29683e922d1006e0468ca506020f8403b806900ca38cc69d8c9f19460a6402482d90036004c69880851bf631cc64d8bd7185a14b40d98037023236e21f0c08d194a01dc6508085011600ec17e82a119362f5c6398c9f008623dc2ab80ed195206cc16ac56304af045c08c8139989a3de461640ed993600ec0468ca505fa022c639808517ae010c47b85551b2632742af86210bde167c03b890304ae329c09c8ca3048e3e7415c839d08a20f8407683e7096634ca09ccc9b011631cc0428bd70086364c64e824b0272326416a8c86886703bc6164257993602145eb808d194a022c63988f70aaa167c481855f0c420bf403b83e9023a0ce425984328273118c09c8257130612c216ac0250b3e010c0468ca500d206b40c786771b0a11446268ca7075a0b52481c08d194a01a416b82db19460b3e1258af7059e3264228818f190d23de018852d05ae0b6c651824b11ee0a041bc8c0a8a5b27846434433811a329417e803b0a5a10cc65148f79ba2321a219c031010a2f5c021808b18e6326c64384330aaa377a219c24b011a01dc6c98561193a06b464c8af708c63f9409c8435086610fc4968e388a5b00c40428bd70086022c6398c9b011a329417e803b00ee01a403382db048e321c01289e10342) (q (ReplayFast.packedGroup 6 0x327c04980610b1615d402c8c0b00760124001800104ae158c0d58015185a024406a80b900961d2464e821b029502e600080850626006c04982f50695005609d80ef0029021600d8ca300be32841818247193e024c0308619010a0a5c01d8049194a020416c8df905aa12cc2138059181600ac00d8ca3035611f46548321095612bc22880a708321612049cc9f0036328c02f8ca106060164605800307ce0fc4652808105b20cd430c861d0aae163c7dc8bd70b4e03bc9498c2c810b006c651805f1942091c18185fb0bfa186c03083e707e2329404082d9066901862f9860b00b2302c015801b194600040428ca506260d2c16b8061056d02162f9860b05b23f6c030c26f073a106405383da80bf000402c805f1c660c7414c825300c238dc2228084811f0f8c1ed4085863a0a6412980591c660dec1ca405f863a0fc41a884431c6d006e69d801b17ae00b46398009011e017a00dc0bb00b2302c0168c73021a313408b8093008a03b400d8fe305d2329416b8085193e01440018001175a02e40d58075027a32740df910d195203ee2318d1281730a8417e82430076020401585610aca368c2b685f10bfa02e41378dbd02de0d92076cfe305d2329401680ed18e5006e7f182e9194a00b4639808100060c6400d40ed8102000c00dcca7023a0fa40a680bb0b1203b40018085193e16342fe8ca7005a31cc29882cf052a006c61640ed810a327c15080ba805b03b45eb8001005a34ba076c00907ea03d409640bb9a763282042c08517ae002469d830f0245021600082ea80c30dec08a40319c5a3282004c059181600c40488c2d001200040778fd48063002412e8ca500fa01646058003000200c470b8fd518e603bc616806119420bf405d8ca30496021408c80231f9e268c16b8fba810b01440428ca500fa0f9c1f48ca7063225bc62680ed06560cbc1b840ed806e016460580230006000402b867701f606ac5088c9c81770bf401b807d0046010c16d824700ae03ac2ac85550ae215dc2a085ef017226940ef82b906fe0e0c2028f3880c3002470b8c7300023f540778c2d0232329402c8c0b000638cc6538d3b07d2328c16d8fce8013021465280591816008c0298003175a327c71585590aaa15c42bb85ef00120a84650806124d634ec05d80b91952328c178836b06da390c08a8453100203d40778c73185a19cc8a289a48013329464f8e2b0aaa17bc2ac857100060b7c02c8c0b0046014c004836b06da018405c81391942045469d83970372328c17880f51fb62a741de811301da329a09cce2b0ab217d42fe855505be010c01d82430a6236f4137853d09fe05bc0ef8dc280c301646058091012604e2004ce2b0ab215c403e802300c2002405d40858966329403e80591816008c0298085194234ec65182db05f6015c2aa855f0bde188419c81831c2e38cc63983e9194d060e1f38d3b194632940018c9f05e23f6c1ce8183194e0fa41de8c7301ea1ffa0c1ce37063a49f41ee40858966329402c8c0b00460bf40c18c9f05be0a840424183994a016460580030002385c7ea8c7301de30b404881190306328c16d8fcf01d60f9c1b5844d0729060e02c8c0b00023f540778c2d0122385c63980310046000c125844911860a142ac836b24e1048e173805f0d3e31ca07ec05918160c8c0018c2d0232035c07e82d71f723f3c2aa83e70bde3a4c7ce8ca11a4a110c6bb40fd985a035c08c80591816000c0918c9f05ba3f3c1f380fc824730b47168ca123de3b7a07ec0011c4e466c79140d7823201646058091006e01e40118049000600045d689a5096215d42bb8d4507ce155c2b7858d1f7202ec05c82d705ba0dac64f80310502466c1208ca70306150a047c2d705560b9c17481d3193e2f5c2ac855b0aae010c03c85710aee163c06b8c4d1e3a023a06bc07900b2302c18583230006024c3e68edb1f6e0dac86080d7185a03bc1cb408f811e04dc1d69262811f328401d80591816000c0008ca7220a04740478563237a06ac61681331b61017e650830f000203f48f7834b194e048c5eb802d00bd0c2e00183e707e2053408e8ca681fb328409f8c4d061e016400091ef0696329c07e8bd7005a3ae20e9c05918160b5c1748fb917ad048e1f3812307ea31ca091c043061200ec02c8c0b0006000408e80791c3a05340d5858d1b6215dc0998c2d070246f207ec0591816008c021830900760f9c001809302460fd463980790f9a38ec70e858b0356160407e8e13073a06149448ac31931023e1c082cf014630b2027c001009e391465380591816000c047831518e6258403f811d189a0e7c0a6920d23e5058661680911f89027e00180010d2208dc5eb815105d6027c2c44131994a326c04180010062010408a8ca105fa0f9c0dc82cf194e0c7c1858131084e10fc13f828505ae090419a8d2b052d04c61f382fd190e326c09884b3000238c464e816103862bac1ea84ae82c3326c0418c8705fa00ec64c81610336074c19a82d704fe3e5c225888883a7011c0d886190c3e185c6df85470ac237b410b81d28263020c000833b0c3e18742a3858f1caa04c45758c988617326c1858ca4863f326c6528321061732a425a84c106e10b3e1c08432822b04541248031050a095621f916e8263000c09d8131185a4a4c639411584aa04540388c9f07ce329400180011a76) (ReplayFast.packedGroup 6 0xc03780ff242641f425540ff800600248ec813b01fe0412001c12b0012476409d8f2b079e3a1409984d908be000a099c12b079e3cac742800923b2058c29b84db0762113c046813282ef216c805887282c704ac795800923b204ec0e28131811a01d2095c16302620f3c96b84db076241dc00491d9027604ac227839902ee41e47fc4163879e41dc73481310a724b5c26d90ab1dae0ec400491d9027604ac8f681cb073104c61e792d709b60ec426c800923b2307c09884490267259c2124131879e14e496b84db215604d40048e57035639a41c78ed71d8a0ec418b84d920ee47641f3839d014e074c2348f970fee06c451a82ab0646262c09881d7176e078c099803700f2322c0b18cc683c731e46458bd283af22647b088ca83a74b5c26d810d215506c683c844e82770f3c187831503e1000e00184ab25ad04ae004927f23b104161e7817720f207aa004cf2b079e04ac0ac810521560ed426d800318ca0022095cf2b02561434004812b1cd20f3c09d41838f3e213c05a88a682770c6c08483b4825704ac09d92d6825704ac0978182825704ac79583cf0a72125424b8e8082c7049c18483810eca191a095c163079e400c0954163825e058c0c1c1c50459058e1e790770257113c1e78163076a0ec409584db1bed058e0ab83cf02c614e496b84db21563b5c8f681b10306072e8628eae836301cc4804183879e058c83b839882c73cac18d8e81000604ee26d8109215502ee9638972810b02ec42d405fa15a354202cd1372529013e7c090888063013c3d780590061013e09d844b0f6d00c602780310f721e8c02f87b5010a1eb419883530f510216027838d0109054687984b6810b1e8c3dc87a702a21e940b187af04d6017c3da832d185e02120b1c44b0f723a7c3db4151a44a1ee43d484fb02a214543db41518f46058c0a887ae82c71e8c21e87b102c61ea402f87b50f721eac8c98b2d232d058e3d187a900be37740b184091109058e3d882910f72017c3da8479094e338a0b0d01520763d9a02cc13b00b21eda0a8ce8f0f4d02163d8813b088a1eda02cc7a300620214274850500b2246c3d640598f5201641c687a6829711543d9413b8a22013a09cc505073104ce5fd8bfd08562f6a098ccad19e210ac676412383b63b8a08ac7b308fe25da07ec3d5155a39aa076c4f909fe2d6206bc40b0849035643488d5043221ca05dc5f913b902e68088f0a80bb01744e6409f87021e4a049c3431b11021622687b480c32ab426082c50319017e22687b71e4211243d740598a0a12a2027c7a91fde1eda018c4450f6100b633f82868037227c52e8a17005a1d4c3aa80311632073400d8b1b09ce3a747e18e9f1f963c4c75d84f31f7a085418091e90ad5006e4938f2f02e6006a018c44d1636249c6878449162d00b6582802d1fde2c6a016c92720e2006e2258b16802b252c7818fae80133a04001c3cf25ae071429b4001800200b4639400180b2302c0018015023a0004652808107d205342c685770012328412c8160801300040048bd70062327c00d82d70066092412a8282803700040048bd7003600dc7f08c2c803700540008ca507d2020400d8ca3060a047402480031c3a0a7c64d8059181602440188c9f002a000465283e90102006c6518305023a0124001904f1952013c19c861b0aee3f149328ca0809f016460580910062327c00a8001194a0fa4040811d000607240a892650b1a32842bb8fc4806300040048bd7002a32941f480810036328c182811d0092000c16c85a700620a8465080ef185a326c01b904f24d632a2018c081066a3e9c30e40018062327c00a811d0036328c02c8c0b00060214027806117ae0b747dc805f0ab2155c1de8577000226946508c2d062204cc1284061821a0212027c0850036328c0188c9f00b2302c00a8305009e091416e8fb922920ada000c0010036328c00a8305023a012401d80610ac5021600d8ca30062327c122801500b2302c626839f23e6161c3078edd05ae0b747f18bd680bf0b747e7404f821a2f5a000cc9b00be006c6518001036206b40d98c9d193232a4027831507ce0d4202fc4bf039500c66148c2d002a00c400d8ca301ae1aac5eb4031870200c200acca70036328c02480591816000c5d6805f194200ec1818247002a0214652800901020a845eb8257193e169c0778c9b190e30b401480910126327469b8ca9036612d42dd8fc91b46140c148837f03c6058c77e84868127020400d8ca30092027c19881d71b2616ca042cca70036328c02f8ca1048e0c0c01d804900020c4c1f8834b06a20b5c2598257097e326c654807f0366158c2b4860b0a8e0ae42288f5703ae365464e4015994e0054042809300023f541c78130812702140048bd7194a020400a82570036328c02f8ca1060600ec0248093189a04dc05c83211952326c0d984b5059502e602580810036328c123830300760124001800107ba01d41ce81ab0ac6387430582b7065e0b2c64d409380023f540778ef705ae329400d8ca3060600ec0498059181630b404880011a6e32740ff8da512f2326429580a703862bac7c0921b1f6a0f6488740938036328c01d80491952366464d4085800200547ea80ef0036328c09f805906260fc41a582ed17ae438407e4015802a018603f8c9a802b0214189801b1946017c6508303048e))))) (q (q (q (ReplayFast.packedGroup 6 0xefc7d18738869f1b4c3718fa3077e1b6a183c043008e0c1a070c0450086011c0704303808a011c5e28c59069e0c0c1d0837f18ad038639e877f01c21b743bd8ead1cfa39fa1bfc047008a2eac1b6837f07050e86174830f255e104a1bfcbc5008a011c1bf4383808a011c39e877f1d8e0382181c047008a316c1b683830efe1de423f8302870701140238bc524de0dfc62b434f808a011c62c8471178a0db40228047021e310c1c183e918ae12fc1a74383808a010c023873d0efe038436e90011d5a13e42eb86f90b5e110473f877a86ff0fa40878c4286eb011402480470e7a1dfc07087791d5a3c5422d436d8a0a0ce41b6837520ee0dfc2318f8a86eb0db419c837506ff01140238c5486eb435c2828f8b08c6357c09e922f242d0db619c850506763e2c23190771abe001c90b433b821a010c0238bde86730ce40868049008a318219cc04300922fb219bc04317ee2fcc5df83810ebe1d9c1df875c866b1484182877f077a1dba188c3110e7d0c7e0248047063b1e0c752878486231e2c10c8726861713ac71143058e6e1d9c10c871a85db2f74602842b17fd0a7e81a904d0461069e1c9838d034e0bb437641a7808a012402381a70dce1ba437886c90dca0d5c14f870108921bdc1348d5d0de6000c38384fb1d5a37a480085d7211a0eec238866f0dd64afc37e429f89d63aaa0d3c0490086011c18580b51d220c1438e86cb0e361c543898003034e0d5c39784490e4e39fc87c85a90e2e19a414f8e9b0e490c2e02180470d861afc3608ff70bae16bc7f88e7f0d8a112436342ed808a011c36a87191cee05cc17641a78086011c05a81a7060a1c82183ce7f22a23ef2182cea11fed0c0e22286f885f71c0c39582f5808a011c73d42ed88961d5a173c0731a050676660819d17d507ae0f5891085bb458c56d8b5885b7019c6f942d98072485216ac4611ae10b4e13492c0837706ec09281f70b32404a167c50f1311017e6f7805f07421aba165c3d51ede476a162ce8309810ae61618dc6856f30ec0f28c22852f0b0c90542958b8a48fa140c26f088a09bc3ec82970502038414a87df056e0a543ef828101c2095c19883ea856f0f043e9429f881210f44424281853e0a043eb429f8062095c137829f02e63504134838d0fa10a7e12c826e852b0a7c14a4297889a1f6a14ac257052a1f446b78d6104de1f4c80a8296852b0a54070838d04dd0a7e2768030852b09bc14a829788961f5a14ac2950fb613a413785051236095a14ac44d04dd0a0e83880308503112c137c7dd1fde1f4a0e5c1cb1dd909663c98257071a1e4412c865d0c56405212cc2691f1e11143cd425784ae09641b8425784de095a138c44b03c509be3f0878d039a00c478887cf0ff61e343f089f502e607aa135c3bf0a51096622682578ff215fc74e41d78a961ad42f28d6f0b96087c84b823b03a2075a12ac62b0d150936126862481db13cc076425389ee2d4a128c93f12e5092624d926c848f136c29d42459df60b4a069c50301a508b610c84d283fb43643fb41eb83d6078a0f8ca55039a22220f5c44b09da07ac21f86a5087107ae224837109da295424e859283c72b742268a4d0c5207f41b88a0904323b8444041d783b6410c7fd8eb71a920c3408e8fa083970fec23c86b50d6e1ae432b86530a9e3e3c7d682a1096d06ae280847903c5058e48381cb03ae255449b81ab12b60e440f58162839706ac4ad839703e2112c0e541f18356256c37a813b0356256c0eb8505112e255449b8291006223640e9d00f2139072e48381d712aa24dc148895307f6072c4ac81d312ba11e496091f923f609744a2810b122907ae153801a83c7087c8b241d38396075c4ac87b312aa074c4a990591095075e0d5844512b5074e0d5844b12b5072e0d5844d12b506c667c9273216d06ae0d58e9c82170d7c7578f630216480a0d5c4f5126d058e22589528277112c00f402b82e60ff40ee81891bae39dc75a85c30b7a00ac2d7866f1b923fc40d1845908ba38bc03d82dd037e0c1c0908dba826706246ed854d1aa616f2098c63f1e4d04ae54c8f4d238504161fa81e481ff204c845882481c303845178f3311cd03862258a2b01c23c8451740e1888a281c51580e10e3e03fc1c8801e81ff28b400d82a7143903862228a2d01c2286c00d40e181fe038447340ff889628ac5038a2d11ce260407f82690722006a07fcf8f0cbe1714837886681c31f540828a1d13020394068813101c204ac07f8d5e825728744c080d101ca04c4070812a8263400c50e898101a203945188a1d0262288c1e1898d199d04c66ac812b931a30d2082d17f0faa260450e80d1042238246b185cd0c6a04141178a1d20ee03fe503926b01fe30e2082c981143a140c1dd838b140e03fe1488445145900265d282191529000e0018e51094a4a3c7958cd50012138c1e8813080130024001850b1e5633541e780ff020a124417486b0820b03fc0018cd5079e4b44285827081ff000c795928f19aa0f3c72884a525160ed409a8130801303cc07f8009020a0d7c1cc410580060f3c945850b215604d46fb40ff80063cac2b9808d19aa000a004c44500073cac1e7800923b204ec00185052006265c07f834710ea04d408240ff8012000c1e791d91e5604ec81b900301fe265c09840ff826a0dd49094003825600248ec813b079e) (q (ReplayFast.packedGroup 6 0xcb4680867b0cfa182432982e10556483c23387f708e210b4148894086ff07341bf8b0322f613b44bb437fa4ce09742048ea3166e13ac78984711f46422c5b8437589fe434a17dc12705f50db625f8060861b0e3400f4307a0863fec186821f03b617b42e28551047208ec8368d4900fe0474183434f927622bc1a7912b16950d3e225893b1e661fda1a5c34b06770cec2228a6086770d2c19d88f113f207741a7436589f211e41fd865b0cce3b44035842e869f48f4437434b9f2e298a099c02b02650cee2258a5e85eb09d406b42d985ea3f3200ec01d05b1075e00e81d68673007482740cf803a033a19bc01d1c390cd600e9098863f00742b54099803a026218ec01d0b390c4600e8da2861f007479e4307803a3e82182c01d1f91032600e80c88607007477742fb803a36ba17ac01d0a7d0bb600e856285d700742b4400b803a002a174c01d0a810ade00e8d90856308e452a429387a60f92147c8b316ae0a3c5a781b9803a073492484ed0a3a17b47de811b0d1a153c2d78763052606e214fc01d039a4924276851d0bda3ef408d868d0a9e16bc3b18293897a3c4c8bd8081065211c40df856323da155c0c08cf90bee3fb2147c8b302e63cbc50f4283a46e1fda09bc17320e904d609a813720050a0628f844d027509be09d81ef88962d9209dc1ef027609bc58841ef82ba04ec0f7426f9d1e065a0f7c10303de09bc42481cd0206065c13491471f1e0832137c197020607bc134826f050219743158d4711550a060cb82691f1e111445d426f832e09a48ef810283df249412b889c82bb04ec53a815d124a227422287fd161d05760cb815d04de07bc2228949054e24d20f7c19703de3afa137c26f032d07be0cb8173088a22ec15388aa82bb065c08185051d6205741c981ef1daa22da137c445102a0a9c41041ef820614140cb8eb107262ce20aec1030a0a065c4928eb10726058a09dc15d02760e440f7879484af073489392d50bca43420f7c17309d211141b2882082bb07bc1c6815c841b11144a4415d8206058c0cb84e904ad04ee08180e5032e07bc1c6815d04de403c2228f3f041a04ec533898f213e29ca106cb39138a427c5ad413b83de065c081838d02ba09bc072900f088a3cfc198814702760adc0e68281041a22aa140ccdf03cb079463f426f81ca106400f415d820603940cb806300da1cec3b4815d06a2051c82a42578a0a246a106c0d10522271a0f7c4190ed60e341c8801f0722208c59e838d13962d74512887914e9069e7078cf8832f040c7888ac68207040c564413b86621652081cf9716e2065c7cb8b71088a2dac7cb8b7102060e445a082a71629040e0818f9716e1040e09d8b150206065e2258b6882771dc41c6813b071a2d8453c88271682273c43c8a2882d702d40f7410392a22b241348d4102e6230207fcc89251a067c646402b803a00aa07dd28701c1038e276832f24ce097434c90911e3501be3f580fb107e01bc071883d05061e7a07dc0e3107a00c407d879f22120734158826e81f71e7c071883d006213b421f89f70fed038e137803101f610240718809006213b4933825d04ae152408140e3850200c407d80e3021a499c12e80fe821b10247514103889220fa071c0e31082000c1cd410189da348a071c26f0062038c41f844901f7442479740e38f3e00c40e68deb13ea178c8848d0722fa038621f87f680df112441a404989d61472023c28f052606e200ec0470d2e1aa400e40478a320072022c5d11bd5010e1de8cfd06b613fc14890ae803b0bec0d3833906da00741dd8045008601ba022c71305ea1b9a021c36d06fe03841b6801d1fae011402186b5089a011c39381cd18b9011e10c92950091010e0228043008e16ac2e98e7f1d5a113439340e186da1d14371872f0086011c226878b1cfe16a46e48ff70e0d01be02280470d9a1b2c3718de909f61b62024c045008e08342eb85af008639fc3b0401d80920cec00e4049803a0db402180fb209601240cb829f00de04041d781690a12141c07183170df2043417680e102062f642158bf2820714843a2872f04261c42070cbf918022f041c0897e80930074086836d01f60124070844d003a412c0218bf7180a300c18884b517c90386024846501f60074021830f05d2038422086f9062e0bb2070d2b9069205ac1a84049803a0db402482eb01c2113495c830f1fb2040c283905d2435040e232904b01f60d247d18103066a0c5c19b40e1889a0bac024801d06da0384825804306060fa418284b502122f3a182c34f01c10c0e0218be317ea14841888745039a1b8a175c10d00390126024801c82d7019c7d190468093010c07d810d17e1007618180fb06060db40228043060e065c0cc806700e600740b58f190df20c5c1a582eb00920c74215926f17850bae0cc816b1b2a01140218bcd18d20dd41758305084a0f0418f431d9b2a0114024842b18a2312c62784b50a4213043c54049833205ac6ca80450092010c0238bc918ce0bac290842506390d2e6378c53085631aa183c36d008a010c0238307179631bc1748c6d089a317c25a878b0e7e1c9c6f484fb0ec10c1e18382e9008a010c5e342e9861e0ba4044834a860f0c1c0228c62860f0c0c232836d060e0dfe07084470eea13a41c14307860e11341a7c78b07821d82183c3e9065e0d3c18387450e6a) (ReplayFast.packedGroup 6 0x78c0eb81eb012a1ff4445409583c607c436781eb03ce13a4070854b0d1a19ec35a8095089a0dc40a8847909723bb448681d106ca08846cd82ea812b13a428e85c50a961ad42e484f907f626bc8218649043e3a9c7fd8d67212e0254241848101ce0df418241f183c61ff40f5c1e703ae244c42191350cf603842268a5106e1079e436815503c61ff447741d9a23e34720ebcf1101c105461fd847909f2075c8fc842d05fe05420ebc2fd06123e220e9c1cd1f09070623c92d483731114070417986ae3aca0aac44b01c33e5c0708910827313b46be81d681c3038448281e281c3222409c837102aa29540708ae301f6283a0aaca0f02aa2ba4053843f0fee06e40bc8ae283732224276813906e2062443f417982aa2ba40bc899b0a1a029c3a5840924ce3a8c13d8ab309ca0d54122417982720dc4444924714a9055609c8a5506e2147c44481f113ea05cc0f540fb89da1a3433780fa82732224488844903c605cc54f40dd835e0b62061c44d014e056c0128445112e05e40dc86d702aa05cc061827f15a2334a061c15b088a228c1fd80030502424c44d8025112e0e4c12c81c110ae21f424881390dfe03740618d89155104e627f870f027248c40ec8d14838307d40e94155925e0554423417982f2248c148892a837300942228897192505e685182571c2905860b98c9282b73e5c5908445089a2c7c58e8025112e3e5c59080a7160e0a4419d88a102ab07346604139804a079c10140ab893e340a049c87d0006009420492431552056402d809304f60e640558f0482470cf47ba83f706361a6a027caad10fa000c78389e88017100c200817900150096027829f075a0eac282850b0fee00944b18941054e2442012c505089223ec128884f004a2442027c3ab02720a7c09182b10006499c56690dd009d04e609c82b1053e048c921815b0a56127c250816102aa0fda0b0c29f0a160ac409183230a0a1fdc1d680030a3e499c12e81b91d0e05820dcc44905c10586845819682b70ac4091829f0006136474c815b07be10920adc123053e1124282815b16ae22cc0dc8a6a82b7048c14f8e9905561364234818105621124282850b0fee0eb400190110a1a056c0e08539077605844e68b6f117e29dc9278a2682c3394c31e86331f1a1b420adc29f02463a6416080e524860ac40b0815582aa056a0b0c29f02463a6416082ab09b211a40c082b105ae490c2248505000646cc28587f7075a0f9c808850d0a3e476c1fb8075077601dc0b08f8d1a2e065a0b0c6310c6e16ac31d85ed0aa2394c4e68b6f117e29dc0ed8cf901a63ef473f81711c79048e282829f0562349c091834123962b8478341238a0a0ac4001850b053e349c26c848d08ce0c5c286836f23661fdc1d680a7131609fc1488cab1a8e33bc21486231b06048c0b089a686df141415880032366142c3fb850d09de27049618b4e824727740918b4e853f14347cb83830562000c28291b30a161fdc80884ef053e12cc1b788fb01763c4c427436f9f2e1fdc1bf836f135e27721b7cf970fee0dfc96180031f2e147c38489cd08e60ebc95e8e75226a269c12e86690cf6115a14fc5050a16143415883ad00063e5c8d9838306de0a7c3fb837f202213bc28f83c90682029c1e782691b3e076c3848aab13810f3e4ee8b4f03b641ec7bf916b00dd0a7e7cb829e86df14147cb8383075a0dbc14fc941053e258a1e5c5bd20d90dbe282850d1f2e0ac41c183ad0a3e0dbc38489c113ba2aac4d0436f8a0a3e5c15880030a161fdc1c1837f23660eb46c1862313160dba1e4cb9513de2d5c70388d287071124282850b0fee0e0c5d083ff0a0a11245ab8251075a142c3fb850d13de076c26c902d1dc50e0e28283830792213c1588505000646cc28587f70a1a216c1ff901109de076c3438663116635cc44443c98a0a23421c1c5050a161fdc2249011070602ec78988fa87070ac4282850b0fee4044286851f07061c242398f1313310ebe2398d7b1e510e0e0ed82b1000614148d9850b0fee40441c185050a161fdc808850d075e11cc549882d1dc10ebe158850b03b6000c28291b30fee404427783af05223c4c34283ff15250ebe0ed8f4f15c50eb61d684490a0a0eac59988a70a1a26cc808834b039a48cc50c43ad8562000c28290110a1a142c2778e710fee46cc49889b320562c821d5c505202239ba1d0c07f06210e0e7a78b5486ff0fec1ff8b9085c314141478a6a856314141ca429f8f662aac4884245a05a189a02ec05d13d503fe519817311d902f664480ff17aa2f82055c0bd015202aa0d8c537064214d20d2d06d1bae25ea070d267039a12cc07081a51e26152c75d84710bca3a6421f87f708f2092c57482b10fe608440018244834b13b448840e1a4ce0974012837f01c21324276891f065a340433d85d30c120b841558e350302464447640e1804a0dfc789847901c10096933825d039a102414f82d71d464044789854b0d1a3aec238867b0b5e0c048f68fa3036206040d2802520221a342d781cd08e247b40c081a51d320aac6b78d6123660e0c6a381b912810e0e80886a30c72152c2f2875b16263b847de83a7037e19da14fd26704ba07341c190111ade45ec6b0891f15da351c14f4383a4ce073417a83831e263aec2388af51d32000c770821104890e0e933825d0812130c26284ed123e))) (q (ReplayFast.packedGroup 6 0x30c138928f0ae60d0c02dc05b1ee5030e54488cb039a26f40618d1c809f018404980a1169e0d6c465802d00de2a244de878102762e4400a89dd0a1a062c43e8aad21ee0eec03a8d19009e2bea09dc0a1015201845448963137a41444ee821303d102a62468dd8814300b4037806101262ddc4de80a0805b00b40548a32805b1e0409d800302ae0e3c0128259005904ee030813a83fb3af404a413b81262ddc5a783bd02761fdc04a89bd249a110c1988b9482772d3c1ad813b137a35ba09dcb4f0c66360404a406180c2082409d8b9914662a240fe821320be2772030c13b00c228cc0548b9904c600b2030c13b173200b4544813b14662cc40548b9907ae2d3c3c084430fee0a7404a8291041e084c4ee80611a2632ca107cccb041308440fec96314662a244de81e983ba34747978ec91b9208240cd88ca827704ec51940a991962a240f4813b137a258c5cc851d03ba3cbc2ec80a913f63472054c50d0422030c5ca8ac5015107a654489dd137a258c09ec54b0a3a3cbc2f285d9239104ee28f88cb137a258c28e81dd1e5e1764544886b02763472061c21115f626f44658a890a6a11c412b8f08815326f472085cf17222cc40fe402d91962e540168a3281432d3c1de90fd1511026e1fc8aae808b2a2410c8b4f137a415a016ca8912c626f40e68ee1246608444ee818d08e200b201ac04521d500ce222829a800f0a9c00383930b4e026c1f983d5071a000c28280bd0526019c01985a7208e044a019d0491a6a486a003c3930b4e00cc003809b07a60b0404a838d000614142258445006a02a48818df5209200bc16680a1018623ac1fc8e79111e21140f7885481531e643c887930f362b441c340358726169c019800701360fcc1e983d5058202541c680030a0a02b408980c305a602a405a822911d62112019c007071a0afa003c00705820e4c2d382f6800f141404d800700ce0e341608f5107a60e4c01a803308960a140f49087218d00d61c9809b07e6001c033838d05823d44001850505e60af412584a1155200d409e829e800f0e341608f5101360fcc1e983d50726000c282807500b6362417982bd049600d4089829f0152001c20484e4806b00d439184090141026e16083f70a0a083c22582c509c221f41c683930a0a080c918809b04560b62162c2c1058a385c1fb42c58a0a0e4c1c682c505b30e4c16080950a0a14dc83b926b0a26169c4cb838d22060b6405e8f7521ae112c17888eb01860b4c05a884485b3384490b42c5814200ba160d27f089a0fc44cb85050a6e0fd41c982c505810b4e3c987910e1a1e3a162c5a702264734026833c85830fc483b831506990a4e00183d50525030e1c680c306950afe225827e854f111479f429f822649e41c6822a827b41dc1e98d5f027a47b41928ed8852b23cc14a8a69225621c214ac44b14d6146434a8ef311e50a0e0018092850325dc0ee8a4084eb45540b1426f948225dc5cc88d511fe2e8a12ac4a71f2e27f2106c0110026105a0aecdeb0277066c8c84103891a14ca049c093012a040c1418a73089a29d4533815d0676112c09d8a7082bb040c5338093089a29d41418a73012a0e345378ae502b907be1ab84eb04aa3dea0e5c27504fa4672081c1ef020609bc4a3410383de024c10681ef012611344a6828102060a540e58094852b07bc10c88e484cf11d43d941ef84ce44ac0f7426784de22e414a82831176099c45e80950396086443242958126040c14081ef84de07bc45c4283888a024a137c44b012507be133809303de024c22581cd04de040c04a8b3b012611145b18479052233147738cc084df024c133851f225a09ba133c44d012503f643e818b01fa013c16241eb893210ea0f3c55705d9024e7cb809283c7365c14a92ac8127253c04981e316cd065e1338094812711245b7809315e2095c45f844916de29dc0e681970206289c30a8d00832f22fc2248b6f14ee07340498af10a3e065c19689711d75024e0f581e716ce0a0c14f809304ee2db445f8a27162613ac23a8a7704323bc42679164853f024c1418b6d08ea079c5b388bf0eda0a7c1fc840d1626289c2758f30853f079c2128b668507079c5b38409084a079c5b382771626097459f426988e211e414141eb83d62dba049c0930eda09a413dc277081a1092134ca27020622fc4a781dd16ce48f47a987f714962db2049c94f012601bc8188b128127024c0cb8b5f03d62dbc1988103004a25c445f8a771dc23c2415f86928127040c012876d02ae024c5b78259868241e416582c500ce27a40278f448127040c51388bf1626253c0cb8259139a29dc1348b6701262db421f827191c61fda134c2690bd5096651388bf129e29dc0e6821324961d64714823916da06045b385e9217247b212bc32d01290916134809483e335846f3413b85a604ea0aec15d089629c20f5ca2703d611245b341eb917e4acc4a741e7929e078e89588be83af4ad404a416b9d1e0252074c16b01d106e604683f11a5905ae0b5857c82ab023418a8f4282a3290451e84751475029e053847f08e62e5a070cb8714b62e22053cb93171d02560dc8095149e0254505888301c209c405380e102a205cc4fa844d039a0dc2053c0e1012a112c22280a715bd054604a81b91215052e10c83bf0a3a345c854826b0bb20aac26784710412397c0a5409582aa) (q (ReplayFast.packedGroup 6 0x115c0b9836d05c20e9404d80ad0222376c17b85c304ba3c3a04dc07b089200540a4817305c2077404a80a906fe04cc221885907f626f428681650136040c0494165889226f469f414988860ebc42c41338892005422188590266050e1f587fd07f104ce2248015088604ae0eb88588087010c20b4103a4d209ca07ecd750029026606c801506ca0b1404c843c80f71134054807b01b203f4131812b09b2040c7208ef9064a466a095c263015247ac095819302ca3be2095c48d04c61124054812b1c82091c1588e1f214904ae8f58191091a119c131820b0a5e0ea490d40fd80f6036424684c100f6036472683df00f6036411e80a9214a00947a28ad5020502660b98dd70b8616f43378dc903ba04aa03dc3710892005409981dd00f6386415e407b86e204cc22489bd002a110c42c83ff015212cc03d817706fa0dfc28081dd03f203f44d78f2f0a9614749198eff02f605d42e485d90292051c0a181fb19fe395404c85b680f707744de801507fe06241e4842900f60094835407b802a0ffc0b38093212a0f240b9818903ba16b42ea866d1fe2068c0f091c3204a267403d80f9044637320b3c17303ba0d7c84d85d50cda07840b3899c87930fbc7d74133889226f4099437187b20b841b8907305a50a460ee81db05a507e617081dd057a05dc0fc413387a20f64138925107b503f613890cf057902a600380fd0152105a07ec00701fa09cc054c1330152001c224801501b20ff42cb8dd90cc611c4249885909fe10b40d2c291012903f60038449002a02a406c88ff01fa02a400380d908920054839800705a503f607e8133800e112400a80a901b20ff41e4800301260f741f583f907d20bac09982eb06b605cc1fe84010a0615142de81a481530f240018093000e112400a80a907d60fa482883f906b610040b98991000e142c42c89ed07950f260018093000e112400a83c908e2124c246885901b20acc8b6866d0c223d9c04a43c9800e0f941e480d887cb000c0498007088621641598449002a02547b0832309810f2616b800313221234224801509b2142c2338859055602547b083231df10ec628186ac875f1124915801486570cac04a437188920052178c01508c6419a133c21f11f1036606c83e506e20f2424583b1039a0254250917a81b302541b883c909160ec406c826709360ebc19882f1094b0864892449b86e20f2406c826705e2086424d448b86e2122c3d944a189da1eca24ec44310b1126e06c83c904ce126c1d88449002a1ecc0b985c11bae04fc2de90791a0e110c87d449b81b2099c1e481cd0472178c6838eed10b21ecc4fa849782e6125621f8014891711248958014890f10fc42c40159f2e0052137cf9704dd0a067cb828084d33e5c13441519f2e054202ecf9700b903fe7cb80fe81f73e5c07d44839f2e46aa147cf97051d01be7cb806e85bb3e5c16e40099f2e0022042cf97010905de7cb817681773e5c05d41839f2e060a08acf97022903567cb80d489033e5c8dd447f9f2e2c2a23ecf9722cd11de7cb8fc688cb3e5c3f944639f2e262a22fcf97164911767cb8c2488b33e5c5cd44579f2e1bba22acf972341114e7cb919e888f3e5c7b544419f2e2d1a21ecf970e0910ee7cb870a88733e5c36f44339f2e1e22217cf970f0d10a67cb8740884f3e5c3a144259f2e2d5a211cf97143d105e7cb894088273e5c500440b9f2e29fa202cf971529100e7cb8aec88033e5c4d343f99f2e22621f5cf97123d0fa67cb8aee87cb3e5c57f43e39f2e29621f0cf9716010f767cb875087b73e5c47d43d99f2e23b21e8cf9711bd0f3e7cb893087933e5c54943b19f2e2e821d7cf9716fd0eb67cb899887573e5c4d943a59f2e229a1c1cf9711a50dfe7cb88c486fb3e5c43943719f2e23421b7cf9711a90d967cb86e086bb3e5c5c0434d9f2e2a5a1a1cf9717490cfe7cb8b02867b3e5c520433b9f2e2d62196cf9717090c5e7cb89f2860b3e5c59b42f19f2e28ea175cf9714250b867cb886885b33e5c51e42d39f2e2612166cf9714310b167cb872c85833e5c39442bf9f2e25da15ecf9710b50a7e7cb89ee84e73e5c45942719f2e213a133cf97174507f67cb8b3281b33e5c5498f9703fa11245d088d10f6628ec27681cd01b248cc4f541fd9f2e28ec3d988d1002a05cc6eb8d5525921eca06cc0d91f2e1ecc276800316fe234422481fd174103667cb8a3b0a1a09c4133821116fe1ecc27688d108922e840e6854b0bca438c037850d0a6e06c406c83dc84e33e5c3d984ed0006112404988d1174207347708f010a963b2428e8211015a179431c85b11f7a09c409f80f7040e42ec08942719f2e14dc1d28b5484cf1ecc1338f970f663cbc468844902e60052133cf9709da2e8477088d084cb3e5c46988d108ea235212ccf9712ee099c12840d784e6035a070d1790125029e05380e082a70d040a9422986be024a107c2191dc103f679680fc84133abc04941e9853634ec245418b855604ee1d8809281873f7404940a18392478202dd28f23c621f40018573067a016a04dc35f1e3e3abc1ae912304ba467404d841a80c30d7c7578f5d02220cfa027c1f5044a2852022c265012900b6565802e802b0054030809317320114519401594660284027801503d6113a00ac04f172a02845a788cb00c200b40378a890f022e4400a89dd0a1a) (ReplayFast.packedGroup 6 0xe08680d906ce000c0b1837f025603ec00a400386ce03640218283000613b4091836507f20acc35182871e0218e46e486690c263d6c42c850b02ae09cc67d83bb0a6e2bf41c782110646484c6e383de82af02b414182b309da111c0c18d0902ae03dc089805305c5048e001828301b20d9c0c484ed050e3bcc73d91010a3a16bc33785e5042217140918d1108b60f741f182b5042a39fc7de8f0d0ced000e1ed828301b20fac1598367090209c4021924f07a2143443e8f8b031a40445d7800303460c6409192a91cad06367548ee10422048e2388473024614d2095c16311fe0dfa081c04302060f6a086c10d02c60d9c02183db04e207340f588590652340475d91250cfa130c26282110426194c1e8828f031a06947e8410d821a102c1bf81cd09da010c1ce410d882a0d9c021812b021a0f8a095c4150852073492184ed06ce48cc196812b080110a61b3804307f2043608682870a9e095c25b4415802a07ac42c81d702850f568378014875302ac09d43a789da0cb2171c25705c50db615683a686cf0f6427682eb05c2010c16c8413065b0734196432b893221620d8ce5903621212177cd3b1a4a0bba049c17721da024a165c8dd10b10a8e1c181f906fd045606c827108aa04546ba4299828e3592129c25305060b640048405071e09441c181fd00923cbc92485d91961094e1e5838f03f9067e0cf801522560e0a0cfc4050706094c16c80531e5e3bcc78081a1033e17940568e7b1e9608fa149d2b30029094e1ae83e109da0cac8738f5e841f421c0ff41e189fe0ffc80c41c58506077416b843f10b213fc09580d905660ffc551412b85062aa4204926700ce01a421a8ac108da3e041b390dc821b04341b680d8821b0b5c141847103ba13b474c91ed051e3484086835b2072094c42c8dff00010436286818d0a660ea490b4103804a0fac095802507d6094413891350cf613a43518669039a01cc6db816280e70a0c0f58f2501b100961ed8419021a01cc06c827102060a0c20b835b04a2238c01281238a162162039c9d700e60a6496e410d89d2094405dc271057e083c1ed402584e2040c14184e90a3a176401283bb1a2e0aac05d84711eb20f4c1ea843d052601d495483d11f5e11ac06c40bb89d23c4c128402589d209441518f12803309c40818251087a00641dd80bb20220094299853708e2071409183db1a720b2a05dc271082e043412880d9087e216427f81a501764a1c1ff90848033121c138810304a21054808801901b2120443f40198506111c012901113ae102421482ab208243fc00c81e08853345c141441584e2040c1418251082e0d6c27f81a5070a18c43359287021a0362207c2290a1e103c1f584430829103e207816721fd10561148e6d087a10540b18429002a101c852442984a213a4287840f08520aac0cb8698885308a487f441584a20a0c13882bf04ae12941ed4269830209a21f7c3cf008a189a1f2c50d23310f7e7808fd3015a03dc1cf86830225066e0cd8d1c87af105c14a8425248e09ca1e5c04521150f2602881768773078427243b7a5aa02a41dac47910b10a3e1478294876727b442c43afa0ae09ca135c3bf1cce09ac6ad82ab1cc90a3e1478416873b119475d4371860a0d2c0fe81390755068e18d81a286db11cc243436986860d3480d8ee086bf10fc042433981fa09c2088c1110fe90cce123811f18250cc61228516865b095c75d432984a2095c1f543198632068a193cbef1986068464a43259876039c64142d186ba33f421242c9869e2e345b9895f10622a0c1e081db01a2463a163c235165e0d42162c441065a0ef419d42a987d644ac1fc425987d6112415440fd84b203f2158c22902750aa60cb8014854b11c46ec42a388e244fc29c42a182ce05ea14bd2bd10b10a361418163008609441dd8ff28293127c0a480ab24b90256152809485170a8c04a428985520252131c28b01290986144809484bf0a3404a42478542025211ec327012908c6194809484470ccc04a420b84c202520fdc25f012907e6198809483c30e741b441a3873a0b420c8c39d0461024e1d9809282f70ed40494177876e024a0b4c3b90125059e163809282930b2404940ab87ae024a041c083029101ce03980aa82cb001c14b414b82b62c8a0a4c301067104c62758f368223106420a410b843242a4266814b09e1040e081825102c604c434781110c561944049810b082e0f3c6a3825d1a9643a419184df24b23c6a098c9bd021a4042088c25102c60254198924d082d042e398810b10b2097413b92bd0029040e081825101b211cc42c816304a20f6c0e680950662044475d4103890203641288163012a0cc478d84b7098a439433d40038a1a120406c825107d6000c0b1832f0206024c1af816906922ec478483da82070944688866b0cf612ec0e683da800714340018093082e34440988671077617b429b821121920f6a07ec0d907b203f40814133890e005207ec0d9090210fc07e4111887e26f2081c45104b20afc128885909f2074c1ed40a982e64b542389237030233e40d38ee50b59026e32c86b71d9501ee72f8858808711342218859089200540218061848a4af2021c44310b2112400a809b079e2924099809500f610f41b680a902c62ab4221885905de018415580430125026e099807b0892005422188590292)))) (q (q (ReplayFast.packedGroup 6 0x3ec14880852036053418b84ed057a3bc406c840105ba04f20a6d01b021a13b409c836906dd04362768405075a0d3427e810d076a363a09ec4ed0092363c2ec84711c5e06048f690650029021608e80fb01c2021414f840502430e0c276813c810b047407d808506960eac10983a5039a493c714818108be00548f68471220d0216042837d01f602141d684ed0a3a17141ea8085023a03ec09080d909da1a3c315926704ba351c14a412189da1a8c334837d250e21648388494810b03ec276811d0d1a16bc35186691b9235bc148814d06b204840428faf1e9e216421f801507fa3acc1394085857a062467c9287090e0212090c35901f613b434685af0d4637242a5867b00060b5c06c8157087605640c08e7b1c5e048410a815d057a07340b88fed1a023c4c03e80570602079a0aeccf90579056679784ed057a021456991ec82af0364276851d0b8a1a8c6e4854b0bca084c75b8cff0c92028477080290302168c91a83b2829b03ec276811d0a3a17143518dc90006053402e82131c4a3adc67f86491a3a359c8f98583031d053608e80fb029a216424a80fb023a13b46b783fd20460af40bc8272829b13b43518669250e0ffc095c37504e5047607d80e108260b64169811d09da0b8409580d90a963adc33d80ff087e43d442c412b85c204ac099c0a9092904ae170839901ca0b4c16084ed10b2152c9248f131d76179410d821d08f607e41118337047d04760e682e081f703ec1ec410d89fa1a8c6c78dc908e211d4913914301b103ee1ed83d101c2094480882131dc209c2070c0432022043408e80e1057e058c2a586b507b24a5420b40e1821a03ec07090110d46372477985e503ba010c797812b060a05741d2412b9e5e4044347862b0d46372477985e503ba010c6a3812386760574139411d823a0e9408e83cf08920054070908e823b038408e90db082d04767c18449002a010c07d811d1bae05cc1b7411d821a03ec8088449002a0f9c2598ddb1bae02d40b9851d03ba17b42ec91b51bd643ac8c8807f022e06b40ea85b9029903ee07082e1089203ea086d0110a3a1714224801508260f6c6eb817306f903ee847801481c3038416683cf074a112414940f98432359414c8dc5027e45740b140e18892091400a40c19a8e479c039405582ce3d52015c0af0621000e001802b01f20cbc02a83e700860d2407d843d082e043411480c1055634ec08e864d1fe60eec06180e1214a097434c8bb30702092c4de8ba904fa3b141a283e4823b0f9c304866504ba0e6c079820881830154001836707ce00ac07c80fb082e043411483db087a04ec0bb83bb01ee3fcc7a0864d0c9e130c26389bd0ba618cc1cd9113070a03041e881a50412072c42c8411080d04361978861219a0ef41ad90c1098603647f982ab0c9e483c3198859034a0e1207dc003005603e427690b506ce0774276800301f201540158d69015a03ec14a8f4110c20eec11482090276097440f40fb80060d9c07c81dd1ad202b427686a31b920a1c309802b065e015407d82091af23d0409f823707bd03ee001836701f213b43518dc900560154276825d0d320aac1bb8d791e8208dc1dd8fd3073e04ea07cc05500060f9c021846507c60fac27683e9249a08a4852802b01f207341fc40f980060f9c02184650056097425e867d0c060a22039c1a50515015600190110d1e1944015805507d60f3c1f783cb008a0d54146818b0d31015603980d905e20d9c808800307ce147c015804308ca01cc06c80f900aa03ec1d240558d4637246b78d610d1a184c1e580451af23d044cf869905ca351c313811d00f20eec05b82ab055e0f341aa864302d2155c07b923900a903e68088403021a1a342a79277090d01ce039840301f2043600a846309a103e602180e3a02235bc6b08089a4ce09746a3828e80e7000c01580e30006010c808802b08c61a6492b844e8057010c1f0825109da35bc6b0802b03fa10940228d468057000c1f3804304a213b401583bb08ca1a4a015c0730056010c128836703ba35a40568209045213b43518dc9018604ec07b90c31fa60c6c108903f08b901ce00183e70086067c128402b80060f9c021825109da1a8c31c83e105a20acc0cf80d88007010c001842507060d74141825107c20d9c03980ad04a6101403780af016600ac06c810d0302022414f894b0b9216fc837801524ce47b471a849f086902261b3804300060e0c0c38185080a0d74141835b07c2094421784331552019c034807702b2048c2de86391b9204ac7e980f701f2044c156808913760e8a095c217040e0db2086c0030086101412884ed06ce043414f8d3d0247000c021838306ba0a0c1ad825109da0f8421983671bae11f40e28014821b401c4a5402b884a0d6c0ee84ed085e0acc0c4802b03c204ca039c043000610941c1835d05060d9c12881dd07c2376c2e185bd0cde18e46e4807301b20acc0c48f272386380422d407380e6000c0218425021a3e4c42c8043000609441b38ddb0b7a0d74141835b09fe15142e3840507c2069409581fd071e01bc091894b053d04ae02283728247010c001835d08662aa40ac850d06ce09446ed85bd0c5e0e0c77a83bb0a6e0fdc1088089033a154a086c437207101ce0218003084a0e0c1ae828306b60d9c12881dd07c2005483485c30b8a19bc26b807310b1) (q (ReplayFast.packedGroup 6 0x15e004805b00ae020c4eb80bb011202a414d82ef04923882044c089011e0c8417340bb8106015c02d80090176023c24782e68177020c4eb81e900ae02a6015805b090a0b1467040838106015c05d80d9002a0ff401584e9001202a421182e101fe120c0668229214a097475a841f1f223e92066cd6f0c660d82054c4e9043202a48d783ae8153086427480090452429412e80db04e601ec066408380b600541408e1906dd015e05d805b002a020c02b836f01ae375c2e1865b01be038c22180a90685038e02d826e80af020c05d80150432038c13984fb00ae036407c846f070503e66ec85971e69015e05d808301c609cc27d82190056005402b84431bb2216423883fb2106149202bc451001202ec04180e304e600d427d84390432077400a838f00de0e0c0e881c901f205bc02b91610a4a19e40a086b50462168486a405788e211e402b885902ce0b3c4c3835e81f34604134903281c70864004801502e627d48048dd7039a03dc2e185bd0cb6341c06f805908861092041c009071e0b8407183410106428477440e380b60cf405d801505b24b541db81508107002413c801505c2108c02d833d09f603fc041810f20f209341dd91390d6e0a9429140838682002400a805b067a0b8407f842301760b040158de101c6042409f827907ce0b5c12683f32272030c2f386b7078608ec11f8e7319e6088404140e386820bcc83c83791b4e044a06fc0df002902ee209801525660df2015c015017644ac01540df9da2216202cc4fb0a4e0eec1e180c2805702ec02d8015001203541be82e104e60dbc02c837f071e01bc01a84fb0076097c13080df0a4e14941dd83c3078e06cc06180f720123f7c4ff816f02ea01fc0154035818e00d41dd83c301ee030a06fc6b50d7a16fc2e985ed1bae376c7178fd3236a05bc01480af035a045c1d040bb84e2016c15f8009082e00541ec83db043213a4071905701760e3c0d2885901be103c22180fc81bf0fac00a819700de016c15f83d907b6086420b822f07a2332406891c101be30d2071c015001202ec1c7806f00b60afc20b84fb07b20f6c2748025068203e205dc05b057e0f641ed82190012105c05d801481c344ac1ed40d780b60dbc00a8173057d02ee89a86b509d2415c6ea822904e9026615f83db04320f6202dc043089e010c00a805b052a105c2118425149609cc81180d880b7010c00a84e91496006406c805b20e20dfc151924d001208a4852825d1ed21974303828880b700540048003149603641fe80190a1613a4141838f06b601bc04c805b05223d4c1be82e107620af200cc0030086006205cc343084a1a9c1ae40a1890a339a04dc2292271023e1148167011e02260b382b080f70dfc1e08272803300641ec405788e211e403d405383e2351a024c2450c4d0026029800300920d340048305067e0dbc761854f00b9012604d80570012404405080d901720b841d2827103ba01247618d690a963cbc2f685d90cb602dc35a822d1e76022205cc05700a60fe2050c0092022015c02983f908ea095c78d409b86fa015e02b834b00a60f8c275800907b601e62098f2f02e6005412b843f0595015e004805700a607349248219074e0baa03ac1511e25017612b8d0080af00241ec83cf1a863412029c00900ae014c80880bb01c23bcc2f2807500ba038c03c408986fa02842d1919080f3014c02e8057002a01e40b983a506de0df477982871d921ad432d8dc9045a091420d40799e5e014a03ac05300ae0024182834b1a0a0e9202ec0d900a6015c004805d03ea038403a818901fa077403c8089069a125c0d3408981120ff424a408980a6002423a8189017101e60ee80d90312216422c83ff250e4a1478b866d0cd63554329867b1bae05b425c84b721ea073c118834d0b36408203ac0d92022015c070836f01aa09943e4800900a60e9402b836f04e2077406a9011087e09cc00a835709f60ff404d4053859a015c070800905c2014c0a88da90825014e170833d0826014c829885880a701d4029841305c20734275843f01fe342a03ac2e108260f64099833d10b211e496a8015081221ec7aa81670262108a02bc00900ba07d403a84130732039416690110a3e0b840e682c107b20b5c2a58ee10bca19ec7de811b00ae03fc21f8859121a340404081f904620cda02bc11b0d1a16bc0e38d0d035202dc0db807900ae089c2ed855480eb038403a80198206006400a40759e5e002403a834b074a05cc0e68015087e43bc23f8cc080eb038480880090d461a3c334862b00ea0df40b98015087e2164943808901b101d6808800900ba01d45018ee080eb404402e8f01016202dc03a8015048a4af4195847680eb10e43518419087e2164005812a8013038416c80e104a23cbc070800906860e640fe800300ba11f400a80d7087e0e5442c8003086621f421284ff034a12448068605233a0eec1e982011aae361c03a400981c20024128408582ce0bca004c0e1080a147c0fe82d900120b640ee830b23223cbc1c184eb0335017607d80e1010a0dc4042901b01c2047407d810d00ba048414f413d82ce0a840bb84df14d9017607080fb05220474042901b021a13b40a68317057a073477880d91ade152c351868d21e23e7c6aa86b50c7237242d7917d238a216408b813d05ae01741af826b14ae07ca09ec11d01c2) (ReplayFast.packedGroup 6 0x1941fb802507ce320c0238c15000a112c115827f1be20b5c61d81191f9e169c5f740258006008c0028cd70b4e0bdc012406580460e5a012c44b0221008e0018047071a008c10480250b4e05941bd8113026a0d8a011c003002a019466f803b071a011c60a85130b4e385c5f7844b192a330c6418023003e00046e8920902be05fc2ac8c3b04c602441744025800a00940504065800634ec1c680051c6e3cfc2d28ce6808f02b400280310b4e2fbc64a8cc300024a7c867806a80431c8c613814f00050016001802101160c9460a80e523ca169c033806517de330c0238007071a00bc88a809d18c608cc0c98ccd000a32da023c00301ca00840458325182a330c2d38bef23ca01dc61d839706f2335c0138445023e000464a8cdf02be05fc0d7929f0486011c064817c8117039401980a30042169c0894033840a01948f24021804207d407285a7192a2fbc00080bf19850086001808b01ca025470691e50b4e01047ea8c3b192a3054009802119ae00dc04883f319ce049c04b803319bd025e12183090002330c7fa815f035e0c4204ac0e5011602540108040812b00040628c3b01ca482c0978ccd230a022c8e88ffd18c6025c70b8cd7192a07dc18e824104864a82049c003089a000c5c1805916f2024c54081630efa0e4441788c702e64b540e691270bca19ec0a28fbd047234040a081bf0462095c18f82ed0bc2155c04a8e631f7244ba04ac3fb07fa1222049c05900362de41228003088a4af45be408f80063cfc0d28c7e81130e44001408386962c244d58139124501ee122838680af059c0a4805680f3140423983ff034a1a1203ac00321ae189c8458355075101be27c84fb069d01760fc83bd09fe06947be8fc080b707e41a940598896000a02bd0cb0691013666d8ce9048e338a01ac0b501d10096012918d105d00961e1802480572d0c4db8b49154e2d12012c3bf102d00666fb81b11b66396200ac445000500262268003802a002400c8427000609ec1f14003802a112400c837d080a0f6c16b8003069a13b403c4019802a00d4933825d0012006411484091eee0bd4012802b0892016402b8219009a0334138405780060b8417582d900ae108a026c019001208a4012802b002a112401a840905ea3ddc933825d00b2000c026843f001203dc06183bb0432077442c90810d6a1adc35e85bf0ba6180c2f681ed0246069404a405980060cfc1b7833b0686015e12b8d01224a19f480d8603235a01cc42c404d802a086487585d50bb2180c35e843f012a21640d28eed084900d600c802500120054114844900060ce401a80f700ae0e3c051804c80af13b4001846500ae13b406c80b91cf642f4229405780060b8403a82d8809b00540048e8d087e468c0ff8254806b00640128009002a08a417a8092805701341e440258012005413b91d3081a3a8a00cc02500320dbc1708271006a000a00cc015089200940158019057e0d0c14380350a9e017419f401980060064012802b006b077400a80091c9e35a2015c01500120cf421183d90086000c1ad84ed05b21a8c2a58ee10c7219ec108802b055633ec1dd905f25160b4c42c92751b0500ae00a8009020e3532012c0150a3e00ac012842307b213ec1ad83c309da42fc68b847105563a642248150804b005410c802508920f5a012c6fb09da0092015c27305c209c427686fa804b005420b83c30892031c0e68250802b0094015805b006a0b14242801509d20aa40cb81d71a822164221834908ca11f46578f5f02fe3aea01ac0090452005401a83d922aa0b8201ac009045200ac852825d004a00ac044801509d21a8c2a592bd15363504683867b10b2132c06b84430432149c232847d1a0201ea015c05b006a406c0fa80990112020c05484b3004a00ac00a80d502e60164228844310b2037c02b8143224e197c0cb86310b8a3ea40f681291f49016602d80350132005406a80250112036402c821905d6065c847405980b600d404c8025002a0cfc19e819701b500d60548443015200d40128259052e005201ac05b004a005401a833f032e035c0f14035804a005401a83e9032e00548478272806b002405d80a9071e022401a806f096600ac00a84e920ae026c0b9843900b203dc87585d3011d016627d80c300b20eec35a86b70d7a16fc31985ed1bb63ecc1c5409b8136372a05dc0a900120e3c044805b002a13a419e842307b213ec82b82e1045205cc89c85e70d6e08ec293813f07760fdc1a38e8c8153038405480bb004a016c00a833f01ae065c7d440e18112009402d827101320336194912504a102ee0448025001202a405d83e907f20f840e680348177022410c801509d2002405d842508fa415c804809b813603dc35b8058817700540cb80890056095c81380d9051618042ff86570ba6341c116841a81530224012801505c20bac16c819704ae42ca047c4fb0432179435a91b50a4a149c03f814103660f1415b4089802a03841be40838676086421140578056016c00a885901da1072012c02b00b6005402b80990106022415f841707b213ec012844310b20fec0a990790776149c35b8dd90ca63f42044c05b00ae005408a849d0671020e02b80830056016c15f83db082e0f640b18481252a0f0435a86b70ba618cc7d291908107016c004808900b6015c00a84e9057e0f6c1ec810b02c5))) (q (q (ReplayFast.packedGroup 6 0x385c07b8013238d008e044801102590066044801924fe00442b385a700124ae485840219872008463f4019800a0054044811f0b4e001c28f800900023fd400c80230052009c63b8c7d17a231c47ea8de508c23212014c0890b4e30dc5de8c3318563f546f28461187d009e00282fd0112047c2d380e7004e32fc5f48c111922379425684610099009e08c8089023e0de47ea8c0d181200bc230823521be0cd2011cc3919a631fc1bc802181ce304a00cc039048e30e463f8beb1982324c08c82df004e06bc0d085b504621a22003c011006a001c00c80210086490401181f9168626dc1fd81371159008e0218022804300840024023937e2d341fd81371161006600380110032008602181b902aa025200cc035034a001c00a809b18720084047811900220064044803700860014040803d01e600046608c931826057c0d780290122008c6698047041607ec0ad4047835e057c18183110b6608f4118816316ea44ac0ea4023a4aa08ac80e85df04823db466e402181ea0066011800700ee010c01a801500220e5c0238021011e474405d80a1230a021c52280190109008600883970046001c021804705ae0dac01a81a5002a026c61c80211826024407585a717d5008600883970046001c02180470042169c93f82f68047001c00a809b006a0694011801101ca30e401b80cb01a2014c04780e7028e304c0b189d1004241fc669817502de0004660820b01b9014e07280b8800f00d401180150022024c00380e5028e015c0d280530012024c4f881f9000a35dc0f2405796a200d402b83fb138604dc45a4007800e2d4440e808902d62c32003c057006a001c04488370f960fec09b87a0800f00d400389df00f626d2003c03500ae001c0a583fb026e22a2003c057002200d40d28093002a002402e81f9018200146bb82c7000e332a02ec35709fe2e5c1fd8101147d015e01a8023002a00444b288e100ae00c4044893300f6250a02bc093028e250c029c0e5034a034461c8c23230a0a7201ac023002a004402b805d00be0d3c02989d90f8a022401a89ac80bf257c018808902d624aa029c04300a602244158839106207e4426879a80a713b4021805317120324464405380a6091400d8b27114607e44264053a2ee014c451405d80ae00545c6883b01122cac01a834e80af008c00a801100ae279c1a7809310f228e202bc023002a0d3c02f80570086039400a801116e627645c4814701a207e402e405f8086039400888db0d020364068805d984602ec002405789d2026c1a780430022015c3bb8b7b13a603440ed8c391ad244a495680c704c2097c05780b302de15440e481d101a60c4202bc077226a0fb2011c295002a017c03e802315161fb404480350695008e00a80570fce0224011834a80af010c008805d01121f8c01887e90fca07e4002807304ba01e402b407380e645047c7407990060ef432540578022010c16d92b900ee005402b8a4480bb010c387834b06ae01ec53d8a8711ea01740fc81db000a030412e805700f22a1202bc04300ae0d2203ec9950f7a264c044807b0695017e00a805f132a235c4c987fd10a5017e00a801101a2017c021809b1872069406f800505b60554054405f81a22e9c5488a8111fa2a2c0ed83fb00be07bc1a58229034a035461c404982d62742023c08906921fbc002404193a240bc5a1403586ae0122017c5a7176a3024606885f0001007604585a700ca159c00e40118022022c2d380650ace016400ec04704fd004e1238c3917d63384092807d1c560bfc2aa801d00010046001822f0116169c032802f07e20fd493f808d008200440098d1f006a25fc42880bd0332499c0038067811630dc66c838101b500d60458c35191e31ec667809f199500be001822f0116169c0328005006a00548f2802f01e24454824829b00ce027460c8001032600e40048461017a0134428830f197900d604585a705ee00d207bccc9048e332a01ac035000608bc032808b0f76332402c8110806b022c2d380f7027e34c41f98011000a000c117808b0b4e019401a8cc917ce303c64782df009f211405a888c806b0014001822f0116169c032897d10a2013c05e8257008a064c0cc81c3006a472c8e3897481ef000c11783f7022631ec6d388eb009d020e0418b0c81db0d2c4d68b2b125604e459340e982d62dca071cce3004a334a070c34f185e206206fca8d03f229f206dcfd519a503660b181f912d1035e11a8e5c81ab34ec71b813a809f013c11289a8800f25f4122885c8007001c00140cf854e000a066c30d000503268908002818f076400140c5826a000a061d2db000502ee15c80028173059400140a99122000a050c2c30005026e79f8002813344640014097a1ae000a04ad0770005022e1c9800280ff142400140778a0a000a032c38d0005008e0b58a82800b000c2268003004603bc61d80f3182a024464a802901ea320c08c800519ca00040af8039198606bc03f84451b42337c7738e37053633a467a82410621001664a800102be000c22280231a76337c028800501de03cc07a803f187630546418cc30122046403f81af019e33a47f28cb70af233347228ce706120e0417d40478fe20bda012c0a7048a2882011c003192a001422680230062169c0b28bef0002330c19381af253e1a847d8879d02721e82011c0030046) (ReplayFast.packedGroup 5 0x1fc0ff8027017a00b48d1801307ea0fcc002804d048e10ac033834e8027004402c801500ca008c0128018801f00440038059003a022c2d3801305ee3ba493f8105001e044c0518191239a07fa01bc479006a23d40e988e8806b3e3c1fd86550cae198433d842d216e069414a401385ce004400a808b00aa04f427080a3002500c61228ad88043004402c801500ca0d2c0108929125e24cc495892308f20fec0d28fad0ca619f485b884680430044032834b00b200540108b0d166a052c4548b2b034a13fc0e683fb224e48f42f286310cc613540ef81dd047210c40dd838880430044032834b00b200540458021101e204440681c10f210086008806500b21c3c00a80210062228c45088a511360fec0d28e891f5900c6008801b8116169c05e8001004e00cc00d40218022019402c80150116169c08f802121462c7c0b088a4804302b4032834b002a022c018813f01ce00840e691171865008605680650116228c44d8113034a028c010403180ca0d2c02c8015006211e458e88a3224e44ea018c06f00ca0d2c136916110c5004600a80108037001c0fa8c0d176a02fc6044011803635fc008802f81de07fc003401b8036001c004801101de07fc015cd6b1c35006e003801101ca07d400d8cc519d6325c07780f3187e305c210857b1b3601ac0004029806e00ec61c401b802203bc02c8007001202240138e7908d2006a013c00700fe255c90b81fe8047001c0fa8c3718222fa47308c7c8037029c0b58a208033001c0fa8c3f182e32147308bf08027001c03f820280230164005c0070a26007a003c00701de4822003c0590022005400380190012002c28f834f00260a5400d8b4d137211e40fc821f000a0b6c163911119a1006e030834e802700ac14a400b8022001c0048019002a01bc009870f0046006c0b180e90092076c1ab81a5066201240ed8b750ee6010423c81ab016e02c46b6800b0d09006e01183c10036016c0d28d571f82091431a89db0d76429a00dc01b171227640fc826680370d5c1228d471d2a188c31681f901b2006c4f14023804e008c06f8a83048a3a52011c3c100b606940118a86804f29f403d8a7a804709146ab401b9a0e27b418340198012001c28f801300220d2c00d801500de1c3c04180ed0782016c82d89b08027001c28f80150022022400980310012008c00c82c922561e6a00cc023003220cc40c805b10510066037801907f604dc3cb83fb026e087c013881b03f21a72013c1a51dd61e72011c7c70f7e1f0c3e28ed30f81006614a87e70fd23b4c3f140138112001c28f80150022006406b8023000a02248c2829d0a3e177400482bb0b4e)) (q (ReplayFast.packedGroup 4 0x31d43598c448023003c006822b0012097428f8013002202ac04a80c30946233403a814a802703140c84011801a0024005c003072e002c004800701de00fc107400d8016001c04480cc8017003c0048003001a005c02c82850112002a007c0090006010c007804b00a2018c0368aa506a20014475874d03f21d3a007c009019e004400780ef0012001c03f803d007e421c73c89570406025c12d896c802300bc007c5130012000c0038059003d0026004801100ca022c00a80590042003c13f80190026412414d801d00460914669801b10ee2252011c01d0022006402c800f0036224a00ec01100b2006403280210e1e011476040198022016400780650042022c00c801d016a1344313835712710076010801d00220164032800f0116006400a80250046134441b40258116134441940238116095c86d80e0803b0044045806500b200840078019002a480400e88050f1e201c40584f908f200d200ec0110116019402c8021001e006400a80b5009e248448c891d00de00da00cc111048a011448b401380220164032800f04fe008400a808b182209140228aa100620ccc57c8479000a0b5460b400f800e004402c8015003a00640ff802b001e004a00cc08b0b4e00cc051811307ea0bda009c0070022019400a808b023e016407180010b4e) (ReplayFast.packedGroup 3 0x5900120004006800a8003003400c8321001e09fc1738009000e0054006800300320e5c0728313000a0c84007809905f2004492a807f032a006c0528001002e03d400940178102005a00dc009003202ac007800d0456001c03f8e39049e08341dc40178072001c0fa801b002e045c08c8c1c8037001c0fa8c3118aa32ec0de8c468033002404b8011001e003492a80950186487c0bd8009012a0c54002809900e201a4908809705f2003c00381f51faa03bc07a80e5005230f400080130102005c65a8cb9073e315200bc1b51b59004e00381f51846))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23557 : (runProg 6 (evenMask 217) (s23557,get4 s23557 0) p23557).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1.H4 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4653 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4669 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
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
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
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
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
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
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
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
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6193 := (m.poolC false [10, 27] [57] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6473 := (m.poolC false [20, 39] [57] 0 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h61 h64 h68 h78 h84 h94 h100 h107 h108 h116
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u83 := (R u116 (R u84 (R u68 Z1006 68) 84) 116)
  have u82 := (R u116 (R u84 (R u68 Z1012 68) 84) 116)
  have u88 := (R u116 (R u84 (R u68 Z1015 68) 84) 116)
  have u92 := (R u116 (R u84 (R u68 Z1016 68) 84) 116)
  have u44 := (R u108 Z2242 108)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have u93 := (R u126 (R u94 (R u78 Z1536 78) 94) 126)
  have u96 := (R u126 (R u94 (R u78 Z1542 78) 94) 126)
  have u90 := (R u126 (R u94 (R u78 Z1545 78) 94) 126)
  have u86 := (R u126 (R u94 (R u78 Z1546 78) 94) 126)
  have good : Claims4 f s23557 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4852,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z1389 u83 83) u92 92),(R (R Z5519 u93 93) u96 96),(R (R Z1389 u83 83) u92 92),(R (R Z1389 u83 83) u92 92)⟩,⟨(R u57 Z2521 57),Z7021,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3653⟩,⟨⟨(R u7 Z343 7),(R (R Z5252 u86 86) u100 100),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1760 u100 100),(R Z5637 u96 96),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2842,(R (R Z7447 u28 28) u92 92),Z2842,Z2842⟩,Z3830⟩,⟨⟨(R u78 Z632 78),(R (R Z5353 u90 90) u100 100),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u7 Z1987 7),Z5750,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u57 Z3033 57),(R Z4303 u90 90)⟩,⟨⟨Z1023,(R Z5424 u93 93),Z1023,Z1023⟩,⟨Z2207,Z5850,Z2207,Z2207⟩,Z3443,Z4688⟩⟩,⟨⟨⟨Z35,Z4878,Z35,Z35⟩,⟨Z1563,(R (R Z5558 u93 93) u107 107),Z1563,Z1563⟩,⟨(R (R Z2586 u52 52) u54 54),(R Z7189 u83 83),(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩,Z3696⟩,⟨⟨(R u65 Z422 65),(R Z5271 u86 86),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1819,(R Z5658 u100 100),Z1819,Z1819⟩,⟨Z2866,(R (R (R Z7590 u28 28) u83 83) u92 92),Z2866,Z2866⟩,Z3868⟩,⟨⟨(R u7 Z719 7),(R Z5372 u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u71 Z2023 71),Z5777,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3231,(R Z4399 u93 93)⟩,⟨⟨Z1088,(R Z5452 u100 100),Z1088,Z1088⟩,⟨Z2313,Z5869,Z2313,Z2313⟩,Z3519,(R Z4783 u86 86)⟩⟩,⟨⟨⟨(R (R u68 (R Z189 u67 67) 68) u100 100),Z4903,(R (R u68 (R Z189 u67 67) 68) u100 100),(R (R u68 (R Z189 u67 67) 68) u100 100)⟩,⟨Z1659,(R Z5586 u93 93),Z1659,Z1659⟩,⟨(R u116 Z2697 116),(R Z7294 u83 83),(R u116 Z2697 116),(R u116 Z2697 116)⟩,Z3750⟩,⟨⟨(R u78 Z479 78),(R Z5291 u86 86),(R u78 Z479 78),(R u78 Z479 78)⟩,⟨Z1900,(R Z5681 u100 100),Z1900,Z1900⟩,⟨(R (R (R Z2928 u88 88) u118 118) u128 128),(R (R (R Z7690 u28 28) u88 88) u92 92),(R (R (R Z2928 u88 88) u118 118) u128 128),(R (R (R Z2928 u88 88) u118 118) u128 128)⟩,(R Z3995 u93 93)⟩,⟨⟨Z764,(R (R Z5388 u90 90) u107 107),Z764,Z764⟩,⟨Z2070,(R Z5795 u107 107),Z2070,Z2070⟩,Z3321,(R Z4461 u96 96)⟩,⟨⟨(R u71 Z1169 71),(R Z5479 u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2407,Z6916,Z2407,Z2407⟩,Z3566,Z4806⟩⟩,⟨⟨⟨(R u7 Z317 7),(R (R (R Z5223 u86 86) u93 93) u100 100),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1715,(R Z5612 u96 96),Z1715,Z1715⟩,⟨Z2758,(R (R Z7356 u28 28) u92 92),Z2758,Z2758⟩,Z3784⟩,⟨⟨(R (R Z544 u67 67) u107 107),(R Z5326 u90 90),(R (R Z544 u67 67) u107 107),(R (R Z544 u67 67) u107 107)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5702 u100 100),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u121 Z2962 121),(R (R Z7751 u28 28) u92 92),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4248 u86 86)⟩,⟨⟨(R u1 Z817 1),(R Z5404 u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u121 Z2117 121),Z5822,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3382,(R Z4611 u107 107)⟩,⟨⟨(R u57 Z1248 57),Z5499,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2451,(R (R (R Z6982 u28 28) u88 88) u92 92),Z2451,Z2451⟩,Z3613,(R (R Z4826 u96 96) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4857,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5526 u93 93) u100 100),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u121 Z2538 121),(R (R (R Z7085 u28 28) u82 82) u92 92),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3661⟩,⟨⟨(R u71 Z364 71),(R (R Z5256 u86 86) u100 100),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1767,(R Z5641 u96 96),Z1767,Z1767⟩,⟨Z2851,(R (R (R Z7502 u28 28) u82 82) u92 92),Z2851,Z2851⟩,Z3837⟩,⟨⟨(R u94 (R u78 Z681 78) 94),(R (R Z5357 u90 90) u100 100),(R u94 (R u78 Z681 78) 94),(R u94 (R u78 Z681 78) 94)⟩,⟨(R u7 Z1995 7),(R Z5758 u107 107),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u121 Z3048 121),Z4356⟩,⟨⟨Z1032,(R Z5432 u96 96),Z1032,Z1032⟩,⟨(R Z2213 u44 44),Z5854,(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3469,Z4724⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4883,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1597,(R Z5565 u93 93),Z1597,Z1597⟩,⟨Z2626,(R (R Z7204 u82 82) u88 88),Z2626,Z2626⟩,Z3712⟩,⟨⟨(R u65 Z430 65),(R Z5276 u86 86),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R Z1844 u4 4) u44 44) u52 52),(R Z5665 u100 100),(R (R (R Z1844 u4 4) u44 44) u52 52),(R (R (R Z1844 u4 4) u44 44) u52 52)⟩,⟨Z2873,(R (R (R Z7596 u28 28) u83 83) u92 92),Z2873,Z2873⟩,Z3876⟩,⟨⟨(R u7 Z725 7),(R Z5376 u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z2036,Z5781,Z2036,Z2036⟩,(R (R Z3235 u61 61) u64 64),(R Z4413 u93 93)⟩,⟨⟨(R (R Z1102 u30 30) u54 54),Z5463,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2332,Z6213,Z2332,Z2332⟩,Z3527,(R (R Z4790 u90 90) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5200 u86 86) u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u65 Z1689 65),(R (R Z5590 u96 96) u100 100),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u116 (R u84 Z2705 84) 116),(R (R (R Z7310 u28 28) u82 82) u92 92),(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩,Z3756⟩,⟨⟨Z496,(R Z5298 u86 86),Z496,Z496⟩,⟨Z1911,(R Z5686 u100 100),Z1911,Z1911⟩,⟨(R u57 Z2937 57),(R (R Z7733 u28 28) u92 92),(R u57 Z2937 57),(R u57 Z2937 57)⟩,(R (R Z4191 u86 86) u90 90)⟩,⟨⟨Z778,(R Z5392 u90 90),Z778,Z778⟩,⟨(R Z2077 u100 100),(R Z5801 u107 107),(R Z2077 u100 100),(R Z2077 u100 100)⟩,Z3328,(R (R Z4479 u100 100) u107 107)⟩,⟨⟨Z1191,Z5484,Z1191,Z1191⟩,⟨Z2423,Z6925,Z2423,Z2423⟩,Z3574,Z4811⟩⟩,⟨⟨⟨(R u71 Z322 71),(R (R Z5233 u86 86) u93 93),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1726,(R (R Z5619 u96 96) u107 107),Z1726,Z1726⟩,⟨(R (R Z2767 u118 118) u125 125),Z7369,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,Z3801⟩,⟨⟨(R (R (R Z572 u4 4) u28 28) u44 44),(R (R Z5334 u90 90) u93 93),(R (R (R Z572 u4 4) u28 28) u44 44),(R (R (R Z572 u4 4) u28 28) u44 44)⟩,⟨Z1954,(R Z5707 u100 100),Z1954,Z1954⟩,⟨(R u62 (R u57 Z2970 57) 62),(R (R Z7762 u28 28) u92 92),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R (R Z4267 u90 90) u100 100)⟩,⟨⟨(R u65 Z854 65),(R Z5409 u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z2131 u107 107),Z5827,(R Z2131 u107 107),(R Z2131 u107 107)⟩,Z3388,Z4624⟩,⟨⟨(R (R Z1282 u90 90) u93 93),Z5503,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2463,(R (R Z6993 u28 28) u92 92),Z2463,Z2463⟩,Z3617,(R Z4835 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4865,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1553,(R (R Z5531 u93 93) u100 100),Z1553,Z1553⟩,⟨(R u121 Z2548 121),(R (R Z7129 u28 28) u92 92),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3672⟩,⟨⟨(R u1 Z389 1),(R Z5261 u86 86),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1773,(R Z5646 u96 96),Z1773,Z1773⟩,⟨Z2855,(R (R (R Z7523 u28 28) u82 82) u92 92),Z2855,Z2855⟩,Z3854⟩,⟨⟨(R u94 (R u78 Z695 78) 94),(R (R Z5361 u90 90) u100 100),(R u94 (R u78 Z695 78) 94),(R u94 (R u78 Z695 78) 94)⟩,⟨(R u71 Z2010 71),Z5765,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3071,Z4367⟩,⟨⟨Z1062,(R Z5436 u96 96),Z1062,Z1062⟩,⟨(R u108 Z2284 108),Z5858,(R u108 Z2284 108),(R u108 Z2284 108)⟩,Z3475,(R Z4774 u86 86)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4889,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R (R Z1602 u93 93) u96 96),(R Z5571 u93 93),(R (R Z1602 u93 93) u96 96),(R (R Z1602 u93 93) u96 96)⟩,⟨(R Z2637 u52 52),(R (R Z7228 u28 28) u92 92),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3718⟩,⟨⟨Z450,(R (R Z5282 u86 86) u107 107),Z450,Z450⟩,⟨Z1876,(R Z5669 u100 100),Z1876,Z1876⟩,⟨Z2877,(R (R (R Z7633 u28 28) u88 88) u92 92),Z2877,Z2877⟩,Z3880⟩,⟨⟨(R u71 Z740 71),(R Z5380 u90 90),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z2047,Z5785,Z2047,Z2047⟩,Z3257,(R (R Z4421 u96 96) u100 100)⟩,⟨⟨(R u7 Z1137 7),Z5470,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2342 u110 110) u125 125),Z6473,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3534,(R Z4794 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5208 u86 86) u93 93),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u65 Z1698 65),(R (R Z5594 u96 96) u100 100),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2719,(R Z7327 u83 83),Z2719,Z2719⟩,Z3762⟩,⟨⟨Z503,(R Z5308 u86 86),Z503,Z503⟩,⟨Z1921,(R Z5691 u100 100),Z1921,Z1921⟩,⟨(R u57 Z2945 57),(R (R Z7740 u28 28) u92 92),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z4207 u86 86) u100 100)⟩,⟨⟨Z783,(R Z5396 u90 90),Z783,Z783⟩,⟨(R Z2081 u100 100),(R Z5806 u107 107),(R Z2081 u100 100),(R Z2081 u100 100)⟩,Z3339,Z4545⟩,⟨⟨Z1202,Z5488,Z1202,Z1202⟩,⟨Z2431,(R (R Z6936 u28 28) u92 92),Z2431,Z2431⟩,Z3589,(R Z4816 u93 93)⟩⟩,⟨⟨⟨(R u71 Z331 71),(R (R (R Z5238 u86 86) u96 96) u107 107),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1743,(R Z5626 u96 96),Z1743,Z1743⟩,⟨Z2825,(R (R (R Z7401 u28 28) u82 82) u92 92),Z2825,Z2825⟩,Z3809⟩,⟨⟨(R u68 Z583 68),(R (R Z5342 u90 90) u96 96),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R Z1973 u118 118),Z5730,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u57 Z3019 57),Z7816,(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R (R Z4279 u90 90) u107 107)⟩,⟨⟨Z881,(R Z5414 u90 90),Z881,Z881⟩,⟨(R (R Z2159 u44 44) u46 46),Z5837,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,Z3415,Z4648⟩,⟨⟨(R Z1312 u28 28),Z5507,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u108 Z2485 108),(R (R Z7000 u28 28) u92 92),(R u108 Z2485 108),(R u108 Z2485 108)⟩,Z3632,(R Z4839 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4870 u107 107),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1557,(R Z5549 u93 93),Z1557,Z1557⟩,⟨Z2560,Z7173,Z2560,Z2560⟩,Z3690⟩,⟨⟨(R u1 Z402 1),(R Z5266 u86 86),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R (R Z1813 u67 67) u100 100) u107 107),(R Z5653 u100 100),(R (R (R Z1813 u67 67) u100 100) u107 107),(R (R (R Z1813 u67 67) u100 100) u107 107)⟩,⟨Z2862,(R (R (R Z7568 u28 28) u83 83) u92 92),Z2862,Z2862⟩,Z3861⟩,⟨⟨(R u7 Z710 7),(R Z5368 u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u71 Z2018 71),Z5771,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R Z4383 u93 93)⟩,⟨⟨(R (R Z1074 u86 86) u93 93),(R Z5441 u96 96),(R (R Z1074 u86 86) u93 93),(R (R Z1074 u86 86) u93 93)⟩,⟨(R u108 (R (R Z2292 u100 100) u107 107) 108),Z5862,(R u108 (R (R Z2292 u100 100) u107 107) 108),(R u108 (R (R Z2292 u100 100) u107 107) 108)⟩,Z3501,(R Z4778 u86 86)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4895,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5580 u93 93),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2647 116),(R (R Z7250 u28 28) u92 92),(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3733⟩,⟨⟨(R Z461 u14 14),(R Z5286 u86 86),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1894,(R (R Z5675 u100 100) u107 107),Z1894,Z1894⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R Z7649 u28 28) u92 92),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,Z3884⟩,⟨⟨(R u71 Z748 71),(R (R Z5384 u90 90) u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z2054,(R Z5789 u107 107),Z2054,Z2054⟩,(R (R Z3261 u125 125) u128 128),(R Z4439 u96 96)⟩,⟨⟨(R u7 Z1145 7),(R Z5475 u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2347 u125 125),Z6905,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3548,(R Z4798 u90 90)⟩⟩,⟨⟨⟨Z270,(R Z5218 u86 86),Z270,Z270⟩,⟨(R u65 Z1704 65),(R Z5606 u96 96),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7340,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3778⟩,⟨⟨Z525,(R Z5320 u90 90),Z525,Z525⟩,⟨Z1925,(R Z5696 u100 100),Z1925,Z1925⟩,⟨(R u121 Z2955 121),(R (R Z7745 u28 28) u92 92),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4219 u86 86) u107 107)⟩,⟨⟨(R u78 Z799 78),(R Z5400 u90 90),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u57 Z2089 57),(R Z5816 u107 107),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3375,Z4568⟩,⟨⟨Z1235,Z5494,Z1235,Z1235⟩,⟨Z2443,(R Z6962 u83 83),Z2443,Z2443⟩,Z3596,(R Z4821 u93 93)⟩⟩,⟨⟨⟨(R u7 Z336 7),(R (R Z5248 u86 86) u100 100),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1756,(R Z5631 u96 96),Z1756,Z1756⟩,⟨Z2830,(R Z7436 u88 88),Z2830,Z2830⟩,Z3826⟩,⟨⟨Z615,(R (R Z5348 u90 90) u96 96),Z615,Z615⟩,⟨Z1977,Z5740,Z1977,Z1977⟩,(R u57 Z3029 57),(R Z4295 u90 90)⟩,⟨⟨(R Z887 u20 20),(R (R Z5419 u93 93) u100 100),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u108 Z2177 108),Z5842,(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3427,Z4659⟩,⟨⟨(R Z1363 u28 28),(R (R Z5511 u93 93) u96 96),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2507,Z7008,Z2507,Z2507⟩,Z3642,(R Z4847 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4853,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z1391 u83 83) u92 92),(R (R Z5522 u93 93) u100 100),(R (R Z1391 u83 83) u92 92),(R (R Z1391 u83 83) u92 92)⟩,⟨(R u57 Z2522 57),Z7028,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3654⟩,⟨⟨(R u7 Z344 7),(R (R Z5253 u86 86) u100 100),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1761 u100 100),(R Z5638 u96 96),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2843,(R (R Z7448 u28 28) u92 92),Z2843,Z2843⟩,Z3832⟩,⟨⟨(R Z651 u93 93),(R (R (R Z5354 u90 90) u100 100) u107 107),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u7 Z1990 7),Z5752,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u57 Z3034 57),(R Z4307 u90 90)⟩,⟨⟨Z1024,(R Z5425 u93 93),Z1024,Z1024⟩,⟨Z2209,Z5851,Z2209,Z2209⟩,Z3446,Z4691⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4880,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1564,(R Z5559 u93 93),Z1564,Z1564⟩,⟨(R u116 Z2589 116),(R (R Z7192 u28 28) u92 92),(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3707⟩,⟨⟨(R u65 Z424 65),(R Z5272 u86 86),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1839 u44 44) u52 52),(R Z5660 u100 100),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨Z2868,(R (R (R Z7591 u28 28) u83 83) u92 92),Z2868,Z2868⟩,Z3873⟩,⟨⟨(R u7 Z720 7),(R (R Z5373 u90 90) u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z2030,Z5778,Z2030,Z2030⟩,(R (R Z3232 u61 61) u64 64),(R Z4403 u93 93)⟩,⟨⟨(R (R Z1098 u30 30) u54 54),(R Z5453 u100 100),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R (R Z2316 u46 46) u61 61),Z5871,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3521,(R (R Z4787 u90 90) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z5196 u86 86) u90 90) u100 100),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u1 Z1663 1),(R (R Z5587 u96 96) u100 100),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 (R u84 Z2699 84) 116),Z7295,(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩,Z3752⟩,⟨⟨(R u78 Z484 78),(R Z5295 u86 86),(R u78 Z484 78),(R u78 Z484 78)⟩,⟨Z1902,(R Z5683 u100 100),Z1902,Z1902⟩,⟨(R u57 Z2933 57),(R (R (R Z7692 u28 28) u88 88) u92 92),(R u57 Z2933 57),(R u57 Z2933 57)⟩,(R Z3999 u96 96)⟩,⟨⟨Z768,(R (R Z5389 u90 90) u107 107),Z768,Z768⟩,⟨Z2071,(R Z5796 u107 107),Z2071,Z2071⟩,Z3323,(R Z4464 u96 96)⟩,⟨⟨(R u71 Z1171 71),(R Z5480 u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2413,(R Z6919 u83 83),Z2413,Z2413⟩,Z3568,Z4807⟩⟩,⟨⟨⟨(R u71 Z318 71),(R (R Z5225 u86 86) u93 93),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1720,(R Z5615 u96 96),Z1720,Z1720⟩,⟨Z2761,(R (R Z7357 u28 28) u92 92),Z2761,Z2761⟩,Z3786⟩,⟨⟨(R (R Z545 u67 67) u107 107),(R (R (R Z5328 u90 90) u93 93) u100 100),(R (R Z545 u67 67) u107 107),(R (R Z545 u67 67) u107 107)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5703 u100 100),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u121 Z2963 121),(R (R Z7753 u28 28) u92 92),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4251 u86 86)⟩,⟨⟨(R u1 Z821 1),(R Z5406 u90 90),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u121 Z2119 121),Z5823,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3384,(R Z4613 u107 107)⟩,⟨⟨(R u57 Z1250 57),Z5500,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2452 u107 107),(R Z6987 u88 88),(R Z2452 u107 107),(R Z2452 u107 107)⟩,Z3614,(R Z4831 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4858,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5527 u93 93) u100 100),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u121 Z2541 121),(R (R (R Z7097 u28 28) u83 83) u92 92),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3663⟩,⟨⟨(R u71 (R u68 Z365 68) 71),(R (R Z5257 u86 86) u100 100),(R u71 (R u68 Z365 68) 71),(R u71 (R u68 Z365 68) 71)⟩,⟨Z1768,(R Z5642 u96 96),Z1768,Z1768⟩,⟨Z2852,(R Z7504 u82 82),Z2852,Z2852⟩,Z3839⟩,⟨⟨(R u78 Z683 78),(R (R Z5358 u90 90) u100 100),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u7 Z1996 7),(R Z5759 u107 107),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u121 Z3055 121),Z4361⟩,⟨⟨Z1041,(R Z5433 u96 96),Z1041,Z1041⟩,⟨(R Z2214 u44 44),Z5855,(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3470,Z4727⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4884,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1598,(R Z5566 u93 93),Z1598,Z1598⟩,⟨Z2632,(R (R (R Z7205 u28 28) u82 82) u92 92),Z2632,Z2632⟩,Z3713⟩,⟨⟨(R u65 Z431 65),(R (R Z5277 u86 86) u107 107),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1871,(R Z5666 u100 100),Z1871,Z1871⟩,⟨Z2874,(R Z7605 u83 83),Z2874,Z2874⟩,Z3877⟩,⟨⟨(R u71 Z733 71),(R Z5377 u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z2041,Z5782,Z2041,Z2041⟩,Z3254,(R Z4415 u93 93)⟩,⟨⟨Z1129,(R Z5464 u107 107),Z1129,Z1129⟩,⟨Z2334,Z6245,Z2334,Z2334⟩,Z3528,(R Z4791 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5201 u86 86) u90 90),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u65 Z1692 65),(R (R Z5591 u96 96) u100 100),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 (R u84 Z2707 84) 116),(R (R Z7321 u83 83) u88 88),(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩,Z3758⟩,⟨⟨Z497,(R Z5301 u86 86),Z497,Z497⟩,⟨Z1914,(R Z5687 u100 100),Z1914,Z1914⟩,⟨(R u57 Z2939 57),(R (R Z7734 u28 28) u92 92),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z4199 u86 86) u93 93)⟩,⟨⟨(R Z779 u14 14),(R Z5393 u90 90),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R Z2078 u100 100),(R Z5802 u107 107),(R Z2078 u100 100),(R Z2078 u100 100)⟩,Z3331,(R Z4508 u100 100)⟩,⟨⟨Z1196,Z5485,Z1196,Z1196⟩,⟨Z2425,Z6929,Z2425,Z2425⟩,Z3575,Z4812⟩⟩,⟨⟨⟨(R u71 Z325 71),(R (R Z5234 u86 86) u93 93),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1729,(R (R Z5623 u96 96) u107 107),Z1729,Z1729⟩,⟨(R (R Z2769 u118 118) u125 125),Z7380,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,Z3803⟩,⟨⟨(R u108 Z576 108),(R (R Z5336 u90 90) u93 93),(R u108 Z576 108),(R u108 Z576 108)⟩,⟨Z1957,Z5712,Z1957,Z1957⟩,⟨(R u62 (R u57 Z2971 57) 62),(R (R Z7767 u28 28) u92 92),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R Z4271 u90 90)⟩,⟨⟨(R u65 Z856 65),(R Z5410 u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z2136,Z5831,Z2136,Z2136⟩,Z3390,Z4640⟩,⟨⟨Z1296,Z5504,Z1296,Z1296⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R Z6994 u28 28) u92 92),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3618,(R Z4836 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4866,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1554,(R Z5540 u93 93),Z1554,Z1554⟩,⟨(R u121 Z2550 121),(R (R Z7130 u28 28) u92 92),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3675⟩,⟨⟨(R u1 Z392 1),(R Z5262 u86 86),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1782,(R Z5648 u96 96),Z1782,Z1782⟩,⟨Z2856,(R (R (R Z7524 u28 28) u82 82) u92 92),Z2856,Z2856⟩,Z3858⟩,⟨⟨(R (R u78 Z700 78) u110 110),(R (R Z5362 u90 90) u100 100),(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨(R u71 Z2012 71),Z5766,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R Z4371 u93 93) u96 96)⟩,⟨⟨(R (R Z1070 u86 86) u93 93),(R Z5437 u96 96),(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨(R u108 Z2287 108),Z5859,(R u108 Z2287 108),(R u108 Z2287 108)⟩,Z3491,(R (R Z4775 u86 86) u107 107)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4891,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1603 u93 93) u96 96),(R Z5575 u93 93),(R (R Z1603 u93 93) u96 96),(R (R Z1603 u93 93) u96 96)⟩,⟨(R u116 Z2640 116),(R (R (R Z7238 u28 28) u88 88) u92 92),(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3719⟩,⟨⟨Z454,(R (R Z5283 u86 86) u107 107),Z454,Z454⟩,⟨Z1879,(R Z5670 u100 100),Z1879,Z1879⟩,⟨Z2878,(R (R Z7645 u28 28) u92 92),Z2878,Z2878⟩,Z3881⟩,⟨⟨(R u71 Z742 71),(R Z5381 u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z2049,Z5786,Z2049,Z2049⟩,(R (R Z3258 u125 125) u128 128),(R (R Z4423 u96 96) u100 100)⟩,⟨⟨(R u7 Z1139 7),Z5471,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2344 u110 110) u125 125),Z6633,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3545,(R Z4795 u90 90)⟩⟩,⟨⟨⟨Z247,(R (R Z5209 u86 86) u96 96),Z247,Z247⟩,⟨(R u65 Z1700 65),(R (R Z5595 u96 96) u100 100),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2731,(R Z7329 u83 83),Z2731,Z2731⟩,Z3763⟩,⟨⟨Z512,(R Z5310 u86 86),Z512,Z512⟩,⟨Z1922,(R Z5693 u100 100),Z1922,Z1922⟩,⟨(R u57 Z2946 57),(R (R Z7741 u28 28) u92 92),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4211 u86 86)⟩,⟨⟨(R u78 Z788 78),(R Z5397 u90 90),(R u78 Z788 78),(R u78 Z788 78)⟩,⟨(R Z2082 u100 100),(R Z5809 u107 107),(R Z2082 u100 100),(R Z2082 u100 100)⟩,Z3341,Z4561⟩,⟨⟨(R Z1203 u20 20),Z5489,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2435,Z6938,Z2435,Z2435⟩,Z3591,(R (R Z4817 u93 93) u107 107)⟩⟩,⟨⟨⟨(R u71 Z332 71),(R (R Z5245 u86 86) u96 96),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1744,(R Z5627 u96 96),Z1744,Z1744⟩,⟨Z2826,(R (R (R Z7413 u28 28) u83 83) u92 92),Z2826,Z2826⟩,Z3823⟩,⟨⟨(R u108 (R u68 Z587 68) 108),(R (R (R Z5343 u90 90) u96 96) u107 107),(R u108 (R u68 Z587 68) 108),(R u108 (R u68 Z587 68) 108)⟩,⟨(R (R Z1974 u110 110) u118 118),Z5735,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R u57 Z3020 57),Z7824,(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4283 u90 90)⟩,⟨⟨Z882,(R Z5415 u90 90),Z882,Z882⟩,⟨(R Z2161 u46 46),Z5838,(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3422,Z4649⟩,⟨⟨(R (R Z1314 u28 28) u30 30),Z5508,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u108 Z2487 108),Z7002,(R u108 Z2487 108),(R u108 Z2487 108)⟩,Z3633,(R Z4842 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4873 u107 107),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1558,(R Z5550 u93 93),Z1558,Z1558⟩,⟨(R (R Z2581 u52 52) u54 54),(R Z7175 u83 83),(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩,Z3691⟩,⟨⟨(R u65 Z415 65),(R (R Z5268 u86 86) u107 107),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R Z1815 u67 67) u100 100) u107 107),(R (R Z5654 u100 100) u107 107),(R (R (R Z1815 u67 67) u100 100) u107 107),(R (R (R Z1815 u67 67) u100 100) u107 107)⟩,⟨Z2863,(R (R (R (R Z7578 u28 28) u83 83) u88 88) u92 92),Z2863,Z2863⟩,Z3862⟩,⟨⟨(R u7 Z713 7),(R Z5369 u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u71 Z2019 71),Z5772,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u116 (R u108 Z3105 108) 116),(R (R Z4387 u93 93) u107 107)⟩,⟨⟨Z1077,(R Z5448 u100 100),Z1077,Z1077⟩,⟨(R u108 (R (R Z2293 u100 100) u107 107) 108),Z5864,(R u108 (R (R Z2293 u100 100) u107 107) 108),(R u108 (R (R Z2293 u100 100) u107 107) 108)⟩,Z3503,(R Z4779 u86 86)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4897,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5582 u93 93),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2665 u83 83),(R (R Z7252 u28 28) u92 92),(R Z2665 u83 83),(R Z2665 u83 83)⟩,Z3735⟩,⟨⟨(R Z462 u14 14),(R Z5287 u86 86),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1897,(R (R Z5677 u100 100) u107 107),Z1897,Z1897⟩,⟨(R (R Z2902 u54 54) u64 64),(R (R Z7651 u28 28) u92 92),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩,Z3885⟩,⟨⟨(R u71 Z749 71),(R (R Z5385 u90 90) u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z2055,(R Z5790 u107 107),Z2055,Z2055⟩,(R Z3263 u125 125),(R Z4440 u96 96)⟩,⟨⟨(R u7 Z1146 7),(R Z5476 u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2401,(R Z6906 u88 88),Z2401,Z2401⟩,Z3550,(R Z4799 u93 93)⟩⟩,⟨⟨⟨(R u78 Z288 78),(R Z5220 u86 86),(R u78 Z288 78),(R u78 Z288 78)⟩,⟨Z1706,(R Z5607 u96 96),Z1706,Z1706⟩,⟨(R (R Z2743 u54 54) u61 61),Z7342,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3780⟩,⟨⟨(R Z540 u67 67),(R Z5322 u90 90),(R Z540 u67 67),(R Z540 u67 67)⟩,⟨Z1928,(R Z5697 u100 100),Z1928,Z1928⟩,⟨(R u121 Z2956 121),(R (R Z7747 u28 28) u92 92),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4223 u86 86)⟩,⟨⟨Z802,(R Z5401 u90 90),Z802,Z802⟩,⟨(R u57 Z2095 57),Z5818,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3376,Z4581⟩,⟨⟨(R u57 Z1239 57),Z5496,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2448 u107 107),(R Z6963 u83 83),(R Z2448 u107 107),(R Z2448 u107 107)⟩,Z3606,(R Z4823 u93 93)⟩⟩,⟨⟨⟨(R u7 Z337 7),(R (R (R Z5249 u86 86) u100 100) u107 107),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1757,(R Z5632 u96 96),Z1757,Z1757⟩,⟨Z2831,(R (R Z7444 u28 28) u92 92),Z2831,Z2831⟩,Z3827⟩,⟨⟨(R Z620 u14 14),(R (R Z5350 u90 90) u96 96),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R u7 Z1981 7),Z5741,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u57 Z3030 57),(R Z4297 u90 90)⟩,⟨⟨Z932,(R Z5420 u93 93),Z932,Z932⟩,⟨(R (R Z2187 u110 110) u122 122),Z5844,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,Z3428,Z4663⟩,⟨⟨(R Z1364 u28 28),(R (R (R Z5512 u93 93) u96 96) u107 107),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u57 Z2509 57),Z7009,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3644,(R Z4848 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4854,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z1392 u83 83) u92 92),(R (R (R Z5523 u93 93) u100 100) u107 107),(R (R Z1392 u83 83) u92 92),(R (R Z1392 u83 83) u92 92)⟩,⟨(R u57 Z2525 57),Z7035,(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3656⟩,⟨⟨(R u71 (R u68 Z361 68) 71),(R (R Z5254 u86 86) u100 100),(R u71 (R u68 Z361 68) 71),(R u71 (R u68 Z361 68) 71)⟩,⟨(R Z1762 u100 100),(R Z5639 u96 96),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2849,(R (R Z7452 u28 28) u92 92),Z2849,Z2849⟩,Z3833⟩,⟨⟨(R u78 Z679 78),(R (R Z5355 u90 90) u100 100),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u7 Z1992 7),(R Z5754 u107 107),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u121 Z3045 121),(R Z4308 u90 90)⟩,⟨⟨Z1025,(R Z5429 u93 93),Z1025,Z1025⟩,⟨(R Z2210 u44 44),Z5852,(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3447,Z4719⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4881,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1566,(R Z5563 u93 93),Z1566,Z1566⟩,⟨(R (R (R Z2611 u82 82) u118 118) u122 122),Z7193,(R (R (R Z2611 u82 82) u118 118) u122 122),(R (R (R Z2611 u82 82) u118 118) u122 122)⟩,Z3708⟩,⟨⟨(R u65 Z427 65),(R Z5274 u86 86),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R Z1842 u4 4) u44 44) u52 52),(R Z5661 u100 100),(R (R (R Z1842 u4 4) u44 44) u52 52),(R (R (R Z1842 u4 4) u44 44) u52 52)⟩,⟨Z2869,(R (R (R Z7592 u28 28) u83 83) u92 92),Z2869,Z2869⟩,Z3874⟩,⟨⟨(R u7 Z722 7),(R Z5374 u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z2031,Z5779,Z2031,Z2031⟩,(R (R Z3233 u61 61) u64 64),(R Z4407 u93 93)⟩,⟨⟨(R (R Z1100 u30 30) u54 54),Z5460,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R (R Z2318 u46 46) u61 61),Z5872,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3522,(R Z4788 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5197 u86 86) u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u1 Z1666 1),(R (R Z5588 u96 96) u100 100),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 (R u84 Z2701 84) 116),(R (R Z7297 u28 28) u92 92),(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩,Z3753⟩,⟨⟨(R Z490 u90 90),(R Z5296 u86 86),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1903,(R Z5684 u100 100),Z1903,Z1903⟩,⟨(R u57 Z2935 57),(R (R (R Z7696 u28 28) u88 88) u92 92),(R u57 Z2935 57),(R u57 Z2935 57)⟩,Z4027⟩,⟨⟨Z775,(R Z5390 u90 90),Z775,Z775⟩,⟨Z2072,(R Z5799 u107 107),Z2072,Z2072⟩,Z3325,(R Z4467 u96 96)⟩,⟨⟨(R u71 Z1175 71),Z5481,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2418,Z6920,Z2418,Z2418⟩,Z3570,Z4808⟩⟩,⟨⟨⟨(R u71 Z320 71),(R (R Z5227 u86 86) u93 93),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1723,(R Z5616 u96 96),Z1723,Z1723⟩,⟨Z2764,(R (R Z7359 u28 28) u92 92),Z2764,Z2764⟩,Z3787⟩,⟨⟨Z546,(R (R Z5332 u90 90) u93 93),Z546,Z546⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5705 u100 100),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z7754 u28 28) u92 92),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,(R (R Z4259 u90 90) u93 93)⟩,⟨⟨(R u1 Z823 1),(R Z5407 u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u121 Z2126 121),Z5825,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3385,(R Z4615 u107 107)⟩,⟨⟨(R u121 Z1276 121),Z5501,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2453 u107 107),(R Z6989 u88 88),(R Z2453 u107 107),(R Z2453 u107 107)⟩,Z3615,(R Z4832 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4862,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z5529 u93 93) u100 100),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u121 Z2542 121),(R (R (R Z7118 u28 28) u88 88) u92 92),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3665⟩,⟨⟨(R u71 (R u68 Z367 68) 71),(R Z5258 u86 86),(R u71 (R u68 Z367 68) 71),(R u71 (R u68 Z367 68) 71)⟩,⟨Z1770,(R Z5644 u96 96),Z1770,Z1770⟩,⟨Z2853,(R (R (R (R Z7512 u28 28) u82 82) u88 88) u92 92),Z2853,Z2853⟩,Z3840⟩,⟨⟨(R u94 (R u78 Z686 78) 94),(R (R Z5359 u90 90) u100 100),(R u94 (R u78 Z686 78) 94),(R u94 (R u78 Z686 78) 94)⟩,⟨(R u7 Z1997 7),(R Z5760 u107 107),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u121 Z3057 121),Z4363⟩,⟨⟨Z1044,(R (R Z5434 u96 96) u107 107),Z1044,Z1044⟩,⟨(R u108 Z2280 108),Z5856,(R u108 Z2280 108),(R u108 Z2280 108)⟩,Z3471,(R (R Z4772 u86 86) u100 100)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4886,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R (R Z1600 u93 93) u96 96),(R Z5567 u93 93),(R (R Z1600 u93 93) u96 96),(R (R Z1600 u93 93) u96 96)⟩,⟨(R Z2634 u52 52),(R (R (R Z7217 u28 28) u83 83) u92 92),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3715⟩,⟨⟨Z440,(R (R Z5278 u86 86) u107 107),Z440,Z440⟩,⟨Z1873,(R Z5667 u100 100),Z1873,Z1873⟩,⟨Z2875,(R Z7609 u83 83),Z2875,Z2875⟩,Z3878⟩,⟨⟨(R u71 Z736 71),(R Z5378 u90 90),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z2042,Z5783,Z2042,Z2042⟩,Z3255,(R Z4416 u93 93)⟩,⟨⟨(R u7 Z1132 7),Z5468,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2336,(R (R (R Z6409 u28 28) u83 83) u92 92),Z2336,Z2336⟩,Z3530,(R Z4792 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5204 u86 86) u90 90),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u65 Z1694 65),(R (R Z5592 u96 96) u100 100),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 (R u84 Z2710 84) 116),(R (R (R Z7322 u28 28) u83 83) u92 92),(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩,Z3759⟩,⟨⟨Z499,(R Z5303 u86 86),Z499,Z499⟩,⟨Z1919,(R Z5688 u100 100),Z1919,Z1919⟩,⟨(R u57 Z2940 57),(R (R Z7736 u28 28) u92 92),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R Z4203 u86 86) u96 96)⟩,⟨⟨(R Z780 u14 14),(R Z5394 u90 90),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R Z2079 u100 100),(R Z5804 u107 107),(R Z2079 u100 100),(R Z2079 u100 100)⟩,Z3333,Z4528⟩,⟨⟨Z1197,Z5486,Z1197,Z1197⟩,⟨Z2427,Z6931,Z2427,Z2427⟩,Z3578,(R (R Z4813 u93 93) u96 96)⟩⟩,⟨⟨⟨(R u71 Z326 71),(R (R (R Z5235 u86 86) u96 96) u100 100),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1734,(R (R Z5624 u96 96) u107 107),Z1734,Z1734⟩,⟨(R (R Z2770 u118 118) u125 125),Z7389,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,Z3805⟩,⟨⟨(R u68 Z577 68),(R (R Z5338 u90 90) u93 93),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1963,Z5715,Z1963,Z1963⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7800,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,(R Z4275 u90 90)⟩,⟨⟨Z869,(R Z5412 u90 90),Z869,Z869⟩,⟨Z2145,Z5833,Z2145,Z2145⟩,Z3412,Z4644⟩,⟨⟨(R (R Z1310 u28 28) u30 30),Z5505,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R Z6995 u28 28) u92 92),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3619,(R Z4837 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4868 u107 107),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1555,(R Z5541 u93 93),Z1555,Z1555⟩,⟨(R u121 Z2551 121),(R (R Z7132 u28 28) u92 92),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3677⟩,⟨⟨(R u1 Z396 1),(R Z5263 u86 86),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1787,(R Z5650 u96 96),Z1787,Z1787⟩,⟨Z2859,(R (R (R Z7526 u28 28) u82 82) u92 92),Z2859,Z2859⟩,Z3859⟩,⟨⟨Z705,(R Z5366 u90 90),Z705,Z705⟩,⟨(R u71 Z2013 71),Z5767,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R Z4375 u93 93) u100 100)⟩,⟨⟨(R Z1072 u86 86),(R Z5438 u96 96),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u108 (R (R Z2289 u100 100) u107 107) 108),Z5860,(R u108 (R (R Z2289 u100 100) u107 107) 108),(R u108 (R (R Z2289 u100 100) u107 107) 108)⟩,Z3495,(R Z4776 u86 86)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4892,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1604 u96 96),(R Z5576 u93 93),(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R u116 Z2644 116),(R (R Z7248 u28 28) u92 92),(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3722⟩,⟨⟨Z456,(R (R Z5284 u86 86) u107 107),Z456,Z456⟩,⟨Z1885,(R (R Z5673 u100 100) u107 107),Z1885,Z1885⟩,⟨Z2888,(R (R Z7646 u28 28) u92 92),Z2888,Z2888⟩,Z3882⟩,⟨⟨(R u71 Z745 71),(R (R Z5382 u90 90) u107 107),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z2052,Z5787,Z2052,Z2052⟩,(R (R Z3259 u125 125) u128 128),(R Z4427 u96 96)⟩,⟨⟨(R u7 Z1141 7),Z5472,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2345 u110 110) u125 125),(R (R Z6891 u28 28) u92 92),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3546,(R Z4796 u90 90)⟩⟩,⟨⟨⟨(R Z268 u14 14),(R Z5211 u86 86),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u65 Z1701 65),(R (R Z5596 u96 96) u100 100),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2735,(R (R Z7333 u28 28) u92 92),Z2735,Z2735⟩,Z3775⟩,⟨⟨Z514,(R Z5312 u86 86),Z514,Z514⟩,⟨Z1923,(R Z5694 u100 100),Z1923,Z1923⟩,⟨(R u57 Z2947 57),(R (R Z7742 u28 28) u92 92),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4215 u86 86)⟩,⟨⟨Z791,(R Z5398 u90 90),Z791,Z791⟩,⟨Z2083,(R Z5812 u107 107),Z2083,Z2083⟩,Z3372,Z4563⟩,⟨⟨(R Z1205 u20 20),Z5492,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2437,(R (R (R Z6949 u28 28) u82 82) u92 92),Z2437,Z2437⟩,Z3593,(R Z4819 u93 93)⟩⟩,⟨⟨⟨(R u71 (R Z333 u67 67) 71),(R (R Z5246 u86 86) u96 96),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨Z1746,(R Z5629 u96 96),Z1746,Z1746⟩,⟨Z2827,(R (R Z7424 u28 28) u92 92),Z2827,Z2827⟩,Z3824⟩,⟨⟨(R u108 (R u68 Z590 68) 108),(R (R Z5346 u90 90) u96 96),(R u108 (R u68 Z590 68) 108),(R u108 (R u68 Z590 68) 108)⟩,⟨(R (R Z1975 u110 110) u118 118),Z5736,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R u57 Z3021 57),Z7834,(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4288 u90 90)⟩,⟨⟨Z884,(R Z5416 u90 90),Z884,Z884⟩,⟨(R (R Z2162 u44 44) u46 46),Z5840,(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,Z3424,Z4651⟩,⟨⟨Z1341,(R (R (R Z5509 u93 93) u96 96) u100 100),Z1341,Z1341⟩,⟨(R u108 Z2498 108),Z7004,(R u108 Z2498 108),(R u108 Z2498 108)⟩,Z3635,(R Z4843 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4875 u107 107),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1559,(R (R Z5552 u93 93) u107 107),Z1559,Z1559⟩,⟨(R (R Z2582 u52 52) u54 54),(R (R Z7178 u28 28) u92 92),(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩,Z3692⟩,⟨⟨(R u65 Z418 65),(R Z5269 u86 86),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1816 u67 67) u100 100) u107 107),(R Z5656 u100 100),(R (R (R Z1816 u67 67) u100 100) u107 107),(R (R (R Z1816 u67 67) u100 100) u107 107)⟩,⟨Z2864,(R (R (R Z7588 u28 28) u83 83) u92 92),Z2864,Z2864⟩,Z3864⟩,⟨⟨(R u7 Z714 7),(R Z5370 u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u71 Z2021 71),Z5774,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R Z4391 u93 93)⟩,⟨⟨Z1079,(R Z5449 u100 100),Z1079,Z1079⟩,⟨Z2295,Z5866,Z2295,Z2295⟩,Z3505,(R Z4781 u86 86)⟩⟩,⟨⟨⟨(R u84 (R u68 Z181 68) 84),Z4899,(R u84 (R u68 Z181 68) 84),(R u84 (R u68 Z181 68) 84)⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5584 u93 93),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u116 Z2694 116),(R (R Z7254 u28 28) u92 92),(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3737⟩,⟨⟨(R u78 Z467 78),(R Z5289 u86 86),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1898,(R (R Z5678 u100 100) u107 107),Z1898,Z1898⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z7688 u28 28) u88 88) u92 92),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,Z3886⟩,⟨⟨(R u71 Z751 71),(R (R Z5386 u90 90) u107 107),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z2058,(R Z5793 u107 107),Z2058,Z2058⟩,Z3317,(R Z4443 u96 96)⟩,⟨⟨(R u7 Z1148 7),(R Z5477 u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2402,(R (R Z6907 u28 28) u92 92),Z2402,Z2402⟩,Z3563,(R Z4800 u96 96)⟩⟩,⟨⟨⟨(R u78 Z291 78),(R Z5221 u86 86),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1712,(R Z5610 u96 96),Z1712,Z1712⟩,⟨(R (R Z2744 u54 54) u61 61),(R (R (R Z7343 u28 28) u88 88) u92 92),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3782⟩,⟨⟨(R (R Z541 u67 67) u107 107),(R Z5323 u90 90),(R (R Z541 u67 67) u107 107),(R (R Z541 u67 67) u107 107)⟩,⟨Z1931,(R Z5700 u100 100),Z1931,Z1931⟩,⟨(R u121 Z2957 121),(R (R Z7748 u28 28) u92 92),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4227 u86 86)⟩,⟨⟨(R Z809 u96 96),(R Z5402 u90 90),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R u57 Z2097 57),Z5820,(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3378,(R Z4591 u107 107)⟩,⟨⟨(R u57 Z1242 57),Z5497,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2449 u107 107),(R Z6968 u83 83),(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3609,(R Z4824 u93 93)⟩⟩,⟨⟨⟨(R u7 Z338 7),(R (R Z5250 u86 86) u100 100),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1758,(R Z5633 u96 96),Z1758,Z1758⟩,⟨Z2832,(R (R Z7445 u28 28) u92 92),Z2832,Z2832⟩,Z3828⟩,⟨⟨(R Z621 u14 14),(R (R Z5351 u90 90) u96 96),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u7 Z1984 7),Z5742,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u57 Z3031 57),(R Z4299 u90 90)⟩,⟨⟨(R Z938 u20 20),(R Z5421 u93 93),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2202,Z5846,Z2202,Z2202⟩,Z3433,Z4669⟩,⟨⟨Z1379,(R (R Z5514 u93 93) u96 96),Z1379,Z1379⟩,⟨(R u57 Z2512 57),Z7015,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3645,Z4849⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4856,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1461,(R (R Z5525 u93 93) u100 100),Z1461,Z1461⟩,⟨(R u121 Z2535 121),(R (R Z7084 u82 82) u88 88),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3658⟩,⟨⟨(R u71 Z362 71),(R (R Z5255 u86 86) u100 100),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1764 u100 100),(R Z5640 u96 96),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2850,(R (R (R (R Z7491 u28 28) u82 82) u83 83) u92 92),Z2850,Z2850⟩,Z3835⟩,⟨⟨(R u78 Z680 78),(R (R Z5356 u90 90) u100 100),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u7 Z1993 7),(R Z5755 u107 107),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u121 Z3046 121),(R Z4311 u90 90)⟩,⟨⟨Z1028,(R (R Z5431 u96 96) u100 100),Z1028,Z1028⟩,⟨(R Z2212 u44 44),Z5853,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3449,Z4721⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4882,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1579,(R Z5564 u93 93),Z1579,Z1579⟩,⟨Z2613,(R Z7203 u82 82),Z2613,Z2613⟩,Z3710⟩,⟨⟨(R u65 Z428 65),(R Z5275 u86 86),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R Z1843 u4 4) u44 44) u52 52),(R (R Z5663 u100 100) u107 107),(R (R (R Z1843 u4 4) u44 44) u52 52),(R (R (R Z1843 u4 4) u44 44) u52 52)⟩,⟨Z2872,(R (R (R Z7594 u28 28) u83 83) u92 92),Z2872,Z2872⟩,Z3875⟩,⟨⟨(R u7 Z723 7),(R Z5375 u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z2035,Z5780,Z2035,Z2035⟩,(R (R Z3234 u61 61) u64 64),(R Z4411 u93 93)⟩,⟨⟨(R (R Z1101 u30 30) u54 54),Z5462,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R Z6193 u28 28) u92 92),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3524,(R Z4789 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5198 u86 86) u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u1 Z1672 1),(R (R (R Z5589 u96 96) u100 100) u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 Z2703 116),Z7298,(R u116 Z2703 116),(R u116 Z2703 116)⟩,Z3754⟩,⟨⟨Z493,(R Z5297 u86 86),Z493,Z493⟩,⟨Z1905,(R Z5685 u100 100),Z1905,Z1905⟩,⟨(R u57 Z2936 57),(R Z7705 u88 88),(R u57 Z2936 57),(R u57 Z2936 57)⟩,Z4039⟩,⟨⟨Z777,(R Z5391 u90 90),Z777,Z777⟩,⟨Z2076,(R Z5800 u107 107),Z2076,Z2076⟩,Z3326,(R (R Z4477 u100 100) u107 107)⟩,⟨⟨Z1184,Z5483,Z1184,Z1184⟩,⟨Z2420,(R (R Z6922 u28 28) u92 92),Z2420,Z2420⟩,Z3572,Z4810⟩⟩,⟨⟨⟨(R u71 Z321 71),(R (R Z5228 u86 86) u93 93),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1724,(R (R Z5617 u96 96) u107 107),Z1724,Z1724⟩,⟨(R (R Z2766 u118 118) u125 125),Z7363,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,Z3789⟩,⟨⟨Z547,(R (R Z5333 u90 90) u93 93),Z547,Z547⟩,⟨Z1951,(R Z5706 u100 100),Z1951,Z1951⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R Z7760 u28 28) u92 92),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R (R Z4263 u90 90) u96 96)⟩,⟨⟨(R u1 Z830 1),(R Z5408 u90 90),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u121 Z2128 121),Z5826,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3386,(R Z4619 u107 107)⟩,⟨⟨(R u121 Z1277 121),Z5502,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2454,(R (R Z6992 u28 28) u92 92),Z2454,Z2454⟩,Z3616,(R Z4833 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4863,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5530 u93 93) u100 100),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u121 Z2544 121),(R (R Z7128 u28 28) u92 92),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3670⟩,⟨⟨(R u71 Z369 71),(R (R Z5259 u86 86) u107 107),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1771,(R Z5645 u96 96),Z1771,Z1771⟩,⟨Z2854,(R (R (R Z7522 u28 28) u82 82) u92 92),Z2854,Z2854⟩,Z3841⟩,⟨⟨(R u94 (R u78 Z692 78) 94),(R (R Z5360 u90 90) u100 100),(R u94 (R u78 Z692 78) 94),(R u94 (R u78 Z692 78) 94)⟩,⟨(R u71 Z2007 71),Z5763,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u121 Z3059 121),Z4364⟩,⟨⟨Z1046,(R Z5435 u96 96),Z1046,Z1046⟩,⟨(R u108 Z2281 108),Z5857,(R u108 Z2281 108),(R u108 Z2281 108)⟩,Z3472,(R Z4773 u86 86)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4888,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R (R Z1601 u93 93) u96 96),(R Z5570 u93 93),(R (R Z1601 u93 93) u96 96),(R (R Z1601 u93 93) u96 96)⟩,⟨(R Z2635 u52 52),(R Z7227 u88 88),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3716⟩,⟨⟨Z443,(R (R Z5280 u86 86) u107 107),Z443,Z443⟩,⟨Z1874,(R Z5668 u100 100),Z1874,Z1874⟩,⟨Z2876,(R Z7624 u83 83),Z2876,Z2876⟩,Z3879⟩,⟨⟨(R u71 Z739 71),(R Z5379 u90 90),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z2044,Z5784,Z2044,Z2044⟩,Z3256,(R Z4419 u93 93)⟩,⟨⟨(R u7 Z1135 7),Z5469,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2339,Z6469,Z2339,Z2339⟩,Z3531,(R Z4793 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5206 u86 86) u90 90),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u65 Z1695 65),(R (R Z5593 u96 96) u100 100),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 (R Z2713 u100 100) 116),(R Z7323 u83 83),(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩,Z3760⟩,⟨⟨Z500,(R Z5305 u86 86),Z500,Z500⟩,⟨Z1920,(R Z5690 u100 100),Z1920,Z1920⟩,⟨(R u57 Z2941 57),(R (R Z7738 u28 28) u92 92),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R Z4205 u86 86) u100 100)⟩,⟨⟨(R Z782 u14 14),(R Z5395 u90 90),(R Z782 u14 14),(R Z782 u14 14)⟩,⟨Z2080,(R Z5805 u107 107),Z2080,Z2080⟩,Z3335,Z4544⟩,⟨⟨Z1198,Z5487,Z1198,Z1198⟩,⟨Z2430,(R Z6935 u88 88),Z2430,Z2430⟩,Z3579,(R (R Z4814 u93 93) u100 100)⟩⟩,⟨⟨⟨(R u71 Z330 71),(R (R Z5237 u86 86) u96 96),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1735,(R Z5625 u96 96),Z1735,Z1735⟩,⟨(R Z2771 u125 125),Z7396,(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z3806⟩,⟨⟨(R u108 (R u68 Z581 68) 108),(R (R (R Z5340 u90 90) u96 96) u100 100),(R u108 (R u68 Z581 68) 108),(R u108 (R u68 Z581 68) 108)⟩,⟨(R (R Z1971 u110 110) u118 118),(R Z5723 u107 107),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨Z3018,Z7802,Z3018,Z3018⟩,(R Z4276 u90 90)⟩,⟨⟨Z873,(R Z5413 u90 90),Z873,Z873⟩,⟨(R (R Z2157 u44 44) u46 46),Z5835,(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,Z3413,Z4647⟩,⟨⟨(R (R Z1311 u28 28) u30 30),Z5506,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R Z6996 u28 28) u92 92),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,Z3620,(R Z4838 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4869 u107 107),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1556,(R Z5544 u93 93),Z1556,Z1556⟩,⟨Z2556,(R (R Z7136 u28 28) u92 92),Z2556,Z2556⟩,Z3689⟩,⟨⟨(R u1 Z398 1),(R Z5265 u86 86),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1788,(R Z5652 u96 96),Z1788,Z1788⟩,⟨Z2860,(R (R (R Z7530 u28 28) u82 82) u92 92),Z2860,Z2860⟩,Z3860⟩,⟨⟨(R u7 Z707 7),(R Z5367 u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u71 Z2016 71),Z5768,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z4379 u93 93)⟩,⟨⟨(R (R Z1073 u86 86) u93 93),(R Z5439 u96 96),(R (R Z1073 u86 86) u93 93),(R (R Z1073 u86 86) u93 93)⟩,⟨(R u108 (R (R Z2290 u100 100) u107 107) 108),Z5861,(R u108 (R (R Z2290 u100 100) u107 107) 108),(R u108 (R (R Z2290 u100 100) u107 107) 108)⟩,Z3500,(R Z4777 u86 86)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4893,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1614,(R Z5579 u93 93),Z1614,Z1614⟩,⟨(R u116 Z2645 116),(R (R Z7249 u28 28) u92 92),(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3724⟩,⟨⟨Z460,(R Z5285 u86 86),Z460,Z460⟩,⟨Z1893,(R (R Z5674 u100 100) u107 107),Z1893,Z1893⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R Z7647 u28 28) u92 92),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,Z3883⟩,⟨⟨(R u71 Z746 71),(R (R Z5383 u90 90) u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z2053,Z5788,Z2053,Z2053⟩,(R (R Z3260 u125 125) u128 128),(R (R Z4435 u96 96) u107 107)⟩,⟨⟨(R u7 Z1143 7),(R Z5474 u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z6903 u82 82),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3547,(R Z4797 u90 90)⟩⟩,⟨⟨⟨(R Z269 u14 14),(R Z5212 u86 86),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u65 Z1703 65),(R (R Z5597 u96 96) u100 100),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7338,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3776⟩,⟨⟨Z515,(R (R Z5314 u90 90) u96 96),Z515,Z515⟩,⟨Z1924,(R Z5695 u100 100),Z1924,Z1924⟩,⟨(R (R u57 Z2948 57) u61 61),(R (R Z7743 u28 28) u92 92),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,(R Z4216 u86 86)⟩,⟨⟨(R u78 Z797 78),(R Z5399 u90 90),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u57 Z2086 57),(R Z5814 u107 107),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3373,Z4567⟩,⟨⟨(R Z1207 u20 20),Z5493,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2441,(R (R (R Z6961 u28 28) u83 83) u92 92),Z2441,Z2441⟩,Z3594,(R Z4820 u93 93)⟩⟩,⟨⟨⟨Z334,(R (R Z5247 u86 86) u100 100),Z334,Z334⟩,⟨Z1755,(R Z5630 u96 96),Z1755,Z1755⟩,⟨Z2829,(R (R (R Z7434 u28 28) u88 88) u92 92),Z2829,Z2829⟩,Z3825⟩,⟨⟨Z599,(R (R Z5347 u90 90) u96 96),Z599,Z599⟩,⟨(R (R Z1976 u110 110) u118 118),Z5738,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,(R u57 Z3022 57),(R Z4291 u90 90)⟩,⟨⟨(R Z885 u20 20),(R Z5417 u90 90),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u108 Z2164 108),Z5841,(R u108 Z2164 108),(R u108 Z2164 108)⟩,Z3425,Z4653⟩,⟨⟨Z1358,(R (R Z5510 u93 93) u96 96),Z1358,Z1358⟩,⟨(R (R Z2504 u110 110) u128 128),Z7006,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,Z3641,(R Z4846 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u67 67),Z4876,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z1560,(R (R Z5557 u93 93) u107 107),Z1560,Z1560⟩,⟨(R Z2585 u54 54),Z7179,(R Z2585 u54 54),(R Z2585 u54 54)⟩,Z3694⟩,⟨⟨(R u65 Z421 65),(R Z5270 u86 86),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1817 u67 67) u107 107),(R Z5657 u100 100),(R (R Z1817 u67 67) u107 107),(R (R Z1817 u67 67) u107 107)⟩,⟨Z2865,(R (R (R Z7589 u28 28) u83 83) u92 92),Z2865,Z2865⟩,Z3866⟩,⟨⟨(R u7 Z716 7),(R Z5371 u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u71 Z2022 71),Z5776,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3211,(R Z4396 u93 93)⟩,⟨⟨Z1082,(R Z5450 u100 100),Z1082,Z1082⟩,⟨Z2310,Z5868,Z2310,Z2310⟩,Z3517,(R Z4782 u86 86)⟩⟩,⟨⟨⟨(R u84 (R u68 Z184 68) 84),Z4901,(R u84 (R u68 Z184 68) 84),(R u84 (R u68 Z184 68) 84)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5585 u93 93),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u116 (R u84 Z2696 84) 116),(R (R Z7256 u28 28) u92 92),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,Z3738⟩,⟨⟨(R u78 Z473 78),(R Z5290 u86 86),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1899,(R (R Z5679 u100 100) u107 107),Z1899,Z1899⟩,⟨(R u116 Z2910 116),(R (R (R Z7689 u28 28) u88 88) u92 92),(R u116 Z2910 116),(R u116 Z2910 116)⟩,(R Z3983 u86 86)⟩,⟨⟨Z758,(R (R Z5387 u90 90) u107 107),Z758,Z758⟩,⟨Z2059,(R Z5794 u107 107),Z2059,Z2059⟩,Z3319,(R Z4459 u96 96)⟩,⟨⟨(R u7 Z1149 7),(R Z5478 u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2404,Z6908,Z2404,Z2404⟩,Z3564,(R Z4804 u107 107)⟩⟩,⟨⟨⟨(R Z296 u86 86),(R (R (R Z5222 u86 86) u93 93) u96 96),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1714,(R Z5611 u96 96),Z1714,Z1714⟩,⟨Z2757,(R Z7350 u88 88),Z2757,Z2757⟩,Z3783⟩,⟨⟨(R (R Z543 u67 67) u107 107),(R Z5325 u90 90),(R (R Z543 u67 67) u107 107),(R (R Z543 u67 67) u107 107)⟩,⟨Z1937,(R Z5701 u100 100),Z1937,Z1937⟩,⟨(R u121 Z2961 121),(R (R Z7749 u28 28) u92 92),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4245 u86 86)⟩,⟨⟨(R u1 Z814 1),(R Z5403 u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u121 Z2115 121),Z5821,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3380,(R Z4595 u107 107)⟩,⟨⟨(R u57 Z1244 57),Z5498,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2450 u107 107),(R (R Z6972 u28 28) u92 92),(R Z2450 u107 107),(R Z2450 u107 107)⟩,Z3612,(R Z4825 u93 93)⟩⟩,⟨⟨⟨(R u7 Z342 7),(R (R Z5251 u86 86) u100 100),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1759 u100 100),(R Z5636 u96 96),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2836,(R (R Z7446 u28 28) u92 92),Z2836,Z2836⟩,Z3829⟩,⟨⟨(R u78 Z629 78),(R (R Z5352 u90 90) u100 100),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R u7 Z1986 7),Z5748,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u57 Z3032 57),(R Z4300 u90 90)⟩,⟨⟨(R Z940 u20 20),(R (R Z5422 u93 93) u107 107),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2204,Z5848,Z2204,Z2204⟩,Z3441,Z4671⟩,⟨⟨(R (R Z1388 u83 83) u92 92),(R (R Z5515 u93 93) u96 96),(R (R Z1388 u83 83) u92 92),(R (R Z1388 u83 83) u92 92)⟩,⟨(R u57 Z2518 57),Z7019,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3652,(R Z4850 u107 107)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23557 ok23557)
