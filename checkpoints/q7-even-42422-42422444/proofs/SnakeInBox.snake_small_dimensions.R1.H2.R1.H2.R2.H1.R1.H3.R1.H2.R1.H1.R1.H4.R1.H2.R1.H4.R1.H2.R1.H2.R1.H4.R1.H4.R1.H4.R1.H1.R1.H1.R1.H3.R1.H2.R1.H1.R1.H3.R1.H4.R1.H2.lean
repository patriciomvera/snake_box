import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1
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
private def s35021 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3522871) (lf 130855172161606) (lf 155653)) (node (lf 53328528793629) (lf 1117002668079775816) (lf 53328528793629) (lf 53328528793629)) (node (lf 35738356244535) (lf 128656283631688) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101321431) (lf 90169080578056) (lf 15101321431) (lf 15101321431))) (node (node (lf 1400971) (lf 3449251) (lf 1400971) (lf 1400971)) (node (lf 30239724199971) (lf 981868287690506264) (lf 30239724199971) (lf 30239724199971)) (node (lf 14295834819) (lf 7896161325630509187124) (lf 14295834819) (lf 14295834819)) (node (lf 135805189808295) (lf 8560181039900245147660) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 10403111059) (lf 15703703563) (lf 10403111059) (lf 10403111059)) (node (lf 103915460010125) (lf 8043735262827291246616) (lf 103915460010125) (lf 103915460010125)) (node (lf 8634058124478159274122) (lf 8265006138411358617658) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2023543) (lf 130851950936086) (lf 2023543) (lf 2023543))) (node (node (lf 18143619751945) (lf 900819990092513334) (lf 18143619751945) (lf 18143619751945)) (node (lf 1499191) (lf 112163608395804) (lf 1499191) (lf 1499191)) (node (lf 186922681647124) (lf 1053959973971345480) (lf 186922681647124) (lf 186922681647124)) (node (lf 3211529) (lf 855785095410728998) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1597579) (lf 3162439) (lf 1597579) (lf 1597579)) (node (lf 106113677861009) (lf 1008922871206674443) (lf 106113677861009) (lf 106113677861009)) (node (lf 12819325103) (lf 128657223155798) (lf 12819325103) (lf 12819325103)) (node (lf 1585320401457250336) (lf 108860778528776) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 81605370723245044590002182) (lf 123154362793995) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 15637733541) (lf 6715425574329711493144) (lf 15637733541) (lf 15637733541)) (node (lf 47833655337027) (lf 9150593965840568942644) (lf 47833655337027) (lf 47833655337027)) (node (lf 16712016103) (lf 7674566191972782178324) (lf 16712016103) (lf 16712016103))) (node (node (lf 46732801122309) (lf 13691617419) (lf 46732801122309) (lf 46732801122309)) (node (lf 11745452199) (lf 100067101294620) (lf 11745452199) (lf 11745452199)) (node (lf 7449731143) (lf 8486457139288823463994) (lf 7449731143) (lf 7449731143)) (node (lf 2039929) (lf 7305703371390492999706) (lf 2039929) (lf 2039929))) (node (node (lf 828750302635262088) (lf 1116992772475125814) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 9076626847213796245654) (lf 981901273039798300) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122609976631495) (lf 1035947774753685594) (lf 122609976631495) (lf 122609976631495)) (node (lf 3162391) (lf 130853024677926) (lf 3162391) (lf 3162391)))) (node (node (node (lf 11074117765) (lf 3408215) (lf 11074117765) (lf 11074117765)) (node (lf 6644097059) (lf 1117010363385823243) (lf 6644097059) (lf 6644097059)) (node (lf 106115691389089) (lf 8264961099116549947444) (lf 106115691389089) (lf 106115691389089)) (node (lf 6913024035) (lf 6272586616372495335436) (lf 6913024035) (lf 6913024035))) (node (node (lf 1187857) (lf 1008889885857349639) (lf 1187857) (lf 1187857)) (node (lf 1044936280432230564) (lf 7822239225953552613400) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 8486466157489772093574) (lf 7822320307239519846454) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 7449927727) (lf 7305604289999667413014) (lf 7449927727) (lf 7449927727))) (node (node (lf 954862087250813060) (lf 819754097556504628) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 864788446912544912) (lf 954862082686615580) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 5436416017) (lf 981896881838440512) (lf 5436416017) (lf 5436416017)) (node (lf 17249001663) (lf 90170691190816) (lf 17249001663) (lf 17249001663))) (node (node (lf 18143888236565) (lf 1116994971229945914) (lf 18143888236565) (lf 18143888236565)) (node (lf 12953526425) (lf 900818893063913524) (lf 12953526425) (lf 12953526425)) (node (lf 122610379350219) (lf 9150621005030519259220) (lf 122610379350219) (lf 122610379350219)) (node (lf 3490077) (lf 114361021104176) (lf 3490077) (lf 3490077)))) (node (node (node (lf 9739988966106397196292) (lf 3514795) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 160532187619332) (lf 128658296324107) (lf 160532187619332) (lf 160532187619332)) (node (lf 9445602264933327044768) (lf 8265006135112823734324) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 57731273482279) (lf 93467883945996) (lf 57731273482279) (lf 57731273482279))) (node (node (lf 11879456905) (lf 102263641554972) (lf 11879456905) (lf 11879456905)) (node (lf 129205167055019) (lf 9150449835259330035736) (lf 129205167055019) (lf 129205167055019)) (node (lf 128107132035209) (lf 1053958873251741750) (lf 128107132035209) (lf 128107132035209)) (node (lf 7047094321) (lf 12349259798) (lf 7047094321) (lf 7047094321))) (node (node (lf 118207768879251) (lf 1008905281906409524) (lf 118207768879251) (lf 118207768879251)) (node (lf 6863008549520194945170) (lf 900822184887795740) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 6107619411) (lf 9150566950839874437184) (lf 6107619411) (lf 6107619411)) (node (lf 17249018081) (lf 91270471270436) (lf 17249018081) (lf 17249018081))) (node (node (lf 4228112407) (lf 128655745875979) (lf 4228112407) (lf 4228112407)) (node (lf 105015911276699) (lf 112162669690938) (lf 105015911276699) (lf 105015911276699)) (node (lf 15101305037) (lf 1117021365884354662) (lf 15101305037) (lf 15101305037)) (node (lf 3326247) (lf 15570763880) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 548883) (lf 3506491) (lf 127557308317776) (lf 548883)) (node (lf 53328528777233) (lf 119860458774618) (lf 53328528777233) (lf 53328528777233)) (node (lf 35738356211743) (lf 119860459044954) (lf 35738356211743) (lf 35738356211743)) (node (lf 122610245099727) (lf 6494019600652427411464) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 9887580933094851559428) (lf 3187075) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 10847144907794593103878) (lf 1116976278524887064) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1745091) (lf 1053958873117524020) (lf 1745091) (lf 1745091)) (node (lf 9076843046387410583718) (lf 127552744914956) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 14161240211) (lf 136347495137291) (lf 14161240211) (lf 14161240211)) (node (lf 846771849111306380) (lf 9150539907251877609496) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 13758980237) (lf 7822320309438543102010) (lf 13758980237) (lf 13758980237)) (node (lf 7986798679) (lf 7010483408616565243930) (lf 7986798679) (lf 7986798679))) (node (node (lf 88520954929301) (lf 963870384875814966) (lf 88520954929301) (lf 88520954929301)) (node (lf 11437260579116744491030) (lf 1008916274136809500) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 14832803989) (lf 1053965471529566280) (lf 14832803989) (lf 14832803989)) (node (lf 3178765) (lf 12349390886) (lf 3178765) (lf 3178765)))) (node (node (node (lf 7158066364012550996100) (lf 3293511) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 864779649745617040) (lf 128657088634964) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 7084410014100092207262) (lf 128657491591258) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 141302345490641) (lf 122054918258696) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 1433745) (lf 94568201642008) (lf 1433745) (lf 1433745)) (node (lf 15637880999) (lf 918833290231054360) (lf 15637880999) (lf 15637880999)) (node (lf 56630687899719) (lf 7084387493895012302902) (lf 56630687899719) (lf 56630687899719)) (node (lf 1908937) (lf 91269397528596) (lf 1908937) (lf 1908937))) (node (node (lf 99516071190675) (lf 116559776407636) (lf 99516071190675) (lf 99516071190675)) (node (lf 16040452263) (lf 13691617308) (lf 16040452263) (lf 16040452263)) (node (lf 16040730831) (lf 1053959973031821370) (lf 16040730831) (lf 16040730831)) (node (lf 25233924200) (lf 936849887898239002) (lf 25233924200) (lf 25233924200))) (node (node (lf 85231410240267290920763402) (lf 112162668757003) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12416639157) (lf 1117009263874179100) (lf 12416639157) (lf 12416639157)) (node (lf 999917328870719638) (lf 1117015866581385312) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3293463) (lf 12349423658) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1351813) (lf 3391835) (lf 1351813) (lf 1351813)) (node (lf 15235063971) (lf 128657491288154) (lf 15235063971) (lf 15235063971)) (node (lf 141300197744801) (lf 7084387492795500675124) (lf 141300197744801) (lf 141300197744801)) (node (lf 1859747) (lf 7453178237092054122508) (lf 1859747) (lf 1859747))) (node (node (lf 5435957261) (lf 1035911484024225803) (lf 5435957261) (lf 5435957261)) (node (lf 1044936280432214152) (lf 9150404799263056248856) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 44535120453641) (lf 8486403093894271664182) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040943823) (lf 87970996813846) (lf 16040943823) (lf 16040943823))) (node (node (lf 30238650343447) (lf 864790093561856052) (lf 30238650343447) (lf 30238650343447)) (node (lf 3557187619) (lf 128654940471324) (lf 3557187619) (lf 3557187619)) (node (lf 123709085556881) (lf 1117004870659801152) (lf 123709085556881) (lf 123709085556881)) (node (lf 16577847519) (lf 96767761055776) (lf 16577847519) (lf 16577847519))) (node (node (lf 1279039888305635348) (lf 112163072041024) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 9150449853405433594008) (lf 981883686356729908) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 122610245066907) (lf 9150566962934502342742) (lf 122610245066907) (lf 122610245066907)) (node (lf 3277089) (lf 891817192172601406) (lf 3277089) (lf 3277089)))) (node (node (node (lf 9740205143287027277830) (lf 3285391) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 11611185315) (lf 1117019160754192486) (lf 11611185315) (lf 11611185315)) (node (lf 5570617411) (lf 7822320306140008218676) (lf 5570617411) (lf 5570617411)) (node (lf 56631493189671) (lf 96766418878476) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 14027202705) (lf 109960223064092) (lf 14027202705) (lf 14027202705)) (node (lf 8633913991695816810634) (lf 8265042148516679974936) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 113813212455107) (lf 1053959972763385910) (lf 113813212455107) (lf 113813212455107)) (node (lf 974899) (lf 8560145016600784257046) (lf 974899) (lf 974899))) (node (node (lf 100615985488019) (lf 128654941151284) (lf 100615985488019) (lf 100615985488019)) (node (lf 1387137825643986964) (lf 1008908577555300380) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14698586323) (lf 9150620994035402981440) (lf 14698586323) (lf 14698586323)) (node (lf 3187075) (lf 936849888569327652) (lf 3187075) (lf 3187075))) (node (node (lf 10805829783) (lf 1116998270033264704) (lf 10805829783) (lf 10805829783)) (node (lf 855787295844221082) (lf 1116994973712973882) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 53332690034775) (lf 5903624711100845686792) (lf 53332690034775) (lf 53332690034775)) (node (lf 3309867) (lf 108864402407486) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1138821) (lf 3309887) (lf 1138821) (lf 1138821)) (node (lf 87045020344130017658339344) (lf 15705145355) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 106115691405495) (lf 963886880033259604) (lf 106115691405495) (lf 106115691405495)) (node (lf 14967038159) (lf 855785093397463048) (lf 14967038159) (lf 14967038159))) (node (node (lf 112711552868493) (lf 83571943604235) (lf 112711552868493) (lf 112711552868493)) (node (lf 12282355879) (lf 864785696656195608) (lf 12282355879) (lf 12282355879)) (node (lf 14295834757) (lf 1053959972629168180) (lf 14295834757) (lf 14295834757)) (node (lf 8121032807) (lf 5903651739295679725588) (lf 8121032807) (lf 8121032807))) (node (node (lf 46732801122323) (lf 98967590363188) (lf 46732801122323) (lf 46732801122323)) (node (lf 4228259887) (lf 8265123213309972791320) (lf 4228259887) (lf 4228259887)) (node (lf 14832738445) (lf 954875283671515194) (lf 14832738445) (lf 14832738445)) (node (lf 16712130775) (lf 90170288537626) (lf 16712130775) (lf 16712130775))) (node (node (lf 101715631349911) (lf 1008906381149601846) (lf 101715631349911) (lf 101715631349911)) (node (lf 11437512784544503480342) (lf 116561923440668) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 52232641470487) (lf 963886882180743252) (lf 52232641470487) (lf 52232641470487)) (node (lf 3162383) (lf 104464745218086) (lf 3162383) (lf 3162383)))) (node (node (node (lf 2483101701) (lf 3490121) (lf 2483101701) (lf 2483101701)) (node (lf 8265006124671624741008) (lf 1117009263874179083) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 175926223028256) (lf 128658296897638) (lf 175926223028256) (lf 175926223028256)) (node (lf 1153045214564942032) (lf 828743704692031500) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 1695883) (lf 819738704125280280) (lf 1695883) (lf 1695883)) (node (lf 15637815461) (lf 8264952076524132401176) (lf 15637815461) (lf 15637815461)) (node (lf 118210990497987) (lf 1053944579600367670) (lf 118210990497987) (lf 118210990497987)) (node (lf 131407411765419) (lf 891813891221798932) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 117108257235077) (lf 126455380754443) (lf 117108257235077) (lf 117108257235077)) (node (lf 1369129474381430800) (lf 126455380754460) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 14966972615) (lf 9150593969139103825978) (lf 14966972615) (lf 14966972615)) (node (lf 140754200477880) (lf 8191210137324945391642) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 120407194820755) (lf 981886982408585274) (lf 120407194820755) (lf 120407194820755)) (node (lf 136902151184567) (lf 1008926169741606940) (lf 136902151184567) (lf 136902151184567)) (node (lf 9076798001593970114710) (lf 8486466160781729382484) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3490073) (lf 8560181056392919564330) (lf 3490073) (lf 3490073)))) (node (node (node (lf 319495) (lf 3211615) (lf 319495) (lf 319495)) (node (lf 12013887651) (lf 1117012562409111563) (lf 12013887651) (lf 12013887651)) (node (lf 106115288670369) (lf 8264979113515059462196) (lf 106115288670369) (lf 106115288670369)) (node (lf 15772442819) (lf 7305631306099873546252) (lf 15772442819) (lf 15772442819))) (node (node (lf 3288604689) (lf 11543830556) (lf 3288604689) (lf 3288604689)) (node (lf 1342097980609806346) (lf 7822257240352062128152) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 1477237857281687560) (lf 963882482657837110) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 1076488969238724782) (lf 93468555034646) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 47832447049751) (lf 112162266054667) (lf 47832447049751) (lf 47832447049751)) (node (lf 12550840499) (lf 112162400288796) (lf 12550840499) (lf 12550840499)) (node (lf 1008921229322190992) (lf 8486457142587358347328) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 140753999085790) (lf 12349341728) (lf 140753999085790) (lf 140753999085790))) (node (node (lf 1302559) (lf 954868679756480523) (lf 1302559) (lf 1302559)) (node (lf 1414164371814629402) (lf 1116991675178090548) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 999920078253867162) (lf 8486511200076538052698) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3195173) (lf 1044939579503476798) (lf 3195173) (lf 3195173)))) (node (node (node (lf 7379382255801213173892) (lf 3359091) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1417381) (lf 810731499300290584) (lf 1417381) (lf 1417381)) (node (lf 1663171) (lf 1053952276047659060) (lf 1663171) (lf 1663171)) (node (lf 108203214782563847118798886) (lf 12349177868) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1812111379) (lf 116557561364508) (lf 1812111379) (lf 1812111379)) (node (lf 103915728511147) (lf 954875281389813784) (lf 103915728511147) (lf 103915728511147)) (node (lf 129206375243971) (lf 1053962171786674230) (lf 129206375243971) (lf 129206375243971)) (node (lf 1666396739890462770) (lf 8191246163922941165590) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 7895918115861830975622) (lf 1116991671687872523) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 99517816152213) (lf 900825483422728220) (lf 99517816152213) (lf 99517816152213)) (node (lf 14430134467) (lf 1117004871196672072) (lf 14430134467) (lf 14430134467)) (node (lf 3293443) (lf 108862657576996) (lf 3293443) (lf 3293443))) (node (node (lf 12819095707) (lf 954873077803057163) (lf 12819095707) (lf 12819095707)) (node (lf 12953559227) (lf 981890283426496576) (lf 12953559227) (lf 12953559227)) (node (lf 53332690001951) (lf 828744803935240200) (lf 53332690001951) (lf 53332690001951)) (node (lf 3375413) (lf 130854635290686) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1204359) (lf 3440961) (lf 1204359) (lf 1204359)) (node (lf 87046201075363972785569808) (lf 963886877550231636) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 12953575607) (lf 128657088938068) (lf 12953575607) (lf 12953575607)) (node (lf 53332689952801) (lf 1044936277747367944) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 7527046280383705464964) (lf 102263641554955) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8486322024707295297670) (lf 981879286968041496) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1679493) (lf 1053962171652456500) (lf 1679493) (lf 1679493)) (node (lf 16712016103) (lf 6051252713483388846100) (lf 16712016103) (lf 16712016103))) (node (node (lf 46732801155093) (lf 105564659515403) (lf 46732801155093) (lf 46732801155093)) (node (lf 7449468967) (lf 1053965468308340760) (lf 7449468967) (lf 7449468967)) (node (lf 6376005711) (lf 128656552181818) (lf 6376005711) (lf 6376005711)) (node (lf 2023607) (lf 8191102050933888303130) (lf 2023607) (lf 2023607))) (node (node (lf 720660063086346376) (lf 128655074705419) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 135801968320663) (lf 126457528238108) (lf 135801968320663) (lf 135801968320663)) (node (lf 12618104422856248672326) (lf 1117009269511618644) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3293455) (lf 8560181054193896308774) (lf 3293455) (lf 3293455)))) (node (node (node (lf 9463472261) (lf 3473749) (lf 9463472261) (lf 9463472261)) (node (lf 2885984291) (lf 1035945568885194763) (lf 2885984291) (lf 2885984291)) (node (lf 106115691421881) (lf 7084369478396991160372) (lf 106115691421881) (lf 106115691421881)) (node (lf 1153045214564843680) (lf 6272568601973985820684) (lf 1153045214564843680) (lf 1153045214564843680))) (node (node (lf 1433759) (lf 954846692946640920) (lf 1433759) (lf 1433759)) (node (lf 15637881009) (lf 6863008534118911098904) (lf 15637881009) (lf 15637881009)) (node (lf 127008023044291) (lf 7822284278442500816950) (lf 127008023044291) (lf 127008023044291)) (node (lf 129207784521898) (lf 114359142055956) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 954846693886673028) (lf 136350985551883) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12953460909) (lf 837768490630152220) (lf 12953460909) (lf 12953460909)) (node (lf 1712209) (lf 7822320312737077985344) (lf 1712209) (lf 1712209)) (node (lf 1810621) (lf 8560181047596826542106) (lf 1810621) (lf 1810621))) (node (node (lf 981871590588432522) (lf 1035930177937129530) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 12953526453) (lf 128657893621788) (lf 12953526453) (lf 12953526453)) (node (lf 1558297154224275530) (lf 9150566961834990714964) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3244315) (lf 7305766433879904206896) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1368199) (lf 3375457) (lf 1368199) (lf 1368199)) (node (lf 1315079680977813508) (lf 128657893621771) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 7121298999747529801888) (lf 7379562419573154644020) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1908901) (lf 828753600296828940) (lf 1908901) (lf 1908901))) (node (node (lf 10805715085) (lf 98959536390155) (lf 10805715085) (lf 10805715085)) (node (lf 102815948431523) (lf 7379562404179991855128) (lf 102815948431523) (lf 102815948431523)) (node (lf 13490512009) (lf 7896161326730020814902) (lf 13490512009) (lf 13490512009)) (node (lf 7449747505) (lf 855785094336987158) (lf 7449747505) (lf 7449747505))) (node (node (lf 84023517546408279848181766) (lf 963869285364187188) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12282388643) (lf 1035927976698888220) (lf 12282388643) (lf 12282388643)) (node (lf 5839167571) (lf 1053959973434474560) (lf 5839167571) (lf 5839167571)) (node (lf 135255903944894) (lf 122056528871456) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 6375612447) (lf 981890281211904064) (lf 6375612447) (lf 6375612447)) (node (lf 105016045559979) (lf 954863188104085558) (lf 105016045559979) (lf 105016045559979)) (node (lf 15101305051) (lf 9150621008329054142554) (lf 15101305051) (lf 15101305051)) (node (lf 3211559) (lf 1071965575314260038) (lf 3211559) (lf 3211559)))) (node (node (node (lf 352267) (lf 3252619) (lf 352267) (lf 352267)) (node (lf 12148121765) (lf 900803493189877784) (lf 12148121765) (lf 12148121765)) (node (lf 14161600707) (lf 981896881033134132) (lf 14161600707) (lf 14161600707)) (node (lf 128108608413863) (lf 104463000387596) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 10134659219) (lf 123154362794012) (lf 10134659219) (lf 10134659219)) (node (lf 103915460059277) (lf 1035940074682630168) (lf 103915460059277) (lf 103915460059277)) (node (lf 129207314768067) (lf 9150620988537844842550) (lf 129207314768067) (lf 129207314768067)) (node (lf 1859795) (lf 8191264178321450680342) (lf 1859795) (lf 1859795))) (node (node (lf 1253401) (lf 837769595577647158) (lf 1253401) (lf 1253401)) (node (lf 846777897163571348) (lf 1008911876090232860) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 8043744303020015894674) (lf 8486457146985404858440) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3514795) (lf 130852890460196) (lf 3514795) (lf 3514795))) (node (node (lf 14966841503) (lf 1035937874518523976) (lf 14966841503) (lf 14966841503)) (node (lf 12953559213) (lf 112163609215048) (lf 12953559213) (lf 12953559213)) (node (lf 12913148743045081579550) (lf 84671522357256) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3522869) (lf 8560199086184591867974) (lf 3522869) (lf 3522869)))))) (node (node (node (node (node (lf 286725) (lf 3359035) (lf 8191291228506517274698) (lf 286725)) (node (lf 53330676293663) (lf 116561923858516) (lf 53330676293663) (lf 53330676293663)) (node (lf 35738356244527) (lf 1117002670294368328) (lf 35738356244527) (lf 35738356244527)) (node (lf 123710025162911) (lf 828753600028393480) (lf 123710025162911) (lf 123710025162911))) (node (node (lf 1663115) (lf 3473785) (lf 1663115) (lf 1663115)) (node (lf 56628540137507) (lf 1008889885857382424) (lf 56628540137507) (lf 56628540137507)) (node (lf 1646787) (lf 8043735278220454035508) (lf 1646787) (lf 1646787)) (node (lf 9076870068535266394310) (lf 111060070252556) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 12013723795) (lf 15704612892) (lf 12013723795) (lf 12013723795)) (node (lf 846773498580123812) (lf 8265096191712208519192) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 14027432139) (lf 8486367067296275890234) (lf 14027432139) (lf 14027432139)) (node (lf 8121147495) (lf 8560289131788860375062) (lf 8121147495) (lf 8121147495))) (node (node (lf 1261025489527685140) (lf 112162400952374) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 34638307680295) (lf 954873077803057180) (lf 34638307680295) (lf 34638307680295)) (node (lf 186922681647124) (lf 9150548940839411433544) (lf 186922681647124) (lf 186922681647124)) (node (lf 3227913) (lf 891813892429758502) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1335443) (lf 3211591) (lf 1335443) (lf 1335443)) (node (lf 123705863905425) (lf 1008922874092453972) (lf 123705863905425) (lf 123705863905425)) (node (lf 12819325087) (lf 1117010366875762774) (lf 12819325087) (lf 12819325087)) (node (lf 193520556703776) (lf 8191246156226359771144) (lf 193520556703776) (lf 193520556703776))) (node (node (lf 1187979) (lf 136348502523915) (lf 1187979) (lf 1187979)) (node (lf 12416589991) (lf 6862999526919656341528) (lf 12416589991) (lf 12416589991)) (node (lf 56629748359235) (lf 1053968768722321460) (lf 56629748359235) (lf 56629748359235)) (node (lf 15638257865) (lf 87970862596116) (lf 15638257865) (lf 15638257865))) (node (node (lf 83417800140907063963435012) (lf 116559775956999) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12819226795) (lf 102266124582940) (lf 12819226795) (lf 12819226795)) (node (lf 14027448523) (lf 1053958873520177210) (lf 14027448523) (lf 14027448523)) (node (lf 206716307161192) (lf 96767358402586) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 1269787) (lf 864793392096739386) (lf 1269787) (lf 1269787)) (node (lf 9076653869361651826838) (lf 1008922871206674460) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122609976631447) (lf 128657491853402) (lf 122609976631447) (lf 122609976631447)) (node (lf 3211543) (lf 8560289140584953397286) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1155205) (lf 3424599) (lf 1155205) (lf 1155205)) (node (lf 11208532131) (lf 1035947770123173978) (lf 11208532131) (lf 11208532131)) (node (lf 141300197744825) (lf 8486322028001467220020) (lf 141300197744825) (lf 141300197744825)) (node (lf 1892579) (lf 828747003226963980) (lf 1892579) (lf 1892579))) (node (node (lf 1140957193) (lf 1008889888475185176) (lf 1140957193) (lf 1140957193)) (node (lf 1044931881714614408) (lf 8043600154838469885976) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 8486466157489704943750) (lf 7896107283534492270646) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040943847) (lf 7453178242589612261398) (lf 16040943847) (lf 16040943847))) (node (node (lf 1237015) (lf 837768495797583924) (lf 1237015) (lf 1237015)) (node (lf 1466419) (lf 981883680853491740) (lf 1466419) (lf 1466419)) (node (lf 6510223377) (lf 1008918479602712640) (lf 6510223377) (lf 6510223377)) (node (lf 17248936159) (lf 828753601639006240) (lf 17248936159) (lf 17248936159))) (node (node (lf 18143888236557) (lf 1116994970222805003) (lf 18143888236557) (lf 18143888236557)) (node (lf 16711688377) (lf 112162267037748) (lf 16711688377) (lf 16711688377)) (node (lf 122610379350171) (lf 1117021364676395092) (lf 122610379350171) (lf 122610379350171)) (node (lf 3522845) (lf 122057602613296) (lf 3522845) (lf 3522845)))) (node (node (node (lf 79791760533807327459983364) (lf 3539297) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11611185315) (lf 128658296627302) (lf 11611185315) (lf 11611185315)) (node (lf 9445602263833815416992) (lf 8486367063997741006900) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 61029942616103) (lf 828759097855049740) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 14026940553) (lf 102258473926667) (lf 14026940553) (lf 14026940553)) (node (lf 129205167022243) (lf 918844285347495960) (lf 129205167022243) (lf 129205167022243)) (node (lf 1044949476249747592) (lf 9150539923744552026166) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1657385142991847472) (lf 1044936278686892054) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 100615985504407) (lf 1035926879402246196) (lf 100615985504407) (lf 100615985504407)) (node (lf 1482805) (lf 112162668757020) (lf 1482805) (lf 1482805)) (node (lf 6107586627) (lf 8486511185782886891584) (lf 6107586627) (lf 6107586627)) (node (lf 17249018049) (lf 828755800930730020) (lf 17249018049) (lf 17249018049))) (node (node (lf 6375596055) (lf 1116998268757737479) (lf 6375596055) (lf 6375596055)) (node (lf 105015911211163) (lf 954865387127341114) (lf 105015911211163) (lf 105015911211163)) (node (lf 14832804045) (lf 6493884492663606050824) (lf 14832804045) (lf 14832804045)) (node (lf 3162411) (lf 15973417070) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 548899) (lf 3522875) (lf 130855843250256) (lf 548899)) (node (lf 53330676293661) (lf 123158993625184) (lf 53330676293661) (lf 53330676293661)) (node (lf 11732417495893935505438) (lf 123158993928288) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 14967070935) (lf 828755799051681800) (lf 14967070935) (lf 14967070935))) (node (node (lf 1206973497100812292) (lf 3219847) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 10847144912193109417990) (lf 810742501127651352) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 14295867593) (lf 9150539922645040398388) (lf 14295867593) (lf 14295867593)) (node (lf 9076870068535266164902) (lf 130851279847436) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 7748434236364146507923) (lf 136348770959388) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 846773498580074636) (lf 8486466127796380549144) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 121509793849485) (lf 7896107285733515526202) (lf 121509793849485) (lf 121509793849485)) (node (lf 7986798647) (lf 7305631313796454940698) (lf 7986798647) (lf 7986798647))) (node (node (lf 84122774184073) (lf 963870381587218443) (lf 84122774184073) (lf 84122774184073)) (node (lf 11437512784544503578662) (lf 1035937872303685660) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 120960574963860) (lf 9150593976835685220424) (lf 120960574963860) (lf 120960574963860)) (node (lf 3195149) (lf 999900283486847014) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1089541) (lf 3342663) (lf 1089541) (lf 1089541)) (node (lf 1008894837821472912) (lf 128657088217099) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 1581121) (lf 1117012565899018330) (lf 1581121) (lf 1581121)) (node (lf 123710025113761) (lf 127552476479496) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 1695889) (lf 94568201674776) (lf 1695889) (lf 1695889)) (node (lf 15637733513) (lf 7822230218754297856024) (lf 15637733513) (lf 15637733513)) (node (lf 98530627489893313900199942) (lf 7822257256844736544822) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16712016073) (lf 93468420816916) (lf 16712016073) (lf 16712016073))) (node (node (lf 117108257235091) (lf 117659288002646) (lf 117108257235091) (lf 117108257235091)) (node (lf 16040583343) (lf 116559775957020) (lf 16040583343) (lf 16040583343)) (node (lf 13893198023) (lf 9150548933142830039098) (lf 13893198023) (lf 13893198023)) (node (lf 141303956185273) (lf 12349292570) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 85232590831888008332066826) (lf 954865384644313146) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 101717107974297) (lf 981902372551442460) (lf 101717107974297) (lf 101717107974297)) (node (lf 1108007568553951382) (lf 128658297159782) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3326231) (lf 7453376411968333201450) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1105927) (lf 3440987) (lf 1105927) (lf 1105927)) (node (lf 11476983971) (lf 128657490919435) (lf 11476983971) (lf 11476983971)) (node (lf 106115557171377) (lf 7379535397975390371892) (lf 106115557171377) (lf 106115557171377)) (node (lf 15772475619) (lf 84671790792716) (lf 15772475619) (lf 15772475619))) (node (node (lf 2214731785) (lf 1116976279532273688) (lf 2214731785) (lf 2214731785)) (node (lf 1400875) (lf 7084387477402337886232) (lf 1400875) (lf 1400875)) (node (lf 57729259986953) (lf 1053952276181876790) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040943791) (lf 90170020102166) (lf 16040943791) (lf 16040943791))) (node (node (lf 47830836387863) (lf 864790088797028363) (lf 47830836387863) (lf 47830836387863)) (node (lf 3557187603) (lf 1116991671687872540) (lf 3557187603) (lf 3557187603)) (node (lf 1008921229322191048) (lf 7896161332227578953792) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 16577847487) (lf 855785095008075808) (lf 16577847487) (lf 16577847487))) (node (node (lf 1279039888305635340) (lf 112163071459339) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1531963) (lf 1008905284121002036) (lf 1531963) (lf 1531963)) (node (lf 122610245001371) (lf 9150593984532266614870) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293473) (lf 909831590682116158) (lf 3293473) (lf 3293473)))) (node (node (node (lf 10268778629) (lf 3441009) (lf 10268778629) (lf 10268778629)) (node (lf 12148056227) (lf 136355146301451) (lf 12148056227) (lf 12148056227)) (node (lf 6644359235) (lf 7896107282434980642868) (lf 6644359235) (lf 6644359235)) (node (lf 61029808136231) (lf 855785093665898508) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 7674638256168252833928) (lf 109960491499548) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 8633913990596238000266) (lf 8486403077401597247512) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 120410416455883) (lf 9150548930943806783542) (lf 120410416455883) (lf 120410416455883)) (node (lf 811091) (lf 7453376400973216923670) (lf 811091) (lf 811091))) (node (node (lf 118209782145171) (lf 128654940471307) (lf 118209782145171) (lf 118209782145171)) (node (lf 169328347742228) (lf 1035930175722176540) (lf 169328347742228) (lf 169328347742228)) (node (lf 14295916739) (lf 1117021363334217792) (lf 14295916739) (lf 14295916739)) (node (lf 3195139) (lf 12349374500) (lf 3195139) (lf 3195139))) (node (node (lf 12819112095) (lf 112163608911944) (lf 12819112095) (lf 12819112095)) (node (lf 855787295844155546) (lf 112163072344128) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 53332690034767) (lf 828743704423596040) (lf 53332690034767) (lf 53332690034767)) (node (lf 3178801) (lf 111063425695806) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1204357) (lf 3350935) (lf 1204357) (lf 1204357)) (node (lf 87046200935750735069642768) (lf 15705145483) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 12953575611) (lf 981901278542774356) (lf 12953575611) (lf 12953575611)) (node (lf 14967038111) (lf 891813890416492552) (lf 14967038111) (lf 14967038111))) (node (node (lf 112711552835717) (lf 9059926027) (lf 112711552835717) (lf 112711552835717)) (node (lf 15503581351) (lf 900814493675225112) (lf 15503581351) (lf 15503581351)) (node (lf 1646725) (lf 9150548929844295155764) (lf 1646725) (lf 1646725)) (node (lf 7047274569) (lf 828747003763834900) (lf 7047274569) (lf 7047274569))) (node (node (lf 29139004497941) (lf 100067101294603) (lf 29139004497941) (lf 29139004497941)) (node (lf 3154468903) (lf 1053962169773408280) (lf 3154468903) (lf 3154468903)) (node (lf 990906280989769868) (lf 963882482926272570) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 16712130743) (lf 828753601236353050) (lf 16712130743) (lf 16712130743))) (node (node (lf 88520954912905) (lf 1035927978913873974) (lf 88520954912905) (lf 88520954912905)) (node (lf 135802102669463) (lf 117661435084828) (lf 135802102669463) (lf 135802102669463)) (node (lf 47834326425623) (lf 981901280690258004) (lf 47834326425623) (lf 47834326425623)) (node (lf 3211535) (lf 7453376409769309945894) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1409392645) (lf 3375445) (lf 1409392645) (lf 1409392645)) (node (lf 1008911880453030032) (lf 981902375571374166) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 1441187619047604256) (lf 1117019162968784998) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1013431976714698912) (lf 7010429357724455305228) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 1302663) (lf 837753102634795032) (lf 1302663) (lf 1302663)) (node (lf 12416491657) (lf 8486313005409049673752) (lf 12416491657) (lf 12416491657)) (node (lf 118211393167559) (lf 9150422830154240180278) (lf 118211393167559) (lf 118211393167559)) (node (lf 130857656139978) (lf 12349243412) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 117110136316053) (lf 15704883211) (lf 117110136316053) (lf 117110136316053)) (node (lf 11879702701) (lf 15704883228) (lf 11879702701) (lf 11879702701)) (node (lf 16040714439) (lf 9150620990736868098106) (lf 16040714439) (lf 16040714439)) (node (lf 136905708339384) (lf 7453376403172240179226) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 120409073901723) (lf 981886979388424203) (lf 120409073901723) (lf 120409073901723)) (node (lf 12416639129) (lf 128657490919452) (lf 12416639129) (lf 12416639129)) (node (lf 1794139) (lf 1053959974776651860) (lf 1794139) (lf 1794139)) (node (lf 3522841) (lf 891813893100847152) (lf 3522841) (lf 3522841)))) (node (node (node (lf 581639) (lf 3277151) (lf 581639) (lf 581639)) (node (lf 15235113123) (lf 1117012563684425818) (lf 15235113123) (lf 15235113123)) (node (lf 141300197695665) (lf 8486340042399976734772) (lf 141300197695665) (lf 141300197695665)) (node (lf 15772442787) (lf 87970325725196) (lf 15772442787) (lf 15772442787))) (node (node (lf 5436088337) (lf 11542953995) (lf 5436088337) (lf 5436088337)) (node (lf 96218878664867) (lf 8264979098121896673304) (lf 96218878664867) (lf 96218878664867)) (node (lf 1477237857751474184) (lf 1008918478931623990) (lf 1477237857751474184) (lf 1477237857751474184)) (node (lf 909393) (lf 828759098526138390) (lf 909393) (lf 909393))) (node (node (lf 84022336846697872777953286) (lf 954862086109429812) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12148170915) (lf 954863182198259740) (lf 12148170915) (lf 12148170915)) (node (lf 1008921229322158224) (lf 1053958873922830400) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 140753999085758) (lf 104464342564896) (lf 140753999085758) (lf 140753999085758))) (node (node (lf 2214846491) (lf 954868683447631936) (lf 2214846491) (lf 2214846491)) (node (lf 1414164371814563866) (lf 837769597792239670) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 999920078253801626) (lf 1053965472737525850) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3227941) (lf 936857586492899398) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1138699) (lf 3391859) (lf 1138699) (lf 1138699)) (node (lf 12148056197) (lf 819738698689249304) (lf 12148056197) (lf 12148056197)) (node (lf 1728707) (lf 9150485879449511854132) (lf 1728707) (lf 1728707)) (node (lf 108203214782563847118569510) (lf 1044936278015803404) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 1812127763) (lf 117656804573212) (lf 1812127763) (lf 1812127763)) (node (lf 97318390292621) (lf 963882480644571160) (lf 97318390292621) (lf 97318390292621)) (node (lf 129207314784459) (lf 9150566945342316298294) (lf 129207314784459) (lf 129207314784459)) (node (lf 2023651) (lf 8560181045397803286550) (lf 2023651) (lf 2023651))) (node (node (lf 7896026202252887867526) (lf 1116991672963498036) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 103916265447573) (lf 112163071459356) (lf 103916265447573) (lf 103916265447573)) (node (lf 14430134419) (lf 7896161336625625464904) (lf 14430134419) (lf 14430134419)) (node (lf 3318163) (lf 8560181053094384680996) (lf 3318163) (lf 3318163))) (node (node (lf 14966579355) (lf 963880280480464968) (lf 14966579355) (lf 14966579355)) (node (lf 12685107381) (lf 1008911881190768704) (lf 12685107381) (lf 12685107381)) (node (lf 52232909938767) (lf 82472499068936) (lf 52232909938767) (lf 52232909938767)) (node (lf 3391797) (lf 7674755370644922777670) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1335431) (lf 3506497) (lf 1335431) (lf 1335431)) (node (lf 106113677910169) (lf 981901276059746388) (lf 106113677910169) (lf 106113677910169)) (node (lf 12953575599) (lf 1117009267364134996) (lf 12953575599) (lf 12953575599)) (node (lf 193520556818512) (lf 1071957875511640072) (lf 193520556818512) (lf 193520556818512))) (node (node (lf 918828891648401546) (lf 116557292929035) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 11879637157) (lf 1008900884732313624) (lf 11879637157) (lf 11879637157)) (node (lf 1745029) (lf 9150566944242804670516) (lf 1745029) (lf 1745029)) (node (lf 15638257865) (lf 6125039689778361270292) (lf 15638257865) (lf 15638257865))) (node (node (lf 29139004465157) (lf 105564660129856) (lf 29139004465157) (lf 29139004465157)) (node (lf 11879702699) (lf 9150593950447406153752) (lf 11879702699) (lf 11879702699)) (node (lf 5302214727) (lf 1117004870257147962) (lf 5302214727) (lf 5302214727)) (node (lf 16577781975) (lf 828755800259641370) (lf 16577781975) (lf 16577781975))) (node (node (lf 828750302635278484) (lf 128655075401782) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 7010591510958326464662) (lf 15705145372) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12618104422856248672278) (lf 981902380201885782) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3178773) (lf 114360350015526) (lf 3178773) (lf 3178773)))) (node (node (node (lf 10000343173) (lf 3490133) (lf 10000343173) (lf 10000343173)) (node (lf 6644080675) (lf 1035945571368353878) (lf 6644080675) (lf 6644080675)) (node (lf 106115691421873) (lf 918834391621746740) (lf 106115691421873) (lf 106115691421873)) (node (lf 1153045214430625952) (lf 7305586270103599759372) (lf 1153045214430625952) (lf 1153045214430625952))) (node (node (lf 1695903) (lf 954846693215076376) (lf 1695903) (lf 1695903)) (node (lf 15637815433) (lf 7084369463003828371480) (lf 15637815433) (lf 15637815433)) (node (lf 7896134315035445444742) (lf 8043645207327418089526) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1071985919098699946) (lf 122055723565076) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 954862087250813074) (lf 136350985707640) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 11879686289) (lf 864790088797028380) (lf 11879686289) (lf 11879686289)) (node (lf 5436465225) (lf 8043681241621995257920) (lf 5436465225) (lf 5436465225)) (node (lf 17181671612) (lf 114359544709146) (lf 17181671612) (lf 17181671612))) (node (node (lf 981886983952621706) (lf 1035930175722176523) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 106115288703129) (lf 1117015860944044060) (lf 106115288703129) (lf 106115288703129)) (node (lf 1558297154224275482) (lf 8486511196778003169364) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3375389) (lf 104465416306736) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1630343) (lf 3408225) (lf 1630343) (lf 1630343)) (node (lf 160532187619362) (lf 1117015861950873696) (lf 160532187619362) (lf 160532187619362)) (node (lf 9445602264933595545776) (lf 918839889179967540) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15571108004) (lf 7305658327697637818380) (lf 15571108004) (lf 15571108004))) (node (node (lf 11879456909) (lf 98965375057948) (lf 11879456909) (lf 11879456909)) (node (lf 129204227498147) (lf 7822284261949826400280) (lf 129204227498147) (lf 129204227498147)) (node (lf 15638077641) (lf 8043735279319965663286) (lf 15638077641) (lf 15638077641)) (node (lf 860241) (lf 891813891356016662) (lf 860241) (lf 860241))) (node (node (lf 84023517546408279781031942) (lf 981883683873701940) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12282388627) (lf 128655074705436) (lf 12282388627) (lf 12282388627)) (node (lf 6107603027) (lf 9150548936441364922432) (lf 6107603027) (lf 6107603027)) (node (lf 2105593) (lf 127554087092256) (lf 2105593) (lf 2105593))) (node (node (lf 2080595991) (lf 1008911878707740736) (lf 2080595991) (lf 2080595991)) (node (lf 105016045559963) (lf 981884785868357686) (lf 105016045559963) (lf 105016045559963)) (node (lf 14832853205) (lf 1117021365079048282) (lf 14832853205) (lf 14832853205)) (node (lf 3227943) (lf 13557497930) (lf 3227943) (lf 3227943)))) (node (node (node (lf 614411) (lf 3375481) (lf 614411) (lf 614411)) (node (lf 11611185285) (lf 112160386809880) (lf 11611185285) (lf 11611185285)) (node (lf 15235342531) (lf 1008918478797406260) (lf 15235342531) (lf 15235342531)) (node (lf 131407143526599) (lf 8191210129628363997196) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 10403094675) (lf 126452897726492) (lf 10403094675) (lf 10403094675)) (node (lf 103915728511141) (lf 128656551903256) (lf 103915728511141) (lf 103915728511141)) (node (lf 8043708269824413548682) (lf 1117021362663129142) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1859763) (lf 114359276273686) (lf 1859763) (lf 1859763))) (node (node (lf 18143619768341) (lf 864791193073483830) (lf 18143619768341) (lf 18143619768341)) (node (lf 828761849185206420) (lf 1035933474257109020) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1744981) (lf 1053958874459701320) (lf 1744981) (lf 1744981)) (node (lf 3547567) (lf 828755801064947750) (lf 3547567) (lf 3547567))) (node (node (lf 8191210140627843104918) (lf 1035937872303685643) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12685058221) (lf 954873083708735560) (lf 12685058221) (lf 12685058221)) (node (lf 123710025195735) (lf 828750301493461000) (lf 123710025195735) (lf 123710025195735)) (node (lf 3359031) (lf 114362497499206) (lf 3359031) (lf 3359031)))))) (node (node (node (node (node (lf 548869) (lf 3391803) (lf 122059347443786) (lf 548869)) (node (lf 35736342732825) (lf 116561923440651) (lf 35736342732825) (lf 35736342732825)) (node (lf 35738356244511) (lf 116561924161620) (lf 35738356244511) (lf 35738356244511)) (node (lf 15101321423) (lf 91268592222216) (lf 15101321423) (lf 15101321423))) (node (node (lf 1155085) (lf 3506553) (lf 1155085) (lf 1155085)) (node (lf 56628540203047) (lf 1035911484024258584) (lf 56628540203047) (lf 56628540203047)) (node (lf 14295867587) (lf 8265096207105371308084) (lf 14295867587) (lf 14295867587)) (node (lf 9076870068535266394278) (lf 114358605185036) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 14161207443) (lf 136347495137287) (lf 14161207443) (lf 14161207443)) (node (lf 792728653582860428) (lf 8486457120597125791768) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 114912724082829) (lf 9150449853951027707962) (lf 114912724082829) (lf 114912724082829)) (node (lf 8121147479) (lf 8781695096670051434518) (lf 8121147479) (lf 8121147479))) (node (node (lf 1261025489527685128) (lf 954863182198259719) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 30239992635415) (lf 963880277192015900) (lf 30239992635415) (lf 30239992635415)) (node (lf 22817710100) (lf 8265123239698251857992) (lf 22817710100) (lf 22817710100)) (node (lf 3260681) (lf 909828290939273254) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1597587) (lf 3227975) (lf 1597587) (lf 1597587)) (node (lf 123708011454617) (lf 1035944471588290644) (lf 123708011454617) (lf 123708011454617)) (node (lf 12819292335) (lf 1008926174841929818) (lf 12819292335) (lf 12819292335)) (node (lf 123710025212113) (lf 111059801817096) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 1187975) (lf 83571943637016) (lf 1187975) (lf 1187975)) (node (lf 11879637129) (lf 7084360455804573614104) (lf 11879637129) (lf 11879637129)) (node (lf 47834058006599) (lf 9150620987438333214772) (lf 47834058006599) (lf 47834058006599)) (node (lf 16712016073) (lf 8560009907512451268628) (lf 16712016073) (lf 16712016073))) (node (node (lf 83418980732527781374738436) (lf 116559776374868) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16040452267) (lf 105564659515420) (lf 16040452267) (lf 16040452267)) (node (lf 14027448519) (lf 9150539925943575281722) (lf 14027448519) (lf 14027448519)) (node (lf 206716307161192) (lf 855785094605422618) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 50029859676187) (lf 864793387331960843) (lf 50029859676187) (lf 50029859676187)) (node (lf 9076653868811560468630) (lf 1035944469373550620) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122609976533143) (lf 1117012568046501978) (lf 122609976533143) (lf 122609976533143)) (node (lf 3227927) (lf 7305703380186586021930) (lf 3227927) (lf 3227927)))) (node (node (node (lf 11074183301) (lf 3490135) (lf 11074183301) (lf 11074183301)) (node (lf 11476967587) (lf 1035947767908483083) (lf 11476967587) (lf 11476967587)) (node (lf 106115691323553) (lf 1053942380442861620) (lf 106115691323553) (lf 106115691323553)) (node (lf 1925347) (lf 7010456379322219577356) (lf 1925347) (lf 1925347))) (node (node (lf 2214731789) (lf 1008889885857349643) (lf 2214731789) (lf 2214731789)) (node (lf 1044936279761125512) (lf 8264961083723387158552) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 1646665) (lf 8043681236124437119030) (lf 1646665) (lf 1646665)) (node (lf 131407411994831) (lf 84672461881366) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 30238247673875) (lf 837768490630152203) (lf 30238247673875) (lf 30238247673875)) (node (lf 3691421747) (lf 1008905279020367900) (lf 3691421747) (lf 3691421747)) (node (lf 123709085573325) (lf 1035940077366984768) (lf 123709085573325) (lf 123709085573325)) (node (lf 17248936127) (lf 91270202834976) (lf 17248936127) (lf 17248936127))) (node (node (lf 15944730714125) (lf 1116994971498381370) (lf 15944730714125) (lf 15944730714125)) (node (lf 136902151184537) (lf 954862088592457780) (lf 136902151184537) (lf 136902151184537)) (node (lf 121510733373595) (lf 8486484176279750525014) (lf 121510733373595) (lf 121510733373595)) (node (lf 3211553) (lf 127555160834096) (lf 3211553) (lf 3211553)))) (node (node (node (lf 9740205138888510980100) (lf 3359079) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12148056227) (lf 1117019160485757030) (lf 12148056227) (lf 12148056227)) (node (lf 1597507) (lf 1053947878001082420) (lf 1597507) (lf 1597507)) (node (lf 57731273252903) (lf 7305703363693911605260) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 11879587985) (lf 102263909990428) (lf 11879587985) (lf 11879587985)) (node (lf 6862972516324592599178) (lf 7822320290746845429784) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1663051) (lf 8043744286519220420662) (lf 1663051) (lf 1663051)) (node (lf 974947) (lf 1071957876451164182) (lf 974947) (lf 974947))) (node (node (lf 118208171548823) (lf 1035926877187244043) (lf 118208171548823) (lf 118208171548823)) (node (lf 169328347856932) (lf 954865381221548060) (lf 169328347856932) (lf 169328347856932)) (node (lf 6107586579) (lf 1053965470992695360) (lf 6107586579) (lf 6107586579)) (node (lf 17248821441) (lf 96768029491236) (lf 17248821441) (lf 17248821441))) (node (node (lf 6375858207) (lf 1116998269764829248) (lf 6375858207) (lf 6375858207)) (node (lf 102816351084699) (lf 981886984891613242) (lf 102816351084699) (lf 102816351084699)) (node (lf 1008927827197329612) (lf 828739306377019400) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 3195179) (lf 7453376422963449479230) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244351) (lf 127558247841886) (lf 77978150488493595035746308)) (node (lf 53330676293657) (lf 126457528508518) (lf 53330676293657) (lf 53330676293657)) (node (lf 11732417495893667069982) (lf 15705145516) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 14967070927) (lf 93467615510536) (lf 14967070927) (lf 14967070927))) (node (node (lf 1206980094371930122) (lf 3416479) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 11745419427) (lf 819749700382408728) (lf 11745419427) (lf 11745419427)) (node (lf 1679561) (lf 8043744285419708792884) (lf 1679561) (lf 1679561)) (node (lf 9076870067985174806694) (lf 828744804740546580) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1220629) (lf 98967590330420) (lf 1220629) (lf 1220629)) (node (lf 3288719403) (lf 1053959970750119960) (lf 3288719403) (lf 3288719403)) (node (lf 14832771277) (lf 8265042167208377647162) (lf 14832771277) (lf 14832771277)) (node (lf 7986667575) (lf 87971265249306) (lf 7986667575) (lf 7986667575))) (node (node (lf 101715094462613) (lf 981884783385329718) (lf 101715094462613) (lf 101715094462613)) (node (lf 11437512784544503578646) (lf 128656282812444) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1761367) (lf 1053968770064498760) (lf 1761367) (lf 1761367)) (node (lf 3244301) (lf 1044936279760633894) (lf 3244301) (lf 3244301)))) (node (node (node (lf 872488965) (lf 3408201) (lf 872488965) (lf 872488965)) (node (lf 1008911880453079192) (lf 128657088667732) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 35738356162593) (lf 128657894244448) (lf 35738356162593) (lf 35738356162593)) (node (lf 123709890896033) (lf 130851011411976) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 1302667) (lf 810731504870522904) (lf 1302667) (lf 1302667)) (node (lf 12416589989) (lf 7896017195049270280216) (lf 12416589989) (lf 12416589989)) (node (lf 98531217785703672605851654) (lf 8043618185729653817398) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407411962059) (lf 96766955749396) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 117110136283283) (lf 119858310889483) (lf 117110136283283) (lf 117110136283283)) (node (lf 1450033) (lf 117659287601180) (lf 1450033) (lf 1450033)) (node (lf 14966972619) (lf 8265123232001670463546) (lf 14966972619) (lf 14966972619)) (node (lf 140754200477928) (lf 7305766421785276301338) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 85232590957989897410068490) (lf 954865381221548043) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12953526455) (lf 128657222451228) (lf 12953526455) (lf 12953526455)) (node (lf 1108003719927611542) (lf 1117019165116268646) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3408153) (lf 7674737340853250474026) (lf 3408153) (lf 3408153)))) (node (node (node (lf 73735) (lf 3490139) (lf 73735) (lf 73735)) (node (lf 12013854883) (lf 128657491320922) (lf 12013854883) (lf 12013854883)) (node (lf 106115557171361) (lf 7822257255745224917044) (lf 106115557171361) (lf 106115557171361)) (node (lf 15504007363) (lf 828750301761896460) (lf 15504007363) (lf 15504007363))) (node (node (lf 3288473609) (lf 1116976278524854283) (lf 3288473609) (lf 3288473609)) (node (lf 32438747488291) (lf 7379535382582227583000) (lf 32438747488291) (lf 32438747488291)) (node (lf 57729796874249) (lf 9150485880549023481910) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040911055) (lf 7305658333195195957270) (lf 16040911055) (lf 16040911055))) (node (node (lf 47832447000599) (lf 864790093830291508) (lf 47832447000599) (lf 47832447000599)) (node (lf 3959873587) (lf 837769590141796380) (lf 3959873587) (lf 3959873587)) (node (lf 8265082710607389065360) (lf 8043735284817523802176) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 16577716415) (lf 891813892027105312) (lf 16577716415) (lf 16577716415))) (node (node (lf 1279038238836817932) (lf 954868679756480519) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 34638576050203) (lf 1035926881885274164) (lf 34638576050203) (lf 34638576050203)) (node (lf 120410684874907) (lf 9150621006130030886998) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326241) (lf 12752191550) (lf 3326241) (lf 3326241)))) (node (node (node (lf 10268844169) (lf 3457393) (lf 10268844169) (lf 10268844169)) (node (lf 12148121765) (lf 136355146457208) (lf 12148121765) (lf 12148121765)) (node (lf 6644392003) (lf 8043681235024925491252) (lf 6644392003) (lf 6644392003)) (node (lf 65427854647335) (lf 891813890684928012) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 1204243) (lf 13691314204) (lf 1204243) (lf 1204243)) (node (lf 8633913991695749628042) (lf 1053952274168610840) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 129206509478091) (lf 8265123229802647207990) (lf 129206509478091) (lf 129206509478091)) (node (lf 811059) (lf 7674737329858134196246) (lf 811059) (lf 811059))) (node (node (lf 118209782210711) (lf 128654941184052) (lf 118209782210711) (lf 118209782210711)) (node (lf 103916265447603) (lf 128655343173660) (lf 103916265447603) (lf 103916265447603)) (node (lf 14295916691) (lf 954875284611039304) (lf 14295916691) (lf 14295916691)) (node (lf 3227907) (lf 104464611000356) (lf 3227907) (lf 3227907))) (node (node (lf 14966595743) (lf 954873077803057159) (lf 14966595743) (lf 14966595743)) (node (lf 846779546229620890) (lf 954868685662224448) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 53332690034719) (lf 81372987424776) (lf 53332690034719) (lf 53332690034719)) (node (lf 3211569) (lf 114361960628286) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1335429) (lf 3375425) (lf 1335429) (lf 1335429)) (node (lf 87046201075363972919820304) (lf 136353133158520) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 106115691372719) (lf 1008922876307046484) (lf 106115691372719) (lf 106115691372719)) (node (lf 8265145767599913156766) (lf 12349145096) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 774698310208405636) (lf 98965106622475) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 15503646887) (lf 112161730002968) (lf 15503646887) (lf 15503646887)) (node (lf 1745101) (lf 8265123228703135580212) (lf 1745101) (lf 1745101)) (node (lf 66527500755017) (lf 7010456383720266088468) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 46731190542357) (lf 100067101990966) (lf 46731190542357) (lf 46731190542357)) (node (lf 4228243499) (lf 9150566928849641881624) (lf 4228243499) (lf 4228243499)) (node (lf 5436465227) (lf 981896881435787322) (lf 5436465227) (lf 5436465227)) (node (lf 2023655) (lf 7305658335394219212826) (lf 2023655) (lf 2023655))) (node (node (lf 101715631349909) (lf 1035927976698888203) (lf 101715631349909) (lf 101715631349909)) (node (lf 105015642841239) (lf 119860458373148) (lf 105015642841239) (lf 105015642841239)) (node (lf 52232641372183) (lf 1008922878454530132) (lf 52232641372183) (lf 52232641372183)) (node (lf 3244303) (lf 7674737338654227218470) (lf 3244303) (lf 3244303)))) (node (node (node (lf 2483134469) (lf 3391829) (lf 2483134469) (lf 2483134469)) (node (lf 1335331) (lf 1008923973335646294) (lf 1335331) (lf 1335331)) (node (lf 1441187619047604256) (lf 136355146727544) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1153045214564941984) (lf 81373255860236) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 1433735) (lf 864774700399067160) (lf 1433735) (lf 1433735)) (node (lf 15637880997) (lf 1053941279052169240) (lf 15637880997) (lf 15637880997)) (node (lf 127008023060679) (lf 7379562420672666271798) (lf 127008023060679) (lf 127008023060679)) (node (lf 130857656139946) (lf 104463537258516) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 117110136283269) (lf 15704883339) (lf 117110136283269) (lf 117110136283269)) (node (lf 106114751783085) (lf 136350985551900) (lf 106114751783085) (lf 106114751783085)) (node (lf 16040845519) (lf 1117021362931564602) (lf 16040845519) (lf 16040845519)) (node (lf 2105565) (lf 7674737332057157451802) (lf 2105565) (lf 2105565))) (node (node (lf 120409073868947) (lf 1008908580172857402) (lf 120409073868947) (lf 120409073868947)) (node (lf 16711622839) (lf 1117012562409111580) (lf 16711622839) (lf 16711622839)) (node (lf 52232909905995) (lf 9150548947436481200212) (lf 52232909905995) (lf 52232909905995)) (node (lf 3162395) (lf 936849889374634032) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1122439) (lf 3318163) (lf 1122439) (lf 1122439)) (node (lf 8338730055520019054755) (lf 1035951068658057312) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 141300197695649) (lf 1053944579466149940) (lf 141300197695649) (lf 141300197695649)) (node (lf 1908963) (lf 828752500785184780) (lf 1908963) (lf 1908963))) (node (node (lf 5436219409) (lf 11543863324) (lf 5436219409) (lf 5436219409)) (node (lf 102816082665643) (lf 1053944577587101720) (lf 102816082665643) (lf 102816082665643)) (node (lf 14027399367) (lf 128656552149046) (lf 14027399367) (lf 14027399367)) (node (lf 7449944145) (lf 7305703369191469744150) (lf 7449944145) (lf 7449944145))) (node (node (lf 84023517438318590189256710) (lf 954862082686615563) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12148170899) (lf 981884780365135900) (lf 12148170899) (lf 12148170899)) (node (lf 1008921229187940496) (lf 9150539929242110165056) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 140753998954686) (lf 108862389141536) (lf 140753998954686) (lf 140753998954686))) (node (node (lf 2214846487) (lf 963875882433953856) (lf 2214846487) (lf 2214846487)) (node (lf 1414162721943142426) (lf 900819992575541302) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 990912328639266970) (lf 9150593986731289870426) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3309861) (lf 13289062470) (lf 3309861) (lf 3309861)))) (node (node (node (lf 106507) (lf 3424627) (lf 106507) (lf 106507)) (node (lf 1482917) (lf 837753097467166744) (lf 1482917) (lf 1482917)) (node (lf 1859779) (lf 954875283268862004) (lf 1859779) (lf 1859779)) (node (lf 128108608643271) (lf 1071957875780075532) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 3422740499) (lf 119855827861532) (lf 3422740499) (lf 3422740499)) (node (lf 103915460059301) (lf 981896879154085912) (lf 103915460059301) (lf 103915460059301)) (node (lf 129206509461699) (lf 9150593966940080570422) (lf 129206509461699) (lf 129206509461699)) (node (lf 2023635) (lf 8781541974282720559126) (lf 2023635) (lf 2023635))) (node (node (lf 7896026205551489900678) (lf 837769595309211702) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 101716973625493) (lf 954868679756480540) (lf 101716973625493) (lf 101716973625493)) (node (lf 14698569923) (lf 8043735289215570313288) (lf 14698569923) (lf 14698569923)) (node (lf 3449251) (lf 114360215797796) (lf 3449251) (lf 3449251))) (node (node (lf 12819095703) (lf 981894678989979720) (lf 12819095703) (lf 12819095703)) (node (lf 12685107373) (lf 128655746760768) (lf 12685107373) (lf 12685107373)) (node (lf 105784551419033653416149022) (lf 828747002958528520) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3424565) (lf 111063962566726) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1597575) (lf 3522881) (lf 1597575) (lf 1597575)) (node (lf 123705863954585) (lf 1008922871206674439) (lf 123705863954585) (lf 123705863954585)) (node (lf 12953575583) (lf 981902378054402134) (lf 12953575583) (lf 12953575583)) (node (lf 193520556818464) (lf 104462731952136) (lf 193520556818464) (lf 193520556818464))) (node (node (lf 918828891447050372) (lf 117656804573195) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12416508069) (lf 128654404419608) (lf 12416508069) (lf 12416508069)) (node (lf 954875284611940484) (lf 8486511179185817124916) (lf 954875284611940484) (lf 954875284611940484)) (node (lf 1908967) (lf 828750302298767380) (lf 1908967) (lf 1908967))) (node (node (lf 46731190509573) (lf 13691617415) (lf 46731190509573) (lf 46731190509573)) (node (lf 12819243183) (lf 1117021360649863192) (lf 12819243183) (lf 12819243183)) (node (lf 6375989323) (lf 8043735281518988918842) (lf 6375989323) (lf 6375989323)) (node (lf 16577781943) (lf 93468823470106) (lf 16577781943) (lf 16577781943))) (node (node (lf 828746454143238280) (lf 1116992772206690358) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 9076653869361651925158) (lf 136353133035548) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12618104419007622332438) (lf 1117010369023246422) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3195157) (lf 122056931524646) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1122437) (lf 3539285) (lf 1122437) (lf 1122437)) (node (lf 2886000675) (lf 128657222451211) (lf 2886000675) (lf 2886000675)) (node (lf 106115691421857) (lf 7822239241346715402292) (lf 106115691421857) (lf 106115691421857)) (node (lf 1859683) (lf 82472767504396) (lf 1859683) (lf 1859683))) (node (node (lf 1695919) (lf 963853892201398296) (lf 1695919) (lf 1695919)) (node (lf 15637880969) (lf 7379517368183718068248) (lf 15637880969) (lf 15637880969)) (node (lf 8486430125394151096454) (lf 1053947878135300150) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1957999) (lf 127553281785876) (lf 1957999) (lf 1957999))) (node (node (lf 7822230218758660702340) (lf 819754097288069172) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 106114751766673) (lf 900818886352863260) (lf 106114751766673) (lf 106114751766673)) (node (lf 6510223439) (lf 954875284074168384) (lf 6510223439) (lf 6510223439)) (node (lf 17249001711) (lf 122056126218266) (lf 17249001711) (lf 17249001711))) (node (node (lf 981886983751221386) (lf 128655343173643) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 12416622745) (lf 1117019159478976540) (lf 12416622745) (lf 12416622745)) (node (lf 1558297154224209946) (lf 1053965472334872660) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3391773) (lf 7674737344151785357360) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1122313) (lf 3440993) (lf 1122313) (lf 1122313)) (node (lf 160531180961796) (lf 1117015860944044043) (lf 160531180961796) (lf 160531180961796)) (node (lf 9445602264933595545760) (lf 7822284277342989189172) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1892455) (lf 91268860657676) (lf 1892455) (lf 1892455))) (node (node (lf 14026940557) (lf 100064618266652) (lf 14026940557) (lf 14026940557)) (node (lf 129205167038635) (lf 8486367048604578218008) (lf 129205167038635) (lf 129205167038635)) (node (lf 14027399305) (lf 8265096208204882935862) (lf 14027399305) (lf 14027399305)) (node (lf 860209) (lf 909828289865531414) (lf 860209) (lf 860209))) (node (node (lf 87421443301523) (lf 981883680853491723) (lf 87421443301523) (lf 87421443301523)) (node (lf 12550824099) (lf 1116992771199516700) (lf 12550824099) (lf 12550824099)) (node (lf 5704933443) (lf 8265123235300205346880) (lf 5704933443) (lf 5704933443)) (node (lf 2105569) (lf 130852622024736) (lf 2105569) (lf 2105569))) (node (node (lf 4228112411) (lf 1035933474257109003) (lf 4228112411) (lf 4228112411)) (node (lf 103916399583387) (lf 128655075672118) (lf 103916399583387) (lf 103916399583387)) (node (lf 14832853197) (lf 9150621011627589025888) (lf 14832853197) (lf 14832853197)) (node (lf 3260711) (lf 13960151120) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1155211) (lf 3408249) (lf 1155211) (lf 1155211)) (node (lf 12148056197) (lf 954846689523630104) (lf 12148056197) (lf 12148056197)) (node (lf 14161633475) (lf 128656552132660) (lf 14161633475) (lf 14161633475)) (node (lf 127008828350631) (lf 7674737324360576057356) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 12013707411) (lf 126450682527755) (lf 12013707411) (lf 12013707411)) (node (lf 97318390243469) (lf 1117004867975446552) (lf 97318390243469) (lf 97318390243469)) (node (lf 8634004080183119200394) (lf 7822284280641524072506) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1728691) (lf 122055857782806) (lf 1728691) (lf 1728691))) (node (node (lf 13745439023113) (lf 864791188308672523) (lf 13745439023113) (lf 13745439023113)) (node (lf 846776247694688404) (lf 128655745875996) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 22817710162) (lf 9150539933640156676168) (lf 22817710162) (lf 22817710162)) (node (lf 3383707) (lf 7305703377987562766374) (lf 3383707) (lf 3383707))) (node (node (lf 1318945) (lf 128656283328584) (lf 1318945) (lf 1318945)) (node (lf 864795044787683500) (lf 963880282963492936) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 123710025195727) (lf 87970057289736) (lf 123710025195727) (lf 123710025195727)) (node (lf 3408183) (lf 122059079008326) (lf 3408183) (lf 3408183)))))) (node (node (node (node (node (lf 286739) (lf 3440955) (lf 122059750096976) (lf 286739)) (node (lf 53328528777241) (lf 119860458373131) (lf 53328528777241) (lf 53328528777241)) (node (lf 35738356211759) (lf 117661435789398) (lf 35738356211759) (lf 35738356211759)) (node (lf 15101321375) (lf 8191102041038283653128) (lf 15101321375) (lf 15101321375))) (node (node (lf 9887580933094851559428) (lf 3539321) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 10846928735012479320070) (lf 128653061226520) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1679555) (lf 8486457135990288580660) (lf 1679555) (lf 1679555)) (node (lf 8781695141208057757862) (lf 122055186694156) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 12013756563) (lf 136348502523932) (lf 12013756563) (lf 12013756563)) (node (lf 846773498580123788) (lf 1053958871238475800) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 14832738507) (lf 918844287629197370) (lf 14832738507) (lf 14832738507)) (node (lf 8121147447) (lf 828750302701420570) (lf 8121147447) (lf 8121147447))) (node (node (lf 1261025489527668744) (lf 954863185621057590) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 34638307581975) (lf 981894675969933340) (lf 34638307581975) (lf 34638307581975)) (node (lf 14295916693) (lf 9150566955237920948296) (lf 14295916693) (lf 14295916693)) (node (lf 3293449) (lf 936849888703545382) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1597603) (lf 3260743) (lf 1597603) (lf 1597603)) (node (lf 123708011454609) (lf 1035944469373550603) (lf 123708011454609) (lf 123708011454609)) (node (lf 12819292319) (lf 1035947772606201946) (lf 12819292319) (lf 12819292319)) (node (lf 123710025212065) (lf 114358336749576) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 1302673) (lf 83572212072472) (lf 1302673) (lf 1302673)) (node (lf 15637815463) (lf 7379508360984463310872) (lf 15637815463) (lf 15637815463)) (node (lf 56630151028807) (lf 1117021362528911412) (lf 56630151028807) (lf 56630151028807)) (node (lf 2040041) (lf 90169885884436) (lf 2040041) (lf 2040041))) (node (node (lf 83418980840614172431630340) (lf 116559775957003) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12819226791) (lf 109962706092060) (lf 12819226791) (lf 12819226791)) (node (lf 14966989007) (lf 8043744288718243676218) (lf 14966989007) (lf 14966989007)) (node (lf 25233924214) (lf 891813891624452122) (lf 25233924214) (lf 25233924214))) (node (node (lf 50031738724379) (lf 864793392365174842) (lf 50031738724379) (lf 50031738724379)) (node (lf 106115288719541) (lf 128657088217116) (lf 106115288719541) (lf 106115288719541)) (node (lf 1108007568553951430) (lf 128657894506592) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3277079) (lf 891813892698193962) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1220741) (lf 3359067) (lf 1220741) (lf 1220741)) (node (lf 12013838499) (lf 1035947770391609434) (lf 12013838499) (lf 12013838499)) (node (lf 141300197744817) (lf 9150404814656219037748) (lf 141300197744817) (lf 141300197744817)) (node (lf 1859779) (lf 7305604284502109274124) (lf 1859779) (lf 1859779))) (node (node (lf 3288473613) (lf 1035911486239457304) (lf 3288473613) (lf 3288473613)) (node (lf 1044936280432230536) (lf 1053942378563813400) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 57729796874311) (lf 8265042165009354391606) (lf 57729796874311) (lf 57729796874311)) (node (lf 131407411994799) (lf 828750302432985110) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 47830433718291) (lf 837768496066019380) (lf 47830433718291) (lf 47830433718291)) (node (lf 3959857203) (lf 1035926877187244060) (lf 3959857203) (lf 3959857203)) (node (lf 123709085556937) (lf 128656552230976) (lf 123709085556937) (lf 123709085556937)) (node (lf 17248805055) (lf 828755800662294560) (lf 17248805055) (lf 17248805055))) (node (node (lf 18143888187405) (lf 900825487650652224) (lf 18143888187405) (lf 18143888187405)) (node (lf 16711622809) (lf 963869287847215156) (lf 16711622809) (lf 16711622809)) (node (lf 122610245066955) (lf 1053962173934157910) (lf 122610245066955) (lf 122610245066955)) (node (lf 3244321) (lf 130853695766576) (lf 3244321) (lf 3244321)))) (node (node (node (lf 9740205143286557491204) (lf 3457383) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1351843) (lf 1117019159478976523) (lf 1351843) (lf 1351843)) (node (lf 5033746499) (lf 9150449850652492824628) (lf 5033746499) (lf 5033746499)) (node (lf 61029808365607) (lf 7674638245168773726220) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 14027071633) (lf 105562444922908) (lf 14027071633) (lf 14027071633)) (node (lf 8633859947400709554314) (lf 8043681219631762702360) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 50033081278531) (lf 8486466144289054965814) (lf 50033081278531) (lf 50033081278531)) (node (lf 974931) (lf 104463671476246) (lf 974931) (lf 974931))) (node (node (lf 118209782161559) (lf 128654940471303) (lf 118209782161559) (lf 118209782161559)) (node (lf 169328347856916) (lf 981886979388424220) (lf 169328347856916) (lf 169328347856916)) (node (lf 14430150867) (lf 9150593972437638709312) (lf 14430150867) (lf 14430150867)) (node (lf 3162371) (lf 891813892295540772) (lf 3162371) (lf 3162371))) (node (node (lf 10805829787) (lf 1116998268757737483) (lf 10805829787) (lf 10805829787)) (node (lf 855787295844221098) (lf 128655344107578) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1826911) (lf 76974940848136) (lf 1826911) (lf 1826911)) (node (lf 3244331) (lf 7674737351848366751806) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1106053) (lf 3277119) (lf 130857453863016) (lf 1106053)) (node (lf 53330676293649) (lf 126457528238091) (lf 53330676293649) (lf 53330676293649)) (node (lf 11732412989545260630046) (lf 136353133461624) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 14967070879) (lf 96766150443016) (lf 14967070879) (lf 14967070879))) (node (node (lf 95117487743109) (lf 3383707) (lf 95117487743109) (lf 95117487743109)) (node (lf 12282290339) (lf 837764098891923480) (lf 12282290339) (lf 12282290339)) (node (lf 1745097) (lf 8486466143189543338036) (lf 1745097) (lf 1745097)) (node (lf 1908841) (lf 82473304375316) (lf 1908841) (lf 1908841))) (node (node (lf 29139004465171) (lf 98967589650443) (lf 29139004465171) (lf 29139004465171)) (node (lf 3288719399) (lf 9150548914451132366872) (lf 3288719399) (lf 3288719399)) (node (lf 14027432077) (lf 9150485882748046737466) (lf 14027432077) (lf 14027432077)) (node (lf 2040055) (lf 828752501724708890) (lf 2040055) (lf 2040055))) (node (node (lf 88520954929289) (lf 981884783653765174) (lf 88520954929289) (lf 88520954929289)) (node (lf 11437512780695877238806) (lf 1117002666804314140) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 52232641470535) (lf 1117021363871088712) (lf 52232641470535) (lf 52232641470535)) (node (lf 3293453) (lf 7305766428382346068006) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1409359877) (lf 3457353) (lf 1409359877) (lf 1409359877)) (node (lf 1008911880453079184) (lf 1117009264881107028) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 175926223028272) (lf 1117015864433901664) (lf 175926223028272) (lf 175926223028272)) (node (lf 141302345375905) (lf 8781650052977196253192) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 1433739) (lf 810731505138958360) (lf 1433739) (lf 1433739)) (node (lf 11879620745) (lf 8043591147639215128600) (lf 11879620745) (lf 11879620745)) (node (lf 98531217821735768159698950) (lf 8264979114614571089974) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131407411962027) (lf 855785094202769428) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 99516071190661) (lf 119858311290970) (lf 99516071190661) (lf 99516071190661)) (node (lf 4362477615) (lf 119858310889500) (lf 4362477615) (lf 4362477615)) (node (lf 16040714443) (lf 9150566947541339553850) (lf 16040714443) (lf 16040714443)) (node (lf 1153058410315186360) (lf 104463939911706) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 102815008776339) (lf 963872583899070522) (lf 102815008776339) (lf 102815008776339)) (node (lf 106115288719513) (lf 1117010363385823260) (lf 106115288719513) (lf 106115288719513)) (node (lf 1108007568553853078) (lf 136355146989688) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3424537) (lf 108863060230186) (lf 3424537) (lf 3424537)))) (node (node (node (lf 188423) (lf 3539291) (lf 188423) (lf 188423)) (node (lf 15235080355) (lf 1117012563415990362) (lf 15235080355) (lf 15235080355)) (node (lf 106115557105825) (lf 8043618184630142189620) (lf 106115557105825) (lf 106115557105825)) (node (lf 15504007331) (lf 7010483400919983849484) (lf 15504007331) (lf 15504007331))) (node (node (lf 5435957257) (lf 1116976279800709144) (lf 5435957257) (lf 5435957257)) (node (lf 10994520702000933650442) (lf 918836588765986840) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1477237857751474246) (lf 954875283403079734) (lf 1477237857751474246) (lf 1477237857751474246)) (node (lf 16040911023) (lf 91269531746326) (lf 16040911023) (lf 16040911023))) (node (node (lf 47832446984211) (lf 900818890580885556) (lf 47832446984211) (lf 47832446984211)) (node (lf 12282405043) (lf 900819985864507420) (lf 12282405043) (lf 12282405043)) (node (lf 941365585509941392) (lf 8265096213702441074752) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 16040845503) (lf 936849888300892192) (lf 16040845503) (lf 16040845503))) (node (node (lf 1279039888305586188) (lf 954868683179196480) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1414164371814629418) (lf 128654941454388) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 999920078253867210) (lf 1117021364810612822) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3178789) (lf 999903583229689918) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13490135177) (lf 3482023) (lf 13490135177) (lf 13490135177)) (node (lf 11611185285) (lf 94568200765464) (lf 11611185285) (lf 11611185285)) (node (lf 1630403) (lf 8486403092794760036404) (lf 1630403) (lf 1630403)) (node (lf 108203214782563847118798918) (lf 936849886958714892) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1543675923) (lf 116557292929052) (lf 1543675923) (lf 1543675923)) (node (lf 97318390292645) (lf 9150485864056349065240) (lf 97318390292645) (lf 97318390292645)) (node (lf 120410282221763) (lf 8486484158687564480566) (lf 120410282221763) (lf 120410282221763)) (node (lf 679987) (lf 108861718052886) (lf 679987) (lf 679987))) (node (node (lf 6715326495144419672198) (lf 1116991672695062580) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 101716973740181) (lf 1116994970222805020) (lf 101716973740181) (lf 101716973740181)) (node (lf 14698602707) (lf 981896882375311432) (lf 14698602707) (lf 14698602707)) (node (lf 3252619) (lf 7674737337554715590692) (lf 3252619) (lf 3252619))) (node (node (lf 10671579287) (lf 954873081225707592) (lf 10671579287) (lf 10671579287)) (node (lf 855786745484361882) (lf 963875884916981824) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 53332690001999) (lf 5682272789415183171592) (lf 53332690001999) (lf 53332690001999)) (node (lf 3309873) (lf 127556100358206) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1597573) (lf 3408193) (lf 1597573) (lf 1597573)) (node (lf 87046201075363972919787536) (lf 136353133035531) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 106115691372703) (lf 1035944474071318612) (lf 106115691372703) (lf 106115691372703)) (node (lf 1843297) (lf 999900281473581064) (lf 1843297) (lf 1843297))) (node (node (lf 918813498284261508) (lf 100064618266635) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 127005875298467) (lf 954857689203769368) (lf 127005875298467) (lf 127005875298467)) (node (lf 14295867525) (lf 8486484157588052852788) (lf 14295867525) (lf 14295867525)) (node (lf 8121032777) (lf 84672327663636) (lf 8121032777) (lf 8121032777))) (node (node (lf 29138736029701) (lf 102266125246522) (lf 29138736029701) (lf 29138736029701)) (node (lf 4228243495) (lf 8486511163792654336024) (lf 4228243495) (lf 4228243495)) (node (lf 5436465223) (lf 1008918479200059450) (lf 5436465223) (lf 5436465223)) (node (lf 2023639) (lf 91269800181786) (lf 2023639) (lf 2023639))) (node (node (lf 6789122479188201341064) (lf 128655075369014) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 135802505322647) (lf 123158993305628) (lf 135802505322647) (lf 135802505322647)) (node (lf 65426780905495) (lf 128657089200212) (lf 65426780905495) (lf 65426780905495)) (node (lf 3260687) (lf 108862791794726) (lf 3260687) (lf 3260687)))) (node (node (node (lf 2483200005) (lf 3424597) (lf 2483200005) (lf 2483200005)) (node (lf 2617548835) (lf 1035945571099918422) (lf 2617548835) (lf 2617548835)) (node (lf 175926222913568) (lf 6863008549512073887796) (lf 175926222913568) (lf 175926222913568)) (node (lf 9445746397716005126304) (lf 5682272791614206427148) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 1695879) (lf 900803497418096664) (lf 1695879) (lf 1695879)) (node (lf 12416589961) (lf 9150395792063801491480) (lf 12416589961) (lf 12416589961)) (node (lf 118211393151171) (lf 918839889314185270) (lf 118211393151171) (lf 118211393151171)) (node (lf 130857655943338) (lf 108861583835156) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 810731505810817156) (lf 136350985674872) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12953460911) (lf 819754091852234780) (lf 12953460911) (lf 12953460911)) (node (lf 8781650092566125297862) (lf 918844288031850560) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2105533) (lf 108861986488346) (lf 2105533) (lf 2105533))) (node (node (lf 837756402512576650) (lf 1008908580441292858) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 136901614297241) (lf 1035951066443415580) (lf 136901614297241) (lf 136901614297241)) (node (lf 52232909840411) (lf 8265123246295321624660) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195163) (lf 12349472816) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1237127) (lf 3342687) (lf 1237127) (lf 1237127)) (node (lf 1351717) (lf 1035951066443415563) (lf 1351717) (lf 1351717)) (node (lf 141300197630113) (lf 9150422829054728552500) (lf 141300197630113) (lf 141300197630113)) (node (lf 1859749) (lf 90169349013516) (lf 1859749) (lf 1859749))) (node (node (lf 9731940489) (lf 98965106622492) (lf 9731940489) (lf 9731940489)) (node (lf 129204361732267) (lf 9150422813661565763608) (lf 129204361732267) (lf 129204361732267)) (node (lf 15638012103) (lf 1117004869988712502) (lf 15638012103) (lf 15638012103)) (node (lf 7449944113) (lf 96767089967126) (lf 7449944113) (lf 7449944113))) (node (node (lf 84023517546404981246148614) (lf 954862086377865268) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12550856883) (lf 1008906378532012060) (lf 12550856883) (lf 12550856883)) (node (lf 1728595) (lf 8043744292016778559552) (lf 1728595) (lf 1728595)) (node (lf 140753462083774) (lf 114359947362336) (lf 140753462083774) (lf 140753462083774))) (node (node (lf 4228128799) (lf 981890280943468608) (lf 4228128799) (lf 4228128799)) (node (lf 11584834533905444192282) (lf 112162401255478) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 999919527894007962) (lf 1053968771272458330) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3162407) (lf 999907981276201030) (lf 3162407) (lf 3162407)))) (node (node (node (lf 221195) (lf 3506547) (lf 221195) (lf 221195)) (node (lf 1351813) (lf 864774695634042904) (lf 1351813) (lf 1351813)) (node (lf 13624729795) (lf 963882482523619380) (lf 13624729795) (lf 13624729795)) (node (lf 131407277777095) (lf 7305766414088694906892) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 5570224147) (lf 119856096296988) (lf 5570224147) (lf 5570224147)) (node (lf 95119232770189) (lf 1008918476918358040) (lf 95119232770189) (lf 95119232770189)) (node (lf 129207314800843) (lf 1053968768856539190) (lf 129207314800843) (lf 129207314800843)) (node (lf 2023603) (lf 111060741341206) (lf 2023603) (lf 2023603))) (node (node (lf 7896026205551422750854) (lf 837769590141796363) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 846777897163571364) (lf 981890277923356700) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 14698569875) (lf 8265096218100487585864) (lf 14698569875) (lf 14698569875)) (node (lf 3482023) (lf 122056797306916) (lf 3482023) (lf 3482023))) (node (node (lf 14966579351) (lf 1008916276754251848) (lf 14966579351) (lf 14966579351)) (node (lf 12953559221) (lf 1116998272247857216) (lf 12953559221) (lf 12953559221)) (node (lf 12913153249393488019486) (lf 7305604282303086018568) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3506485) (lf 8191264204709729747014) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 1204363) (lf 3547567) (lf 1204363) (lf 1204363)) (node (lf 123708011454623) (lf 1008922873824018516) (lf 123708011454623) (lf 123708011454623)) (node (lf 12819325111) (lf 1035945573582946390) (lf 12819325111) (lf 12819325111)) (node (lf 1585320401457250336) (lf 8191210127429340741640) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 385055) (lf 119855827861515) (lf 385055) (lf 385055)) (node (lf 11208532105) (lf 1116987275789402136) (lf 11208532105) (lf 11208532105)) (node (lf 1630279) (lf 1053965470187388980) (lf 1630279) (lf 1630279)) (node (lf 136904835915977) (lf 7010483405318030360596) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 46732801187861) (lf 13691617291) (lf 46732801187861) (lf 46732801187861)) (node (lf 16040468655) (lf 98967589650460) (lf 16040468655) (lf 16040468655)) (node (lf 6375989319) (lf 8265096210403906191418) (lf 6375989319) (lf 6375989319)) (node (lf 16577650871) (lf 828759098794573850) (lf 16577650871) (lf 16577650871))) (node (node (lf 828750302635278472) (lf 1116992771199516683) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 9076653869361651925142) (lf 963886874261880860) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12618104422856248573974) (lf 1008926176989413466) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3227925) (lf 127554489745446) (lf 3227925) (lf 3227925)))) (node (node (node (lf 10000375941) (lf 3359063) (lf 10000375941) (lf 10000375941)) (node (lf 3422871587) (lf 1117010364392734806) (lf 3422871587) (lf 3422871587)) (node (lf 106115691389105) (lf 7896026217641687826484) (lf 106115691389105) (lf 106115691389105)) (node (lf 6913024067) (lf 6125012663782550487052) (lf 6913024067) (lf 6913024067))) (node (node (lf 7600842271574581133446) (lf 981868290710913048) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 828759099600830600) (lf 918834389742698520) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 8486466154191170060422) (lf 9150449851752004452406) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449927759) (lf 828747003898052630) (lf 7449927759) (lf 7449927759))) (node (node (lf 954862087049461892) (lf 819754091852234763) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12953460881) (lf 112162266054684) (lf 12953460881) (lf 12953460881)) (node (lf 6510223433) (lf 963882483328925760) (lf 6510223433) (lf 6510223433)) (node (lf 17249001695) (lf 828752502127362080) (lf 17249001695) (lf 17249001695))) (node (node (lf 8043618172539877081226) (lf 1116994970222804999) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 16711622837) (lf 136355146301468) (lf 16711622837) (lf 16711622837)) (node (lf 1558295504352788506) (lf 9150593983432754987092) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3440925) (lf 108863462883376) (lf 3440925) (lf 3440925)))) (node (node (node (lf 40133852209157) (lf 3490145) (lf 40133852209157) (lf 40133852209157)) (node (lf 1315079680977813508) (lf 1117015862219309152) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 9445602264933595480224) (lf 8043645206227906461748) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 57731273482311) (lf 7305676342096147333132) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 10805715081) (lf 100064886702108) (lf 10805715081) (lf 10805715081)) (node (lf 129204361715875) (lf 1053947876122034200) (lf 129204361715875) (lf 129204361715875)) (node (lf 15638012041) (lf 8486457137089800208438) (lf 15638012041) (lf 15638012041)) (node (lf 663601) (lf 936849887629803542) (lf 663601) (lf 663601))) (node (node (lf 100615582834835) (lf 1008905281637974068) (lf 100615582834835) (lf 100615582834835)) (node (lf 12550824083) (lf 864793387331960860) (lf 12550824083) (lf 12550824083)) (node (lf 5704933395) (lf 1053962172457762880) (lf 5704933395) (lf 5704933395)) (node (lf 2105537) (lf 7305658340891777351716) (lf 2105537) (lf 2105537))) (node (node (lf 6375596059) (lf 1035933476740448320) (lf 6375596059) (lf 6375596059)) (node (lf 105015911276715) (lf 1116992774689718326) (lf 105015911276715) (lf 105015911276715)) (node (lf 15101305045) (lf 1117021365481701472) (lf 15101305045) (lf 15101305045)) (node (lf 3309863) (lf 14899675230) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1269899) (lf 3424633) (lf 1269899) (lf 1269899)) (node (lf 1368103) (lf 963853888912588824) (lf 1368103) (lf 1368103)) (node (lf 15235375299) (lf 1117004869854494772) (lf 15235375299) (lf 15235375299)) (node (lf 135805726941383) (lf 108861046964236) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 14161191059) (lf 15704580124) (lf 14161191059) (lf 14161191059)) (node (lf 103915728511117) (lf 7896161310237346398232) (lf 103915728511117) (lf 103915728511117)) (node (lf 8634058123378647646346) (lf 8043645209526441345082) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 135255098540210) (lf 127553416003606) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 18143619768329) (lf 864791193341919286) (lf 18143619768329) (lf 18143619768329)) (node (lf 846777897163456660) (lf 1116998268757737500) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 186922681647124) (lf 8486466154184659615816) (lf 186922681647124) (lf 186922681647124)) (node (lf 3178761) (lf 96768163708966) (lf 3178761) (lf 3178761))) (node (node (lf 35736342749213) (lf 1117002667811340360) (lf 35736342749213) (lf 35736342749213)) (node (lf 1564735) (lf 981894681473007688) (lf 1564735) (lf 1564735)) (node (lf 15101321435) (lf 828752500516749320) (lf 15101321435) (lf 15101321435)) (node (lf 3424567) (lf 127556637229126) (lf 3424567) (lf 3424567)))))))
set_option maxRecDepth 524288 in
private def p35021 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1cea3f1c7e305a1441602b81e9032205ba3eed13300c106260f4805703121f72820c65100513e16287854e8fdb033488247e58e221cb22f9c7ed0fc907760ee8051070e44ba230c62b2081103e2f9815b0f52118420745f38be644e420744c380b6130a408c0e70a9d118642a881088b3118439b84589dbb3e141c38edc800f078400347b591121ed2892c5290a251f7e00691250fbd4566077817b02a5455e31a8552a2ab03ec014515383d202fa816c4b50b591e5e01e902c8513014414440a18f2e02828a8c0e9229f149c05f47d78fae022a8a6c337017d452e410877ea2930ecc1ce50d9862643628a3c081063602fa8a2c0e5045543de05090f702a914060418500a2870e1c0035141805a022a89fc7830fcd44f602684c909591dbe066851f0cca132c026876e8f231e4405050dda1ba0a2289cd139014121ce44688730de144ee026913a80d30134034513b8062018287fc17f01960c3c00350e7809a43ba003c04d21fe21543ef8287000e000c87350ff809a1e1c3d490fea2731e5c407c869101d44de3d287b8a1d3003405090e90ed520ae409882a8faf1f5c05047938f26028289ad12b086d44ce8878210810f0134061808700c644c63c1878ca25f03cc0a942cf879a0b3a896c5610bd216ea879c079059d201644688048fd31fa442a878e85fb01f406d82fd21e544ae43f8818a253449c55a8c89022a2d22893d127022604645d35127960e047c543512590aa1dc2891c55b21a11de63bc883aa14b155430e4849911a2122401d0a5100521fe440887e8f331e640504835911a20d2890c17b06cd1fae1a383668fc71f8c3f583308efb10bc3be8802a23f0a6c1ce511da1760d9288dc34706c944661a383d1222f200c447887b0e49445629480be8ee7035c3b9510b868e442a889c2d1014243a43f2511191121f8a3edc8790fb5443e3e3878390f21e0a882c0512209443602780a121ee056a885c36521360f42884c88f1005441e85d8724a0ab00ec82a5105805e0182880c347217b42f4392478b91161e2a879c041012920a644587e4904b014488047d78f2222243c4477380fa00e404a47698fae1f7c3b487730efe20a487947958f2a02823b7c0a10f221e543b4876f0efe2094879d0f300c9440e3ef88551051440611e8288a1ff01840008152a1fb021c198878b0fdb222c3f650fb810643e629180bea1eb43d405047a590f21e9287bc7a510f21e5287ac79720a6054a3f7c7730fdd43ce00284ac8f4322243d050f1809e00c4065817f21df0184436c0a110da1dfa871d0e30fad43b60ed8152a1d722243eb47b791161eda410c889104143a64458792837701fc0dd47dd81f205ba3d3c7a710d21f72873c15300c243963d090e391121dfa870c7c50f3b222c3ce50db8102436a825c0832095437e3b987dea1bb1f7c05087730f31436e19182e8a1b308f4143486d91121e423bbc77710d9435e2f38636a1ab09d483141bf80fe06fa400c53f0d2e41c23bdc77b1001426e84d8802849b093412786fea1a714fc30d50d18afe433e41d87270ef31de444250cd844202fa865c06d033d4326103861ca18f059c1d050c58e061a5439150c3834e0722860c83b068e1de43fb8366a17f04340cc5083a106200a85ec367217721f43f9c88d0fe542e643e87268eeb21fc3ba8819085d42de2ac857ea16b1c242548598a1670d3c1bc50b18ef2217c30e50af8dde0d9a40ac24900511df63be8814a15b20dc2bf50ab903610c2854c55b0b75429e1068430a14b1df440a8430a14710c41c690a1902a1fee44787faa13f186c41a888d10b5427610584308feb1fd421887751031426e44787f0a1330d141b3509780de138a84ac5dd0e75424e0a6838ca1230f0c398487590ea1bc2847c7bf106f220441b4847908e223c3dd508d8e1e1d4a3d8c7790f61422e4268861101142264199087911e211a842c8472107223c43d50818eea1ffc1c6507f906620fe447883ea0fb0fa41f5835d05cd41ee3df907991021fd283bc253064a0b9a83ac70d029a166a839c32305c941c6391906f8c36155643f888110b9152e2a580ab0aa941b62ac857ca0d7004c012849ca0d3091c12283ec85eb091417a82e4a0cf104c1f4506586e203f409b45af88ee16ba831c3b920c30fdc1bb505f9c4e131c71047eb91121faa82ec3f507d91cce3878732a0b71d7c82cc3f90e75415e02d84bd0e3612ea82ac05501be064c038505390d21e9a828c3f306a20dda827c0b1016e00a2124c24704921bfa826c05b0a5612ea825c52d0a01412606f81e9031e08a2823c535017d41162f08512a0871bcc37c85aaa083149c81fc1ed0c2940f606f81e9031e08aa81dc0f9027108ce05280b3045d08b611980a7045940e65fb83f51a0940de3878730a06b18ac819c5270aa540c6227862f81ca0d022d7c0830a5613ea2d4c5af0dea16a2314c62f0c5a1cea312c6290c4a1cea817c1ed045208ac3b286270e7540ae2d585a90e361352292c08308e240aa26ac52500b6135423784bca05b015407184dd00e140ae281852309f540a62b885730dfa09f61bb827d04d600a2813c24b05c940962f0873aa0471bf437a83b3052a0e82810c7050e4d407e08481b8a03b1c1c393501b8ad615b40145019869a10041e7501784960c8414c50158bd215842dc50138a7e36a2808c4a9099d) (ReplayFast.packedGroup 6 0x24c439d807700f20fd41fd91d2a3d30fd439d51e78e0a1c9c8efd12b0861259619586d091fb0f5c52b88fd12ca29148ef8a0ea3cb047c0e651e384ea0dda8efc3d714ae17fc4988a6109e61cec2e985cf07ea410437a81f10ea9475e2798a0e92cb0f5c52b88fd00ee01ec2de85bf0bce155c2b08a390e2e169c26a863091fb01dc03d85d90bbe25921ebc07700f6477c1eb8809109a475a1ebc8fd23be01dc03d83d713ba3b743dd908723af283c2ee85e312cb29148e38a2691930ffc21843d7a3be0f5c03b807b23ae1d542f388c90f76421c2de8a450bba283a464c73900ee01d40e681cb03fa081c22e88c90776259408f8a270bc6283a8efd1df137623f403b80790e7624c41fd905b12ca27741a38edd07aa478688487baa3bf1cec1fa8930a3bb0b7435a51db87aa26ea8ecc6450cb5475e03b807907fe0f4c20989baa3ab0b741f351d3937625948e8c34707a9473e19c845a9dbb01dc03a85c487af1c3c5338719132a01dc03a83d713ba407443e87bd1db9473603b80751dbb23f42e2c20b03950f5e38b8a390e1e299c38c87010dee01dc1eb85c5148a44b48e5884a8b8b265451c807b239a26ec1f8906707ce1cec2e281b3036a405c2ed88fd02ee289c2ac8edd0e4e21f441a857f022a047c46483bb12c9473603b8079069a47341ea43d78e1e299c38c89950e0201dc03c83ff082626ec1a683d7239b201c8e5c87f0e4d472629786d0a38f156c2df51c58e2e1d628e1c07d01b202fa8e0c5dd0ba946fe0218096a37b11c4280518181ce46028a5c0cf0186033473344ad895a452c03251bb83da039c8a751b98066013c06291b510d246de3d08788a36b071c04451b38c961aca8d8c039012d46be18f85290da1442e03f86050bfe02fc881c0190371182630490d98ade173a81ec1ef020206da0c7d03d031e46b40b848438b92407a31cc6390e6a18ca3eec42d03ae1f72412c3b302ed15760f0838702a5049e8818313047a013403c802f0fda03bc3bf87810ece43ac888879d21b22094879870b070a0e1c31f910b07a2049c403855d108546b62b785d90bf6173a8d5c1a102dd46a607d91a783ce06da8d2c46f0b4a45ca820c1b7037604242e750038ca641027fbc66910e53fce7fb85190a3e3fca7fbd0030a2e3fda8d1c2ff0e75468638c875088f71804318447988f611e437f47a7870e07743d382869f9721e414447a984b21f543d44edd9dba3f2a8cfc4750939115e22b844f0e7546762ad85b8a1c708dc89d90e3050d466e379872ea3330d3c1bb519789ae12f28cac05703ea02fa8c9c44b0e75464638b875d0c021d528c7d1310111463602280f906ea462e0c68136a31307dc0b751878d921d428a9c05722a546160619183805a01828c0c62b045d45fe3af8752a2fb178c39d504783f2411a446c23905a2223412e517b8272050407e8376a2f303e40bb5177842602243c587c4a08f0cac8235175a21e084a8b9c531097545c61a383cea2df178c2c5516d83fa0662221c4430e7545ae237849ca2d31e843cd513782aa44dc0d5515ba2b610a28b3c6450d7145961e58428a2c714cc8b0c46f0979440e066830d2205457e387872ca2bb10a438b915b86561d428acc7170ea1450607c816ea27b1e0c030511983a6070401787dca20708e401882d1227e018287fc0e7045511d623a84730dfd43f603090e521d943c63ad9036a1bb1d7438b86010ea1223e3fd87f0911b1f4c3f3488b861e2226063803510ed22062ad857c874718a42a9439b87361bdc1d14879a20612b2207c1e5081d1f8e18687e290ef01d487e47d780ea1f5a43ac05121b921c638391188edf0c3c3b7476980a61da2437c1d521e10b3e03c82ce810f01d4043486983aa4562433c1d521fd219628b913c90c301d48a04065809a0192030c04d00c1019e026806680c7013403141a980ee06a2143c051050d022e03a808a85a301e416841ab80ee06aa0d6c077035912b602984ac8957014c25544af80a612ba145c0510515056e027815a82ab013c0aa4157809e055a0acc04f02b1054e0278152811301d4044408d80ea0232421c88110e9207e44088428fff22043ff47af91021eba3dec88d0f791db643c876c8fa721e43e9479f90f21e7a3c8c8890f211d9e4448766903b207c40e480b903e202a3fcc81f0ff11f0e40f87c28f67207c3d9485f90c2217a426c8611099211643088449077218441d483190c220c23e0c8610f81215e4378866905f21bc4174771911e1dc242ac88f10c9204e40988568fab21543ea485390d2214a3e4c8690f911dae445876a8fa3222c3e846f190ee1bc23b8c8710de100363b8800c8edb1db4006476b8ed600323b3c76700191f76065804d0fb9436602890d8a1db03cc02790eca2731c443985077810241da839c08120e54196022906485eb020417a503581ce40d227dc08309f5027603e809c813301f404c44fd810613f227fc08309fd0a6602c829885db020417642e581020b92173c08105cd0ba604082e8a04f020481342eb81020baa25ec05b097905be02b816e82eb015c0ba417780ae05da038c05500e1025e03e8096812b01f404a409b80fa026a0b9c05702e505c602b8170a03f01fc80f41b980fe06e20dbc07f036d06f603f81bc897f016c25f44c180b6130225dc05b0975413623b904ca02f016480b512f8eba)) (q (ReplayFast.packedGroup 6 0x1ce472748df8e7201f404088df08023a54473488f8ef62504447873900fa020474ace4f11a9223e00f80ad02de223c0c6818924d539861a687072101284e041808122ce284a4bfc08300fe4982447c77b128225e44bf8e610e72007c056816f0286020c03e808107823a542228339126a1ae437d83791222223c94281c1038a393274ac739010601f4040830722ce24d2730c73900fa020448a8e4f86720c1a4bfc01f015a05bc4bf898f8e721cd40c6818908b925fe00f8e33220a01f403f8eae92831dec4bc898f128225fa4ecc26d0611250639c807d010224541838309065a095c21788170fe6446c1368940931f1dec39c8979028601f4040834d0e0e263c473838d0ffe2064217832d060e23524c7c0ad015e10a44bc801f02de05dc051808300fa263c4ec91ad045e38cc0c6925f00fe3c92719c07d00fe38cc74a49d9a4b627624c7c707069a23de0a1927e8ef702b400f817724ee25e40a192750ef6263c47b834d1c9e0ffc9404e4f9c9e398494792869cc301f404083cd1cc207147554e4f80fa3c2475a81c51cf138ce7198e9f038a393a784c07f1e5d27664bc88f7131e1c1c1a68143015e02b403e842913b21004851838d1c660f4440287fc8ef702b400f817724ea25e4057928308521dec8c880ad014608bc945477b8e0e0d340a18f0911ce10043bd4f09803e069c94692869d2b3a547845283803e49d44bc814300fa01fc944910521ca4a0a947c01f251b44149335283a506237a944d27512f24a24945c8df034e4a1a944c0ad003e05bc0a183c125054a1e03e807f24fa3a5a941d28307fe49ca942c07d00fe3c1c72181c71d254a0e1a692818e0e1dee1c687270ef6221a93fc1a721030f448408806a4fb3c340e38e4aa4eb02b400f897902de050c057810d031a062493a83ff08521d7c93e813324fe223c93588daa4ff416c48a527d803e00448eb813ea4f7180431a52798aa6144a92dc189003e02b40b7818d02ee263c47b925b13b13d4e7978f53038639e293bc08300fe15bc2ea5275815a007c0b7818d24e625e2447c707069a0d9c447838ca4e7020403f8f2b1f520f347e650a38e0e0d3420090a2a4e3156c3f5926f8fee20ec2c1497992f22392934c7790afd26de1b387f9110e40724bcc9b712f21d7c4db897924d2245c90ac3f9242949b639c8462a4d701f403f8f2b1ce2070c7a85269936e0624933c07d00fe4392932c7110ec61cc24dbc01f015a05bc1e089b69d2b3a540e38e449c6707040e18e32a4c7071472949b7934e02b40578429003e05dc8c889b7041625e40b7818d032201fc786807d1ca60714751525d8e221d6c3984979934e25e400f80ad02ee02bc214925d24b549862b7860b0bad4976056801f02ee02bc21480a3232208ba757cf251cd60714757525b80fa496c92f840124b9497e73581c31e9549768c889b704163d4292dc07f1e0e3c941058401232226da92cc7170ea943967598f2b038a39c20a9d0e502a51b9637286eb0b31495e88483cea4ab094412986fea4a74054928c5e91092216c30e524f80a208dc3b3519788de465a926c0f321ed492e2ee920ca49301ec28e8790a48f08dc12c5245825e0dfa921c1f107c606da920c1eb017d48fe072923d83da02fa91dc533098148e612282e4a45b3d547f48fbf247207ac9164fb39e9a3ecc7e4831d83d60c742228428a47311442208fb8a46f403c7cf866b1ffd48d63ae86309deb015c77a5233a45602fc03f83eca463477c80e4ef580b616a2331c5330ea10e467798ef50cc63b321c4c3890dd20e42917c1db01e606a2916c31d085148ae0408323017d44fe40b8430a1ef013c87b50f3a27e43ca914c23d21e5489e0248028a44b1d743a852238e3a1bfa2f9c30d066217cc8795221861a08e4168521f83de04040bb521d8a621302903c52b240d486e0f883e3064610a290cd0791031485e208835707cd485619c8462a42709b41bb521182660eec1bc520f8bbe1cea906c56f0ba1050607d81b682770504009813aa4171ef442d5209864a0bd2903c47709794816353872ca407010c284920188e212728ffc5db23fb15a42c551fb86a20fb28fcc27906f947de1dd837ea3eb09d41bd51f382ce47c638f85b0a3df0fdc13a837ea3db1d9431851db8ace162a8ebc3f70e75474e1a7837aa39b201c83c87eaa3971c7c0b3839ea15b0b7482e4a67906e201a530c6450d65295e2ee84f30b9d291642d861a94731c7c0b385aa944f0d0c1b34a0f8c9200a24fdc07700f6471c2ad90ad1095277642d885d106a21fc2bf86e70e4d24c6106862287af0f5c3af89dd0eba295c49888090f8247324ddd1eb06cd26563248647005124c61eb875d14ae1d6c5338995126229143058a390e0a179c40089fb091a283a498c3d7132a1cfc3a1807700f2474c4988a610c8a1bfc35a834305ba476a4cac07700f6472c52289bb144e471c425887f132926ee24a8a0e932b472c52291d307ae1d6c5338737203a265438c91d70dfe47b44dd841f0eb20f9c3578a60a3db01dc03c83d523d71ba439351d780ee01e41a1835723b5474e03b807b0aae16fc4258837141e15f424a8a26a3970f5c3ad8a670eba295c3af89dd14c2474c2b78a390e0a472c3df91cca3970f5c3ad91cb14cd474e1eb873523ae173a47ec5690b9d0f5e50788fd109e202c1eb8a570bc2) (q (ReplayFast.packedGroup 6 0x4b72997c0b7014a153a120cebb1c8a17ec75c805500ae0074007862b1d1e3a8c0cc849d02fe143c8818e351d2e070c452423f848208fc3b8532d80aa37b28b6c05500ae45b2995c7790e454bbe30b853f25de131405b80a500aa154c71348318c86196a3ccc6f90de616b2336c83111090516483820b13c903d6187804b0f261e6443a876b21be19b433480f501ee0a1c3b8814510f61c8c4655323862e450a98ec2b91f814bbe991931d0a7e131405b80a500b24bbc2a98f9b056a3dd4018823705723f04066830f26520184871877f25fa43ac144532980ae3bec05980a502f205fc1158f56a64f131405b80a500b64c9a991c53f098a02dc052805b26464c9e2a98ffaa64b0ef409f5323899614fc26280b7014a154c804468b8fe60daa343c68b0de61a1a98ec53f098a02dc052931ca6433f542658fe0a63f3b840bf8f50a63b154c7ee4f0ba0de1ca2728c4c525a5391e7238f0b038a3942723c1c70382391a98dc72926331de48365317832a08aa98ac05b1d6d4c4e0bf8e8ea34714448d153118ace45ba987c4f30d654c3602a805b1c414c2e2208230a613076c92651038166440a983c71725f122ae4558728895b1fd43f5400b8016000c25653058ab242d2974c9ef023e23a20a4c05700aa4ba20a2c149028a43a23b1c71307621d8a981c70f0eb64812980c05b00ae1324777817f1ea94bfe89d877f050a1e4297ec05b00ae3bec7fd83870cd63fb43a7900aa5f73b2c700817f1e814be602d805725ef159c2d652f5878643c2979c3c721e14bc602a8e28a5df02dc0528553200d4bb602a8e14a5d33a349748deb00ae0154975c17b1be14ba602b8e8d00aa37ea973c019001e04e2746d2e702fe060474652e79d3a05f47634fd780b63f5a972c7f306cd4b8e20983f108bd4a96456911b11654a8e95192a4a5c3217c31052df80b2015c20f835707494b7646388b7095222f296dc05900ae0d3c1d052d980b6016496bc6430d114b562ac90b50c3620fc42c52d3816e02942a952d180b2015c20c839aa0ff1564967907f20e94b3e08c90b690eb0c3c43a47698ed20a22850d0a108614b3637c86fd04a94b2e1fa83e8a59308dc963c319051100e601c80d700e14b1682784bca58714cc25e52c18c961aea95fc509257b11c427d52bb8e321d4a3f3c76d0fce0b420adc1db01e6056a95cc04f03c61e6295bc0d901294ad623f86fe8c1317742758608a26f076c07981c102f644da959d1df0e514ac6218857f255f20dc40c52ad844e152431b52ab8a5218c2954c0e70c694a9e29786ad08fe13f2749d03d0b550e5630090dd23221d74722927b1d2618c40c483950ace169c26a867b0dfd485e1f89216a54b229445c811f11594a8e95188d7023223ba951c1150226254a950c05702e2007c05f4847908e072a94fc3f10e754a7638a8750a5371c0c39152998ace1c7c37f52978eca416294ac713076a1cc2949c6e70dd23a7a948c7190832393a947c56f0b9e481c2d8528d8ad218ac2e891a923fd4a2e0f5922aa5130f0c3b152098c8a459c90486b2a403196c0249200a50f1c7c2d3528586aa04b41be52838906124c014527f877a01bc0ce5279808602723b1c7630e5d49d693a888e93b301f404089d8a4eb01f4040833904da0c1248bc26d06fd223e447891691bf045485b488f91be223c49d527388ce43a2447c763111e40da92dc0b10146020c03e9278a12708940cd4e938ace180438b85aa9c630894231492980de067a48ac0830102459a378c6f1122320ec2be48df922a237c494834d0e0e2442490ce9d1d26070c718491b8bb2246a488c08301021c9c43e8921122221cc31e86b912692446041807f0aae156c8e0892e91bf223c45d892f00fe23540d38f2a915721f43f987ea911f0f0c447925b11be24541dc8911078222ac1a6909311a949ae08f926786ce497e3fc88870e4d49764ee861ca4b701f40408917235b0ce41388304a20b0d140898366a147159c38d902ca127044c4db4e458bbe476a71fce371c7e0e1c722495790fa1fcc88d491b810601fc2ff85d291e3156c2bf48bb810601fc2ed891a914f229c47888af023e22ea478c1150226255a453c8a711b6046447850818e1a424a792c7f7107642da784c70d029a04542cd907f0afd3abe2ad81191d3f15fc74ac36712ff1fe441e497980fa0204183491b8ad2175247bc07d01020c22447c93b00fa020474a893b07f201f404082ad060d1dee056801f02de246c1e0891b015a25e43bd888f0ebe007c0bb897f0e2e499448589a114a60d340d383d11012213447b86e70e1616ec53485e70ea21b0c53648f792f2223c3bd80ad003e05dc48d9265121626841a6897f11ee294a74ac3390609393e3af87549c67179c2dd491b911e1dec4bc801f015a05bc0bb80af085238cc48d83c7121538ce92e890b00fe25fc52981a71e49246e0c8818d1c65223e3bd8979003e02b40b78177111e246c4c7c75b12830f1c89c491b934210044f4488f8ebe02b400f817702de1dec447893b11bf0fe403e80811c9d223e1e291388ef725e400f80ad02ee1dec44788df1282246c0d3897f125d246e056801f02ee237c1ff80af014601fc8c8898f068208bc7918f0d085a246a4c7c0ad003e0ffc0b7898f0782499a4a0c77b111e0ffc4bc808100fa1ce41848307055a49ca473c08100fa) (ReplayFast.packedGroup 6 0x16c47c8e471cfa075429f821287bb4c3407a81810196016c02c928d11f207541ee8e7d1cb6133429f8e8111860ae4732886707020f04980830f228639da980c0b501660f6c2144fd3a2ee4c3407a8181021a016c02b80551fa6065c29f88c287bb03d40e3928d11f207549868181019600bc059805b00b20064973853f1f2a06dc1ee83db1f5a3f9c1899142a5cf075495cc0cb114123e607a805b00ae3bb471d853f11f14a3605980a50032003c99d809491f3071c47c5177898a02dc052805b00ae45dc0ea81d303b23b0477891030bfe154a8bbc4c5016e02942a9930d01ea0604065802f22ee44f689e87c6a2ef185c98680f50302032c10980f522ee071c02d8e7ea2ef0294007850f012d0bde052800f05ee02528bac71f0749455e77a8a3ea1bf00cc0e28124a00302cc00c83db036d18ce00e800f0c653ece0e391768cdb1c8c33684d09f4f016c02c871b0d1137c61c38866914305fc43ad17500c1114e22991928e5720f43fc836a84831bf437b85b081eb03d4262801d001e0904319c5e10bbe12722a6c7790af9090612080f5098a02dc052850d0a990bee1058622848303d412085e700b6006400792ed1be20bec98b8633261a3fec7aa93010c32230c2c493248c67179c17d93170a76179c77a805900ae4b9c2648f9b1df63d5c0bf931f26390bee00c800f0c72177c0ca813881eb09042f38ef500b2015c02a82fb1f4e4bb46f880f5261a147c29d8e0f1c4e37cc70280d5061e165444e82b52572380486f8237050e0e1c70e9235016602949738195261503d697680f500b64cc499985e700ae3fec7df8eef0a320c3c15a8f710c664c5c7aa8619114221ba319c0b3014a18c43198765032a08a207ad2ed0bce3bd402c80570a3e096426584c91f363bec7e082b503c61654066931f1eea22740bc805f046e4ca443a863109461cac07a4fa785f609042f384c5016e029402b804b22ae4a34728900109964c847d98e8f1dae3bfc7d380cd056a18a4765854f1d9200c428781d9267238f27d9c4c504820bec8ab928d1ca2400426593210bce3bd47d98ebd1f8a3e9c98f862902fe3d6a7d9c2412002131417d9157251a394426593210bce3bd405980a51f663ab498f817902fe3aec1148ea29f67165426285e71dea02dc0528fa71f654c862f38ef5016e029402c80571d523b3c7cf8fa70b2a3ece7d9854ea00309049468e510bce016c8008eb6a63f147c02581e30b2a227498ac0cd061e1e4487b877f00020182946d15700b64c8417d805900aa493632c82bea2af015470a8e510482179c99690019f4e44ba7d9c2b50a1e0c2c4954fa78e6e4cfc31a4ebb8eca1cec226863485f7015417d8ded05f64c542658ebd05723aca6f8c05b265a3aec75b42fb84824c7c17d900125d90bee39b832d0bce131405b80b50166029402d805900ae37c48ab85530c6a07f422b903104520bc41fa82fb05fe05e48d4924d1db63e0c7b38fa71cda3c9c01882370626030c87e87a707023eca926c05900ae147c7708f891ce23ea479581e30b2a01d4061924ca2af1cdc2f384c5016e02948ab4df18e6e179c26280b7014a37c48abd33f22ad37c639b85e71dea131405b80b5014a016c02b80550032003c7098df10b2a154c31a903111e60fec1fa813f251a46a44d78a33034e37d298fc24100aa4c9c70a92ed098a02dc052805b0aa63f5497685e71dea015c02a8ee10b2a18a40cf931f11794bb602d92ed1faa4cbe2648fdca64f4c9c800453b84b214ea993c73b098a02dc052875d0aa54b9e2f38ef500ae01546fe8e271be618642ca8a34a0030cb415c853b04b24d1229dc05b00aa417c71542598992132c8044241898a090429d933d264e096426482410a761d7489790011fba4cfc31d50018a7644bc120853b200218ac99f8fdea0034cbc120805700aa0064007849525ce067c1b9813e84b3090429d875d04b2016c2628fd5267a4d0212cc53b264e4d1c02d805900ae18ac7ea8eef1f2e3d54065817f03aa09647ff934d1f7e0c3c8a18fe90e9e1b5c800534d80b60ab47b8803100b601647cb80610f021f449a5c23704b90966347805700b63bbc29d9327268e18ac7aa817f019601647cb8fd50a720ad42678f71105a00c411b913b0fe61e043e882b91f7e219c84c8258a6931b0c8d9534780b63ff29a2c05b26620ae47df4fc39fbe403415c8fc2a68707848a153278a76090499392ed098a4cf43ae93418c761cec99fc1950032003c1b98136a67b007400785890bc21272993c0551c2a131405b80a5264e153a99dc3f5036d4cbe262932ea6730c3c11b87d70116129c3c687db05114cde01a87d6a64f14ec12092f10032003c3128373092a04fa977c3c1026d4b7e38392dda20e4262926c3132499497e38c92de8dcb1b943374a1fa4be1faa29dc53b25de1254505453ba5de4c0c52d8a1f00aa14ec262805b25a6417c96e453ba5de4c0c52d853b0996287c96ed2dd0e5114ee977824114164c9c24a853aa62f02cc05293168a7714e4450805b00ae01549998e211faa3bbc99882b51ee20ae47df853b061e21bc7aa819525cd4cd643e87f321314cce02d80591f2d4cc67fd84cd1ffd4b7643e88350b09090602d8eb7265a132c75e932d098a09049698ebb89923ae2120c4c5265a13241208ebb1d72015c02a862b1d1e3a8c0cc817f0d3a)))) (q (q (ReplayFast.packedGroup 6 0x185c262812703c205f407788f910de15740f1851f0b2a0a043d588130bed157609384cb01ea00bc0ff8059201a3e7474390051f8601d423387ed0efe493c15a8f768a2f03d40f0817d024e07fc2cb855d0bce165477a85171179157609385971186078407a817d099203bc0ff810d00b2015c02a9303119606640fe862110c62074728853b1f360f044f282b91f821fb43bf87a10aba10c2461d30314b5165e26280b7014a154c07a81e102fa049c26584c903fe016c02b853b0b2e16a42f38f0b118601647cd83b30d3a264497e8a548b2f049c0f084c90a76132c4ed84a90b2a165c391888510be186c34e8a5493b703d40f0817d024e132c264810d00ae015451a88bd0e52066444281fd12bf217c31148a18862225e1ff87548a2f0f1c51f41e192be015407a810d00ae07840cc8dfd098a145c4378de7038e229228bc05501ea043402b8199098a389c29f88c30c6614163ae863a83c3257c0ff812701ea0154282853b1c4e145c4ed8e471c7622840f088971c3922860778055009643d403a807b1bce22847124897898a015444b863303b637e4800912e9c8f131402a85051c4e225c31980591c0a0e1c70e875d0c621d3c72d8e471c1d396e093850503fe0ae429d4e4780aa1b64716489783fe049c28280f501de257c02a8e270a2e225c11949db80b20154702830f13b538ee02a80d513b70ae4707489780b20154702804b08a211047078e1d061e03541c381e121ea22441d788968a0b257c09380f5098a02dc05285050aa517d621b862310be206a282c0ef0166029402a8019001e185c3158ef51c52078c28f859505021eac40988f30bea16cc0dc8df9038a16dc6f38e250a0a025a4afc05501ea05ec6fe8179016602944af822a936b1bd437e83a492bf131407a81ff00aa05ec6fe863312be1154226873a92bf015407a817902f637f405980a5045107fe07a805503fe21c40be8e1490e3015c77041ff80aa07fc70a486f816e02947c241ff83fe030c26280b7014a4bb42a7850f1ce10f763ea825c83ff03d4017806125da07fc02b8ee100aa049c07a810d098a015c0ce92d30c563bd47ef8595117907fe3bf87a10f0203d40178127021a131402c805700aa012c0cb889107ba3d447708f8911f221a40ea80ef1fb6146c23381fe87bb015407a810d00ae065c448877f0f421e0409384c9005e01640258f4f1dbe3e1c43481d501de055425084a503ff07fc3b5428183c616540aa41ff85021e42093c05b1faa049c986805b03fe0f747df47db8f0201821eec12701ea4c343ed810d098a016c438933111f205f406680b300b601640258f9707ba3fd418787ed08821dfc8c0886f1ff923e600e800f0a06149443ad1ff093921c63ed817d005e016c99987ed0f021f4415a934b1ee121be0f192488fb7016c02b8eee8f6b08dc1878889011210ac3c687d30fb6491c143836307020f221eec0cd00b6016402b8eef1f2e3fa4187934287470ab432d41ff857211440ff832d03fa016c26280b50166029499883a3045205e481883f507660f721d1c0b7014a0e8a1eec05b00b2015c7778e7f245a3e5c17bc0c303b907fe02d81ff0572143c99841ff814a003c04b4127824e016c7aa41dd83c24c8a093c05b00ae45dc09381dd03aa3bba0eec05b1ff64c3407a8181019600bc29f8874824f45dc98680f50302032c05980a500b6016402b8019001e071c0e081271f2a3bb473e8f3503aa02540db83cb03ba0bf41798f6f1f5a44ec11b831321e5077600c80b3036e0f2c02b805b1dda01647ca8fbd10e21fb48a1877f1fce444492192291f59049e07a81c7261a0604065805b014a016402b804b001e13343da81271db63b3471d8ef3012e142415c8eeb1daa21c403d85150fda1dfc3c387910fde07fc1984127803202cc07a930d099a1ed40db81c703ba016c0528059001e049c7c18e5b1f32025c04a82b90a123df47c9807b0a2a0f7417b83e31ebe3e3c188886e87bb0ae415a8302824f075407a8019261a13343da81c1038e0604065805b07ba39b474082b91cca21c48a18e772486049c72f486d8bba144a1eed177261a03d4052800f012e025443682fd05e64bb4266805b12be142415c88f91ee63ec403d83dc92bf145428488f980b60ae47fc486d90da2286052800f0a12025a436c871016600640ea81b70302032c02d88a110da14547fa48a180f201ec7d583e322863f92438c05b00320c3c18b83131f72490c7d2486d83aa0604065802f009643ba3dac1c10302032c02d80a500b2015c025800f1c8e3c547938ec11e72025c0ea85091e660ae403d85151e421fb4187886c83bb45dc39b87390c7607721eec31310dd07768bb930d01ea0604065802f016a02cc02d80591fa60f740ee8085038e23e497388a50a7e3e5479a83c10766018487e877f070e1ed47f39165245d07768bb8fd307ba4c3407a8181019600bc05a80b300b6016402b804b00c21dfc3c287a10f6a1f2494688711f2a3bb479a8869038248bc88c81dd07020f2c21584291fcd21c698680f50302032c01780610efe1ed402d8057099a14fc46183c1077a0ecc1e389db12be264452d834510e23b0494081d301e2070420081a890e30604065802f00c21dfc3d080a500b6016400780ef03aa22840e080951e2a0fd42ae887113694a368bb8fd307ba4c3407a81810196) (ReplayFast.packedGroup 6 0x407288ec345223a1c9a9bfc085039d4df674a92cea6f7068c0e45379829a20f43d98182a6ef1c3c3a84041808202729bac2250c694dce1a28364a56b11f495a53718a5e02fa9b7c3f106ae10441f44f5f8e3a3d7a9b6c6f50ba14dae31e86fea6d3047c9575367865a0c0a9b2c5230c614d8e14a8688a55f4a4c95753618aee06d42e8535f8dee3e929aec52309f94d6e042830aa1e7047c8795359883e1c643aa535788ee14ac27e535584e20c0a7b9cf730ea94d4e82e83e703e206e29a8c34522394d3e84790b6a69b1c5c37f534b8e361a328a1c3f922851a2e3458726a17742ec394534784162a1a2aac61d0aaa1c8a8aac0830b1611c48aa5345875a0e6a9a1d1a90c694d06105933f8a7e188a99ec40124614cee3ad9004a67303d44ff49c781ea271a4fec0f513f94cd60d391d0948b212452253338a9a1ca2998c3ff07154cb62b88028a26b44d439351238232448a994c7f30dde0d92993c8350af94c863af8750a63b426c8b853018a5e0c9498053178e320e72986c7150d194c2e12982450cb54c0617680270a014bf6348929aa5db1a5c39152658c864992973c39f25a707bc08081b8a58f1a3c39452af8e4e4a3643e87f3106a3fe293ed015211242da93dc0e70aa5499634e8682a4c74474394524f8fea4262806c4132019492610581cea0cf0ce4833468b8d1621f2916c11f2459491e014835f1cb715cc37f425984b2396a917c11f023229da916c20b242148a608f9211a132482e90c8436a3df10dc895d12b0e4946d68438858a36341e442551ab822a448a868c55921a146868678584a31f3b540cf500d8ebe40328c0c6230aaa1ca28bfd1d12136446a8bbc62322cb1b7c21b515f823e42da8a1c3390615446608f820b1c8e42da885c69d0cb5434638290d0a2074abc85b50fda66a407287ac83d21e71fe484c50eb83ce02fa86fc119023e2a0a857c0f5129d4236138865aa0ef21f4391506784e20c2a395c11f0e55417e07a88e88e571cac2c249ef81ea27ba818c20b03911a1e3518686a04f082c311920b0391092e125832105d940363ab87550e2a1da2803c11f04163a8a802c70f0ea909be137830aa0030cec1854ff9a15e15fa7fac1f7235521de06388768fc701e43f14a5b818a296a7f3c56f14713f960f9910a831f07a40c747a7862e1e9a77bc6fb1ded3f6e07890de9fa700d40454f098ab23c227e1c75d24f53ef601991b49f73060488c42cf862a0b3a043c02d010d28d60f98a348997036c26543958e2e0e527d9c3f724213ec606e80969f5b07b48c04fab877247ba434c04f10d1218606188609f4b0fc48334f358ebe3cd2799c3511e653e663ad915e93b30fec4ec4f95878a4992421c1f310853e4e35790769f1f1d6c8464f878642409a7c2c47109f9002e335800a9efb01dc03c91d09eef14d419280be9ee71bdc1f34f6f83fa0ce422f47798ef240827afc35707391cce35087329e73104c3a94f3588324aea799c3f307cd3c2e38b917e9def0fa41f783f520ed3bb637e83a09db70d441f983e89dab05d48bc81a08ed314bc19286b10da1002e00587689d9b1c5c2b7860b0b4d3a06305920c9cfb1d743aa4e77808a04fa4c8c99124c63c3272fc5df0b152bae577869115d5096612c905e9cb738ac12cc25926611fb601687ec850f08dc18b82869ca3035c8d849db807603e40c5813891f315a42e848c383e60502437c6ff08ea193c01446778cee4b0a270c0e309c201c23f6c0c3231e01823eed1a108511e4632884f10d6518ce16e830289bf08dc143825f0fa21f62265c2f30513010c04a41ff80ee03cc0ed90e883c300f426f807083bf08ac94b8228824f19ac96340f580ae131409381e11ca2132477d92d300ae01640f0812701ea07fc7288ecf098a01542648efb09963bfc15c8ed710de38f4061802f021a18cc0ef8efd0c561d7431281991d920ad40e381810fba3b2c46189db1dce1ed41da930083bf131402b8e5100aa132477d886f1c7a04340ef81991d92071c0c088a483bf131431985e71d7602cc052822900ae01647288ecf09963bfc15a8ecb046e179c77a84c509923bec15c8ed7061e21bc71e80c3021a23e477b84670a3601ec017804b02f21fb43bf87910512077c8ff91031d89394602b80551be514ee3c687d304b90a2602590eb05121974254853b113a1d9c1de81110a2d391e41a885b0c4538ee4af88849c4b155c2be4a5b80663eca52ac5b30c290e8e15c83a2946b172c0dc47ab816a02941e083408b2f1ca42aec55b0a9914ee50c84a91449145e4ac84a912c50a2e2bc86fe83c303d407781ff024e01640f084c902fa0a2c29d8f9b05723f0406687ed061e1dfc3d090eb056a3dd4871823705120a0497e90068517145c07a81e102fa049c077810d00ae01542cb81990f561574145860111790a2e09384a50952145c07a80ef03c205f402a810d00ae165c0cc87ab0aba224426284cb03fe0164025886f0c4a28d47298f5b1e8a030c15c8f490fda0c3c3bf90eb0f2205441454a3580aa043402b819902fa276c88191ff146a22cc1f992a2946b02cc00c83cb036d276e02a810d00ae06644528991838e070472548c380aa043402b8199016600648eb929f036e22cc45292a323fe22fc0d3927c8abb131407a810d11f221bc2ae47ab8bce165477a88bc8b2f03d408685170c56)) (q (ReplayFast.packedGroup 6 0x2faa6cc1790452039c318537ba99e53349bd8e7ca99b53043ae860119d24c0c67d870529b232f411294cd16b553669818cfb0c0233a438285ff19e215842f394c103fa1d745ad94d90b76069c65891e917b95366425884f10fe2074a6bc7250dba10daa6ad0c329a741ec3f553d18ea60c949e883eb020e06e2a68c2272979533e3878cfb0e2a33dc38086f529821d74348872510fa1fcc5ee873b23d20fec5ad8cb1188a1fac086811f1cbe33828efd1df0e494dee21e937aa99b2b1c94f91d719623114a65c347298b044c933537b96b60894563822703fa266c4cb8413297a32c430294c50dea1c5c9bd8ce8a99313ac2e7537ba98e338408a94c3216e33c441e85d90ba21f0c9bd54c78eba483aa62c9971336089ca5e86050eba4c8429494c10c61530e2ad81150afe423c86154c18bc23352a5fc45b247f0c7c91f54bd883a106c05f54bb8bfe18da9e9c3f127a552e60378167033952de7598e1502fa3b828dccf411d4e395c8dc8ecaa6471ad47c3868c91173edc7b58e7111163e2278bcdf91e5e3c5c9918ec4a96b01fc04185d482d705aca59c5ad291616aaa58c39f053a0e92a3ed47328f952be0af83a0a95b1bd437b810aa957190ca54c71d052a4efa324c64904ce0a3c1ac8254a94f0e6c14d865b294b1bec379839ea947192413394a1851e0952a4fc71d0d11527632482690cb5505638f9414a5d732144408c94a097412c3184e8d8bf648326f5ce8d1bf64bac6f550e1a1c2049272dc71b1cb5526e03f808107d95246041949086370c6c18f86b4a9330c6c17241ef83de05c2a4bc24505d552561a88378a92707bc080816ea92311c40145313a91a3a8c9898deca91f03bc0aa548da91a37cc0c08ec8a91b05ec0be8dfc9fe714747f95257a4ae20ca23ec47d09f51fd63fa8364a91714c425e4f5b9eb638ac7e28eff10ce3e7aa44c5952611521e0fb810aa90b05840cc539ba8824e6c6dc548388de51e2a40c3a128ff041437f547d8e3e396aa3dc65b0df60ddaa3cc35306aa00a2a39c35928e551de0fb819ea8eb02ec25e547386b600a298ac051262951c6942837d06a600a2a37c71f0ae60d6c37f50c78e3e431aa36c16707351fb670a87ed1ce151ae37e839ca8d33f347db842d1ea1519e3a781f7073505b60b691f0a8cb03f407f86fea8c70d6c1ce4caf868e0d146575461820616b2a2fc5770ba151763348770a8b71d2c37f545985ba515e32286b90d6a515629792bc89d313a4822504b8a2613a68de84e92095514e2d691890b4d5146066817d21c5513e23784bea89b1d948eb544b910a4b1aa24c14d1dc1511e1ff92309aaf156c2ac8d568d571d8435554458826464223dc75d08f5510e1928756a743156c9d054418ab615846da53d188424f441f3543f8a92151405f486f8e3621baa1ec8330afd502e38f940aa87718443a853978e0e4e5aa1cc83f10f550de1068dfd02fa3b22a09d4130fe14e462b093910b754ede1b393b70b3550d60a684a91ddd50ce1a2811906cd1a7e34f87e48d571aac3965431876e1cc290cd0a724320d9aa17c7f30f5950b63ad8f8f0a6a40129c8d3910b3550ae2968614a85304342c254278bd2187274ac1191d294fc601393f0a84b0d1475746a58d4a3e62a11c68f0b2d507605e8325283950868968c06a83f1a943f2541d8ebe3c2c30a8756a83704140b954198e2a1d4aa0bc5712699291652285b8a82b15c437f5413a10e16eaa08c20d0c39427e84f88808e5f0f1c39752898d4e4a229bec11926f941f6209907ca81f14e42f3861aa81b0464478540b8766431aa04c5bb280f179c3aa54038e3a500aa02c6f70ea5500e25a8688a8031c5c9e653ff8e0e433e8678880a0df41bc393517582ce45d29fec015004e1272911c64324454fee383870319bd4fe61a2870707154fde6ea855b1b7d4fd607a88b6a7e701540cf53f1804615e49e453efa7ae0f9a003cee11f1238547db8eb31f9a0c5c1c3817d019a001a9f6c3c1033d4fae89685e914894fa62b09074987f1c1c3828c3ea7cf186c8da85bca7cb1174156845ea7c71a5c63753e187d20fac04093d6a7bf01fc04083eaa7bb14d481f53db8ace4d329ecc0ab0c294f5e1ae835f00514f563248254a0fb0fac1f480810dee41f29afd35f27994f4e209845ca0fb1d7c209907d07d64f461928752a79f0f9c7c986fea79b1d7c2098754a7971bf437a841f073d4f261ae86490dfd4f1e34b8728a78b17a45229014a787125460653c18e3a0a54321869d0d094efe34486850a6612ea9dec10d24cd10ce0fe8432a7770d5c20f83e8a7730d5c20f83e6a76f1fcc42053b58b324e4640f884aa6ef1d6c9bb500d87e240343af9390a17742ec1b553b3841618729d8cbdd220a2a729d7c20703914eb638e864f0dfd2fce1f683e906460b9a5f7cbf317e240545f751ef841647ba9d5c6fb07cd4ea68528726a74f1924133865aa74b1c6c37f50ab8f8242aa9d1c71d10dd4e862b08c108eeb1dd4392539f86ae0fba9cec55b273715646e45399823215fa9cbc34510e642e27afc2951ebd4e5608c92aea727008c173539188263dca9c7ce950b094e360d984230ba21bd43aa538b90aa21ea9c4c1fd11914e1e3818c42941f196c24c8a0ea1eb43d485b4e259c4a1bfa9b1c6430e3a4d8a9c2c5cd0dfd4e0e05c8228a703046453c5351a6a2) (q (ReplayFast.packedGroup 6 0x1c6438a87df0e02016402b8055113a28dc4c480f50e4e21f444287f3106a217c2558a19078203dc2a1862303fa065c980810d0fd626ba2a1c1e302aa414c3c285190a8643dc14280691c0503de07b80ef0afd12ae07a848f13e50e3e38c87010e4e21f43f98835071e11ac25588b111ba145ca6244ab829a03d445b9099091e4a8a235c989117a23cc205c34529890e3e38c87010dee02cc00c81b91f4a0e3c1a3840b117a11a6a6288f2881717a44c683918bd2053445f438f935e17a44d84389868e0f420f2c38320fe1c5c1c48719131203d44f983450e2a28dc3af85e708561c0402d80570e4e4a0443e888310f60ffc3f988570ff61d5c1c786bd050a0a0c0f2859f072219843548ef283cb079407a889d00961bac1c8851f08d212ac4118827101e214c20585f90fd6446c2b280370ed50e4638086910cdd0e2638c87150bce0e0c3ef907f0e0217a42f783911326290c1a29021250221ec3fd838f08d615641c48a2488d70c5c41f80f50b3a08fc3b8846b1f950e463ef85e920fe0e0c38083910e4e21ec3fd883f0b3a163c1a2838f0b3f19a49cb458f8e021c64393887b107e167443e883500b2015c4c685171d9e1c04a2e45178ebe1c641a3897507e2237439d85db22be261a1c8c05b00ae163c77743898ebe0e1637a94c087071f7c38b86f512b21d7c1c885e70bd2256c1c185592982254a1c1c71712b20e4483f90af0bce1d7c380872710fa220c43d88570ff60e141c18719127a1c544b18701071e0e2437683ff0eae1af43488670870720fc380859d0e3224f438a896300ae19ac334866507050e16380871512c61c6449e872710f6179c02d8595029a22b428b8385078252ec3a587710cce3f6228bc14d115a0f047c14391a0fe1c5c02d805907223e5c38b907f07221c6449e89590e021c9c43d87fb0a2e1bbc2c9838e8a2f1c0483f87df0e2e256438a8719127a145c4a78727110a217c43d883f10fa20d402b805520ea22b42478953216e187408681fd29c10e4638c893d0e2a258c4ac870100ae0e4428b866b0cd219944a7872310fa21ec2cf83838d520e0a2cfc593070a1dc21c8c719127a1c544b1870100b6016402b8fd70e921d34a5d859f07222114a2554bb80b605341c388ad07823f227ebc05b00ae3bc47eb814d078222b283fd07f0e1e25ba83fd07f0e2e52ec3878719133a53bc51f8a2f0e02016c02c94e91f2d53be51f8a2f00ae006400788cb027a053408c8e8ea9d3156402d83c129d242dc419883d107e1fe42ce83871f921fac20989c0a9db032c108910fa21e018a83fc70f0e2e28fc83f871514ca165425489ff29d7299402c80571d9e19943548efea0ff1c5ca5d870f147e1f7c38c899d145e53ac42d907f068a1874a77883d0ff20d9c0fe88cb00ae0154a7654ef83fa41fc465805700aa42dca76c10d29c153ae41a90b729d3047c48354e18782065aa5dc70f2975536e05b80a500b60154245855109c553062ed949f0ba152ee07a89ff09162852a4fc0b300324a7c0db5495a14a4312a18c11f0b094f4e38b805b00ae15bc9e952d98e3e4b629e9c60b0b614b661d492da9f171c5496c4f8380b601647c185951f153c1602c8055077a09d41624f0380b2015c37d86f307413ba6701866b1c250e0e782874b0e923ba478183830b1e21ca984c5db0e7549a69348722a3ab0d34200838a9417016c02c80570e3a527c37d83a493ef0fd48ea47df81ea27dc2468a0a850f08dc3ef8286a0cf0fe48334e9582f63a52980c75f27a53fce2f38ff2a5ff1ac4980463387ea18ca955c0c71fa53ef60628fbc9d1b1764746520b87e652521cac5df07291c4e389876128611ed606187b4a123014497f440f809e103a802c32514c121e63358879024d3a560ea948e999701dc9844505a4161faa19ac33d066a02fa260d4c1255613042824cb18bbe18ea4cdc75d0bb252ea435d2cf068e3a5240fc04720d604e2312c205298513063ae8cd50a8e332ca748ce929c21c3c260886b103e18944cd85e70bfe33c43968561216a536a4cdc70f0ea20cac80246258eba3354a708997133650fc3039091197a189480244c18982424465e86258c4a33542a485450bc24aac3ae899b132e18d42ff860719e202fc2108cb103762d6c10281a71e1913068488cbd29c21c3c66a8547199653a467485490a8a14e4955875d1336265c3a9933b0d7a181c05f872d0d9e1a3c67b84c10dc612a47aa842d1fd14246a70870f0eba4242a70c62519f633542a38ccb0d2e53a467494e110fa1fcc2f0875d0e762f741fd91e9188a2d6c65881130fd553a666a85e125563f0aa70c7050e45536e3508cf6a4270fec90950858e2a1b3c3a94625a5561d7431294c10c691896a708cfb29b633542a38ccb0d2e2f748428624a9c353841e38ac6a9cf095c1658304a9cb1d748c890dd1f86107420d85290e7202fc0748462a9c32b1c81b8cfb2556266c4cb94e10d1e1a5c665806f033e068407c94e3a74e4a0aa70d4c1206e33ec5ee912f210b4aac3ae873907ea18d47e18b5b1962179c2ff8ce919e21c142b081a70e4a42142dd54df823e1faa81bc75d206d53761fd873aa9b74aac3ae94c10c755366023849ca99f1c1485c54cd8c0e18da9bdc1eb065618c488ac0e722294aaea6794cd1cfa07ac3ae875106564deca60899b132e536456382232556) (ReplayFast.packedGroup 6 0x21f442488050fe622b41a288910e1a006c05b80b3009618541c888bf0eaa4f342b0901507fe22cc952861b0c3a21cc2cc851b08da4fe48b885430476034c189803721d1145e3af8755279a0ffc4a1834d071911561ff9406837f1f7c05b80b3014a06fc2f386152606115411885171162497c203451780ae015400c800f291a4c4c09e851724be163c24790ae8b1f163c4f289c1041a1fac85887f68b1f40842a1888510be50444d14517879225ec1068f5088ab06fc2f393030fbe07fc458899d2042221442f90c911b9101e45688cb080e22ca0ffc3ad25a106fe0df84550fbe02cc052851703fe24f494889490462083425545178036145c9e6929112e9145e05980a500ae015400c800f046204dc98944ab80b6015c2c741ff8fbe07fc00d80b3014a016c02b80550956145c118948d0a862794106858f9d9216547aa45438e0a287a28bc05700aa1d7c9488755133a1104382948d143d12ae99d83ff09560f0c1da897a89570d1c3ef80b3014a015c02a842b243208c4a1b44558fbe06fc2f480f5115a22c445b88bf24be22cc20386a51195101e3829021143e21f4086883523fe41b445c41bf8fbe02cc0529303080e232c45688b120424a4492f887d110e08c445a88b30fe620740df911b00b2015c9788f9d1dfa3d6443390e3080610ba203c01b0166029402b8fdf25e23bf40bf8f590462115422087548707192c8ee4145a132021e83d81c88037006c0438407260625bc255838326061c0438a8a650e3226741a293030fbe016402b814504663b2430e8f450b263fdc42d4383810e4c0c00d8382829315642cc8149108112ae04393030e2e28fa203c0870bce101c3879156880f1c3c04393390e2a101c2ca94ea880f006c04383838fbe016c0a282331ea907fe02d80571faa16547704087803607fc4a480870bce1c041c18ef513aa1c644bd872710fa20d41a29267021a41b48ff89ce8707179c3ef805b00ae275c2f485a913a907fe1c187df041a082c45287df03fe1c041c1820b080e0d14933810d22d9101e38c88dc871f016c02b85a913110e1612b82c287071c043ef8727110e207421b823f910a217c108c6df0c4507fe04385e70fbe1c0402588950e3224f480e887d110a221c3de885f103a1c5c4ac85f10bd217bc4ad81ff07fe101c200894311ae082c311913501aa1e4c3c582110346171481880330115084637b86f50ba21ce41f441ffa13a235a043c719010d06fe443881d110a217c107862101aa10da043c7df0e021c9c442885f037e4ecc04388d683cb41b44c340878fbe1c040df801b010e1c9c442885f2766015c02a823311ba06641a293bc837f021c00d870100ae01544a4897b068a08cc85f9266829320d483640878e321c043ef801b0e4e221442f80a5016608c404388b527662292043c721079200640078137029101a6290823710f1019e35884fc803b20141c4401b80ce0e0c83f87170fbe02dc059875f003618543a6801d0e021c64393888510be21f43f986f5014a003c04391c10bba13cc82d809511fe18744cb80692131021e393888510be029400780970c3a260c1a2926700d223b200ec5c3293d006e83f87df07061c5c03381e500361c04393888510be1bd40598019036e17442ed861d03fa1c0438c872710fa20d400e89890a2e23749358986803b0d1400c800f027e015c02a926729c24a8a00dc7010e321c9c43e8849014a003c00d83f9012a00744c4898d12ea2374031c1a72259007607a87010e4e221442f861d0c36034c0598019037e21ec41f842b068a4d449338037003a0ffc0eb806911ea23cc2b0859b20ea0e1c031406980b2015c0e081c71c7d00761a287010e2a1c64393887b0ff60e3493380f5016600640df888510be21f440287f30856015400e91210c36034c034874b1cf6387c79881c5010d006e38087150e321c9c442885f10f61fec43e88050fe610ac00d83ff0e96186c30e80d3003a01a442488050de626244ba901522e2139416586bb132d01a607a883f0ff6212440287f300960d141c5838d00d228dc4dc8561202a44b43f5911b22e2166411f84670a3600dc18981fe80d30e140bf81d510921fcc034877f0f0a1e843e4821121320704896948e870b016c02a8e230cd638ba00ec42b00aa28cc4c689b1068a1fac1c4838d1f7205341c28e168037006c05a838f05ca1d7c3ab87010e2a1c64393888510be21ec41f887d0fe602dc30e81fd08ba0f04368801d135e22cc4ba93e91361007637980b7003a1fac39d86b909f6178c951438f8ebe1c04393888510be0e3a031c05900aa381c78c8063038244ca1c7cf6f0c390796059801926be07940dc4385878222fa0f2c719070641fc38b87010aca176c2ee872710fa1fcc41a8a0320da262407b88f280cf0e0c3ef907f0e2e07941c784ab0e021c54393887d106a17a43af85e700ce290c1c2906d144903de08f909880cf1c0438c872710fa20143f985910b2a17a41c7875f0bce03dc2a1858f0b3a0e144c389ab068a053c3f5911b006e019a2cec0f513ea123c50d458f816600649af81b90fe61c6438085650bb6261c4778345029e426408d80668acb1d7c94f4543913e226c7be85db253e226207bc835216e03dc08f88dd11260484380834500cf03d40bc805b00aa012c1e08f831c260a0c03388730efe18fc3b344ab82f2))))) (q (q (q (ReplayFast.packedGroup 6 0xfc409b88c3004603b425281d3042a1f143db81a90432526470583cd1c2106ae0fe80c509ba05ec0c6808d02f2177c3b286350c76011c000842b0c2e14942d985cb094a074c8eb8215026e1f1407687b703550cc66f7876503fa18d430b8179008e0314215929f23ae230c09b84a50046074c10a87cb0fde235419888a29bdf3b5c0bf8e0e91ab0b9480282ea9147383401692b91da1086601692b91dc1023606280010856185c10c87c50f1602320aac023026d03ce07981548ef70b7c35a418d8bbe1d940fe817b0c6a000426e877b01f2011c0c69189074e04da3bdc7650bbe18ec31a81f701f2015c02388a308ba11641fb83f9026e1dec18f88d522a11dee22c845d07e207dc02b8def02ce1dec19b91509bdf4aec8c748a38bbe03e402384d507ee04dc3b2863503ee3f0c20c918e8f934954172417b89ba07f43b285df1c2e05ec31a87c791464c4a10bc1f107c641020bdc0c509ba00043e4857b0c2e10ac0bd8df703fa385c3b282190f8e1e7c7ed85df0c6a085c4518dee9bef185c21580c50f9200cc0008181227a086245ac52d25791f260fe8765042e13746f6842b018a000430b87c91d2d228e72285df03ee162c2b681708f93074c10a87c50f1600b404440018eca177c94f800086630c3419840018bbe1d9400081fd0c6a135421c88a28b1f495483944d58bbe1d9439d44a59bf205fc762449f88761cea000c1fd0eca177c000845d07e2228c31a42178bbe18d4421858a8003177c3b281fd0c6a071c0e185df0002387c2c540018eca07f42ef919308be0fc4461876503fa177c70188b5098a13740e185272326117c1fb80471c4610ac30b84890002085c252849f0cb61f2432184d4893f195ca32829d093d12961fb92ee893f415c6fb8ec11e423cb46f88f14842f185c21580c509ba070c45a8e030bbe1d942628527232607f422f83f7000237e479b8f2f234a163c0eb8ec502fe3c5a000c047018a127c3e4813702f2063476284a503aa000410b87c70f0601846fc47c981da03e4252cec5094a05fc6fc44a5818a01d4762804f03aa085c3e387c90f061e940aa8e2f094a3cbc7918311014138be8c18df69c4703e48c548b58eca177c26e81fd1c4618d494f88c323ae10ac30b8e3f1186070c04281fd085622d40c68e2e9c7f011c0e1813701f238be0628df91d8a00b40ea817f221e085a711ce5f03fa071c0e187650bbe18d470fc8431d2d385e72287650bbe068431a81990b160ebc0fb8e13820a05da703c5231f09380e0fe87651961331e1a683d0998707cc0db4a3783ee05d2519c0491437122401444dd83fa1d942ef84dd01c618ea2f9c2390be505ee077817a9433009c0128a1882f707540bd81c70066438410b4a1986c211d226ec5df0eca07f431d863509ba1254505c5270a9d280e3cb863a93cb2edc542820d16f507be17e82f304a9040608081ee93af05d40b980a7002601c2295c52b08ee130a4eac643221526e601c82be936313cc8e0497b8bb217fc2e848f9831a23d607c817291df07d40ba48ed82324b9245bc5fd26ca173a45ace711ea2228e0e381c31d66230c795489fa0f6430a44ec5db1d0118e6112860129ca18e244dc167033d2266099837e8ef31de483648958ae6224ea3086fe90f31d843f248538d1e3e62422c3bf04ea21141bb87372336196a422c6fb0cb520b6a3c802902520de2413c3f306f9208e08a85848f2741b4603478582c216b2326c64d09721a223b8c52d09f51dbe37e86f70b551aee19682c68ccf105c22c45f987ee17e2332c645221519862b985ac8c430e9c85945f9874e46622cfc049292116763b0872c8b27079c03f80e721f116466608cc5198649f4663458f8cf2465a2a1c0e300aa07e48a7451781be18ea129c2e905ca094c3594449889210f439d446b8d524762234c6a90c8a423221fc6450d69101e1d792d0803b007440b43918bb623e21c2c1fd088a08eea03861c837f20d4416404b809606fc07a86a913e506fe0df804b117a015c02a8391296d06fe02588bd037e28fc4ac801b00b2015c11d8385080e0e945058343146e1c0c2344407809606fc51f895913121c1c2354385947e256402c8055087e10644c48707070a44721c8c019001e04da11dc7df009622f40df8a3f12b227541e4925f135e0d1c1c8810d143e4864381823a872322f405280b30462015c02a931284770ffc5058a36837f012c07a86a513e5012e98181bf04760d1438680f500964ce445b94c511d1012e3ef81bf0036016c02a8391029a232c810888510be145c02586a9080e138ca0793cc8a2f1f7c0df814d070202cc0528231079222d47a8820b114911b67c483871f990e460df838101ea016402b80551be63b3c77083c908560e4415a82b91d963b5c018830f019a01943c387ef06610e460df838100ae3b841e4875f00b23b3c02a8df300b63bbc11d834500361f7c77f83910eaa3bf41ff843f0be23b5c94088a30edd0e4602d805509c614e40df838100ae3b841e4842b1be608ec1a2870d01ea1f7c00c800f0bce536c09e94ef1d1e4a041c888b92752048408f81d729d90e46989902103fa4b84442423b837e1c341c0801b00ae42bc456814d1dc21a944b783c9204221ec3fd883f0a2e179c83a8559091e254a0a7cf250fd5012e0df814f02a21d7c3ef9021110a217c43d883f0ff6) (ReplayFast.packedGroup 6 0x3a8c6f88ea8a9eb06dc0de81f30b9d53ce23c84baa9e300540118138a70702a49c151ada35a2c165828115023e2aca582cb050226321aa77c765253d53b61dd9060a9d71c543aa515ba2b61d522f9c0d1085a0f342f9513d80f644f2a74c04d061e43baa72c1eb045e02a421440a3814602b4117532d81fe4cb2865c221219510561d98291082a51b29a9c3f505ba414c9a954e1a8e61fbc2b38681218d536e1fd827928e1533e07d81b8a98b03ec0f381b8a98300fc04b542f8226060ca179098a36b18748da85b8a97f1ae4184852f257d52ee01382e505d60c943c853c185ba0fd418451f78f8a44ba6f7c401040a3dba6e8c3fb28f20df26e2c3f723ed18861fb85f9008a18821d5c34f075604bc1bd4a438ace476c3f78131025612e46f746878d0e1c0c6e88a430e0e4f0467646878e0e1c1452190dd19ca1c0c9e08dc4896b12d414a8686a5ff1ca40c187b11109180e39b87390c0547e61a783ab218d447e1fd91f894930fec136853a948f0c14185873907ea4bfc2894a43948e290c5248dd29baf0fdc1a785f9074e447c22d4dc7a37a144a677c419232129265248a4d8bc2368a524c75d0d9a1b3c3828707149a29246e38cf10c02464421381d3017d291e52187031bad290e38287030e0e1b0c36586c9148e33bc6e88a431b8a18043ae9191084e02fca5d8da10bc218c2a5dc7030a923682a5cc025002e04daa4fc11502322d12a4dd48f1742044c641548f822a04645a15371810601641949370a47b020c296923ca91b0fc422e547f8e721172a15c1f3285551f637a86fd073d51ae15384588ce712a433954618d22328a9b3c05926cd1e263c48860a8bb03a4819408d811a3d42a25c11f218343042c254378bba5372a16c4f90d65504617192829f3f3e7c1c38efe91db0d1447694cea81f0b7435c53f989e61ae29f4c0dd01294ef613889d4a4830cac92053a381de0e1c143539787ee18829c2c4ed2365209e1a88826a6cf090c913536588de12ea952d365252e154a3eac4c925491e1e11b8031254a09743ea8786a4eb11bc93a53658a9e17842a953638d5a140628084fd0bba1742978c7490dfd1a0633e86810dfd1abe3a586af0dfd4bbe3a886f30d654b863ae8634a5a3495417644c38a66130a960c1f502ed4ae6081947ea44f11d491352a983ee05c2952c0cf00c949f606a83190992002a703c5031c0d47368e68388a4eb135c33b527386ee42cc0228138a4d7159c2d549218352248282ec3f520b948fe6aa8b7f023e319a537ca6f247e2cac08c8b1ea47f044c08a8bc494df2a5c537811f151547ee0d48e9c945b240c516811f12d9477e023813ea0bb41740f883e6a39f087431a51ad950a2e9408c8b468b8707cc2e181baa34b041c0db4889838622228cdd1d70275465e10590c294c7159c9d24825834220940cc4853922a24d448a827113aa214c3488a62a32709d44ea518b8106020403f83eb07de1ce437e85d4a107156c08a857e932340748419018838b26440e25189896a4d8a8c1c5e91e1145b61f8949aa2bf422c2df5159a1c249d28abc08301024b02429c85322a32454536514f87f20fc4447513d8a3649ca899c48d24b544c6040807f06ae4172890c0af01460d02883d10708260ce4447511d815e02b44478428a22b020403f841f273d442e39a87e48d131c74344510780fa020487491ad111d43a6040807f21d143e61fc91ce8d130a5434486fb073943de040807f07ea0faa874c3f107d54386040807f07e647ea341c7150c961a0a869c56f0bad42fe013802506c142c601285752382330c2e7507f87ea41d416c93eea0eb00a40da93e0a0e313ac2fe85cea0a7191401282dd06be47748b3905d0a5e06d427d500585ba0fd43198ff786123f7e06d80969fb30fec13683029faf182c8ac4fd18696043c1b34fcb854a065a7dcd13110c13e3e27686b29f1b1c1c88393729aef35dc08f8b8881af138c06b8f858a1e46fa7c1c299057d180e10e86030c693dbe38391de9e63066415e819a9e5b2eec08f8dbe9e432ea408c8b4a95ff0ecca5c40d781ba035c2714aad955a29fc08f8afe9e331c741d24ee39f1a3b8c1c38fd09e2f07b40f3935e9dfb104ca16933b1f1e0fc43af8efc9e2b0f9442193ce9dfb52fc9804ef38c961b0c35a4ed18802406421782cb26cd3b26a3280289d8b1d7c1fc8419239d3b06209845a9cf71cdc3aa48c3a382230c2e746838d861a0a726c03f01392a6e321869d153538fe3618f349537423454d4e2f81be08aa711c10d23b5387ea3e80289c1714d491f4e038e2e184c3aa4df78a6a14b48d946858e2a1b0c3424defa8e64e8a51ac56f08f9235626781bf1101228e3aa85e721a52226216831111111fbe2b3871f02ce16b23e5c7050bd241c23e2c5d903711ede8ed80471c451e3e2b38a3889bb4e141f641ab85ba0fac1f386fb020e28d435c41a989ba06a40d5477d81f603fc2e8453b87524662290c081064a445226ec1c70355129637a946a80171484005449f8da214d43aa4331864a0bb210cd01908021df210ac75f297a1d520e9d2a90c61071671a8e9703863a8a0d5ce4d0382390a0d4c1c51e0d063601a853b255505ee3ea878e8003177c94b8000811b38540bf8ee0800307f426e817b031a02343b285df0c6a000430b81ab066205e402380c508561cec8c9849f07ee)) (q (ReplayFast.packedGroup 6 0x405c14c8329087d329e3889204993f0c344464c998ade182c74087170eaa4d340f891a49923182c2b7873907ea322690687171d2531f62b7860b1fae227438b8815207a16c494786c326ad31c637b86fd25a1198e308866298cb53d42ea4c55820e06f22ccc7050ac217a439194390b31311629f8d9e969302ec05e80b127ae51cc214496d825604c4014496b8bb6381a073c0e72a5525a61e090ca92cf13bc85841ab87ea06aa47ec2251c2d22de2ec88b68d8302e4360404d81d20132432c76526e921562ec9070908b0eb476246858c961a12326c71b0c9916762f0859c90571d7442a48158bb623f23f0c6a71089037606e8f848fb310849e8479f8a3e52223cac35b29011b0620d941c8d7f0fc483e466f8c1e4e322e5c359275916763b292ac8b3703648df44c78b9650aa093c045102903ce023813680d3076c0794005846e049c3ec87d1098e01a4002825c898f1b647db40698cd64b243f0882b00d221942638e1505763f82223c43b088e1cea2afc6f51dd90f161e28207041a2df21e2d34715bd0ec6a9683b118ca166c64f8b490cde080c1e2820f0abd0f162cd8c9f076231941e28ca712da31f494d88830eee0cbc36086e30a7e1672337c59b193e0f146538969191225b494d888510be220c42b87030a7a1afc30d851f0cde1bac2a6455f92ce25ac3ca879f078a329c4b6859b193e0ec4632896919124a6c43e88350b0a15f42af8c7d0b3a221442f8883105e14fc2698623005e083410581229693166c64f83b118ca0f14653896d2536221442f86230e062ad636f91348beb082c2fa496d878a4e246534969892a31f2350c60b0bb63b349ab88fc878b1d6c1e28c7c8c13100438943c5878a12542cd83b1045a2ad46328c9f1692082c644813b022a3a8a1e2c6a70e1e1cba1d8cc7d0d42329c3048c910b36327c4b4896d225617742f18b49193232242f48c7118aa3bf41d883c5188a3c2455a4c718c1232442cd8c9f0d42329c0d393eb0a7e1a9463846a1a05a1a822e4c6fd0dea4f342e48fa48d43182464887050b36327c64c85e910021a82816cc7d0bba44aa7cac3c12601328e1d6869e979f053497f46ab8bba416a350c6ab18e11a7e3af94f88c132d2463e936b19121c5c3af859b193e2f3c42d887d0d42179c9488751279a1d546228c55083642946538f95156a081c31194c30a7e326463886090d3e1b42350cbcf10fa216c38b859b193e432430d8ab50a7e3e546388ca70d424bf43838ca3188a10641d7816720592f3e9b58c890e2e1d7c4b4896d100a20d44248bcf07f2416c2ee8c990ab6420c55a94350bce184c30885bb066a069c62a841327a2433422f54358ebe4a449e68755188a31541ff9510a6d731f42f1912ba0b62f3a852c7070d4115562f385548e63429481046ab891a31f2350d2ed0b3b12346384297852e09522cdd461194e166c638912b0d55166ea308ca70e6216741e3859b15691676a30936b194d166ea308ca70e620ed462284c522561674350859a8e6344aca308ca70ec21cc29b5c6a710f140de1e39036a25751843878ca68b3731c4651912b1922166c90e94348e270d34840459b99225184653912b03ee54e46448559028654a4632859b188a384c0bb870d020651846538761179e31f42f091e918aa0d34200838d0ffa542c387936a8b372d24a308ca7225607dca9c8c89192215640a185e70e262ad40b8811506b6041485b8833107e166c3849223194554e62ef95370e2605c407c81051cbd54de70991790b15538e35494e2aa6b0a4414a86d0a777178489752e78e324eec1ab841f25cd51865e7912b0bfe32643008c910ac21c143ae85e728c21c9443e88490b7631f42f091e918aa069c5a45533891a3032a30d3bd28c144ae3ae912aaa630a549a25269822a49a2a94cbcf2a524a5a9c4d38928c154be2f091e89c0f381c47e552d99464e269de8bcea677100466381c1246144aea94912b18ca4a5c5e7512baa5218d40fe912b26761d54a758ca70e325184622912f179e0fd47b7840118a944aea9486310c6a074c4b4896d2a5644ac9bb8ca6a25725b44b4952903a618d4318952b0ea21c0494e938928c244aaa95c52924814e26a9493890c6954a62f08c7caa4f464492090dca6eb177c9ba535587f20ce49aa482183a6153c3184595864e405c1f344af823e0722140c53f2021013629485528013030c01680610efe1e844108075009a078c28f82810b2a43bc0048159050a12baa92d525017e183c10a55258c1a1b24990552382060d82a90c4f3118615dc0238138aa3f1134116511380f2444aa8ec3b3075204ea9d2c6432749546e85f8478aa3316b407c9452a85f0534a17551785c609521b4c34706d11d8e3538762aa2b0afc193c327053147860d382050802430c8f08cc6aa271a9c8ec5511834e331aa87c4191bad53e6a7c8754aa1b104ca7c93cca8fb0ffc663502da8fa40b2a80c2212a013b063af83f11d81542e1a688729fcf182c7f355098c16541e2b78a568b7316e46094185a7f21be44d8404f809e01340c255059aaa2b6c1dbc3b72271540ea34888aaa030cfc23154ff8ab21c14934417f82fe379aa7ec35b06b24a0aa7dc11302322dd242ac7150c0a1b343a846e58e1220fc42a86e4a9f31d7c22e845b1c161d4a8dec52d2379520e02d9482a9ef3ad47568e8f1bda) (q (ReplayFast.packedGroup 6 0x4341438b61068e08f438b810f16aa2e1c34b92630dd6095c0fe8c9102ce2ecc79891d8821f03c408f85970d2e1a449de8b8a81e31ce408691db021e2e0c34b81d90e52221c40e888510be21f44028b61068e498c01b8739021a0a1c8ed823d021e2d4c5c181790fce0ffc1c483cf085e03c411c830d024a1e6c88882d08fcf1c7c39b88a28dd71ca4442885f0e6e4acc2fbc4550c39043e0ec8c910e7204348ed823d0e6e082c0878cdb1aea1c7c34b8729256622141ff856390be08ea087cb6103b2082c087811b0e7204348ed823d0e6e069c00e83ff080610142b18697198227c44f6871f0eaa179c2ae87e7086e1bac2e2456384160d1c394926310fa221c12b87bd100a20742e283d5086e021486641d98e7204348ed8b6108f632440ec85631b6e069c5d1456388f61ce408691db1aee324408f8bb10b2e1a549de8bb683b311ec39c810d050e476c6bb8c9102f22d8411e858d0e6e07641ff8563023e2d5c5d8871f0ab61d542f385bb109641e443f911b0e52431412b868f2301158e5b0858d192211ec14381790e7204348ed8d7703b2100c1ff823d07ea1cdc5d18cdd0236043c38f8e030376158c0fe842d0bed1f368b38dbc8bef059c1d9946d1f963c7a0ecc389003a201c404880510fe1f0442688170e4e431421786e70d0e03442dd85bf03b214742fb885110261e2c3e68fbd042647949de8dba8ac7324423d8db7143a28845d181a70e6e1d542f387e7068e072c0428a9b086e205c3f988051092158a54dc7370eaa179c23d8ba3192236dc0d38a9b23a2201c404887f109a230254dc32d05960c1412b911b0fe21fe48438887118316ec37386dd0e491f9e1a387bf0f7641e484391090ac7446c2dd83d50ac608e43f346eb865a179c5c18c911aea069c1a380850dbe187c42d87f3100a446ca7383d48abb082c40b881b0f7a212442f85c50b7a187c06492c8803b007421842878aba0464143820d0dd623043819135041a1c0c11f8726918304344609311277a2e62460d3bd17491576375810d19220fec5408a79118229f42ae88c5a77a46b22aec55d218923069888a7a8dd7043411e8287023e044c375820b07f61cdc46093bd021a2c149888af89183043434a94952566179c1ff88c52622230456048c5957e230638f87548dd72b949888ae2850f2d841a3823d08f6324439b929b158a23044628b1115d22a0c38f81a70236043c54d8b170e061a54862926310fa220c402884910ae0e241ff87552576179c35e85bb0dd6158c1438670a53711ec86f8113174612545cb518190622eda5b0c10d0e72476c5b04c4b87ea0fec23d8c511672312c87dc20b1a4314fc34b918096c31ce41fc83f507f6408c648847b047a1cdc9a3871f16c2314459c8c4f189a082c2ad857d107a20d440e885b2766179c4504b619a420fd4648811f16ce156c7c283fb047a4d1c0868aff16c21a5c9994d2187ea3e1439c83f907f6408c11e9347021a0fd45b2847b1a3e082c57f93bd1a12348429f8e3b25f908f694d873907f20fd41fd823d204611ec39b9435023e43ec628543599220fd49ff8b66a5371ce41fa823d021a4a6c8ed8b64a5371ce41fc83f507f608f4811810d08f61cdc8ed8d1f21f7082c1c0901d246222141ff885f1c061c5c9d985e722b5408e0868b5f1892047c8ed8cfc847b0fe41fd823d20463244383872710fa20d487d811f1102317a87dc3f911022dda811c47b19220fe411e810d0e721cdc8ed87070e4e221442f887d100a353c6a68b75034e3a546638d3907fe1c5c4514e95891a34f21c5c7391c4508f61a687070b1a100480e9231250221f443d8e95100a1fec3d19019071620a4189823d05a111ee1fa83f90e721cdc23d86029f8714bc27d46038e2e18043aa8fc303d6456a299c07d060911ee94d860302ce1c7c39c87370c021d5486e847b1f8610940e98ef5147216a482185210a6643ec81150cd85964332a15cc9b21862d2a811c6b920461b42a0ec1a71d55504e00f8136a5ff003c00c805525fd4f461a18345068e4a64654538da8de4a6409b938d28e54eb6a458798a71b11bc3f75389834e429608f90a4a6eb069ca0987eaa6d732a407b8c48a6af54146338d61247e49c29a3cc37169a047c65552ff827e067297cd06b23bd3aaea4d8b01023e2aba2f9cea31d2e3ad47538eab0be63ab2964c5150fad4ab60e982290c694a6e1fc87390e6e18040e9863504524a3e0f58e02a4b31fac102889e937710c440b88190fe621fc4dd51eb91e2069c419883b221222148f583d0a41b179c92c40878fd608140434f21a41a3c8408a8113191548365848a89023e2ada8dbc10d15fd45d61269174a2571a4469050cd865a0c12865d1b701153bf62008cc68cf71ce439b860b1d021c5c3aa867b1df942c6279886c99330ed489c46818d020e9233dc71f0ade1ce439b860b1fae3a043aa8c99084a173c297903d0d5a19ec8f850a5a9a612ba83ec11f14ed41c632286a7211940b6106820516d13e167c28b65023229d27c2c11f02262b42784cf0907613dee26b865a9e132db408f8d22991315bc3058c888cf719ec3684efd83e2456a776c2bf202e0c12762c71122721edc2d64317862e0c547bd4e939e5639c40e19502878b0f146ef4d6580364be258cc3c51aca2ee41028b1896e329e45b8820d1711385e72882be9c0f) (ReplayFast.packedGroup 6 0x179c0428c7b0a26083c11e81bd1d2d08f62b981612055083e8ef857301f240aa0abc11b08f632441fd810f192a069c4b083f918c21f7c09187390ace476c095813102ae083c43e823d271a4074620423d92c21f7c4ca420f900a212466383d118821bbc7198a38840342ac861415792c21f7c1ff840102863102087c11b19220fec1fc810f18be082c1008717091e055c3754201823632441fd83f9021e317c10580a11906277431187170db61baa087c12302360fec1fc80a107ea1cdc0d38201041608f40878c5d11e24224854410f8e6e0fe41fa83fb0142046c0918c910402082c0d387390ace476c09581bd021e1c5c10785ad0f6e3caa107c71707f20fec4a681230e72476c4a483ff02860fd450c896d0e6e1d4c93a949c828704c42b3871f0fde4e3423786fb22ea25b2087c5670e72048c8ed813107f20fec4a689490236069c38b81430b5a11bc4b6824d021e30e4a39940a821f0fe41fd811b034e1c1c663880710fe1c94107810e8287050c0b38e61187108f610585e70e2e1d541ff91eb18ba159c3c785ab02ca4572100c1a721861efc3dd87c30f8220dc8848863103623c41008c5d0c3a179c3c78c390e2e51f43aa420f8916316a091c11b08f632441fd83f901420fd439b812315462abc5588aa5034e082c81887c30f82218c40d820188620ffc38b81a98eaa05b62f393b28247046c1fd83f908f60fd439b812318a23124816816d1032217421890c907fe48320b6c3f508f60fec09183f9189240b46488c4f014221fc3d788370e4e060c4788c4b0e06050c62690a318a5048e08d847b19220fec1fc80a10e6e048c6308c95040a47840d390c318821efc3dd87c10e3e21fc843881b086210dc1ff87550bce2302091c11b0142081c0918c9107f60fe462f87170dd6046c36d86dd0be9048e10390c30f7e1f0c43f886302461ca2084c1091d2104768ed849109024e344b69473049e431a08dcc9107f62d0c23d8b4507ea2ce41fc8b3b0b1a046c59b8401069a4074918928110fa2214443820d041e201442f881d2032331c217830d199617ac29e861a82370fec23d8b4507f22cec38f811d02da2cf437583fb0d2a046a0b6c11d0e3e0fec23d8b4507f22cec05086eb02da123c5a0416d93ba048e36d8622823b0fec23d8b4507f22cec0fe820d14e2059c1d9811d12522cf208ec3fb08f62d141fc8b3b041a29c41d988d711b61ce4262811d1682476c09887ef0f1e14c423794e1097904761fd8c9116860284478883b110a431408dd3bd168d043e1fd83f918b21a549de8c628143046c38f838b08f632441fd80a116c20fd41fc816d0212043c1168201023a5074786820704162a9208ec3fb07f22cec5388b3d041a1bac34a88c4821f05b408781fd0239043e08d83f5192204241fd80a107f22d84086812307663cac87281a705f2317c0ab8fa9079a4aca084c1bd02120094087415798da1a549de8c96824702841fd847b02361c7c1fc8b3b167a2d1434b86ea823b0fd4648811b07660a1c0b3817901420fec0b6838b047a163408e812316822cf45a186970b2d048e0d481c105f20c0475f8f1b1e1e03bc0ab803704721ea208ec11b02ce04341d9819707ea3244143817907f60e2c0508b61047a16347638f0701de055c3d1879d0fa2048c1ff840d034e06a46418301023a098479f440d81420fec1fc8b3b167a1a5c95941239d8e03bc783810d1e960e6c1e6829f1e8e3cfc17c803723f6048a143cc55037607c48e5416d850e0fec23d80a1071605b4100811b0e3e0fe462e8aab041a1bac34893bd190d0a1e1fd847b01420e2c0b6820102361c7c1fc8287154a29c410586eb07f61a449de8ab2850f02841fd847b071605b4100811b0e3e0fe408a8b3b041a1bac9de8691168d0806642949f156105b68db811b814208f41fd8b3707f211ec61c8c4104161c5c37593bd0d22310a087c71f18aa06ec96980bb03e605b40f8868109790286086873923b60282078c38907aa0ffc10094070b7902861fc80f1047a043c65c871f16c232446a68b75034e53ec56d89d3139e0fd405085570dce354c322811b0dfe11c4a3984990ee216bc8f9411ba2ce48248ec82cb0d1e445c8e840a187f203c4a7d810f15b608f465c81670e3e2d846488d4d16ea069c23d8d4f07ea1cdc08d946f037a0a1c42d887d0142202442685bb0bce1d446a986c325fa3542100c4e50596459c6a940a1834e27344e8834707120f541ff8315280e186c30e80d30402071c206880d101e1e9405088690a2a38dc69e85091d850a1e4028849071211542dd411b8c8a354a087c3f9192203c408f8b770ab62d841a3810f04ae508c418865b16f618f438186f0821f0fe464880f1023e2ddc5b0911b0fee20ec44040f184e2043c08f8739021a03c48ed823d08f6100c1438cdd27f6046c105881710fa535a143c0f10e7204348ed828688071a6c418411b900a1ef4087811b023e324423d8739021a476c5b08347047a0fd41fc873719ba336c4c2820b034e00740e583d507fe100c20280850596380c38b830522b60cb42f3855d086d0a1e086846915fe449a087c739021a03c48ed810f03b312345c8412590b6205c10685f7214d043e08c80f1047a043408793bd03b22bfc0928a8483b32d64092c703219d043e648823d021a2d5457f8a8081e303c408f81d91922)))) (q (q (ReplayFast.packedGroup 6 0x21c23d87370e720fd41fd93bd02ae1c4410483d107f22504116813b0902045c53e8a75150a1c2c9388121110220cc41e87fb22121fe48ea90190a2a4dca08bc345041a3abc5d28b650e16100409290a724321fd44028819022e40643ff91d50a2b0a14446448189024a545a944818a2a3abc1a384808a2b4a545394481969a29d47c283b5041a3a72087c209010e324423d87370e720fd41fd93bd02ae0f441fc810f16ce0d1c5d08941045a04ec540820d0232486474e8401076a2d52087c7370e720fd41fd93bd02ae08241e8847b1922120468e873712823264755810e89030fec39b873907ea4ef40ab894102760f4408f80870412082c1fc847b076f08b47514087992211ec39b873907ea0fec9de815704120f441fc8087176236dca258d2c810f1cdc39c8157010e25045b48d1f023e08b409d8ad3040a3a741da8caf0aba0d9a043c737010e2e8c938894121bd021e39b81a70902021c08989411605021e39b824d19ba0edc0438b0284130f449de80a108f632441fd83f507f21ce439b82091a0235745bc8d6702ae353c240d4df023e1572104c20919220fe439b873907ea0fec9de80a11ac2055c6a68cff16ee512c1e8420987f2028410484811aaa12546a44481a77a08241fc87370e720fd41fd815720e2354a18ad46523bd08261e880a119220fec1fa83f904120c5481c81a716fd0c561fc83f507f60f4439b8739062a25049179270862b163481188f1107a20d43d9885b062a2b2ca128596862b0edc2b142098e6e120489c855b0af640e45bf89e3247e0e2c478838923a220cc41e8315210e1f0c3fc85bb095e0da42f585ed041208e488944818af6163439c873709021eb442d85150702165c0bc83b726ae40e22cbc597107a1f0c3fc922f0fd60dac5af80cf1595165ea06907d11e114562bd8563068e49c47578515247d158e5af902326d615764bf88f08a2b047c1e38a768903156c2bd8805106a212447885bb247e408c2f38711112e0e221e8c48107a1055e3f281570a2914f60d3812289031cdc6534157876e1c442b38ec502ae28642404531834e3bf228ac56723b63b140ab94b90903135ca4541578e22159c0ab43d188f632441fd80a107ea0fe439c83d10901136604884918e72371a240cb4b18ce3284105848110b6187c29f8c73091a31fa240cc571696326c0d38c671942082c3de8849285642a408691db19150f461fd83f908f6179c39b80a11922326c65087170eaa0ffc5a58c67041644fc1fd83f518ae2d2c0d3880510920f441e986ef059616fc2729167076110360f981ba8717201c41b88f086031fcc092424fa9a6465a126d09921363bf211dc38920620ffc6ea93f7281107668ed8dbe82af44e43db85aa824710044018efc821f0d1c5808db719b6100490c40f185f2480c35c40a181e2043c09180a10d2e22aa098c71708de198c25e411d8fde050c3c740f1821e048c050847b19220fe439c8737026203c408e81d90476123c2b387eb0fe6205c82f88eb169e0934853815714f1093638f88eb20be1fac3fb885f07fe1d542f38a1f0c3a1c0c5b88a43171508ee3f587f3102e1fdc42f87c10e6e082c84e919707fe123c662871f0475076608780a1024603c43f587f70f8204c464881d9232e09320ecc0a1021e4abc0ec8b82849b1cdc95787eb0fe6205c3fb885f1742082c84e8505047f0ffc38b823d8eaa179c36f861e823b0d1c4db40a39aca04743f780a309b2226a0abc7ef0f1e055c23785cb291503c664883f9021e048c050873701e2123c24a8d3681e34abc3f587f12212421c1a38d4d16ea08f40d3871f01e108f63f587f710760d1c47889b7197104c60878123068e02846488131047e069c11e423f821e028409187eb0fee20ec23d8c9117122ec424788f1174504c6098810f0142048c1a38c91047b1a1c9334131821e028409187eb0fe244241a383d107fe4744843847b0e6e04c416587170eaa179c2de84e522ce3622098c10f0142048c3f587f122120d1c1e883ff210e11ec39b848f091a36542ad87172811048e09883f508f6048c0b6c4951a2d04c608783f508f6048c05092af1a3d048e0b681310142043c1fa92af02462d920b6c13107ea043c05083f9255e33f20a1c46f291504c61fa810f01420fe40a1813121fa32a2098c3f50142043c39c83f90286269c4d18b5f0b1a0e049de8d030e061a2c393926710fa22149e887bd0f62217c0678acb23b604ac0988994819f081c0c381830392073c31180cf0062432c0ad4157a3b61fbc237896c82870fd423d810f01420fec39c8737028623844728157205a29d48ed812b026205b443e87f306ce0d145a68995271905b647088e50e4e40743818b4d14862daa0abc9bb07fe055c93383670e02158c3fb41578dd20d143938b4d110a1c7c2b14143821e0284091c20b024610dc89a88170dd24b92091c6dd041608fc394411b839e021438b812b07f60fd450c812712da4954182410f814211ec64883fb07ea0fe439c87370236048c0878c511892313c0ab8c4d23b6082c0a184312462206c61b885f02da1e3a0a1c94712860ffc0a18c37203a221438b820f8eaa217c0b64157841623c44ee93b3107a179c40e87171141043e39c83f507f6324423d80a10236048c0878157192a32142ad81a70b0620cc41e90870f86471c2dd81cd09ca) (ReplayFast.packedGroup 6 0x4cc8578345217a484434786ba8db7015c36bcee10dab3f3402c83871f111a5638c92da8d03016c02c92368c7b271c24689c88c3f180477a45f780b601642fac64b0d864c321f2c6ff07ca1f222f8c3f108264f7ca8645ef8e0a1c1c4c445eda97a1a7a2f5c3c12a01158e1fb8133077642cc2e591590ac5172e02a80570339158e0998dc51f6601241aa85631435165e35986b9064a1f222bac32318e1158e1a98fb28a3b4f249234127a8ca161c09345158daa1b847e344e780fe43aa064c0c91cde035473140c9818e03247da44d980c20c2a267c07500f63922253c5c70a5a11f2251c3f507cd034e06480d31ca51206a0a8e1e88f701dc3cf443388663bac28e8ef08867147c28d8ef8881f15846a643d187a21852202c6ff07c315dc2ba802887a31d743a9432f87761162183c63b03da18c2180c75d1cfa4dec31a42d18a2246fa166d40f0a5e4772144c0bb09f50a1e1038b6e850b01b4141c22301d5093e32982db0d6909361fa82dd060d08fe1fd891684773e1c86d839c80cf14bc0334209836a15dc085420381023dda0ecc1f107c246920dfc0c3001506a605380bb0aa506964ab872282cf104c1f883e682b34eb4821415780aa00ec764411b8ad215dc09c4117a0161b5c7e041118ea6382c3aa410f8e320e82002cfe31ed63f747ea80051f11039e16e843e81470a24289404d80c22ebc0268709014501360308baf021e2ea40888b8f173a045c5dd853f02ae41b441a8bbf10b6186c2f48bb5261e1b0c02640d1a0da06fc267404d8e6e01845d783f916fe0fd45b7810f02222e3c5dd853f177a1a4c254811b120a241c485923b1fd23fec3a780e7009a2efc1388ffd1eaa3efc32280f11ee217c42f780d1065e4cdc73f411b87fe10045ae871925761d5435e85e70dca216430d411780c22ebc0878ba902222e3c1fc8b7f173a0fd45b7890712161cdc08b811b07fe10045ae8719257639f42f386070c0a05645de84a90291056639b86c3210a50fc26c80be82374ef40878ba9022e2ed40888b8f07f22dfc0308baf02362ef20abc645177d046e25486930e721cdc440814911aa20f42f385390dbe20742198636822f04445ce810f120e242c08b863d177e126439c83f512ce03c427993f9208a0b6c16b8029287e15dc0d889b0822f01845d7810f175215641fd8b4b07ea2dbc1a386f0822312345ce410f892a2e72084c2db0ca65282067c7190bfe39f2051d3bd1779028616d8254810f53cc346406187ea1ce42c6847b01424ef41e88209010e028c5dd8b6f177a0d1c0308ba923b604343f587f10ff64424067820d151204245ae870b08023bf480c838d23aa01a414182850f4620a416840cf821a1fac3f988170fee217c5dd87370a0a08fc21840619922021c05080a3176a156c48880a1010e028c10493bd177a0fd45b78717177e19145ce880907a2033c08c8111024211ec5dd8905121232445da8737091a42345c7868f0a7e220446a8839106a128c253882f10b6134c4518623019601841ff82030efe45c487782cd0ecd033e04380a101460fd45b783d1019e1fdc3f540cf8142324404380a3176a20ec47840a388f60284648808704120f449de83f5014634c439c80cf1b7e043c08681d8821f37540d3824d0fd633d43fb87c1218608140848b1a819f37540d387370af6047ca6f824d0fe21fdc67a908722121f0438f823a8147324404380a1019e028c6c384691bb5028e051820904160f4429f862310b620d4a1840cf819e082410580a1010e0fd40d3810f106a216c08b933f1a1d045e04380a107ea123468d410f81460f4408f88f0819f0f44051811f0412082c0508c91010e0fd425787bf20f220dc47894df1a5d028e104820b0142324404383d107ea028c6dc8d25034e14541fa8c910142021c58483f90412349406783b3050e059c1c083d108f6163439b801d1e0e3afc202928f045e037c06c81591bea390c3d08788819f048c67140a384120284648808707a24ef41fa87390e6e033c0518117091e043a08bc3470226145490c840119e5043e105810f034e33cc8ed8401021a12b2087c5670416476c086824d15921c5c09581bd026216b40c48f0c8147033c104847b0142324404383d1277a0fec1fc87390e3e028c0878b151c46093a087c73702260c043f540a38766028a067cc9107ea021c0508d2f04120f442c68737021e2b5c08b86ef068a0d241a58cb30e3e044c180836b0236033c40d411b8226082c180836b137e270c853843707fe0c440d4885b10ba1ef43d781c9039e060c0d280c7006a056c886840f0f4646d4273876a819f1ec43e0885f019d045e08989bf04160d9c90c87f70fe61ec43e0885f102e07240e78437034a031c188848f1a1e4ecc0c385eb00be1f5a087c3f5010e02841e893bd021e0d140848cb2821f1ce48ed810d0ace0fd404380a1138a2704104820b07a24ef4084836719661fdc90887c1065a046a084c48f0239028e051811c810f08241e893bd08f632441fd83f507f21ce439b8157010e043c08b820b0e221cdc4a0822d027604240898e9d076a120428a8cab0602426228ac113049d120609d822d200d042639b8941283e082c2408515023e158c5668abd034e04222b1c55b041615fc41a885b267d14564a09295158112061058345090214f456844818ab6047c74f4117821e)) (q (ReplayFast.packedGroup 6 0x260402d805903ca084c3488f8d04ae47644fe41e581ea032c4c080d7215e0d140f287070d1e4ba485e4213842627e20f2c0cb024303d424a89ea8197079409080cb00120ef41e382b504ae123c02d8059145e254c7c68691144a084e38a92d683cb002402b80550032003c10983bd091e0792109c48f03fa0484065800900b201541e38a2f04261a3c34882c3144a4ef43d54213945e1c1c31e8f6f0e4a100444389ab103a10dc19689250c6628a20f1c48d0aa10486065812103c615ec31e87070012015c02a8019001e44d40fe93250331078e00483bd019604842bd800f003204fc19687070c7a02cc052805700aa06640fe822f03c6084c100868f0e4a3dbc43e83ff0fe620d484c9191216e2562109c57b001e006409f805500ae06640fe80b3014a08bc0f1870704261a3c392887d0fe6426448642138af6003c00c813f00aa015c0cc805b09c63eb42d487791255080602c805504e20b0a0f1c1e30402047c4b193bd12190806196805900aa23ec35182c304e223420f1c32d0c7a078c46b86911f1a3dbc46882570802238431988fe83c718f408f86911ede0ffc8c8877912b10486065800902420f1c004863d120e078c10081fd077a48a44b74201801208041de896e840315ec02b80550032003c1b181e5827e06620f1c9070cba15ec004805700aa0064007832d126e0ef409f896f023e42643fb87f30f82205c0cc863d120e02dc05a80b3014a07f411781cf039210c43ae808503460ffc20089c1049a4b2c36894048243048453293bd126d07563ae941881af0ef400440cb81ae016c02a80cb131204844ce81d503c6138a0eac7050d1e075439241e38a8e260a0eac87d106a41b44c3848b130504861e380088197035c2c680ca81af048406b87df001218f446e820b078e267425587308243035c31e87df00ae01544c4838f0bce0664981810d133a04844c389dd27662372090c1331ac9035e3ef805b00ae07f406b8989071e1e642f39303133a4ea4381861d132621747d3887f258d035e004819503fa1f7c06b93031339035e810887d110a20d442f9427131a47fc0f240cb84262622004c76701961aec004848f1171032e090805500ae067c0fe85cb021a18f406580b300b2035c0ea813311ae21c40f1893d0736157c92f83ff0282250c4bd820112b5078e0fe863d288e1b520eac00912a61a544c386db03fa1aec31e80b501660ffc2148f6f07e61a3c0f140d780ae0d8c97f848f0d75032e00490f100ae015451785cb033e04cc0fe896f0466032c4ce80d707fe1b5a06bc10d0c7a43c4927899c8197241c099896f021a02cc02c80570abe497c0a089c112f61fac44f8a4e80131d9c878863d00b6015c02a80cb001225bc46580d703aa172c0cf810d03fa4ac42ad8559149e28fc2fd85a883ab43c400487671196048611986e081af02cc02c805707fe0e6c4ce84011382482c1f98edb021a068ca67890727a628fc06b87df269e40c206bc0b3003247da004c0cb0ece18f4059805900ae006409087df001222b406b83ff073622c420088b307e647dc76d40d78fbe15ec059805900ae015400c800f0c3e22f481091e710fa221c4028835103a04e4452920b116606dc21790b7038237d477e8f1310ce3afa004c1210fbe15ec2e5810d03aa43442e5877f00aa015c0cf863d0166016c00c800907fe035c2d4838f080226bc3ae8e7d0eae53ac76d8f330dea1f14a6787690b9d035e1ff863d016a029406b8989080226bc7f28eda81af0ffc8c8400983fa1d9c35d863d00b6016402b8055086a3b647e48f811c2208c434780d709c639ac7d680091f9d08c6218881910fe08c221ac63d03fa10c440c887f0d7602d4059842907e6078c34782318e4a3dbc2f782138c020e3a0f1c05b00aa18a427141d58af61a543bf412181961d9c09081d503fa1b8434a88ac83ab185c05980a503aa08c47a841d580ae0164090839b07fe185c065863d03c6075496d8701086a4ea20ead1e712b1048630b812103aa078c2f784350425147e2008430886b1d9c31e805b00b2015c02a82331d8e3d347a18dfb263e44d20f1c05b00ae16a42e585e7021a49720eac1210ef2185c31e87670166029402d805900ae0154448823111623b1c7a68f431bf61c1c80e83872752221c28f81e3103a4c5421a41218ef218f43b381fd041623cc37088b10e0e0752065c7670d7643c431e805700aa1dac08680cb033a0482109c5ef275104861b1801b00b6016402b88cb009604840ea87070e0622c4463839b1e061d3c9a541d58e4e21f441a93d3110222fa090c05b00ae1bac2d888b10ade4ffc45f40cb8242047c0868617098a172c46580cb0c3e22f2065c05700aa1c148108ee11c2a221c40e878903aa032c88782128f13016402b8055226a10c419683ff000d1dae957876a8eff015c97f476ba1e21d9c1b1857b00ae4bfc465476782f202cc052805700aa08a4046446d88da3b82375c05b00b2015c2af91f08dcb015c02a94b68dc3015c9f946bb8dc202cc05282290c7a43c435d86e103fa015c02c839b07fe4ce402a819d021a1a544dd90ae8dc3015c02a86e08d77015c02a86bb0dc3067c04693f48d7702cc052822901ea26040fe805700aa067435d90f126721c1c31e8019001e04fc89a805900aa0cb436ec275057d1aee08690f126721c1c31e805900aa) (q (ReplayFast.packedGroup 6 0x1202451c6851f0e3bca3cdc5710f35228607d8138913f0f044374001839200040e64059844a016244bc5e10c7522462ef929690e3047c85e486f8eca38c2363c6c50d8e02fa1f1c3e3236521a620983f10e324a4479a8f15242d219e30391ce908f211c2df4863840e50ba42ec35f28a5198e33185a690b31c641d7869e893f127c3a945eb8bd617b2428c5db19110c0618087509097177c3ae856923fe25ec2ff934290731df4079482d801e0e6a414c333067602fa40dc75703d61f7240cc1e902e9204e05580bb0451203e30880be901b106488e86e09007181c36887568fff1d549ee875283c71c340f147138802083485087128fdf51d48a047e981c201c2043c6f90dfa021a3f3c4a727011f96a78837c8b93172480685ce8e630cfc39847df844e18ea093c84303720d7c9e740998bfe0262004c009024d080e004820289cf002427345ed801217b2202c00908090f8600483e08be300242f8430180120c02240c00909011476004851c8223002408847d7801225b23dbc00916911ece00495268f630024a92469f80121a7a3d7c00928211eae00494da8f530024a7e47a3801237423cfc00924791e76004932c8f37002443747998012489a2cfc0090b3d1e3e00492408f13002483f477f801241d23b5c00913291d9e00492468e6300248a6421580120852375c0091465148600485208dcb00249f7433580120cd2370c00929791b7600494d08c73002431c45938012164a36dc00910591b5e00494e28dab0024a4846bb801251e234ac009287d1a3600494708d030024a39465d80124f5a31ec00927c118ce0048a0e8c5b00248aa461f80124a0a30ec009251517ee00491468bef002491545ef801248ca2e5c0092385157e00491ba8aab002482344e3801240a205fc009017d00a6004802889b7002480d44ad883e4642253c11f022a2a9a23ec651282d11461a883bd242510d62ff8a56880f0ecc97343e3a09a1a321e3c205022612b21e1d0410ba509f638c827c876b17642ff80b710421bd445b438f85da0cc41918752870b192c9914383834e420c17bca67198d0b3e1da90f084fb002420c8ca2849b010c95b42338e32543a118c2950d09085e3b886b284031bd423e84a7230d07fe16e93ab281d07961af81610411036e18d80db068106fe1de9050836b06d41f189b0836b13cc3a786b68367295c37c81538bba13cc9fc82170ba504f62ec85ff0df21bcc2e786ad016503d60049002816f00242ff891b060202ca05ac6c3070502ce2ff9224814b002413e409f8bba4a7a04cc3f126be06d40d991f681131b0c94e40598782116202bc5ff25c1015630585aa8097030c871913b013e054a00dc3e30375006601a823901121fa4167400fa57205c2004c009001e0f0c878800f8012012c19c801b1152002402c83b900ae0154046801b0032003c02c800907721b9409c80b3014a10d41154059801e006400d81370096002419c80591151016e18c81be80b3002402b8055296e1144989401b816e1f7c02d813d01ea1a3c025800900ae015415c8339056202640ff888510be01640cb8dc5003602d202cc10d03fe21f43f9800f014a02540bc800900b2015c02a89250266101c2f7820103ca104c7e68f891c2a3b8417b8e708403440448641e592ea42644a14099809603d4158800906720ae405b805b027a1a3c0ff888510be21f441a857b001207940868dc50131079685b892a816f02dc0f241ff8012101c119405b8012015c02a805b044a4fb202dc00907821f7c09e80f50d1e016c02b81ff04021b842d481fd0aa9080696c87070e0609344c941ffa60e1dfa07ac0f5027b012c0048339126d03d60258f050012016c02c805700aa006400783c127da172c0f28445027e006c1cd848f25ae03d44c089f90d223b8a090c27928f502d63af8384813300243af801b0fbe0e14118404b80960264004805900aa0f0416340998096016402a82c700960484271838f016a015405980a500ae00640078547091e04f4100809903fe18b498988a50f8a07120ffd2a3001e006409e80090eca016402b80550e76113421c94f6816f0f04004404b80961aa499c404b871e012c00480b7014a1aa41e081e50aa5012e271838f001202dc052805700aa0064007813700961aa41e392a5296e22a2025c019001e04dc983804b09b607fa271c05500120ee402c86dc89571d7c231448b84f20c2a21ac7650bbe475a1c7c12100b6015435484e283ff391402a800911fa177c1c7800901ea4fd485789f3086a07fc4c044358e0a03d420588e8871f5134004412182424ce41c783c7801203d44f783c1075a0ee49fa8981129e1c1c476912313e64f4c4fa438f80b2015492682c6849b17dc4cb42338bde1c8a118c05700aa0064007813f032e012a109cdf3070e38720f2c00900ae0154112819e83c705341a293b681af1b443a8400981ea002406b869d0d5227e206bcf8b001203d44fc805500b6138c06b85471419035e02a805b01ea27e427180b5816e02940f14009801202d435486a7267102d600480b5091a3e6450a40cb868a4df205ac0091f324ce2004c0b5024200249fa80b3014a015c02a8019001e08a406540b58d5202d2065c139262502d62468691123a197405b80b508d21b44340400980120ecc00480f50196035c1e389fe81af035c06590af01ea) (ReplayFast.packedGroup 6 0x13044ff826d00c2208c3838b19092a2764244849b173623d43d149ff89821e64383872310fa1fcc39083c90762426408691271c8a27fa50dc1810fd9208e56f87990e0e1c8c43e8b7d106a286c4118d52943712546a34a15a26e0e32507c11513751eae2b387ab0936122432a89d78d764d3247ac10d1375203e309880e8983130447a8ce9204221f441a906d19c123d647a8a0f184123d647a82750f32464c4a68723110e207443e880507f6283c5868d591da234a4413810d13ae2eb2507c4c111ea464c3cc894d0e4621ec3fd827526321e645838d531b6618246918827021a2f3c1028ba691eb13041d88a0f0762285439083c909821e64383872310fa1fcc50d88f528662a7247acb0711ea36ca50dd533142b0ec42608a0f0f324ef44a6872310fa1fcc1d884c1224e4262507cce1272a2b1a3f3ccd90952337a253c4a70fce2cf24ebc205137523d647a89d7289123d6a24817511ea07a40c044c1891e1302506c4db05b24b324dcc3030616405c4dc44c189824f0a4f8c4a90b31130639089f1079213044ffc22d16323d42260c9f10762130424a8afb08162e6a4f8c27113e21eac4ff822d092a152c58c8f411eae3d4415482bd1e8a37f43c384c9289e3d523d5c9d90912527424d87aa93ff0feca6349118c862442433c75d10cd229635188a4918f1c5c463480d88262032098c131289d11fe37c847e92df1bdc4b7401b83e2006a0ffc3f503fd08ce3af823292cf0654a8f49058bba259a2bac75d1209133e03b84ce87bf0f7c2ba49fda97e1ad2028c05127451ed601687b493f31774a90405380a644f24fac0cd29d127ce1a792728fb302e43ec47af81021eba205c707081511fe23f93628eff462c3bf48c38e6e466a18cc5dd1185002e18c800a8f1343dc3c446e5a7be1b924f8d3bd278527be9d88b3293db0d3461d49eb87ea531a4f1c04722f5021e37a808693bb024480049d186160c24479c33305d923b647684fd01760504479496f8dfa25bc4bd49cf8dfe11d42c394d8939b1a5431b49c782fa3bfa4a1c273008e0dfa370c5d9149912e601284b91285125e24b86ba8db71d7430145ef884610842f7440f881e352a2b6c3bd0d761b6a2b5c3b907ee1bf42b6856b0149145678586110dc1045e28a81168f331e643478691138d272638a840484d709ac3f249c7938e123441882711819271e2468daa8db71b6c01180a48bd71d7c38b85ea938309d44df83bd06f604a436b49bf86a60d5430f49bb8e4e44d443e832d0f7a4dfc18549b7833e267496049af84e604bc6e249ab8e2a02da4d3c34d07a9227e1fc8339113d268e103862292cb46444b290dc933b068407c819e932f07d43aa412187f604824cac60f1029264e78b9144835f0d7c21181af07dd26363839386929b1c0c4a6420986be08224a1c57128a5241e11180be8fcb0d4c3f2479990a61a3c48389430d2e260c3838799293a423437d8647223e043446091a113012536382870719cd250e483894d120e1a5c4a18981130a241c4c18345130d26260b08910930f047c9c749858d222e2a4c1c29f0d2233224c0c6911af125fe0d383d492eb23b48ff496f8bfe076473e412783e6049a4b6c48906a623024b1c5e3090a24de3eb91da924b06ec0e24907a77a1e6634b8c008c9b4644300859d0dc10a7e429868f0e320a7c49286450912126c34086ff274e136a14fc64d0e32214c34789250c8a08c48ec908d274e095c13a82770f3200941ad86ff080a0a7c08294b1083e41cc21f91670d9213ec2468907126d0a7e32287190f3251941d9815f0d9e0a7c0ce47998c8a1e6249bc9430e421a2c393887d0fe6446c89581190d2e2baa495c6370e720b4418449259256249449b49078e0a1c0c483492592561234492495b87fa4eea495c68f0e320a549de864d2a6624aa4acc43f22ce255e36484fa92a7519409c494f820a0e7a495c64325ae11bc9df464d8c9a253c495848d126d253e326868f2311253624a893692931c641d28291093d1936326892b124905ae2b9816a928f182c86c49438d224f8a4a0c56d125124f61f085ce8a7709d429d49378d2236aa495c71f10a61a3c32291d9123a42349d387999252167c3cc847306ae165a492c6910d2e3632326c68f0c860a54326946f124924a613b826700512496429868f13aa4e9c13b80288727151431b400f872605a40074551815202f42a844438872110a3d5c8c10f55115e22b8636923b1914a3748a99d0e3cf40e18f58882f04044544163875e105c0b1839a82d71c7c0b5491793ca08141058b168303385475981811ea118ce24386329223191c0ac490d815602ec11749079b62323c9ca8b0a920b1c6421386070ea923fe9d98455213923f62ec873a91f7159c2d848f3872214b4476425384a61ada476c5690bb623ae63280fb0ba923a681e90d291cb15a437f48e1884a02fa46ec061061118b646b862c918304d446048db8bc6236c2c584850fad236e24b84da91af011c2c544a5894a397a46ac0fb0379234694885351e69232e111878e918f180418048c58ac24dd2460c12d005122fe26d88bd8fae397a45cc22711670eb419f8458816f176405b48b188225232367c35b295d0c063ae83008d9b1b3c36680be90b3106442c48ad88220eb47af48ab87e209f2454c0f90389229614a9402875709cc1d544818d02)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x418427186f706aa0d4c3e49453025e1b1c60642c584ea4184162835305310cbe5608fab04ea45641dc829307ee418415f86fd0dee0d4c193832f08b204bc2b6846f15652b0613a83b90d3a0b22559c1890b590cbe193832f0531250e4a1948293ff27fc7424a0b8c7618d40748a0a938f3af44e38e2a803337e470e8e271bce38347008dfd01a6070c00c4ab1a2d609623cdce5b0f3600a2531d20725862982488c64b14c51fbe37c86fb0de6191c488837d0fde546252dce0f1f8213247df417f9c7a05fc729429387720a4a51fcfef1f3e3d6a149c29307ee09d42fc906106fe45644b649ff899239fa2f6c53f15ed13d6826923b14c10cbe1dd845885270a4c1dc83f704ea0dfc83086fb14b61bdc2fc9055147e45641a98157065e13d42f6432f865e0ee413a90610df6296c37b90510dfa165a197c3b907ee09d41bf829320aa0ce4255429387720a4c1fb827513fd0a4e4d782750bf24564a7686bb06a60ee452d8ab1057e0cbc110821b0526381a558c9af04ea53b41a983550772414452d833929321b1e36a916685271b1c14991b309ea02fa557c30f08f52a963d1859b09152a8e7ea932f1c292a7619282e495371ad435b808301e92a16023895294fb38047ba84c91ee129c6754817d1d9d18a631490fe892f41841a9849694cf3d9c2648f6894cb38147cb84c91f35296e1dc83f704ea27fc1fb82750bf245644d7856d090e303483186f70dfa0ee41fb83390ad5293e4db845c949b009400b813893c7278c7d54a4386a2209c5f9804711411f2e3e58a80877702a405c822a865f0eec4db832e947f0fdc07084aa8ad70dfc097905103ca122c181809701524b4224bd51508b512162938634814b178c1fb856b0b16121409684970149045e08b900f1f8a1b648044a399b062e3c6be8d8b15de333410388df022a4de2516cb0f1b96081c5d7437986ee0de4022903a942b0c7c36849b9829a26e213cc27913ff278c1bf49b99dca3b7c36c8ed290e312a406848238e3202da31ec76b0d024a6228fd38b0e49130668985e91a2d070638c80b2807f070466a851f007e13045ee451f83822d6c1d8851f092a4da4670451f83823352260c3bd03c9075e0eb8a5a88a30ca43a94409a23632b20f2c3fb0f46276413c8377025e208a0e0c03f03ca130420484510a3e125438387990e4a221c40e887d106a20145998c19037e2f9c2008efd0862068c0d381c1185242dc7468c208a632ccc08f8c188a3f079460644c183ca102401f8451037e30b438387990e4a221c40e8be70a3e2cca228c1e517e910260f283b116664da49e18c1883cb1c1c01f8799098207941fd827913721e8c228810d08121c9443e8887100a20d440e8ed10b0a348a204c9b90f32354c995942883cb1304383879907620d1424a8531217a079431e84091e1118f63838725110e207443e88051f1a0d1485e80370802406464f842e83cb1c1c3cc85310e4a221c40e887d0f7a0ec47c68257068a42f4260849503ca047c6de909d23de0ffc200832d1a460fd41858085012618f42e241e58e0e1e64298872510f61fec43e8835100a0ec41a290bd098212545d381e516da100477e933d20da4ffc50a41e5807e13041d88495174e0d143cc8707217a1c9443e8835145a043483693ff175a07945d9453189820ec424a83450e0e1e645be88711aa51306383803f0f32351c392887d110e201441a881d09820fec4dc82791da2365c4ff8d1889df176489740578bb2015a02ac56f0e2e0152260c4c10e0e1e64392887d0fe613bc1d844c194721c1c6a387990e4a21f43f983b1213204347c68257068a21ec3fd880523fe397c24d8b9b142613046d185311a3128e66a387070f321c94442885f1736369c108c20b042247ba277cb9b01ee365a0f2c7170ade17740f28947279213bc507463d8346121c31e4a33965630545f1851f8416147a517c4870ad91e8e243827913b212643d14a298bba3222512cd3d11023502510c3bd23e906fe13a81be9393190c4e44a1d86aa0d4c2438a0f893200a21efd21b0ead0cc637b833107be1d4a346c48909361a32506c48d18d110261fa93ba871b2e7c5d284a9170505462048151071927062008efd03823dba090c275077a01bc35489c105920484890440f9aae103a4ffd429104d27be4ec911f13af122424d86ba937304cc47ac3bd047d208e24386ba8f57122424d856713ad130626d86fd141a0b6413f933109450b0637a8e7c807f1e6439084c1007e32f45638729110e20745ad8205086e2f74196806105820f2465e820517ba4ef467b870304e201843d58a0f19c10b069de82710606405c4dc86a905811eae4ec87aa8dc32f644788bda807f13043cc87070e4621f43f98823007e27bc1d891930dc243744b286010eba14a440986370bc23032370c8f50f321c1c60c86e10aae2a749348b3291eb159c1ca86e18f321c1c3918887103a221442f8b19267a10c41ff8be7166630b49d983511e66179c9a68f93238900fe41187990e0e1c8c443881d10fa2014260806113fe464c13688f5007e3b4450e8b6d1a462b548d586e1225d28763cc87070e46221c40e882700c225948c893bb01560ffca60842f065a122a01fc70716324cf401f8b6d1a46283c56a403f8f321c1c3918887103a209c21b8431065a0ffc2458edb007e228247ac4c1072a) (ReplayFast.packedGroup 6 0x126435d864506fa1cdc39c8051004619e427285030a1213cc02986310bce1d2437f85570afa16e2029c22d00a64c4c20b843480a72a6454b93ff1519014613a80a5007e2454096848709321aec1be87390d964764347849508d61ca443e8805057a0aa415c864513c60d8c07a8173141608d416586b100a215e40a9822d26262a4c02993e9012a296c53e8a65014e0304187842929ee00dc12f84df0fa21f6c1094053845a144c2c381a9036d0146052803f04ea04b424c8915090e1aec8ec82a914161ac416580f5046a05cc1be87390d1e11ac394887d100a0af415c864513c60d8c35794f500a6119c02893e9049a4c4ca7b8a93006e296c532831109be2a3c80c8a9080a3133c02844679d4e3c447008ecb1ec205f43d34051818639fc6f38e5d1d0638f471a846700620142061c261031a030c7074a959bce38f40be8e34825b09d4052803f0c8a11ac8ec8915025a0d4482881bf104e0aa4a8b88c1903e11d624488c0825b029401f864504ea11ac4f18915025a0ef423a87ab27fa41ac51aca950e2e1ad435982e528a602f451a4a95a0d64ff438b86cb0d920b948b38a3528a520867ae8fa11c5a3c047e38df11fe11ed67ab8f551e8a3d2493e8dfc88eb029401f827523b204b41de868f0e5221ec3fd84748b0f4c4c0e28a7314ea406453b4475952a11d421acb25086a2c8a130c03504c111d65eb8be11bde2faa130c2610fa61e340454141877a029483581730b0e1d743ce814106fa1ce414588210e9222d4359428b88ea0a2a3cec75d0dfa1bdc2cb847112de13ec45a80bb22b5161e2a5822d26262a4c2f68a7d137e299452d8eb91eae389c0e387b4825b029401f864504ea11ac48a812d0e2e0b1c3bd896d0b0e4d323bdc0470c8a24549fe906b0f3a1882163c71706f60dfc37e87370cf6165c14992bc825b09d4052803f0c8a11ac48a82c713ae12241bd8377118204cc09685870b121cdc37f877b076a2afe10b8821904202ec95642178e92085a3bdc173093600fc235822d0ef6029c1978071057e023480b843f0e9651a4548477b807e4764235854b02e6122432289e3036e2b2c55f874b0ef610a255fc22d007e0b148b3901708da2afc04682bb28d232da162c4fb116a0b12565c03f07221d2435a901700090b1e13a80a5007e11ac9fe906b058e0dec02386c70daa2b2617286cb14c10b1e052803f04ea11ac9fe8e0720d649e432286fd0dee1884023803d058e0afc0db8177063618bc6f58197085211b40e28a7285070a0c05f456b8cd63e2207ac0f50ad600a254dca9b010203d4a16802893b71c64212829107390e861d089db057d2ace31782be84cb22ec559413d827a070606785750bfe07042ec842523920f0a09ec719069e15d42ff81c1123604f42ec83c3080a1da413294a082831d7405285ff0bb2054c02b80b703a605049c188130dea139c4bd41418eba02942ff85d9016e265c1da91cf0dea25ec90f814124fd2b1e4b78057016e0dec560c6f5235225ea4cbc60b0e2e322402a8735132e456a304c3ff0e6a1d5221acb210c122cb20a9c5ff027a10d40a982c08e272a644788a96839308140e444e397d22a7c3898c22841b138c517820d17752ace07a88e487db0fb41f394ce945f2b842718b7e9417191412a86c680a7014c7c882371ed927fe1028b3493e713ec35c43e787ce07c41f649e3a40e458c35940ef87f60c2a029ce1d1f223eec7b68eb51dce3fac7978fe9019a00c418780ef03b6014a255c4ab151126fe4ff8de6935f00f40384943860e08a431d48f3946e05d40f4863486830c6c1a0489ba8ee463a437d03d22f207dc2e8479b9c0e188403582be84b7096c00182608edf19442b5d4bb046509ce139826d03ca19f490983530dee1bf4479856a8cfb3fdc181427384e6491233cc6b9153a1aca33ad0131ae1188636a85968bf317649b044e3840e08146b342c78172029c16344ab9636082c57044979fda38742648fe8888b25b48f143f7897e522c3b740e181c20c2a1dcc46d28d232d21bcc0250bb613e4632432f8172029c1a042c9922e2b72163c3411f050b1636487568537141c39d42938e2e1b24a1d40a584ea0292121c2a11fc108ce27886b882af1da400240a5814a0ee483085f922b226fa052c3b9014a0fdc0ab85f9272e0abc1194157814a0a4c1fb915921aa3eac27186f70df60d4c0ab824303160b12121c03b0912254a119d0550955029605285f905261c7c1dc834f04660a6c16383a104860fdc9cb886f0c420a5416489f302d700940b542c9825a4bdc23a92c4858f0fdc149886f0bf20d3c1bc865725310a6e14980a50e3e08cc3b2829b088a375a14dc0a504661d941dc829307ee483c44d871f069e17e41fb837905360e82052c27504660ee414980a522b2418437b86fd07ee0dfc3b28463092e062416385ac814b456411983b9052618e41dc823322b20b2422280a507ee278a052c765014a177c50542c987720fdc1bf90610466456437b86fd0eca0a4c22e8189058b250c2d6423384660b12163c2c9008a0dc4132879b0cea19f416342c9859219e415f42c5858a456413a832e892f0fdc24b42c5858a456486a829307ee1bf437b835528a626bc51742c5846609d41629159065f0ee41fb894320c10b168c9832f066e0ee4162832f06720cdc8ac83b905260fdc158905106fe)) (q (ReplayFast.packedGroup 6 0xef41df837d0d1a05041a983551469097e2358a0b29b24ff42388ac88427242c46789c5134227a48f08a528383029401683a9077e0ef415a80170dee0df4086812d97ee2fa454f8bdf166a4784615404788d6162440f40178382011c1f98737002a005c3a9809ba0e610fa00bc1c1008e004c1d483f3014a0efc15a82b905520af439b873906e604b433d8017002a0db436584c305ca084c37c85690d72171c8ad80a701361aa40a042138dfe4a9c63241c1808e0fcc00a86f3014a00b41d483bf077a1ce439b812d03121ad417280a901361aa40e0412d802e005409682130ea21d4c3b890730d6d084e322809c825b005c3798217013a4bbc35a82130ead027600b80150d961b2417289f2808f02741b98739008e47f41b682b508d6467a023c3a907e60ef41df802d014a2fdc096804683e706ec0f881f30ea90276354809c84ab1ce439b83df0ba1062637a87490ba2068c0c44213a0e60c8c21480270511027604e81c187521c5c37986f506e60fcc39c82bd05520ae415a83bf09ea162c0a0418997ee04b45f4812317bd04b64ff8a9e808f2fdc5f48bdf166a14f4615402d805a09b44ea804681a7130468a40c38cfa1ae435a801712ad011e01680a5149200fc4ec83fb04da476432280470f46125424384990ada1aec90982b90916144428480d312a5011e016826d014a292401f91d90d1e191423489e313b20fec0618047025a41441bb84450dfa0d0c37b835306aa381c36386d50596298435e86c903160cb441481890c26169a0c4c94d021a1c8c43e8883106a1ddc0c4875d0c0e1d541ff872310fa201441a9429079e34420c5c3fb04da385c24541898b0a1b8c6b6853f1b2904b6052802d149200fc13691d908d227641de82b91fb20b6c46040d394c21cf439d40c3805a09b40528a49007e4764234823f11ea0ae415e80c2818b17b457140c3807e27bc83583fb0916447c37b86fd0c8a278c55291bf014e05bca2989ef007e4764347931315e24c6c579402da32609d401683a923a60a7c06180c520a20d3c38c823b01a604a42438047092a123429d873901d203d449a876a81eb1c6437f85790382496ca50802881d309d41d491d3025214ec39c91f9051e00a482789652265034e13a83a923a61c6424a8a850caa3f82062cc0d018709d401683a923a60d3c82880a5122a19140458495090e1c64060c0470dfe254ca3280f5051e431c1d082550af20d0426580e92161022e1a782750752474c23586450e32273a016c275014a00fc48a91d90c8a04b424384990d7600b41f99051104e0aa4a8b802901f651941f4874b0e820a6c35940699ca639a46f38e5d1c7a37c473c405b8d66140c028800b031a3de47b08e0114fa016c7b8400b9f8e383c7df8a5b1efe452c00540519d1639a46f38e851cfe49f472e402d814a00fc48a812d090e126435d82750c8a11ac4f191d906c601441de856d14421cdc09480f5018a54249a6829311aa00b4036818b055616a4505861305be02fa016c03f0932245407a82350c8a11ac4f191d90116405c14682a7087e459c2818509005a06240b280eb26e100b62c681790b52067c3cf80c100d2030c72a802d1c01030e12d87cf0fa61f44888878d0f0248847e98e671bc6399401887d480d33d8c12d87cf0fa21e843c08069031a461470440699c8201a471c408b8e2e282c15f82df065e030c2d1915a805b452c01691850f021e2c04540c5814a00fc0968499122a014424386bb144204a407a8235021a15b439c8737077a09d424a864508d6278c8ec836304261ad4359930f0596405c16f85030a1213b406292c10312062c44d8756818b23544a6810d02f21a3c061805d00da064c15d80bf0e4621f44418835105e161402980c5115207e41dc846d0fce1342062c0d3018a3de47b8856b182d03160c68261018a3d22069ce4b1d0a39a473f8e5d1c7a034c5574213929a00fc8ec868f0c8a05fc28184f305161d24318872310fa20d4424858518222f8c5958c1300c630520bfc6c90d9611ac48a9167202e05fc053806d02ee030a0bfc0a3017e219c2a940c39566067a028c0a5007e2454096848709321aec13a849523b21a3c322805106f60434a788a85027227e470380f901861ad4a4c82e5057e02a40f040c38e021d2c236872310fa20d43704051814a00fc48a812d090e126435d8275092a4764347864508d60aa415e80510e2e54249a689530aae15cc1be8a0b037a1cdc39c82cb0e2e180c116872910fa20d42be93fb00a6071404a80a702de456c98985e715ca2004581405396a62d944c88b7480a309d4052803f23b20af415482b9025a1254347864508d6278c1b1872910fa20d402886b50d664c3c281850900a604341b988f929e24eec839822d10421ed4389817f25f603141304053814a00fc096864500a21acc27685070a064c3c35a8275122a121c24c86bb06fa1cdc029802305ca41cc05480b90eae250c30a405384ea029401f8915025a121c24c86bb06fa1cdc3228051261e476434784950e5221f440286b505961acc28482bd05520ae41b180f502e606f4145823505be161c40d874d00a6030c7258e5d1c7a2a543d38e7880a7119c7b64051825a1254052803f0c8a01441b994f1150a19e439e829a80a3029401f827523b21a3c09684950e5221ec3fd887d109220d415e8915090e) (q (ReplayFast.packedGroup 6 0x152c7ee41e5a4aa0e3a0e0c75f083642120dfc2cb031713948b341298e2a1b0c9a4812920b505fe0bf8b9f0ac22e820bfc55b0ab22eaa091c20b024505de81e81770c1e175a0a0c6fb0f3904f602b8ac1016d04e62ec85ff246904ce029906d11022eaa097c4f3241104b612a843e8253170499041218ebe02e405d841d1005046e360923881eb1b0c54d401784ea27543f08016814b14fc43840478d2a411200bc04707e614ec00b402d8ade4d3200bc04707e6438400b8275037e123424a80f5005a1c5c3f78a84805b0484023827520a206fc1f98351002e438407a93bb092a123401680a506c609ac51c8a4d097e04a409794370bba04b4185809311421dfc08d87470ba104be0978b7f15c232fc6ad8d671aaa460c6b0412f845a04346e1939d0afe20f440e83c51e82096c09787d3012600ec3c68e5310c237f2097c8a111920fa2094c1bf092a0fcc135827514850486023801707e6438407a8495037e0d4432284991142254c1f487410e961cec2838a6081eb09d450e837c81d3140c18340c38c1e06c4a2f40c18dee315413281c4808f030c023801703ca005c1fd849504f1011e02380c101ea47e47c38121025247e414783ab069e005c36380e90c8e505a090c34f144103d60608047002e0294099812f01ea011c0998017018204340528141024200b40528be9166a2fdc6018c2b038230ba099c047018604e207ac5dd120a49dc33d856c8183011c0bf83ab0186005c10985dd120a04f40c5813302520eac38c834f002e029413a812122661dac060823b01e9084e0bf8719008e062c0948133005a0d3c14586451869062e0bf834f1442011a0bfc047014a030c00b802d04ea04e4094818b186a177432284f302fe4c3a0c5c017092a062a0e0c1a70a7e409a09cc27506fe1cdc09c418b805a02945ef8be9166a2fdc60d8c231856100483681a705ed04e600b8a210dfa1bdc37d835306aa121c24c86210381011e02380c30e32005c01681391869011e0528017005a12540c58046827309d424a8645122a121c24c8953047e0dea023c017092a1234061802d014a04e40238905097e084a11fc4990d75084e1168a391ea20dcc7ea4047814a00b40234139802e09d424a80c3005a0294563804681ff0cb49ad40c381860fec00b826d077a00b405287a3092a53c410989d1012604e411f80ff0a120c6211fcd6b177e34d46ed8dc30c4a2c72109c26d092a0fec3d189dd077a476432282b9150a122c168850901de5372061c0c3002e12541de83a9005a02940c5c997008d05062f086da81870ef405283a9005a030c1b7412d8bba123415b82b90746096437c850328ba173a061c017077a12541d4802d014a1784023875d016e17fc02b86f5255a079c2e8404797be2fa459a8c1b17ee2a7c61584010705005e023801704ea4142045cdb51b8212a46be4047814a011c0458a49132e030c00b808b025a0fec1398140825b08fc086921307f609b4524802d014a43c444c821312d9030e0458a4907f6005c90986fb04da030c80b82d7008e276400b92130df61bf4136871708d6062c4f1833b101e169a045cc0d008e005c0458717014a09d423586450ef60b1a045c0470c8a24543d54047802e43c4023801721e20294096832f026600b40458017242604bc524826d07f619f416583431a92346c66b84011b32346c6ce925720d9022e045812d014a0484096832f025204cc09782750c8a0b7c9fe84731c0e188437b825e86831d741da432f802e08fc606808b065d09964868264865f0dc400b823f025a029413a846b0c8a476451093fd20d61bf437b879b06820cbc15d80e510490dc61b8812c87431ae435986cb24710dc648a89d714410db638c839f25521d520a0c3fb04f104b6096802d0fc236ba096c12d02820e841b8836c874304b41a783a112de005c11f802d014a1f841b7c36f17ed0e8600b823f025a0d4c37b828928ad0dde5a8840116c5050609681411176275a0a0c01721e204b41a78353005a02941bb810d06e2084c0a04377825a0d4c37b8017047e0a242448958825b04b400b802d014a1f8413a846b09ea2b1c116854b1ae2404c7fd8f5706e728b451784a9122d0b7e13a82de825b0dcc00b9213021a029401687e1011604b21b9c01723e9099681f8188802f00b41df8daf04ca09b400b91d8864f0a64193845086df2f7c2718c2e85371d2440a4265877e00b400b827523b230d20e0c029015e447424f4189a2b607ac3aa413582e64c4a00bc017077e011e0168dae802f0ef415a801707f60ae44bc8fd905b6050402340ef8de61cf43594047856a005c1fd837d06aa0ae407782bd07520ef41df802d154a46fc053816f26262bf200bc29b077a005c1b7804721c2070415a8189026a1f940a04189877a0ad414d804721c20aa41b786f32a2e050623588c0808f011c0a04135a50a04d4132404787520a6c38b88f91c9a02941df802d0382005c15e82a905720ad41de846b008e13d4897873b0a96062411687411ae2002c5fb8821092e10b43da429b856a209c00b837d0dee05020e0c2b50382209c1de829b06db293416fc46b29b10a6e0e08351002e0ad441383ed05c6438423a428985ca41cc05c80bd0d960f443ac41c18382050600b82b508d619144f1814104c30dbc4e74141a4f2191415a846b122a0af415482b90752) (ReplayFast.packedGroup 6 0xb40bb80db23b2459c901830506121cdc1da82b90d8e00ac70380531ed63e240c4c313111905de16580a10682014e15b872910fa2214402883510be00fc3908017122a19148ec80db00ce02840bb8043007a253483592f9012e06c416885e70312014c8368b928363068c81e81b703ce474479893131551062687281c507460c2c39b873926da06220bbd3fd20d60d8497c83e10daa2a6c20281770e92175c0db81e7014e3cc48df81e1079204d473887ed1d66071c7a840a181b600fca2b82dd007e036c23480a0825b3dac7c48fdd0f0e3852050c03f23b2005c06d945705b60b2c0338645056e4be483580a1037a0d8438b934d00c2467c2ab80430e520c2c43e8887065a0ae441a881d0afa014c49081fd086e34f2050c2cb0e5221f441a8a25012e2644667906d19a1025e688906d1a25019e01f91d90d3a025c01f80db0c8a126c802829b09ee12248ec891500ce0a9c7ef88290c1e0e440d881f10052028416d86f71cf60c22033c2b7002e00fc06d8097025a126c8028851091e019c1828085129a1c8c442885f10fa201416885e70722068c1b8832f16e62d8c77e8b50865f220c417887d0f7a0cba1b8ccd31a863bf468b42d185a22e5c4008b8085a30b446698d4318f6345c99d8a1e80cf00fc06d8097025a191424d9005091e152c4f1829b0912405c0338005007e036c244891505b6005c04b872107920d563eb91fe865f072c2e28619065d0b4640093b31a6d0a6e2ed85690c8a265414d85d5234a2392096c5690936476448a84ef12de17fc4bd8815025a13dc3b482d1060a0a9c41481b114150b467d8859b1335025e01f91d90d3a00fc322848f13c6036c24d8489122a256416d802909b6025c069c7171125025e01f848912b20adc394887d100a2124441882f05a2025c0699017057e39448ec83199ed60d3c73840d3929a036c01f849b200a0b2c00b848f065a0dcc06d803f0936401400b848f056e25341b880d306320d540d3806323a231da04bc2d1007e191424789e301b6126c244891512b20b6c01484db002e1c841e483a3012e1c5c3c24097807e036c244895905b62454390801707921f5c247849b200a0b2c15b872910fa2014441882f09b625342c5873906e6036c01f849b200a0c2c04b80a70376123c2a582b7129a0dc40698319034e3cec36f8f2286330c646b7437381a60f3c8b889ec86e30ddc5b940d39a0e345c069880086ab334c6a182191a2d0cbe69b8d3f20223512168c0db007e126c2448959002e405c48a82db09b64764390875d0bbe22f4a6383c905e20afc270851703c1036e01f91d90d3a036a0a0c71b0ecd036e0a080db0dee1bf400b803f0c8a245415b82d1090e126432e83fd0b2e4eec279872910fa221c41a881d065e2f645198bec865f22045f28b2f28962f22168c2d1056e1ca4442885f0282036c1aa896f065d0d56394887d106a30144408c08828300fc06d849b122a122432e848f092a0adc0a08729110a217c19743538dfa1bdc322859712b213ec05e87c885bf2c9c5ea80f717810b46235803e84bf191448a875d0bbe531c1da82df07f9054e29480a281b700fc322825f091a1264243815305a2245400b82b70e5221f44418805106a20bc1aa934d0aae15cc2be8029046a0d4c8ec82a9054e036c1b7cf6b1ce206347db4355850216148368b2d023e2f1a140cc1518222fec1408c1686a700fc966951705962f8c5ec901917d9097e168803f0c8a0adc12f82b7129a0d54391425fa69a155c39481d790fa20d41b8415385a200fc48a82b70eba075c0a9848d0bc21ca4463887d106a0d4c4a6825e81b719143b980db0a120afc80b916684bf21ec41f8883105e21f441a825f18222fec5f68c1703fa2ad4808425f84be0d4e83688811839097e6088c1317f6305c8088561216a14e486b41d7807e11ac00b803f05a20d4c93c875d0c2e476432282b727fa4be41da8e070e5221f44438835103a289412f8f6b1ce23e24759834f046e0afc0c6831b0c5e10bc21b818103ad097e394887d106a1d741da803f0c8a245439083c906de1c5c9a690dd2322180414985570846232c12f857d038a2e421b8c57d18090dbe394835590fa20d43c98c0486a70ff4277846b013b19149fe906b05161b2c04e82e50d8d0d3e15582bb1f123edc11b818c85a300fc32293db05a20adc4a68723110a217c2478495065d0a6e14d8a60865f2ca45f58c0b26822fe218ccda11b36311480842f79812508460542d185a200fc24d8489091e191424a89150eba177c1da82df92b20b8c26d88bf157e1bfa168c2b7002e00fc322849507fa531c9ed894d0e4621f442482df091e152c4f1848905ee139416888e526121cf40029017087d0b7e15b8017007e191424a872107fa531c394887d1092476415483c90936122417b84e505a247fc472930902561cfc50583910596068c16f42d1807e256416582d085ef1ca443e884912ea0bae5f08c091652301c0318c0a85bf1ca443e880517c247444f683d485a32f845f7899117ad0b1e3b288fc856f1a3c8ec8798851710fc53082e5017a4af20b4c71902d109e616d89fc84eb0a2417542738e3202e4213849e84db245411d4169884e05a41d2426b814e4f62132d20725861ada12fd01f25a616aa12dc5290a4e1d5a12ac4c7201908fe32583e284771b2c36480be8427)))) (q (q (ReplayFast.packedGroup 6 0x87c3e2425d88321c6434f40d390fa20d40694239802e2f0a10dc11f25264a3439141bd8c1650020d8c11f24de03da077cd931a224cd45c840d398ea220463c40a1a90a00a2017d4b911d900ae0158017056e00bc8a19355277a0ce47289017057e0b0c1e086a901a602841fc82dd05b6010c2cd920320d612745308361143211cc35780ef08bd034e015802f2286394419c93bd26aa405c06982b7002e0afc1e080a18e5221f43f980a081a70adc00b802b005e4ef419c91431ca24d541659017057e0f0416186a91122191416e859b093601f416d84db091200a40d889e30e5221f440283f920b61d7c2c4845f01a60ffc477917126262b3a0d8c9e30e5221f440283f920b61d7c2ed845f01a60ffc61f837282ef1d941e0822500de05dc8c78a4f0e72219a0bbd445111e18e2017c02f181902861d88b9b19aa441457d402f8142005c0158645005e11ac0bb93fd20d606f40d841dd980a2ca4a188bc2837b1c5c305802d279a0d820d8c02b0bca05ee3af929f013905de017846b005605dc2ed875f18fa182c2e44177805e122424d85670c8a245438b93db0a3a0d4a050c017005611ac017839520d64ff43229445013a0d84016402f88d600ac01780a102ee06c4235864523b21a744f1854b27fa381c4a6802b002e0adc3918005078205ea0d8c46b005600bc05091d90d3a05dc4a68017056e1c8c0d88133019205ea0d8c6cb014211ac015802f23b21a749fe8e0702ee41ac00b92f906c20b94505803d03620f0406481a08363476434e894d056e1c8c235801702f7220c417887d106a29bc2c2828082ef1d7c1da40a1805e00ac93c846b002e05dc2a580a08193086c0d840a18ebe4c2424d864508d6476434e89e3014210fc80b80c907820012064c3f10bb615a48ff886f026e001407d83a3057a10e4226800b00a220843da86d91fda3cec4448f7481431d7c98483f1053613dc2b4849b23b2191435880c9037a05ec0e881dd032e028481e810325e20e420eec5db0ad221bc0cf41d1857601b4406845882f7176c8ff813702f651920dec6cb0bb6191448a83c107460af48ff80eb026e1ec40bdc7490ef90326215844d089e03240bd41b1844209b20bdcfa91ed63edc11c87e282ef00ac3af930907e2212a017c02b0ebe11ac017809d20d64a7c2f281331e2e189c0dc935e8267104c1f8875f0c8a4c041d1845e805f00ac01794c7093612248ec869d129a245415b872310fa2124099865d08260fa40d182f6826700bca6391d90d3a253415b872301d321f442482ea805f00ac1f891d90d3a515c80b894d002e0adc391887d109200bc1758739093612243af846b23b2245406d841b088e112415f863b09c2150c43240dba8ae1d7c1628a610d92036c22c833f0bf6153ca6640db843e089c136402f87e2126c24494570ebe49e41e082bd087211341628a610d960b940118137037a05cc98981c514f500ae01f8645005612344ea89e3090e036c24c8915006a016c017871700c227744fe827905ae00a440785730b620306081934c80b70fd416e89fc806b13cc98793f905b600a41f091c114ae041c978402f807e00ac246849501b647643228017005e00d407880c100b63f347b58e7129ca0d3c70a89b70626033609d818080b7016c01ac02f007e275432280db23b227f480b8f6b1f1208dc01a80dd09963f7436f8fb6806b3dac1858e71057600d470a825d02f62182060c02f007e2754015848d092a036c8ec864501e23dac7388035069e3bb415382f1062e22347d4405b805600fc322849501b61234078802f13aa476402d83191dd9016e39c873706760bc421f916701d209b2017c03f13aa253415b87230c8a00ac24689e3090e036c24c91d9122a005c39083c907460aa415e817902ee00a4060805b13ba0c2c284851114c21cec136873d0e8a0744a328feb1fd23e4470e8fbb1d6a01ec28d802f13e9016e3908017079205e401f91d9057a0aa432283a310fa20d4015848d13aa278c24a80db01e20c1416582d7019a04cc02d85030352298421481bb0a423d4a02dca4700b6035602883131c0208dc70240cd805600fc322849501b6123407887390e6e476415e83a30e42005c1e4891510ce0c1416b8695085206c2060c03f0c8a036c0158499090e24541d1817700521c8400b83c902f2476415e82a913aa253415b872310fa20d43de848d13c6125406089dd13fa0c2c165808501ba1424288813314c21cec136873d0e8607440ae94651e6207f40e581cf019a296c7e08f7f1eca1e1c70740cd80ee0c440668e211c4e37cc71480d508f5033618880cd005e439c2198ff303ba3e72060c3ff007e191406d802b0932121c48a83a302ee00a43908017079205e48ec82bd055227544a682b70e4621f441a848d092a1cdc39c80f1060a0b2c1688133018223e40ca8069062638047028237031a383a189cfb923090306060831304b606a493d89248627144c52384ed0ea61d5c37a84c7290e1852168c03f002e19141d180db0056125424680f1060a0b5c39c873707fe245439083c923b20af40d8828390ce1a520d8c30505ae144c52384ed0eae181c1414177891a125432282db04f203c418240a1832e40f47fa839080cf15cc069402b807e036c02984690055014e8028043278100ae01f91d90d3a019c01f864501424ff400b906b06c2) (ReplayFast.packedGroup 6 0x42b482e901f28b5131e2438472898702a4053842889834ad427d426b84d640ca25fcae714f212fc0d38acc897f2af45748ad9159a048c53c42819bea3ca42648f2684bb39b46f284c91cdd090e90e923b0ea1036e1d682430e32106406d929084870974121848f0275090e12e813b075a0a54140829f092a090a140c09d0ec60eb424a82138cea084a12ec3ad05023acc1d6825d14dd0a0604e82808487090c0154281875a0a0224bc73524d9122e2538ae482f70b640bd44858a7e4b5223fc4890fad11ee24384990caa120223ac49b09b50f7e12483de88e7191424c803488d7363c3498ddf0952370c29f80d088cf17a496a4463929e1bfa035c06b090e00a222bc46b123a120c49442898e3211ac3228493091a099c36b87a9080a057c37f945727960a22228c5dd09e631921f1c64507c5111608f88f1211e465a219c69d29550fce24a825e85030efc38c85f105010efe468929108320fcc1df8444850310cc24a8280888b40fc0fb94a70ccd10e634e8643090e52a2129c76f141d058e94884190e32058c34e8252886b191498744338c8a2394198849b0d0110be24384990d01073e83d81ce885b2efc08f8dc2882f370408f8bbc882b494489644119836047c59a425d87f20972203cb3502262a7a1bdc1a70711094ea9886890b4a0dea0a9c0ab09da054c12943ed9e6a10641f688b304750fee5848dbf040e2ea21dfd29111a2106479a903f077e18521f9c8d10c2a4a421f6c60f252104261ac810887d317f427583c2877f51aca334163852a058c79a8419077e1b321f3c35713ed0f8e279859687c31cd4a3f43dfa4aa19f2131c357083e27da084c263021102763b28cef083223442ba88b9013a02fa1e2c41911a215d4398805885ef105420c88d10ebe380c39882f7017d0efe11088b281df0d5c07742858a92024419d8284877b1a5405f882901220a121dcc5e1296a215405f43b5810214ca1d5c65304f10ea62788028874b38641898e72873f1834a64439984763e3a049c3f505ba4f040498091046601f432e86e507ce17bc11d84ed0d6d0e4607b8b76871f167410a438b8bc24a5a1a8cb33043630620ffc76507e240920d9c4f3281e07fc37c81b285a30d4416e90ad05a24174197c02503710a4e3af8293065d08fe3ae823e870701841fe423f8aea1c6411d87512576181447042318e321b0c11882950d4608fa1bfc64b11490df62108756813b106438c929106f63cd41d686cb05220274416437b875a0a54a98946325510de6071854e86ef0cfc19b9107017d0dce3ae94cc866315a41bc425184a20cc20b4c35b02d105ee327817a86e314bc23f43538e72230a119c65104650d3e7498f5086831d9422b432f878217aa007c15f001d03c632280f0863710ac48b43198c8626220dac86926dd06ce0da81b2862f047c1c543118bb620e48ff42f7844211620d5c2dd03563dca0eac6c303a90b46a0782cd09f50b0e85f92b484bf00ac9de802b0cca3032125c6f30d9e1daa08ec6d5127903a6308882881a7121431d403d8e0a1c0c51d402b807a097c01580e91b561c0c00b83b1181a0bdc1fa82d08057097c0748c0d056e1ca408e802b0e32034c01e849b091e1224a27854b0602284c34082c30e6e19f41258719076645243a280048603107c1fa8789080d097e0748dab0e06005c1d88c0d01a600ac2ef875d23d2097c17bcb9b15f6532c68c425f981a284c244849b0aea177c38c83010d0222fc302828f10520ecc9ea9149057e01b42fb40e9823a00ac38c80d3007a005c15b89150c8a126c24784890d021bfc47284db28ae0b8c16d825f01d21ca208ec0d3091e00ac06981dd072a00f400b811d181a0ec46d580610e060b4658c8afb1a8e2e6c08989ba8587221c40e888510be369c6a388ff1735077648a891d052d03be147951681a70b0c6cb8017005600f40ee80d300a60adc394888510be21f440282c31a7a36443828b9118ea03bc41182111b2903be07794568587034c00b82b70e5221f441a906d18ee4da45c940d3802e0adc16882c303ba01840158017056e1914029872910fa201441a831113fa0bdc0694311923a191448a860b0ade00b41ac861f13c64a1a17bc2eb01df0b2c07742eb8b0a2204a478eab15010b0e00b82b705860b466cb83b104362e6a161c1dd00c200ac00b82b70c8a014c7f389fd05961ca4069887d106a2014077888104362e5214dc3b31fc1077600b82b70e5221f441a81dc852f126c244863c850325d48ff847111d9063e264878682f70d6414b403d8056211401e40dba8c64aa41cd40c58c164a4204ec3ad0de61bec20c89db093d00f660680c50056191401e8489122a126c3409299013a0eb420c87191e6a4a444ac839f04d607dc10140c58056191401e8489122a126c340871911c900f6322809d122a00ac062803d06360cfc38c87b0818b11ac2f2884502f500f6015884508d641ac9fe802b075a476406282ab007a1b1c36a8a9b064a0b942089345031e1162062c46b013a00ac32289d501b6005c97c854b20d60eb448a82bf05220a0494892a9296e03145378eb8850306840ce822107321ec206dc9e30ade182c943409d8056027441184890bbe123c1d6841901b502763b2802b013a0ce41d683f90616166c231409d805611ac1d6906b05021064067809c85031d94a77936f1162)) (q (ReplayFast.packedGroup 6 0x2ec035830502220bb40118235036e477c0b1803f009a077c11781c483bf00f41fa80bb017a0fe42148739076a1a541f484e9031f291c3ab4163870202ec055801702c608bc1b783b302e305c489491b91c6a06160c68eac82c702ec05e869507d2412a088c4ed224a2982035c0bb015609c49de848d003200f4030944f07f21ce41da8487092a1264353801701e20be4287806b057a0aa408883b32a3a1a04a5181df128600a40079313025a122c58c8162825b3a9c75c8eb71bda063c75441118a1e0fe40308739007e044403fc01d08d6373a035c2710a1e006401e82f9092a123407880bb015602f41fa83f90e720ed424384990d4e01fc0f082ab00d600fc214810f045e04463028630821f51a46b5406b8d02528c03587190f2901fe9de8061289e1a9c55184df1b1e1de46bd403d8e7614441854019a346006401e807f021e1ce412d8512821f12349de873b0a1a04c415382b904e20aec088403d80fe00640968a6106760a9c15c827105760ccc19c832d090e005c35384950d1e12349de84bd021e20a42fd801f00fa477c46e915100fa007c01f803d07361c94950888702f2209440e821303fa10dc4ef410fa77a12341388487097a0cec15382b90576043c2a98110821f181c03f812d0ead01fe096833b054e0ae41388487091a4ef408784bd00fe07ac0fc84e30aa6001203fc10f003204b453082b906660ce41388495002e20a403f801f00fa23dc8ef873907ea144c3ee8fad1242240a087c12d054e0ae419c8271090e126424693bd0f6e07a408780bb06660ce4214813123d214340c241e9817602c4096801906760a9c15c82bb06660ce424693bd03de10a409881e923d208bc28685370c223b520f7c499090e0ce43db80bb01620cec1998495002e0e5c3ca91df209e528c0f782d9008e1f7411781a10c224aa2096c48d04e2121c33b833b054e0ae415d93bd025a09b48d7811083d3178489782ff008d04b62468271090e19dc00c82a705720aec19993bd01761b448b382f10e761434088caa30259006619d82a7057209c415d83330672121c24a8499091a4ef400b84e50106141c2818509240e47a439d806105e207c426384ed0d6a08ec13e811100321bdc5058289207a07a407c892114350a260cf8307033a2a8c086846d0b21067e09d846d296e2a8c55e411185760c748ca8555125602340cf8aa3097d00660f982bb02221d541b981f7011a067c00c846d15762a1453984bf09a22b145508ac3088a2ae213ec4270d024c5a0f8d3bd03e214bc50a41f18a0e47a4243827d01060ccc19c81f10eae46f4296860f105107c637a874d0fba02ec0f8850084fb020c19993bd093e1d4429681f91051094e13889d08427084c70d83131ce9084e77483131cda19ac72c41bf807e35ac67d84011a69061615c82a70009048ea6f87f1210e44248e381bf23a10076619801d1a6629a46f080e71b5903fe105881d0f8610dc07f9248819f235c3c4401d84a635a400e8cf90802005c6528bbd019e377410581230862069c40b8dd90fe61fac08691ff082d033e5de82531ad2007467c80cf1dfa068c0d38dd912f61bd405b401d9bc200741ff8bbd002e32940c280cf06f6376200ec01d002e32945de80cf23a2069c6ec818598660f2c5348dad120a11ca067c017194a201c83c828f0fd500761298d69002e3294165827d177a033c6ee820b003a36b40d181a7030a3762067c719002e32948c880cf1cfa37346ec85e70ac2069c10985ba84fb0f341298d690e32005c6528bbd04fa377410590a50512370213ecbbd002e329413e91911cfa37646e685e70ac24dd4147c417051312546d6427d84a635a41ff8401019e33e2129cdad04fa094c6998c3314d2378424c89f705ba08cc32e427d84a6104c6994253977a30cc1fc80170ebe32946f08dad0c8a42548be8dd91b82069c1b4831723a2095c16589fc8427422c1c441cf8226441410381ce83170b2c0c585be82ab00540aa41639eaa37f42648f568057211448a83ad002e00ac22b828901b500ae3b18645122a02b41d6801704fa0bdc06d871f123a058c1478253005624a42b882130b2d0a3e1d68915002e0bdc06d871f06b20a3c20c839c85ef0bdc48a80ad075a3cd41df80c907d90bde48a83ad05ed084e13e891504a61b5c3b180ad075a058c0158471125100ae0158212815b106467780ad122a0f12056c3ad002e036c040801f010602b40b894a50d7114a62088bd084fb0fc41ab916d04f9149e38b93208a3b29842d792648a371d9412d8605068113c634e88a289df4c743f544e38bc218d202dc64505ba016c9fc80528357104c1f881ab0ea64f342718a15015240bc22f44e387ea06ac24f412582320494270c7f3106a138a26fc4df09c113ae089820729a9138e1b386ef2731137e6c084df1afe138c6c186910e061c945fe887d0fe609c412f8495012635cc68594df1709138e8388bfc89c3005c63544dfa77a2ff2268c4df1e7626fc77d84d11d71137e26489bf1e6e3bbc75b84d19fb645a487644cb916a1494318437d8bbe1d742ff856923fe015c42581d30c6217e440a88b708e203cc10e80bf26ba08ec1be4247848e548a18dc17913ca0c6c1038d6286d30d1c0d38369062e13941ea82cb22cd0da608f81a706d246c48e340e787ea06cc32280e705ba126411986e50cba) (q (ReplayFast.packedGroup 6 0x147c33840cda582066a063c0c7182a41c46de40c79b7e031c66e8707182a005c64280cd1a3e03545d180d71f1a4b74392825710fa20144e08d4f07f2416c2ee8db7034e474416583090a161f3206bcc1504e20ada06acdbf00a23052066cc1504e2305402d8dbc818f36f40638dbf053e035468f80d70d8636ec3818d950e4a21f44248805182a288c1a380e30596131c5d180cd07a9038e38c8c15144619148b384e51b2a08cc2398499174636dc34081a70dfe155c2df40d781aa347c00b8c850e32365453084e5087e0b2c3228a23086a1e4424c8ba31b6e1a040d386ff23a2155c8af40d584c63052066c1a71b6d031e00b8c848173524c51b941b0ba102a62d18e128123135ca27407f8bfe02cc1958e7c80db1d7c79c406b8a2a149a034c47110ea16ba032d455051500ee01d8193002e04da028c27104bd00c612b82b68033121c4948632801f129c5728b83022631a2001c017277a09c42468003211a1bcc007872d092a04ec8ec805122523af2007c271000600c400c908d0de61cbc13891d9091a4ef4030944f001d00f61388003277a12340188061289e006484686f3092a476400b803d0e5e003e00780518f3200743498d8e801f01847ff829b007e003c6c7403da3b204ec894822d16323a8a018c2710006006424c908d0df612548ec949d091a4ef400b873b204a277447b803d0a1a144431989d1006204ec0388051225205ac759944f054604b2028c0170b2a014409d822d235a019418d82c880cb3a647508e9b1bd23a94266878680a304ec116912916323a9474c8ea11d3637a43498786806309c4001873b0a224764a4e89d1007a0cb447b90250032126484686f3092a121c00b80310e5e0c046b583b11bbe33ec6e1922d177d00c60bc91d9056e00fc1d9824b054a0e9200cc3f9067200f2007c01d001712a46e740038caa123413893bd093212542438019076a00f41fc806b000603c417c8091001600fc34094a3005209cc38c80bf0dfe0a4421281051369002e1388003003200f417c8495091a03c49de8061289e1a9c026801d07ea018400b8d8f001612a47df8f711faa3ebc18682bd1c4200c4446400b80ca36d2001c06b00321a9c0058003001e0af402840659a56512c6494051802e09c401e83f907920a1418283f500c21ce41da84870932014410e81950322187405f82d705a600a403281bb092252b4230875480cb0874032850302710196289862b078501461428271060a00f439c8495002e18d444b85030bfe0fd41fc8061081a01443a4874d14c200fc02681bf1ea5014600d81f700970c540cc400fa77a09c400c83050006405c005803d0e720afc00781e10f2e145a007d3bd04e20064182800b00d600f439c83b5001e012c02882d7239e0ef2028c7550646035a025c271060a17fc14280610c0e006e2fb820307a1003e0058285277a09c400c83050006405c15f806b007a0fd41fc83b5090e126424686f50dee003c00d9055043a412405f82d3064a00a43ab810b0bfe06ea00dc305202e0fd439c83b510ce02fc19287570bfe06ec1a7400f8e72219c2fb4003801609c400c803d00c20e041388305277a1234a2783b5090e125424c801700060af415483b32a3a01940349129021200a4076800f003639a472b8de71cba38f418794508037006c0258e0100a23b2a025c18d1dae383c0be804a80d338d40c28ea680cb08d4014800f00ca395c11b8e5c80cb006c11b8e011d963a9c028c17d0625006e7028a710625000e1b78e711ed63edc00182372556031c7c4878d06420aac3c18e1500ca2a8c2ba8694801701ac13893bd091a006401e8061289e125400b800b00360dbc7388f6b1f6e000c11b92ab018e3e243c682ab0f0638540328313154605e493d80cc80370e04138849500c212341fc8305277a513c1da84870932005c15e82a907665474116801b0a72154c0d480a900a2008c11a810902e101461fc83b3045a1254a8e82bd0d4e01841fa848709321a3c01482ed001e131c98981bb038a013453f87cb1505006e1388305076a005c09680eb2252042416b802902d202fa005c6a704e2125400c803d00c21234182806b277a513c1fc8739076a121c24c8017202e002c11a802900360af41e4817900a2144c3b480d480a34ef41388305202e123435383f907ea0ed4347855324f606a405484c305da131c0dd8111038a03e403483131bf2070c6fe401ba02e0afc00d80e30aa5006e80b81570a25002e9de827100320c1480b8495007a0184246944f0e72005c03681a90a261da400d813b02f2002c15e836e8017002c028818d0626380200dc271003200f424681a9014e02e49de8305202e1a9c24a806107f2513c1fa83b50d1e005c03f810f098e04440e2903d00363cc40f083c9033d043e1fa83f9002e00fc176804d0046071481e92431e620f24087407f84e2006418293bd007a1ce424681a90a261da405c83f507f207b440d406da77a09c400c8305202e1a9c24a803d00c212341fc806b07ea0ed424384990d1e01fc26382db05ae18540dd8029017e10a40368111038a49ec0c7411180c201340bf894d0e4621f441a857d17460e345cf8599174101b600b80f9027605e403682bf12ce01a41898e0f031a380203fc06107f200fc03f406b84e2006401e83f507f2018439c83b5092a1a9c00b80bd0156) (ReplayFast.packedGroup 6 0x13ec0148a610ace1d3c3578103017901fe021806120b6239c3af80ab1e16380c365833508be172c833405380860b7405a83950e2e123c0b580610ace014c2f1917d2a12024c119824900921b94132925b12c61d1c47d82dd25a642b41f5835f084605ba029c7170ace010c029824900fe176c44e862d128d01fea2c804280af01fc02b4043a60605ac0308043007e1d7c8be805080870e5400b816b00c20364040807d008625cc52f89e91342242c9ef834504160ffc3fa825711ed010e06c80810142236c35080430676028438b80610ace05640b280b111ae1cd43ec880f0cc602fa0acc7170ace16ac074c61301d102c638b806102ca058401480b1101e02fc25b85a68163108416a828a80870364021808102b202840f281610161056602180810142079438b848f0ace16b4237865d0ece4e940ac41e580c209ba0eec27109b101f638b80610ebe5004209860b0c2618449ef87d9066a203c1108156808701f406c80810142010c38b848f03ba009418c876683bb01f405080430163122401440a18e2e159c9e4408181b21c5c03085670102005424a83de810305ac04081dd00fa236c0588717002e2864021859b0fae0282040c717002e159c040925503ca1cd450c893683bb09c446e40578052015c3b5941681b307741ca833904a6055c78b822b01b2419a145c6e5065e0faa129c1dd0ebe1c5c2b381e526a907761ca816b091e1254106822d03e2152c33a8f4e81c3009c32982db01c105ae247849b00c209c447b81dd2532191c2b393a502d618f20eec35b03ba01f414b41dd86b20d5c0ee806104a5020e04183a881c31ad47e186b8807300e407080708513361c0b88c731a1e362c2758b8e841b0834255418f831e284c48a91330e7224d413888f6831f0a24352848d0c8a195c0c74289a8de1b5a0fac6fd10b901ae0558717042a01ac365880e81831c5c3af856f018a182c02a8fd71d9a4f343aa949303ea12c425988e9249605bc27e86ad01810a1638d84b884fb101c5e8427389ae45ca125cc6f1af2032c664423b83da38ba11bc2cb12fd08be32584b90ace4c4448885e311ae0554a32865d06c108a637e8103217e08a4a2941438ace16b40a185aa845351d40b742178206396a109d44f04b1083e3f580988407110411441f78ace5462058c07d11b63942055c0ab01621b2403541ef95aa07bc8388a8e83e3005c1e440318e0e00c20f7cacf15ae005c09c8a7526d212545684031a0f221fc9b980310e4905c60b881ef15de2b8c53c849526d22b920f7caed20e22a4a0f4c55d213102ce48a80b283bf123421c40ef8ca603ba0e1c5dd073d02a60fb80a883831b149c2413582f204d2093c127081906fe16284fe83531bcc10b419f898a2ac20a8c70d02a1066608f855b034e4dd422a91cc832b0ebc7f04193a216476a0c8cd7b26d22e320c7c25f1b5d05f612b83f282db12546b8416384e2000c12f413d8c8a2454a07859f01ce414a095c21b018d047616e935481d703ac64e93bd179503ae0758c7b023a12546508bcb12c24bf443e88350762191424c803525d504765e58c7b01e71d6c00140eb98f62f2c4b080e70761021e5338dfe80db1b0c38a806d010d039601583b0806b241401a40bd8e2e49aa05bd0bf08f902ce075805a813302642468d16813305b40638d0d260634c434b801718a2086c5b4407f8bb6159c01283190256058403f86f707ee198203fc02502161bfc2e181bb0b5202ec82b405793ae0d82003c9ab000d00ee5ef8bd1183606c459a400780ae001c09e8007002e17642ff877d0076246c3ae866f016e1bd42e7897b01e618c40e981950b2610843ab807f04764dc44b58e77057d001e411800680ff03942ff875d0bb239f43ab86f5063e173c2978098800f001c2ff875d0bb201fc2e985cf03ce1bd43aa915b07b623f203fc0070bfe1d7403f937701661d5c37a81eb12f6486c21f803f023a088c05e83b91b5d02f600b875d017a10848d3802509fa058c9dd411d8bfe01fc003875d0eae07ac08e80df0451047600385ff0eba01fc3ab80b30dea25ec9bb80170792486c21f803f21ba487ca5b8b1c80ff17fc3ae85d90a5e01fc0e98099923617fc273878f058225ea03fc7690a5e1d7403f86cb06561bd437b897b0132128c8d38025000613f204cc52f00fe17fc36586f706521da43ae85d9013213f4318891b1022009436b4099802e001c2ff85d927760ff49b0891b0bfe176424c811d04ce4f52003c5ff0eba1764318817d0bfe015c2ec8099043e0f0c3ae891b0dba1d5c11380bf0d9639f437a897b234e009427e801323520c7c9b892910f66089405c85471d7601c400341858d2226144c1840b18dd05f62ff80990bb202ec0be899b0a460f0a0bec75d017617fc04c85d9078614bc224875682e3005c09ccaa902e22adc09c817d07622aac55393c710fa20d44578a8b098e0baa0bec495155105c61d890711515058e00183fc82af1d7c9714139891a2aa2096c81911de117a005c00b1b1d003e00791ad09522ab2091c01718e50446024865a821f069c09140898b9a407a043c75f0d8607040448715010d03e6138805a81e3123412f40ed8ebe000a075c645281e09a413d905309f200a2071c49500a1035e10592b30e520ffc1078884810f190c77983851bee3e1c3e492391ef6168404340d58e06))))) (q (q (q (ReplayFast.packedGroup 6 0x123c2a581170e96123c24a854b0426045c38c81f11f4a1d7c3a48a9d0e760c44a2b844d05121e6451f40538cae4f6a008c3750276177c02281370cae51940088ebb00d100460228375026e195c09d94b9092a51942ef80110e32014c0f89297181901a638c81f080cf42ec1d8405b8de617843ae86350e92140c35940418eba178450186f30a8a140c31a87490d661d7438b870f0c6a181c38c88f3002e04ec9898b1d06ee00fa018c069008221f403f804110fa01a480e8031012603e4489403180d200c44bb804110fa1c1c392868f01261a441eb93bd114500c6020887d0ffa024c034803100b61c1c8ea872504fe1a3c342869107ad016e020887d00d21ca400b893f00f201dc8bf8257056e01a2020c01700b60104487405b80b6010403d87bd0062005c4f5806701d5016e00b805b008201ec4028093006201a4039807700f2251477e83d5127e0d0c38c864507e6126c37f826909b5016e0558041808201ec4028f7d0af60362020c08f00b601a412f87f304ae4dcc489804100d20a7c32c80751d11023e24a807a80b7024c3f9807b00b6095c1b28343092a0206059935280f720140498073016201ec502808101ce26b2040cf7d011d01ee03d80771092471c0588805012601cc32280170102126405a4081802e024c4a88a071efa020205ac0e7006a02d2058c927015601dc3de80750179024e049887d100a005c058809310fa1ef4018893307ea03848978a591dba240206ec2d908e9024e03487990e5100c603480930e4e01a401887070e060f5c06e80e5002e38fc1d840e5802e24fa06ec0690e060f5c382870700620374072898b12ee104c78586c31331039606e80690e060f5c01888ad006226f403487031c7e0f5a06ec07700f245fc12b80690e06037205bc3f10ebe4c2205ac849100a01dc03d80b501ca3df405b40e5909220144d68f7d016903764ea83d6816f471c4d940b580ee01ec05a409390fa00c404980b7002e416c070811d100a01dc03c80dd127e269c4a240e19092038452585dd1421038603b807b238e16fc2b08a2b003e28f206ec8051efa1fcc3de806900ee01d44bb88e326e6479412b83f3135903664d48495135902de499807700d221f43de8075122602dc00b83f3121e249c05ed1e511a502de43e88490fe601dc03d8257016e24b48e38927123e1d7c2f191d726e6243a05bc91f0c8a10d49fc832524721d7c04f40b592aa471c4ae4093812600c2058c3b11efa26f2049c01701ca21f44028f7d012600ac4de409380e622aa018c919016221f44028031002e024c13189e0816301a4018807f853e1ca2018c07f12320d8c4be8069007e01cc01888070126039c4e540ab802e243a050c5e9202a158438484a9276901a698180688127252c7be89a4811f005c4aa4081816626a2034c93900d201cc53584c7142d01a649c8a6b121201a44f3807700ea294404981cb1dba29740fe81cd021a0204518875d011d020603b807300f6471c427880b0102285c07389c2812701dc03d87bb210e471c2df89391462158400f8a40811f177c6588e5f01ba149431a8843099d01fe00b894a80d34bd4535893900d21d941fc8891146201fc404808f13860e2c47e890900ee01ec03a8a51238e213c3e191e512e21914168408f87f201a43b2807700ea01e41e58f7d07a60f544b883ff069a267c16383a723324e5c46a845b05fa0bbc720407f80d21d9403b807b109a471c47e8a5080d301dc03d807500fe4bd452880691462471c42787c3002e25c48f2890881033df4040406980fe4bd404788cd14a201dc03d80750ac625c448480690396211c3dd8561210e442452085bd1efa1c5c2f393cd138501a6034807f25ea29443af807700f601e40fe80930b7e40542de85571482179c38b806b28021d540f9858f1e39024e97a808f119a158c4b8884f10163df47ca89c2811f01a497a808f040e2422047c07f00d24bd4528801712e2024c518807b011e494c5204093823227ea047c01700d201fc97a8a5112e201d40358909039e13ac4cf81b5138501fe97a890900fe020600b897080ff24e4040807f1461020603b807523ca1eec8848f7d1386285c0d98a6a80ff125450b4069a5ea2972008c0112825019e76e88d880af083c075405386fa06a2021c08d00732a8c0b8401f808600e4488807f02d6123c029808100c2007c4bc864b0d86093c0148217020e22740338017236603f402b8717045e16ba033cef305ae1b0c8d980610d0617d412082a10ee22774407405780ce00a201cc0610086007c4bc816b00a6020438b856710a200e402b80690fad00e6029804302d6123c047401f82d6014c0218717002e01842b3803910a201a432293db06c2007c021848f27b6278c08180e90481023e38b80170286191411493da80d309241d5405780fe05ac02180530e2e123c030856723b645bc1ef891500ad00e6196807f00d605ac021805301024c0c1ca8717091e01843618ef322ae24448d9864b049e0b2c17782f30052085c08394650072019e4b1806900cd00e60f8822d007237ac49081ef14ee0864539407f808605ac0298017002a004c1b085670c8a4d32035c04300c2416c473806b067a01fc047826e80ff05ac0218053010201843af930922fa01fc4ac4081802e02da03fc07f0086018482d88e70ebe45f498480e10156) (ReplayFast.packedGroup 6 0x4fc06640538cb200e6002801100720adc3cc865700de177482d805327f101be01c82b70cae1e64429800500221d7c0b1807700a60e8435a84f9240203240374039800a004400b8195007219148ec825701b2014c9fc807880df0f04494806f1339014e036864523b2001c03b83a109e6014a03bc75f07e2104c03b813280a74764322930b05ca0e842a8852b212e480201cc75f02c6001401c825f10621234a278fff186230042548c2080930d441d84039802e065412b83b126a22f72002c00504e200e4008875f002e014c02480c50e2e3f5c76680550c160304a8d949311d219dc1b89200809300440248017027600e4759800504ae005c1d682b51d7a1e6403680b880a7012400880530e7200e400b813b000a1d7c0de8413231606d475a8eb3055a0acc14e827704ce4f9415a812d01563aa43148ebd04123a3c0cf87990dae03d41c389828093004400b9129002e004400282570072012409480b3235a1c0c34880db034a05ba06dcaa9167e045463a40538022005c82d8a6f002e416c01c800504ae1d7c0298799053e01b494f8c89017325343458bc280a7005c82d8039000a095c85d8bc28073005c008800504ae1d7c2ee905b212a04e494f812f0f3229bc85d8bc529fe2f1a002c011002e0adc12f85dd20b604ec0028a6f1d79001612f8011000e04e424c875f212a177482d80050dea02e48a78039256e10f43aa85c700a621b205cc0170276036a01cc01104be17743af9095002e04ec94f8905091a126409c80050dea1bf42bb803920b602e401784431d66012600b8a6e8073001c3af844b089e10ec3f4836d0eaa04d48b9945d0071001632a825f0022123409c8499002e04ec2ee875f212a070c9b280490e2a1c6405c80050896113c3f4808d1d66003c7ea40058022097c3af90950bba123432a813903864d9402480050e3202e400b813b20b600bc22680c394de3aca05bc2e505d2008c228402f802e04ec22c82bd055200ba002c7190e2a17743af929f08361074221874d0e9617442e781b70a06008c14c80048093097c2ee94b5002212643af929f120a425400b813b20b61bfc3408049087a07648e08509038a2c7c5908a6f21f9012612f8011000e123409c85dd296a12643af929f120a1a0405c905b07c609440e19365212a005c3aa860f234a47042848503009202dc22787e9008502de09d8459047629bca5b8e35062637b2024c0170276114c2268a6f0be500be53794f680230fcc2ed875f253e012405b85db117615a400387210ebe005c8ff84950912195c004873b11d604dc01783110022030c27b87490e9a1cc421f845907760bd205bc0b702b9065e158845882bb176c82d8495181a0cc41f988bb04ce0d5207dc15d03f603ec0cb41cd9a1e2e3c639944b1af9072e09d8eb280ef032403b41c7823e07a204ec3c50139055e3228156836703cc4e9801718ba354c69e8bed0c8a12641318b75006a33f46a68347034e06cc6aa807f10fa21ec3f9880501fa0d948e8840f04ae0b2c03089fc83670b3c079cd3d17da05540798d5482ab32e40d98d510e163a5469c869313a600fc392887d100a2fb400b8c5d068a19140aa8f8d04ae058c07c8d3d16ea1cdc67e803513fa08dc6a641b3a77a2fb20c5c8a306be27220bdc0170c2e4bcc56d80c716ea31740bc94fb040e04ec1db4159818e304460b8bfb13e2304a04bc159012e0d5c38e869d052a10cc23c92d682bf11d4134817a82af0fd416e82cd281e039c26e84c0812f077c0af815700fe21f441a87f304be095c88d809682df344410d8b6282cb446c5f0415f82b2190c244869d295105669de82312a65055e00b81df277a2f0a0aac27b0287126412f40738ebe1c5c1f894010d7e104c0de87d90c2606e49c98072827306f4514403180624242006c03100190476018876c81b70eb400b80db114e3aca08bc8350afa2caa00dc605003503f68849087034e062c8e840b188ea11fc2c540ab9e2e055a032cc1326d22cba028c065015602c402880b5170e4da424a8d7481d34dcc20440e58eba058a070c20b22ed03663af8162815702ac6c3806508d202ac6ed406580ca02ac615406580ca02c45ff80d90f321a44613848d0e2a1b0c28e40d981e2095c06c892f1f1a1c945ed887d0e320d5c20f87f329620dac0708a992292057c9b340e18232123c60940d98e0e1c143818bdb183a309c1ab841f114a0dfc14a84b51dee4b4c78c406581562ffc03280f1185502f678b84130ebe123c94f848d0bca189c113826d0ead019661482670c8a0e8424680648163005c0588c6c816b09c407840b1891a31e2055c6a501561d6c387801718da35d405886a7252a1cbc6628ae7024a361443c80cb09bd02c638792891a7502ae35284951add02a608c84e080673edc7a88eb31ce20c3c01981c710ed024e3a486b2811f047c0a790b7196643cc41e407ba6a22f5a03bc0770ead01e65eb8f8d178501de53085c10e7501d600b86f50aee15a43aa91df0152066a039c1bb0372004c1454069963a2a2400b813900d207bc1a38afd092a261c584406995fa233c0738a9e80a70eec2af4045888208b2008c3750276123c15985890cae055415a84950022011409b80fb231a419408694650e02014c2a58271055a0a74034807304b219fc82686b3181901ce247825717821a2c0b64069892a)) (q (ReplayFast.packedGroup 6 0x71c6ea40058ebe058c00240138dfe4f542b98028801f1d7c81285e10c9a18048c8843d072500160098005092a1e64029400580562454009800f000a1d7c01083f1082617c49e68753024e3e941af803300320f0493a81f48067004c0ff8413001e00143af87ff026500863228013002e003c01083f3062a1d7c00281f3122a10ac01987530ea21acc21f841d0a5a141c2848f870e6211242218921111500ce00b806d00420adc1f9802f000a1c9443e883500662f1401cc881179100ce01082b7002e004c0368645091a0fcc017872510fa20d40a1865b001e00143af803300722cbc4408b2a80731c9443e87f3213203dc36486450026005c007831500da1dbc531875f000a07cc6098a6f17f62f8c1e080c9034e24840e893e9050100ce5e98bd9164206645ed402f8e0e1c0c9fd898d04362d62010c26700261dbc48a80211282004c32283a109da01b448a800f00822534017838f001e191400b831500720e82017c005002601040078645091a01b44a68017062a1d7c19383a10856141c284802f0892111c22180331f11010600980210ede24542b989288043004c3b7806d0c8a003c00b86ff06c2091c2468a630cc2004c0078645002e1bfc1b0946522de0e84036894d004200e6002800f04ea10fc3a78013091a01b43af85030a0e142401786070fbe09b2017c1f30ffe07140bf8117005e21f497689848043003c0098645002e1bfc1b0946522de091c1d084ed122a1d7c3aa821512d2141c22180c28027003c002875f002e097c0098021181a19141d08201058616bc12486ff12b21dc4123824104e900860108cef012e1064007875f00aa02bc04e4021981a001412f80130236003c00b86450742256401582c28027097c009800f0ebe104c3a993cd21d20fc400281271f4a41a41af929f0dd61792009c00f0ebe104c3a98075279a43a41f880050c0e1f6409380bf0d7e089c099400f8072097c00780470042004c38c804902ee1d7c00280130072097c37983a10086003c900804104ce1d2c04d40438bbe132a010c00f0072097c00986f300b20084012804709121b5c60683a124020ad4158804280b3003c01c825f00261c6438a8717000a005c023805912b204840dd81750f32223c12f825700ce0434a56892880b300e412f80050ebe48e4a4b8245153a106c03740478ebe0fc420993e480871d7c22c84970e9a18d2007c013044a1c5c38c821f02ea089c01c825f0e2a1bcc37b80050ebe005c13b804700e2010c01294b9037212247d2801704be095c32c813124020e843cc8067138e003c7ff40438072097c13b82670026089438b8719043e05d412b80050ebe005c02c94c707e210f4021810d037e48243cc806680b3011c01c825f04ee1272023c03904be09dc1338013044a1c5c38c821f02ea089c37b80050ebe005c24784830276010c1f8841302ce02f4817944305cd010e44781bb295a00a201cc0130e321c5c002875f002e40941f8914f0072087c1138225089e11340dd8175092a121c24c848d049a04ec03894ad0052010c133828d057d010e113821f0bc21a54023879f23d9010615a81968073004c2f087190ebe40948a78039090e010c24a83f10e2e001400b80411252016409d863511e61034a5640418026010c38c875f204a453c01c85e10a360abc2258487092a24a41bb860706e603ec02040438ebe004c2f080430c0e18d2021c0130de6196c38c875f204a453c01c8095092a1c5c00b804304b60ddc02c8459027605d4154805b225253da021c75f112d00e62f0875f083610743a689cc80271c5c3808005002e012401c8013083610743a581bb14c210fc91c82e5056e097c1f9802323be141c2848449038a00ba009c03900920014021804900261c5c38a848d00721dbc00b89150e321c0437b86f5000a125404f80a7044206ec0ba8078813f1c5c3798049091a1254009871500721dbc00b89150e021bdc37a80050ebe01dc81f87570d960324273915300f304ec0858929056e01e203bc0bb0731004e01c80490de601dc00980950cb60acc1578458812b0af415d845880ef0014021c25f0236515a009c0170072012438c87150e2e1c04002875f091a13d4009845d07c2116419f833702a6154c0518509092a010c0d0899d23bd010e1a980430d1e1a4412c8c1f049605c2021c02f12424b4c021402f82fe045c83b4013891a027c3af801304b6154a009c717078212543af86f30746117c1a9809f0e321c04002802f02e6524c0098095038a05fc393811710f900be38b80490e2a13d41e0875f0de60e8c22f8353002e00bc03b865a813f1d7c37980490746117c1e08039122a1c6438b86f70dea001405381bb02ea12541a9810b005e006201cc049122a1bdc7d2871704aa29843648039000a4b4c0b387150e02005c09983c11e2e02f47178521298a13d403b82b707e601e6391887d106a0bac0ac4077856a09640b88185138d00e69808ec10072264a024c799002e303424a804880eb1d5429a875280df06a43ab4055815a127a01cc3c100723c5c980403987821cc4760401182ca2f0a002c75f002e001406281bd1fae015430588e90272097c95382470059001600280390d1e1d7c0b1801100a7005c02440058ebe001400880170c8a014c12f81430bba416c9fc8435013e00ac19280c9153a02dc01183c100ea) (q (ReplayFast.packedGroup 6 0xb8c0a0809b84ee050a04bc093277a13c204acef30d86455c201848d0d36091428e84930c3e09c40c54093802e0ec40068053012e063c0c8800d000a014c03f888510be1e64049812b26d24d040d94093974e4abc9de85308123075c393408184be095c00b807b80f62f0a03ccbe317b22f1438392df006f26448ea8037031101c600281b3001a031c00b807f110a217c441882f10fa1fcc14f8be3178a446c3f58257021a03c45fd853f0c46134c49881fd00ba2a5c1d981a080db14fc31181fd03420174269405984be00e612b8010801b00e4006875d000a039400b8059204a0ff49ac85e700da025c03f887b107e0a7c038807917822f349828bc680f3086c5988b2d260a2c9a038c00d0eba0014072801700b240941fe93590bce01b404b807f10f620fc0038c13182e304401c93a1216a2fea036c017000a039402c800d095a256a006c05900a61d74812800501ca005c1fe8071001a01b2038cef307b20752036c0e5000e005c028869700da2f2410d8b2e80df32ec1c88c5e80db001c0728c12801b00e400b80e5001a2fec2ad80670d2226144c181b118dd019e017872510fa1fcc16f4039891a0162006c00501ca005c3ae8059204a0ff40298645122a002c34b802f0e4a21f441a80390286121c32e86ff0aae2204392887d0fe6005c0728bc517b2010484c8345006e2cac60b892310e63f44320863f07ba003201cc0170d2e039412b804104ae1a5c00b802f0e4a21f441a87f301ca001c01c937300cd016602c80e50471016612f825701ca01b403f887d0fe60dac02c811f1809016600b80e504be095c036807f10fa1fcc1b286ed06d6002c3ae8059083e1d4c35e8357095a0a7c04b8a6f1662035413f914880db039402dc05b04bd0166072825f00b20a7c02d405984be095c00b806d10fa01fc02c406d84be095c3f98010806306cc207857c8043245488d836b06ca4d1c1a180e70101002e005806d01ca00c400b8021178501b600b870f006231fc010c03100160084387875d002e000c5e840218e0242e441a8717001600840188007002e22043bc8c8c80771fcc41a888101d100c638b87190016001c010803100761c0403390fd0e4e047c43e817f264d019e957811f164100ee00580490075016e12b807a80b33e345eb403b80621c6412f825704e201ea018c0310e1e002c00380590e2e4e6c01086f7007602045ce811f0b0620f43fc94df1a3500ee38c800b000e1c5c387939b002e00ea02cc48d00161c3c38b8007273600843ae871900b201a408c80030b0220f43fc943317bd016600585e1006224543ae80590e921b24365805b00ce18da02dc00b0bc200c402c86cb122a0a0a02cc00b0062001c530852500161d7400187170e1e308c0188a6109ca1bcc35a800b0eba000c3878715003a0084003805b064601643ab405b8062298427689150016016c033c21d120d016e0188a6109ca002c3ae80030bc21c3c0038715003a008431b80598bce01649828c0280b32104424919d185500c638c803100a7001401f40498eba000a018c00b00921d7438780031869008638780310042306a018c021180a002c00287010e2a015400b80210e32055400387170082095c0788bd9178a2fec60b872510f620fc3fd888310ae20bc43e87f3068a01946088b2b274212a40a89105202242d433685190a821b4c018867280871a5c4c04041978a3e345ec402180161d740b1870f00161d740018d988017002c38c802100821c04393887d0fe6010c12f825726e6333a021c7190016001401f80210e02055406387150e2e010c02980558d221a5c2468d7880a71c9c442885f00a641bc311820b173e17a45d04053922a1b7c3ba91ef16562d4c073840116c90106005800500421c0438c80c7007e1c5c00b8c8118ea010c64185e910022832010c00b0042010400b87170ef231da020c02100161c04393887d106a15f412f8257265221f2010c0170e02002c002872710fa20d438c803f00861c5c440906d191a4da45d5400b8e1e1c5438b80210082010c029801d1bbe373c2468d8f001614fc34980d080a7008402080430e1e370a020c70f0e32010466b4047823e50f2020c70f1b32011c024855900820d143878715003a1c6438b87010de61bc4607908d08d202442a5867527fa3fec70386691f3501263878dae808f1c5c3878d9c80431c3c38b80211b3a0084387871919ae00843878d9900421c3c6d2870f009217a438b8715003a1c04023805300160522029c70f0de61aa48468c34808f1c3c02080490bd20d14010871727361c5400e87190e02011c35493a70906381c3788149035219a432f8fa2808f1c3c38a801d0e2e13d40238d7080931c3c6d480218e1e00842468d8f0e1e1c5c38a801d1bbe373c29f8dc308ce376a023c4a90de617a405084e501263ff2010c70f0e2e1c5401080c71b6a36e42f4848d1afa022c27a853f1ffa09ac7fd40218e1e1c5c0208719004233ac6e481c7175d0086010870f0e2a00742468047185617a42428c02808f1c3c61780218e1e1c640208047004233d2023c70f0e2a007402380510d260292023c70f0e2a007400b85e9090a123407c81cc80871bcc37a930f0e92295a020c0170e1e322c38b8c9301d61c5400e86f30082423434786a9014a31ca020c70f002e2f42019ccfb1b9e10b487a40219776) (ReplayFast.packedGroup 6 0x5c0188c9b000a005c0718bc8800b00c400b8005001a326a002c00d02f200dc00b8eab027600c40028d611b7208149c780a9289650c41a2834b0f5a20f40c187c30392076c0d687b90f4a056c2c68ea3102600ba01bc031006e2ed41f98271165d00de0188bb5002e2d0c01b92af174100c601087610e1e4812017c0a90f5a044c0c3805f0306013c26288df10d64df40a3814b107a0d243e184af035a1ee408e8465094212ec75b4021807600840028017005e317c5bb8cff068e00f46b08031130e05ea018c005006100f6002800d006312546a0402f8076005c0178b43041601446909303193500be010803b005e2d9c1a3805100622ed4006869702fa498a018c021007600bc387875b25e62a040928ba1092a2e52017c20b00a214fc69080310c46216c3f9875b0d4e4bcc94a80e904ae4764017910519e100c66978da5006214fc10587eb12be1fda01dc02100762c4461292f304e2004c6ea403b800a357400b80eb1762026401d8ced0226015c3fc8c25110e01fc6cf8dd50eb600f201dc401078e2c44028804325e63752017d513162500869818021000a00ec01f8dda8043010401d8005002e012c62f8d6119764da4079802f0041012e028804b19da43ec679404b80a2012c00b8c9b01d61c1c34b8725041614fc71d404b80a2010c07c8c2a8087003434b8020808300ec0028041176a00fc07c8b2e80832ecc8388b2e807700ec20f82cf1bb60f9c615403b800a00ec13180430082357a021c03b04c6374a020c05100fe221442f853f0c46082c5d9403b80a201fc442885f000a2fc46129341165d00de08981191741001600292f5006e30aa01cc00b0be100de97a800501da3692018c11f092a36e2017c697091e0042016c3f506ae1c649dc80dd0dfd009e6cc8c7f173a512c68d40258bbe02c2008d303002100860be8f8c8033038c00640118022006412f827117f100660088015892a0032009c3f3001900460918b8f1b1e191400883cb1402300c0098d71093200d2009cd8f0022361c087816d1af900466878c031402363c0738d70801b0044029807f110a217c00680050026031c0d98ba70416306405a933f1af5004e009800d00222ee40088053002e01fc441801307624e5454383b3110a217c4178799255e043459980b500da2e32009c011002e4da41d840118016005c3228915002601fc43e8835002a0064008842f1c4900463f9825f04ae09c400840198016191400983570dfe155c00a854d00fd0056322809b00262454005801504ae097c32d842f090e1bfc00c841f01de00a40828463055226d200cc01504ae097c322848700262454217865b0136002c0388163021200d439b802913fa277416b8077017e109c0b482a908c5005600281b3001a031c009807f110e2074442885f002e005400c80e116810066063807f110a217c43e87f3053e446c1b28b650dd2084200ac01300fe21f43f989150c8a002c00b841f06ae098c5e2836b180a29bc1d9914908c600641508f6a8027001400b8013001a024c00a80c702aa4fec393887d10f6221444387f3100a1fec42f8025056e008403c82b70c8a03c412f881d122a131c0b1873713fa0b2c013802d16a6336c99a8caa805b3b445b293411a11008615b804102c61cdc0108027968230f462689c101fd00867c68020804b095c13880410fe600940214015802e191404980150d1e0adc84682570d222f349a8872b16b1005600580170026286404d872910fa1fcc41a857d1102155c012849d002a008c228802700ca2f22013c2670c8a058c39b8278804b03c42468469007100560058645000a1ca443e88350afa155c37f89150136005c0098a190052041c373858520da220443d87fb0fe612744d882eb00de0054012825704e200ec5e440258c8a009400586ff122a026c00b8013143200a4083849d1362014404989e3001a0014013890d24f6225453e8ce5006e349a013c645004a002c37f89150136005c0098a190052040c025402585660af432d40158016191437f89150136005c0098a190052041c24e89b100a2040c3948887103a220c4178315033a0174269819b03fa4592009c02505c610fc3648017000a2454005835d02ae459c9e48557046a009c0118015001a19140498031005a099c9d386d7056e49d40098525257e00bc15582a90e4a21f40338835010e09742be818d018e05548f78b2a80630094171800b0c8a4fc49fc826704bd009600b864500162454049805b22ce00948ec811108e2095c09e87670cba253437f84050aae2564393887d106a0152012c05b122a1914005803101361d9c01286c680631a3c006800501262534392887d106a016c8b3843f0c8a002c07c809b0cb21b5412f835f035e4fe437f80890062155c1f7857d0e8a031c06b8b2a80cf019c5fd405b8016003404982dd05c2016c048807b0d1e0254322809b122a196412f84870cba10140ac4095929a1a3c391887d106a1a3c3228659263615f4440825f0aae30741f289b080f719148ec8257002e024c16e809b00b6253448a800b0e4e21f441a807b090e197437f855700ab15f402a80408123024c02d894d05ba1914005848d0f5e0d7c37f85570121016e48a86450016026c3b382dd012a121c02d409585ba005c2438bc28127002c32180930d86455c7798a61012a499423b904d012e)))) (q (q (ReplayFast.packedGroup 6 0x12242c480770126033c81e81e7014e3cc40f0808c812702c42a5807f034e3cea03bc7190d021bfa02ec25722fe069c03f4055815e1ce4138830906060cec8df403b8d524232000d2f500aa0eb4000838b00a5000601b92f50bce01a400b8601000200ec049870d029a4e440d381ff00ed00062f08765253e02b404e800100ba025a04ec03300bb15840f14001815a42643fb87c126ea069c00080a080b301ec02f88c50085015602a92f50eca02742f0805d21f211640fe82270c5607fc05180b70172027c02c40b9815a01eca6a805e80e703141b3405d813a015497a8069002e02b41ff81f9071600dc3008ec10832106c3a78175223a1a5403980c500ba0d9a039c093137201ca02ec7f10ff6442402e9081012e0dec019405d805a0dec02e40b7802e004a04ed2f5015e1d9490a862720b1015697a8339015e4bd402a821f0bc20cfc3b2873b0896005c0348495091a04ec4d7818080ab4bd4052833900aa1cc40e0805880ab015419c92f5015d015697a801700d217840ff84472322015401d8033009e21ac24a801a80ab1784223919103fe005c97a8037015a015404980970fd61fc400c80fd092a028202ac01706724bd403480b703fe178405c8055013a0174065849500b502e601b8561088e02b43b287eb26ea1fc42f38757068203f48d740ada5ea02b400b80ab113e02e2056c0ad10ca0302056c6050c0e036c08680ad018239142ef9537212502b606d810d1e6a106405695350949036e06d92f5021a1d941e080690bbe18ec31a87970f8d036e22684d481834bd400b85df252e0302046c069045a07c404640cd813e008433c80cd007a008c661404b8e3e012a002c06101860012008c4c900210366266801081af14fc00840d589520042068c5b30bc9033e2d981ba800b174400240cd8baa001204fc4f30009021e2bb800480f3176c00240718bb20012030c56f0009001e3008006806b11bc1394031922a039a009c087092a0ec404380b7013e039c3228499006a0014038803100c24eec01d80cd00f203ac10580b7076211a4008853f002500c604f83b10c8a021c05b80e7093200d400280cf009200c2067c3b10c8a021c05b809f01ce126401a80051092216c067804901d5033e04980cd00f200ec1059426819b021c07680b6819301ec1058066818b0d1c1a2805c8187182c002400d801a3cb2018c00d006100be006802e804f0034013408f801a023a060c00d04f901a60068068817b003410640b9801a14a200ec00d003902de0068bd08117003404540b5801a1042059c00d07f502c60068674815f003460740ab801a3c82026c00d00990296006915081430034a20409f801a25ca04dc00d1b69025e0068d2a812b00346e54093801a324a048c00d1a0902260068d98810f003463f4085801a3672040c00d1b5101fe0068b9c80fb00345dd407b801a2cd203cc00d18cd01de0068c5680e700346234071801a322a037c00d19c501b60068c1a80d700346174067801a2fda032c00d1275018e0068d1a80bf00345f4405d801a32ca02dc00d1a49015600689c480a700345ef4051801a2dfa027c00d16dd010e0068c22807700345a54033801a2eba016c00d16b9006e0068ba88033003400b83b1003635ac00c8d350086370c0168073036a00ca016c00d003635ac00c8d3508261d7c021800b00ea00b49de81aa805b003400d8d6b003234d40218dc307e2005c1d88a6d00fa21640194019801a006c6b58019005a01ac61a402d801a006438b801b1ad61d7c00b83b1177e370c01d800d00b2006c6b586ab1b5d00660068019001a00b400b83b10066370a016c00d005a01a400d8d6b14da21641fc8c34805b003400b83b1068e0f2c0168ddf003635ac5df811309d60d9c00287f70f82217c9d781a3009e4a442f390c8809f00340168ddf003635ac3af8bbf002e0ec467d88631b9e1c5c7eb860b24c2492c29782c309f900b600680508037003400b83b1009e014c20f835700b24b2c0d18bbf00aa377c105801b1b8610b425787bf20f220dc7fc401b801a013c029841f06ae016496581a3177e01546ef820b02d6373c00d84150009006e0068059009e014c20f835709460b5438c801b093e1cd4536802d0c8e0b6423a80ce80a70034027805b1bbe1d74029405b801a30d4006801707622efc021842d19f6370c07b87f70f824924042922d065a07740194059801a30d202ac00d0eba013c029cdaf001a54bc61a404f801a013c6ef80518eba30d40018dae809f003469a801707622efc10580431b8610b400594df271242940a787f3000a068c6e788171d02182c30484308087003400cc4951b5d00560068dae8027391c440400d802a00640098357001a097c1338277222a1c6426d86570dfd004e009800c80330034009800d092a01fc43e87f30032010a025c3570dfd010e00b805880830b8c324403faa0e001201ec5cf000900ee0cc8004803744c41ab815f2445001e0038607003500de0038004806303ac5a58c5700c6324a017c2870131004e0098271092a0202010c5dd000b00840028031206e00bc615403180421d74018802f00063692002c02f000a01a454c9071162500be0068495005e097c134800500422bd45048024805f1254604400580a200c40178005092a3692017c037005e044c00280210c2e1a1c0be868a805f) (ReplayFast.packedGroup 5 0x4034800b004a002400b8027012e0e0c9dd40278012178401b875d002e06640198383225d009602d81b324b2006a00ac00900d2009408c800b002a009c9e685650bce0084a068833107a421c3fc90a90346289c7d24027802e04ec11680bd1d45005601280690152216c00a8069004a04648604025800201a400480c7013601b400d80190062016c2758023818600fa000c0010046031c004858d00d2002c00b80ab027602cc00d8eb31d46218c1168045089a01bc3af92910e7607b4020802080470004034886b259e20d442d801500120064018806b00f612340384015801200bc04c86230023123406b400783fe0022000c0110b1a00dc05080090bc21d74034800b002e18d444b85e70c0e152400380ab0276072c751800103e2005401193bb009a08149ba8090802b1d7420f9115002a0d5c9cf823f02022522011c0370b1a0162000c0090bc21d7400086348023163401180090bc21d740058017015604ec0e58025206a3ae40088ded01be00044a140118022036475b80351d7900963ae8e7d03a607ac1014023891a002200ac75d0e2a20ac36680bf08421d4a004c015015e002407c80628013008c01b8081002a1914057803b277a035c2a5801d13c600940448009010a03547fd40258af6005c1e580268047005400b801300fe01540318079002e004c02a8063068e01fc0578015014a0024042856101fa012c3f8875d091e177c1b3810d022601a401288670046093c13682230bbe002465880d306f2209202ac0af01f20052025c009010a01fc0d3848f010202c49f5404180ea2952002c019001202dc05a8065000a02bc322804b0aae01541b5825723b2010423d4055801249bc036400580a6022c05b807700aa002403d806d016a01ac033820b028a068c0f48004811702dc03b805300ce1cd402a8009001601ec03680b500d64264105922d0fee1fcc42f881708620ffc11e405580aa019446340558bc2015203bc077016e0024045806d03d2014a045c0c3280101de05b80090169007e18485090d71002624a8009003e02ba004c009131e123c38880770ace022c0fb9161091202ec8a094b281171a9c0c94009931e1254247871100ee1ccc34c8643050a064c24d865b04c2504c0044077859e12540b580ae80e3035c4d1405d809e047c02d4055802e02bc00a801300aa0b2c16e806300ba01dc038807f00f3043c0444077802e0054322800b062a004c057873501a201fc03b83ff0ea61d5436180c308d2002c2a580b11d72047c04582431ff501de277811f0111017600b80af002a015416e806305b60b2c3228013014a1ce403c94c708ea126c02e848f23b2)) (q (ReplayFast.packedGroup 4 0x4f140528019000a005c0098347001e191424c86b905960f3c8e883ff034e006c019855b148a179c00587550ebe121c0288481203200b2001c0110032005c00980070c8a139435c82cb000620248e881a70b6e427c00d400380220014003883b10be186c31185b500061cd42be801b20b6082c0d9401580b6017447840118022001a006c00d0009003e007800d8e6e000a002c0b7015e0064002802b00da00041e0807b002a00e40478042800b01b40038019000a1b7c00b801300ce02bc03d80152232010a002c0b700ce01b4003800d00be001406480b50086440c21b400d80ce001c06480b50a09001e00c800d015e01ac03d806d016e02d40038015008615642bf883d0ff2537c07b805f00a6107c0ea401580f61914002805f021e01840664007801a01ac05b8015000a001a00ac01d003202bc05b80b506c601b432280430016000401b8315091a13d406a81e91d620ecc029400d801a02da007c64504d20b6c00f400d8012012400c80090062001c1b180c7012a0034792800e800f002400c8023000e031c03e810f0131003e0068056800f00242f080a5118d00060048015004a0e2c003800119de223c0074001802a009400380370eba00040058097013606640194025802a1d740008009004a54bc0028042804b005c0558015006e) (q (ReplayFast.packedGroup 3 0x424a8008800300240028019014a1264007800d0002008404f873b14c2121c01480870e8600f2000c019000a005c0098031000e0044000805d009e005441e88350ff2216c30d82fb0bce024494880728003004400680a50032005c00980070c2e000c9e28001100e202442f862300160c5c105809b01660a4c0d9400b906e220400d4001800e004400193c50032001400780170026191424c801d0106000400d809b06f6069ca3783ff27ce01bc2f384010016393c0d940018032001424c8007001e0074041801100064f1400b80130ab629142f3800101fa011a000c0330ae6002c00081610b55007600380110006) (ReplayFast.packedGroup 0 0x2606)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35021 : (runProg 6 (evenMask 217) (s35021,get4 s35021 0) p35021).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1.H2 := by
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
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
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1882 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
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
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3943 := (m.poolC true [44] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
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
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h44 h46 h54 h56 h64 h78 h84 h98 h108 h114 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u34 := (R u98 Z1712 98)
  have u50 := (R u114 Z2560 114)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u63 := (R u127 Z3211 127)
  have u53 := (R u62 (R u56 (R u54 Z2774 54) 56) 62)
  have u38 := (R u62 (R u56 (R u54 Z2786 54) 56) 62)
  have u22 := (R u62 (R u56 (R u54 Z2787 54) 56) 62)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s35021 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3579,(R (R Z7829 u44 44) u108 108),(R u1 Z5 1)⟩,⟨Z762,Z4508,Z762,Z762⟩,⟨Z1554,(R (R Z5254 u22 22) u53 53),Z1554,Z1554⟩,⟨(R u127 Z2433 127),(R (R Z6802 u44 44) u108 108),(R u127 Z2433 127),(R u127 Z2433 127)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3861,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z928,(R Z4743 u78 78),Z928,Z928⟩,⟨(R u98 Z1740 98),Z5373,(R u98 Z1740 98),(R u98 Z1740 98)⟩,⟨Z2659,Z7020,Z2659,Z2659⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4107 u53 53) u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1119,Z4860,Z1119,Z1119⟩,⟨Z1923,Z5514,Z1923,Z1923⟩,⟨Z3018,(R (R Z7289 u44 44) u108 108),Z3018,Z3018⟩⟩,⟨⟨Z557,Z4322,Z557,Z557⟩,⟨Z1341,(R (R Z4991 u38 38) u78 78),Z1341,Z1341⟩,⟨(R (R (R Z2160 u34 34) u44 44) u58 58),(R Z5676 u53 53),(R (R (R Z2160 u34 34) u44 44) u58 58),(R (R (R Z2160 u34 34) u44 44) u58 58)⟩,⟨Z3352,(R Z7588 u28 28),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3642,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z801,Z4563,Z801,Z801⟩,⟨(R u127 Z1594 127),(R (R Z5281 u22 22) u53 53),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R (R Z2479 u44 44) u64 64),(R (R Z6865 u44 44) u108 108),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩⟩,⟨⟨(R u7 Z317 7),Z3947,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u84 Z1000 84),Z4784,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1767,Z5401,Z1767,Z1767⟩,⟨(R u84 Z2701 84),Z7077,(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨Z460,(R (R Z4212 u22 22) u38 38),Z460,Z460⟩,⟨(R u71 Z1167 71),(R (R Z4922 u22 22) u78 78),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1996 7),Z5546,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3071,Z7346,Z3071,Z3071⟩⟩,⟨⟨(R Z598 u108 108),Z4364,(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1391,(R Z5013 u78 78),Z1391,Z1391⟩,⟨Z2226,(R Z5727 u38 38),Z2226,Z2226⟩,⟨Z3422,(R (R Z7629 u44 44) u108 108),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3718,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u1 Z827 1),Z4615,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1638,Z5320,Z1638,Z1638⟩,⟨(R u57 Z2522 57),Z6920,(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨Z334,Z4021,Z334,Z334⟩,⟨(R u84 Z1018 84),Z4803,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1816,Z5444,Z1816,Z1816⟩,⟨(R u56 Z2832 56),Z7181,(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨(R Z492 u78 78),Z4256,(R Z492 u78 78),(R Z492 u78 78)⟩,⟨(R Z1232 u120 120),(R Z4942 u78 78),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u56 Z2049 56),(R Z5600 u38 38),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u127 Z3244 127),(R (R Z7407 u44 44) u108 108),(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩,⟨⟨Z653,Z4414,Z653,Z653⟩,⟨(R u84 Z1437 84),(R Z5196 u22 22),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2323,Z5781,Z2323,Z2323⟩,⟨Z3456,(R (R Z7723 u44 44) u108 108),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3763,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R (R (R Z890 u20 20) u22 22) u50 50),(R Z4695 u53 53),(R (R (R Z890 u20 20) u22 22) u50 50),(R (R (R Z890 u20 20) u22 22) u50 50)⟩,⟨Z1657,Z5345,Z1657,Z1657⟩,⟨Z2617,(R (R Z6978 u44 44) u108 108),Z2617,Z2617⟩⟩,⟨⟨(R u71 Z366 71),(R Z4066 u78 78),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1064,Z4836,Z1064,Z1064⟩,⟨Z1863,(R Z5469 u53 53),Z1863,Z1863⟩,⟨(R u56 Z2897 56),(R (R (R Z7253 u28 28) u44 44) u108 108),(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨Z523,Z4288,Z523,Z523⟩,⟨Z1282,(R Z4967 u78 78),Z1282,Z1282⟩,⟨(R u57 Z2095 57),Z5630,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3302 126),(R (R Z7497 u44 44) u108 108),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u7 Z722 7),(R Z4455 u53 53),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1485,(R (R Z5224 u22 22) u38 38),Z1485,Z1485⟩,⟨(R u126 Z2388 126),(R Z5864 u53 53),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3506,(R (R (R Z7764 u28 28) u44 44) u108 108),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3595,(R (R Z7844 u44 44) u108 108),(R u1 Z16 1)⟩,⟨Z773,(R Z4524 u38 38),Z773,Z773⟩,⟨Z1559,(R (R Z5260 u22 22) u38 38),Z1559,Z1559⟩,⟨Z2438,Z6818,Z2438,Z2438⟩⟩,⟨⟨(R Z269 u38 38),Z3866,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R Z940 u20 20),(R Z4749 u78 78),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u114 (R u98 Z1746 98) 114),(R Z5378 u53 53),(R u114 (R u98 Z1746 98) 114),(R u114 (R u98 Z1746 98) 114)⟩,⟨Z2663,(R (R Z7032 u44 44) u108 108),Z2663,Z2663⟩⟩,⟨⟨(R u65 Z431 65),(R Z4115 u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1127 u118 118),Z4866,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u98 Z1957 98),Z5522,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R u57 Z3032 57),Z7298,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z573,Z4334,Z573,Z573⟩,⟨(R Z1362 u28 28),(R Z4995 u78 78),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u98 Z2180 98),(R Z5689 u53 53),(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨Z3372,(R (R (R Z7593 u28 28) u44 44) u108 108),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3649,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z805 u78 78),(R Z4574 u53 53),(R Z805 u78 78),(R Z805 u78 78)⟩,⟨Z1600,(R (R Z5288 u22 22) u53 53),Z1600,Z1600⟩,⟨Z2488,(R (R Z6878 u44 44) u108 108),Z2488,Z2488⟩⟩,⟨⟨(R u71 Z321 71),(R Z3982 u22 22),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u84 Z1005 84),(R Z4788 u38 38),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z1773,Z5418,Z1773,Z1773⟩,⟨(R u114 (R u84 Z2708 84) 114),(R (R Z7103 u44 44) u108 108),(R u114 (R u84 Z2708 84) 114),(R u114 (R u84 Z2708 84) 114)⟩⟩,⟨⟨Z469,(R Z4216 u22 22),Z469,Z469⟩,⟨(R u71 Z1174 71),(R (R (R Z4926 u22 22) u38 38) u78 78),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2013 71),(R Z5555 u53 53),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R Z7357 u28 28),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z620,(R Z4379 u38 38),Z620,Z620⟩,⟨(R u84 Z1422 84),(R Z5019 u78 78),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R Z2237 u108 108),(R Z5736 u38 38),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3428,(R (R (R Z7648 u28 28) u44 44) u108 108),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3735,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R u65 Z847 65),(R Z4634 u53 53),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1642,Z5327,Z1642,Z1642⟩,⟨(R u121 (R u114 Z2542 114) 121),Z6926,(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩⟩,⟨⟨(R u7 Z338 7),Z4031,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u84 Z1022 84),Z4811,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1825,Z5449,Z1825,Z1825⟩,⟨(R u127 Z2865 127),(R (R Z7198 u44 44) u108 108),(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨Z499,Z4262,Z499,Z499⟩,⟨(R u57 Z1244 57),(R (R Z4948 u53 53) u78 78),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2071,(R Z5606 u38 38),Z2071,Z2071⟩,⟨(R u127 Z3254 127),(R (R Z7440 u44 44) u108 108),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4426 u38 38),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1443,(R Z5200 u22 22),Z1443,Z1443⟩,⟨Z2334,Z5794,Z2334,Z2334⟩,⟨Z3472,(R Z7734 u28 28),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3823,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u114 Z897 114),Z4704,(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R u1 Z1674 1),Z5353,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2629,(R (R Z6988 u44 44) u108 108),Z2629,Z2629⟩⟩,⟨⟨(R u71 Z370 71),(R Z4074 u78 78),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1073,Z4842,Z1073,Z1073⟩,⟨Z1898,(R Z5477 u53 53),Z1898,Z1898⟩,⟨(R u57 Z2941 57),Z7263,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z531,(R Z4298 u53 53),Z531,Z531⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z4972 u78 78),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u121 Z2115 121),Z5645,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3318,(R Z7526 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u71 Z736 71),Z4464,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1496 u125 125),(R Z5233 u22 22),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2402,Z6733,Z2402,Z2402⟩,⟨Z3524,(R (R Z7778 u44 44) u108 108),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3611,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z779,(R (R Z4539 u38 38) u53 53),Z779,Z779⟩,⟨Z1580,(R Z5268 u22 22),Z1580,Z1580⟩,⟨(R u127 Z2444 127),(R Z6839 u28 28),(R u127 Z2444 127),(R u127 Z2444 127)⟩⟩,⟨⟨Z289,Z3895,Z289,Z289⟩,⟨(R u84 Z948 84),(R Z4771 u22 22),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u98 Z1753 98),(R Z5386 u53 53),(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨(R u56 Z2671 56),Z7053,(R u56 Z2671 56),(R u56 Z2671 56)⟩⟩,⟨⟨Z450,(R Z4192 u22 22),Z450,Z450⟩,⟨(R u7 Z1137 7),Z4876,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u98 Z1968 98),(R Z5532 u38 38),(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R u121 Z3047 121),(R (R Z7316 u44 44) u108 108),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z578,Z4342,Z578,Z578⟩,⟨(R Z1366 u28 28),(R (R Z5002 u38 38) u78 78),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2202,(R Z5708 u38 38),Z2202,Z2202⟩,⟨Z3382,(R (R Z7601 u44 44) u108 108),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3658,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z809,Z4583,Z809,Z809⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5303 u22 22) u53 53),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2501 u108 108),(R Z6891 u28 28),(R Z2501 u108 108),(R Z2501 u108 108)⟩⟩,⟨⟨(R u71 Z326 71),Z3990,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u84 Z1009 84),Z4792,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1793,(R Z5427 u53 53),Z1793,Z1793⟩,⟨Z2761,(R Z7130 u28 28),Z2761,Z2761⟩⟩,⟨⟨Z481,(R Z4235 u22 22),Z481,Z481⟩,⟨(R (R Z1203 u20 20) u22 22),(R (R Z4932 u22 22) u78 78),(R (R Z1203 u20 20) u22 22),(R (R Z1203 u20 20) u22 22)⟩,⟨(R u71 Z2021 71),Z5570,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z3120 u108 108) u122 122),Z7367,(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨Z638,Z4390,Z638,Z638⟩,⟨Z1427,(R Z5029 u78 78),Z1427,Z1427⟩,⟨Z2241,Z5756,Z2241,Z2241⟩,⟨Z3437,Z7671,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3752,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u65 Z854 65),Z4643,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1649,Z5333,Z1649,Z1649⟩,⟨(R u121 Z2550 121),Z6939,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4054 u22 22) u78 78),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1046 u22 22) u53 53),Z4816,(R (R Z1046 u22 22) u53 53),(R (R Z1046 u22 22) u53 53)⟩,⟨(R (R Z1842 u34 34) u44 44),(R Z5455 u38 38),(R (R Z1842 u34 34) u44 44),(R (R Z1842 u34 34) u44 44)⟩,⟨(R Z2874 u120 120),(R (R Z7234 u44 44) u108 108),(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨Z512,(R Z4271 u38 38),Z512,Z512⟩,⟨(R u121 Z1268 121),(R (R Z4955 u38 38) u78 78),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2080 u120 120),Z5612,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u127 (R Z3258 u125 125) 127),(R (R (R Z7449 u28 28) u44 44) u108 108),(R u127 (R Z3258 u125 125) 127),(R u127 (R Z3258 u125 125) 127)⟩⟩,⟨⟨Z705,Z4431,Z705,Z705⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5206 u22 22),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2344 u125 125),Z5818,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3489,(R Z7739 u28 28),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z189,Z3833,Z189,Z189⟩,⟨(R u114 (R u84 Z903 84) 114),(R Z4735 u78 78),(R u114 (R u84 Z903 84) 114),(R u114 (R u84 Z903 84) 114)⟩,⟨(R u98 (R u65 Z1692 65) 98),(R Z5359 u53 53),(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨Z2635,(R (R (R Z6997 u28 28) u44 44) u108 108),Z2635,Z2635⟩⟩,⟨⟨(R u1 Z392 1),(R Z4084 u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1104,(R Z4849 u38 38),Z1104,Z1104⟩,⟨Z1903,(R Z5484 u53 53),Z1903,Z1903⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7275,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z541,Z4307,Z541,Z541⟩,⟨Z1322,(R Z4979 u78 78),Z1322,Z1322⟩,⟨(R u121 Z2123 121),(R Z5661 u38 38),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3325,(R (R Z7548 u44 44) u108 108),Z3325,Z3325⟩⟩,⟨⟨(R u71 Z745 71),Z4475,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u126 Z1530 126),(R Z5239 u22 22),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2408,(R Z6754 u28 28),Z2408,Z2408⟩,⟨Z3563,(R (R Z7793 u44 44) u108 108),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3616,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z784,Z4554,Z784,Z784⟩,⟨(R u127 Z1586 127),(R (R Z5273 u22 22) u53 53),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨Z2463,(R Z6846 u28 28),Z2463,Z2463⟩⟩,⟨⟨Z296,Z3919,Z296,Z296⟩,⟨Z969,(R Z4776 u22 22),Z969,Z969⟩,⟨(R u114 (R u98 Z1757 98) 114),(R Z5393 u53 53),(R u114 (R u98 Z1757 98) 114),(R u114 (R u98 Z1757 98) 114)⟩,⟨(R u114 Z2694 114),Z7068,(R u114 Z2694 114),(R u114 Z2694 114)⟩⟩,⟨⟨Z456,(R Z4203 u22 22),Z456,Z456⟩,⟨(R u7 Z1148 7),(R Z4885 u53 53),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1986 7),(R (R Z5538 u38 38) u53 53),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u127 (R u121 Z3057 121) 127),Z7329,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R Z594 u108 108),(R Z4355 u53 53),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1387,(R (R Z5007 u38 38) u78 78),Z1387,Z1387⟩,⟨(R Z2210 u44 44),(R Z5715 u38 38),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3388,Z7616,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3712,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u1 Z817 1),Z4603,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1633,Z5314,Z1633,Z1633⟩,⟨(R Z2505 u108 108),Z6905,(R Z2505 u108 108),(R Z2505 u108 108)⟩⟩,⟨⟨(R u71 Z330 71),Z4010,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u84 Z1014 84),Z4799,(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z1805,Z5433,Z1805,Z1805⟩,⟨(R (R Z2770 u118 118) u125 125),(R (R Z7163 u44 44) u108 108),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R Z488 u78 78),(R Z4247 u22 22),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R u84 Z1219 84),(R Z4938 u78 78),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2030,Z5588,Z2030,Z2030⟩,⟨(R u126 Z3209 126),Z7381,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R Z647 u78 78),Z4402,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R u84 Z1431 84),(R (R Z5038 u53 53) u78 78),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R (R Z2316 u46 46) u61 61),Z5766,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3445,Z7698,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3758,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z885 u20 20) u22 22),(R Z4659 u53 53),(R (R Z885 u20 20) u22 22),(R (R Z885 u20 20) u22 22)⟩,⟨Z1653,Z5340,Z1653,Z1653⟩,⟨(R u114 (R u98 Z2602 98) 114),(R Z6961 u28 28),(R u114 (R u98 Z2602 98) 114),(R u114 (R u98 Z2602 98) 114)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4059 u78 78),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1054,Z4826,Z1054,Z1054⟩,⟨(R u98 Z1848 98),Z5464,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u56 Z2888 56),(R Z7248 u28 28),(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨Z518,Z4278,Z518,Z518⟩,⟨(R u121 Z1276 121),(R Z4961 u78 78),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u57 Z2086 57),(R Z5621 u53 53),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u127 (R Z3263 u125 125) 127),(R (R Z7483 u44 44) u108 108),(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨(R u7 Z714 7),Z4440,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1475,(R Z5212 u22 22),Z1475,Z1475⟩,⟨(R u126 Z2377 126),Z5830,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3500,(R Z7753 u28 28),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3854,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u114 Z908 114),(R Z4739 u78 78),(R u114 Z908 114),(R u114 Z908 114)⟩,⟨(R u65 Z1700 65),(R Z5365 u38 38),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2649,(R (R Z7005 u44 44) u108 108),Z2649,Z2649⟩⟩,⟨⟨(R u65 Z415 65),(R Z4094 u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1110,(R Z4854 u38 38),Z1110,Z1110⟩,⟨Z1914,Z5501,Z1914,Z1914⟩,⟨(R u121 Z2961 121),Z7280,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z546,Z4316,Z546,Z546⟩,⟨(R Z1337 u122 122),(R Z4984 u78 78),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨Z2131,Z5667,Z2131,Z2131⟩,⟨Z3337,(R (R Z7563 u44 44) u108 108),Z3337,Z3337⟩⟩,⟨⟨(R u71 Z751 71),Z4494,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u126 Z1541 126),(R (R Z5247 u22 22) u38 38),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2427 u63 63),(R (R Z6775 u44 44) u108 108),(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3570,Z7821,Z3570,Z3570⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3589,Z7834,(R u1 Z6 1)⟩,⟨Z768,(R Z4514 u38 38),Z768,Z768⟩,⟨Z1555,(R Z5256 u22 22),Z1555,Z1555⟩,⟨Z2434,(R Z6808 u28 28),Z2434,Z2434⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3862,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z932,(R Z4744 u78 78),Z932,Z932⟩,⟨(R u114 (R u98 Z1741 98) 114),Z5374,(R u114 (R u98 Z1741 98) 114),(R u114 (R u98 Z1741 98) 114)⟩,⟨Z2660,(R (R Z7023 u44 44) u108 108),Z2660,Z2660⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4108 u53 53) u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1124 u118 118),Z4861,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u98 Z1951 98),Z5516,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R u57 Z3020 57),Z7290,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z4326 u38 38),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1352,(R Z4992 u78 78),Z1352,Z1352⟩,⟨(R (R (R Z2161 u34 34) u46 46) u58 58),Z5678,(R (R (R Z2161 u34 34) u46 46) u58 58),(R (R (R Z2161 u34 34) u46 46) u58 58)⟩,⟨Z3353,(R Z7590 u28 28),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3644,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z802,Z4564,Z802,Z802⟩,⟨(R u127 Z1595 127),(R Z5283 u22 22),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z6866,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩⟩,⟨⟨(R u71 Z318 71),Z3967,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u84 Z1001 84),Z4785,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1768,(R Z5408 u53 53),Z1768,Z1768⟩,⟨(R u84 Z2702 84),(R (R Z7078 u44 44) u108 108),(R u84 Z2702 84),(R u84 Z2702 84)⟩⟩,⟨⟨Z461,(R Z4213 u22 22),Z461,Z461⟩,⟨(R u71 Z1169 71),(R (R Z4923 u22 22) u78 78),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2007 71),(R Z5547 u53 53),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R Z7349 u44 44) u108 108),(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z599,Z4370,Z599,Z599⟩,⟨Z1392,(R Z5014 u78 78),Z1392,Z1392⟩,⟨Z2228,(R (R Z5728 u38 38) u53 53),Z2228,Z2228⟩,⟨Z3424,Z7630,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3719,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R u65 Z840 65),Z4630,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1639,Z5322,Z1639,Z1639⟩,⟨(R u121 (R u114 Z2535 114) 121),(R Z6922 u28 28),(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩⟩,⟨⟨(R u7 Z335 7),Z4022,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u84 Z1019 84),Z4805,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1817,Z5445,Z1817,Z1817⟩,⟨(R u127 Z2862 127),Z7182,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨Z493,Z4258,Z493,Z493⟩,⟨Z1235,(R Z4944 u78 78),Z1235,Z1235⟩,⟨(R u56 Z2050 56),(R Z5601 u38 38),(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u127 Z3245 127),(R Z7413 u28 28),(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩,⟨⟨Z654,Z4415,Z654,Z654⟩,⟨(R u84 Z1438 84),(R (R Z5197 u22 22) u38 38),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2325,(R Z5784 u53 53),Z2325,Z2325⟩,⟨Z3458,(R (R Z7727 u44 44) u108 108),Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z163,Z3764,Z163,Z163⟩,⟨(R u84 Z891 84),(R Z4696 u53 53),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1658,Z5347,Z1658,Z1658⟩,⟨Z2620,(R Z6982 u28 28),Z2620,Z2620⟩⟩,⟨⟨(R u71 Z367 71),(R Z4067 u78 78),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1067,(R Z4838 u38 38),Z1067,Z1067⟩,⟨(R Z1869 u108 108),Z5471,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R (R u56 Z2903 56) u64 64),(R Z7255 u28 28),(R (R u56 Z2903 56) u64 64),(R (R u56 Z2903 56) u64 64)⟩⟩,⟨⟨Z525,Z4294,Z525,Z525⟩,⟨Z1288,(R (R Z4968 u38 38) u78 78),Z1288,Z1288⟩,⟨(R u57 Z2100 57),Z5633,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 Z3303 126),(R Z7502 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u7 Z723 7),Z4461,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1487,(R Z5225 u22 22),Z1487,Z1487⟩,⟨(R u126 Z2391 126),Z6720,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3517,(R (R (R Z7765 u28 28) u44 44) u108 108),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3596,(R (R Z7845 u44 44) u108 108),(R u1 Z17 1)⟩,⟨Z774,(R Z4526 u38 38),Z774,Z774⟩,⟨(R Z1577 u63 63),(R (R Z5261 u22 22) u38 38),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u127 Z2439 127),(R Z6819 u28 28),(R u127 Z2439 127),(R u127 Z2439 127)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3868,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R Z942 u20 20),(R Z4768 u22 22),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u98 Z1749 98),Z5380,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨Z2664,(R (R Z7033 u44 44) u108 108),Z2664,Z2664⟩⟩,⟨⟨Z436,(R Z4116 u78 78),Z436,Z436⟩,⟨(R Z1128 u118 118),Z4871,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z1959,Z5523,Z1959,Z1959⟩,⟨(R u57 Z3033 57),Z7300,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z574,Z4335,Z574,Z574⟩,⟨(R Z1363 u28 28),(R Z4997 u78 78),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2185 u108 108) u122 122),Z5691,(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,⟨Z3373,(R Z7594 u28 28),Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z35,Z3651,Z35,Z35⟩,⟨(R Z806 u78 78),(R Z4575 u53 53),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1606,(R Z5290 u22 22),Z1606,Z1606⟩,⟨Z2489,(R (R Z6879 u44 44) u108 108),Z2489,Z2489⟩⟩,⟨⟨(R u71 Z322 71),(R Z3984 u22 22),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u84 Z1006 84),Z4789,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1787,Z5421,Z1787,Z1787⟩,⟨(R u84 Z2712 84),(R (R Z7114 u44 44) u108 108),(R u84 Z2712 84),(R u84 Z2712 84)⟩⟩,⟨⟨Z470,(R Z4218 u22 22),Z470,Z470⟩,⟨(R u71 Z1175 71),(R (R Z4927 u22 22) u78 78),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2016 71),Z5557,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3115,(R (R (R Z7358 u28 28) u44 44) u108 108),Z3115,Z3115⟩⟩,⟨⟨Z621,Z4382,Z621,Z621⟩,⟨Z1423,(R Z5021 u78 78),Z1423,Z1423⟩,⟨(R Z2238 u108 108),(R (R Z5743 u38 38) u53 53),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3430,Z7667,Z3430,Z3430⟩⟩⟩,⟨⟨⟨Z88,Z3737,Z88,Z88⟩,⟨(R u65 Z849 65),(R Z4635 u53 53),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1643,Z5328,Z1643,Z1643⟩,⟨(R u121 Z2544 121),(R (R Z6928 u44 44) u108 108),(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u7 Z339 7),Z4042,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1023,Z4813,Z1023,Z1023⟩,⟨Z1828,(R Z5450 u53 53),Z1828,Z1828⟩,⟨(R u127 Z2866 127),(R (R Z7211 u44 44) u108 108),(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨Z500,Z4263,Z500,Z500⟩,⟨(R u57 Z1245 57),(R Z4950 u78 78),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2077 u120 120),Z5608,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u127 Z3255 127),(R Z7444 u28 28),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4427 u38 38),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1447,(R Z5201 u22 22),Z1447,Z1447⟩,⟨Z2336,Z5800,Z2336,Z2336⟩,⟨Z3473,(R Z7735 u28 28),Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3828,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u114 Z899 114),(R Z4715 u53 53),(R u114 Z899 114),(R u114 Z899 114)⟩,⟨(R u1 Z1675 1),Z5354,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2632,(R Z6992 u28 28),Z2632,Z2632⟩⟩,⟨⟨Z386,(R Z4076 u78 78),Z386,Z386⟩,⟨Z1074,Z4844,Z1074,Z1074⟩,⟨Z1899,Z5479,Z1899,Z1899⟩,⟨(R u57 Z2945 57),Z7272,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z535,(R Z4299 u53 53),Z535,Z535⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z4974 u78 78),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2117 121),(R Z5648 u53 53),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3319,(R (R (R Z7527 u28 28) u44 44) u108 108),Z3319,Z3319⟩⟩,⟨⟨(R u71 Z739 71),(R Z4470 u38 38),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1497 u125 125),(R (R Z5236 u22 22) u38 38),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2403,(R Z6738 u28 28),Z2403,Z2403⟩,⟨Z3545,(R (R Z7783 u44 44) u108 108),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3613,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z780,(R (R Z4540 u38 38) u53 53),Z780,Z780⟩,⟨(R u127 Z1583 127),(R Z5269 u22 22),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R u127 Z2446 127),(R Z6841 u28 28),(R u127 Z2446 127),(R u127 Z2446 127)⟩⟩,⟨⟨Z292,(R Z3899 u78 78),Z292,Z292⟩,⟨(R u84 Z950 84),(R Z4772 u22 22),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u114 (R u98 Z1754 98) 114),Z5388,(R u114 (R u98 Z1754 98) 114),(R u114 (R u98 Z1754 98) 114)⟩,⟨(R u56 Z2672 56),(R Z7058 u28 28),(R u56 Z2672 56),(R u56 Z2672 56)⟩⟩,⟨⟨Z452,(R Z4195 u22 22),Z452,Z452⟩,⟨(R u7 Z1141 7),(R Z4879 u53 53),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z1974 u118 118),(R Z5533 u38 38),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u121 Z3048 121),(R Z7322 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z583,Z4350,Z583,Z583⟩,⟨Z1377,(R (R Z5003 u38 38) u78 78),Z1377,Z1377⟩,⟨Z2204,(R Z5709 u38 38),Z2204,Z2204⟩,⟨Z3384,Z7612,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3707,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z810 u78 78),Z4590,(R Z810 u78 78),(R Z810 u78 78)⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5305 u22 22),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R Z2502 u108 108),Z6892,(R Z2502 u108 108),(R Z2502 u108 108)⟩⟩,⟨⟨(R u71 Z327 71),Z3994,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u84 Z1010 84),Z4794,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1796,Z5429,Z1796,Z1796⟩,⟨(R (R Z2766 u118 118) u125 125),(R (R (R Z7133 u28 28) u44 44) u108 108),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨Z482,(R (R Z4239 u22 22) u53 53),Z482,Z482⟩,⟨(R u84 Z1209 84),(R (R (R Z4933 u22 22) u53 53) u78 78),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u71 Z2022 71),Z5579,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R Z3121 u108 108) u122 122),Z7377,(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨Z641,Z4391,Z641,Z641⟩,⟨(R u84 Z1428 84),(R (R Z5032 u53 53) u78 78),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2295,(R Z5757 u53 53),Z2295,Z2295⟩,⟨Z3439,(R Z7690 u28 28),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3754,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u65 Z856 65),Z4644,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1650,Z5335,Z1650,Z1650⟩,⟨(R u121 Z2551 121),(R (R Z6942 u44 44) u108 108),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4055 u22 22) u78 78),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1050,Z4819,Z1050,Z1050⟩,⟨(R (R Z1844 u34 34) u44 44),(R Z5457 u38 38),(R (R Z1844 u34 34) u44 44),(R (R Z1844 u34 34) u44 44)⟩,⟨(R u56 (R u54 Z2881 54) 56),(R Z7238 u28 28),(R u56 (R u54 Z2881 54) 56),(R u56 (R u54 Z2881 54) 56)⟩⟩,⟨⟨Z514,Z4274,Z514,Z514⟩,⟨(R u121 Z1270 121),(R Z4956 u78 78),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2081 u120 120),(R Z5613 u53 53),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u127 (R Z3259 u125 125) 127),(R (R Z7457 u44 44) u108 108),(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩,⟨⟨(R u7 Z707 7),Z4432,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5208 u22 22),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R Z2345 u125 125),(R Z5819 u53 53),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3491,(R Z7749 u28 28),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z194,Z3835,Z194,Z194⟩,⟨(R u84 Z904 84),(R Z4736 u78 78),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u98 (R u65 Z1694 65) 98),Z5361,(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,⟨Z2638,(R Z6999 u28 28),Z2638,Z2638⟩⟩,⟨⟨(R u1 Z398 1),(R Z4086 u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1105,(R Z4850 u38 38),Z1105,Z1105⟩,⟨Z1905,Z5486,Z1905,Z1905⟩,⟨(R u121 Z2955 121),Z7276,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z543,Z4308,Z543,Z543⟩,⟨Z1326,(R (R Z4980 u38 38) u78 78),Z1326,Z1326⟩,⟨(R u121 Z2125 121),Z5663,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3326,Z7550,Z3326,Z3326⟩⟩,⟨⟨(R u71 Z746 71),Z4478,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u126 Z1533 126),(R Z5240 u22 22),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2412,(R (R Z6760 u44 44) u108 108),Z2412,Z2412⟩,⟨Z3564,Z7818,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3618,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z790,Z4558,Z790,Z790⟩,⟨(R u127 Z1588 127),(R Z5275 u22 22),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z6847 u28 28),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩⟩,⟨⟨(R Z297 u78 78),Z3935,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u84 Z997 84),(R Z4777 u22 22),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u114 (R u98 Z1758 98) 114),Z5395,(R u114 (R u98 Z1758 98) 114),(R u114 (R u98 Z1758 98) 114)⟩,⟨(R u114 Z2695 114),Z7069,(R u114 Z2695 114),(R u114 Z2695 114)⟩⟩,⟨⟨Z457,(R Z4204 u22 22),Z457,Z457⟩,⟨(R u71 Z1158 71),Z4887,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1990 7),(R Z5540 u38 38),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z3058 121),(R Z7333 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R Z595 u108 108),(R Z4356 u53 53),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨Z1388,(R (R (R Z5008 u38 38) u53 53) u78 78),Z1388,Z1388⟩,⟨(R Z2212 u44 44),(R Z5717 u38 38),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3412,(R (R Z7623 u44 44) u108 108),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3713,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u1 Z821 1),Z4604,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1634,(R Z5316 u38 38),Z1634,Z1634⟩,⟨(R Z2506 u108 108),Z6910,(R Z2506 u108 108),(R Z2506 u108 108)⟩⟩,⟨⟨(R u71 Z331 71),Z4012,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u84 Z1015 84),Z4800,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1813,Z5435,Z1813,Z1813⟩,⟨(R Z2771 u125 125),(R (R Z7167 u44 44) u108 108),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R Z489 u78 78),(R Z4248 u22 22),(R Z489 u78 78),(R Z489 u78 78)⟩,⟨(R u84 Z1220 84),(R Z4939 u78 78),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u56 Z2036 56),Z5590,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126),(R (R Z7388 u44 44) u108 108),(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126)⟩⟩,⟨⟨(R Z649 u78 78),Z4403,(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1432,(R Z5040 u78 78),Z1432,Z1432⟩,⟨(R (R Z2318 u46 46) u61 61),Z5769,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3451,(R (R Z7701 u44 44) u108 108),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3759,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R (R Z886 u20 20) u22 22) u50 50),Z4666,(R (R (R Z886 u20 20) u22 22) u50 50),(R (R (R Z886 u20 20) u22 22) u50 50)⟩,⟨Z1654,(R Z5341 u38 38),Z1654,Z1654⟩,⟨(R (R (R u114 Z2608 114) u118 118) u122 122),Z6964,(R (R (R u114 Z2608 114) u118 118) u122 122),(R (R (R u114 Z2608 114) u118 118) u122 122)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4060 u78 78),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1056,Z4828,Z1056,Z1056⟩,⟨(R u98 Z1856 98),Z5465,(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨(R u56 (R u54 Z2890 54) 56),(R Z7250 u28 28),(R u56 (R u54 Z2890 54) 56),(R u56 (R u54 Z2890 54) 56)⟩⟩,⟨⟨Z519,Z4282,Z519,Z519⟩,⟨(R u121 Z1277 121),(R (R Z4962 u53 53) u78 78),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 Z2089 57),Z5623,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u127 (R u126 Z3291 126) 127),(R (R Z7484 u44 44) u108 108),(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨(R u7 Z716 7),Z4442,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1476,(R Z5214 u22 22),Z1476,Z1476⟩,⟨(R u126 Z2380 126),(R Z5833 u53 53),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3501,(R (R (R Z7755 u28 28) u44 44) u108 108),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3858,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u114 Z909 114),(R (R Z4740 u38 38) u78 78),(R u114 Z909 114),(R u114 Z909 114)⟩,⟨(R u65 Z1701 65),(R Z5366 u38 38),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2651,Z7006,Z2651,Z2651⟩⟩,⟨⟨(R u65 Z418 65),(R Z4102 u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1113,(R (R Z4855 u38 38) u53 53),Z1113,Z1113⟩,⟨Z1919,(R Z5504 u53 53),Z1919,Z1919⟩,⟨(R u121 Z2962 121),(R (R Z7283 u44 44) u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z547,Z4318,Z547,Z547⟩,⟨(R Z1338 u122 122),(R Z4986 u78 78),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2136,(R Z5668 u53 53),Z2136,Z2136⟩,⟨Z3339,(R Z7568 u28 28),Z3339,Z3339⟩⟩,⟨⟨Z754,Z4495,Z754,Z754⟩,⟨(R u126 Z1544 126),(R Z5248 u22 22),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2428,(R Z6783 u28 28),Z2428,Z2428⟩,⟨Z3572,(R (R Z7823 u44 44) u108 108),Z3572,Z3572⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3591,(R (R Z7837 u44 44) u108 108),(R u1 Z7 1)⟩,⟨Z770,(R Z4515 u38 38),Z770,Z770⟩,⟨Z1556,(R (R Z5258 u22 22) u38 38),Z1556,Z1556⟩,⟨(R u127 Z2435 127),(R (R Z6814 u44 44) u108 108),(R u127 Z2435 127),(R u127 Z2435 127)⟩⟩,⟨⟨Z247,Z3863,Z247,Z247⟩,⟨Z935,(R Z4746 u78 78),Z935,Z935⟩,⟨(R u98 Z1743 98),Z5375,(R u98 Z1743 98),(R u98 Z1743 98)⟩,⟨Z2661,(R (R Z7027 u44 44) u108 108),Z2661,Z2661⟩⟩,⟨⟨(R u65 Z428 65),(R Z4113 u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1125 u118 118),Z4863,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z1954,Z5519,Z1954,Z1954⟩,⟨(R u57 Z3021 57),Z7292,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4329,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨Z1355,(R Z4993 u78 78),Z1355,Z1355⟩,⟨(R (R (R (R Z2162 u34 34) u44 44) u46 46) u58 58),Z5680,(R (R (R (R Z2162 u34 34) u44 44) u46 46) u58 58),(R (R (R (R Z2162 u34 34) u44 44) u46 46) u58 58)⟩,⟨Z3355,(R Z7591 u28 28),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3645,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z803,Z4570,Z803,Z803⟩,⟨(R u127 Z1597 127),(R Z5285 u22 22),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨Z2482,(R (R Z6870 u44 44) u108 108),Z2482,Z2482⟩⟩,⟨⟨(R u71 Z319 71),(R Z3974 u78 78),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u84 Z1002 84),Z4786,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1770,Z5410,Z1770,Z1770⟩,⟨(R u114 Z2706 114),Z7080,(R u114 Z2706 114),(R u114 Z2706 114)⟩⟩,⟨⟨Z462,(R Z4214 u22 22),Z462,Z462⟩,⟨(R u71 Z1171 71),(R (R Z4924 u22 22) u78 78),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2010 71),Z5549,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7353 u28 28),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z603,Z4371,Z603,Z603⟩,⟨Z1393,(R Z5016 u78 78),Z1393,Z1393⟩,⟨Z2233,(R Z5730 u38 38),Z2233,Z2233⟩,⟨Z3425,Z7636,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3722,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u65 Z843 65),Z4631,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1640,(R Z5323 u53 53),Z1640,Z1640⟩,⟨(R u121 (R u114 Z2538 114) 121),Z6923,(R u121 (R u114 Z2538 114) 121),(R u121 (R u114 Z2538 114) 121)⟩⟩,⟨⟨(R u7 Z336 7),Z4023,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u84 Z1020 84),Z4806,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1818,Z5446,Z1818,Z1818⟩,⟨Z2863,(R (R Z7184 u44 44) u108 108),Z2863,Z2863⟩⟩,⟨⟨Z496,Z4259,Z496,Z496⟩,⟨(R u57 Z1239 57),(R Z4945 u78 78),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2058,(R Z5603 u38 38),Z2058,Z2058⟩,⟨(R u127 Z3246 127),(R (R Z7419 u44 44) u108 108),(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩,⟨⟨Z657,Z4416,Z657,Z657⟩,⟨Z1439,(R Z5198 u22 22),Z1439,Z1439⟩,⟨Z2330,Z5791,Z2330,Z2330⟩,⟨Z3470,(R (R Z7728 u44 44) u108 108),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3784,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z892 84),Z4702,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1659,(R Z5348 u53 53),Z1659,Z1659⟩,⟨Z2623,Z6985,Z2623,Z2623⟩⟩,⟨⟨(R u71 Z368 71),(R Z4068 u78 78),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1070,Z4839,Z1070,Z1070⟩,⟨Z1871,Z5473,Z1871,Z1871⟩,⟨(R u57 Z2939 57),(R Z7256 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z526,Z4295,Z526,Z526⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z4969 u78 78),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u57 Z2102 57),(R Z5634 u53 53),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u126 Z3306 126),(R (R Z7518 u44 44) u108 108),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u7 Z725 7),Z4462,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1490,(R Z5227 u22 22),Z1490,Z1490⟩,⟨(R Z2396 u78 78),(R Z6721 u28 28),(R Z2396 u78 78),(R Z2396 u78 78)⟩,⟨Z3519,Z7776,Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3609,(R (R Z7849 u44 44) u108 108),(R u1 Z18 1)⟩,⟨Z777,(R Z4534 u38 38),Z777,Z777⟩,⟨(R Z1578 u63 63),(R (R (R Z5264 u22 22) u38 38) u53 53),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u127 Z2441 127),(R (R Z6825 u44 44) u108 108),(R u127 Z2441 127),(R u127 Z2441 127)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3875,(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨(R u84 Z944 84),(R Z4769 u22 22),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u114 (R u98 Z1750 98) 114),Z5382,(R u114 (R u98 Z1750 98) 114),(R u114 (R u98 Z1750 98) 114)⟩,⟨Z2665,(R Z7043 u28 28),Z2665,Z2665⟩⟩,⟨⟨Z440,(R Z4190 u22 22),Z440,Z440⟩,⟨(R u7 Z1132 7),(R Z4872 u53 53),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u98 Z1961 98),Z5525,(R u98 Z1961 98),(R u98 Z1961 98)⟩,⟨(R u57 Z3034 57),(R (R Z7303 u44 44) u108 108),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z575,Z4338,Z575,Z575⟩,⟨(R Z1364 u28 28),(R (R Z4998 u53 53) u78 78),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2189,(R Z5698 u53 53),Z2189,Z2189⟩,⟨Z3375,(R Z7595 u28 28),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3653,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z807 u78 78),(R Z4576 u53 53),(R Z807 u78 78),(R Z807 u78 78)⟩,⟨Z1614,(R (R Z5294 u22 22) u53 53),Z1614,Z1614⟩,⟨Z2495,(R (R Z6880 u44 44) u108 108),Z2495,Z2495⟩⟩,⟨⟨(R u71 Z324 71),Z3986,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u84 Z1007 84),Z4790,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1788,Z5423,Z1788,Z1788⟩,⟨Z2757,(R (R Z7124 u44 44) u108 108),Z2757,Z2757⟩⟩,⟨⟨Z476,(R Z4223 u22 22),Z476,Z476⟩,⟨Z1182,(R (R Z4928 u22 22) u78 78),Z1182,Z1182⟩,⟨(R u71 Z2018 71),Z5559,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z3118 u108 108) u122 122),Z7363,(R (R Z3118 u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩⟩,⟨⟨Z625,Z4383,Z625,Z625⟩,⟨(R u84 Z1425 84),(R (R Z5025 u53 53) u78 78),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R Z2239 u108 108),(R Z5745 u38 38),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3433,Z7668,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3739,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u65 Z851 65),(R Z4636 u53 53),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1644,Z5330,Z1644,Z1644⟩,⟨(R u121 Z2547 121),(R Z6936 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 Z340 7),Z4043,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1034,Z4814,Z1034,Z1034⟩,⟨Z1837,Z5452,Z1837,Z1837⟩,⟨(R u127 Z2868 127),Z7220,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨Z503,Z4264,Z503,Z503⟩,⟨(R u57 Z1248 57),(R Z4952 u78 78),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2078,Z5609,Z2078,Z2078⟩,⟨(R u127 Z3256 127),(R Z7446 u28 28),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4429,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1461,(R Z5203 u22 22),Z1461,Z1461⟩,⟨Z2339,Z5809,Z2339,Z2339⟩,⟨Z3475,(R (R (R Z7737 u28 28) u44 44) u108 108),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3829,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z901 84),(R Z4716 u53 53),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u1 Z1678 1),Z5355,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2633,(R Z6994 u28 28),Z2633,Z2633⟩⟩,⟨⟨Z387,(R (R Z4078 u38 38) u78 78),Z387,Z387⟩,⟨Z1075,(R Z4845 u53 53),Z1075,Z1075⟩,⟨Z1900,Z5481,Z1900,Z1900⟩,⟨(R u57 Z2946 57),Z7273,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z538,(R Z4300 u53 53),Z538,Z538⟩,⟨Z1315,(R (R Z4975 u53 53) u78 78),Z1315,Z1315⟩,⟨(R u121 Z2119 121),(R Z5653 u38 38),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3321,(R (R Z7535 u44 44) u108 108),Z3321,Z3321⟩⟩,⟨⟨(R u71 Z740 71),Z4473,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1498 u125 125),(R Z5237 u22 22),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2405,(R (R Z6744 u44 44) u108 108),Z2405,Z2405⟩,⟨Z3546,(R (R Z7787 u44 44) u108 108),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3614,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z782,(R Z4546 u38 38),Z782,Z782⟩,⟨Z1584,(R Z5270 u22 22),Z1584,Z1584⟩,⟨Z2449,(R (R (R Z6844 u28 28) u44 44) u108 108),Z2449,Z2449⟩⟩,⟨⟨(R Z294 u78 78),Z3911,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u84 Z952 84),(R (R Z4773 u22 22) u38 38),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u114 (R u98 Z1755 98) 114),Z5390,(R u114 (R u98 Z1755 98) 114),(R u114 (R u98 Z1755 98) 114)⟩,⟨Z2674,Z7059,Z2674,Z2674⟩⟩,⟨⟨Z453,(R Z4196 u22 22),Z453,Z453⟩,⟨(R u7 Z1143 7),Z4881,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1981 7),(R Z5534 u38 38),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u127 (R u121 Z3055 121) 127),Z7325,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨Z584,Z4351,Z584,Z584⟩,⟨Z1379,(R (R Z5004 u38 38) u78 78),Z1379,Z1379⟩,⟨Z2207,(R Z5710 u38 38),Z2207,Z2207⟩,⟨Z3385,Z7613,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3708,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z811,Z4594,Z811,Z811⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R Z5308 u22 22) u53 53),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R Z2503 u108 108),(R (R Z6897 u44 44) u108 108),(R Z2503 u108 108),(R Z2503 u108 108)⟩⟩,⟨⟨(R u71 Z328 71),Z3998,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u84 Z1011 84),(R Z4795 u53 53),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1799,Z5431,Z1799,Z1799⟩,⟨(R (R Z2767 u118 118) u125 125),(R (R Z7141 u44 44) u108 108),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨Z486,(R (R Z4240 u22 22) u53 53),Z486,Z486⟩,⟨Z1210,(R (R Z4935 u22 22) u78 78),Z1210,Z1210⟩,⟨(R u71 Z2023 71),(R Z5582 u53 53),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z3202 126),Z7378,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z644,Z4394,Z644,Z644⟩,⟨(R u84 Z1429 84),(R Z5034 u78 78),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2306,Z5759,Z2306,Z2306⟩,⟨Z3441,(R Z7692 u28 28),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3756,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z859,Z4654,Z859,Z859⟩,⟨Z1651,(R Z5336 u53 53),Z1651,Z1651⟩,⟨(R u114 (R u98 Z2589 98) 114),(R Z6949 u28 28),(R u114 (R u98 Z2589 98) 114),(R u114 (R u98 Z2589 98) 114)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4056 u22 22) u78 78),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1051,(R Z4822 u53 53),Z1051,Z1051⟩,⟨(R u98 Z1845 98),(R (R Z5460 u38 38) u53 53),(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u56 Z2884 56),Z7241,(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨Z515,Z4275,Z515,Z515⟩,⟨(R u121 Z1271 121),(R Z4958 u78 78),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2082 u120 120),Z5615,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u127 (R Z3260 u125 125) 127),(R (R Z7470 u44 44) u108 108),(R u127 (R Z3260 u125 125) 127),(R u127 (R Z3260 u125 125) 127)⟩⟩,⟨⟨(R u7 Z710 7),Z4434,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5210 u22 22),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2346 u125 125),Z5821,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3495,(R (R (R Z7750 u28 28) u44 44) u108 108),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3837,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u114 (R u84 Z905 84) 114),(R Z4737 u78 78),(R u114 (R u84 Z905 84) 114),(R u114 (R u84 Z905 84) 114)⟩,⟨(R u98 (R u65 Z1695 65) 98),(R Z5363 u38 38),(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨Z2642,(R Z7000 u28 28),Z2642,Z2642⟩⟩,⟨⟨(R u1 Z401 1),(R Z4090 u78 78),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1107,(R Z4851 u38 38),Z1107,Z1107⟩,⟨Z1909,Z5492,Z1909,Z1909⟩,⟨(R u121 Z2956 121),Z7277,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z544,Z4314,Z544,Z544⟩,⟨Z1328,(R Z4981 u78 78),Z1328,Z1328⟩,⟨(R u121 Z2126 121),Z5664,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3333,(R (R Z7557 u44 44) u108 108),Z3333,Z3333⟩⟩,⟨⟨(R u71 Z748 71),Z4482,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u126 Z1535 126),(R (R Z5243 u22 22) u53 53),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2423,(R Z6769 u28 28),Z2423,Z2423⟩,⟨Z3566,(R (R Z7819 u44 44) u108 108),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3619,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z791,Z4561,Z791,Z791⟩,⟨(R u127 Z1589 127),(R Z5277 u22 22),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R Z6852 u44 44) u108 108),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩⟩,⟨⟨(R Z298 u78 78),Z3939,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u84 Z998 84),(R (R Z4780 u22 22) u53 53),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u98 Z1760 98),Z5398,(R u98 Z1760 98),(R u98 Z1760 98)⟩,⟨(R u114 (R u84 Z2696 84) 114),(R Z7072 u28 28),(R u114 (R u84 Z2696 84) 114),(R u114 (R u84 Z2696 84) 114)⟩⟩,⟨⟨Z458,(R (R Z4210 u22 22) u38 38),Z458,Z458⟩,⟨(R u71 Z1163 71),(R Z4899 u53 53),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1992 7),Z5543,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z3059 121),(R (R Z7339 u44 44) u108 108),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z596 u108 108),Z4362,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1389,(R (R Z5010 u38 38) u78 78),Z1389,Z1389⟩,⟨(R Z2213 u44 44),(R Z5723 u38 38),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3413,(R (R Z7627 u44 44) u108 108),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3715,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R u1 Z823 1),(R Z4607 u53 53),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1635,Z5317,Z1635,Z1635⟩,⟨Z2507,(R (R Z6913 u44 44) u108 108),Z2507,Z2507⟩⟩,⟨⟨(R u71 Z332 71),Z4014,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u84 Z1016 84),Z4801,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1814,(R Z5439 u53 53),Z1814,Z1814⟩,⟨Z2825,(R (R Z7168 u44 44) u108 108),Z2825,Z2825⟩⟩,⟨⟨Z490,Z4254,Z490,Z490⟩,⟨Z1222,(R Z4940 u78 78),Z1222,Z1222⟩,⟨(R u56 Z2038 56),(R Z5598 u38 38),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u127 Z3242 127),(R (R Z7392 u44 44) u108 108),(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩,⟨⟨(R Z650 u78 78),(R Z4407 u53 53),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u84 Z1434 84),(R Z5049 u78 78),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5770 u53 53),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3452,Z7713,Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z141,Z3760,Z141,Z141⟩,⟨(R (R (R Z887 u20 20) u22 22) u50 50),Z4667,(R (R (R Z887 u20 20) u22 22) u50 50),(R (R (R Z887 u20 20) u22 22) u50 50)⟩,⟨Z1655,Z5342,Z1655,Z1655⟩,⟨Z2613,(R (R Z6967 u44 44) u108 108),Z2613,Z2613⟩⟩,⟨⟨(R u71 Z364 71),(R Z4062 u78 78),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1058,Z4833,Z1058,Z1058⟩,⟨(R u98 Z1857 98),Z5466,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R u56 (R u54 Z2891 54) 56),(R Z7251 u28 28),(R u56 (R u54 Z2891 54) 56),(R u56 (R u54 Z2891 54) 56)⟩⟩,⟨⟨Z520,Z4283,Z520,Z520⟩,⟨(R u121 Z1279 121),(R Z4964 u78 78),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2091 57),Z5625,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u127 (R u126 Z3293 126) 127),(R (R Z7485 u44 44) u108 108),(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨(R u7 Z719 7),Z4451,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1481,(R (R Z5218 u22 22) u53 53),Z1481,Z1481⟩,⟨(R u126 Z2382 126),Z5845,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3503,(R (R (R Z7759 u28 28) u44 44) u108 108),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3859,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u114 Z910 114),(R Z4741 u78 78),(R u114 Z910 114),(R u114 Z910 114)⟩,⟨(R u65 Z1703 65),(R (R Z5369 u38 38) u53 53),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2655,Z7017,Z2655,Z2655⟩⟩,⟨⟨(R u65 Z421 65),(R Z4103 u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1114,(R Z4857 u38 38),Z1114,Z1114⟩,⟨Z1920,Z5511,Z1920,Z1920⟩,⟨(R u121 Z2963 121),(R (R Z7287 u44 44) u108 108),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z548,Z4319,Z548,Z548⟩,⟨(R Z1339 u122 122),(R (R Z4987 u53 53) u78 78),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R (R (R (R Z2157 u34 34) u44 44) u46 46) u58 58),Z5670,(R (R (R (R Z2157 u34 34) u44 44) u46 46) u58 58),(R (R (R (R Z2157 u34 34) u44 44) u46 46) u58 58)⟩,⟨Z3341,Z7581,Z3341,Z3341⟩⟩,⟨⟨Z758,(R Z4498 u53 53),Z758,Z758⟩,⟨(R Z1547 u78 78),(R Z5249 u22 22),(R Z1547 u78 78),(R Z1547 u78 78)⟩,⟨Z2429,(R (R Z6789 u44 44) u108 108),Z2429,Z2429⟩,⟨Z3574,(R (R Z7827 u44 44) u108 108),Z3574,Z3574⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3593,(R (R Z7843 u44 44) u108 108),(R u1 Z15 1)⟩,⟨Z771,(R Z4523 u38 38),Z771,Z771⟩,⟨Z1558,(R (R Z5259 u22 22) u38 38),Z1558,Z1558⟩,⟨(R u127 Z2437 127),Z6815,(R u127 Z2437 127),(R u127 Z2437 127)⟩⟩,⟨⟨(R Z268 u22 22),Z3864,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R Z938 u20 20),(R (R Z4747 u53 53) u78 78),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u114 (R u98 Z1744 98) 114),Z5377,(R u114 (R u98 Z1744 98) 114),(R u114 (R u98 Z1744 98) 114)⟩,⟨Z2662,(R (R Z7031 u44 44) u108 108),Z2662,Z2662⟩⟩,⟨⟨(R u65 Z430 65),(R Z4114 u78 78),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1126 u118 118),(R Z4864 u53 53),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u98 Z1955 98),(R Z5521 u38 38),(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨(R u57 Z3022 57),(R Z7297 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4330,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1358,(R Z4994 u78 78),Z1358,Z1358⟩,⟨(R u98 Z2171 98),Z5685,(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨Z3357,(R Z7592 u28 28),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3647,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z804,Z4571,Z804,Z804⟩,⟨(R u127 Z1598 127),(R Z5287 u22 22),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨Z2484,(R (R Z6874 u44 44) u108 108),Z2484,Z2484⟩⟩,⟨⟨(R u71 Z320 71),(R Z3976 u78 78),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u84 Z1003 84),Z4787,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1771,(R Z5413 u53 53),Z1771,Z1771⟩,⟨(R u114 (R u84 Z2707 84) 114),(R (R Z7091 u44 44) u108 108),(R u114 (R u84 Z2707 84) 114),(R u114 (R u84 Z2707 84) 114)⟩⟩,⟨⟨Z464,(R Z4215 u22 22),Z464,Z464⟩,⟨(R u71 Z1172 71),(R (R Z4925 u22 22) u78 78),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2012 71),Z5551,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z7355 u28 28),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z609,Z4372,Z609,Z609⟩,⟨Z1421,(R (R Z5017 u53 53) u78 78),Z1421,Z1421⟩,⟨(R Z2236 u108 108),(R (R Z5734 u38 38) u53 53),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3427,(R Z7645 u28 28),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3733,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨(R u65 Z845 65),Z4632,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1641,Z5325,Z1641,Z1641⟩,⟨(R u121 (R u114 Z2541 114) 121),Z6925,(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4030,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u84 Z1021 84),(R Z4809 u53 53),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1824,Z5447,Z1824,Z1824⟩,⟨Z2864,(R Z7192 u28 28),Z2864,Z2864⟩⟩,⟨⟨Z497,Z4260,Z497,Z497⟩,⟨(R u57 Z1242 57),(R Z4947 u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2067,(R (R Z5604 u38 38) u53 53),Z2067,Z2067⟩,⟨(R u127 Z3247 127),(R Z7424 u28 28),(R u127 Z3247 127),(R u127 Z3247 127)⟩⟩,⟨⟨Z663,Z4422,Z663,Z663⟩,⟨(R u84 Z1440 84),(R Z5199 u22 22),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2332,(R Z5792 u53 53),Z2332,Z2332⟩,⟨Z3471,(R (R Z7729 u44 44) u108 108),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3789,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u114 (R u84 Z894 84) 114),Z4703,(R u114 (R u84 Z894 84) 114),(R u114 (R u84 Z894 84) 114)⟩,⟨(R u1 Z1672 1),Z5350,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2626,Z6987,Z2626,Z2626⟩⟩,⟨⟨(R u71 Z369 71),(R Z4072 u78 78),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1072,Z4841,Z1072,Z1072⟩,⟨Z1882,Z5476,Z1882,Z1882⟩,⟨(R u57 Z2940 57),(R (R Z7261 u44 44) u108 108),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z529,(R Z4297 u53 53),Z529,Z529⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z4971 u78 78),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2112 121),Z5636,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3317,(R Z7524 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u71 Z733 71),Z4463,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1495 u125 125),(R (R Z5231 u22 22) u53 53),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2401,(R (R Z6727 u44 44) u108 108),Z2401,Z2401⟩,⟨Z3521,Z7777,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3610,(R (R Z7851 u44 44) u108 108),(R u65 Z19 65)⟩,⟨Z778,(R Z4535 u38 38),Z778,Z778⟩,⟨(R Z1579 u63 63),(R (R Z5266 u22 22) u38 38),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u127 Z2443 127),(R (R Z6835 u44 44) u108 108),(R u127 Z2443 127),(R u127 Z2443 127)⟩⟩,⟨⟨Z285,Z3881,Z285,Z285⟩,⟨(R u84 Z945 84),(R Z4770 u22 22),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u114 (R u98 Z1752 98) 114),Z5385,(R u114 (R u98 Z1752 98) 114),(R u114 (R u98 Z1752 98) 114)⟩,⟨Z2666,(R (R Z7049 u44 44) u108 108),Z2666,Z2666⟩⟩,⟨⟨Z446,(R Z4191 u22 22),Z446,Z446⟩,⟨(R u7 Z1135 7),Z4874,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u98 Z1963 98),Z5530,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R u127 (R u121 Z3045 121) 127),(R Z7310 u28 28),(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨Z577,Z4340,Z577,Z577⟩,⟨(R Z1365 u28 28),(R Z5000 u78 78),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2200,(R Z5703 u53 53),Z2200,Z2200⟩,⟨Z3378,Z7598,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3656,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z808 u78 78),Z4582,(R Z808 u78 78),(R Z808 u78 78)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5296 u22 22),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2500,Z6882,Z2500,Z2500⟩⟩,⟨⟨(R u71 Z325 71),Z3988,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u84 Z1008 84),Z4791,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1791,Z5424,Z1791,Z1791⟩,⟨Z2758,(R Z7128 u28 28),Z2758,Z2758⟩⟩,⟨⟨Z480,(R Z4224 u22 22),Z480,Z480⟩,⟨(R u56 Z1191 56),(R (R Z4929 u22 22) u78 78),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u71 Z2019 71),Z5564,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z3119 u122 122),(R (R Z7366 u44 44) u108 108),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨Z637,Z4386,Z637,Z637⟩,⟨Z1426,(R Z5027 u78 78),Z1426,Z1426⟩,⟨(R Z2240 u108 108),(R (R Z5748 u38 38) u53 53),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3434,(R (R Z7669 u44 44) u108 108),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3741,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u65 Z853 65),Z4642,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1646,Z5332,Z1646,Z1646⟩,⟨(R u121 Z2548 121),Z6937,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 Z341 7),Z4044,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1044 u22 22),(R Z4815 u38 38),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R (R Z1839 u34 34) u44 44),(R Z5454 u38 38),(R (R Z1839 u34 34) u44 44),(R (R Z1839 u34 34) u44 44)⟩,⟨(R u127 Z2869 127),(R (R Z7223 u44 44) u108 108),(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨Z509,Z4266,Z509,Z509⟩,⟨(R u121 Z1265 121),(R Z4954 u78 78),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2079 u120 120),Z5610,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u127 Z3257 127),(R Z7448 u28 28),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4430,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5204 u22 22) u53 53),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2342 u125 125),(R Z5812 u53 53),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3488,(R Z7738 u28 28),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3830,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u84 Z902 84),(R (R Z4734 u22 22) u78 78),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u98 (R u65 Z1689 65) 98),Z5358,(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,⟨Z2634,(R Z6996 u28 28),Z2634,Z2634⟩⟩,⟨⟨(R u1 Z389 1),(R Z4082 u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1103,Z4847,Z1103,Z1103⟩,⟨Z1902,Z5483,Z1902,Z1902⟩,⟨(R u57 Z2947 57),(R (R Z7274 u44 44) u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z540,Z4306,Z540,Z540⟩,⟨Z1317,(R Z4977 u78 78),Z1317,Z1317⟩,⟨(R u121 Z2121 121),(R Z5655 u38 38),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3322,Z7547,Z3322,Z3322⟩⟩,⟨⟨(R u71 Z742 71),Z4474,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1499 u125 125),(R Z5238 u22 22),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2406,Z6748,Z2406,Z2406⟩,⟨Z3550,(R (R Z7792 u44 44) u108 108),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3615,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z783,(R Z4547 u38 38),Z783,Z783⟩,⟨Z1585,(R Z5272 u22 22),Z1585,Z1585⟩,⟨Z2454,(R Z6845 u28 28),Z2454,Z2454⟩⟩,⟨⟨(R Z295 u78 78),Z3915,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z958,(R Z4774 u22 22),Z958,Z958⟩,⟨(R u98 Z1756 98),Z5392,(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨(R u56 Z2683 56),(R (R Z7064 u44 44) u108 108),(R u56 Z2683 56),(R u56 Z2683 56)⟩⟩,⟨⟨Z454,(R Z4200 u22 22),Z454,Z454⟩,⟨(R u7 Z1146 7),Z4884,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1984 7),(R Z5535 u38 38),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u127 (R u121 Z3056 121) 127),(R (R Z7328 u44 44) u108 108),(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨Z593,(R Z4354 u53 53),Z593,Z593⟩,⟨Z1386,(R (R Z5005 u38 38) u78 78),Z1386,Z1386⟩,⟨Z2209,(R (R Z5713 u38 38) u53 53),Z2209,Z2209⟩,⟨Z3386,(R (R Z7614 u44 44) u108 108),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3710,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u1 Z814 1),Z4602,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5313,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2504,Z6901,Z2504,Z2504⟩⟩,⟨⟨(R u71 Z329 71),Z4002,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u84 Z1013 84),Z4797,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1802,(R Z5432 u38 38),Z1802,Z1802⟩,⟨(R (R Z2769 u118 118) u125 125),(R (R Z7154 u44 44) u108 108),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4246 u22 22),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u84 Z1213 84),(R Z4937 u78 78),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2024,(R Z5587 u38 38),Z2024,Z2024⟩,⟨(R u126 Z3203 126),(R (R Z7379 u44 44) u108 108),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R Z646 u78 78),Z4396,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1430,(R Z5037 u78 78),Z1430,Z1430⟩,⟨Z2310,Z5761,Z2310,Z2310⟩,⟨Z3443,(R (R (R Z7693 u28 28) u44 44) u108 108),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3757,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z864,Z4655,Z864,Z864⟩,⟨Z1652,Z5338,Z1652,Z1652⟩,⟨(R u114 (R u98 Z2596 98) 114),(R (R Z6955 u44 44) u108 108),(R u114 (R u98 Z2596 98) 114),(R u114 (R u98 Z2596 98) 114)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4058 u78 78),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1053,Z4824,Z1053,Z1053⟩,⟨(R u98 Z1847 98),(R Z5462 u38 38),(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R u56 Z2885 56),(R (R Z7244 u44 44) u108 108),(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨Z517,Z4276,Z517,Z517⟩,⟨(R u121 Z1274 121),(R Z4959 u78 78),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2083,Z5617,Z2083,Z2083⟩,⟨(R u127 (R Z3261 u125 125) 127),(R (R Z7479 u44 44) u108 108),(R u127 (R Z3261 u125 125) 127),(R u127 (R Z3261 u125 125) 127)⟩⟩,⟨⟨(R u7 Z713 7),Z4438,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1473 u61 61),(R (R Z5211 u22 22) u38 38),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R Z2347 u125 125),(R Z5828 u53 53),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3498,(R Z7751 u28 28),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3840,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u114 (R u84 Z906 84) 114),(R Z4738 u78 78),(R u114 (R u84 Z906 84) 114),(R u114 (R u84 Z906 84) 114)⟩,⟨(R u65 Z1698 65),(R Z5364 u38 38),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2645,Z7002,Z2645,Z2645⟩⟩,⟨⟨(R u1 Z402 1),(R Z4092 u78 78),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1108,(R Z4852 u38 38),Z1108,Z1108⟩,⟨Z1911,(R Z5499 u53 53),Z1911,Z1911⟩,⟨(R u121 Z2957 121),(R (R Z7279 u44 44) u108 108),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z545,Z4315,Z545,Z545⟩,⟨(R Z1336 u122 122),(R Z4983 u78 78),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R u121 Z2128 121),Z5665,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3335,(R (R Z7561 u44 44) u108 108),Z3335,Z3335⟩⟩,⟨⟨(R u71 Z749 71),Z4486,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u126 Z1539 126),(R Z5245 u22 22),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R Z2426 u63 63),Z6772,(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3569,Z7820,Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3620,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z794,Z4562,Z794,Z794⟩,⟨(R u127 Z1592 127),(R Z5280 u22 22),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6853,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩⟩,⟨⟨(R u7 Z314 7),Z3943,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u84 Z999 84),(R Z4782 u22 22),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1765,(R Z5399 u53 53),Z1765,Z1765⟩,⟨Z2700,Z7073,Z2700,Z2700⟩⟩,⟨⟨Z459,(R (R Z4211 u22 22) u38 38),Z459,Z459⟩,⟨(R u71 Z1165 71),(R (R Z4921 u22 22) u78 78),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1995 7),Z5544,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z3060 121),(R Z7343 u28 28),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R Z597 u108 108),Z4363,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1390,(R Z5012 u78 78),Z1390,Z1390⟩,⟨(R Z2214 u44 44),(R Z5725 u38 38),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3415,(R (R Z7628 u44 44) u108 108),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3716,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u1 Z825 1),Z4614,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1637,Z5318,Z1637,Z1637⟩,⟨(R u57 Z2521 57),Z6919,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u71 Z333 71),Z4018,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u84 Z1017 84),(R Z4802 u38 38),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1815,Z5441,Z1815,Z1815⟩,⟨(R u56 Z2831 56),(R Z7178 u28 28),(R u56 Z2831 56),(R u56 Z2831 56)⟩⟩,⟨⟨(R Z491 u78 78),Z4255,(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R u84 Z1225 84),(R (R Z4941 u38 38) u78 78),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u56 Z2047 56),(R Z5599 u38 38),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u127 Z3243 127),(R Z7401 u28 28),(R u127 Z3243 127),(R u127 Z3243 127)⟩⟩,⟨⟨Z651,Z4413,Z651,Z651⟩,⟨(R u84 Z1435 84),(R (R Z5052 u53 53) u78 78),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R Z2320 u46 46) u61 61),Z5772,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3454,(R (R Z7714 u44 44) u108 108),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z156,Z3762,Z156,Z156⟩,⟨(R (R Z888 u20 20) u50 50),Z4668,(R (R Z888 u20 20) u50 50),(R (R Z888 u20 20) u50 50)⟩,⟨Z1656,Z5344,Z1656,Z1656⟩,⟨Z2616,Z6975,Z2616,Z2616⟩⟩,⟨⟨(R u71 Z365 71),(R Z4064 u78 78),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1062,(R Z4834 u53 53),Z1062,Z1062⟩,⟨(R u98 Z1860 98),Z5468,(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨(R u56 (R u54 Z2894 54) 56),(R Z7252 u28 28),(R u56 (R u54 Z2894 54) 56),(R u56 (R u54 Z2894 54) 56)⟩⟩,⟨⟨Z522,Z4286,Z522,Z522⟩,⟨(R u121 Z1280 121),(R Z4966 u78 78),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2093 57),(R Z5628 u53 53),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u127 (R u126 Z3294 126) 127),Z7494,(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨(R u7 Z720 7),Z4452,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1484,(R Z5220 u22 22),Z1484,Z1484⟩,⟨(R u126 Z2386 126),(R Z5848 u53 53),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3505,(R (R (R Z7763 u28 28) u44 44) u108 108),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3860,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z917,(R Z4742 u78 78),Z917,Z917⟩,⟨(R u65 Z1704 65),(R Z5371 u38 38),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2656,(R (R Z7018 u44 44) u108 108),Z2656,Z2656⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4106 u53 53) u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1116,Z4859,Z1116,Z1116⟩,⟨Z1922,Z5513,Z1922,Z1922⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z7288 u44 44) u108 108),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z551,Z4320,Z551,Z551⟩,⟨(R Z1340 u122 122),(R Z4989 u78 78),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z5675,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3351,(R (R Z7584 u44 44) u108 108),Z3351,Z3351⟩⟩,⟨⟨Z761,Z4506,Z761,Z761⟩,⟨Z1553,(R Z5250 u22 22),Z1553,Z1553⟩,⟨(R u127 Z2430 127),(R Z6796 u28 28),(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3575,(R (R Z7828 u44 44) u108 108),Z3575,Z3575⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35021 ok35021)
